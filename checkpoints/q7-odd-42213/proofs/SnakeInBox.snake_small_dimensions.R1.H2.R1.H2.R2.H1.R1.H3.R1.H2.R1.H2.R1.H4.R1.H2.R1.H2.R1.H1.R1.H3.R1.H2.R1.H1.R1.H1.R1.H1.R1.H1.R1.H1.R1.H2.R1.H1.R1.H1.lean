import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s801244 : Store4 := (node (node (node (node (node (lf 57349) (lf 11745419407) (lf 761885) (lf 3506497)) (node (lf 7674566190327676371080) (lf 136902151184553) (lf 66527500509225) (lf 3457393)) (node (lf 1286173) (lf 1441187619047604256) (lf 17114800375) (lf 105564391079976)) (node (lf 1026915284316102788) (lf 6241755205) (lf 3178761) (lf 1026915284316102788))) (node (node (lf 11074183301) (lf 62126769446953) (lf 194620404039779) (lf 3490121)) (node (lf 29139004465157) (lf 35738221977645) (lf 69826572574823) (lf 3277179)) (node (lf 122608365592731) (lf 5167947781) (lf 8523833435) (lf 1867876)) (node (lf 26940786647049) (lf 12322920481182758518798) (lf 3162395) (lf 26940786647049))) (node (node (lf 13356032135) (lf 132503030800529) (lf 1892455) (lf 3424599)) (node (lf 1677910023) (lf 12953559197) (lf 131407143362735) (lf 139647641436176)) (node (lf 4362346521) (lf 127007486173319) (lf 210015244730478) (lf 131956697071716)) (node (lf 483375) (lf 7583965261) (lf 3375401) (lf 483375))) (node (node (lf 92919001391241) (lf 1387137825643986964) (lf 57731273498665) (lf 3391845)) (node (lf 88520954912905) (lf 140200686117051) (lf 141303419347153) (lf 1277980)) (node (lf 29139809902597) (lf 119310502109321) (lf 17248952513) (lf 29139809902597)) (node (lf 15906349229) (lf 2801734) (lf 3473717) (lf 15906349229)))) (node (node (node (lf 1204359) (lf 8781505959783715618958) (lf 140202699612319) (lf 3227973)) (node (lf 1204243) (lf 4228358203) (lf 1639371844329504812) (lf 3359091)) (node (lf 121508719763613) (lf 141300197728433) (lf 25233924200) (lf 131952670539816)) (node (lf 56627600613383) (lf 14832771277) (lf 3522835) (lf 56627600613383))) (node (node (lf 1543577607) (lf 106114751783081) (lf 57731139018789) (lf 3293515)) (node (lf 83417800140907063963435012) (lf 11658617006051033448476) (lf 69826438291535) (lf 3359103)) (node (lf 8191210140627843104910) (lf 125907571875973) (lf 2056411) (lf 2080894)) (node (lf 10920940892388331929608) (lf 14966972615) (lf 3522845) (lf 10920940892388331929608))) (node (node (lf 40134925950983) (lf 3959857203) (lf 13208364209916567371814) (lf 3318163)) (node (lf 87421443301523) (lf 12684992669) (lf 1974385) (lf 98966247473176)) (node (lf 106113677910173) (lf 44535120453701) (lf 1720444884832075838) (lf 139654083887216)) (node (lf 12483674284) (lf 101553901283135817486237712) (lf 3522857) (lf 12483674284))) (node (node (lf 15944059559941) (lf 846777897163571364) (lf 66527500755017) (lf 3359079)) (node (lf 119309428007049) (lf 140200551768223) (lf 1153054011597390000) (lf 126454307012636)) (node (lf 55528357404677) (lf 972888033719779464) (lf 3195139) (lf 55528357404677)) (node (lf 4228259887) (lf 136903761928345) (lf 3195197) (lf 4228259887)))) (node (node (node (lf 4630585349) (lf 35737416622097) (lf 6241787937) (lf 3211591)) (node (lf 10403111059) (lf 4228341811) (lf 16175177933) (lf 3408249)) (node (lf 8117414157133615939724) (lf 9445602264933595480224) (lf 25233924200) (lf 105565196386356)) (node (lf 127005338443943) (lf 15906611405) (lf 3277079) (lf 127005338443943))) (node (node (lf 2617434119) (lf 132504104607919) (lf 13134550210374361710628) (lf 3211601)) (node (lf 86321931657349) (lf 103916399665309) (lf 140203907735783) (lf 3506559)) (node (lf 35736342749209) (lf 5302198343) (lf 17248919741) (lf 131954281152576)) (node (lf 101716705222793) (lf 14966972559) (lf 3309861) (lf 101716705222793))) (node (node (lf 40134926082057) (lf 12148170899) (lf 1108016365720846534) (lf 3473761)) (node (lf 13745439023113) (lf 35738356146207) (lf 62129722499121) (lf 125354526933016)) (node (lf 88521223381137) (lf 44535120437257) (lf 9445881521099733975230) (lf 88521223381137)) (node (lf 7315267629) (lf 132505178546321) (lf 3260715) (lf 7315267629))) (node (node (lf 918828891648401540) (lf 846777897163456660) (lf 62129454227529) (lf 3178861)) (node (lf 7969822186296669536392) (lf 1581121) (lf 203417839222834) (lf 1294366)) (node (lf 99517413531813) (lf 181425459019852) (lf 3293443) (lf 99517413531813)) (node (lf 3154436111) (lf 8255152219) (lf 3211583) (lf 3154436111)))) (node (node (node (lf 9463472261) (lf 62125695672361) (lf 23622975520) (lf 3375433)) (node (lf 3556941843) (lf 12685107355) (lf 15906676909) (lf 3506553)) (node (lf 10551816850933027127310) (lf 5167980613) (lf 1153058410315055288) (lf 131953475846196)) (node (lf 126455515504774) (lf 7449747535) (lf 3408153) (lf 126455515504774))) (node (node (lf 10134610055) (lf 106114751766673) (lf 129757741859012) (lf 3490133)) (node (lf 702645114753925252) (lf 106115557138589) (lf 140203907735727) (lf 86871082516496)) (node (lf 4362346527) (lf 6912794631) (lf 137454792966332) (lf 126457259802696)) (node (lf 828759099802173576) (lf 62127843434569) (lf 3227943) (lf 828759099802173576))) (node (node (lf 110512261111943) (lf 29140480991253) (lf 1108016365720617126) (lf 3162467)) (node (lf 1261021641035644936) (lf 69823216607263) (lf 13577312605488510795824) (lf 139648178307096)) (node (lf 864779649611399312) (lf 12101532530700077023240) (lf 141304358969585) (lf 864779649611399312)) (node (lf 15906250925) (lf 22817767492) (lf 3277107) (lf 15906250925))) (node (node (lf 113811198828687) (lf 101716973658265) (lf 57731139051561) (lf 3342703)) (node (lf 10404369013426366930962) (lf 35738221944865) (lf 2056419) (lf 131951999451166)) (node (lf 125905424130181) (lf 14631420108) (lf 3416479) (lf 125905424130181)) (node (lf 11879702695) (lf 1810525) (lf 3350935) (lf 11879702695))))) (node (node (node (node (lf 155653) (lf 16040452263) (lf 14832853149) (lf 3522881)) (node (lf 7674638247921714299016) (lf 136902151184537) (lf 1941613) (lf 3482023)) (node (lf 51129237069845) (lf 1441187618913386528) (lf 16712130791) (lf 109962437656616)) (node (lf 1026919682631049348) (lf 7315497029) (lf 3293449) (lf 1026919682631049348))) (node (node (lf 13221666949) (lf 62125695639569) (lf 15504023779) (lf 3162443)) (node (lf 1946329093) (lf 35738221977629) (lf 62129856897103) (lf 3309947)) (node (lf 7010483411371519295630) (lf 6778560517) (lf 8523833403) (lf 1884262)) (node (lf 10920688686960707141640) (lf 14027448519) (lf 3244315) (lf 10920688686960707141640))) (node (node (lf 7305658333200028598407) (lf 132504104607889) (lf 61029942616135) (lf 3473751)) (node (lf 2080563219) (lf 103915996946589) (lf 140203773255855) (lf 85772107743256)) (node (lf 4362346513) (lf 113263121064070) (lf 1720444884832075838) (lf 139653278580836)) (node (lf 163831125229612) (lf 7583965257) (lf 3408169) (lf 163831125229612))) (node (node (lf 110511187435657) (lf 1387141674136010772) (lf 66528037642343) (lf 3457381)) (node (lf 119307817394325) (lf 106115691307167) (lf 1153054011731837136) (lf 105563585773596)) (node (lf 55528894308389) (lf 972891882211819716) (lf 1157564758855909568) (lf 55528894308389)) (node (lf 15906218125) (lf 22951804950) (lf 3506485) (lf 15906218125)))) (node (node (node (lf 9798992004) (lf 1450033) (lf 140202699514015) (lf 3260741)) (node (lf 1543675923) (lf 4094124083) (lf 1639370194458083372) (lf 3391859)) (node (lf 121508719730829) (lf 7121298999747529801888) (lf 25233924200) (lf 136350717116456)) (node (lf 1324083581899038726) (lf 15906513101) (lf 3178773) (lf 1324083581899038726))) (node (node (lf 2617319431) (lf 97318524493969) (lf 59930162274341) (lf 3342667)) (node (lf 86321931657363) (lf 106115557187765) (lf 69826438291503) (lf 3383707)) (node (lf 8191210140627843072142) (lf 112163609419908) (lf 2056379) (lf 109964048269376)) (node (lf 10920940892388331913224) (lf 16040714439) (lf 3359007) (lf 10920940892388331913224))) (node (node (lf 22541666164741) (lf 3557187603) (lf 13208337187768711561254) (lf 3375457)) (node (lf 87421443301511) (lf 7084401006900703232156) (lf 62129856913489) (lf 1245208)) (node (lf 88521357598865) (lf 57729259987013) (lf 140203773386943) (lf 88521357598865)) (node (lf 1417261) (lf 132505178595529) (lf 3162411) (lf 1417261))) (node (node (lf 42333143965709) (lf 846777897163571348) (lf 66527500754985) (lf 3408231)) (node (lf 6789122479188201341064) (lf 864796144299262110) (lf 1007715) (lf 131951865233436)) (node (lf 55528894275589) (lf 972891882211819656) (lf 3227907) (lf 55528894275589)) (node (lf 3288719375) (lf 16644776136) (lf 3277117) (lf 3288719375)))) (node (node (node (lf 2483200005) (lf 62126769446959) (lf 23623073872) (lf 3227975)) (node (lf 1220629) (lf 8254906427) (lf 16175177901) (lf 3424633)) (node (lf 8117414157133615890572) (lf 9445602264933327044768) (lf 136905775325369) (lf 109963242962996)) (node (lf 127004935774343) (lf 15906480269) (lf 3293463) (lf 127004935774343))) (node (node (lf 4764917767) (lf 132503030849681) (lf 13134568224772871192612) (lf 3375445)) (node (lf 99516339658901) (lf 12685107381) (lf 132507192058063) (lf 3539327)) (node (lf 2214846489) (lf 6912811079) (lf 140754267504860) (lf 136352327729216)) (node (lf 6789194545579406164104) (lf 16040714383) (lf 3326245) (lf 6789194545579406164104))) (node (node (lf 79791760533807327459983364) (lf 12550824083) (lf 1108016365720846502) (lf 3490145)) (node (lf 18143619768329) (lf 69823350956079) (lf 62129454063665) (lf 126454038577176)) (node (lf 106113677893785) (lf 57729259970569) (lf 17249067257) (lf 106113677893785)) (node (lf 4094009381) (lf 941365585509941392) (lf 3309867) (lf 4094009381))) (node (node (lf 9961593105863934074886) (lf 106115288703145) (lf 62129454227497) (lf 3309933)) (node (lf 7969822190145161576584) (lf 35738356260913) (lf 2056439) (lf 109961766567966)) (node (lf 125905692598437) (lf 1695949) (lf 3318163) (lf 125905692598437)) (node (lf 7449468967) (lf 6241869851) (lf 3244351) (lf 7449468967)))) (node (node (node (lf 10000343173) (lf 35737416605713) (lf 193520221159456) (lf 3408201)) (node (lf 1946361877) (lf 12819325083) (lf 15906480301) (lf 3539321)) (node (lf 10551816850933027094542) (lf 6778593349) (lf 136905708208312) (lf 139650057355316)) (node (lf 1384489) (lf 5436465167) (lf 3424537) (lf 1384489))) (node (node (lf 11208351879) (lf 132504104607917) (lf 129757741858980) (lf 3539285)) (node (lf 1237015) (lf 12953559221) (lf 132507191861423) (lf 1179664)) (node (lf 2214830105) (lf 12027736546106405347334) (lf 140753327849660) (lf 131954818023496)) (node (lf 828759099802157192) (lf 7583965263) (lf 3260711) (lf 828759099802157192))) (node (node (lf 92919001325701) (lf 33538661720085) (lf 62129454243941) (lf 3309923)) (node (lf 1261025489527685128) (lf 11732417495893935505438) (lf 13577312605488242360368) (lf 86871887822876)) (node (lf 1351717) (lf 12101532530700077006856) (lf 141304358904001) (lf 1351717)) (node (lf 12684992677) (lf 186923151294484) (lf 3309875) (lf 12684992677))) (node (node (lf 1187857) (lf 136901614280873) (lf 66528037642313) (lf 3375473)) (node (lf 87421711769747) (lf 1441187619047702576) (lf 2056371) (lf 139648580960286)) (node (lf 125906229502117) (lf 5436448837) (lf 3514795) (lf 125906229502117)) (node (lf 12819243183) (lf 761947) (lf 3375425) (lf 12819243183))))) (node (node (node (node (lf 141838207991812) (lf 16040583343) (lf 14832738461) (lf 3547567)) (node (lf 7674638256168252850316) (lf 136901614182553) (lf 62129722662989) (lf 3506545)) (node (lf 85837127663781805736230924) (lf 141300197744817) (lf 17114783975) (lf 125355600674856)) (node (lf 1368103) (lf 7315628109) (lf 3326217) (lf 1368103))) (node (node (lf 13221798021) (lf 62126769446929) (lf 1876069) (lf 3195211)) (node (lf 3557007381) (lf 33538661785629) (lf 69826572574799) (lf 3342715)) (node (lf 8191075032088930599054) (lf 11953940561512800755716) (lf 1702429936633724986) (lf 1966192)) (node (lf 10920940892388331929636) (lf 14966989007) (lf 3277083) (lf 10920940892388331929636))) (node (node (lf 1122313) (lf 8855234388183685070992) (lf 61029808136231) (lf 3490135)) (node (lf 2080563207) (lf 12685058221) (lf 1080995317645164718) (lf 86871619387416)) (node (lf 88521357631641) (lf 126457663250566) (lf 210015244730430) (lf 131956831289446)) (node (lf 1433773) (lf 5436416017) (lf 3457321) (lf 1433773))) (node (node (lf 110512261177481) (lf 103916265447589) (lf 62129454243913) (lf 3506533)) (node (lf 119307280490633) (lf 140200686117039) (lf 1153054011731837104) (lf 109961632350236)) (node (lf 55528088969221) (lf 7969930299079227113608) (lf 3162371) (lf 55528088969221)) (node (lf 1433647) (lf 2801686) (lf 3522869) (lf 1433647)))) (node (node (node (lf 1409359877) (lf 35737416622121) (lf 139652943790286) (lf 3293509)) (node (lf 3422740499) (lf 4094124059) (lf 16175177957) (lf 3252619)) (node (lf 8117288054694580748428) (lf 9445602264933595545776) (lf 3080313) (lf 139649252048936)) (node (lf 1324114368627269638) (lf 14832738501) (lf 3211543) (lf 1324114368627269638))) (node (node (lf 4764803079) (lf 132503030849705) (lf 13134568226422340206660) (lf 3359055)) (node (lf 99516071190675) (lf 106115557187741) (lf 13503521126143398363182) (lf 3408255)) (node (lf 1318945) (lf 125358017388676) (lf 17114816699) (lf 125357211287616)) (node (lf 101716168335525) (lf 13893165199) (lf 3522847) (lf 101716168335525))) (node (node (lf 22541666230281) (lf 1378133375302656018) (lf 127008828350631) (lf 3408225)) (node (lf 1253401) (lf 1564735) (lf 62129856913457) (lf 105563317338136)) (node (lf 106113677910169) (lf 40136939708425) (lf 9445881521099734106334) (lf 106113677910169)) (node (lf 3288703013) (lf 114912858284177) (lf 3195179) (lf 3288703013))) (node (node (lf 86321394720901) (lf 828761849185206420) (lf 57731273269289) (lf 3457383)) (node (lf 7969714099905612644488) (lf 1144019871287689390) (lf 1007667) (lf 139648446742556)) (node (lf 10773348923201055662084) (lf 972891882211803272) (lf 3252619) (lf 10773348923201055662084)) (node (lf 7449485359) (lf 14564262040) (lf 3326269) (lf 7449485359)))) (node (node (node (lf 4630683653) (lf 35737416605737) (lf 193520221159456) (lf 3293511)) (node (lf 1677893651) (lf 8254873627) (lf 132507057627309) (lf 3449251)) (node (lf 34636831121431) (lf 9445602263833815416992) (lf 140754200477912) (lf 125356405981236)) (node (lf 127005338427527) (lf 1695823) (lf 3326231) (lf 127005338427527))) (node (node (lf 4765048839) (lf 106114751766697) (lf 13134568226422339960868) (lf 3391829)) (node (lf 99516071190661) (lf 12685107357) (lf 132507192058031) (lf 83572547584016)) (node (lf 35736342749201) (lf 4899528711) (lf 140754267504828) (lf 139650862661696)) (node (lf 828759099802173604) (lf 1712209) (lf 3162407) (lf 828759099802173604))) (node (node (lf 79791760605864921497911300) (lf 1482805) (lf 1071983720075411622) (lf 3514795)) (node (lf 18143619751945) (lf 69823350956063) (lf 13577312605488510992464) (lf 131951596797976)) (node (lf 106113677861009) (lf 12101532530700077023300) (lf 17249067249) (lf 106113677861009)) (node (lf 7315365933) (lf 14698569875) (lf 3326251) (lf 7315365933))) (node (node (lf 96217938927759) (lf 106115288703129) (lf 66527500738633) (lf 3342701)) (node (lf 7969822190145161560200) (lf 35738356260897) (lf 2023651) (lf 125354929586206)) (node (lf 99517145063557) (lf 1794253) (lf 3326211) (lf 99517145063557)) (node (lf 7449600047) (lf 14967087323) (lf 3309887) (lf 7449600047)))) (node (node (node (lf 11074084997) (lf 62126769446957) (lf 1859683) (lf 3424585)) (node (lf 1677893637) (lf 1548349) (lf 1080994217999302828) (lf 3187075)) (node (lf 122608365609119) (lf 4899512325) (lf 140754200232120) (lf 1572928)) (node (lf 26940786663461) (lf 7449731143) (lf 3473689) (lf 26940786663461))) (node (node (lf 13355835527) (lf 106114751733905) (lf 125909249589412) (lf 3359063)) (node (lf 1677910035) (lf 106115557073053) (lf 140203773452495) (lf 105562780467216)) (node (lf 4362346525) (lf 127007486189767) (lf 2089087) (lf 139651399532616)) (node (lf 385069) (lf 5436465169) (lf 3309863) (lf 385069))) (node (node (lf 110511187370117) (lf 1387141674136125476) (lf 66527500755045) (lf 3342691)) (node (lf 1261025489527668744) (lf 11732696719070832476190) (lf 13577312604388730732592) (lf 92369446043676)) (node (lf 29140078370853) (lf 119311039013063) (lf 17249018097) (lf 29140078370853)) (node (lf 11611185293) (lf 22817767444) (lf 3375413) (lf 11611185293))) (node (node (lf 44533509398543) (lf 136901614280857) (lf 66528037642281) (lf 3408241)) (node (lf 102815008792731) (lf 1441187619047702560) (lf 1859763) (lf 98967321215016)) (node (lf 125906229436549) (lf 6241787981) (lf 3547567) (lf 125906229436549)) (node (lf 16040468655) (lf 6241869853) (lf 3408193) (lf 16040468655))))) (node (node (node (node (lf 1106053) (lf 16040452239) (lf 121510666272924) (lf 3178821)) (node (lf 7674638256168252850312) (lf 864792845361676440) (lf 62129722662957) (lf 3539313)) (node (lf 121506840682645) (lf 141300197728441) (lf 2039929) (lf 126455112319016)) (node (lf 56628003282983) (lf 14027432133) (lf 3293455) (lf 56628003282983))) (node (node (lf 1105927) (lf 91882494649641645491191824) (lf 55531981545509) (lf 3244363)) (node (lf 3556941829) (lf 11658630518499585654812) (lf 69826572574767) (lf 3416479)) (node (lf 8191210140627843104918) (lf 125907840344261) (lf 2089211) (lf 2031736)) (node (lf 10920940888539839889416) (lf 16040730831) (lf 3326235) (lf 10920940888539839889416))) (node (node (lf 22541666164743) (lf 1466419) (lf 13208364209916567371846) (lf 3539287)) (node (lf 10256524826167014998022) (lf 12685058205) (lf 1144046262788145326) (lf 92369177608216)) (node (lf 88521357631633) (lf 1646665) (lf 210015244632126) (lf 139653412798566)) (node (lf 1532077) (lf 7583965201) (lf 3506473) (lf 1532077))) (node (node (lf 110512261243017) (lf 103915996881045) (lf 62129454243881) (lf 3539301)) (node (lf 119309428072601) (lf 140200551866527) (lf 1153054011731607728) (lf 125354795368476)) (node (lf 55528894341157) (lf 936859236700815496) (lf 3187075) (lf 55528894341157)) (node (lf 3288719399) (lf 22951804950) (lf 3178813) (lf 3288719399)))) (node (node (node (lf 2483101701) (lf 26941189333009) (lf 122610177917086) (lf 3342661)) (node (lf 10109040946669330530323) (lf 8254890043) (lf 132507057823949) (lf 3375481)) (node (lf 8117414157133615939732) (lf 9445602264933595545760) (lf 25233924200) (lf 1474612)) (node (lf 96218610196615) (lf 15906480325) (lf 3227927) (lf 96218610196615))) (node (node (lf 1543626759) (lf 106114751783057) (lf 13134568226422340206628) (lf 3178833)) (node (lf 99516339626131) (lf 12953559227) (lf 13503584177088541343790) (lf 3441023)) (node (lf 2214846493) (lf 1630279) (lf 17248919773) (lf 126456722931776)) (node (lf 101716705222823) (lf 16040845519) (lf 3178789) (lf 101716705222823))) (node (node (lf 40134926016521) (lf 12550840499) (lf 131407143297191) (lf 3440993)) (node (lf 18143619768341) (lf 69823350956091) (lf 62129856716849) (lf 109961363914776)) (node (lf 106113677910161) (lf 57729796874311) (lf 9445881521099734106302) (lf 106113677910161)) (node (lf 4094042157) (lf 132505178579145) (lf 3244331) (lf 4094042157))) (node (node (lf 95118293049477) (lf 846776247694688404) (lf 66528037642341) (lf 3506535)) (node (lf 7969822190145161576596) (lf 1144019321196232862) (lf 811059) (lf 92369580261406)) (node (lf 10773348927599370608644) (lf 745551) (lf 3260675) (lf 10773348927599370608644)) (node (lf 4228243495) (lf 16644776088) (lf 3162431) (lf 4228243495)))) (node (node (node (lf 4630814725) (lf 26941055115281) (lf 23623073824) (lf 3342663)) (node (lf 29139004465171) (lf 12819341499) (lf 15906676941) (lf 3473785)) (node (lf 10551816850933027127318) (lf 1613893) (lf 140754200477880) (lf 126455917625396)) (node (lf 95668787273862) (lf 5436465223) (lf 3375385) (lf 95668787273862))) (node (node (lf 11208302727) (lf 132503030833321) (lf 130307497435301) (lf 3473749)) (node (lf 99516339626117) (lf 106115557138605) (lf 140203907735759) (lf 85771570872336)) (node (lf 2214846481) (lf 6912860231) (lf 140754267373756) (lf 125357748158536)) (node (lf 828755251310133384) (lf 5436465225) (lf 3211559) (lf 828755251310133384))) (node (node (lf 92919001325703) (lf 33538661834789) (lf 1108012517094375590) (lf 3539297)) (node (lf 1261025489527685140) (lf 69823216705567) (lf 13577312605488510992432) (lf 136349643374616)) (node (lf 725166411895472272) (lf 12101532526851584983048) (lf 17249067201) (lf 725166411895472272)) (node (lf 11879686309) (lf 6241689621) (lf 3244337) (lf 11879686309))) (node (node (lf 113810124972175) (lf 136902151184565) (lf 66527500738601) (lf 3285391)) (node (lf 10404369013426501156891) (lf 35738356162593) (lf 2023603) (lf 126454441230366)) (node (lf 125906229469349) (lf 1794255) (lf 3350935) (lf 125906229469349)) (node (lf 7449468943) (lf 14967070875) (lf 3326271) (lf 7449468943)))) (node (node (node (lf 11074117765) (lf 35737416572945) (lf 6913040483) (lf 3457353)) (node (lf 3556974613) (lf 35738222026805) (lf 1957999) (lf 3219847)) (node (lf 87421577519247) (lf 6778626117) (lf 2056315) (lf 1638472)) (node (lf 22542605918217) (lf 5302181903) (lf 3522841) (lf 22542605918217))) (node (node (lf 13355901063) (lf 132504104607913) (lf 129757741613220) (lf 3408215)) (node (lf 2080579607) (lf 12953559213) (lf 140203773452463) (lf 125353990062096)) (node (lf 2214797329) (lf 127007083520135) (lf 69827243663423) (lf 126459138850916)) (node (lf 483373) (lf 5436448841) (lf 3326247) (lf 483373))) (node (node (lf 110512261111941) (lf 1387141674136125460) (lf 57731273498697) (lf 3375461)) (node (lf 119309428007063) (lf 106115691405471) (lf 132507191877809) (lf 98966515908636)) (node (lf 55528357437477) (lf 119311039013061) (lf 17249018049) (lf 55528357437477)) (node (lf 15906218149) (lf 22817570836) (lf 3391797) (lf 15906218149))) (node (node (lf 6493974569610265067656) (lf 106115288604825) (lf 62129453998121) (lf 3441009)) (node (lf 120407194837147) (lf 11806208975238779502624) (lf 1126035161941164210) (lf 1376296)) (node (lf 810742502202318980) (lf 7315529805) (lf 3383707) (lf 810742502202318980)) (node (lf 12819226791) (lf 761933) (lf 3440961) (lf 12819226791))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf823a5c33307c1 0x118c392474d866e 0x1a54327474f8e46 0x5d413847518b36) (w 0xb940e44753816e 0x1a9c33042e185c2 0x9aa3aac67d0cc3 0x18f23abc2b904ea)) (q (w 0x1d6e30c87598d56 0x165a3aec3f506f1 0x2a3afc3e50eb2 0x1aa23b0c0ad016a) (w 0x32c00547638d56 0x1d9603680c98192 0x16ea3b3c0bf07c5 0xa1438045bb8cee))) (q (q (w 0x123438a47338e66 0x13cc29947698e32 0x9e413a87008ed7 0xb7c17181c88edb) (w 0x149c2ab853685bf 0x18f4355863285c7 0x17f23b8c3e10edf 0xa0c39947738d4e)) (q (w 0x1dd413f870a8eeb 0x149c29b470b8e66 0x1dde15d82e28e67 0x1aa43bcc6ab0c95) (w 0xf7a3bec4190ef7 0x1a24278477f8ede 0x1a0c32146898afe 0x1a9c31a47818cda)))) (q (q (q (w 0x10e23c2c64d0f07 0x9fc37f4787891a 0x1e2e36587898e3a 0xf843bcc7790c79) (w 0x194e32a86528f1b 0x1e4620c878f8c02 0x1dcc2ef479385fe 0x1b3414086d68f2b)) (q (w 0x1ac236bc70b0d8e 0x1e1420a470b8af6 0x1b1c13986cc8f2f 0x149c29a47998eda) (w 0x1e7635585fa8f37 0x9aa3cfc1450245 0x8d40e447a189ee 0x1e9611f83148f47))) (q (q (w 0x1e9e1fc84830a71 0x13b4124854105b9 0x1ea6355867a85bb 0x14ea3d5c4eb0861) (w 0x15cc2c947ad891a 0x164e27d85348ae7 0x1db4388827f0df9 0x1ebe0bb82688edb)) (q (w 0xdc42e986490c51 0x94413547b18386 0x1ed61cf83e08f67 0x13923dbc23f0619) (w 0xaec29b47b98972 0x1ef614e85368f77 0x17560e185770ba9 0x5c43dfc2e10619))))) (q (q (q (q (w 0x13bc21847c18576 0x1f1616385368f87 0xdaa2c7c68d0b1d 0x16521b5c369070e) (w 0x75c0e445958aee 0x177e35385de8f8f 0x1f2620284910a75 0x1f2e31c86550bc5)) (q (w 0x1f3e1ef87cd84c2 0x1f4633186830c6d 0x1aa23e9c43107be 0x1e54181479d8f3a) (w 0x1f5e28085148fab 0x145a3ecc6550c71 0x145a3edc5010aa6 0x120c29d47dd84f6))) (q (q (w 0x17fc34a86928fbf 0x1a42285c50b0d27 0x14341ef87e18f06 0x1f9635586688fc7) (w 0x14da3f3c5210a89 0x123427247e987f2 0x1fb620183788fd7 0x1aa22e9c5d30385)) (q (w 0x64c0dc46a98f52 0x8d40b881ba8f53 0x124c11b84e88fdf 0x15fc31e83e48fe3) (w 0x10643fac64b0fe7 0x54c16083148fef 0x8843ea82628ff3 0x9f438747d582c6)))) (q (q (q (w 0x2a3fec6cb0ff7 0x170a3ffc0b10156 0xfdc20648018d4e 0xfde09581230752) (w 0xf82401c1390d89 0x19022bdc57b0c8a 0xf8435786418d2a 0x4e416a8300900b)) (q (w 0x187634a861c900f 0x10641ac88098c9e 0x2036293854c9017 0x173c407c68d0ad5) (w 0xb140e44811800a 0x15fc31e83e09027 0x204e1598812902b 0xdc4002880f0c4d))) (q (q (w 0x205e3468626901f 0x10ea40cc4970871 0xb240e4481b892e 0x10143f6481d856a) (w 0x207e0b184308fdb 0xb5420c877b0a89 0x49414d82ec9043 0x15dc2ba41258256)) (q (w 0xbb632984128537 0x15d61ec83170871 0x1eca2bbc6550c89 0x1d4c00587b3815e) (w 0x20960b181a49047 0x2941ee482788e6 0x126c0e448298802 0x14dc294852b06f2)))))) (q (q (q (q (q (w 0x126e3f6881d0a76 0x105a415c7fd0a2d 0xc6c395482d8f1a 0x1e1420b482f8e5a) (w 0x20ce04386bc9063 0x1e5612f879505f9 0x13941d1849506f1 0x884180449589ce)) (q (w 0x7e40d78196906b 0x14b629681c8835f 0x171c310c6550c41 0x11fc1e181a906b2) (w 0x15f42cf48378442 0xc4c15e82de8b3f 0x36a41cc149062a 0xf1c20c483b8176))) (q (q (w 0x20fe18d83d8907b 0x106a420c09b0dbd 0x15ac0024843876a 0x1dc41ee48458ada) (w 0x20064008634908f 0x21260ff81f90619 0xc42425c63507b9 0x5fa426c1ff03f2)) (q (w 0xc6c38a484f804a 0x175433c48518e26 0x1c8418d871e90a7 0x17262be85c890ab) (w 0x72242bc2510015 0x11fc1ac48598322 0x15f42f2485b8786 0x179640881c28afb)))) (q (q (q (w 0x70a129c25309fd 0x11e43a044ff8b9e 0x204631383708b9f 0x72242ec2ab0391) (w 0x215a158c2c30562 0xb0e138826b02ea 0x1944340c6830d01 0x106c430c4dd10bf)) (q (w 0xc6c238835490c7 0x154c2ae874890cb 0x21a6330861a90cf 0x9aa435c221104d) (w 0x27c130486d83b6 0x157c140851690df 0x21ce341861e90e3 0x27c42048758b3a))) (q (q (w 0x21d643a80dc9083 0x216a123c24704dd 0x10ea43ac05110ea 0x13b42a248778932) (w 0x21ee3c1859890f3 0x21f62b385650009 0x212a411c27b1045 0x100442345798af2)) (q (w 0x21fe3ac85dc9097 0x16742e2c6830b89 0x220e19783e09103 0xe64322870b0a81) (w 0x219c20c84ed07c2 0xdc40b1886b10de 0x15b43038627064a 0x142b2856b0ace))))) (q (q (q (q (w 0xf7c023804b017a 0x18cc32580dd01ae 0x27c2cb85c10bba 0x19161fd83ff0282) (w 0x21ba385c401082d 0x21ec06b48858afa 0x157c38e487b87ba 0x222641883dc910f)) (q (w 0xdc2445c09f0282 0x189c3228055077a 0x15ac2b3856d0b02 0x441a880050aca) (w 0xf7c20c80bd0182 0x18cc32580d701ba 0xf8431e857f0b2e 0x27c0a08185065e))) (q (q (w 0xd4644583fb07fe 0x17fc1dec6950b35 0x11441d456581ae 0x1aec0a3808707ee) (w 0x192c20c83b5078e 0x1bc431e857f0b2e 0x50419783e10e4a 0x1bfc16a88348acf)) (q (w 0x15fc2fd87290e4a 0x159c0a087670c7a 0x8040ff81f90acf 0x1b841638823032e) (w 0xd443878041065e 0x1b2c2a9855d110e 0x100404d884686a3 0xd46365832f06a2)))) (q (q (q (w 0x220a2b5c5270a9d 0x1dcc31a456d8c7a 0x166e15188290606 0x105c313c4010dc1) (w 0x1ca42b581ff0936 0x6442b346458a06 0x1b8424d820103fe 0x6bc273882d0802)) (q (w 0x5042278041065e 0x145c22786450a7a 0x14541f6833d06ba 0x1b2c0a0850306a2) (w 0x126e2b6857f0c96 0x52406b80bf0de1 0x1b84160884d025a 0x65c387809f1052))) (q (q (w 0x18cc38e887104ee 0xf8431e857f0b2e 0xcbc28180410a2e 0xd4636583510936) (w 0x7d425682cf10a5 0xb0a0fac5410a8a 0xb0e0c8827b1026 0x168224dc1470d75)) (q (w 0x1de420c44ad8d3a 0x15b6276825e8acf 0x10622bfc7fb06a1 0x1aec3258087025a) (w 0x18f4022804f0d56 0x1bfc1f083c3106e 0x15741f4871f0e4a 0x13c09688328b43))))))) (q (q (q (q (q (q (w 0x192c42d8419008a 0xf0c31e86ab0c32 0x1c04395873107c2 0xb0c0cb81f90b42) (w 0xcbc0c2855d0abe 0xfa41a183ad0746 0x1043b085030a36 0x20ac2bf870f06a2)) (q (w 0xb0e1a880cd0a06 0x15fe1f0875b10b5 0x1c941f083c30acd 0x29442545a18e3e) (w 0x1a56200882c8c8b 0x1c04395857f0e61 0x10d22bfc55f0aba 0xf8232ac6550cca))) (q (q (w 0x187e30f86830c86 0x13c41b470186aa 0x1dce1f4851a8ec3 0x206c3fdc84f0871) (w 0x1aac2e0481b892e 0x1843b280809047 0x1bc437086bb024a 0x4b409c813d0286)) (q (w 0xbc429e832f0b42 0xd0c1d683a30752 0xa1428b855d0082 0x16861a885030322) (w 0x1bc415182d50f25 0x4b40a8814b0dc2 0x11402786bb010e 0x88438f88370786)))) (q (q (q (w 0xeb41d1832f0e4a 0x20ce2ae84e69057 0x65c37f81f91056 0xd4422781850b42) (w 0x1041a183a30586 0x10f400f817e8b43 0x1af418b882f0106 0x15fc022804f0e02)) (q (w 0x157c395819b04aa 0x1cac39883c308fe 0xeb41d1832f0abe 0x65c0fc81c50686) (w 0x1c72027c0410336 0x20cc02785170506 0xe8c0cd819703f2 0x145a027c0410686))) (q (q (w 0x16840278775110e 0x113c22685030a0e 0x1ca2027c2c306a2 0x1d8436040838aa6) (w 0x1c3441980870e92 0x1cf439a80e701d2 0x14541428283035e 0x13c0418517101a)) (q (w 0xd0c1d483a3075a 0x1041978503030a 0x1aea027c351089e 0x54432583ad907a) (w 0x166c31e86e10d56 0x113e110812d07c2 0xfdc031876500fd 0x4e40a186f10d76))))) (q (q (q (q (w 0x1bc407f810e8aff 0xc0418182d5053a 0x1fb43ff83790afe 0x20a439086e11036) (w 0x17ec2e0863310d6 0x113c1f0863d0d56 0xcbc37f87250442 0x157419e8255089a)) (q (w 0x7fc0d781c50e52 0x154c02081970402 0xfa428a851b050a 0xd44161804f0a06) (w 0x146c141871d030a 0xd44281804f07d2 0x10043cb8828809f 0xfa4142851c81ff))) (q (q (w 0x10bc3e883dc8403 0xd463bc84128587 0xfa4142806701e9 0x113e13e851a889b) (w 0x135a2bfc2b710b9 0x14522cdc5410d52 0x17240d245a18a06 0x15962b283028b83)) (q (w 0x1512360c1450899 0x13bc217470185aa 0x220406e476184c2 0x1dd6028847f0352) (w 0x15223ffc33d07d9 0x15fa2a4c44709d6 0x206e189830f045e 0xb82415c09b0dc1)))) (q (q (q (w 0xaec29a830f0932 0x75c134482f8a4e 0x20ce0ec853509f6 0x1502043c075010d) (w 0x1aa426d48378942 0x140c21184568d53 0x212e18d83de9077 0xf7231ec8230c79)) (q (w 0x722426c3e50ede 0x9a2156c2ad057a 0xaf60e3824f0302 0x1ec2429c6a70cd5) (w 0xd5a42dc4a90956 0x1d5426b485d8eb6 0x21c63e8842c8eab 0x19b2446c4830a69))) (q (q (w 0x214c31a466d8d06 0x19a641186688c6b 0x198a31cc6550c71 0x2cc13846558d06) (w 0xb7c0fc83128cc7 0xb7a341c2b70afe 0x208e18783150472 0xb7c11780750411)) (q (w 0x208c15b857f0d06 0xade27d826a8413 0xf7c1fc80930a6e 0x223421a468387b2) (w 0x9c4135815b09f6 0x22363ac868e90a7 0x9c2447c50907ca 0xf7200dc01b003a)))))) (q (q (q (q (q (w 0x224628487e18fc2 0x224e240846b0e71 0x1f1a44ac48d0a69 0x9ac138824f03f6) (w 0x13f413447c7862a 0x22662828456912f 0x1244dc4fd04d9 0x11dc3a0429b8536)) (q (w 0x1e742a3489d88fa 0x227e20f84488f3b 0x180a436c86d04d9 0x7c08946038c0a) (w 0x228e20f844a9143 0x14b42a748a58666 0xafc15781c8914f 0x16b630285ac9153))) (q (q (w 0x182231cc63907b1 0x18261928371102e 0x205e240847d0e75 0x14b40e482e70aa1) (w 0xaec3e3830e8a5b 0x7c0ee81808f8f 0x1d5e059875683bb 0x1fba3d4c0590f51)) (q (w 0x117c45247ef84e6 0x20ce1628832914b 0x822411c14f1045 0x15c40024209829e) (w 0x15a62b480048ae3 0x23a002c56f0009 0x172c0e1408f8b12 0x16262e681c28adf)))) (q (q (q (w 0x9320e1c5d10385 0x176c12645cb8bb2 0x17363118370849b 0xdc22e8c62506e1) (w 0x18ac1b845d98c52 0xe8631683a086e3 0x10822edc65d0841 0x196421046238cb6)) (q (w 0x13c634584f08843 0x1492312c6a10a49 0x1a8c29246298d4a 0x16ae35585aa8a4b) (w 0x13c21d0c6ab0741 0x18142d444f18d4e 0x23e302808e8b53 0x16d22f7c69d0bdd))) (q (q (w 0x1a742b745b58d3a 0x173634e85cc8adf 0x17a2210c69d0841 0x1a7c2b445e98d3e) (w 0x162634f85888ad3 0x16e22e8c69f0ba1 0x1a3430945b98d1a 0x182e33b860a8c0b)) (q (w 0x70a002c6770009 0x19242c141c38cee 0x161e32485868b07 0x1852306c6490c19) (w 0x19242b846138c92 0x176632485d88ae3 0x16ca2fbc5f90bed 0x17e42d345b38bf2))))) (q (q (q (q (w 0x16fe2fc85be8b4f 0x17b22c2c5f90b09 0x4e441045ed8bf2 0x185613987c08bf3) (w 0x1d82315c557105d 0x142c181462d82c6 0x19260b184348a17 0x19660b187c304b9)) (q (w 0x196e24084770e6d 0x197612582490bc9 0x19de131825f02c2 0x9b4436801d0301) (w 0x177c33086588d17 0x12740f085368cb3 0x5dc128826c8d1b 0x7441c187b08d3b))) (q (q (w 0x139234fc42f0862 0x81417546a18962 0x1a8e293880d0aa2 0x1a963a1831b0e79) (w 0x1c52353c2d50e51 0x1d22355c71908de 0x1c923b0c74308de 0x1d0a3e0c72108de)) (q (w 0x1cda3e1c73d08ea 0x1c7a410c46f08f6 0x1d12417c72108ea 0x14ca436c45d08de) (w 0x1a4c286468d8d1a 0x22ae01082688d27 0x72415ec2bd049e 0xc54187883303f6)))) (q (q (q (w 0x77408948338f8e 0x17240d541dd84e2 0xe440ef849c915b 0x13dc29a853704d2) (w 0x1e0c1ef48af89e6 0x61c0c485e49163 0x22ce29385508bcb 0x20ca45ac49f09ad)) (q (w 0x77c0c048338576 0x13ec134826b0042 0x9aa0efc53b0a6e 0x72215ec24f057a) (w 0xdc2117c239045e 0x137211cc3bb0782 0xdc23d3c41b0f4e 0x8bc35d48b787f6))) (q (q (w 0x1764339848a845f 0x1f9c3bd84168ce7 0x24c1ef48b987f6 0x22f61fd83d89177) (w 0x1f7a45fc3fb082d 0x1dc04248c187f2 0x2160e185ea80ef 0x51c37141c38552)) (q (w 0xe4429b48c38d7a 0x231e24184d4918b 0x23262fb852305b5 0x232e20f84a1088d) (w 0x1512466c3c10835 0x7b42a142d785ae 0x7b42a3454383d2 0x155c3cd48cf83d2)))))))) (q (q (q (q (q (q (q (w 0x1734338848891a3 0x235600a843491a7 0x235e1e485cd0c5d 0x91a0e8c1d10911) (w 0xcc225424782b6 0x7b40f3889e91b3 0x12c04e80dc83db 0x10bc32a869691b7)) (q (w 0x236246ec41f0a1e 0x167c34d48d98062 0xdfe1bf81d091bf 0x1c9246ac16511a9) (w 0x2112470c71d0ac2 0xb7a471c811012a 0x13ec29b48e58926 0x148c2a248e784de))) (q (q (w 0x155c39848e9859e 0x15843a448eb8aaa 0x10b2475c8eb0e6a 0xf441b348ed870a) (w 0x23c6241853291df 0x23ce20c83990a81 0x6aa47ac4930301 0x6aa47bc1650096)) (q (w 0x10d2440c0dd1102 0x90c35d48f982b6 0xb4418048fb8e4a 0xb14249879a91fb) (w 0x24062aa873291ff 0x239618888e509d1 0x240e10682150ba5 0xd6a482c55511fd)))) (q (q (q (w 0x1ec2404c4191012 0x17fc17e490791d2 0x1e741804909877a 0x8c417088a68f3b) (w 0x2392453c55b0476 0x158412183d1029e 0x239624f85408487 0x115c22882030391)) (q (w 0x14dc24984f90a56 0x14ac29a490b8a76 0x243e25a8458921b 0x72440984930a69) (w 0x244e3c784169223 0x24562ae82c70f91 0x173a48bc5530f35 0x8142bf45cf88fe))) (q (q (w 0x53c41182091036 0x8ec11881c88413 0x15fe47f82e08463 0x106240dc1070171) (w 0xda2411c0dd0ea2 0x65a1b5c36b065a 0x23fe22b84510406 0x1312455c8ab04d5)) (q (w 0x231448b44c5840a 0x24663298416918b 0x100448dc7c50dc1 0x1dec2a0491d87f2) (w 0xba42a7477b882e 0xb543ce491f8972 0x14042ac85149243 0x22ac47a82689247))))) (q (q (q (q (w 0x23d627984f70a6a 0x23f2492c3a7098d 0x1f641ec42118422 0xe5c22348fd8cca) (w 0x1432493c4190732 0x114a494c7830d22 0xc42027c451009e 0x194c34c492b83fa)) (q (w 0x142c880c6925b 0x24c609e870a925f 0x14ca499c0b304d5 0x1ac42a34935891a) (w 0x24e634084da926f 0x229e28284b1114d 0x1c223fac7f5082d 0x142249dc70508de))) (q (q (w 0x155c2b5492d925a 0x24fe2af8518927b 0x1d2a4a0c4011111 0x4f444449438eb2) (w 0xf1c43149458802 0x12842a34947844a 0x1c1a4a5c2d51293 0x22ba4a6c70308d2)) (q (w 0xed41b348f591ea 0x21f43038324929f 0x129c29187b092a3 0xf842a38545073a) (w 0x145a4a9c7590ec6 0xfe444449558a06 0x18e618d863892af 0x24da07fc13d01fd)))) (q (q (q (w 0x4e420c49378aee 0x1d2c3b7883e92b3 0x256e211843a8edf 0x10e24aec5590a2d) (w 0x157428b495f8846 0x140c211804e92c3 0x2f4060829a92c7 0x259e1b883e512cb)) (q (w 0x129419887b50741 0xfb428e43a18eb2 0x1e063c084468f6b 0x1dac4b043e387c6) (w 0x1404459476b891a 0x25ae18d87d292d3 0xd624b6c41f08be 0x21c41ef43598c32))) (q (q (w 0x107c22d842e92df 0x2236446850c92e3 0x1eea3d2c2730f49 0x1f2c12f49738abe) (w 0x25de19e845092eb 0x9c24bcc505097a 0x15324bdc27902ee 0x1fa4bec5050962)) (q (w 0xb0429d42338466 0x149c160853692ff 0x8fc3fc49818aae 0x5dc13982709307) (w 0x149c15f8534930b 0xa1428d49878932 0x17062e086669313 0x2c4089801901d9)))))) (q (q (q (q (q (w 0x133e26785468033 0x97a4c5c527123d 0x9aa4c6c6890bba 0x184075498f84ee) (w 0x154c4b449918296 0x264e09c830092d3 0x11440ca83af098d 0x123421d499588ae)) (q (w 0x205640a865e932f 0x14042a684c50aa1 0x15461f48988898b 0x262602b827f0371) (w 0x22624ccc2df0615 0x226619f84230326 0xc0a4cdc5271269 0x123448646938d26))) (q (q (w 0x2676211843c921b 0x145a4bac97507bd 0x88426d499f850a 0x268e34084d89343) (w 0x9aa345c0670d15 0x145a289c4f70a26 0xb1c44a49a584ee 0xf2c27349a78a4e)) (q (w 0x13a41d384e49353 0x262e2aa898a9357 0x13924d6c15b087d 0x24a41ec49af8976) (w 0x64c0db49b187f2 0x26d616682fa9367 0x10f2285c1430a15 0x14ca4dbc42302f2)))) (q (q (q (w 0x26e6293848d0aaa 0x23c228cc5530a31 0x14e2478c42d07f2 0xeac1a149bb87f2) (w 0x26fe22b8453137b 0x27060bb80ad04d9 0x3c24e1c06701e5 0xa4c17d468b8d16)) (q (w 0x271e2dc818c938b 0x9a24e4c1fd098d 0x1e8a4e5c177049e 0x8b427247a38452) (w 0x273629d881d096a 0x273e0c8822d0371 0xcb23b9c5030ee5 0x4bc41849d18046))) (q (q (w 0x11424e9c4011052 0x67c1ab44518a0a 0x11624eac8a50666 0x213a4ebc4b10a0a) (w 0x276621d843903b6 0x12343d6853309f2 0xb1c37149db8aba 0x112c0f9818a93bb)) (q (w 0x34c20c49df888e 0x200e0a0880293c3 0x278e04c80a70535 0x2796234847b0e89) (w 0x14cc0f082970391 0x197412f41e18a6e 0x197644683e4852f 0x98c1258017125d))))) (q (q (q (q (w 0x14d2446c3d704be 0xcea4f3c4f90582 0x176429249e9872e 0x237c28749eb87f6) (w 0x242406b48df81ae 0x27b61da84189213 0x106232ec0bf0cb9 0x13406e494f929e)) (q (w 0x5dc246895a93df 0x15ee2bd866e93e3 0xc3a0bdc17b10ed 0x14142b549f3829a) (w 0x161402949f58962 0x27e61c7832a93ef 0x2662487c191121d 0xaac4e54999829a))) (q (q (w 0xd2420942ab84e6 0x26a625b89a893f7 0x27f61c981e30939 0x3bc075806707d5) (w 0x23361ff88cc93ff 0xa9c192860b0bd5 0x178c3ec88288bd7 0x27ce13f89f29403)) (q (w 0x105a043c22b010d 0xe5c1f04a038282 0x281e18b895e940b 0xf72504c1410605) (w 0x941954a0b8f96 0x27461c689d0941b 0x261a1bfc4d106fd 0x15544fa49878aae)))) (q (q (q (w 0x1466280851893eb 0x13a451c45d1145 0x15743b5404f8a06 0x269e2aa89a68ed7) (w 0x232a4e0c2791381 0x117446e48cb88b6 0x231629388c491bb 0x185209ac1350421)) (q (w 0x4e449042118aae 0x156e2ad857e8c2b 0x115622a84f508b1 0x270222cc50112b9) (w 0x154c462457f84a2 0xe861dc83a0918b 0xee61b4802306d5 0x248623584770e7d))) (q (q (w 0x2600380091035 0x1244f188b707b1 0xd541ab83bf076e 0xfec1ff8370877f) (w 0x207e20f881e9037 0x44a449c8931299 0x98245bc53b13fa 0x1f2c131494d82d6)) (q (w 0x14d41fc829d07ba 0x100c3e247cb8a66 0xd7c271495d8a52 0x229631a88a49383) (w 0x21cc32a89d50861 0x20fc31986370fca 0xe3c29d49d5883e 0x10ec1c68a0c871f))))))) (q (q (q (q (q (q (w 0x12343b5843913fb 0x283e4f1881a8ed7 0x35a508c83f07be 0xccc223475f8ebe) (w 0x124c162853a888f 0x25fe2ab897e858b 0x1c32499c2791265 0xcdc4074a1388ee)) (q (w 0xf941f080bd142b 0x21f42c580a8942f 0x162e13c89fe8153 0x5ba50cc33107c1) (w 0x11d439d41cd839a 0x2032410c8210e82 0x7cc26d4a1b8aa6 0x19843164a1d83ce))) (q (q (w 0x1df441b4a1f8afa 0x1aa635485469443 0x10bc1c184870f61 0x14842a043838862) (w 0x289630b833a9447 0x289e20c837d082d 0x1c8a514c3f5081d 0x28b628d8a2b8a06)) (q (w 0x1d12517c81b1111 0x192a518c4a50952 0x4e43ca4a339286 0x1c8a51ac2d510f2) (w 0x28e63908a3788ba 0x45c08c802f0535 0x25e0508103012e 0x3e408b802f0231)))) (q (q (q (w 0x169c04b809913c6 0x1064513839906e2 0x194c2fd85ab082e 0x1f9c2a381390c02) (w 0xbf416a85450a46 0xbe51a82d50272 0x1ec204bc5bd0315 0x106451388d70436)) (q (w 0x1ce03981188143 0x6ea081c0c507c9 0x180c17e411780ce 0x4e416a802f0d66) (w 0xbf643e85808437 0x9844a6816300aa 0x5b42b885b080ab 0x21bc02a81a1001e))) (q (q (w 0x1404394400f813e 0x62a0d0c51700ab 0x286a1ccc4ff0b72 0xf0c26d45818a02) (w 0x13c44f583dc8fcf 0xfec444487d8f06 0x1a242a3862493d7 0x15c07946258ec6)) (q (w 0x25ae20f896a946b 0x28ee28085030e8d 0x28f624883cf09c5 0xede1db833106a9) (w 0x6e134801b10ad 0x101a1c7c38d071d 0x215e29a853b0a52 0x28fe0dc801d0369))))) (q (q (q (q (w 0x1d7a520c85908a9 0x2a2521c131017e 0xc6440740a98116 0x2044302833a948b) (w 0x291e04f88908c0b 0x1a1206cc59f01b1 0x17042174a4985da 0x289614d8a248b83)) (q (w 0x3aa3fdc7fb0875 0x141449e4a4b8162 0x29364418450927b 0x1f82527c03f0689) (w 0xbd420c47e187f6 0x294e441836694a3 0x29560e981d5085d 0x185a52bc25104d1))) (q (q (w 0xc6c40f4a598536 0x29760b081aa94b7 0xc0217ec2fd00a5 0x13dc1344a5f8282) (w 0x298e40d841694c3 0x27524a1c9430c65 0x19a444f4a6588da 0xd441f04669904a)) (q (w 0x1f9422343518666 0x1064510864b09d6 0x111e25083c308ca 0xf7c510c323142d) (w 0x29a6276883694cf 0x1dec32b84ed1109 0x15c42de477b882e 0x29ae0ad8262910b)))) (q (q (q (w 0x1ec2536c3c30825 0x20da537c487090a 0x29c61998805900a 0x6aa254c4a90a81) (w 0x10c2539c15f042a 0x136a53ac1650646 0x7bc0d44a77894a 0x223c067889094f3)) (q (w 0x29f611c841894f7 0x174a53fc3170fc5 0xdc2540c2d3059e 0x16fc0c54a83873a) (w 0x162e059858a950b 0x128441b84eb0891 0x292e02d8a4a8893 0xd92543c3bb1035))) (q (q (w 0x2a2618b8365876a 0xf84545c0330151 0x143c3478759111e 0x340b281aa951b) (w 0x2a4600b81aa951f 0x151a52cca5913d1 0x2a4e192860d1502 0x934148828b05f5)) (q (w 0xc7c47683d88517 0x228c1ce84ae91db 0x74446e819d113e 0x6760f686750cf2) (w 0x227c0d2815f10b5 0x12be3ac8a1683db 0x19e625885051019 0x1064406c9e907c1)))))) (q (q (q (q (q (w 0x259430b83710e9a 0x5041fd88df0182 0xf7c1c0831b0646 0x1d64348878307ba) (w 0x143c34c86530d1e 0xe5c1fd88109147 0x10641f08a27082e 0x30454ac84511bf)) (q (w 0xf9454bc1410eb2 0x1a64329868f0eb2 0x228c04a809d0a1e 0x1f863f0850e9147) (w 0x1a224eec2bb13b9 0xf5c1f88431048e 0x24c34886610d1e 0x1a6432989dd082e))) (q (q (w 0x1f8404d80cf0a1e 0x107c53a88ed095e 0x19843c1868f1146 0x223c060850f0d22) (w 0x14e44638730848f 0x1cd639a85271202 0x277439a82e30e51 0x34c4678a788e6b)) (q (w 0x151c20c852305b6 0x1cd61fc87350a82 0x172445187e18802 0x1a6432987630d36) (w 0xf7405f86970d02 0xe741cb85690be2 0xf7c18d8323144a 0x2f406086910f06)))) (q (q (q (w 0x1d641f08247111e 0x632480c50f0d1e 0x27760d381ab03ce 0x206c1cb839d0e69) (w 0x194c3b1869b0b92 0xf8434b86810d32 0x2fc287868f0eb2 0x27a420a4735911e)) (q (w 0x1e0c4518735107e 0xf8434c86530d22 0x185c067809b0eb2 0x15a434785f112ca) (w 0x91c48080bd013a 0x26e287888f0182 0x69a123c9651035 0xc8c1234735806a))) (q (q (w 0x1bfa451c3dd07be 0x23242a3409b8136 0x932464c81b0a82 0x2774344816f037e) (w 0x259c2db85b107e2 0x15c42ed80510662 0x2f44b289510ad2 0xe043ac83e10182)) (q (w 0x240628f8540849b 0x269c3944a798a72 0x269e39086e10e4a 0x254454cc14111b5) (w 0x2a641264a9b8666 0x1d641f082551536 0x1c741c080c1017a 0x17242cf83dd07be))))) (q (q (q (q (w 0x1a3c34887830d36 0x105254cc88f0a1e 0x6f40c64a9b86f6 0x27740e6816f0352) (w 0x2740678a9482df 0x1a64329809b1532 0x1d6444780c1017a 0x23220e6c50f0d1e)) (q (w 0xfe43bb872905e2 0x5c0d38187088a 0xccc19b89510022 0x2f43b1869b0b92) (w 0xf8444780bf0182 0xf7c1c0868f0eb2 0x143c348878307ba 0x27a41ce87e09193))) (q (q (w 0x16e430985f30676 0x4400b89dd0b7a 0x954464824d063a 0x194c3b1869b0b92) (w 0x30434b86810d32 0x1d641f0888f017e 0xf741ef82f10d1e 0x93628786910f06)) (q (w 0xcdc34c865314c5 0x16dc2b885b102de 0x95434d85c90ad2 0x143c347875907c2) (w 0x27406780d112ca 0x2f406081cd049a 0x1a2204dc09b111e 0x16c40b741cd8a4a)))) (q (q (q (w 0x9362b485710b6e 0x25422d8c7770e51 0x3722f9c011069a 0x4406e46138282) (w 0x26e04d86fe8fc3 0xa9a464c5e510d5 0xe5c20c4085810a 0xe5c4f089dc94c7)) (q (w 0x15a440d85b7142e 0x1724191816312ca 0x2f434c86530d36 0x1d641f0888f0182) (w 0xffc1fd83df0d1e 0x1a443c1809f07ba 0xcc41b849e18a1e 0x30405e896512a2))) (q (q (w 0x73c0f38084952b 0x98c0d381ab0492 0x50454a801710de 0xffc4f085f301ba) (w 0x27c1ee83df07f6 0x2f4060870f1052 0x17242cf888f07c2 0x1a443c1869b0afa)) (q (w 0x26c287868f0eb2 0xa840b38262810b 0x151c1f88a828137 0x15c40b3ca810a8a) (w 0x2a0e17a887893c3 0xb6a042c0850dfd 0x29cc5404a958bee 0x6340af81a49533))))))))) (q (q (q (q (q (q (q (q (w 0x23a42de81671206 0xa2c110819c82cf 0x1a2404685710536 0xbea145c7e5083e) (w 0x7040de81ef0552 0x14c10f81a5031a 0x16fc2c2842713ba 0x184430b86890bd2)) (q (w 0xa2c512833b011a 0xae40ee428b8066 0x5ba154c2750166 0x173440885af0b72) (w 0x16bc2df816e8573 0xae219dc4210bb6 0x23419d868907e2 0xcc440742b9849a))) (q (q (w 0x16cc0b7433b863a 0xc94303860f0b6a 0x109e14d89e082df 0x1f142b184e106c5) (w 0x1b0c16383f91376 0xbdc2a344e18802 0xe5c1ce82f78832 0x158e474820d0f62)) (q (w 0x16be19b81870f61 0x151c16989c709fd 0x6a42d78605073a 0x1c744748a730ac6) (w 0x194c3b1869b0b92 0x1d641f080330d32 0xfec447850f0d1e 0x158e10a85628bb7)))) (q (q (q (w 0x161452a850b00a5 0xcdc0f6881b0b5e 0x198434d85c9083e 0x143c34787e50d22) (w 0x160c0b3450b87f6 0x50c16980530b0a 0xe5c1ce84190a8e 0x23a42b1850b0c0a)) (q (w 0x1d8c34d85c90e3a 0xf8401986990ca6 0x223c287868f0eb2 0xc8c1c085db07f6) (w 0x155448d40538636 0x1ca439285270e52 0x2712285c22102cf 0x17641458525051e))) (q (q (w 0xe744d081668517 0x1c74285828b072e 0xa2e147868882cf 0x1a6c2e4860302cd) (w 0xe041fc86970d02 0x143c347875907c2 0xc8c20083fb111e 0x21438780530636)) (q (w 0x165400180c680a7 0xe740b3c81b0c12 0x1b3c270851f0a82 0xcc1978381062e) (w 0xae2270c53d07f6 0x1d2c18e8331069a 0xae601983810eb2 0x59e1fd838102cd))))) (q (q (q (q (w 0xc940b789f70c1d 0x5bc0088a9082df 0x1d341cb84190286 0x180c2b1880702ce) (w 0xae401986990ca6 0x1d641f0838107f6 0x1a6c2e4868f0ec6 0x149638e888f0a1e)) (q (w 0x6ac10f82210791 0x18bc008801712b2 0xe042e6860902ce 0x26844d3456387f6) (w 0xcc2b18397073a 0x1da421c45838802 0xe7438b89a10846 0x158c38a874d072e))) (q (q (w 0xae4292871d0b06 0x1a6c2e4808500a6 0x1a5c34086990ca6 0x1d641f08033062e) (w 0x14e447850f0d1e 0x1a7a292c39d0c09 0x12ac42d81ed02be 0xb6a0afc41f088a)) (q (w 0x57c44f8547030e 0x23406186890a46 0x18142fb829b083e 0xcc3b187e51036) (w 0xaa4370415f87f6 0x57c1cb8419025a 0x10041fc875907c2 0x1b2c387842505e2)))) (q (q (q (w 0x198434d85c9010a 0x1a3c34c86530d22 0xaa20afc88f0a1e 0x1ddc37641ed82a6) (w 0x260436f41ed83da 0x7b42c1c71b0553 0xc8c18d815f0d96 0xe041fc8085084a)) (q (w 0x9120afc0530802 0xb6c2b081d903ca 0xa4c53c830f0616 0x150403d812d059a) (w 0x17bc0b784190a8e 0x181c3a68397073a 0x254419286090186 0x1ee1f082f10066))) (q (q (w 0xc2c0b7c1530dc1 0xe742228604848b 0x82c12282cd0a8e 0x4400b81ab034e) (w 0x1b2c15d827500f6 0x1d8c38783e10066 0xfe42d8407b8eb2 0x57c15c807b0b06)) (q (w 0x1724447808500a6 0xf8434c86530d36 0xfe4287868f0eb2 0xf7c20083fb0702) (w 0x143c348878307ba 0x1ee1ce8a7880a7 0x57e38e81ed0d95 0x14ec473848311f1)))))) (q (q (q (q (q (w 0x3400981aa83db 0xe5c1ce84d4848b 0x83e10784fe8573 0xb6e0ae82a104c5) (w 0x98c0d582f310f1 0x109c008801704c2 0x109e1ef82db0702 0x73e0ae81cf04c5)) (q (w 0x13fa16bc52305ad 0xdc22c1c1cf119e 0x151c2a2839d0a42 0x13bc52a85f28b0b) (w 0x57413082630356 0x160c2c282d909fe 0xdfc0d542d985ae 0x5418d824c86ff))) (q (q (w 0x98c0ea8488849b 0xb622c1c1630c5a 0x198434d857d0b92 0xf741ef83810ec6) (w 0xa6c42286910f06 0x1a3c3ac83e10066 0xcc497888f0a1e 0x143c347875907c2)) (q (w 0xccc4ee42d9911e 0x92c16c45cd869a 0x15f40b1832304c2 0x1a443c183df0d36) (w 0xff415345db8a1e 0x16e42f389dd0b5e 0x79c0e784ff0ade 0x98c0d381ab0492)))) (q (q (q (w 0x17240b0801104c2 0xf84019869b0afa 0xe04447868f0eb2 0x1a443c183dd07be) (w 0x4bc49743fd8a1e 0x179e045870b0146 0x17442dd874d13b9 0x27722c6c58d0b22)) (q (w 0x69c27f85af0b72 0x16ee08a84188b23 0x1d2c22288d70a8e 0xe5c2dd44458e9a) (w 0x16fc2e885bb8b0a 0x85c22289dd0b6e 0x31c16b85910432 0x22f446783ff0b1a))) (q (q (w 0x4c12281a707b2 0x179c546800d002a 0x1a443c1869b0b92 0xcc3b186990ca6) (w 0x1424347875907c2 0x214029888f0116 0x1d343a586088433 0x148c1448544848b)) (q (w 0x2a040f985468513 0xd3446782a70352 0x18142ec87b10bda 0xa241ff83fb1036) (w 0xcc454985ea83e7 0x91414481f3073a 0x57416c824b04be 0x1a6c2be85c902c2))))) (q (q (q (q (w 0x223c3ac83e10066 0xffc1fd83df1052 0x1a443c183dd0bb6 0x7ce284868f0ec6) (w 0x92c21383fd05b1 0x17241ee81f304c2 0x1a443c1869b0afa 0x1d641f080330ec6)) (q (w 0x7ce44785090d1e 0xa261ff85bb1035 0x104c08a837b0b09 0x24bc14483d9082e) (w 0x7cc053809913c6 0x1a6432986910f06 0x1d641f080330ec6 0x86444785090d1e))) (q (q (w 0xb4417d41f3810a 0x92412b84ff1206 0xcec31183f10d12 0x21142b889510666) (w 0xe040b08163125e 0xbf40d542198066 0x16dc48181350b9a 0x21142b4857109fe)) (q (w 0x31a09ac033125e 0x15cc1b783f300e6 0xbcc17c85910b0e 0x6ac0f38903043e) (w 0x92409a8011034e 0xb6c10c826104c6 0x188a039c0330702 0x4d619883330bb2)))) (q (q (q (w 0xcc409a85d90399 0x1b84160871c839b 0x87e1c2848a8433 0x10fa107c217041d) (w 0xbf40d34217891a 0x211427f820f03ce 0xb6617e89dc85a3 0x936199834d0499)) (q (w 0x7c60f781f10231 0x6940f581e90231 0x7a62d685c903e2 0x7ae2f282d10349) (w 0x25420f8c4d5044d 0x89e1ee83df0702 0x97a1a6c9fb07b1 0xcec12581cd0516))) (q (q (w 0x206c4f183df026a 0x4d619883fb07fe 0x194c34d857d069a 0xcc34887830d32) (w 0x1a3c3ac888f07c2 0x108431241cd8a1e 0x181c305829f05ea 0xe74192825f0832)) (q (w 0xc125874d072e 0x172430180730ac6 0x194c34d857d0b5a 0x1d641f080330d32) (w 0xfec447850f0d1e 0x1ce0e683d707fe 0xa2e4a885f314b9 0xa3c34482450c45))))))) (q (q (q (q (q (q (w 0x18340ae85ed054e 0xc9412f82610c1e 0x9163ac80030496 0x69c12481e70b21) (w 0xa2c0b081cf04c2 0x1cc12289510be6 0x1a6c2be85c907ae 0xcc34887831052)) (q (w 0x143c347875907c2 0xffc1fd81cd111e 0x73e09c892e80e7 0x1a64329824591be) (w 0x22c053828b908a 0x1a3c3ac83e10066 0x912147c88f0a1e 0xcc04580a7108a))) (q (q (w 0xa3c1ef424587c2 0x143c348878300e6 0x6940f4818c851f 0x1724124825901f2) (w 0xa541498118834b 0x16b40d286890c52 0x9640e08624834b 0xbf40d481ab031a)) (q (w 0x24bc0d28115026e 0x21142d180050b92 0x188c04585690b6e 0x15c43a6839d073e) (w 0x1d641f080330116 0x96410782d8822b 0x15a42db88450492 0x87c09b81f0834b)))) (q (q (q (w 0xa4c0df81c10232 0x6943448629052a 0x21142eb8675125e 0x45404585710c46) (w 0x1d341cb839d073e 0x29c4f1828f1036 0x17241fd807307be 0x1a5c340869b0b5a)) (q (w 0xcc34887831052 0x143c347875907c2 0x104a039c1cd111e 0x22c053895106f6) (w 0x194c03983dd07b2 0xcc34887830d32 0x143c347875907c2 0x2140f981cd111e))) (q (q (w 0x1c544dc871880e7 0x88428581158e36 0x3400985c90356 0x2142868a8d0d36) (w 0x14c20083f903e6 0x16c438741a580e6 0xfe40d280730e3a 0x4bc54d41a583e6)) (q (w 0x22c126892f12a2 0x545468033002a 0x1d6432983d907c2 0x1a3c34c85c90f06) (w 0x143c447869b0d22 0x6940398053010a 0xf8400a8a8a80e7 0x1a3c3c1875907b2))))) (q (q (q (q (w 0x696284888f0d22 0xaec0d4c8950e49 0xf8401985e6837f 0x1a3c34c87590ca6) (w 0x160a0e0c509111e 0x19d441289e9143a 0x7ac2e982d10c2e 0x92c124829b0ae2)) (q (w 0xffc191831b03aa 0xf7c316826104c6 0xa2a0e6c16307ba 0x1a3c3ac83e10066) (w 0xb620f4c88f0a1e 0x75424484db0446 0x19641cb839d0662 0xf5c40d8649103e))) (q (q (w 0x16dc4f1867507fe 0x73405380990ad2 0x1d641f0888f0066 0x1e0c34b86810d1e) (w 0x198434d85c90afa 0x7c60b1850f0d22 0x6760d5819d13b9 0x1ca429382190a69)) (q (w 0x10544f488dd0906 0x24bc0ce82fd026e 0x16dc30b81630b92 0x7cc47580330ad2) (w 0x20a434c86530fca 0x29c04c81e913c6 0xf844478033039a 0x1a5c340868f0eb2)))) (q (q (q (w 0x198434d85c90afa 0x7c41ec831f107e 0x143c3488783010a 0xdfc46e419d80e6) (w 0x104c1e389e905fa 0x58c0f8883f033a 0x26405386990ca6 0x7344f186750c2e)) (q (w 0x1e0c33086970d02 0x1a6c2e4857d0d22 0xf84019808500e6 0x223c287868f0eb2) (w 0x19c42da818c833b 0x7360f3803303a2 0x1c740af897f0e35 0x120c0e682210dc2))) (q (q (w 0x29d446a81a7083e 0x2a340068013151e 0x2141fc83ff0802 0x14c039842503e6) (w 0x1a6c2e4888f033a 0x1d641f086910cc2 0x2a320afc50f0d1e 0x57c1ec83230382)) (q (w 0x6740298073010a 0x14e28786910f06 0x1ce18c83350675 0x69a0afc02d0e69) (w 0x57c1f380310052 0x67614e89b482bf 0x98a0d3c2570d11 0xd5a0e0c15d054a)))))) (q (q (q (q (q (w 0x10e20e6c3350092 0x1cc51241d189f2 0x12640bf41e7802a 0x7a6045892e82ff) (w 0x1bc20f8c22109b9 0x66c02941f3828a 0x14c04286c680a7 0x53c0a486b6810b)) (q (w 0x8d4170414f9186 0xc2a111c30f062a 0x135a126c2df0f46 0x93c3d142578d02) (w 0xaec138826b0422 0xa2e2ad87b68423 0xb84147c7a30625 0x155c11182bf055e))) (q (q (w 0xaec2ab828a8527 0xa2c3f7849c8517 0x2344111839101c2 0x155c15d87770422) (w 0x1e8c3df421184fe 0xaec10882ab130e 0x6ea108c27f0aae 0xa5613f899902e6)) (q (w 0x10ba152c91f0a59 0x27c36542a7883e 0x18447742d18e1e 0xb6618b86bb10aa) (w 0x36c14d802d07cd 0xc2e0a0809512ca 0xc6610e848709b9 0xd3614f82a10ba5)))) (q (q (q (w 0xd5e36a809f0e31 0xdbe38a809f0da1 0x3ec0e4806f0015 0x1be089810f01fa) (w 0x1ada07dc8290dcd 0x1ae20a5c1450296 0xdfe0a586db02a2 0x2672185c09d0615)) (q (w 0x8ac03f438582ee 0x434089811f103a 0x8dc0e4406d80da 0x2074037407f845a) (w 0x97c14f887c80df 0xc8c20f88450496 0x1c7208fc78307be 0x9cc38e422b8526))) (q (q (w 0xe7e04282378e1e 0xf9e096892d082d 0xf9c042839f0455 0xcc53d81ce873f) (w 0xf641f08417002a 0x22c3c187590ca6 0x2244348868f0d32 0xe7e1cf8509111e)) (q (w 0xf9e1fc87770e39 0xfe41f382a90e21 0xf7a154c39f0802 0xc2e18589650fc2) (w 0xc2c20c83971035 0xf84365814107cf 0x167c3c187590ca6 0x1a6c348868f0d32))))) (q (q (q (q (w 0xe7c1548509111e 0xe7e52386ca8553 0x285c30b89e90831 0x4b406e801112ca) (w 0x2f41f080c10676 0x1d6432983df0456 0x1a64447859f0f06 0x143c34d86910d1e)) (q (w 0xfec04286cb013e 0x8ae154839f07fe 0xd9219dc9810dc1 0xd9606e8419008a) (w 0x19406e813f0d79 0xcec3958369008a 0xf8418b8073065e 0x167c3c1875907be))) (q (q (w 0x1a6c348868f017a 0x1e2c287888f013e 0xfe41fd84010456 0xfbc0428053073e) (w 0x7a2115c2a90a0e 0x4e40f4433b814e 0x194c4488417014e 0x1d641f080330d32)) (q (w 0xe7e44785110d1e 0xc5c1a483630d9d 0xe5c40d89e30fc6 0x141c1f78419076a) (w 0xda21b1c3e1065e 0xc6c09a43f180ca 0xfcc1f886ce87e7 0x1ad419d87e3062e)))) (q (q (q (w 0xe7c1b181390286 0x15f428383ef010a 0x1e0c34c86530d36 0xf84019832f0d22) (w 0x223c288868f0eb2 0x291a042c2a90456 0xf84042814107ce 0x167c3c187590ca6)) (q (w 0x1a6c348868f0d32 0xaa41158511111e 0x105c09e81a4810b 0x14c37f41a587ba) (w 0xea41d5854c8457 0x4b44ff42a9868a 0x24c329841706c7 0x141c28488910d32))) (q (q (w 0x15ac1d7840e8757 0xeac11543e79166 0x14c3c5888f0176 0x5bc14943fd819a) (w 0x14c37f80cd0f16 0x10641e386bc82df 0x1c72149c12d02a2 0x2141fe840102de)) (q (w 0x223c05d83aa82df 0xcc41f98a108757 0x7f44094135826a 0xf3c51e853509d2) (w 0x102c1bc43f38922 0xe7c0d243fd8812 0x1a6432986910f06 0xf1c35d41a58a12)))))))) (q (q (q (q (q (q (q (w 0x5441d68724882b 0x1f142c58555025a 0x2ec38785270a0e 0x194c02986ff0dc2) (w 0xfe444785090d32 0x3340b781a50802 0x50c41e43ad810a 0xd9c0a189ec8843)) (q (w 0x266c033831705b2 0xb6638f87250aaa 0xc5c1f0832f129d 0xf7a213c78307be) (w 0x1e0c066824505b2 0x1a6432983e1065e 0x1a443c1813507f2 0x223c019869b0afa))) (q (q (w 0x1424347875907c2 0x3340b781a5075a 0x59a16cc22b010a 0xe743028811023e) (w 0x104444682f909b6 0xffc1fd80330272 0x109a08fc78307be 0x91408f871f00ce)) (q (w 0x1e0c09a86970d02 0xcc34d857d0d22 0x1a3c3ac83e1111e 0x21406681a5075a) (w 0x1a6432982d90456 0x1b2a042c16f0a12 0x2dc005411f9056 0x2a05bc6c3015e)))) (q (q (q (w 0x18402d86bf0afe 0x5c113413580ae 0x916191880e82df 0x206a042c0850e51) (w 0xb660a084170616 0x289c4b2839706e1 0x33c04e8419117e 0x223c17cc6cb019f)) (q (w 0x1d641f086990ca6 0x115a185c5090d1e 0x1c8c27e824f10b2 0x5c41918a1704d6) (w 0x261413887a10e42 0xeb6365871d0576 0xda2213ca210e41 0x1d4c057800b00b2))) (q (q (w 0x1c7415d83170dc2 0x141c1f783ad0e3e 0x1d641f08033065e 0xf7c1c0888f0d1e) (w 0xc2c1ee840107f6 0x8dc28486910f06 0x259c36542378456 0x1d6411b8a19063a)) (q (w 0xfec1ef83810d1e 0x1a443c1830b07ba 0x49a11bc70f0a12 0x93201cc1290072) (w 0xb7c01c40fd81fa 0xb34095403981fa 0xaec15b87ba824f 0xfe424182c28253))))) (q (q (q (q (w 0x15c06580ea8257 0xade11a82de849b 0xeaa161c9f3062a 0x1db411581530c4e) (w 0x1b82185c23700a6 0x223c20080bb0b16 0x1db418585070756 0x8de115823700a6)) (q (w 0x63e0c780570365 0x13920d9c2370e39 0x1c3a11bc7190ed2 0xc7452241b38366) (w 0x1c043d581348617 0x4c40480c7078a 0x1654078812d001a 0xfac4ff80a907ae))) (q (q (w 0x22c49881a51036 0x1d8c34886610a0e 0xcc05d86990ca6 0x9e4066888f07c2) (w 0x1d6450c83470456 0x2140d985090d1e 0xd241b18418801b 0x1e0c283800d07be)) (q (w 0xf8434c86530d22 0x2ec284868f0eb2 0x361158279111e 0x2cc09ac9310dc1) (w 0x1a64329800d06c7 0x1c82006c1b30a12 0xeb617f829d12f6 0x13ac08c843100fa)))) (q (q (q (w 0x1c0416a80f90792 0x31c2d386311296 0x163c40d85d10c0a 0x4c20c88df072e) (w 0x27fc05483d7025a 0x24c40d283ff07f6 0x16b430185070116 0x194c34886610d36)) (q (w 0x2ec3b188e90d32 0x1a3c3ac83e10066 0x2140d9888f0a12 0x341158279019a) (w 0x28452a82fe8027 0x107c2a384ab10b6 0x14fc0c5889e80fb 0x252403e40a985a6))) (q (q (w 0x23420f84f10152 0xe0433080c702ce 0x2841d6408d87f6 0xb542a3807d0956) (w 0x16e4302808d1296 0x106446f83970b1e 0xe041fd89ff025a 0x141c009889107be)) (q (w 0x1e0c34d860300a6 0x194c3f286910cc2 0x2ec3b188e90d32 0x1a3c3ac83e10066) (w 0x2140d9888f0a12 0x341158279019a 0x142434c865306c6 0xb64365400d8366)))))) (q (q (q (q (q (w 0x1a443c186990ca6 0x2864447869b0b3e 0x6cc284868f0eb2 0x107c4764013801a) (w 0xf7a03ec6610f06 0x194c348878305f2 0x1d641f0888f0d32 0x23600685090d1e)) (q (w 0x7a2050c65d0d95 0x541eb80a11406 0xf8401986990ca6 0x223c284868f0eb2) (w 0x286046800d0366 0x1382054ca97125d 0x141c00883230c26 0x197405e80a905e2))) (q (q (w 0x28444883ef0d96 0x141c0068013011a 0x194c3b1869b0b3e 0x1d641f080330d32) (w 0x6cc44785090d1e 0x1ba006c70f010a 0xbea009c1910326 0x129c26b408d8a86)) (q (w 0xccc42e83e08143 0x24bc14d82888153 0x27c04c80a70066 0x1d8c32983df07c2) (w 0x1a3c34c87830eb2 0x214284888f0d22 0x12340e840c7801a 0x5b413041a5926a)))) (q (q (q (w 0x24bc2d982a10496 0x14c4ac881b111a 0x1a6c2be83d7001a 0x223c01986990ca6) (w 0xd2450c831b063a 0x1424347875907c2 0x2a0442d854682db 0xa84017888c8367)) (q (w 0xcdc1c085d90366 0x294412f402f8066 0xe742a0854709da 0xfec0178605072e) (w 0xbe1c083d711d2 0x1cec37285611305 0x28d400541b38e56 0x86404481530032))) (q (q (w 0x10041f080730dc2 0x1c741f5875907f6 0x5b434780bb0f12 0x141c1a38509111e) (w 0x33406383f900a6 0xbe019802e8033 0x1c7447089830e49 0xe544e4845482db)) (q (w 0x1c8c30287a90326 0x2a12115c32f0e3e 0x2524224881b03de 0x5b4264822b066e) (w 0x27fc05880ab0016 0xbc3c4871d02a6 0x1d8c32983e10066 0x2ec2be87590fca))))) (q (q (q (q (w 0x1b8434d868f0d32 0xfec2008509111e 0x14c28380cd0032 0xe0400680850a7a) (w 0x7bc0c54019818e 0x4fc1f886ba805f 0xfec039871f06ca 0x2f41f0832f07de)) (q (w 0x223c2cf87590ca6 0x143c34d868f0d32 0xc5c1eb80190d96 0x1e2200cc507018e) (w 0x1b2c02983ab073e 0x1bfc0068019148e 0x1d8c2a0400d80a6 0x14e42f84da8033))) (q (q (w 0xf82039c3ed0a35 0x15dc32983e5019e 0x31e18583de810b 0x153c15484df06cd) (w 0x1ac422440cf8ab2 0x62e32185770cda 0x232a0f7c3e91385 0x5cc43b422b8c6a)) (q (w 0xaa625a84528513 0x1fd216cc22d0375 0xcbc54442f98272 0x20fc1e1879685ff) (w 0xcde02b800a863b 0xcc61d0833106b1 0x7221a4c2c70cc5 0x21dc0e443598932)))) (q (q (q (w 0xe06006872686c7 0xd8a1cfc33f0771 0x7e440989cb112e 0x19c0ddc1b70376) (w 0x93c499436382ee 0xdb21d5c2b10392 0x1040cc43ad865a 0x6dc13681f90772)) (q (w 0x13dc1f48067022e 0xeb208bc5510a06 0x6661b583730746 0x1c74392813d088d) (w 0xeb638f86e10e46 0xc76200813d0639 0xee63a286e90e5e 0x1b8438e831d0e49))) (q (q (w 0x2054216431d8e3e 0x1bb42a985330906 0x20fa1e4c3f90802 0x107c19983c90ee2) (w 0x26fa1e4c31b0772 0xfae0c881b700ae 0xfac1d683c90e79 0x13ec4b085170aa6)) (q (w 0x9b440982bb09ee 0xfc61a482711136 0x1c94199822b07bd 0x8ae38f872310aa) (w 0x38c12787a30629 0xaec49f855f04d2 0x6dc0c9800a885b 0xeb4222c44f01ca))))))) (q (q (q (q (q (q (w 0x2b41a48961085a 0xb644094489816a 0xeb42ae851d01ca 0x12242818a610576) (w 0x1d2c1dc42d98692 0xc6c1ef86330eb2 0x1b944a2872a875b 0x10b42228093075a)) (q (w 0x2d4056834912c2 0xf2403f818e875b 0x2c15d82b31026 0x14042818a610e7a) (w 0x2d416c83ad09e6 0x63e1a483f1015a 0x1d643a583eb0e7d 0x4f41e1841b0c96))) (q (q (w 0x1cb44b087410802 0x9b415d881309ee 0x1b9c39b82711136 0x26cc39f42d98692) (w 0x4f4519841a875b 0x10b43a0872d0786 0xd24373840112c2 0x2d40058057075a)) (q (w 0x4f439643b9815a 0xee453082bb105a 0x15c20083ad0666 0xb6405680b50016) (w 0xd240c787370dce 0x10c44348864831f 0x6e216cc41f0666 0x114c4df81fd00ae)))) (q (q (q (w 0xeac499819109fa 0x145c2af831d058e 0x1c941e182d90e46 0x15e4b0871f10aa) (w 0x64642987d10d05 0x107c19988150861 0x127448b42d98636 0x23f421843ab918a)) (q (w 0xee63c2883e875b 0xc621e4c4011262 0x197c33089530cfa 0xfae3c28a6c8633) (w 0x56c02b43f1907e 0x106e1c0818f02e2 0xb6439783c90dd1 0xaec1c0850302b6))) (q (q (w 0x106c38f87a1058e 0x13a16cc381031e 0x25ac39143c991ca 0x24c02b871f0a06) (w 0x63c0b8815b05b2 0x1e3453640578702 0x15e02b8720831f 0x9c444d85310875)) (q (w 0x6ee0bb81ba85b3 0x15fc0dd805b066d 0x1ba202bc05700b7 0x100433686eb1196) (w 0xcde1f0882d0c86 0x1a0432683b50f4d 0xc5c31b878306da 0x107c20087d307ba))))) (q (q (q (q (w 0xcdc3a388670dda 0x1a5437343378aba 0x2cc133812d066e 0x1a2c079820b0126) (w 0xd14020803f0372 0x5d41b58199065e 0x6ec28e811702b6 0x1dcc27984f70a02)) (q (w 0x15c2a8806707d2 0x364323403f8702 0x15e16381908083 0x8aa06cc55d0a39) (w 0x110422380a901aa 0x1ca406c8725145a 0xc6c36583ed0a32 0x1c8438f803f0702))) (q (q (w 0x10ec01189f881ab 0x13d427b826d087a 0x3540bb80730047 0xd9a039c03f0702) (w 0x24941b980d5865a 0xcfc22a81fd1392 0x64602c81930f52 0x1e941fc812d1111)) (q (w 0x14042a987dc8457 0x9b601f86ca84cf 0x9c412781710391 0xac6158817184d6) (w 0x15c439180970891 0x258401381910e4a 0xac43d0800b03ca 0x47c16387530f66)))) (q (q (q (w 0x19bc049853d0336 0x25404e80850d62 0x140c4b08190812f 0x16fc19789de866f) (w 0xc5c1da881b06ce 0x192c1ef8419124e 0x190c3ac87830cda 0x2a044a9441b8c7e)) (q (w 0x25bc319816911a6 0x176419183df0fa6 0xffc20d874d142e 0x5a620f814113d6) (w 0x16419b87231112 0x1d4c3d9800b004e 0x1c844a286e1058e 0x25c0a0853d0336))) (q (q (w 0x14da013c2670e52 0x145c27988af0456 0x8ae38e82bb0abe 0x25cc19bc4f30a2d) (w 0x25c115441b8abe 0x9b413380270e52 0x9e1c08073007e 0x24c05b89450d99)) (q (w 0x2c00d869d0576 0x1a74005401b82ee 0x2c05786e0812f 0x1ac0348950815f) (w 0x16a43c1810507b6 0x1fd432b864d0182 0x10040a086bb1262 0x2241288269053a)))))) (w 0x24c05781010172 0xd3 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(4,995384038536683655),(6,991336),(7,419239840173649769038165437473756383617030),(9,571994795305676177631205367956),(12,227057674961006),(13,4645127415880818568706436306599960),(17,9113723006690698633380),(19,1026921882258317416),(23,1324092927747874822),(28,36889991853605991950918881711098142855),(31,828761848581136488),(32,1544748417559986184),(39,136905171460322),(41,13023910283276955811888),(42,16712130686),(43,633880917380245474885583544388),(45,1031425481885687961),(52,2051914949950725297269021993603305032292769817),(54,36557198007497076802765474782715641989),(55,66497340266405617623793798),(57,900821092691943528),(59,62871780364728738858016908),(61,115461123627295157730795591),(62,1878058226131181645),(63,132503634845865),(65,17249017982),(66,28789907477),(67,62870599741582824055120008),(70,945882908765622169971961856047),(71,15975105562108967944211),(75,69217792390001096586739844),(77,11363649248705133256724),(80,111225861386506744799559727),(84,468430990994866184),(87,815233455163998236),(91,6678405983748827086872),(99,102762015432497652020953094),(100,87421443301508),(103,2843685336556786827333891896080444937877913734),(106,68916446482413364322566276),(108,136905372663992),(125,1531349228101337141),(126,3914970574576477838235788318580891),(127,43984827621405),(129,22951485447),(138,8117378109641878962228),(139,616563055752257290242543091865),(143,10470227989),(146,628940642424295230179183345806),(147,8191075032088662097983),(148,9445723863772533530772),(149,71637008741477251383853076),(154,23623598145),(165,725166961448943632),(167,725166955476254736),(175,12618906069084391374855),(179,2028471240789184247522608021692422),(180,2241410027163536674978959919380390502889324550),(182,6789163013784071962688),(183,841829452516190867991543562246),(184,6936804533563708219540),(189,125909249466541),(191,8744788114220317450372),(197,12655038453846815596582),(199,62128581582918),(200,5152326320370259973581691314823300),(204,8412688188944011034756),(206,1441256896803119152),(208,140754199969918),(210,1153054011127726276),(211,15237560097918792671269),(212,1153058958929789040),(215,101716705206406),(217,495231632537542992135985823772),(221,1031425481885687944),(223,9445858991553167925360),(224,11363433064927097757716),(225,2250764014361342476316),(230,12101532526851450544135),(231,19646262161945625568002052),(232,138004548853956),(238,4624934140076169162931527503552660),(239,77379665161529163200766120),(240,1153058958325833902),(243,252566971723170774242646179846),(244,1106912743459423043588),(245,3300651863962442258184686106010718856999387140),(246,7221171710697965655435192604336196),(247,75263048690883548272599190),(248,111225344855152482161532969),(249,88521223381022),(250,945824577910313307722951958572),(256,1153058407294771353),(260,9445602261634590695569),(263,1783457341564592145),(264,1148524019999645849),(267,132506520682660),(268,12684099612),(269,571992890830921759),(271,1639370194458222636),(273,77380661164111953577451680),(275,102762384340328391255310340),(279,106115355779088),(280,132504104681649),(281,72844237712862870622011528),(283,77380033916260050394710068),(284,224307956105297),(289,8892235973168595198097),(290,30528697710525211388035078),(291,418877647976849412),(294,55616823422433217687486599),(297,9224480046622017282195),(299,15680241429891399876656),(307,140204444131497),(324,125909249401001),(325,9408924951217289207977),(327,77378373754334915199312032),(329,106392556400977533779976256),(330,567034875600269069930091192456),(331,762589200042650530362150666244),(333,224851335888900),(338,633902378359595188227398795423),(339,13134568226422474448932),(340,9076883578784056729766),(341,1031430430090764457),(342,106115557081245),(344,6789217066326523355284),(347,869299743322611871),(348,13577312604388730724423),(350,8412562077158187901096),(353,633883637721715633571730022553),(354,1153054010523426989),(360,12080840725),(363,210015244214303),(364,9482657879368595177620),(365,11363487112520941248532),(366,945882303675257345175426809886),(367,106115691282591),(368,140200686117036),(369,140202498072764),(374,28790456400),(379,115465402853042608893599793),(380,50581897207830),(382,21761550277852453192908804),(383,7969898738139854856261),(389,3320765254175459262470),(396,59319375457727419266929824693026824254),(398,1080973874617876581),(408,38387564205343481669427208),(411,140754334720184),(413,1955489992997716795398),(420,828761848245624985),(422,1819489987679658030),(424,56631023501385),(427,1080962876816883733),(428,130307497345198),(433,8449514110451293954201),(434,7140101492196798544311463142694932),(437,8412688185645274824836),(439,1026919681288339477),(440,224306412503116),(447,725163654659670032),(448,2031720),(449,59152937982236026147248892085931458596),(450,1040457421158785193),(455,140751247286460),(460,2140029502325107515398),(463,69823878770930476825772167),(464,1860056472676327497),(469,9408961005855784272044),(470,3837377684776195489828),(475,1477237857684365380),(476,194070581051465),(478,3449113),(479,6896831385342104003506880268017685),(484,14094433995630073340026),(497,4058752127208773959702),(499,9445881518898831409310),(501,187474316591177),(504,62129185718345),(505,9445858998151043162293),(507,76774132205442189797539982),(510,140202699489439),(522,9664602193),(525,1121517266447827125),(528,193521630322705),(531,846819899443352786830662770694),(548,115465624213973144286584870),(550,9187383865151929393300),(551,1121531561642467481),(552,1148548762367180998),(554,130857387475110),(556,140204444623032),(586,77380144857956366622785709),(589,88521357631504),(596,1720444884832018511),(598,3186971),(599,124825391309855396039016452),(610,633902378359608698477062373582),(615,14093884491594616782897),(632,229256362475570),(649,9187591057124946780308),(658,33551455035462749084246022),(662,77380661402821424854696095),(676,945894393560854487196821405758),(680,1121531560635736217),(690,19647258394216945212899348),(691,23018995744),(693,1153061708850118846),(694,1387176309222187028),(695,213858904293420),(696,222652312633348),(698,1531353631047827548),(699,3514711),(700,27985149972),(701,2940998),(702,3547445),(704,140204444598494),(706,15054263609028738867262),(708,216057927548972),(713,140753327587507),(717,38387896287285699708518448),(719,3547417),(720,140754200355032),(725,3383583),(726,3547423),(727,255042851727954552451835961383),(732,3252519),(735,3350823),(736,267426484283635801780595769380),(738,3481897),(740,3547433),(741,1801471740275482642),(743,1080989261941514281),(745,222105241501740),(746,224854020571180),(748,222657145061452),(751,3416373),(754,31131979875570177766735876),(761,30225949715258441121996806),(764,572024228254588959),(769,3547457),(770,30830929165428868883472390),(772,30226466255621554296102916),(774,3318085),(778,572017630178050079),(782,3449161),(783,2695238),(784,3514697),(787,1278045),(789,9408870908021760762016),(790,881506399244266231986032812052),(796,3984965149814021496868),(798,2810153),(800,3449175),(802,4698054685),(804,107598382910851808959569961),(809,3514721),(810,3481957),(812,126034354072493372836585513),(813,1026930674324283433),(816,3416421),(820,272378244514577812723161440294),(822,3481959),(825,4021840617514677665836),(827,762589200042650530363560067078),(828,1153061708514517214),(832,3481969),(833,12544938994993544470596),(836,227057339220018),(838,9445858997602831007948),(841,544971293066657824),(848,9445881516151260635312),(849,77380661402821426062770334),(850,1144039663100477509),(851,139642339319839),(852,38387564232378273640202288),(853,8855464075059792781364),(864,75263048623324056102576276),(875,833231906056503320),(921,140754602918076),(933,22952075337),(934,22952075343),(935,131956831363177),(936,2892057),(937,6936804533563372576901),(938,13171484235866900856880),(939,869294245831483545),(940,3383639),(941,2810185),(942,122610379243724),(943,17593863946260),(944,9372026978707803414633),(945,3383679),(946,5866771764703908733069),(947,188021186224153),(948,1067452075250319412),(949,9187564042126802616504),(950,833250047998459944),(951,56631627579465),(952,2793542),(953,1121523314298650777),(954,279796513545776008663348224020),(955,140202498072757),(956,2892119),(957,38387453470820997590679577),(958,25703350304),(959,23018897428),(960,12654961887705280823366),(961,3416405),(962,2892117),(963,132506520928452),(964,101715093749800),(965,101709120864280),(967,2892097),(968,21542600736),(969,2951771819858194726944),(970,19647332235247982129446932),(971,187472907206688),(972,833265441161150488),(973,140754603049148),(974,4685968426419525910560),(975,57429843203460139597349006),(976,1112492474403037332),(977,106115355779241),(978,77380144655277889508679840),(980,8523301086745796616327),(981,13134635780416750518308),(982,1153054011127726268),(983,8449455563656138211497),(984,3320765255823988736044),(985,846777897163399315),(986,1153058407227785368),(988,9445881516151260184751),(989,1153058958325850293),(990,140754267373629),(992,131956697145449),(993,9371972920119112179817),(994,1153058958325751965),(995,9445602261634590703764),(996,1153054009516851357),(997,9445858995392062193684),(998,1535756613347213332),(999,306273915075067924),(1001,3837377684774584614932),(1002,279804976653788186213557207060),(1003,140754603155672),(1004,3514709),(1005,17114800312),(1006,1153058410314768553),(1007,140752253845613),(1009,8120729620),(1010,3383655),(1011,13577312605488242303024),(1012,140754267111517),(1013,1153054011731779760),(1014,14832746653),(1015,869294245496037512),(1016,1153054009718055081),(1017,3383318),(1018,6174277654),(1019,5368971286),(1020,9445602261634255134873),(1021,8707894651362471149736),(1022,136901613223960),(1023,1040450824827363480),(1024,2793769),(1025,86871619674145),(1026,572024230469492806),(1027,1441221704109391903),(1028,3837283095438514454536),(1029,3837283095438648672264),(1030,12619041175976385511430),(1032,217709342736460),(1033,12685058222),(1035,1080973869852729385),(1036,125909249663172),(1037,27381178446),(1038,12685000861),(1040,1080989268317249641),(1041,360305564053569544),(1043,89464680070535919931039782),(1044,22817447965),(1045,10469187605),(1046,6174588960),(1047,125357748330601),(1048,22884876320),(1049,77379665039929774037074080),(1050,11806425149670294888480),(1051,1720444884832100455),(1052,9445602261634255151261),(1053,1121523316177813670),(1054,193521630052369),(1055,186923755470921),(1056,98966515687445),(1057,193528072994848),(1058,218254266122244),(1059,6174588948),(1060,9445602263833815408807),(1061,186923755315220),(1062,6174195732),(1063,887308094182588581),(1064,1026930678283411508),(1066,15302459461),(1067,1153051260670673052),(1068,1040433780048076967),(1069,38387490413869084560539692),(1072,13023910282177444184112),(1073,34156139369258139599110176),(1074,12101573074642065236038),(1075,141303955308656),(1077,89464680070542517336350758),(1078,1080990362527146085),(1079,1387137825643986969),(1080,12581165904211053658180),(1081,3481929),(1082,34154847944022551831978004),(1084,210015244238899),(1085,414348759582031892),(1087,2810165),(1088,257506036793989633953746812936),(1089,2801863),(1090,162179173105668),(1091,17249017920),(1092,6174277652),(1093,50581897388057),(1097,1035937876733272169),(1098,1153058959735431356),(1100,9408879935013365555335),(1102,1080989263015518249),(1104,66497856797758229383905413),(1105,12544240876567490912276),(1106,1535784104560762918),(1107,1148550411634352305),(1108,12953559214),(1109,846777897163571333),(1110,15975348768584749056008),(1111,77380366227897947212153013),(1112,27984953364),(1113,1153061708849987774),(1114,13577880060690827116592),(1115,633897844075997771393242734740),(1116,69825095778336),(1117,22818234436),(1118,22817759300),(1119,23623065632),(1120,140750105714781),(1122,140204444328124),(1123,13577871053491706593360),(1124,402913099869169875388582631721283182804996),(1126,193521630421024),(1129,4132561614353581309996),(1132,13208337187768711176199),(1133,1261030437799796741),(1136,17247895616),(1137,27203708975691972105781252),(1143,8892235975917911023752),(1144,881490688447486558743294615620),(1145,14094897809210108141600),(1146,77380366173832761182691496),(1147,89464348029139843910148101),(1149,106114751266832),(1151,9076838540037124849798),(1152,210023566270574),(1153,1819489987478298665),(1154,140203907260589),(1155,945824576729568550323686326316),(1156,19647332235236435579551764),(1157,77380329338915050835460284),(1158,1153054011127464123),(1159,9076883578782177681577),(1160,9445858998149767930030),(1161,21542699040),(1162,1121528812125200541),(1163,140204444582076),(1164,28790456352),(1166,140754267054173),(1167,77380661420849022000029855),(1168,1035953266741813289),(1169,140204444623064),(1170,1144046262788169902),(1171,108211847831768195333218336),(1172,2793593),(1173,77380070868302694651912352),(1175,1106912743459221716996),(1178,1153058959735431388),(1179,188574767890494),(1180,15680241429891131244592),(1181,8855464068462723014696),(1182,1148548762366910654),(1184,2147721236),(1185,22884966473),(1186,4362313748),(1187,34156139369258138592346129),(1188,1720444884228038718),(1189,14093884491596093202463),(1190,11363649242107861958661),(1192,30225949719762040749342724),(1193,124826276857161425531420716),(1194,140754200355000),(1195,14831321108),(1196,193519415730207),(1197,129757876101284),(1198,140752186679453),(1199,129757876101316),(1200,136905708413112),(1201,136905171460325),(1202,224851805790212),(1204,140204444467390),(1206,463926291855605780),(1207,3984965149814424109076),(1208,13134590746619634556964),(1210,306277763567206420),(1211,9076870067985174880457),(1212,1148544913740783817),(1214,9445881521099398504670),(1219,140203102052525),(1220,7121235938906178003079),(1221,1148553161084362911),(1222,4501446939737518915604),(1223,9187347846801680384148),(1224,55616823417926319323906193),(1225,1441187619047604255),(1226,628947897750357090497287733383),(1227,132506520928420),(1230,127008962543780),(1231,1153058410314670233),(1232,111225344864159681416273961),(1233,15680241429891399680048),(1234,1153058410314866869),(1236,9445881516149314232496),(1237,1153054011597381808),(1238,129757741613093),(1239,9445818463005751771311),(1240,14832050244),(1241,8523224517304988532871),(1243,1040457421158686853),(1244,140203907653852),(1245,137454792704093),(1246,131405062922374),(1247,9076838540037259051142),(1248,77380144857966263435600069),(1252,1144046262788145329),(1254,77380144848956315602854045),(1255,8892371076208741654664),(1256,125359158239381),(1257,3557023773),(1258,31435871794173687508795433),(1259,1148550411634393254),(1260,8707894651363075195048),(1261,9187564042126399799464),(1262,732949363142068955020605325318),(1265,224853684822022),(1266,1080990362527146057),(1267,1153051262214217885),(1269,6107168788),(1271,10330361346455935025169),(1272,1085494519158710441),(1274,140203907670206),(1278,8707894651365222842565),(1279,74960189979122442171498644),(1280,20737073181),(1282,22951895119),(1283,129757876101189),(1284,1441187618913386521),(1285,20737392660),(1286,112163609419941),(1287,418877649855881222),(1288,102762421260867276852600838),(1289,9371702663459204046949),(1290,31133160611322574518927364),(1291,103366958011695728187981828),(1293,1148554810687865054),(1294,13577312602188096593959),(1295,1072182108522799292965508685844),(1296,846782120437702853374114996230),(1297,210015244632155),(1298,30830486416546749686530052),(1299,23622950944),(1300,122610379243678),(1301,16712130662),(1302,136903694680166),(1303,224305606819860),(1304,1080990362929848399),(1307,126451958227045),(1308,126459139006569),(1309,136905774579814),(1310,1153054011731583177),(1311,828759099802173573),(1312,8781690619463803961513),(1313,35736208482324),(1316,24763924560),(1317,55616823422432118175875205),(1318,1540371276267053282),(1319,126457663250583),(1321,1540345435260485768),(1323,846777897163456659),(1324,30830597097011191943839748),(1325,107598235332395619991330857),(1327,1441187619047604249),(1329,193519348670496),(1330,3800484193328966434857),(1331,6937425914809151846322231505485830),(1332,1720444884228038707),(1333,1387199398966370324),(1334,193521630543945),(1335,34156176249234388490338350),(1336,572024230469492809),(1339,111225861386504544165945392),(1340,14094375442785053433966),(1342,1837662169597689888),(1343,13221437460),(1344,1819524072808636460),(1345,14093884465204995448865),(1347,224307956129873),(1354,15089724917309073899550),(1356,8194826378765763946828538405265416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s801244,get4 s801244 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s801244 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c7400582bb14ad 0x19400d809700d2 0x5dc0dd805900be 0x1cc1a38027084a) (w 0x21c41ec401b807e 0xe8430c83b6804f 0x257c24f88c6807f 0x23c41ec406992c6)) (q (w 0x6e00d870e80d7 0x3400d827b0e4d 0xe1c0bc832a8037 0x14cc27c84390876) (w 0x6e00d870e80e7 0x2e60bb80230fb9 0x4162478327087d 0x2e202bc0b300ad))) (q (q (w 0xfa428e40b984f6 0xd1403288ee8457 0x101c16f837702ae 0xe44249800913a2) (w 0x14d43d08895020e 0x13cc15d8315061a 0x1c7411f841b07da 0x9ec4aa80d912c2)) (q (w 0x1fc25c82368013 0x19626482b5103a 0x13c41ef82590861 0x232083c7830cc2) (w 0x26c0b5829705a6 0x1ab431d857d04c6 0x2361ef88b10bfa 0x18ca050c2130141)))) (q (q (q (w 0x55e1ef87d3034e 0x10f20d3c7f30bb9 0x5e4194823789ea 0x1c7c36086e084a3) (w 0x9a60a1894684b3 0x2512136c1f70f61 0x1d6c1f24297814a 0xd164f1881b076e)) (q (w 0xe1e18d877f0e95 0x165c3c1875914cd 0x5a402280dd0b32 0x3044f5819b07fe) (w 0x50400d809f0ebe 0x1d6c1aa41699112 0x106e0a28a4a87b7 0xe611a83090071))) (q (q (w 0x442216c4a50f61 0x44611a830901fa 0x28921a8c3c306a1 0x13ac3c04445894a) (w 0x128453883330e96 0x100409d8830888f 0x203420944899052 0x4c609880d68917)) (q (w 0x5a2247c3f90af1 0x5a60a0801b013e 0x88e0a982ad0445 0x88c17282290625) (w 0xab628189be8447 0x2852111c1530445 0xcd450842e58672 0x241a24ec3b710ca))))) (q (q (q (q (w 0x46c2a3839b03ee 0x191c2bb85ad0d62 0x1fdc17c83e506fa 0xbe616a81391172) (w 0x984113801707bd 0x4421bec5df0f06 0x10341ba840300e2 0xe407e879f0762)) (q (w 0xa5411a823d060a 0xe60a98a4b0582 0x1c60a182250601 0xc07ec3ff0c11) (w 0x1e0c1be83df07ba 0x44618f82448007 0x1c207ec00101f9 0x1c61e381430f22))) (q (q (w 0xbd42ea89eb14f9 0x55c04642358542 0x4440abc4ef09da 0x15c454041118496) (w 0xa5610984dc848b 0x19344a68247082d 0x228c31d87830afa 0xd92123c141013e)) (q (w 0x298c1f04305865e 0x10ac14a85d286cb 0x21bc1ef8571053e 0x1a0404d894d04be) (w 0x1934328857d0f06 0x91c1dd84190cae 0x30405e8141013e 0x5ac2428a16852b)))) (q (q (q (w 0x41c3e9896f0c7e 0x8e42b3416b813e 0x442f9896507c2 0xbe21cdc0c1017a) (w 0xd5217cc21b0542 0xb61a2835b005a 0x3e42fd85ab0231 0x128c3c0874c81f3)) (q (w 0xffc1fd881b05ca 0x12fc174856a8233 0xb7c14743458a0a 0x53416182bf055e) (w 0x207403f89ae851f 0x1fc4d542c3856a 0xb0e24682c3121a 0x18dc1238873076d))) (q (q (w 0x30418d83df02ae 0x55e04f81410ebe 0x12941dd877d0a81 0x27ac14a84ed0222) (w 0x27c0a0875f0182 0x22c40b782628223 0x17f40b7c5df0f06 0x744299435b8606)) (q (w 0x21ea1d8c497064e 0x1b209dc4010276 0x10360648a6d07f2 0xe04215c55d0e49) (w 0x1fdc2678806890b 0x2642255c13905aa 0x9640a58061081a 0xa1437086f10d76)))))) (q (q (q (q (q (w 0x6c05280930702 0x12ac3ac864b0842 0x180c2bb86b1090a 0x95416883e50c8e) (w 0xf5c01642598036 0x113439583c314da 0x1b3439886e30526 0x1d64439864b04b2)) (q (w 0x15742af83e50c86 0x6c05280930702 0xa8442d8548805b 0xb5445f82d7144e) (w 0x185212cc1390436 0x15c42e984a70426 0x86c06282a1053e 0x1bc44c886ba8427))) (q (q (w 0x108405d8093050a 0xcc1f087590c96 0x1c9410982d10676 0x2641c0855d04aa) (w 0x1c74016801b014e 0x9b2016c3810abe 0xa8408d85470776 0x86c16a87f705ae)) (q (w 0x2c4036411b8272 0x1c8a030c0610192 0x215422383c300d2 0x52c03081ef0e3e) (w 0x1b8437886bb050a 0x1214210811b0d96 0xffc20083f90702 0x191c2d6884d07f6)))) (q (q (q (w 0x1d6432586430d02 0xf7c18b85770d62 0x6c1f2863f0f06 0xe042af871d005a) (w 0xc8c33980a080c3 0x8e41dd829b0baa 0x192c33d83df0832 0xa7c1ff89530c66)) (q (w 0x30c4f588890542 0x4e410d82d5018a 0x14c21040698036 0xc2a029c3c7044a) (w 0x202c04489eb0066 0x2c0a183311012 0x3ac12686bb008a 0x1c7c1e1841b1322))) (q (q (w 0xa5c370814503de 0x2ec03486f10036 0x2722036c381050a 0x60c4b1883b0682) (w 0x64c0dc81b703ae 0x1b405580e50016 0x1c7c2238723145a 0xa140a2841b03de)) (q (w 0x1a436586e10de2 0x6c12a82970e4a 0xb41c0855d0aa6 0x157c38e80610176) (w 0xe042a987290702 0x1e0c1d080c6805b 0xf0c20c864d0c96 0xbc4a4406193d6))))) (q (q (q (q (w 0xeec2df86050892 0xf8420c8a270472 0x1d643f287630c9a 0x8d2017c6330f06) (w 0xa7c43c806985a6 0x5bc1be87630cae 0x3742cc85970b3e 0xbc1ef82270022)) (q (w 0x1844f5819b0222 0x1d7c05e80c1090a 0x6c016809f0282 0x221c1c085530e52) (w 0x207448540118702 0x21c35d402d921e 0xfe41da83c500de 0x2a41ec8355008a))) (q (q (w 0x21cc31f87830666 0x2152036c74b0c86 0x93403683170f0e 0x1b8437884f5028a) (w 0xa141a3872512c2 0x19b432586b104b2 0x1d2c32187590aee 0xa144aa87230666)) (q (w 0x29404980110702 0x6c04f86cb0036 0x1be100871e80db 0x1b2c03680110702) (w 0x1c8a036c01b013e 0x226142808792aa 0x1b422383810022 0x441c082010e3e)))) (q (q (q (w 0xfb42d086d280db 0x1b2a050c347088e 0x1b600d809f00da 0x211c39083f91269) (w 0x1c8c2798333070e 0x30e39289550a2e 0x12344cb815b0f95 0x55c27984f50e42)) (q (w 0xa141f686cb0a2a 0x4400d87250186 0x30e1a3838100da 0x31e38f82010d95) (w 0x228c479829d0ad9 0x1e0c32586b10a6e 0x1d642bb85290afa 0xf841bc86470c7e))) (q (q (w 0x1c84016832f067a 0x140c4e6848d0922 0x46e44483f90ebe 0x24d40a5c52906f1) (w 0x1c8416181578762 0x1b8408d872302d2 0x22241fc82970e3e 0x4406180c70282)) (q (w 0x1c9400d806d0702 0xe0404480a08187 0x22606184470022 0x1d7c05e80c100c1) (w 0x1b404480618282 0xa844ba40898186 0xb3c16984ed0732 0x1d8c2248949106e))))))) (q (q (q (q (q (q (w 0x2861ef86330fca 0x5a600880c70701 0x1d6444141b78112 0x3740d685971076) (w 0x108c18b839b087a 0xbc4aa872107be 0xe040cd87230222 0x3044f580890022)) (q (w 0x50444483ff0ebe 0x6c03680c3036e 0xdf43b18a68805f 0xe6c06e85990b2e) (w 0xffc01780a10222 0x27ac44480bd0182 0x2240db81410ebe 0x30c036801b0336))) (q (q (w 0x41c28f806a805f 0x1c92035c7830cc2 0x1b639187290cf2 0x1452044c0bf0261) (w 0x18fc3a540a187da 0x30e18d841f00d6 0x1ca43658501133d 0xfb43eb8728820f)) (q (w 0xe041a38107019a 0x5a4083c02f0022 0xb419787668263 0x165c37083f90eb2) (w 0x2fc044813b10f6 0x12c451e83fd0de2 0x28ec0a0806d0e4a 0x14da016c7230e52)))) (q (q (q (w 0x1b637083f9103a 0x149c0a084891112 0xbc098809f0e52 0x2422044c01b0022) (w 0x1bc414e82cd017e 0x12fc1a283ab0ad6 0x5042128089038a 0x132439187291476)) (q (w 0x4c404f871f005a 0xe04008802f020e 0xfe41d8402d8036 0x22629683fd1112) (w 0x2fc4e9806d10f5 0x12fc14480890de2 0xb439089630846 0x1ca4391871f0a4e))) (q (q (w 0x41c04f81411476 0x6c1c08011005e 0x1e5c1ee402d8262 0x7843f883f9076a) (w 0x149c48f88b3054a 0xd9c01e812280db 0xe34067829902b2 0x152c16582410362)) (q (w 0x20743f884e90a66 0x23141e78491147a 0x1d7c05d806d07fa 0x3341788255123e) (w 0x290c37884410282 0x68439485270a02 0x4c404f802d0e3e 0xe0400881070036))))) (q (q (q (q (w 0x259408c403d805e 0xa54276816b0646 0x1d7c44480bd0182 0x107c01e872513d6) (w 0x4c404f802d0282 0x56c082403d8036 0x123403687cb07fa 0x130c26240898a4e)) (q (w 0x14dc1fe881d1436 0x222437083f90762 0xf439080890912 0x1ca438f85010a4e) (w 0xb42208a430de2 0x41c098809f0282 0xbc00883810036 0xbe05286ec805b))) (q (q (w 0x1fb424c840b0a59 0x149c40e85370a6a 0xde43f683b0807b 0xba44b484090816) (w 0x1aa01ec501007a 0x5b2035c41f0636 0xccc32286e1088e 0x1b2c0d089550e46)) (q (w 0x44283819b0dae 0x22600880c70036 0xc4c27382051151 0x104c09683b5062a) (w 0xadc18740cf9112 0x2fc37881491072 0xfe419b8536820b 0x1b841608105109a)))) (q (q (q (w 0x41638e809f0912 0x22408282810e39 0x1f3a008c01b0022 0xf72044c1630636) (w 0x120c32441078f9a 0x48e1fc83d70a76 0x4c61a385030141 0x56628183e90a29)) (q (w 0x13041d783b30249 0x81c1fb883a824b 0x5a62638203040a 0x1f4278852105c9) (w 0x107c1f283e30c7e 0x92c172880482d7 0x56438f416d89da 0xcc22241ad8e46))) (q (q (w 0xfe41dc8412836f 0xa0c04341ef8786 0xfac1ee42058d96 0x9061f4871e840f) (w 0x30c12cc2830a3a 0x8640d487208187 0x9b628b81a989e6 0xa0c0618259088e)) (q (w 0x30e05282050d96 0x9b2149c5230b5d 0xccc22383870c8a 0x814365828304b2) (w 0xb82061c71d0186 0xa0c28b4205930e 0x18b214ac05504db 0x13bc04442998906)))))) (q (q (q (q (q (w 0x250c1ee40898fa6 0x30c14a86ca856f 0x153c1d788b28187 0x30c38e42958a4e) (w 0x96612c86ca8187 0xd1c36482770f69 0x1bf44ea87168587 0xd1c47a871510a2)) (q (w 0x1c8c22387248597 0xfe416588950e52 0x140c27982830a6e 0xaec387426d84da) (w 0x4412c82c304da 0xa0c3ed40c38186 0x145a061c0c30d96 0x30c38e425984fa))) (q (q (w 0x49609281688187 0x30a0b4c9bd11fd 0x16e410740c3910e 0x21bc4ee81ab0492) (w 0x16642ce85df0b8a 0x1343af80dd0182 0x1d7a026c09f027e 0x13a2099c0bf0266)) (q (w 0x10ec1af884f0476 0x157c24684230872 0x58c02686ba841f 0x86439086f10486) (w 0x1c3c04f81330912 0x1bfc10784410186 0x14da026c7250022 0xfe4358823b9202)))) (q (q (q (w 0x9b61f2884d0aee 0x6ac31684d10825 0x17242be86550c9a 0x34c31d86370f06) (w 0x58c04f877b07ba 0x1acc50f86ac8587 0x14ec28f84830a82 0x9b416183f90a6e)) (q (w 0x4ac29b42c3813e 0x13c27c841d13ce 0x157c0b182c3093e 0xec093412b813e) (w 0x20ec47f8547132a 0x211c319832f0ec6 0x127c211853d07ba 0x24ac0e4403b92c6))) (q (q (w 0x14ec295849905be 0x2ec01d83f90a6e 0x1c844b1849f04da 0x86437086f10256) (w 0x1bfc04f84890266 0x132400880c30abe 0x269428a804d0e1e 0x524370404d8abe)) (q (w 0x27c09984890de2 0x30c4d2804d0e1e 0x30c06680a10abe 0x4fc4f7404d8abe) (w 0xfb41e884e8824f 0x109c1ef412b8a2a 0x3043c1875913b6 0x16642cb83f907fe))))) (q (q (q (q (w 0x49c4f588890ebe 0x1bfc12186bb027e 0x49a136c1330de2 0x4fe09f883d0ea2) (w 0x61c2918a950471 0x20dc4a48a230826 0x1f943b1864d0892 0x12841ee86330f06)) (q (w 0x8bc16f83108597 0x14dc29d852b0932 0x1c8409f82cb07f2 0x52410c84a10586) (w 0x4cc37884890dc2 0x9b41f64149813e 0x1c942af80cd0a2a 0x1bfc24482190292))) (q (q (w 0x27c12a80110e46 0x136061855f009a 0x8be2af89a50e1d 0x13bc3e9404d809a) (w 0x10602083e48597 0x2260b1831b0111 0x9b439242d78e3e 0x95424481490432)) (q (w 0x140c37f8723013e 0x4402680c30abe 0x10ec15f884e84db 0xc2e24688950872) (w 0x6a20a4c1490e49 0x1c7c16b83330c8a 0x1bfc0a484c904da 0x30c008809f0e46)))) (q (q (q (w 0x52602685030abe 0x1bc409f82090d75 0x24c44a81330e4a 0x9dc15d898f11ea) (w 0x13dc279855f0e1e 0x52402680c30022 0x18b2026c0110dfe 0x18ec31b857d0caa)) (q (w 0xfe410c82e28293 0x120c0a4882907ba 0x1c8429381630f96 0x27c026855f0e52) (w 0x23143ae41a98186 0x19da104c5270a6e 0x30431d857d0382 0x22a409d882903ca))) (q (q (w 0xa54104829d0432 0x1ca44c382e11166 0x6a409dc09f0abe 0x4437f80c3009a) (w 0x460268055045e 0xa62026c2770e1d 0x18fc29d857d0cc2 0x21341f283f90c8e)) (q (w 0xa3425680f680ab 0x92c047860704be 0x1e0c1ef8227064a 0x18fc028804b008e) (w 0x69c1ff83fb0c8e 0x4cc42683e50082 0x34c1cd408f813e 0x1f2c1c689ac8187)))))))) (q (q (q (q (q (q (q (w 0x46008871c81a7 0x191c07bc57d04c5 0x58c02a83e5053a 0x11c1dd88e280ab) (w 0x36c20c88cd117e 0x192c323859f013a 0xf620d3c3e50eb2 0x6a61fc852f140e)) (q (w 0x3520e0c4b308a9 0x242a06ac007006e 0x1b2a104c32f07f2 0x8be2af85170506) (w 0x1d641ee820907c1 0x49c2cc85970f06 0x4cc37882430d76 0x86450082628413))) (q (q (w 0x11cc3928209053a 0x1bfc391872102c6 0xa0c28a83ed0502 0x27c008855f0a2e) (w 0xde426081c88413 0xec4294852b0932 0xec1fc85370a76 0x53c10c808f0176)) (q (w 0x83c392813f0912 0x1bfc378872312c6 0xa044d28209084a 0x4cc141851507da) (w 0x157c28b822f013e 0x1aec47d812a8077 0xf7431d859f024e 0x1c9424689db07f2)))) (q (q (q (w 0x1bfc23084670e42 0x2694117809f0076 0x157c28b82830502 0x157c28b804d0022) (w 0x49e24982e08077 0x11cc3e5872513ea 0x1c8c390852702c6 0x1b2c04f813b0e52)) (q (w 0x157c28b82830076 0x1184390412b8022 0x1b2c37f813b0256 0x145c14082830076) (w 0x145c02680110abe 0x1c0a01dc71d0abe 0x31c026c6c707d2 0x118428386d70a3a))) (q (q (w 0x157c0088a2b08be 0xc2c36a412b8076 0xa0c36b86d108ce 0x13cc28382770502) (w 0x213a09dc55f09ea 0x10e421d82bf0576 0x1b4436a848d112a 0x53e2af84f509e6)) (q (w 0xfa439d876b0e6d 0x66c233846d029e 0x53e2af851d09ea 0xfa4232876b0e11) (w 0x136363804d0e0a 0x31c104c4650e49 0x1b2c1f487210ed6 0x4ec28e814f009a))))) (q (q (q (q (w 0xec27a80111456 0x22ba026c12b0abe 0x28ac01d40098012 0x4ee14086fe8257) (w 0x1c3c2af82bb0011 0x3342af86ff020a 0x4ac230813b084a 0x26008803b009a)) (q (w 0x4ae390830b0e49 0x9dc2af84f509e6 0x1bfc51584670502 0x954095413b8502) (w 0x1c82095c19b0abe 0x119c095870f037e 0x28ac2af84f509e6 0x4ec08286fe8257))) (q (q (w 0x134004812b0abe 0x1eba026c0110076 0x1bfc38787210576 0x2409d812b009a) (w 0x1c7401d84f70022 0x4625984e68013 0xee0538a0b1299 0x44a026c3231449)) (q (w 0x10f421c801f0a5e 0xcac15f838e803f 0x10e421d8025109e 0x1812082c423091a) (w 0x241c0412b8572 0x54c05987c68277 0x6fe0048726829f 0x29c19182cb0075)))) (q (q (q (w 0xca4058801e8077 0xcfc0ca8456803f 0x13dc127800b0392 0x132c5118604832b) (w 0x83e20983c1140a 0x5fe21c817f0879 0x1d643b1864d041d 0x213431987830066)) (q (w 0x83e05288290c8a 0x3ae077836101d5 0x1392077c401041d 0x229c25889f5024e) (w 0xca40be843c824f 0x2b40c8800a841f 0x8be1c7832a8433 0x12cc1bc424382fa))) (q (q (w 0x122c4f1861684db 0xe7411d427787ba 0xfe41ff83fb0c0a 0xf841f2803304ee) (w 0x1e0c3ac87630ca6 0x1434348868f0d32 0xde41e584e88477 0x10e42948231064e)) (q (w 0x1c0c082865a8503 0xa3611d81be8507 0x22a437384b50fd5 0xa6616086dd08ee) (w 0xa6415cc9291051 0x4ec14682af0462 0x227449d42cb837e 0xb8640b870285af)))))) (q (q (q (q (q (w 0xc2e36e847d0dd5 0xc5c2be8a6b0879 0x29428687e30d36 0xa3414e82c10616) (w 0x4ec16582d70846 0x274c37842cb837e 0x12340c1430f8dc2 0x12d40da8a3f09ca)) (q (w 0xafc15788a910b2 0x9fc12a823f0476 0xc4e3d181b88623 0x1cec195c0ef0dc9) (w 0xb0442c831300ce 0xc4414682bf055e 0x6fc09d82cb04fe 0x13e4140428d8d96))) (q (q (w 0xa062468895121a 0x1d0a146c28d0e45 0xa0c14081271426 0x1c3423e87488507) (w 0x22cc14a875c8597 0xb8c3cd8391040a 0xb5c16583118a0a 0x12343a142838506)) (q (w 0x1c3425a847709ca 0xabc11881271152 0x22a425f893c8663 0xcc416b82cb040a) (w 0x49c39442838506 0x1bd44e986e68663 0x1d84111872508de 0xf9a19bc27f051e)))) (q (q (q (w 0x81417188b307ea 0xa3c39482e38a0a 0xa3c171434184fe 0xd0419b42e384fe) (w 0x12fc22943378662 0x108c39e85050683 0x6d40dc818300ce 0x22a43d18859147e)) (q (w 0x9fc19b82bf055e 0x1ee20c1c2550506 0x225415788a90462 0x248423e8745091a) (w 0x274c37b43378a4e 0x9fc111828f0dd2 0x60c3a383370e0e 0x6fc09d86cb051a))) (q (q (w 0xa0423b86d08307 0x1c52111c6cf0d8e 0xa3613a876d08ee 0xd5638a84770df9) (w 0x22e4341839d03cd 0x22c3c187630a8e 0x2224326864b0066 0x79e3fa8417105a)) (q (w 0xfe41b0c30d059a 0xaf40ef812d0462 0x77e14683551066 0x10ec21c82430e25) (w 0x77c211848d0502 0x60c0df813b0446 0x1b1c23e86d483bf 0x1c6423e86fc8447))))) (q (q (q (q (w 0xcc5028a24851b 0xf9420980150116 0x194c34183dd07c2 0x1a3c34c87830eb2) (w 0xc2c200850d0d22 0x88c1468275029e 0x60c0df813b03be 0x8c425a84e483bf)) (q (w 0xd5414688a9091a 0x4ec0ef82af0576 0x4a20efc183037e 0x79c1fc8401016e) (w 0x1e9409686cf0f52 0x2de11f830d059a 0x38415ec39f0015 0x6cc05a80ad01c6))) (q (q (w 0x79c1fc84010252 0xc3416680b7025a 0x60c38787990f4a 0x77c11f84c90336) (w 0x77c0c1870f13e2 0x1e8c42c81b4815b 0x108c15581770512 0x1e6405bc7c1016b)) (q (w 0x6fc056819b0e1e 0x2b609d81df0306 0x1c4c13f80670625 0xabc15d88590d92) (w 0x60c0ef80ad057e 0x11f41408744815b 0x8fc1b040e19242 0x1bdc3e08401025e)))) (q (q (q (w 0x384383828f06c6 0x9d40a782bb0dd2 0x2b436987390e2e 0x2b60c181bf0276) (w 0x1c3414084770e85 0x28a2070c1270e7a 0x18ac4598295029a 0xb2c10285050eee)) (q (w 0xa0c13a80e105ae 0x1d1c19b870681c3 0xa0c15d80e081c7 0xb8c35540e181c6) (w 0x8443b040e38e36 0x9fc19880e3016a 0xa2c436873e81c7 0x1d1c39c871706c6))) (q (q (w 0x19c0dc412f84fe 0xaec3d188590e26 0x4bc07182bf055e 0x2b436580e104fe) (w 0x2b60df813b0306 0x10ec21c82bb0485 0x1c14211848d020a 0x10e2070c8930e12)) (q (w 0x265c2468179045e 0x1fe418740e38846 0x38c368827f051e 0x79a082c725047e) (w 0x1b9c09682cd0802 0x9cc0a787a5061a 0x8fc07187150da2 0x208413980b4825f))))))) (q (q (q (q (q (q (w 0x416082812f0e32 0x4be09380e30f85 0x208436a82e30e91 0xf4a082c105025e) (w 0x13940aa8389074e 0x12343d6831509d2 0x1b4c39f823f04fe 0x11d4070810513ca)) (q (w 0x4161a3848108f6 0xe8c36889890685 0x139c2728a41091a 0x216411f88a9096a) (w 0x1c8c39282af057e 0x11ec23a80e1020a 0x4ec05683470902 0x11f43c440ad837e))) (q (q (w 0x22ec075410591c2 0x54c00f817f062e 0xf9437580eb8176 0x1e0c12a85610572) (w 0x143434787590d22 0xf9407586dc825f 0x414097847d0572 0x1a4434787830eb2)) (q (w 0xb5c17082550a1a 0x1ecc0ca40eb8ac2 0x2962082c2750eae 0x104c04580a30066) (w 0x194c1ee83e107ca 0x1a3c34c87830eb2 0x1434051c4010d22 0x5ec082830b025f)))) (q (q (q (w 0xb5c21182e1041e 0x108c075828d0ac2 0x1d12075c56105ae 0x1fea082c70708fa) (w 0x3ac15f82bb0a62 0xb5c11181050846 0x2b42b081bf0276 0x41619489b681d7)) (q (w 0x1fd201cc0cb0071 0x4dc21b80bb1376 0x13cc35d83670086 0x1bc449284c70766) (w 0x115422b823d0452 0xcfc0c987a90072 0x9fc2ab85611366 0x15d201cc0670846))) (q (q (w 0x18fc1fc852f0f06 0x2ec04883e5021e 0x2a021c0ab13fe 0x9fc02181050072) (w 0x1b8401cc1530846 0x1f04470871f01de 0x10e38785610012 0x1d8401c82b90dd9)) (q (w 0x24021873d0e36 0x9aa004c5570ac2 0xe641088ab0432 0xe412788590625) (w 0x2d441080670fde 0x6fc365827f0012 0x3ac05685570ac2 0x3bc36440098276))))) (q (q (q (q (w 0xe636a86d90d86 0x1cec39e832b0e25 0x21640dc803900ce 0xabc16082bb060e) (w 0x1c8c00482bf0612 0x155c2b0813b01d6 0x11ec4704009815a 0x6fc05680090073)) (q (w 0x1d8c22440098276 0xa0436840438fca 0x1c12048c6cf0daa 0x2b638187090502) (w 0x1eb442b838909d1 0x8fc3fc8721091a 0x244056872504fe 0x11ac231845d11c2))) (q (q (w 0x24600481bf001a 0x2b6189820309c9 0x1e8c03388a9091a 0x1b7437581b30dce) (w 0x33a05ac2c1055e 0x29420088290f0a 0x34157874f0462 0x11043c586cb016a)) (q (w 0x1174231846b0122 0x2d600481bf001a 0x19c45487a30159 0x1bf43b687190ed2) (w 0xabc05a87130d92 0x118c23580910576 0x240df800d08ba 0x1bac15c8718815b)))) (q (q (q (w 0x3423180ad0ac2 0x24416082bb037e 0x13e42ba40918012 0x12343d6889507f2) (w 0x2d62368446815b 0x32065c465088d 0x2404881bf08d2 0xf74460862c8013)) (q (w 0x2462ef87830cc2 0x1f4c191829b0231 0x33e233841f02c6 0x1c7c39282810e41) (w 0xfec292854081d7 0xf7427683e10642 0xdf43ac8763044e 0x1f8c348868f0f06))) (q (q (w 0x11dc07540ef8a1a 0xa62087c00d08fa 0xabc37586e90462 0x11ac09741198582) (w 0x11ac0878119001a 0x43e006819b08fa 0x8ec08cc45d01d5 0x79a097c70f001a)) (q (w 0xb34139812907f2 0x212415487228253 0x13e429582df05de 0xfe43dd82c509e6) (w 0x14f409480931112 0x9cc18687a5025a 0x3437f8119047e 0x466087812f0e4a)))))) (q (q (q (q (q (w 0x1c3a094c0cd05a1 0x4be00684630476 0x1bfc13980b70e9d 0x34264812f016f) (w 0x1c8a087c10f0232 0x3422e8729024e 0x1f02075c72501d6 0x1324394874f0622)) (q (w 0x6fc087800d01d6 0x10a407b869a81d7 0x3438787e30a1a 0x15f4535410f9082) (w 0x1a4424781a48233 0x21043f1850d062e 0x4644ce41278e42 0x1f8c28683170d36))) (q (q (w 0x1c84387800d0e9e 0x210414e810f024e 0x6fc07582bb0582 0x11bc47040eb8012) (w 0x110c077410f801a 0x2f41be84ed0a82 0x341f283e10182 0x1a3c3b187590d22)) (q (w 0x43c094870f0a1a 0x2607581bf0012 0x2dc006847d11c1 0x15840df800d0012) (w 0x155c394400981d6 0x222004c00901d6 0x12d445440b788f2 0x1c8c24680e309ca)))) (q (q (q (w 0x11a4392823f0e42 0x11ec23a848101c2 0x240df8347001a 0x6fc01c800c81c3) (w 0x2638e800901c2 0x98a01cc33d0381 0x18fc2be88b10852 0x21641a040e18c8e)) (q (w 0x2062071c5050392 0xf2c00840eb864e 0x56414389548023 0x43e201853681df) (w 0x2417880ef0e4d 0x13c25a81c88233 0x49e24984f90a56 0x722094c4930391))) (q (q (w 0x27d41a2849305ce 0x46438f412f922e 0xf8453188a28233 0x178c3ac87d90ca6) (w 0x27c131875f0bba 0xd74273413782c6 0x4de0a081368277 0x185440381f701f1)) (q (w 0x1448185d30b4a 0xa7c45c80c50ae2 0x86c09c82f90542 0x264053829705aa) (w 0x3e60198a24818b 0x46608c855d0e4d 0x13920a6c4b312ed 0x904143414f83f2))))) (q (q (q (q (w 0x1ca43ed892302a7 0x7a20aac00905e2 0x57c1f283dd018a 0x19942e487590fb2) (w 0x31644586670cbe 0xf740a484610e45 0x107c062842e82f3 0x5e4053872308c2)) (q (w 0x120c1fc872102c6 0x242ae85350a6e 0x14541f4828682f3 0x5e427985170307) (w 0x1c7c2ae800905e2 0x16120bcc1550232 0x15c42e487631532 0x254060896501a2))) (q (q (w 0xc8c18f86570c96 0x105c44487f5105a 0x14dc24183f9004e 0x64e00481410a6a) (w 0x142c282910b95 0x259403e84f10ec6 0x192c04a809d0182 0x22243fa882d0c9a)) (q (w 0x1c3a002c41f082e 0x1184153407d82f2 0x1784241865502f3 0x6560b182630f96) (w 0xffc1fd82e507c1 0x29c32f80c50eb2 0x12ec27140c58132 0x57c497419b8796)))) (q (q (q (w 0xc8c12587590b8a 0x1f4c4c685dd0bc2 0x58c10d826300aa 0x53a0d2c009026e) (w 0x66c1bc414f8406 0x120c29984050806 0x1b84062881d02f2 0x6542308163052e)) (q (w 0x13cc391829d0012 0x4dc36583e90a2a 0x1c84004829d0aba 0x1f408c81550e3e) (w 0x190c336892680fb 0x12bc50b88110c96 0xc8c3e940c5908a 0x2f41ff80c502ca))) (q (q (w 0x1d7c4f588890182 0x1c3a062c41f08c2 0x18fc510407d80fa 0x1f4c4f580c107fe) (w 0x5043af888b0122 0x11840b18009013e 0x234c0bc4119883e 0x41c2f083fb0caa)) (q (w 0xa7c0f5824b04c2 0x1f4c18f83230542 0x556230841f02c6 0x19541fc87df02f1) (w 0x98c27685e1020e 0x23643a68155034a 0x1542e1863f0cd6 0x107c23081630122))))))))) (q (q (q (q (q (q (q (q (w 0x236202ac0090232 0x4660f480330af6 0x13a203ec07d0e4d 0x1fec21d835f03ae) (w 0x16844fe842312be 0x22520aac42312be 0x123427984f513b2 0x247c40e41658aba)) (q (w 0x66e24685270f36 0x258400482f102a5 0x1f42ae81650a2a 0x1fec0eb843a80fb) (w 0x1f603e872682a7 0x69629484030a71 0x6624f80190c65 0x91c12f887f0e99))) (q (q (w 0x1f437f41b3813e 0x186c3ec83be80fb 0x296c03583330cca 0xd1c3a187470d4a) (w 0x1504167885a80d7 0x58c31c41b58a8a 0x6fe05b87208373 0x1fa40dcc4790371)) (q (w 0x49e2ae8483024e 0x14a43e4826d009d 0x1e6c29a86ed09f2 0x2942ae8721024e) (w 0xfe439941c1837e 0x1c8423c81b900d6 0x75e0df855d0906 0x1e6c3a1847900d5)))) (q (q (q (w 0x6fc2ae81c103ae 0xedc0e68a1080d7 0x13bc12e41c18fb2 0x18ec40d857d075a) (w 0xedc0e68a110536 0x58c18d86590c36 0x75e04c80a708f2 0x77e0df829d0e42)) (q (w 0x64027406b80d6 0xfe427c851f107e 0x1574093853b0a6a 0x1d2c1db81f48033) (w 0x1d643b186210a3e 0xfe432f86650a6e 0x11e400481b9086a 0x1c8a093c31b02c6))) (q (q (w 0x120c29d83f90ede 0x75c1508019024e 0x157426484790112 0x77c03587210012) (w 0x6e200cc07d0e1e 0x245c29b848307f2 0xe3c506406b8a4e 0x225427c84390876)) (q (w 0x8ca044c48d0aba 0xe94271412780ea 0x100c35184b906f2 0x66c40e82b5080a) (w 0x66e24687290dc2 0x2942ae800905e2 0x42c09386ba8373 0x1bc43708143103a))))) (q (q (q (q (w 0x2940dc821b105a 0x39c3918333056e 0xfe400483ed01d2 0xa742ae85170a2a) (w 0x276c0aa83470112 0x1c3c2ae8165091a 0x6637f807d0032 0xc6c23c86210381)) (q (w 0x6600c872680fb 0xb6c1ff83fb120d 0x13b425440e9908e 0x19da074c0e904be) (w 0x5562be812785b6 0x1d243a184730291 0x56444586d882cb 0xe5402641b98e7a))) (q (q (w 0x13bc12583790866 0x18dc32a8163020e 0x222c368404d87ba 0x1340e0c73702b2) (w 0xcc0dc89170906 0x1dc42208009109a 0x2a0c444404d87ba 0x41c1ee86330ec6)) (q (w 0x15f40b181b984c6 0x240ebc3dd0c76 0x2402681df8382 0x1cf40ac86d8809b) (w 0xd5c401883483cf 0x1bcc110899283d3 0x7a60f481590e76 0x1d641f080f907c9)))) (q (q (q (w 0x286c20581e90bf6 0x79c14a84bd059a 0xe5428184410012 0x1cdc0ac836e81f3) (w 0x6ac01582fc83d3 0x191c0a185c910d6 0x8840b183e1105a 0x18f41f2402b88e6)) (q (w 0x289401a8033104e 0x1b5201ac2210056 0xd40a1c73b02b2 0x2641bc839503d2) (w 0x1104004809f014e 0x88450486d083d7 0x58c39b874102b2 0xa74301857d04c6))) (q (q (w 0x7ac1ee804d0c76 0x23243a3404d8012 0x11cc3a241eb8e92 0x245c241842f02f2) (w 0x41c14f84ef03d6 0x19542e4816304c6 0x18ec2be82db0c6e 0x11843a241eb87ba)) (q (w 0x92c0f5803b08e6 0x1c8401dc163020e 0x15f40dc41078012 0xa4a0dcc3dd0c76) (w 0xf0441b80431446 0x1d0439f84670942 0x211c20981b902c6 0x19343198763020e)))))) (q (q (q (q (q (w 0x18ec2be82db0f06 0x19da021c00907ba 0x119c22581e50672 0x1d0439f85e5103a) (w 0x58c277824b0492 0xa74131825f02c2 0x15f43f282db0086 0x241ee863b0c66)) (q (w 0x62417e88ac8087 0x5e42e082690cce 0x88439489170906 0x1c8c230841f0e4a) (w 0x27c04c80a70012 0x18f40d5410782c6 0xce408c82fd07ca 0x1284015861500a6))) (q (q (w 0x118420f87250442 0x27c04c80a70e46 0x24083811982c6 0x4e448c41078e42) (w 0xba417d86f10c02 0xde414a881d059a 0x1c941108501053a 0x10c08380090e52)) (q (w 0xfe42018405009a 0xf3404041eb8032 0x1bd435f807900c6 0x119c250821b00a6) (w 0xde41b7873f103a 0x7ac08c87370e82 0x41c14e81090216 0x100c202804d0086)))) (q (q (q (w 0x10e004801907f2 0x14ec462848302c9 0x98c0b1872080f3 0x14a40264107853a) (w 0x15f4083853700f2 0x240ef83dd0c76 0x1e633e88b4809b 0x8842398091009e)) (q (w 0x120c27c85270e92 0x1f52027c53b0a6e 0x4263a481e70282 0x207409983450df1) (w 0x10440f8410b8286 0x42c0b2c4730faa 0x42429385330906 0x1a04004804f053a))) (q (q (w 0x2402781070bc2 0x20741a286f48213 0x149c36885370266 0x42439b874302b2) (w 0x52425288a28213 0x1d7c39284730586 0x42e24180090282 0x19f40af812b07c1)) (q (w 0x11cc04885c30c7e 0xffc1fd810b0286 0x14ec24181630882 0x18142088a768217) (w 0xcc11084730faa 0x4dc1f083e50286 0xf7c18f844107f6 0x178c3ac86810fb2))))) (q (q (q (q (w 0xa7413185dd0bc2 0x42e00481630216 0x167c3c188db044d 0xf22099c6b30d5a) (w 0xd6a09bc4f90a3e 0x4cc09b8537053a 0x50404780c1017a 0x1d040ac82210da2)) (q (w 0x134084810b0e6e 0x10c08080090032 0x18ec14e80f6809b 0xee0b183dd0076) (w 0x624344824b019d 0x107c0bc85c10cbe 0x1d243a3822108ce 0x14dc241851f0a4e))) (q (q (w 0x23e0b180090a76 0x65424181650e89 0xec39485270a66 0x58c13185e10d02) (w 0x2401d808f053a 0xf8401983e48077 0x15f43ac82db0cee 0x127c26b86870cf6)) (q (w 0x131420782e90ad6 0x120c1b9837503ca 0x14cc346829d103a 0x119c29385010a6e) (w 0x1d0439f87430442 0x1d12047c0090076 0x20dc095405580aa 0x19f4356815f07c2)))) (q (q (q (w 0x11cc04885c30c7e 0x58c1ff83fb00aa 0x14dc241851f03ae 0x29ba02ac0090a76) (w 0xb4c0f884db1462 0x1f5417d8411059e 0xfec392822108e6 0x177c2fe85e10d02)) (q (w 0x98c2f187d907ba 0x2402a829d02c6 0x120c28f859a80ab 0x19da048c53b0a6e) (w 0x18ec0ae80330afa 0xf740dc8847109a 0x5c3a68608819f 0x172445887590356))) (q (q (w 0x1a1c33e867b008a 0xe4c1c584d70102 0x884299868d0906 0x119c25080530d7e) (w 0x55200bc7410012 0x150440286b30672 0xffc1fd80170a3e 0x20740f28075019e)) (q (w 0x1afc0a38091053a 0x128430a80530dea 0x1d0439f822108ce 0x64026808f00aa) (w 0x43200bc0430012 0x286c2078121023a 0x12fc40e404d8ad6 0x1a341ba8393009a))))))) (q (q (q (q (q (q (w 0x79c29385370a66 0x1d6281809301f2 0x278c2e4875902bd 0x48c40d86670cbe) (w 0x29c04884a5006a 0x8840b1809f0132 0x136a040c00908e6 0xd41dd84a51492)) (q (w 0xf9201ac4730442 0x18fc0af808f8676 0xd41eb86590b86 0x1d4040829d0436) (w 0x7a40a1816308e6 0x29c04f80090882 0x198403c40758132 0xdd41c98179009a))) (q (q (w 0x14cc346848306e6 0x1c8c39485270a02 0x11cc11081630126 0x5c03a80090e4a) (w 0x13639080190086 0x88404084a10121 0xbf203cc4730012 0x19340af81ab0842)) (q (w 0xa7432c85c30c7e 0x27c04c80a700f2 0x11cc004822102c6 0x2408c83d70e4a) (w 0x5c03a804d0e42 0x52200bc0190086 0x1bb423989170906 0x98c14e82a30dd6)))) (q (q (q (w 0x10e31d857d02c6 0x884151813d0605 0x180c02187410dce 0x20a437540438c76) (w 0x5040ac86c2809b 0xa7441487d50dca 0x1341ee83f9009e 0x10c07d80090086)) (q (w 0xfe4085404d8012 0x13e00481630372 0x13c37384010381 0x5c0048019009a) (w 0x3ec1fc803a809b 0xee004804307ba 0x58c0dc83f900a9 0x1b9a01dc0090076))) (q (q (w 0x24026803b052e 0x1b8201dc0170032 0x5c01d8043814a 0xee05e816e802f) (w 0x1bfa026c75512e1 0x11cc0884017802e 0x13e00487250e42 0x1c402982d30859)) (q (w 0x136c252860480ab 0x171434083e102be 0x1d62ee85e10eb2 0xb5415089530bf5) (w 0xaf203cc21b100e 0x44a040c0b10156 0x18c04080ed0eca 0xa8414f80550d76))))) (q (q (q (q (w 0x1d202ac145053a 0x8843ea82630822 0x15203ac47302c6 0xfe436586f107d2) (w 0x110403a822100f2 0x6e423983ff07f6 0x1c7c004872502c6 0xb3c1c1404f809e)) (q (w 0x1d644a986550e9a 0x5b413085dd0bc2 0x1341918187090e 0x107c25087d30cd2) (w 0xfec1ff84730442 0x13c39181630372 0x13e39080090e4a 0xc8c47b880107bd))) (q (q (w 0x1d62be809a80ab 0x1b82027c04f0105 0x640278009052e 0x24e4321404f802e) (w 0x206c11c83e5094a 0xfec04f89e30676 0x170c31f815e8103 0x1724320815e8123)) (q (w 0x10b204dc6b30d5e 0x13ac04d8541094e 0x196421882a1053e 0x1e404080910cc2) (w 0x8841eb83ff07f6 0x174a03cc47302c6 0x61c243816b0492 0x19a402685710676)))) (q (q (q (w 0xac25083390c2a 0x2640538079006a 0x11cc1108163013e 0x20c39080090e4a) (w 0x5e00b8019009e 0x1e7432b80751501 0x206c11c84a50832 0x27ac44589650ae2)) (q (w 0x5043af80bd0182 0xc0c16780688057 0x1e0c301864d14be 0xac19183df0c76) (w 0x5c37f402b8282 0xec424b80d2802f 0x14040c187da806b 0x24178873b0e92))) (q (q (w 0xe540f287b0809b 0x14ac24c83790392 0xa7c29b853b0a52 0x10941ad829d0542) (w 0x13e00480c1017a 0x1592034c3b10ebe 0x14cc14e8497009e 0x1a439e85270a6e)) (q (w 0x27ac44583f907fe 0xd62027c0090282 0x88402740698a56 0xf4361404f8012) (w 0x14541f4813d1006 0x40c09340758a02 0x17ec2fe87590bbe 0xf418181e50d8a)))))) (q (q (q (q (q (w 0x14dc361829d103a 0x1d444483f90802 0x149c280851507d2 0x13c00482210e52) (w 0x5c00c871f009a 0x30405e835a807b 0x3f41ef404d8aca 0xe3c1800307ba)) (q (w 0xb4201ec0830079 0x1c7c280851507d2 0x125c2028532809f 0xf4027872880eb) (w 0x1d1201ec6ff0106 0x14dc28f8137036a 0x241a027c29d0542 0x85431f864d06ca))) (q (q (w 0x13c026816f041a 0xffc1fc89eb0266 0x1d7c05e80c11116 0x2a02027c0090282) (w 0x15042a28a310bb2 0x147c0a08133026e 0x13414e82a10a6e 0xffc06080bd0442)) (q (w 0x1d7c02789eb07f2 0x13e00481411116 0x58403cc033125d 0x1362040c1b9108e) (w 0xd6c0b784110cfa 0xc0c20884d88123 0x191c32186030d02 0x246048803307c2)))) (q (q (q (w 0x21340b08033039d 0xfe40dc88471112 0x26e004829d0a6e 0x20610d80811099) (w 0x24604884a10e45 0x190c23384a104ad 0x120c04883e5035a 0x26c04083f90a66)) (q (w 0x6b2040c0090442 0x18cc17a87631292 0x14dc1fc83dd1112 0x3b2048c009053a) (w 0x17401080bb06fe 0x8dc0bf83e50842 0x178c18b87590ca6 0x86c12f89750bba))) (q (q (w 0x13d4040824b0122 0x1b2c1f4851509e6 0xbc4027872501de 0x1bfc0048297084a) (w 0x236c12240218e3e 0x167c30182210602 0x3040238040809f 0xce40c583e08083)) (q (w 0x82023c4670312 0x8601e80170032 0x15c41f28a81126d 0x27c04c80a70676) (w 0xf8431e81a280bb 0xc601980310052 0x11c040c61500b9 0x27c36581ad0942))))) (q (q (q (q (w 0x24600482a10442 0x1ac417d82dd04b9 0x191c2bb86030afa 0xf942fa81bd02ba) (w 0x29c19d857100ba 0x17610d809f0132 0x1b2c0d684a1008e 0x1c940488221013e)) (q (w 0x6401086ff0012 0x119c3024021807a 0x30c0b083bb1102 0xf7c11383e10832) (w 0x13c31d86470cae 0x1341ff80bd0542 0x222c02089eb0ebe 0x268a027c2210282))) (q (q (w 0x19c411c8651043e 0x175411a89eb1112 0xa8416982f50ade 0x258a048c009053e) (w 0x10442bc409b824a 0x2524354879d0d5a 0x2ae11084670942 0x1bc2069c0c90135)) (q (w 0x127c06980ed8c2a 0x1c8c2118963003e 0x1c435d81510156 0x24110853d05e2) (w 0x17542528a2e81df 0x3bc169809105ea 0x109414e82a1053e 0x2414b86e10442)))) (q (q (q (w 0xb2421187fa81ef 0x2ac07787230a62 0x18c1b440ab8012 0x108419783170d76) (w 0x1f6432983e107be 0x3be2ee85e30eb2 0xc9416e88b10d59 0x430685f1094a)) (q (w 0x19dc54085890f62 0xfec07782db04be 0xb3c16980cf07fe 0xfa407b821b0156) (w 0x13c14b86cb0dc2 0x600484250e4a 0x18cc06e80c307bd 0x13e3af89eb0b2e))) (q (q (w 0x254c43c82a10f29 0x10b404840ab8ec6 0xb4c16782a105e6 0x175453e40918012) (w 0x1340b7821d0c9a 0x2ac16782d30122 0xffc06080bd009e 0x50444589eb0ebe)) (q (w 0x437f404d8012 0x129c04040018e3e 0x2640538571069a 0x206110804f8542) (w 0xdfc378801f01a5 0x1852048c4230dc2 0x1c8c4b18091093e 0x88429e82f1008e)))))))) (q (q (q (q (q (w 0xa7416880810123 0x1c60048071014a 0xf942a38949036d 0x17ec3ac876307c2) (w 0x264053807105f6 0x1082038c0090442 0xc404883e50ef2 0x29414e825b009e)) (q (w 0x27c36580090442 0x12844b187228063 0x14c421c404f893e 0x108c069801f0652) (w 0x13c02e80470e46 0x1b8437881450062 0xbc403886a70d96 0x884052809f0a7a))) (q (q (w 0x1c9437f871f0012 0x5c01e80210002 0x259454340018032 0x35c46d84170832) (w 0x17fc30083bd0ca6 0x6ac233818c802f 0x16f454081d30346 0xc04181857105a6)) (q (w 0x18042e380c101a2 0x21404a809d034e 0x7e00482210282 0x12ba000c0010e1d) (w 0x135c440867b0096 0x860e181d503a6 0xc60a080511045 0x1e0c08387e907b9)))) (q (q (q (w 0xf6343867d0afa 0x41c1fc82ed0bc5 0x137424189170a66 0x2dc3a18527007a) (w 0x241e1822108fe 0x5fc0038168807b 0x19f43c183df062e 0x108c4b1849f1342)) (q (w 0x11fc1a38503007a 0x1c8a01ec0090786 0x11e33d87590e96 0x191c339857d05b5) (w 0x1d2c25183ff07f6 0x12e00480b706a2 0xba43c981390ded 0x15ac14e881d059a))) (q (q (w 0x28ec3a386e9122e 0x136c241849f0096 0x3fc01e804709ba 0x1c9423f83c30442) (w 0x22140c6403d8012 0x21ac0d58a1d0092 0x58c03e85c70d0a 0x11fc04c80a70e86)) (q (w 0x11e00482210786 0x7341db8a0f0825 0xa7432c861b0c9a 0xf0c23f831b00d6) (w 0x1761a2881c8093 0x4b41fc86f5116e 0x1ae20c841312b2 0x127c48b819d0ad5))))) (q (w 0x1a0426e84db0906 0x1ac32b86510c06 0x24c02380490dce 0x8841e1847f014a) (w 0x12628184410012 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1121495274537025608),(1,1032472219230262768619867226132),(2,2576168108469219570802062398849049),(4,64),(6,991336),(7,419239840173649769038165437473756383617030),(8,9445818460256972906672),(9,571994795305676177631205367956),(11,11843318624621561061396),(12,132503232118904),(13,11342250036),(15,572019277834690581),(16,46491028231446437942300323817712892387762008847030511927250026502),(17,9113723006690698633380),(19,3984965149814424305732),(21,314470925859425769103951077396),(22,11342250049),(23,1144000075715223573),(24,2951807850303205875732),(26,77380476858810150056009748),(28,1085494517682479270),(29,8458012414493482243897679591669766),(30,42540346779374243916396081514172194836),(31,4685981958660025819204),(32,22541666254855),(33,10469416981),(35,5152296578070771162516730912514069),(36,348490520816760094181011282926556967936021),(37,279808000591844367052833103892),(38,38387564187324683368210452),(39,1121522209820385391),(41,508967238012248081),(42,31435797768478571651825669),(43,633880917380245477634362613828),(45,1031425481885687961),(46,9445881510650547789981),(48,4685981941616655671316),(50,5192928280799617484252817065279540),(52,138004615962798),(54,5192928282312693409305953810251796),(55,1153058405147156552),(57,77379960349984333063848105),(58,1153058958929928349),(59,62871780364728738858016908),(60,2619572779651260628996),(61,115461123627295157730795591),(63,132503634845865),(65,17249017982),(66,28789907477),(67,140754199969894),(68,1121528813735968956),(70,2576168107561233771858752144834566),(71,12617811653691869143046),(75,69217792390001096586739844),(77,5152348606011161011129184408559766),(80,1153058410314924184),(81,207264787529757),(84,468430990994866184),(86,1531364626969436348),(87,815233455163998236),(90,572019281995833385),(91,454903698095939604),(92,9445854487954010316969),(98,3800484165288668110868),(99,1153058405146492952),(100,87421443301508),(101,69826572509257),(105,42208039780443431003170278674921627780),(106,68916446482413364322820231),(108,136905372663992),(112,12654939368054990479380),(113,9408879933363091505321),(116,520002634509152747903598319136203340062740),(117,125909249663177),(118,711638567495409712),(127,43984827621405),(130,1040457421494231173),(135,1153058958258700445),(138,8117378109641878962228),(139,616563055752257290242543091865),(141,2854834346697052124168194368554325848656912404),(143,10470227989),(148,132507057471662),(151,77380661416342672922607775),(152,1153058409307897929),(154,23623598145),(155,1720513063076814975),(157,77380144857955817001377968),(159,508929299559120913),(165,16846012620),(166,9076883578784056991945),(167,1153054011597119655),(169,8707894651362471190696),(171,9445818459158333735113),(179,2028471240789184247522608021692422),(184,6936804533563708219540),(189,125909249466541),(191,8449626707038980866180),(199,62128581582918),(200,5152326320370259973581691314823300),(201,5192915885378669781980132489371673),(204,8412688188944011034756),(205,5192905997880386271593996898779164),(208,140754199969918),(210,129757070459037),(212,1531365176054161629),(215,101716705206406),(217,255046175868080580716178645015),(218,945824577910272768729101639724),(221,1031425481885687944),(223,1026860850771992596),(230,12101532526851450544135),(232,138004548853956),(238,4624934140076169162931527503552660),(240,1153058958325833902),(246,7221171710697965655435192604336196),(247,121503618998345),(249,88521223381022),(250,945824577910313307722951958572),(256,1153058407294771353),(259,62128581582868),(260,131948442607689),(265,314470924531206140505029230596),(267,132506520682660),(277,1153058407294894233),(284,224307956105297),(294,55616823422433217687486599),(296,1112515015532159109),(297,9224480046622017282195),(300,1153058410314768537),(307,140204444131497),(308,4169450606598893871121),(315,871613163358730152190274871302),(324,125909249401001),(330,1153061708849864894),(331,4362510365),(338,633902378359595188227398795423),(340,9076883578784056729766),(342,9187519004479516360838),(344,6789217066326523355284),(348,8120606749),(360,12080840725),(364,9482657879368595177620),(365,11363487112520941248532),(379,115465402853042608893599793),(383,7969898738139854856261),(386,7140101492196798535235544411217940),(396,59319375457727419266929824693026824254),(398,1080973874617876581),(413,1955489992997716795398),(418,1153061707842969759),(420,828761848245624985),(424,62129319936073),(433,8449514110451293954201),(437,8412688185645274824836),(440,224306412503116),(447,725163654659670032),(450,1040457421158785193),(464,1860056472676327497),(469,9408961005855784272044),(475,1477237857684365380),(493,12654934852911363571780),(504,62129185718345),(505,9445858998151043162293),(510,140202699489439),(522,9664602193),(528,193521630322705),(533,17249017968),(547,572019282063188041),(550,9187383865151929393300),(551,1121531561642467481),(552,1148548762367180998),(556,140204444623032),(580,3557007385),(586,77380144857956366622785709),(589,88521357631504),(590,6896831388063330935390552763957301),(610,633902378359608698477062373582),(649,9187591057124946780308),(662,77380661402821424854696095),(680,1121531560635736217),(694,1387176309222187028),(699,3514711),(702,3547445),(704,140204444598494),(713,140753327587507),(719,3547417),(720,140754200355032),(743,1080989261941514281),(764,572024228254588959),(769,3547457),(770,30830929165428868883472390),(778,572017630178050079),(782,3449161),(783,2695238),(787,1278045),(800,3449175),(809,3514721),(832,3481969),(841,544971293066657824),(848,9445881516151260635312),(852,38387564232378273640202288),(933,22952075337),(935,131956831363177),(937,6936804533563372576901),(940,3383639),(943,17593863946260),(945,3383679),(949,9187564042126802616504),(953,1121523314298650777),(954,279796513545776008663348224020),(961,3416405),(967,2892097),(973,140754603049148),(974,4685968426419525910560),(976,1112492474403037332),(981,13134635780416750518308),(982,1153054011127726268),(984,3320765255823988736044),(985,846777897163399315),(990,140754267373629),(992,131956697145449),(994,1153058958325751965),(996,1153054009516851357),(1005,17114800312),(1009,8120729620),(1011,13577312605488242303024),(1016,1153054009718055081),(1018,6174277654),(1019,5368971286),(1021,8707894651362471149736),(1022,136901613223960),(1023,1040450824827363480),(1027,1441221704109391903),(1033,12685058222),(1037,27381178446),(1038,12685000861),(1045,10469187605),(1047,125357748330601),(1053,1121523316177813670),(1057,193528072994848),(1059,6174588948),(1061,186923755315220),(1066,15302459461),(1072,13023910282177444184112),(1073,34156139369258139599110176),(1075,141303955308656),(1082,34154847944022551831978004),(1092,6174277652),(1093,50581897388057),(1097,1035937876733272169),(1098,1153058959735431356),(1100,9408879935013365555335),(1104,66497856797758229383905413),(1106,1535784104560762918),(1113,1153061708849987774),(1118,22817759300),(1122,140204444328124),(1133,1261030437799796741),(1154,140203907260589),(1158,1153054011127464123),(1159,9076883578782177681577),(1160,9445858998149767930030),(1161,21542699040),(1162,1121528812125200541),(1163,140204444582076),(1166,140754267054173),(1169,140204444623064),(1178,1153058959735431388),(1184,2147721236),(1186,4362313748),(1189,14093884491596093202463),(1192,30225949719762040749342724),(1194,140754200355000),(1195,14831321108),(1196,193519415730207),(1197,129757876101284),(1198,140752186679453),(1199,129757876101316),(1200,136905708413112),(1201,136905171460325),(1202,224851805790212),(1206,463926291855605780),(1212,1148544913740783817),(1214,9445881521099398504670),(1221,1148553161084362911),(1227,132506520928420),(1232,111225344864159681416273961),(1236,9445881516149314232496),(1240,14832050244),(1244,140203907653852),(1248,77380144857966263435600069),(1255,8892371076208741654664),(1259,1148550411634393254),(1265,224853684822022),(1269,6107168788),(1274,140203907670206),(1287,418877649855881222),(1291,103366958011695728187981828),(1297,210015244632155),(1298,30830486416546749686530052),(1302,136903694680166),(1307,126451958227045),(1308,126459139006569),(1309,136905774579814),(1313,35736208482324),(1318,1540371276267053282),(1319,126457663250583),(1321,1540345435260485768),(1324,30830597097011191943839748),(1330,3800484193328966434857),(1334,193521630543945),(1340,14094375442785053433966),(1343,13221437460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s801244 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xf5c0e683b7141d 0x1a1430e86530826 0x127c4d0806b8cfe 0xf0c23f804912c6) (w 0xf5c1ed40498012 0xf0c1a883330e96 0x11fc024872300e3 0x21d201ec03d0e4a)) (q (w 0x17429b40498282 0x104c4ac83f90dde 0xc6c24e405d8a4e 0x19343c183c308e2) (w 0x43a03ec64f0c3a 0x12f425f8379103a 0x1f4382896300ea 0x3fc36e852700ba))) (q (q (w 0x1ec202ec0090786 0x79410e84a30492 0x207426e84d504be 0x15f43408483053a) (w 0x191c32185330a6e 0x1c41fc83ff07f6 0x1c1c1a8874b08ca 0x3fc36e852700ba)) (q (w 0x1c2438680090786 0x1a429d403d807a 0xc202ec81d0a6e 0x88407640318786) (w 0x37c073809b0e4a 0x16844b18955093e 0x4c40df853d05e2 0x111c3a040698012)))) (q (q (q (w 0x1ef203ec5cf0e7e 0x7940da80e90a3e 0x15f4358805d05b6 0x15dc1fc83ff07f6) (w 0xccc3a588470c8e 0xb6c3d8405d8e8a 0x1c8a040c57d0742 0x1f402e847f088e)) (q (w 0x1ba202ec009016e 0x1a402e86eb016a 0x17601e8009052e 0x180c3ac8807011d) (w 0x63c32b864b066a 0x732034c09f14da 0xdc44f183350c3e 0xf5c1ff83fb007e))) (q (q (w 0x24110847f00d2 0x17401e8725007f 0x20ec3a3403d8dfe 0x1dd41978333030a) (w 0x12611081410092 0x51429880b11141 0x1bec4af817f087a 0xf7c0d48959062e)) (q (w 0x19f434287830ca6 0x108c4b1849f1342 0x1762a988670012 0x1a043f3804b09b9) (w 0x88423f874b0c86 0x1743a383c30012 0x2dc3a180490db2 0xf0c07f86ed08fe))))) (q (q (q (q (w 0x1262a9800910ce 0x12e1e1847f00d5 0x11e2208963008d 0x127c02380710e8d) (w 0x884024804b0fce 0x154c004886708fe 0xb3c1698080808f 0x1f9c35486870cf6)) (q (w 0x1261e1822108fe 0x12424f8963037d 0x2410383ff07f6 0x11c23f84470e46) (w 0xf40238725007e 0x84c3fb403d8dfe 0x1e3c4ac403f8272 0xf43874047900e))) (q (q (w 0x1c9c00cc0190002 0x12604f833a807b 0x16a025c27906c5 0x154c097405b84f2) (w 0x1962aa806480bb 0x2992034c2c70f65 0xb1c032406b8636 0x1c6281896080cb)) (q (w 0x6ba03ec27d0ee5 0xcf44d4803901aa 0xfb402e840f0796 0x154c293892312fa) (w 0x25f429b83f5118a 0x275a02ec5530a4e 0x204c0ff81fb0276 0x12c44fa83ed00ba)))) (q (q (q (w 0x17613e85531246 0x20616380b30f41 0x23e4b084f50ed5 0x24141f983fd0549) (w 0x2462a985270a02 0x50404ac91d1111 0x1ff42a985270012 0x6439487db04aa)) (q (w 0x2c6452884a8157 0x236c1f08a590831 0x1ac42cf86410ca6 0x106205ac6b30d5e) (w 0x1544b2823910c2 0x1c94241822108e6 0x2474163855d0a72 0x22244f586e107f2))) (q (q (w 0x240a0875f128a 0x26c09f849a80ab 0x2474370855d0e4a 0x15439088890802) (w 0x2ec05e80b5026e 0x290c020875f0de2 0x110403e86cb0282 0x1c7c29e800905e2)) (q (w 0x15744ab87ac80ab 0xb4c01040b5858e 0xc0c1ff83fb059e 0x128400b88890f3a) (w 0x2d439284670442 0x31439080410202 0x5e12a80090282 0x50400b89410dc1)))))) (q (q (q (q (q (w 0x5e00480550e46 0x204010c9450dc1 0x1b2c3fe83e9089e 0x1c7c12a8009002e) (w 0x138c0fe81c8802f 0x9f4115404189d2 0xf2c0bd804080ab 0x5c055404189f2)) (q (w 0x157402a40178032 0x5e00b86fe80ab 0x1d643a585a10e45 0xfb40a080dd0b2e) (w 0x157406683470012 0xc4392405180a2 0x2c2018c0510012 0x11e4054896d033e))) (q (q (w 0x1c439088550e46 0x772028c347011e 0x34a040c72103de 0x2cc1a4808102fa) (w 0x1c8c17882c703e6 0x2429e87250196 0x11c01080818de2 0x1b2c39283c30442)) (q (w 0x9543fe800900a2 0x2ac00b86ff0062 0xd1437840178032 0xfe429b881d1486) (w 0x24244888b0dc2 0x1ca436585530a4e 0x1ca2018c2850e1e 0xc601880478fb6)))) (q (q (q (w 0x3840d8838d14a5 0x124414e84e90a66 0x1b41fe88c5079e 0xb42a985270a02) (w 0x1b2c52186f10282 0x116c3928009050a 0x1312028c009005a 0xd7c20387f106ee)) (q (w 0x126448b843f103a 0xba40f0852d02e6 0x1c8401a83fd1166 0x154c378851500a2) (w 0x1c8c52185010a4e 0x1c3c394871f0d96 0x11c0188009050a 0x13b40074031802e))) (q (q (w 0x15f43b180dd0a82 0x106432b864b0b3e 0x89410e84d3099a 0x30405e804d0056) (w 0x3e00481410ebe 0x14dc29d852b0251 0x12ec273402b903a 0x1f240a540358796)) (q (w 0xc8c046404d8a6e 0x3840d98a1709da 0x30444583ff13d6 0x1c82028c1410ebe) (w 0x13414e805102ae 0x1c8c015822d006a 0x3c392855d0236 0x50444586e107f2))))) (q (q (q (q (w 0x24016871f052e 0xa14365800f8e1e 0x51406480f2806b 0xf8417f8958809b) (w 0x1e0c320865307be 0x252c35686af0d62 0x1c84128804d0de2 0x1574391872508b6)) (q (w 0x1dcc2a883e900ce 0x1b2c06386e1005a 0xd400482970e3e 0xc400b870f001e) (w 0x25842798094801f 0x1c94018c27b0aba 0x1640dd8190806b 0xb1c03487530016))) (q (q (w 0x9ec1338021009b 0x25a010c0310012 0x6ec02c805f015e 0x116c44487210802) (w 0xd401087230036 0x240a0827b04aa 0x116c00d40218e3e 0x28b439087250037)) (q (w 0x1b2c02a83e90096 0x8438f827b04aa 0x282007c017001e 0xd1c39485010aa6) (w 0xa143654021819a 0x1d24238802c8063 0x840188046806b 0x282010c017001e)))) (q (q (q (w 0x1c8c39285030aba 0x11c422f80cd068e 0x13a2023c009005a 0x12340158073045a) (w 0x1b8439283f90aba 0x244a280611116 0x11c3878721068e 0x3641048a2c8057)) (q (w 0x11c42158086808f 0x26c378405188be 0x10844ac80bb06fe 0x1e0c3ac864d07ca) (w 0xf0c29e82f10c66 0xbdc26c40598e4a 0x15dc340864b0d62 0xf8424186430eb2))) (q (q (w 0xf7c18b834b12be 0x13c1e1872300b2 0x1c3c392829708ca 0xd1c1f68721011e) (w 0xc40288009008e 0x84004802d0056 0x2582010c017001e 0xb401a845f1476)) (q (w 0x3941f6402b8012 0x2e401182d90a36 0x8e13d81bb02ee 0x142015c02b0e85) (w 0x1c84004802d04f6 0x3c01083470046 0x14e2007c727002e 0x5e1fc831703a2))))))) (q (q (q (q (q (q (w 0xe400881f9032d 0x1e00383790023 0xe4008803706cd 0xf2c003832d0ffe) (w 0x1428f8192800f 0x1c8c40d8461083e 0x259439486ff0e42 0x160048141013a)) (q (w 0x19941fc83d703d9 0x1c8c04284610fea 0x50404986ff0e42 0x120c2c940118012) (w 0xcb4012802704de 0x140084021862e 0xde41ca8007000b 0x954163891512ba))) (q (q (w 0x243402040078aba 0x1c1bc8895091a 0x20ac163891512ba 0x1e12a87fd0aba) (w 0x258428982c7023d 0x1e00380930023 0x1ca437f801f0e49 0x43658007003f)) (q (w 0xdb2003c347001e 0x124c0c0801d004a 0xf2c44a853504de 0x14541bc84f309ee) (w 0x24c2ae891512ba 0x1b2c00f882b058e 0x3c1a380070002 0xe542d080048003)))) (q (q (q (w 0x2454044895d06f2 0x95441582c70aba 0x641f686cb003e 0x1fd2000c00f0002) (w 0x2ec09681510c4e 0x1aec03180f101ea 0x1c9423384a100a6 0x24c39486ff0e46)) (q (w 0x15403e827d07d2 0x400780190012 0x1ac02b8626800b 0x1c8c390885508da) (w 0x23c038855d0e3e 0x1eaa003c6ff04fa 0x56c16a85f90632 0xd2404083fb07fe))) (q (q (w 0x173c18e83f10786 0x1c7c39088550e4a 0x1c004827d05e2 0x194c09a401d8dfe) (w 0x1f9c30a86850102 0x1c94027847f0442 0x1bfc004827d0e3e 0x643948007003a)) (q (w 0x63938001000a 0xd9a002c3ed1245 0x167c1d480db008a 0x12dc1e586470b02) (w 0x11841bc83e50042 0xb1c4ae80bf083e 0x504378872307e6 0x247402e811f0e42))))) (q (q (q (q (w 0x144b087fd0122 0x95400485270126 0x1da002c5530a02 0xed435d82eb028e) (w 0x11cc4318269052a 0x1c941bc81410442 0x7640f186cb0e42 0xfe424181c5038e)) (q (w 0x1f143cd88c50756 0xbc429382c712ba 0x1408f85530a02 0x12e44e040058012) (w 0x1454488843f07da 0x225422c82b304ca 0x154c2808527091a 0xb344898300800f))) (q (q (w 0x1c941bc8221052a 0xfe403a895d0a02 0x5042a985270f8a 0x24007811f0d96) (w 0x3c0028007007a 0xf412c8001007a 0x1bfc00085530a02 0x10c38740018e4e)) (q (w 0x1e017871a800b 0x1fda00cc2d1001d 0x143928151082a 0x113409682010aba) (w 0xa1403380f10176 0xfa400780930002 0xa140d0401d8032 0x7e00080190106)))) (q (q (q (w 0x117c392808f0e41 0x24043802d0196 0x4142806f0043 0x9600f801d0032) (w 0xab2013c01d0e3d 0x6a40a28013049a 0x108c00280590de2 0x400c82850126)) (q (w 0x3c052801d0012 0x9c012855d003e 0xf0c01f40058e46 0x1c942388721000a) (w 0x3c05380990012 0x9c012855d003e 0x9c012855d0412 0x1c3c0048001005a))) (q (q (w 0x24c00880d8800b 0x6c390401184f6 0x134138872302ee 0x44392811f058e) (w 0x95400780930e3e 0x4002826704f6 0x24023802c8023 0x9ec008834707da)) (q (w 0xdaa008c001000a 0x45c0ba8199149e 0x1f4033804b01e2 0x438f827b07d2) (w 0x44002800f0126 0xb42388724801f 0x2439080210aba 0x3c1a380230056)))))) (q (q (q (q (q (w 0x4002827b04ce 0x204c0b840018e4e 0x1f8c00b83dc800b 0x428686910f06) (w 0xf840a08304801f 0x1c3423587468023 0x12417a856c8027 0x256420c85410a8e)) (q (w 0x1a6c2be8397073a 0xcc34c86530ec6 0x1a3c3ac83e507c2 0xfec30240178a1a) (w 0xf94019827707fe 0x1e0c1f080170033 0x194c34787590d22 0x1f8a00dc50d0d32))) (q (q (w 0x3ac1bc81a5000e 0x1c34240873d029a 0x1fec0ed8439062e 0x256c2118001001a) (w 0xe740fa4007891a 0x147c00483e114f2 0x5341bc401d8a72 0x14e200fc4f30a52)) (q (w 0xa010c48d1362 0x150416a84ed0092 0xcc2218a230a8e 0x341f0801707ca) (w 0x1a3c3b187590d22 0x11f439240038a1a 0x11dc39040238dfe 0x96000800d0dfe)))) (q (q (q (w 0x12340a986a1000d 0x1c2aa80250846 0x76c2798020800f 0xc5c4ad87fb000e) (w 0x9424684230872 0x13cc15440078002 0x204c1fc814f126a 0x10e418b80ad07b2)) (q (w 0x7a013c48d0846 0xb1c39e802101d6 0x155438686ed0902 0x1e0c1ec80270802) (w 0xc5c003850d0d22 0x400684230872 0x2542003c025091a 0x104c045803306f6))) (q (q (w 0xf6400a83e507c2 0x1e0c3ac865307ba 0x1a44347869907f2 0x4c1a3850d1372) (w 0x400680071126 0x72003c025084a 0x1d6426481cb03b6 0x256c220868f0ec6)) (q (w 0x10e418b83d907f2 0x1e0c012848d0846 0x4003850d0d22 0x1814163807a8027) (w 0xffc1f280330dc2 0x1d641f080a3117a 0xfe4220868f0ec6 0x1434348878307b2))))) (q (q (q (q (w 0x120437f401d8002 0x108c21c8317003a 0x40068025091a 0x123421180130ff6) (w 0x1c5a003c007004a 0x341ce84430032 0x1c8c23586fe8027 0x1e000800d000e)) (q (w 0x400380230019 0xf841cb8018800f 0x1c6c37d847512b2 0x1a443c1800d0e86) (w 0x1a64329868f0eb2 0x1fc24a80e28033 0x25f417384510812 0x149c2aa89f50962))) (q (q (w 0x293200ec0070e52 0x2400e80190962 0x143434787590882 0x124c350401d8002) (w 0x262c173807f0392 0x1c394855513ea 0x289200fc01d09ea 0x22c1a58015072a)) (q (w 0xfd41ee83d9081e 0xcc48781e107f2 0x25f41f283e1065e 0x7c00c855513ea) (w 0x3400e84f509f2 0x1e0c22080070012 0x143434787590d22 0x117438b40158002)))) (q (q (q (w 0x28dc00640198e2a 0x5600a87210002 0x11d400ec4410035 0x543878721001a) (w 0x6a00fc0010012 0x7c00c847508ba 0x40048015001a 0x1cfc23480028047)) (q (w 0x7c00c8023001a 0x40048015001a 0xf8403c83e48007 0x1ca200ac68f0eb2) (w 0x661ec83f91372 0x428686910f06 0x12342118439062e 0xd3c4ac401f8006))) (q (q (w 0x1a3c3ac801507c2 0x27c00e86990ca6 0x14343f18099014e 0x2400f870f001a) (w 0x12342118439062e 0xea00ac0010006 0x35c14e802906a6 0x5043f1800f01ba)) (q (w 0x1a44212800d013e 0x24286869b0b3e 0x64001400f8002 0x428686910f06) (w 0x26e40cd879a8033 0x10e427a87290aaa 0xbc415c8019062e 0x40048003091a)))))))) (q (q (q (q (w 0x194c42184e88033 0x143434986990416 0xfe414e86df027a 0x4542aa879b00ca) (w 0x400480190e36 0x1324001848d084a 0xd2c0b34019800e 0xcc02483dd07be)) (q (w 0x151c1a78012803b 0xf9400e82d512b2 0x3400783e1002e 0x1d643488783084a) (w 0x1a64329868f0ec6 0x123400080090a1a 0x1c3c00c80150006 0x273c05982b08007))) (q (q (w 0x194c00886ca801f 0xc5c42a859f0eb2 0x1f8c34d868f0d32 0x4628383ef0a1a) (w 0x21543708067001d 0x4413c89450fc6 0x40048003000e 0x1a6404286ca801f)) (q (w 0x19c41740118a1a 0x4413c8005139e 0x40018007001a 0x3451c800f0126) (w 0x47c3f140058002 0x13e418b8021058e 0x16c0bb8997042e 0xc0038001000a)))) (q (q (q (w 0xc3e0800c8007 0xf5412940058002 0x38c44c83790016 0x1ca4293850512f2) (w 0x1c7c00d810501d6 0xc004872508f6 0x1c21182890882 0x1c3c000800d000a)) (q (w 0xc000800d0e9e 0x453f83848013 0x1d3c00380050012 0x2e0018001001a) (w 0x2438f804b0021 0x11ec0008005000e 0x400680030e4a 0x16))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h27 h28 h42 h43 h47 h48 h58 h59 h62 h64 h91 h112 h116 h122
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u44 := (R u48 (R u43 (R u42 Z2224 42) 43) 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u126 := (R (R (R Z4063 u27 27) u62 62) u91 91)
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s801244 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1167 85),(R u48 (R u42 Z2342 42) 48),Z3618⟩,⟨Z401,Z1438,Z2667,Z3829⟩,⟨Z671,(R (R Z1631 u28 28) u64 64),(R u121 Z3026 121),Z4019⟩,⟨(R Z932 u81 81),(R u37 Z1910 37),Z3351,(R Z932 u81 81)⟩⟩,⟨⟨(R u65 Z69 65),Z1200,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3658⟩,⟨Z476,Z1511,Z2811,Z3870⟩,⟨Z766,(R u42 Z1730 42),(R u57 Z3117 57),(R (R Z4057 u27 27) u91 91)⟩,⟨Z1001,(R Z1983 u47 47),Z3441,Z1001⟩⟩,⟨⟨(R u65 Z130 65),Z1227,Z2594,Z3719⟩,⟨(R u43 Z521 43),(R u126 Z1542 126),Z2851,Z3917⟩,⟨(R u48 Z796 48),Z1810,(R (R (R Z3232 u47 47) u59 59) u64 64),Z4144⟩,⟨(R u21 Z1050 21),(R u48 Z2025 48),Z3508,(R u21 Z1050 21)⟩⟩,⟨⟨Z184,(R (R Z1312 u28 28) u58 58),Z2651,Z3776⟩,⟨Z602,Z1583,Z2899,(R (R Z3945 u27 27) u91 91)⟩,⟨Z897,Z1859,(R u126 Z3305 126),Z897⟩,⟨(R u85 Z1111 85),(R (R (R (R u43 (R Z2191 u41 41) 43) u44 44) u47 47) u59 59),Z3568,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1180,Z2424,Z3635⟩,⟨Z406,(R u21 Z1449 21),(R (R Z2777 u53 53) u62 62),Z3833⟩,⟨Z713,Z1647,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4030⟩,⟨Z946,(R u101 Z1933 101),Z3410,Z946⟩⟩,⟨⟨(R u1 Z90 1),Z1213,Z2557,Z3668⟩,⟨Z480,(R Z1525 u62 62),Z2823,Z3880⟩,⟨Z774,Z1754,(R u126 (R u121 Z3137 121) 126),(R (R Z4064 u27 27) u91 91)⟩,⟨(R Z1014 u28 28),(R u101 Z1995 101),Z3458,(R Z1014 u28 28)⟩⟩,⟨⟨Z151,(R u57 Z1242 57),(R Z2616 u59 59),Z3756⟩,⟨Z539,(R u126 Z1546 126),Z2859,Z3923⟩,⟨Z806,Z1819,(R (R Z3237 u47 47) u59 59),Z4164⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2034,Z3515,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z258,(R Z1336 u122 122),Z2655,Z3784⟩,⟨Z611,Z1599,(R Z2911 u116 116),Z3954⟩,⟨Z902,(R Z1868 u116 116),Z3319,Z902⟩,⟨(R u21 Z1131 21),Z2269,Z3599,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1190,(R u48 Z2450 48),Z3644⟩,⟨(R u65 Z443 65),(R u21 Z1458 21),(R u126 Z2793 126),Z3859⟩,⟨Z721,Z1656,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4035⟩,⟨Z969,(R u101 Z1939 101),Z3427,Z969⟩⟩,⟨⟨(R u1 Z102 1),Z1217,(R Z2565 u58 58),Z3690⟩,⟨Z496,Z1532,Z2837,Z3885⟩,⟨Z783,(R u43 Z1770 43),(R u126 Z3199 126),Z4075⟩,⟨Z1032,(R u101 Z1999 101),Z3495,Z1032⟩⟩,⟨⟨Z161,(R u121 Z1271 121),(R Z2641 u116 116),Z3761⟩,⟨Z567,Z1561,Z2875,Z3932⟩,⟨Z814,Z1831,Z3260,Z814⟩,⟨(R u21 Z1080 21),Z2056,Z3522,(R u21 Z1080 21)⟩⟩,⟨⟨(R Z296 u69 69),(R Z1340 u122 122),Z2659,Z3810⟩,⟨Z615,Z1606,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),(R (R Z3965 u27 27) u91 91)⟩,⟨Z920,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3325,Z920⟩,⟨(R u21 Z1141 21),(R u37 Z2284 37),Z3608,(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1195,(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3652⟩,⟨(R u42 Z469 42),(R u85 Z1481 85),(R u126 Z2797 126),Z3863⟩,⟨(R Z748 u47 47),(R u42 Z1723 42),(R Z3101 u122 122),Z4046⟩,⟨(R (R Z988 u81 81) u91 91),(R u37 Z1961 37),Z3433,(R (R Z988 u81 81) u91 91)⟩⟩,⟨⟨(R u65 Z125 65),Z1222,(R (R Z2588 u116 116) u122 122),Z3713⟩,⟨(R Z507 u106 106),Z1538,Z2841,Z3897⟩,⟨(R u48 Z787 48),(R u43 Z1785 43),(R u126 (R Z3209 u122 122) 126),Z4107⟩,⟨(R Z1040 u116 116),Z2017,Z3501,(R Z1040 u116 116)⟩⟩,⟨⟨Z177,Z1296,(R Z2645 u116 116),Z3765⟩,⟨(R (R Z589 u28 28) u44 44),Z1573,(R Z2883 u64 64),Z3939⟩,⟨(R Z829 u112 112),(R Z1843 u44 44),Z3295,(R Z829 u112 112)⟩,⟨(R u85 Z1106 85),(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3559,(R u85 Z1106 85)⟩⟩,⟨⟨Z346,Z1434,Z2663,Z3825⟩,⟨(R Z643 u5 5),Z1620,(R u121 Z2939 121),Z3977⟩,⟨Z925,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3331,Z925⟩,⟨(R u85 Z1156 85),Z2329,Z3613,(R u85 Z1156 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1168 85),(R u126 Z2365 126),Z3619⟩,⟨Z402,Z1439,Z2753,Z3830⟩,⟨Z678,(R (R Z1632 u28 28) u64 64),(R u121 Z3027 121),Z4022⟩,⟨(R Z934 u81 81),(R u37 Z1911 37),Z3357,(R Z934 u81 81)⟩⟩,⟨⟨(R u65 Z70 65),Z1201,(R u121 Z2516 121),Z3661⟩,⟨(R u42 Z477 42),Z1512,Z2812,Z3871⟩,⟨Z771,(R u42 Z1732 42),(R u57 Z3118 57),(R (R Z4058 u27 27) u91 91)⟩,⟨(R Z1010 u28 28),(R u101 Z1985 101),Z3445,(R Z1010 u28 28)⟩⟩,⟨⟨Z139,Z1228,Z2600,Z3721⟩,⟨(R u43 Z525 43),Z1543,Z2852,Z3918⟩,⟨(R u48 Z797 48),(R (R Z1813 u97 97) u107 107),(R (R Z3233 u59 59) u64 64),Z4147⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u48 Z2028 48),Z3509,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z185,(R (R Z1314 u28 28) u58 58),Z2652,Z3780⟩,⟨Z604,Z1587,(R Z2906 u116 116),Z3946⟩,⟨Z898,(R Z1865 u116 116),(R Z3315 u112 112),Z898⟩,⟨(R u85 Z1112 85),(R (R (R u43 (R Z2192 u41 41) 43) u44 44) u47 47),Z3569,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1182,Z2428,Z3637⟩,⟨(R u1 Z408 1),(R u21 Z1452 21),(R (R Z2778 u53 53) u62 62),Z3835⟩,⟨Z717,Z1653,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z4031⟩,⟨(R (R Z957 u17 17) u27 27),(R u101 Z1934 101),Z3412,(R (R Z957 u17 17) u27 27)⟩⟩,⟨⟨(R u1 Z91 1),Z1214,Z2560,Z3670⟩,⟨Z486,Z1527,Z2824,Z3881⟩,⟨Z775,(R (R Z1760 u97 97) u106 106),(R u126 (R u121 Z3138 121) 126),Z4067⟩,⟨(R Z1015 u28 28),(R u101 Z1996 101),Z3460,(R Z1015 u28 28)⟩⟩,⟨⟨Z155,(R u57 Z1245 57),(R Z2618 u59 59),Z3758⟩,⟨Z543,Z1547,Z2865,(R (R Z3924 u27 27) u91 91)⟩,⟨Z808,Z1821,Z3257,Z808⟩,⟨Z1076,Z2043,Z3517,Z1076⟩⟩,⟨⟨Z262,(R Z1337 u122 122),Z2656,Z3786⟩,⟨Z612,(R Z1600 u91 91),(R u57 Z2923 57),Z3957⟩,⟨Z903,(R Z1869 u116 116),Z3321,Z903⟩,⟨(R u21 Z1132 21),(R (R (R Z2270 u106 106) u107 107) u112 112),Z3602,(R u21 Z1132 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1191,(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64),Z3645⟩,⟨Z459,(R u21 Z1462 21),(R u126 Z2794 126),Z3860⟩,⟨Z723,Z1657,Z3088,Z4038⟩,⟨Z972,(R u101 Z1941 101),Z3428,Z972⟩⟩,⟨⟨(R u1 Z103 1),Z1218,(R Z2566 u58 58),Z3707⟩,⟨Z497,(R u126 Z1533 126),Z2838,Z3886⟩,⟨(R u48 Z784 48),(R u43 Z1773 43),(R u126 (R Z3205 u122 122) 126),Z4076⟩,⟨Z1036,(R u101 Z2000 101),Z3496,Z1036⟩⟩,⟨⟨Z163,(R u121 Z1280 121),(R Z2642 u116 116),Z3762⟩,⟨Z570,Z1562,Z2878,Z3933⟩,⟨Z815,Z1834,(R u126 Z3291 126),Z815⟩,⟨(R u21 Z1081 21),(R Z2059 u112 112),Z3524,(R u21 Z1081 21)⟩⟩,⟨⟨(R Z323 u5 5),Z1431,Z2660,Z3816⟩,⟨Z616,Z1608,(R u121 Z2935 121),Z3969⟩,⟨Z922,(R u101 Z1889 101),Z3326,Z922⟩,⟨(R u21 Z1142 21),(R u37 Z2285 37),Z3609,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1196,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3653⟩,⟨(R u42 Z472 42),(R u85 Z1487 85),(R u126 Z2799 126),Z3864⟩,⟨(R Z749 u47 47),(R u42 Z1726 42),(R (R Z3102 u116 116) u122 122),Z4049⟩,⟨Z989,(R u37 Z1962 37),Z3434,Z989⟩⟩,⟨⟨(R u65 Z126 65),Z1223,(R (R Z2589 u116 116) u122 122),Z3715⟩,⟨Z512,(R u126 Z1539 126),Z2842,(R (R Z3902 u27 27) u91 91)⟩,⟨(R u48 Z790 48),(R Z1788 u33 33),(R u126 (R Z3210 u122 122) 126),Z4110⟩,⟨(R Z1041 u116 116),(R u48 Z2019 48),Z3503,(R Z1041 u116 116)⟩⟩,⟨⟨Z181,Z1305,Z2648,Z3773⟩,⟨(R (R Z590 u28 28) u44 44),(R Z1574 u27 27),(R Z2884 u64 64),Z3940⟩,⟨Z883,(R Z1844 u44 44),Z3299,Z883⟩,⟨(R u85 Z1107 85),(R (R u42 (R Z2139 u41 41) 42) u44 44),Z3560,(R u85 Z1107 85)⟩⟩,⟨⟨Z353,Z1435,Z2664,Z3826⟩,⟨Z645,(R (R Z1628 u28 28) u64 64),(R u121 Z2941 121),Z3980⟩,⟨Z927,(R u37 Z1906 37),Z3337,Z927⟩,⟨(R u85 Z1157 85),(R u48 (R u42 Z2330 42) 48),Z3614,(R u85 Z1157 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1170 85),(R u126 Z2375 126),Z3620⟩,⟨Z403,Z1440,Z2765,Z3831⟩,⟨Z697,Z1641,(R u121 Z3036 121),Z4026⟩,⟨Z936,(R u37 Z1913 37),Z3359,Z936⟩⟩,⟨⟨(R u65 Z71 65),Z1202,Z2541,Z3663⟩,⟨(R u42 Z478 42),Z1517,Z2814,Z3872⟩,⟨Z772,(R Z1735 u33 33),(R (R Z3129 u53 53) u62 62),(R (R Z4061 u27 27) u91 91)⟩,⟨(R Z1011 u28 28),(R u101 Z1986 101),Z3446,(R Z1011 u28 28)⟩⟩,⟨⟨Z141,Z1231,Z2613,Z3722⟩,⟨(R u43 Z530 43),(R u126 Z1544 126),(R Z2855 u117 117),Z3919⟩,⟨Z804,(R (R Z1817 u97 97) u107 107),(R (R (R Z3234 u47 47) u59 59) u64 64),Z4150⟩,⟨(R u85 Z1060 85),(R u48 Z2029 48),Z3512,(R u85 Z1060 85)⟩⟩,⟨⟨Z186,Z1325,Z2653,Z3782⟩,⟨Z606,Z1588,(R Z2907 u116 116),Z3949⟩,⟨Z899,Z1866,Z3317,Z899⟩,⟨Z1129,(R (R (R (R u43 (R Z2193 u41 41) 43) u44 44) u47 47) u59 59),Z3570,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1187,(R (R Z2429 u107 107) u112 112),Z3639⟩,⟨(R u1 Z420 1),(R u21 Z1455 21),(R u126 Z2790 126),Z3854⟩,⟨Z719,Z1654,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4033⟩,⟨(R (R Z962 u17 17) u27 27),(R u101 Z1936 101),Z3424,(R (R Z962 u17 17) u27 27)⟩⟩,⟨⟨(R u1 Z92 1),Z1215,(R Z2562 u58 58),Z3680⟩,⟨Z488,Z1529,(R Z2829 u53 53),Z3882⟩,⟨Z777,(R (R Z1763 u97 97) u106 106),(R u121 Z3144 121),Z4071⟩,⟨Z1017,(R u101 Z1997 101),Z3467,Z1017⟩⟩,⟨⟨Z158,(R (R Z1256 u17 17) u27 27),Z2636,Z3759⟩,⟨Z565,Z1553,Z2866,Z3925⟩,⟨Z809,Z1822,Z3258,Z809⟩,⟨(R u21 Z1077 21),Z2044,Z3519,(R u21 Z1077 21)⟩⟩,⟨⟨Z284,(R Z1338 u122 122),Z2657,Z3789⟩,⟨Z613,(R Z1601 u91 91),(R u57 Z2925 57),Z3960⟩,⟨(R Z906 u17 17),(R Z1870 u116 116),Z3322,(R Z906 u17 17)⟩,⟨(R u21 Z1133 21),(R (R (R Z2271 u106 106) u107 107) u112 112),Z3604,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1193,(R u48 (R (R Z2457 u44 44) u47 47) 48),Z3649⟩,⟨(R u42 Z463 42),(R u21 Z1467 21),Z2795,Z3861⟩,⟨Z730,Z1658,(R (R Z3099 u116 116) u122 122),Z4042⟩,⟨Z981,Z1958,Z3430,Z981⟩⟩,⟨⟨(R u1 Z104 1),Z1219,(R Z2567 u58 58),Z3708⟩,⟨Z499,(R u126 Z1536 126),Z2839,Z3895⟩,⟨Z785,(R u43 Z1774 43),(R u126 (R Z3206 u122 122) 126),Z4078⟩,⟨(R Z1037 u116 116),Z2011,Z3498,(R Z1037 u116 116)⟩⟩,⟨⟨Z164,Z1288,(R Z2643 u116 116),Z3763⟩,⟨Z576,Z1563,(R Z2880 u64 64),Z3936⟩,⟨Z820,(R Z1839 u44 44),(R u126 Z3292 126),Z820⟩,⟨(R u21 Z1085 21),(R u121 Z2109 121),Z3525,(R u21 Z1085 21)⟩⟩,⟨⟨Z334,Z1432,Z2661,Z3817⟩,⟨Z617,Z1609,(R u121 Z2936 121),Z3973⟩,⟨Z923,(R u101 Z1891 101),Z3327,Z923⟩,⟨(R u21 Z1144 21),(R u101 Z2304 101),Z3611,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1197,Z2488,Z3654⟩,⟨(R u42 Z474 42),Z1500,(R Z2802 u117 117),Z3866⟩,⟨Z760,(R u42 Z1727 42),(R (R Z3104 u116 116) u122 122),(R (R Z4050 u27 27) u91 91)⟩,⟨Z990,(R u37 Z1970 37),Z3436,Z990⟩⟩,⟨⟨(R u65 Z127 65),Z1225,(R (R Z2591 u116 116) u122 122),Z3716⟩,⟨(R u43 Z516 43),Z1540,Z2849,Z3903⟩,⟨(R u48 Z793 48),Z1797,Z3211,Z4113⟩,⟨(R u21 Z1044 21),(R u48 Z2020 48),Z3505,(R u21 Z1044 21)⟩⟩,⟨⟨Z182,(R (R Z1310 u28 28) u58 58),Z2649,Z3774⟩,⟨(R (R Z591 u28 28) u44 44),(R Z1579 u27 27),(R Z2885 u64 64),Z3943⟩,⟨Z894,Z1849,(R u126 Z3301 126),Z894⟩,⟨(R u85 Z1108 85),(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3563,(R u85 Z1108 85)⟩⟩,⟨⟨Z363,Z1436,Z2665,Z3827⟩,⟨Z647,(R (R Z1629 u28 28) u64 64),(R u121 Z2943 121),Z4017⟩,⟨Z929,(R u37 Z1907 37),Z3339,Z929⟩,⟨(R u85 Z1159 85),(R u42 Z2336 42),Z3615,(R u85 Z1159 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1171 85),(R (R Z2377 u106 106) u112 112),Z3632⟩,⟨Z404,(R Z1441 u91 91),Z2766,Z3832⟩,⟨Z710,Z1645,Z3052,Z4027⟩,⟨Z943,(R u101 Z1932 101),Z3388,Z943⟩⟩,⟨⟨Z88,Z1206,Z2551,Z3665⟩,⟨(R u42 Z479 42),(R Z1524 u62 62),Z2815,Z3875⟩,⟨Z773,Z1750,(R u126 (R u121 Z3132 121) 126),(R (R Z4062 u27 27) u91 91)⟩,⟨(R Z1013 u28 28),(R u101 Z1987 101),Z3449,(R Z1013 u28 28)⟩⟩,⟨⟨Z149,Z1235,(R Z2615 u59 59),Z3724⟩,⟨(R Z533 u27 27),(R u126 Z1545 126),(R Z2856 u117 117),Z3922⟩,⟨Z805,Z1818,(R (R (R Z3236 u47 47) u59 59) u64 64),Z4153⟩,⟨(R u85 Z1062 85),(R u48 Z2031 48),Z3514,(R u85 Z1062 85)⟩⟩,⟨⟨Z187,Z1331,Z2654,Z3783⟩,⟨Z610,Z1595,(R Z2910 u116 116),Z3953⟩,⟨Z901,(R Z1867 u116 116),Z3318,Z901⟩,⟨(R u21 Z1130 21),(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),Z3598,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1188,(R (R Z2430 u107 107) u112 112),Z3641⟩,⟨(R Z429 u41 41),(R u21 Z1456 21),Z2791,Z3858⟩,⟨Z720,Z1655,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R (R Z4034 u27 27) u91 91)⟩,⟨Z968,(R u101 Z1937 101),Z3425,Z968⟩⟩,⟨⟨(R u1 Z99 1),Z1216,(R Z2563 u58 58),Z3689⟩,⟨Z491,(R u126 Z1530 126),(R Z2830 u53 53),Z3883⟩,⟨(R u48 Z781 48),Z1765,(R u126 Z3198 126),Z4072⟩,⟨Z1020,(R u101 Z1998 101),Z3488,Z1020⟩⟩,⟨⟨Z160,(R u121 Z1268 121),Z2639,Z3760⟩,⟨Z566,Z1557,Z2869,Z3928⟩,⟨Z811,Z1824,Z3259,Z811⟩,⟨(R u21 Z1078 21),Z2049,Z3521,(R u21 Z1078 21)⟩⟩,⟨⟨Z290,(R Z1339 u122 122),Z2658,Z3791⟩,⟨Z614,(R Z1605 u91 91),(R u57 Z2927 57),Z3963⟩,⟨(R Z908 u17 17),(R u37 Z1879 37),Z3323,(R Z908 u17 17)⟩,⟨(R u21 Z1140 21),(R (R (R Z2272 u106 106) u107 107) u112 112),Z3606,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1194,(R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64),Z3651⟩,⟨Z465,(R u85 Z1475 85),(R u126 Z2796 126),Z3862⟩,⟨(R Z747 u47 47),Z1712,(R (R Z3100 u116 116) u122 122),Z4043⟩,⟨(R (R Z983 u81 81) u91 91),(R u37 Z1959 37),Z3432,(R (R Z983 u81 81) u91 91)⟩⟩,⟨⟨(R u65 Z117 65),Z1221,Z2586,Z3712⟩,⟨Z502,Z1537,Z2840,Z3896⟩,⟨(R u48 Z786 48),(R u43 Z1782 43),(R u126 (R Z3207 u122 122) 126),Z4106⟩,⟨(R Z1039 u116 116),(R u48 Z2016 48),Z3500,(R Z1039 u116 116)⟩⟩,⟨⟨Z175,Z1293,(R Z2644 u116 116),Z3764⟩,⟨(R (R Z588 u28 28) u44 44),Z1569,(R Z2881 u64 64),Z3937⟩,⟨(R Z825 u112 112),(R Z1842 u44 44),(R u126 Z3294 126),(R Z825 u112 112)⟩,⟨(R u85 Z1103 85),(R u42 Z2135 42),Z3547,(R u85 Z1103 85)⟩⟩,⟨⟨Z335,Z1433,Z2662,Z3823⟩,⟨(R Z642 u5 5),Z1614,(R u121 Z2938 121),Z3974⟩,⟨Z924,(R u101 Z1895 101),Z3328,Z924⟩,⟨(R u21 Z1145 21),(R u101 Z2317 101),Z3612,(R u21 Z1145 21)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1199,(R u57 Z2490 57),Z3656⟩,⟨(R u42 Z475 42),Z1501,Z2806,Z3868⟩,⟨Z761,(R u42 Z1729 42),Z3105,(R (R Z4053 u27 27) u91 91)⟩,⟨Z992,(R u37 Z1971 37),Z3439,Z992⟩⟩,⟨⟨(R u65 Z129 65),Z1226,(R (R Z2593 u116 116) u122 122),Z3718⟩,⟨(R u43 Z519 43),(R u126 Z1541 126),Z2850,Z3910⟩,⟨(R u48 Z795 48),Z1801,Z3226,Z4141⟩,⟨(R u21 Z1046 21),(R u48 Z2022 48),Z3506,(R u21 Z1046 21)⟩⟩,⟨⟨Z183,(R (R Z1311 u28 28) u58 58),Z2650,Z3775⟩,⟨Z601,Z1582,Z2895,Z3944⟩,⟨Z896,Z1855,(R u126 Z3303 126),Z896⟩,⟨(R u85 Z1109 85),(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3564,(R u85 Z1109 85)⟩⟩,⟨⟨Z400,Z1437,Z2666,Z3828⟩,⟨Z648,(R Z1630 u64 64),(R (R u121 Z2945 121) u122 122),(R (R Z4018 u27 27) u91 91)⟩,⟨(R Z930 u81 81),(R u37 Z1908 37),Z3341,(R Z930 u81 81)⟩,⟨(R u85 Z1166 85),(R u48 (R u42 Z2340 42) 48),Z3616,(R u85 Z1166 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
