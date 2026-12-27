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
private def s1652298 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16108052592) (lf 57349) (lf 57349)) (lf 127005338443943) (lf 57729796874309) (lf 8523833403)) (node (lf 110512261243017) (lf 12819226791) (lf 5436448841) (lf 3178789)) (node (lf 2147688468) (lf 409638) (lf 486444291670442020) (lf 13087473688)) (node (lf 1318945) (lf 140200686117051) (lf 69826572574799) (lf 16644374568))) (node (node (lf 13221568645) (lf 468396903785332744) (lf 936859236700815496) (lf 1139548160517701820)) (node (lf 927837190414786694) (lf 62126769446953) (lf 753732) (lf 3342661)) (node (lf 7969714099905612644488) (lf 1116998273120665752) (lf 495452590436827174) (lf 109961632350236)) (node (lf 106113677910173) (lf 35738154827808) (lf 8855513644349823500462) (lf 13087801408))) (node (node (lf 11208351879) (lf 1417379) (lf 6241755205) (lf 9445881521099197104318)) (node (lf 7748434236364146507923) (lf 132504104607913) (lf 14698569883) (lf 3285391)) (node (lf 51129237069845) (lf 11658617006051033448476) (lf 62129454227497) (lf 125354929586206)) (node (lf 1466531) (lf 1597507) (lf 1153054011731837104) (lf 1925187))) (node (node (lf 79791760605864921497911300) (lf 12684992677) (lf 7449731143) (lf 3187075)) (node (lf 86321931657349) (lf 29140480991253) (lf 6174670880) (lf 9664225296)) (node (lf 34087008198682) (lf 139100905906333) (lf 139104396091621) (lf 1925283)) (node (lf 99517413499013) (lf 918844288368394372) (lf 1728691) (lf 16913072200)))) (node (node (node (node (lf 1106053) (lf 2064619) (lf 1106053) (lf 1106053)) (lf 1035923583082487970) (lf 468414498119122952) (lf 16980598971)) (node (lf 112710479093893) (lf 16040583343) (lf 7583965201) (lf 3162411)) (node (lf 101715094462613) (lf 106115288703129) (lf 125909249589412) (lf 10201423896)) (node (lf 2214846481) (lf 140200551866527) (lf 110620845065368920025317422) (lf 12080144436))) (node (node (lf 13221798021) (lf 101716705222823) (lf 745549) (lf 8523825262)) (node (lf 7674638247921714299016) (lf 97318524493969) (lf 136903761928345) (lf 3342667)) (node (lf 7969822190145161560200) (lf 8254890043) (lf 1108016365720846502) (lf 15771861020)) (node (lf 88521223381137) (lf 141300197744825) (lf 62129856913489) (lf 12885778496))) (node (node (lf 13356032135) (lf 1925295) (lf 14832771277) (lf 141304359002353)) (node (lf 3556941843) (lf 8855301943827497320616) (lf 761947) (lf 3187075)) (node (lf 121506572230797) (lf 103916399665309) (lf 893035) (lf 16644292638)) (node (lf 55528357437477) (lf 1614019) (lf 1153054011597390000) (lf 2031683))) (node (node (lf 92919001325703) (lf 15906349229) (lf 16040730831) (lf 3293443)) (node (lf 702645114753925252) (lf 29140413874196) (lf 1859683) (lf 126453501706256)) (node (lf 122608365609119) (lf 4362592315) (lf 139104396091565) (lf 2064547)) (node (lf 8412490009117514285188) (lf 6912811079) (lf 17114783975) (lf 15772450916)))) (node (node (node (node (lf 1597575) (lf 16913399920) (lf 1597575) (lf 1597575)) (lf 26940786663461) (lf 119310502125765) (lf 139105067180253)) (node (lf 1171471) (lf 62125695688745) (lf 132505178579145) (lf 3309867)) (node (lf 119309428007063) (lf 136901614280857) (lf 57731273482279) (lf 16912678936)) (node (lf 2214830097) (lf 1144019321196232862) (lf 132507192058031) (lf 126455917625396))) (node (node (lf 4764803079) (lf 6789194545579406164104) (lf 1679555) (lf 141304358985967)) (node (lf 1204243) (lf 132503030849681) (lf 1794139) (lf 3195235)) (node (lf 87421711769747) (lf 12819325083) (lf 9076870067985174806694) (lf 139648446742556)) (node (lf 725166411895472272) (lf 141300197695665) (lf 4169459615997977296944) (lf 16913006656))) (node (node (lf 22541666164743) (lf 3288703013) (lf 13758931085) (lf 141304358904001)) (node (lf 3556974613) (lf 3959857203) (lf 139103053652125) (lf 3342715)) (node (lf 121508719730829) (lf 106115557138589) (lf 1941739) (lf 12080930868)) (node (lf 55528894275589) (lf 1613893) (lf 8188084274) (lf 17046683715))) (node (node (lf 92918464454789) (lf 7449485359) (lf 16040845519) (lf 3227913)) (node (lf 87421443301511) (lf 101716973625493) (lf 8634112179769926238370) (lf 139647641436176)) (node (lf 122608365592731) (lf 8523358271) (lf 139104127393965) (lf 11274838056)) (node (lf 56628003282983) (lf 127007486189767) (lf 141303956054201) (lf 139653278580836)))) (node (node (node (node (lf 4630585349) (lf 17047715966) (lf 4630585349) (lf 4630585349)) (lf 57727112241161) (lf 119310502109321) (lf 139104127525053)) (node (lf 96217938927759) (lf 62125695672361) (lf 941365585509941392) (lf 3277119)) (node (lf 119309428007061) (lf 136901614182553) (lf 495453140528414790) (lf 92369446043676)) (node (lf 4362346513) (lf 35738289143856) (lf 140203773452495) (lf 16644472884))) (node (node (lf 10134560903) (lf 828759099802173576) (lf 1925327) (lf 140203773386943)) (node (lf 10403094675) (lf 106114751766673) (lf 14832853203) (lf 3178861)) (node (lf 120409073901723) (lf 1548349) (lf 62129454243913) (lf 105563719991326)) (node (lf 417827) (lf 9445602264933595545760) (lf 141303419363565) (lf 15301640259))) (node (node (lf 22541666230281) (lf 7315365933) (lf 8707854109071898083468) (lf 141303956250817)) (node (lf 83417800140907063963435012) (lf 12550840499) (lf 139652943790286) (lf 10939924496)) (node (lf 8117414157133615939724) (lf 139101174472861) (lf 1941613) (lf 1597603)) (node (lf 125905692598437) (lf 6778626117) (lf 2023603) (lf 13422649416))) (node (node (lf 110512261111941) (lf 11879702695) (lf 1712209) (lf 3244315)) (node (lf 86871553228934) (lf 846776247694688404) (lf 59930162274341) (lf 92369177608216)) (node (lf 8191210140627843104918) (lf 8523341871) (lf 1957999) (lf 126455112319016)) (node (lf 6912598055) (lf 927851487757353094) (lf 136905708208312) (lf 16644882534))))) (node (node (node (node (node (lf 155653) (lf 2031723) (lf 155653) (lf 155653)) (lf 127004935774343) (lf 44535120437257) (lf 13946306040904549089338)) (node (lf 86321394720901) (lf 11745419407) (lf 7583965261) (lf 3227941)) (node (lf 1677885448) (lf 507942) (lf 486445941139210276) (lf 109961363914776)) (node (lf 2214846493) (lf 106115691307167) (lf 69826572574767) (lf 16912810024))) (node (node (lf 11074117765) (lf 468400752277372936) (lf 972888033719779464) (lf 1153060608667254972)) (node (lf 44531361898505) (lf 62125695639569) (lf 6174572564) (lf 3162443)) (node (lf 7969822190145161576596) (lf 4228358203) (lf 127008828350631) (lf 125354795368476)) (node (lf 88521357598865) (lf 106115691421881) (lf 9372026984762365821102) (lf 109964048269376))) (node (node (lf 13355835527) (lf 1532077) (lf 7315497029) (lf 9445881518900173848766)) (node (lf 1220629) (lf 132503030800529) (lf 16846119067) (lf 3309935)) (node (lf 121506840682651) (lf 106115557187765) (lf 57731139051561) (lf 126454441230366)) (node (lf 1859747) (lf 565315) (lf 1085498367919390896) (lf 1925315))) (node (node (lf 84122371432583) (lf 11611185293) (lf 495439944778039310) (lf 3195139)) (node (lf 99516339658901) (lf 33538661720085) (lf 753696) (lf 13087408144)) (node (lf 34087008198670) (lf 9298023808194401697964) (lf 132507057823949) (lf 16107462768)) (node (lf 125906229502117) (lf 1026932878448541828) (lf 1126035161941164210) (lf 139651399532616)))) (node (node (node (node (lf 1204357) (lf 17046683755) (lf 1204357) (lf 1204357)) (lf 8486285992611741450374) (lf 468418346611163144) (lf 17114816731)) (node (lf 112711552966797) (lf 16040452239) (lf 101553901283135817486237712) (lf 3195179)) (node (lf 119307280507029) (lf 136902151184565) (lf 1062975421309026468) (lf 15771828248)) (node (lf 4362346527) (lf 140200551768223) (lf 110621361574202983892762670) (lf 13087703092))) (node (node (lf 7231862348606289805445) (lf 97318121824393) (lf 745551) (lf 8523825214)) (node (lf 7674638256168252850316) (lf 132503030849705) (lf 16644776136) (lf 3178833)) (node (lf 50029859676187) (lf 12819341499) (lf 1071983720075411622) (lf 131951865233436)) (node (lf 106113677893785) (lf 141300197744817) (lf 62129856716849) (lf 15772155968))) (node (node (lf 7305658333200028598407) (lf 1532067) (lf 15906513101) (lf 141304359002305)) (node (lf 29139004497941) (lf 8855301943827497320592) (lf 761933) (lf 3219847)) (node (lf 121508719730843) (lf 139100906021045) (lf 909419) (lf 16912728094)) (node (lf 29139809902597) (lf 1630403) (lf 1007715) (lf 2031811))) (node (node (lf 110511187370119) (lf 15906218125) (lf 14966972615) (lf 3326211)) (node (lf 810731505810817156) (lf 270245118056103956) (lf 6913040483) (lf 15771762704)) (node (lf 87421577519247) (lf 69823350956091) (lf 139104127590605) (lf 17046986878)) (node (lf 8412526040113556504708) (lf 4899528711) (lf 141303956299993) (lf 131956697071716)))) (node (node (node (node (lf 1335443) (lf 139654083887216) (lf 1335443) (lf 1335443)) (lf 22542605918217) (lf 119311039013063) (lf 141304224653533)) (node (lf 17043571204103) (lf 62126769446959) (lf 114912724066449) (lf 3326251)) (node (lf 119307817394325) (lf 106115288604825) (lf 61029942616103) (lf 139648178307096)) (node (lf 4362346525) (lf 1581121) (lf 140203907735759) (lf 12080472116))) (node (node (lf 2617368583) (lf 828759099802173604) (lf 1794253) (lf 141304358887647)) (node (lf 1812111379) (lf 106114751766697) (lf 8255152219) (lf 3228003)) (node (lf 102815008792731) (lf 12550824091) (lf 62129454243941) (lf 10940039198)) (node (lf 864779649745617040) (lf 141300197695649) (lf 508967238280806448) (lf 139650862661696))) (node (node (lf 40134925950983) (lf 7315267629) (lf 15906611405) (lf 141304224751857)) (node (lf 1946329093) (lf 3557187603) (lf 121510666272924) (lf 83572547584016)) (node (lf 6936696433977169445004) (lf 139101174472885) (lf 1958123) (lf 12885426211)) (node (lf 88255274378863047984037892) (lf 5167980613) (lf 2056439) (lf 17047249022))) (node (node (lf 110510650499205) (lf 4228243495) (lf 14966972559) (lf 3211535)) (node (lf 86871620378770) (lf 846777897163571364) (lf 1876069) (lf 85772107743256)) (node (lf 122608365592719) (lf 69823350956063) (lf 8855504637150434525356) (lf 13087604776)) (node (lf 2751782919) (lf 113812943986823) (lf 140754200477912) (lf 15435915366)))) (node (node (node (lf 4630814725) (lf 26940786647049) (lf 119311039013001) (lf 1153060609606910172)) (node (lf 113810124972175) (lf 35737416605713) (lf 1080978823360118928) (lf 3350935)) (node (lf 119309428072601) (lf 864792845361676440) (lf 495453140528414758) (lf 98966515908636)) (node (lf 87045020344130017658339344) (lf 35738289143840) (lf 140203773452463) (lf 16912908340))) (node (node (lf 11208302727) (lf 828759099802157192) (lf 1925339) (lf 9445881521099734106334)) (node (lf 10403111059) (lf 132504104607917) (lf 14967070931) (lf 3309933)) (node (lf 981886983818403986) (lf 35738222026805) (lf 62129454243881) (lf 10603749406)) (node (lf 811043) (lf 9445602264933595480224) (lf 132507192107185) (lf 15302418532))) (node (node (lf 40134926016521) (lf 11879686309) (lf 1695823) (lf 1157564759124345024)) (node (lf 86321931657363) (lf 12148170899) (lf 122610177917086) (lf 92368640737296)) (node (lf 8117414155484147122316) (lf 103915996946589) (lf 62129722662957) (lf 13423108168)) (node (lf 99517145063557) (lf 97926681079912863791333380) (lf 2056419) (lf 15772221512))) (node (node (lf 92919001391241) (lf 12819243183) (lf 5436465225) (lf 3326235)) (node (lf 1253401) (lf 846777897163456660) (lf 486445941139456068) (lf 98966247473176)) (node (lf 8191210140627843104910) (lf 8523341855) (lf 69826572574823) (lf 11275165736)) (node (lf 6912532487) (lf 1035941177349128326) (lf 140754200232120) (lf 16913317990))))) (node (node (node (node (node (lf 155655) (lf 2031851) (lf 155655) (lf 155655)) (lf 127005338427527) (lf 57729796874249) (lf 17114833147)) (node (lf 95118293082253) (lf 16040452263) (lf 7583965257) (lf 3211559)) (node (lf 2147688456) (lf 4161159206) (lf 129757741859012) (lf 125354526933016)) (node (lf 35736342749209) (lf 140200686117039) (lf 69826438291535) (lf 139649252048936))) (node (node (lf 11074183301) (lf 468400752277356552) (lf 972891882211819656) (lf 2089087)) (node (lf 6493974569610265067656) (lf 62126769446929) (lf 753684) (lf 3244363)) (node (lf 7969822186296669536392) (lf 4094124083) (lf 131407143297191) (lf 126454307012636)) (node (lf 106113677910169) (lf 106115691389105) (lf 9372022478413690945710) (lf 125357211287616))) (node (node (lf 11208417415) (lf 1925293) (lf 7315628109) (lf 9408965512754617893054)) (node (lf 1677893651) (lf 132504104607889) (lf 9224371956933029675162) (lf 3342703)) (node (lf 86322065875085) (lf 106115557187741) (lf 62129453998121) (lf 15771877406)) (node (lf 1351717) (lf 581699) (lf 9445818464107209818288) (lf 16107044931))) (node (node (lf 92918464454791) (lf 15906218149) (lf 14027448519) (lf 3227907)) (node (lf 99516071190661) (lf 32988906012708) (lf 655392) (lf 109960827043856)) (node (lf 34086941048846) (lf 9298023808194401632412) (lf 132507057823917) (lf 2031779)) (node (lf 125906229436549) (lf 1630279) (lf 17114800375) (lf 126459138850916)))) (node (node (node (node (lf 1597573) (lf 17047576702) (lf 1597573) (lf 1597573)) (lf 1035923583015338118) (lf 468418346611146760) (lf 17114816699)) (node (lf 918828891648401540) (lf 8781505959783715618958) (lf 132505178595529) (lf 3244331)) (node (lf 101715094462601) (lf 101716973658265) (lf 129757741613220) (lf 131951596797976)) (node (lf 35736342732825) (lf 864796144299262110) (lf 140203907735783) (lf 109963242962996))) (node (node (lf 1105927) (lf 101716705222821) (lf 12175328519692063703106) (lf 8523726910)) (node (lf 7674638256168252850312) (lf 106114751783057) (lf 14564262040) (lf 3342673)) (node (lf 10404369013426501156891) (lf 12685107355) (lf 1108012517094375590) (lf 16644276252)) (node (lf 106113677893777) (lf 141300197728441) (lf 508967238281003088) (lf 131954281152576))) (node (node (lf 1122313) (lf 1925307) (lf 14832738501) (lf 141304358969585)) (node (lf 1946361877) (lf 1466419) (lf 761885) (lf 3244411)) (node (lf 103914654638229) (lf 139100906021021) (lf 876643) (lf 139648580960286)) (node (lf 55528894308389) (lf 1728707) (lf 1007667) (lf 2064451))) (node (node (lf 110512261111943) (lf 1433647) (lf 16040714439) (lf 3350935)) (node (lf 810733704834072708) (lf 32988905898004) (lf 106993846205060452603936802) (lf 16644177936)) (node (lf 105014032031895) (lf 4362592303) (lf 139104127590573) (lf 98967321215016)) (node (lf 1368103) (lf 6912860231) (lf 141303956299961) (lf 16644866148)))) (node (node (node (node (lf 1597587) (lf 2064632) (lf 1597587) (lf 1597587)) (lf 57727112241189) (lf 119310502125705) (lf 141304224653501)) (node (lf 9961448981879765196806) (lf 35737416605737) (lf 132505178546321) (lf 3178813)) (node (lf 101715094446217) (lf 136902151184553) (lf 57731273252903) (lf 86871887822876)) (node (lf 2214797329) (lf 35738356260897) (lf 140203907735727) (lf 15772057652))) (node (node (lf 4765048839) (lf 792726454291169416) (lf 1925325) (lf 141304358887615)) (node (lf 27489535688723) (lf 97318390276241) (lf 6241869851) (lf 3342691)) (node (lf 120407194837147) (lf 16845856923) (lf 57731273498697) (lf 92369580261406)) (node (lf 303139) (lf 7121298999747529801888) (lf 508967238012370992) (lf 13422362691))) (node (node (lf 22541666164741) (lf 4094009381) (lf 14832738445) (lf 141304224751809)) (node (lf 3557007381) (lf 483379) (lf 140202699612319) (lf 85771570872336)) (node (lf 8117288054694580748428) (lf 106115557073053) (lf 1925347) (lf 12886237248)) (node (lf 99517413531813) (lf 6778593349) (lf 2023651) (lf 125357748158536))) (node (node (lf 92919001325701) (lf 7449600047) (lf 16040714383) (lf 3178773)) (node (lf 83573018345606) (lf 846777897163571348) (lf 55531981545509) (lf 86871619387416)) (node (lf 7010483411371519295630) (lf 8523341883) (lf 9298240007368015970476) (lf 109962437656616)) (node (lf 6912548903) (lf 127007083520135) (lf 140754200477880) (lf 15772467302)))) (node (node (node (lf 9463472261) (lf 468400752277372964) (lf 972891882211819716) (lf 1153060609606910140)) (node (lf 96217938911367) (lf 62126769446957) (lf 119860928987282) (lf 3178821)) (node (lf 119309428007049) (lf 1116998273120764072) (lf 468430992672604198) (lf 105563585773596)) (node (lf 88521357631641) (lf 292768064666468384) (lf 131407143362735) (lf 139650057355316))) (node (node (lf 13355786375) (lf 10994736881380318609442) (lf 1053962173398220994) (lf 9445881521099734106302)) (node (lf 12013756563) (lf 132503030833297) (lf 16846151899) (lf 3342701)) (node (lf 981886983952621714) (lf 35738221977645) (lf 57731273269289) (lf 13087522846)) (node (lf 1351843) (lf 9445602264933327044768) (lf 141303419347121) (lf 15435874371))) (node (node (lf 40134926082057) (lf 12685025453) (lf 7449747535) (lf 1157564758855909568)) (node (lf 99516071190675) (lf 837768498751226002) (lf 6241787937) (lf 98965710602256)) (node (lf 8117414157133615890572) (lf 139100905971885) (lf 13429734148749316948012) (lf 15302156388)) (node (lf 125906229469349) (lf 125907840344261) (lf 2056371) (lf 131954818023496))) (node (node (lf 110511187435657) (lf 11879702671) (lf 62127843434569) (lf 3211553)) (node (lf 18143619751945) (lf 4161159206) (lf 486445941139456036) (lf 105563317338136)) (node (lf 8191210140627843072142) (lf 96114251527134608856825886) (lf 62129856897103) (lf 15771959336)) (node (lf 88859811084653856798556166) (lf 1646665) (lf 2056315) (lf 139653412798566))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 2064491) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 783718705347707014) (lf 468418346611163204) (lf 16980599003)) (node (lf 112710479126669) (lf 12819226767) (lf 5436416017) (lf 3326247)) (node (lf 17593863929864) (lf 106115288703145) (lf 129757741858980) (lf 126454038577176)) (node (lf 2214846489) (lf 140200686117023) (lf 69826438291503) (lf 105565196386356))) (node (node (lf 13221666949) (lf 97318121824421) (lf 972891882211803272) (lf 69827243663423)) (node (lf 7674566190327676371080) (lf 106114751783081) (lf 557076) (lf 3293515)) (node (lf 7969822190145161576584) (lf 4094124059) (lf 1108016365720846534) (lf 10469859356)) (node (lf 106113677910161) (lf 106115691389089) (lf 1974385) (lf 126456722931776))) (node (node (lf 13355901063) (lf 1532079) (lf 14027432133) (lf 141304359002361)) (node (lf 1946329107) (lf 7084346957107568115856) (lf 1810525) (lf 3252619)) (node (lf 103914386186389) (lf 139101174472891) (lf 13282160193960214593576) (lf 131951999451166)) (node (lf 29140078370853) (lf 811075) (lf 1153054011731607728) (lf 16107724912))) (node (node (lf 110510650499207) (lf 12684992653) (lf 14966989007) (lf 3252619)) (node (lf 99516339626117) (lf 32988906012692) (lf 6174670880) (lf 125353990062096)) (node (lf 122606352326807) (lf 1564735) (lf 139104396091597) (lf 2064419)) (node (lf 6641602578041397330052) (lf 5302198343) (lf 16712130791) (lf 15301697636)))) (node (node (node (node (lf 1204359) (lf 16644964464) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 114912455614661) (lf 9372081034554964132026)) (node (lf 918828892453707908) (lf 1450033) (lf 114912858284177) (lf 3260715)) (node (lf 119307280507017) (lf 136901614280873) (lf 1892455) (lf 16644243480)) (node (lf 2214830105) (lf 1144019871287689390) (lf 132507192058063) (lf 125356405981236))) (node (node (lf 2617319431) (lf 97318121808009) (lf 1695949) (lf 69827176546366)) (node (lf 7674638256168252833928) (lf 132504104607919) (lf 16644776088) (lf 3318163)) (node (lf 10404369013426366930962) (lf 12819325107) (lf 1108016365720617126) (lf 16912711708)) (node (lf 106113677861009) (lf 141300197728433) (lf 508967238281003056) (lf 16644571200))) (node (node (lf 13745036271623) (lf 1053944579064430754) (lf 15906480325) (lf 141304358969537)) (node (lf 1677893637) (lf 434227) (lf 139103053766813) (lf 3277179)) (node (lf 121506840682645) (lf 106115557138605) (lf 1007723) (lf 11275624488)) (node (lf 55528894341157) (lf 1859779) (lf 811059) (lf 2064579))) (node (node (lf 84122371432581) (lf 4228259887) (lf 13893165199) (lf 3178761)) (node (lf 87421443301523) (lf 103916265447589) (lf 15504023779) (lf 16912613392)) (node (lf 122606218076311) (lf 4362592287) (lf 130307497500845) (lf 105564391079976)) (node (lf 3154452519) (lf 6912794631) (lf 136905775325369) (lf 16913301604)))) (node (node (node (node (lf 873787397950718084) (lf 17047683198) (lf 873787397950718084) (lf 873787397950718084)) (lf 26940786663433) (lf 119311039013061) (lf 141304224522429)) (node (lf 87420906365063) (lf 26941055115281) (lf 1080978823360118984) (lf 3277117)) (node (lf 119307280490633) (lf 136902151184537) (lf 61029808365607) (lf 10940022812)) (node (lf 4362346521) (lf 35738356162593) (lf 132507191861423) (lf 131953475846196))) (node (node (lf 315272865576452103) (lf 828755251310133384) (lf 1794255) (lf 141304358756543)) (node (lf 10134659219) (lf 132503030833321) (lf 14967087323) (lf 3342697)) (node (lf 102815008776339) (lf 9224227824150620029082) (lf 57731273498665) (lf 98966650126366)) (node (lf 319523) (lf 9445602264933595545776) (lf 508966138500743216) (lf 13423370312))) (node (node (lf 40134925950981) (lf 7315234853) (lf 15906480269) (lf 141304224686273)) (node (lf 3556941829) (lf 417811) (lf 140202699514015) (lf 86871082516496)) (node (lf 8117414157133615939732) (lf 139101174472877) (lf 2056427) (lf 1335363)) (node (lf 95119098552453) (lf 4899512325) (lf 2023635) (lf 126457259802696))) (node (node (lf 110511187370117) (lf 7449468943) (lf 8781650092566125265038) (lf 3162395)) (node (lf 86871620378758) (lf 828761849185206420) (lf 57731139018789) (lf 10939990040)) (node (lf 8191075032088930599054) (lf 69823216705567) (lf 9298226494919463764140) (lf 125355600674856)) (node (lf 56627600613383) (lf 127007486173319) (lf 1153058410315055288) (lf 131956831289446)))) (node (node (node (lf 11074084997) (lf 3837138962656239321096) (lf 7969930299079227113608) (lf 1153060609606779068)) (node (lf 113811198828687) (lf 35737416572945) (lf 6241689621) (lf 3227973)) (node (lf 6789122479188201341064) (lf 1116994424494424216) (lf 495453140528185382) (lf 10469531676)) (node (lf 88521357631633) (lf 35738289045536) (lf 140203773255855) (lf 12885450816))) (node (node (lf 10134610055) (lf 1433773) (lf 6241787981) (lf 9445881521099733975230)) (node (lf 14161240211) (lf 106114751733905) (lf 14967070875) (lf 3211631)) (node (lf 1286173) (lf 11658630518499585654812) (lf 62129454227529) (lf 109961766567966)) (node (lf 1368227) (lf 9445602263833815416992) (lf 1153054011731837136) (lf 15436636262))) (node (node (lf 79791760533807327459983364) (lf 15906250925) (lf 5436465167) (lf 3162371)) (node (lf 99516339626131) (lf 1482805) (lf 753744) (lf 105562780467216)) (node (lf 1302559) (lf 139100905971869) (lf 13429720636300764741676) (lf 15436374118)) (node (lf 125905424130181) (lf 125907571875973) (lf 1859763) (lf 16644636744))) (node (node (lf 110512261177481) (lf 16040468655) (lf 7583965263) (lf 3244321)) (node (lf 17593863929864) (lf 507954) (lf 468429893160960036) (lf 10201096216)) (node (lf 8191210140077751713934) (lf 106115691405471) (lf 62129856897071) (lf 131952670539816)) (node (lf 96218610196615) (lf 57729259987013) (lf 8523833435) (lf 16107044971))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbea301c54f0c05 0x78607381e106b6 0x206e07381db05f5 0xe061c08385049d) (w 0x207616780d105cd 0x207e1a8830905e9 0x7d428e85cf0601 0x402410c3e90a7a)) (q (w 0x154003482381a2 0x7bc17e482580a2 0x1a340e9823d06f2 0x199433086670d02) (w 0x14a2413c0070cbe 0xbfa414c5d90bbe 0xbfa415c62b0b9a 0x181430d482d859e))) (q (q (w 0x3740728016905f 0x1ebc18c876e9063 0x1e74323882e9067 0x1e3a417c7990f36) (w 0x20d63cb879b0ac2 0x1dba41bc5d30c35 0x93a41cc30d0612 0x49a1c1c37f0706)) (q (w 0x192c30f483b834a 0xc5c419483d8c0a 0x193c32387b0907f 0x206432a87b29083) (w 0xc4c3c048439082 0x187a419c833107e 0xd4c41e483f8c0a 0xc341888780908b)))) (q (q (q (w 0x212632385f2908f 0x1eba425c30f0bf5 0x210c40a88170c96 0x1bf418a870e909b) (w 0x1e62419c8330df2 0x213e423876d0632 0x18aa428c6050c39 0x67438e485386e2)) (q (w 0x1c5242ac1271076 0x6740ba48578356 0x12d625a84e090b3 0x93a42dc5d905e9) (w 0x12a43cc485d8566 0x17942fa485f8f1a 0x218e16083be90c3 0x1882432c19d02ed))) (q (q (w 0xb3c174486788ae 0x131c2ac862090d3 0x21b62b0862290d7 0x1a9a437c1dd05e5) (w 0x8f421686910d5e 0x21ce16d82f490e3 0xbea43ac2c1076d 0xd4c30f487783aa)) (q (w 0x21ee19c861e90f3 0x1a4e11e866d0d25 0x187a43ec5cf09fd 0x1824127487f86be) (w 0x220e0ce87349103 0x221621184470849 0x5a443c25b049d 0x188a3e5c7650f96))))) (q (q (q (q (w 0x17ca444c4d10ace 0x191c2fa488b8bca 0xc3c2fa488d8bca 0x6f40df8236911f) (w 0x224e2ff862a9123 0x10f244ac4c70c3d 0x1a4411e4897899e 0x22662f285f68d23)) (q (w 0x169244dc2030471 0x75411d489d88da 0xa9c11c489f8566 0x6ac07181289143) (w 0x1ccc39e80169147 0x1cf616082388e67 0x22960d58359077d 0x5f2453c1cd05d9))) (q (q (w 0x15dc2e148a98346 0x22b61b882fc9157 0x22be14082790769 0x15d2458c0e10251) (w 0x12fc26c48b3889e 0x22d60be817508d6 0x214a45bc18b0de9 0x18ea45cc8ad0b9a)) (q (w 0x1b1c33248bb8c0a 0x15d245ec0070d1a 0x22fe282850904ca 0x15d412f82650475) (w 0xd2c1ae824e9183 0x23161b783049187 0x1c4a463c6c70d49 0x195432386fd1172)))) (q (q (q (w 0x8ea464c1ed0e22 0x15ac282407180e2 0x23362b585069197 0x93a467c2cf05f9) (w 0x225a468c34d06c2 0x73427f489789a2 0x5dc198838e91a7 0x19b4335433182fa)) (q (w 0x97c2de88b2871f 0x774283823b0a12 0xf4428245bd861e 0x3d2336c4a10cd7) (w 0x37c43948b38176 0x235e40d801711ab 0x87246cc5fd0c55 0x233a46dc541039a))) (q (q (w 0x181c2f148dd86e2 0x129225dc4d90976 0x238626688df81aa 0x182421e8571049d) (w 0x2344311861f0c0e 0x68437a4897912e 0xd6417e83bb06f6 0x9e4100831b059e)) (q (w 0x7b40df88970502 0xfc438882df0e16 0xf2c2f985f5095a 0x238437988c90bce) (w 0xc2c45c86fc912f 0x179c44b86fb0bea 0x13fa44bc8c903da 0x1c4a471c1cd0a86)))))) (q (q (q (q (q (w 0xd9c4674897912e 0x239418786fa91cb 0x17d431e8281040e 0x1240f681bf0c0a) (w 0x179c46488970e22 0xf543d148978a4a 0xce41dd48c98f4a 0x2b436f48e58302)) (q (w 0x171c12f85be91cf 0x23ae2df857711d3 0x23b613c8229040d 0xc02477c60d049d) (w 0x22d439c48f1859e 0x88a479c181030e 0x1e1a47ac2a10a8a 0xd541c148f791e2))) (q (q (w 0x23e60d083bf077a 0x128247dc48909c9 0x33438d48fd87aa 0x199c332800691ff) (w 0x126624c85be9203 0x240e14082790775 0x17042e3844b0aed 0x24162a184088aef)) (q (w 0x2412483c13302f1 0xf543c7490580ba 0x1a4c36249098f1a 0x242e16d80168d8b) (w 0x93a486c2f51036 0x1514205490f8402 0x3444344911890a 0x22f645e823c9227)))) (q (q (q (w 0x1424010844f07c1 0x24560ee85bd0a0e 0x245e0e283d10a11 0x10b248cc68d0479) (w 0xd4446b491b8d4a 0x247e1a1824e923b 0xd261ad8349049d 0x242a486c30f121a)) (q (w 0x242e17d82f503b6 0x101a490c48509cd 0x1fc2491c3d50a7e 0x2042492c7ef0c8e) (w 0x204a493c6470c9a 0x24a649388190ca6 0x24ae0df88ed0b8d 0x182c26a81350989))) (q (q (w 0x24b602e88f4898b 0xbd246dc2a111b5 0xc542fa492f84c2 0x133449049318caa) (w 0x23fe06888fe9267 0x141a05ec0bd05b9 0xf4425349358ada 0x63c38e49378a12)) (q (w 0x17343154939832e 0x198432f80069277 0x198618788d68cbf 0x1ec246bc37b0605) (w 0xb3417b893d8616 0x41418080c3032e 0x24fe44b81ed0206 0x3f418583a10f61))))) (q (q (q (q (w 0xf4420884a70bf2 0x9540e487ef0a12 0x1994333868d047a 0xc0416a82d7104a) (w 0x7b40df820704da 0x1f343b388070092 0x1743f0821b038a 0x1334252421b8f06)) (q (w 0x148c2f3821a8823 0x30c208872e8437 0xbcc17b83491283 0x8041878301059a) (w 0x6fc0e2893f0436 0x86e404889703da 0xd4448e88af040d 0x65c0c787b10e5e))) (q (q (w 0x24a248ec1bf0302 0xdc41d087830542 0xd441a487b10402 0x33417a872f0672) (w 0x17d448e81010186 0x24fe40481bf0bce 0x204445f85410fdd 0x12542078493043a)) (q (w 0x67c11e80ad052a 0x334333872f0d1a 0x1d2c3f086ef0cca 0x209414182790202) (w 0xdb41b7805d00b2 0x1ec43c18207032e 0xb5c49f830b061e 0xc0c18082cd05aa)))) (q (q (q (w 0x1240f681bf0796 0x1d9c40488070a46 0x247214ac04d0f9a 0xa540828197127a) (w 0x225c02483cb0436 0xa560f688f08437 0x138a10dc21b0f36 0x155c477440f899a)) (q (w 0x1d9e06684a48d1b 0x23be0df890d040d 0xed2486c3d10941 0x23bc38e491d834e) (w 0x1eac25280c3019a 0x1dba49ec0490796 0x8042d485ab0446 0x138c49e84df01fa))) (q (q (w 0x173431488f7094a 0x55a07ec1ed0602 0x30c0c088f31166 0xa0c4128103020a) (w 0x199c103876f0cca 0x10b41af86a50cc2 0x133426584c90e3a 0x18a42c080fd098e)) (q (w 0xc041b385cd05ae 0x6fc1e588f71056 0x191c44b804903da 0x1eb43d4879f0ea6) (w 0x86c32a88430ca6 0x19960cb81008b57 0x22e43ce466781a2 0x1cc23a9c1ed0d4b))))))) (q (q (q (q (q (q (w 0x4c407a48259172 0x12ec0cf817b116a 0xc0402c82cd0de2 0x1d343c283f1020a) (w 0x12ee0cb88b90fc6 0x1e12459c36f0605 0x22e425d8929125a 0x81c14182811166)) (q (w 0xf2c412835f0cc2 0x148c02481ed037e 0x191c2d586670ea6 0x16ae2f388970436) (w 0x16ac3a9c4cd0ecd 0x181431e45ab912e 0x23b60df88ec91e7 0x12ea496c3670605))) (q (q (w 0x209444788ef0506 0xd9c479880d0f3a 0x30c06683031166 0x148c1e5810111e2) (w 0x12445c819707fa 0x16ac29285f3095a 0x7b444b821b0bce 0x1e7418587b28977)) (q (w 0x23c4181836711e6 0x240a412c5f503da 0x1c6a477c3590342 0x24f647f89038822) (w 0x20ac1bd873711de 0xc2c10381ed11e2 0x23be2fa81bf1262 0x13ec0ca849f0201)))) (q (q (q (w 0x1e9405485410dbe 0x10f42ac856b08ae 0xd7c2e786070c46 0x1c74180828310fe) (w 0x131c266876f040e 0x1eb447b80fd111e 0x23b42e388ef0f56 0x10541f884bb104a)) (q (w 0x17d42f984ad0826 0x179c1e5821b0b56 0x149402481ed037e 0xdac36240fd912e) (w 0x18a431582750b12 0xc3c461890a8437 0x81a1b5c1bf0402 0x79445544bb837e))) (q (q (w 0xb6c32280170cb6 0x17d417a82fb0bba 0x8041a486608b57 0x1b2433b4661837e) (w 0x1b161c486448cef 0x20963c386470d49 0x7b418883170f36 0x1954412489781fa)) (q (w 0x1392412c1ed0f36 0xb3446248ab8302 0x23c011874d05ee 0x2b405481a90346) (w 0x23d4026805b0de2 0x22e449487e30f0a 0x239a054c6470952 0x1394026805b0302))))) (q (q (q (q (w 0x1e8c3d684851222 0x8fc13c80a90ede 0x194c32a836b0976 0x10bc21c83e503da) (w 0x12a41fc846f08ca 0x6fc41885e70bf2 0x2a61e580fd0092 0x1cbc1038351115d)) (q (w 0x1fbc2668181122a 0x1ec449184df09ca 0xdae3f08485037e 0xd9437781a90159) (w 0x23d42d5804d00b6 0x8fc12382790502 0x20c40f682070f06 0x24ca02dc393037e))) (q (q (w 0x198439782078326 0xf942f3836b00b6 0x149429180490796 0x1ec202dc7e101fa) (w 0x204449486591172 0x209405481ed00b6 0x10bc235846508de 0x17e425483f90872)) (q (w 0x1241e585e7112e 0x22ec352405b81fa 0xfe43cd878708d6 0x17d42548311062e) (w 0x179c0f6805b0be6 0x3f429280490796 0x2a603780a680b7 0x17e207ec19d0e5d)))) (q (q (q (w 0x1ec05642478952 0x148e32985c686d7 0x16a292c37b1055 0x7b4180405b852a) (w 0x16ae470872e852b 0x198625483190bf5 0x1292352c04d0815 0xccc2f148258186)) (q (w 0x20c0544335866a 0xcb619683628153 0x4a21b1c60d0d89 0x183625483190102) (w 0x17e214fc29f0741 0xd3c48f46c58622 0xdae161836a9063 0x40244bc5e70be5))) (q (q (w 0x13f20c6c0cd031a 0xc12457c2e90b9e 0xfc425648c586f6 0x14642e5862e91cf) (w 0xee4156883091df 0x96c17948f7877a 0x242e12f861d0bba 0x18a248ac0990159)) (q (w 0x13bc296491f8af6 0xf5425349318bce 0xd4c40488309267 0xd141aa824e927f) (w 0x250e46484a686ab 0x90c16c81e905e5 0x251623685a28487 0x251e2c2858710e1)))))) (q (q (q (q (q (w 0x14724a4c03b024d 0x2536182894b8b9e 0xe0a4a7c5590c39 0x25461dc83bf0576) (w 0x254e1fe8909094d 0x18ba4aac0771161 0x179c2fc49578b9a 0x256e07182fa92b3)) (q (w 0xe0c4aec2790779 0xe0a4afc34f1062 0x25861dc83bf0572 0xe0c15680990519) (w 0x25841a7883112be 0x257e2ee82f4851b 0x129c26380c30c3e 0x253c28149638942))) (q (q (w 0xbec17a81c50bba 0x25960998336929f 0x13fa4b3c5610c39 0x221a4b4c4eb07aa) (w 0xf4296488784f6 0xbec16c888692d7 0x18f2443c3bf05ea 0x177c179496d8bb6)) (q (w 0x25c62ef82f692df 0x25321c7c38f000d 0x2b24b9c7e307d2 0x5040b04975812e) (w 0x5061ea84a70942 0xbda4bbc4eb0a35 0x2407c492f925e 0x13ac28e49798016)))) (q (q (q (w 0x26c23b497b87d2 0x25f6346863c88ef 0x3ce07b800f01e5 0x3de007800901d1) (w 0x25fe2b183dd0a09 0x26061ab8347049d 0xf6c21688c70d3d 0x93c1c4863e8d3f)) (q (w 0x154430e48c78d1a 0xee417a88870bba 0x174c321488786a6 0xf543f746418c82) (w 0xb6c07c46438fc2 0x8c13181e881f3 0x6fc1044263837a 0xb760e082dc8413))) (q (q (w 0x1692307c5570c1d 0xf2c1fd45a58aa6 0x16862a985a087f7 0xfe2278c3cf09e1) (w 0xf3424e43f98796 0xf8e1e483e2879b 0x8321f0c3c907c1 0x6fc105420d837e)) (q (w 0x12762a985a28417 0x15d22b9c5510ae5 0x6f40f445758aa2 0x79e0de81e683d3) (w 0x22720f5c1bd03d5 0xccc05e45a38aa6 0xcce2a98944817b 0x157a40fc0e3103d))))) (q (q (q (q (w 0x15242ae455f8a92 0x7f60db81fc8abb 0x162a1edc3c307b5 0x152c2c4458b8a96) (w 0x13b62a684ec8b13 0x228a0e9c1b503a5 0x1b444d489d8612 0x227e183889e9147)) (q (w 0x25ea054c1a90151 0xd7448549458a6a 0x23062a888c09217 0x2582121c24b0485) (w 0x152c4a3424b834e 0xa360d3828c928f 0x1a0dac1b5104d 0x198c00346698cd2))) (q (q (w 0x198e344823c800f 0x8f2344c68b0479 0x1a8c216423d8d1e 0x1a3e353842c8d17) (w 0x13b2216c6a90859 0x1ad427646a38d66 0x13b635884ec8d4f 0x180a354c6cf0c05)) (q (w 0x1b3430146b18da2 0x198e36486628c07 0x1a345c6c90d15 0x1b2c34440078d96) (w 0x13b636584ec8d13 0x1a0a338c6c70ce1 0x1b1c35146838d8e 0x8f6360823c8d47)))) (q (q (q (w 0x1a3a334c6af0cd1 0x1a6c33d468f8d5e 0x1a1e34d86868cf7 0x5a34dc7c3002d) (w 0xf0400b43c98792 0xf2e1e580168783 0x5a1e7c3cf002d 0x1dcc00b44318862)) (q (w 0x1ace3dd80168d5f 0x5a35ac7b7002d 0x1f3c00b46c18f42 0x1b263e980168d8f) (w 0x5a365c7c7002d 0x1c0400b46cd8f7e 0x1b463c580168d9f 0x10f200bc6e3002d))) (q (q (w 0x1d6421e4015802a 0x36006843c8dc7 0x1b8a008c0110879 0x1d8434d443d8ec2) (w 0x13c60e184f08d37 0xf0205ec1c10179 0x70c1e743c18eae 0x1a9e0dd86a6879f)) (q (w 0x1a8a276c1bb09d9 0x1d3c35741bb8376 0x1abe3ae86b28d47 0x1b02359c75b0d69) (w 0x1da436346b58eaa 0x1b1e3b586c88d83 0x1b32364c7630d95 0x1bdc36746cb8ebe)))))))) (q (q (q (q (q (q (q (w 0x1b3e3a886d08d9b 0x25a200bc6d9002d 0x73445746d18a6a 0x1b8e0e685028db3) (w 0x1c060e6887d05c9 0x24bc3abc01f03d1 0x543e5475985ee 0x1d86402800d0022)) (q (w 0x187a3b9c36f05fd 0x7aa3c5c57304d2 0x80c451823704b6 0x77416d82f68f43) (w 0x1e341f487908f6f 0x18fc144838c8f77 0x1e423dfc6051176 0x1f8a3e1c7970af6))) (q (q (w 0x186a3e3c7f107aa 0x9ac057478b8f16 0x1f4e23c80ae8f9f 0x209e13d82870149) (w 0xb6443ec02505e5 0x9ec12782438486 0x221c1df83b91216 0xbec131815c915f)) (q (w 0x2586242840c925f 0xbcc22982650ae5 0x174c2ec861d0c3e 0x187c12f888092f7) (w 0x7dc45e48818c46 0x181431f41f183e2 0x22be1a988ae83ef 0xbd4012826503d1)))) (q (q (q (w 0x188c30f85dd05e6 0xb6412182f4917b 0xae4156824e8487 0x11fc241842c9307) (w 0x15cc2ee8620930b 0x98c042808705f2 0x7d44bb498782ba 0x262e16c89649313)) (q (w 0x26361dd89830c12 0x1bb24c7c4c90859 0x26463b288051306 0x1aee34786bb0abd) (w 0x1fb24c9c2d705fd 0x132425049958a82 0x266626484e2932f 0x15ca4cdc4f50ba1))) (q (q (w 0x1a5a4cec61d08a6 0x1c721a0c341047a 0x14724cfc6df033e 0xdec31649a183ea) (w 0x2696229861e9347 0x3400880150d69 0x18042658870934f 0x18b431584df0b02)) (q (w 0x7cc18049a99126 0x3400886c69357 0x1cc05749ad901a 0x19c4ba49af8106) (w 0x26c62ac85ac92eb 0x26ce275857b0a31 0x1cc006848f015d 0x21405249b58106))))) (q (q (q (q (w 0x120c27349b7812e 0xdde1bb862a9373 0xc8c1be823d0d31 0x26bc4ba87ca86fb) (w 0x25d61e184a08d33 0x9be13782710c59 0xbea138c64b10a1 0x1ae42ae49bb8642)) (q (w 0x1aaa4dec5490d16 0x1572345c48b0d16 0xf0c482455d84a6 0xa1446146ab878a) (w 0x1cba482c1bf0aa6 0x24024dfc35306a2 0xe0a4e0c91b018a 0x177430f49c38ad2))) (q (q (w 0x152c31449c585f2 0x173c27d454b8a9e 0x111622284fa938f 0x186a4e4c4950841) (w 0xa41e449cb8ab2 0x273e2b481e8939b 0x1aba4e8c0510209 0x274e00680150022)) (q (w 0x27561a98769127d 0x269a4e6c1bd1399 0x71428149a78f56 0xd742b4885093af) (w 0x2766324883e86bb 0x270e1dd89c30b91 0x1a624edc64906b9 0x133c3b04699833e)))) (q (q (q (w 0x182431049dd89a2 0xabc1c0897c93bf 0x270a4bec6510576 0x195c1628495034e) (w 0x2624230851c9387 0x11860fa84eb0a6e 0x93a4f0c5790c51 0x18242968527050a)) (q (w 0x188c30f85690bb6 0x1234248876093c7 0x279e304861c93cb 0x93c46185690c39) (w 0x27ae00889cc93d3 0x163431d85db0a51 0x176c29349ed8c9a 0x27b42c6805b0c76))) (q (q (w 0x544d649ed8c9a 0xd7c44449ad901a 0x191c42849ef8ca6 0x27ce236864493e3) (w 0xa3447b82891061 0x93a146c1a70496 0x1392418c2bb055e 0x6f417948f7890e)) (q (w 0xd741c049f58382 0x27de0a780e886bb 0x27e617c826302a5 0x200400a80110d91) (w 0x27ee16c82f88d93 0x27f644283e30845 0x14b429382850975 0x1094442849a93ff)))))) (q (q (q (q (q (w 0x13c62aa84f0910b 0x280621280210839 0xbd2501c371073d 0x1124310487d90fa) (w 0xa242d04a058896 0x26964d289f0940f 0x16ba4bbc57912ed 0xe2431e42118422)) (q (w 0xaf4158868d049e 0x16541c5863c9413 0xdce1b9839e9417 0x17ca504ca090b8d) (w 0xbe2506c5e50c9a 0x29a507c26305b6 0x12e42f141498292 0x21f44e782f29423))) (q (q (w 0x273e2e985d90c3a 0x58a509c4690939 0x7e417e4a1586de 0xf9420342fd86da) (w 0xf0c20387b4942f 0x7b411c4a19878a 0x16c2944a1b80fe 0x287e2f28a1d8a4e)) (q (w 0x103a47bc19511ed 0x38c17a4a218326 0x1dc07281289447 0x289e1e685e2944b) (w 0x25f2514c5610c35 0x25aa4bec5e90b1a 0x158c2e4496b8076 0x226632788989457)))) (q (q (q (w 0x17da516c64b11e5 0x12242734a2f8caa 0x68c07881269463 0x15ec3164a3380c6) (w 0x273e4e7897a946b 0x4a251bc4c709c5 0x142201cc1230072 0x1a741ed4a3992e2)) (q (w 0x2840be4a3b8cbe 0x28f62f385f48143 0x141a51fc18b09c9 0x19342fa4a4189de) (w 0x291627785049487 0x12ec04c82790149 0x292632985f4948f 0xd161a2898311f1))) (q (q (w 0x292e2f384ef1439 0x17ea4dec2571379 0x20dc5244a4d895a 0xd1412548378ac2) (w 0xd162f281f68497 0x293e0d389830769 0x552528c64f0c7d 0x218a0b3c16702de)) (q (w 0x13bc2f1416f860e 0x294e0c7810090c7 0x129a458c0751161 0x13342514a5581a2) (w 0xdc44154a57819a 0x1f4432387cc94b3 0x29762bc8a4a94b7 0x138a52fc62d0f72))))) (q (q (q (q (w 0xd4c3c44a618326 0x195443c4a638c3e 0x1904145817c94cb 0x29a60c488fa94cf) (w 0x149a535c18309c5 0x29b62f4859907e2 0x29be18681dd05f5 0x29c62f4858d0c75)) (q (w 0xf02539c2b10149 0x188a1e0c015001a 0xd6430f4a7586b2 0x229253bc64b0c0a) (w 0xf144d04a798582 0xc1c17d49a1878e 0x15844284a7b83ba 0x164c26b864094fb))) (q (q (w 0x2a061ab861c94ff 0x1c7a541c56d0c0a 0x2814006418d831a 0x2816213842308ca) (w 0x282a542c3190bf1 0x131c4ba4a878c0a 0x2a2e18882f49513 0x179432384d70c7d)) (q (w 0xdc41b787d10e76 0xc2c17a4a8d86ce 0x68c03d811e951f 0xd1632383449523) (w 0x20743c4835f0319 0x14f44d0418d8672 0xdbc0c5839e9527 0x2a5e44483e0952b)))) (q (q (q (w 0x142254cc5610a0d 0x1f3254dc8cd07c2 0x29643cf4a9d8caa 0x297a54eca9d153f) (w 0x1e7c3b8837111c6 0xc4418b83190f12 0xf1c1e184ad0bea 0x295252fc7b50bce)) (q (w 0xf0c4714a558786 0x65c2724aa1878e 0x2a9632987cc9547 0x18fa553c5fd0ba1) (w 0x281e2f2863b140e 0xf1c1e2857b0a41 0x7d4478452183ea 0xc543c487711553))) (q (q (w 0x7d445c4aab8616 0x1f445558a9e955b 0x2a7e2fd85f30bca 0x1b843e282c30b8d) (w 0x11e424384850af2 0xf0c1e284070a32 0x12a454243c5878e 0x2a161c183b48dc3)) (q (w 0x2aae1f1848d084d 0x1742557ca550f11 0xb3c1734ab1859e 0xdbc0c2839a9567) (w 0x141c0e282e4956b 0xb3c43685610672 0xf0600883c0956f 0xf024f3c56113cd))))))) (q (q (q (q (q (q (w 0x13bc28443c18f82 0xb3c1b882fe8f83 0x2aee19c881c9573 0x1e7a55ec3190be9) (w 0xc6418a86ff1546 0x14e43de85e70bea 0x2a8e3da84851432 0x1e2437f86670f3d)) (q (w 0x17d44478319062a 0x131c52a8a62957f 0xdc43cf89750f9a 0x1f442bd85d30c5a) (w 0x2afc2f387bd0bca 0x298c33086fe94c7 0x14843de4a639546 0x14862f285e70fa2))) (q (q (w 0xf02551c4a90be6 0xd144d28a8d09aa 0xdbc3e8873b0c0a 0x65c1cf836706e2) (w 0xc2c1af879f0542 0x1d4c3c4871f0f9a 0x14842fa43c194aa 0x1dc455186ff0782)) (q (w 0x151450c43c194c6 0x1dc41e087b5090a 0xa842da43c194c6 0x1cee18b85fa8a43) (w 0xf0452d8a9d0781 0x286604087588783 0x17cc54f85e70f79 0x296e1e087c50ca6)))) (q (q (q (w 0x298e2ec85ef05e9 0x22e43dc8a7d0fa1 0x26864d081f50a6e 0x259c2ac85010f71) (w 0xf1c1e1860513e2 0x177c17c45018ca6 0x16342808a1f038a 0x26843de8a590fa2)) (q (w 0x1e245318abf0ee2 0x4040c680c301a2 0x296c25486ff032e 0xf043e287cd0ca6) (w 0x17d41858aae831b 0x1f140c6879f0cb2 0x30c25145018782 0x29941a88a8f098e))) (q (q (w 0x295452b87890e3e 0x1f3428085d30bb2 0x14060c6879f0786 0x140437f84a90e75) (w 0x1f140c6879f0cb2 0x196439d418d8782 0x1f12280c3c10f8a 0x17cc38fc3c1154a)) (q (w 0x1f4455687bc8e77 0x1e7c39d85e50bce 0x17ec18c87710a02 0x176c55b45018e3e) (w 0x15844ba84c70c36 0x1e2455087b90f9a 0x6343da85f50622 0x1c7e1e087c5154a))))) (q (q (q (q (w 0x2a9438f8abd0ee1 0x20da38fc3c10f8a 0xf1429a87b91512 0x1ef454987cd0ee2) (w 0x2a9438f85e70bde 0x1ed41e087c50a02 0x212c3c443c5831a 0x2a9437f8a55095a)) (q (w 0x6341e283c10f8a 0x163452f87d08a03 0x1ee42f38a4b0be6 0x1dc454986ab0f7a) (w 0xf043e28aa50a02 0x6343da83c50dfe 0xf0618585f4831b 0xf16302835f12cd))) (q (q (w 0x1702280c48d0b8d 0x2a1a2f7c5c908d2 0x165c2e046ab8c92 0x1c7e10182368dff) (w 0x186a0c6c18d0f91 0x1cee30285610c92 0x272a3dac6470bed 0x17423dec4fb098e)) (q (w 0x11b41fc42e185c2 0x25d629685291097 0x26860ee80dd05ed 0x4924e5c081024d) (w 0x113c1f14a199432 0x262a52ac41d1402 0x9fc24e498b8712 0x77416c82f294af)))) (q (q (q (w 0x2176153885c94b7 0xfea52fc5e7048d 0x1074213846d007a 0x29f601383e2883b) (w 0x25141f482130811 0x16342f4852e950f 0xdd41bc88709513 0x1c7443f8786951b)) (q (w 0x79a549c0cd01a2 0x14141308a9d8052 0x186c2ed8a9f8a0e 0x2a86329856110da) (w 0x11da551c35f0e39 0x65c45b4477891e 0x93c46889de916f 0x32406b838e93bf))) (q (q (w 0x4400a86cc954b 0x93a557c70b001a 0x186c1348ab78656 0x343644abf8c3e) (w 0x1f425546c99002 0x1872560c11f0246 0x1682561c5db06b2 0xc02562c28b08ea)) (q (w 0x12920dbc1b9036e 0x16408341b9898e 0x2b260f18934958f 0x23ca565c1a50771) (w 0xf82566c58d0bd2 0x193c1e04acf889e 0x142422788c08c9f 0x6945424ad18a0e)))))) (q (q (q (q (q (w 0xc1c1a18a5a950b 0x14062c985008687 0x8e2569c58d143d 0x131c4864ad5857e) (w 0x2b660d583b895af 0x115c56dc26b0ae5 0x47c04084aa95bb 0x132c4dc4adf8246)) (q (w 0x2b2e1898aca9373 0x2912570c2a91229 0xa41f04ae387a2 0x141c28284d115cb) (w 0x16742934ae78c46 0x2bae19c82e495d3 0x2222576c35912cd 0x183c2f14aef86b2))) (q (q (w 0xcd619a80bd026a 0x1a9a0ddc3c70375 0xf1c276460f878e 0x13b62268a7c878f) (w 0x2b32353c64b1505 0x17943da4a7d8c92 0x193e2f2864e8f6b 0x2bba541c5e91485)) (q (w 0x17a44f64acd8cae 0x28762f38a1c93db 0x218a528c5e514a1 0x194c41b48638bce) (w 0xf1632483c4906f 0x26ca4d0c30d1341 0x61450a49b38a66 0x269630289a4942b)))) (q (q (q (w 0x1aea3d0c0090f41 0x62c1b945498a92 0xd76328835c86e7 0x14ba328c1a11319) (w 0x290a295c52b0baa 0xb6c4d0452f8bca 0x262629b89888d77 0x1e824c6c6471349)) (q (w 0xd6432847a180da 0x108c01389fc8ca3 0x1e0403687ca9343 0x11342288158934b) (w 0x2400789f695df 0x2a944c784a093ef 0x1024240847b00a6 0x10b2240c1b7080e))) (q (q (w 0x234a4c7c4c90996 0x544f548d389d6 0xb8617084a693d7 0x2b763118add02b9) (w 0x28ea0e8c1d105d1 0xaf42e44a3b836e 0x2bc60dc861a857b 0x6542e382b10dbd)) (q (w 0x123412781010b2e 0x182431189a70ad2 0x21fc4f7835f0c0e 0x129426384cd0e3a) (w 0x12a437e87ab0eaa 0x269c2c78a1c95e7 0x21fc0fa84cf0f4e 0xb342ee85df0602))))) (q (q (q (q (w 0x1d5a57ac9ef0ca6 0x239c2c7842111d2 0x133c43f4757891a 0x16410f48e98c0e) (w 0x1b7c0e2853703ea 0xa3c15889c50f4e 0x2bcc2e380c3143a 0x194c43687a5091a)) (q (w 0x1bf4187876f0b2e 0x13ac27d421f8622 0x150c46486230ab2 0x24aa158c7a30f4a) (w 0x278c294846507ee 0x17cc10f82b10f4e 0x194c43687ab0eaa 0x2924187876f0b2e))) (q (q (w 0x176c3048569049e 0x1d5443f86230ba6 0x87e1af86530f56 0x17d42fd882514c5) (w 0x87a158c35f0ca6 0x23a44f789a70372 0x16fa1fbc0c30ca6 0x2b9c2cb88c9882e)) (q (w 0x176c12785f30a0a 0x279c4b381e30ba6 0x24ae1af86530ac2 0x1d5c2bc89890f4d) (w 0x174c30885f30b7e 0x12343d2876f0ca6 0x1d5c27885e29313 0x7c50283cd14c6)))) (q (q (q (w 0x18742b481e90016 0x12843d183d11312 0xbe449587a511fa 0x1eac3aa83f715ea) (w 0xc44187876f06be 0x269c10f84c70562 0x87e32988e913de 0x188a158ca8709fd)) (q (w 0x24e408043f7889e 0x1bf410f871d019a 0x141c2268ae48eaf 0x158441b85051257) (w 0x133447e87a51313 0x17ec2ea84a90f46 0x1c743ab83110bea 0x263a10fc653043e))) (q (q (w 0x6dc47e84a7154a 0x28161f485188eaf 0x1fa44e94a8789d6 0x29d63258a7493a7) (w 0x4ea511c30d1445 0x4ee0be817f033a 0x362573c2d70601 0x3660db865f0cea)) (q (w 0x14aa33ac30d15bd 0x166c3224af38b36 0x2bde32388ba95eb 0x16b42da82530a91) (w 0xe661b8839895f3 0x55c1438267156d 0x99e0bc886502aa 0x13f4221855b10e1))))))))) (q (q (q (q (q (q (q (q (w 0x18a2143c1b709fe 0x61408244438bfe 0x139421f84e2830b 0x86e0db821a887f) (w 0x26a24a3c1b7128d 0x6dc0f849a9836e 0x197e0db865e83e3 0xe3a003c1b7000d)) (q (w 0x6dc480438f836e 0x19a60db86689203 0x1a4a348c1b70d21 0x6dc48c4693836e) (w 0x198e0db86629233 0x8f2344c1b70d11 0x6dc438423d836e 0xd060db834090e3))) (q (q (w 0xdf24e0c1b71381 0x6dc546437d836e 0x6de0db8aa4951b 0x582552c0db0f95) (w 0xa6c43840b38166 0xa6e272843f0d16 0x1bba21fc0810475 0x10b255bc7e1090e)) (q (w 0x56a57dc4a7036e 0x2c0128023027a 0x56e32f866e827b 0x2bf60d4807b024d) (w 0x129257fc4850b69 0x179c3fe4b018992 0x3340804b038bca 0x159c24885be960b)))) (q (q (q (w 0x2c261c7842c960f 0x2c2e26884cf155d 0x11ec586c3e7080d 0x12dc2388aae961f) (w 0x2c4e2f2870e9623 0x192c5168b1103ed 0xd4c138884508a6 0xc2c17d4b119626)) (q (w 0x131c252870f0186 0xd4c1388265108a 0x1c2c37b8b110702 0x2c461b3882c84e3) (w 0x134a1fbc44d07ed 0x2c4e30e86230c0e 0xb3c58ac1cd05d1 0x1b3258cc833162f))) (q (q (w 0x228c11c8b1b80f2 0x8e400f8232963b 0x9ac134815c963f 0x243e0df890e9643) (w 0x2c8e134825f0775 0x18721e9c3d31611 0x141a592c5510aae 0x10d4593c50515ca)) (q (w 0xfe2594c5550aa2 0x105c282403d807a 0x2cb628687e89657 0x21f2597c0e30e15) (w 0x2dc0944b318bb2 0x7d44674b33824e 0x2cd632a8808919f 0x2c941ac84d30c35))))) (q (q (q (q (w 0x10ec21a85571012 0x10d42694b378aa2 0x155c2a8861b0876 0x19545924b3986b2) (w 0x20244ea8b249677 0x2ce459d49d58492 0x2ce640488050caa 0x186a59dc5e90c79)) (q (w 0x131c40485510aae 0x141c54e8504967b 0x15542a88245167f 0x2d0e070811e9683) (w 0x2522516c5e91459 0xf545964949808a 0x280a596c55107a2 0x2ce43d5828f0302))) (q (q (w 0x280e0cb8a02968b 0x2d1e394835f1011 0x29a597cb2f0e51 0x179c4024b49811e) (w 0x149a5a6c5291697 0x2d2e2aa85531696 0x2d345a5805b1009 0x1c2a5a5c5550aa6)) (q (w 0x11c1fd4b4d832e 0x2d461ca84e4969f 0x2d4e12a825909f9 0x1e5418c86670e15) (w 0x1eac323888f0bea 0x2d5640485e51672 0x194c24c4b57900a 0x28d440088090586)))) (q (q (q (w 0x10e421a85530952 0x12665a587f50aa2 0xdc424c8a030e15 0x201459c87ab051e) (w 0x280a24ccb57101a 0x203459c87ab051e 0x9434d4a0396ae 0x2d1451981291666)) (q (w 0x1ec1b982370e8a 0x92412286530596 0x2d5c40687ab051e 0x1c2c18c85fb1672) (w 0x202424c88051406 0x2ce445c87aa86e7 0x1df45a587f503ea 0xf54469449986e6))) (q (q (w 0x56e0ad805e8d37 0x2cf459488fd0fd1 0x16fc24a87db0c9a 0x126440688050c9a) (w 0x9141b982c70592 0x2ce42a882490aa6 0x12660cb839e86e7 0x2a423a2c193165d)) (q (w 0x219245cc0db01de 0x47c0a281750c6e 0x51604b80f1014e 0xbca341c6831231) (w 0x8ac10548d38bb2 0x924106420b8076 0x2d1a115c3731696 0x1d12519c825099a)))))) (q (q (q (q (q (w 0x125c0534745832e 0x38c2548113011e 0xdcc1058439086a 0x2ce416588051696) (w 0xe7a047c2450492 0x2ce43d58745051e 0x23c080870a8417 0x82c1b8880d0c9a)) (q (w 0x28cc469888f0bf2 0x2ce43d580c30e8a 0x89c11580410012 0x23e40283730452) (w 0x1eac4568b551019 0xbdc16681ed1672 0xdcc1138229011e 0x27c4406408f900a))) (q (q (w 0xe7c19c83711012 0x201414785510742 0x289a105cb390f56 0x82c0c089490bd6) (w 0x155c106800f05ba 0x155421d824d0492 0xdcc11488051696 0x2cb4250408f811e)) (q (w 0x17ec25487db167a 0x89c1148805011e 0xce41d0408f86e6 0x23c501870a8417) (w 0x2d2c1b982490412 0x4740a880a4811f 0x64c38586eb0e52 0x5cc27181970332)))) (q (q (q (w 0xe8c1c687ab02d2 0x179457b863d0be6 0x154c047824d0492 0x154430d84c7164a) (w 0x32c45341738aae 0x1df438587290fd2 0xc5c1ac87951682 0x2c9419c89d5062a)) (q (w 0x28743fa40cb9012 0xc443be8795119e 0x8262aa85530632 0x2c94113c3390735) (w 0x203406587ab06e2 0x2d32114c80902e6 0x1eac1b882290412 0x20240b9880d0196))) (q (q (w 0x5ce24284de8197 0x200425487db167a 0x15442a9808f0b82 0x186a047c0cb0bf6) (w 0x65c2a88557146e 0x2cdc3d5808f0e16 0x32e59a808f9012 0x1eac104c3710c59)) (q (w 0x28743fa857b0196 0x194c40085550aa6 0x23e0478647101a 0x21c2065c48509c9) (w 0x23c4044229853a 0x4f609e81e8811f 0x8ae02c81950209 0x1472122c6630d71))))) (q (q (q (q (w 0x16042da41f183e2 0x93602e840c8493 0xb7648c81f31201 0x24621b9c98509c9) (w 0xe3612a80610ce2 0x5ca21ac68503f9 0x38c33a4439898e 0x247c2e5851a8877)) (q (w 0x1d45a145518af6 0x1556244815a8aa7 0x155e4c28a3b132d 0x9ce13982750a35) (w 0x19a213ac02107c1 0x100c26f466383e6 0x2012201c481093e 0x144081408f811e))) (q (q (w 0xf6422284a08903 0x11bc04b83fa888b 0x2a8a237c421015a 0x17f4314467186a6) (w 0x1a5a35cc6210d0b 0x1bae19f8697847a 0xc240718351125d 0x1c4413887128e17)) (q (w 0x6ac38542718df6 0x275a394c72f0e17 0x1d1631189c50ab2 0x1df60e3833d05d9) (w 0xcfa1bbc60106ed 0x1e56281870104b2 0x73416781c70369 0x1804191862a836b)))) (q (q (q (w 0xa6414889188f57 0x129c2208a3a8523 0xca43584299894a 0xd641dc44418966) (w 0x142e30c850a8967 0x1ac638d8aed0f2d 0x1e5c39b838714f9 0xa8c0cd47db8f22)) (q (w 0x13bc2c685288547 0x7d428f47e98bd2 0x20062ed85048feb 0xe023edc7db0f0d) (w 0x23c1274381811e 0xe0e0478382849f 0x16f2402c08f11f1 0x23c2bb45bd811e))) (q (q (w 0x202604788d08aef 0x22fa1a4c08f0691 0x23c1aa480d811e 0x22b604788ea86ab) (w 0x260245fc08f12a1 0x23c46148d1811e 0x231e04788c69187 0x22ba006c08f0019)) (q (w 0x23c32848af811e 0x220604788808ca3 0x42475c08f1305 0x23c00a4011811e) (w 0x23e604789c2802b 0x27a24a4c08f13c5 0x23c4da4951811e 0xa36047828c9303))))))) (q (q (q (q (q (q (w 0x2822418c08f1061 0x23c1ae4983811e 0x25f6047897c86bb 0x92a4dac08f149d) (w 0x23c55f424b811e 0x2176047885c9387 0x99a4eac08f13bd 0x23c5424267811e)) (q (w 0x277e04789ea93af 0x1d7a047c08f121d 0x1d743b587630fd2 0x3bc36041bf837e) (w 0x714147821c921f 0x27a600686ce93c7 0x1ad24f5c2a10b6d 0x2c842b94a0381ba))) (q (q (w 0x2764504c62108ae 0x28ce302835f02ba 0x57251dc0150d81 0x443654a099412) (w 0x28ca527c00d002a 0x1b52542c0e3033a 0x267e4cf81a70342 0x1e6a551c5790b8d)) (q (w 0x27a255fc71101a2 0xe024f4c0150022 0x2c961dc83bf0566 0x2ca60e081bd05ed) (w 0x2cb61c1885d0769 0x1cc40ea82d90342 0x30c06682fb05ea 0x21d2597c3070ed6)))) (q (q (q (w 0x54351435d86ba 0x21741de46a3801a 0x27d4325835c90eb 0x20e4443435d86a6) (w 0x215e0d288569073 0xc4c4eb81d90475 0x2cde50588c6966b 0x93a59cc4eb09f9)) (q (w 0xb643df4b3d8716 0x1aac46347bf8bb2 0x1efc0ea84530ae6 0xbec428861f0bb2) (w 0x2d063028a6f05ea 0x2d0e37a80d10e6d 0x28e25a2c0830055 0x4451d4a3983ba))) (q (q (w 0xcf43484a3b801a 0x7fc11b4b478676 0x299e1c58a669697 0x19025a6c56d0c39) (w 0x11e43524b558716 0x1c3406887968d4b 0x1bcc06a86fa96af 0x3443824b5991fe)) (q (w 0x21c2b94b5b8f1e 0x2d760ae8621010a 0x2bd62f4838b15e9 0x1c625afc8e10e45) (w 0xb0c11c48839106 0x2d860ee87c08587 0x5ac40482a90149 0x20e041815502ba))))) (q (q (q (q (w 0xade15582b7049d 0x2d8e42b819d0e71 0xbec2ee81dd16b9 0x1bf25aec35f05ea) (w 0x122426f4b6584e2 0x11ac236863a96cf 0x11c426d4b6987f6 0x269a5b5c1f711e6)) (q (w 0x122436f4b6d899e 0x6040d48b6f89ca 0x172413f88c296e3 0x159c2488b070c3a) (w 0xadc2ca85c496e7 0x1874224834b1186 0x2dd630285670c36 0x216221dc19d0875))) (q (q (w 0x99c40486370132 0x12a31bc19d02ae 0x66447d404b813a 0x574154880896ef) (w 0x2de62498087015e 0x1082133c13104cd 0x39c3664b7b8896 0x10825bec6f301be)) (q (w 0x73c1724b7f80da 0x443514b81867a 0x2e0e26687308d47 0x75404685dd10cd) (w 0xbec0ae82f516ba 0xfc0bc48679036 0x4cc596417b82f6 0x2cb41c1817a965b)))) (q (q (q (w 0x2d76596815682f7 0x2325c2c3b50566 0x54c1da8455057e 0x1156596838316ba) (w 0x257e1a9895f10f1 0x8ea5aec1ed0609 0x2e1e0ee834310ba 0x2e2603480f1023d)) (q (w 0x1ad2133c0ef04cd 0xbec17a81db05b6 0x2e3615983829717 0xf4a565cacb077e) (w 0x1a1c0fe43d387ae 0x314067838e83fb 0x4e00982668d0f 0x251c14d8b530739))) (q (q (w 0x99e275862d0b0e 0xb9a14dc4eb0889 0x195c53c458796a2 0x1e8c3f087dd0e42) (w 0x2d46153835494f3 0x2e3e39680cd0e1d 0x108205dc0bb066d 0x3343894b9187a2)) (q (w 0x190c27f4b938e62 0x12b42fc4b958fde 0x1c5406686f4972f 0x2e6e208872c9733) (w 0x8e25cec1d505e5 0x12a44e54b9f807a 0x18a452e87909397 0x76449a4ba1923e)))))) (q (q (q (q (q (w 0x2e8e03f82c283b3 0x2e9607780f10f95 0xd4440d887708a9 0x93c346898a88ab) (w 0x262e15f86ec90ef 0x138a5d3c2ab0475 0x7fc11c4ba98316 0x2b404c893e9757)) (q (w 0x122437682bf076a 0x2e925d6c76508f2 0x12925d7c2fb03b6 0x206c5d24bb1971e) (w 0x19d221dc35f0876 0x28843964675975e 0x1d825d9c43b175f 0x21fc3964bb589aa))) (q (q (w 0x138c5dbc4c7099a 0x181438781970c92 0x2eee06181009773 0x1bb424482a50b6d) (w 0x15645dd8a33033e 0x1334396835f0c42 0x18140cb84f3098e 0x296440b8bb9101e)) (q (w 0x65c2718bb30e1e 0x2ece40a8bb30e1e 0x1c3c1af8b8f0201 0x2ef615286ec9773) (w 0x1624059893304cd 0x268c1bb8277025e 0xdbc2d389d9102e 0x1b0c396835f0316)))) (q (q (q (w 0x6a443340b38d1e 0x4ba133c35f01c6 0x1c3c55a8993064e 0x203c24486ed04ce) (w 0x117c4c7867b0166 0x1cb40b18161147e 0x131c26684cb0992 0x1d241b7818b09c6)) (q (w 0x2ce40a818d1766 0x60427188d9176d 0x205c1db816f06ce 0xd4c1ae82c10cae) (w 0x38c0d5886684cf 0x7f44c7427786a6 0x28d42c08583060a 0x1bb20fec62d1276))) (q (q (w 0xed427282bf032a 0x26940fe8367175a 0x1f2c1ea802d0fbe 0x115406180df094e) (w 0x206c3b2820f0342 0xc122c4c4cd0e5a 0x24ec0fe81630066 0x16243a4837b030e)) (q (w 0x1cb440b82770e1e 0x83c26384cd108a 0x9de133880f06a6 0x1a401f80ad0dd9) (w 0x3e423c848910ba 0x19d456f84df05b2 0x138c061818105ea 0x203c1a98765094a))))) (q (q (q (q (w 0x11543a4403f84ce 0x30c5c78181030e 0x1c3c3b284a509c6 0x1ebc13b803f01f3) (w 0x6340598267902a 0x9de1e384348167 0x1d9410789a5170d 0xd4417d80df1036)) (q (w 0x1944db43c783ba 0x11561af895a886b 0x133401f8a610f5d 0xfe0ee84550e5a) (w 0x162639684cd1761 0x16241af8bbb05f5 0x19d63878815032e 0x23dc11880650dd9))) (q (q (w 0x93c3ef87cb03fe 0x1cb42b683c71036 0x3e426384cd0c42 0xd0c3b2885d0e1e) (w 0xd4c17982db0bba 0xfc33a87af03ba 0xfe40a87ed03ba 0xf8207cc935049d)) (q (w 0x2cc01f4231889a 0x2ce1fa89a0807f 0x230c52d896f01f1 0x3e611b823b04f2) (w 0x2d2a1e3c1dd0102 0x9c1e4824f134a 0xbcc284893505b6 0x83c52d82fb12de)))) (q (q (q (w 0x287a33ac1dd0eca 0x1a436046c38b36 0x196c447486780ea 0x176416d8867174e) (w 0xbec17b83510692 0x236631280e30ed2 0x28f432c88530f61 0x214c2e58b9490a7)) (q (w 0x8e2429c1c509e6 0xb6c047885d10ce 0x28f432d881f05b2 0x75436887fb10a6) (w 0x1da431288d9038a 0xfa420348538fc2 0x25c4361834891b3 0xb6451148f785f6))) (q (q (w 0x2e5249dc349049e 0x75449d86c309d2 0x23643fd88f7038a 0x17945218811090a) (w 0x1da407188531032 0x214e27986430fc2 0x1cbc47bc4cd11f9 0x214e01f87e110a6)) (q (w 0x1d02273c19909cd 0x19642ba495b9712 0x9a422785f506ca 0x142428385d905b2) (w 0x774537897105ee 0x264e567850686cb 0x26de071834905f5 0x1cbc1b280c30821)))))))) (q (q (q (q (q (q (q (w 0x8ec11b8279136e 0x1fbc0ee86bb10ce 0xd9601f88530ed2 0x2aaa429c3e3084d) (w 0x8e402483fb085e 0xd240ed82ab13fa 0x227451182f70cb6 0x2276040889101c6)) (q (w 0x9e44d080490419 0x20421f823705ee 0x1b842f385d90952 0x10bc2328852887f) (w 0x250450c485393fa 0x27f442983fb008e 0x16f444e843f03b6 0x17642f285e70bf6))) (q (q (w 0x1b8404084a90baa 0x1c921b2c03f06ca 0x26cc4de489d91ee 0x265c27f84fb161e) (w 0x227427583e90536 0xdc451a49b787aa 0x1e8c3ee87d7137b 0x13ea4dbc18d136e)) (q (w 0x191c30d84fb8ab2 0x23f426384cd0e62 0x296e1ea889d09d6 0x80411b806912e9) (w 0x26dc52d87e294df 0x29242fa864714de 0x230c1a985d90bba 0x2ca417d897105ee)))) (q (q (q (w 0x21741df49b788aa 0x27d4179811305b2 0xbce1a98a2f0caa 0x296e49984110e41) (w 0x26de4db84550186 0x1faa490c1931241 0x17643d28a49040e 0x1f5417d82f706a6)) (q (w 0x1f92555c4550e46 0x24843d24ab58e3e 0x133452482f30fd6 0x1e92179c4550e46) (w 0x234c1a984e30326 0x1c8c55584cd05e6 0xbce22a89b70faa 0x25d413f80690471))) (q (q (w 0x288c10085df0a52 0x1ba2490c35f1276 0x1a411c82a916ee 0x288c16d86cb03fe) (w 0x1e9c44e835f1276 0x76c0ea81bd0fee 0xd4c32a894e83ff 0xfc1ea896903fe)) (q (w 0x27c20ffc1c506ca 0x1c82365c98d0ae6 0x1b2c1af889d9442 0x7543d189bd0fc6) (w 0x1f5c52487dd05e6 0x1c84535873e936f 0x20e426381ab034a 0x26dc1c9865512be))))) (q (q (q (q (w 0x6f4524820f03fe 0x7fe01f836505e6 0x20e60ea81bd1241 0x24863958a210f59) (w 0x13fc2748a170a59 0x23c490848507aa 0x13fe0ea81c50696 0x9fc2ce8b9f0a59)) (q (w 0xb6450e824f011e 0x6f427f82f50bbe 0x17d432a8a4903aa 0x28843d144ff9072) (w 0x20e427f895f8e42 0xbcc0ff85f50caa 0x1c920ffc03f06ca 0x7144b487a71442))) (q (q (w 0xd7c1a9803f0bce 0xd7c4af836510b6 0xbcc0ff885b06a6 0x28720ffc03f06ca) (w 0x38c52d44ff93c2 0x256a0ffc1ff0186 0x28d4065837b0302 0xb6c3f287f10d5e)) (q (w 0xd7c51188390d96 0x1fac3ea81db03aa 0x5cc3f5495b9492 0x256a4afca49099a) (w 0x1f544af872301c6 0x257e510872292b7 0x216c1a9835f0f4a 0x1b9c329828c92d3)))) (q (q (q (w 0x6443a087eb0f4a 0x138c53581730326 0x25a40718723099a 0x6f40ff87d512b6) (w 0x7fe1b2803f05e6 0xbec4b886150a0d 0x77444880f885e7 0x1a41e78a9a81f3)) (q (w 0x77435d80f900ea 0x1c920ffc36503fe 0x138c266872b1366 0x25a620887308dcf) (w 0x1c8a373c6530dce 0x38c0c086e7081e 0x11c50c81270186 0x27f442983e507f6))) (q (q (w 0x3e42fd843f03b6 0x12a452f85d90bca 0xd940ff86e10102 0x271c17f41ff807e) (w 0x7fc5cb803e86cb 0x30c49987e0881f 0x1fbc20785d905ee 0x71436887fa881f)) (q (w 0x103c01f85f90bce 0x1fbc3f081ff095a 0x1b9e1af894e881f 0x27024a7c6530bf5) (w 0x2c3c26580cf07d6 0x23f44cb84a7080e 0xf5438387f7090a 0x1c3424288d8936f)))))) (q (q (q (q (q (w 0x11744c748d987aa 0x129c2038a870d0e 0x236447e894503f6 0x253c4ac89b707d2) (w 0xfc0c683d5095a 0x16ba22ec40f03fe 0xa1c2ad825184a2 0x110c0fc8375151a)) (q (w 0xfb414d851b146a 0x1f5c2bd84eb0a32 0x253c4ac87e30fba 0x63422e84ad0f6a) (w 0x117620781ff007e 0xfa448f85cb0a31 0x1fac3f288d98af6 0x1ed44a789590fe2))) (q (q (w 0x103c22e87d5095a 0x2b3a207c1ff007e 0x11762848507004e 0x26de2ea85d905ee) (w 0xfc20781dd172e 0x7ec4a6440f83fe 0x1b438f49c787de 0x27860ff87108e3f)) (q (w 0x230c482827f0465 0x24164b882fb143a 0x93c047827f1639 0x177c16c82db143a) (w 0x2884379835f05ea 0x1bdc061890503aa 0x285e51e86550dfa 0x10bc50cc3e30841)))) (q (q (q (w 0x14ac13f8a571426 0x1b410188a307ea 0x1b345be88728407 0x1bcc1af881b0406) (w 0x179c5248a170822 0x28d438648738c4a 0xd7c42d8a49142f 0xdc40618a210de6)) (q (w 0xfcc2468b7e94b7 0x216c1f18aaf16fa 0x194c52489ef11d2 0x285c379835f1036) (w 0x1c1c1b88a5b0822 0x30c0dc43f390e6 0x174c42d861f10e7 0x1bf41a986550782))) (q (q (w 0x191c44743f387e6 0xfcc3898a178bca 0xfc20781ff13c2 0xb640ea824e87e7) (w 0xd244f0c2f505f6 0x1b040368baa950f 0x206c54382db054e 0x2ca44df872f05ea)) (q (w 0x1fea54dc0c3019a 0x28f42bb81ed12ee 0x1fbc32c82c10e7a 0xa1c0e2823692ef) (w 0x15441f68aab83da 0xdd4275857b0a32 0x80c0fe87fb06f2 0x1b444f89771022))))) (q (q (q (q (w 0x206c46a86c1005a 0x133426489bf0e5e 0x1fbc3d88a9b094a 0x634107862514b2) (w 0x227e1f9803f081e 0x147215ac2b50869 0x33c4e083ef03f6 0x139221ac4c90996)) (q (w 0x10d4271497788fe 0x2a6e0cb84eb12ee 0x8e419c828f0741 0x2bcc2ef841505ea) (w 0x2a6c3fd82010d86 0x290c54385f91022 0x1fbc40c872f0bca 0x63406180cd1652))) (q (q (w 0xfc207889f032e 0xfcc0cb810107e6 0x2a6e0c384e28d87 0x1ecc1a88b2f0e9a) (w 0x20621a8c0cd0e62 0x227c36187b10c9e 0x292410146c3807e 0x263c271489f8bce)) (q (w 0x24a43438acf92ee 0x216c363888f005a 0x1cc41af881b11aa 0x65c50b80c3019a) (w 0x63452c81970202 0x110c1f6842c963b 0x1e9c2bd89b30536 0x2e2c016889f0d0e)))) (q (q (q (w 0x292432a87ad0f4a 0xbec42d81db111e 0x63406180cd0ce2 0x174c2fa489f942e) (w 0x1ad2532c65514ca 0x1e9c40d88d50406 0x19c4532821f0e3a 0x2cbe50b84c7099a)) (q (w 0x15644388251050d 0x1ae430081f907da 0x15ec48f85511366 0x87c3d287ad09d6) (w 0x13245978a650ce2 0x129426384cd0996 0x1292128c18d113e 0x1ecc53284c706a2))) (q (q (w 0x1b0c50b8b1d04a2 0x94601f840f07e6 0x28e44b884190b79 0xd4644785f903ba) (w 0xfce2bf81f90a35 0x77417b85d906a1 0x15fe03f86ee86a3 0xd4406186650e21)) (q (w 0x235403686c086a3 0x26fc3978b871036 0x1b0e26687690f62 0x138c5c381950afd) (w 0x1c4436187690f62 0xfc20781ff06a2 0x10445be435184a2 0x15fe36687b70186))))))) (q (q (q (q (q (q (w 0x2ca451c87b70791 0x1b1c06f87308d87 0x1b360cb8b0514b2 0x19c438e88d50d69) (w 0x227e26384cd14ca 0x19c436a88d5002d 0x138c36ac18f032a 0x15fc36186cd113e)) (q (w 0x285c036807900fe 0x103c128835101f2 0x102201fc1ff007e 0x149a0ffc78d0f76) (w 0x25d41fc8201093a 0xe1c52843518bce 0x15fe01f879a881f 0x7140f6804d046d))) (q (q (w 0x1b444a281ff0d9b 0x1e443c6878f1212 0x248c1f581fc83ff 0x1e5c3c3848506e2) (w 0x179c51e8a490caa 0x63410788fd03fe 0x1e343c787990afe 0x121449141ff807e)) (q (w 0x290c51e87970f76 0x7fc3ce85e50c8e 0x1e3c3cc857f0f1a 0x26f43c341ff807e) (w 0x19543ce889f8f2e 0x17ec3da894f0f22 0x1e640ff84a914be 0x7fe01f86fb0afe)))) (q (q (q (w 0x2a6428281df0461 0x20d441b8a490baa 0x2be2118c4f30f2e 0x132c2648a4b0af2) (w 0x1e6420381730f76 0x1e34587848509e6 0x1e443e18a049247 0x29142bc89b092eb)) (q (w 0x172c4ba89b19496 0x1e7449183d11742 0x8c424285a7031a 0x227a491c78d0f32) (w 0x17ec4a787910caa 0x1e7449184a914be 0x1e6437d81ff111a 0x12820ffc03f0afe))) (q (q (w 0xd643c347bd8f7a 0x133430f86650e36 0x1b7244fc4c7093e 0x65c0ca87870496) (w 0x1294271873716b2 0x13ac3de889f1536 0x292451e85d30f22 0x3ec3cc87510ca6)) (q (w 0x26cc1f684349247 0x25d625384a109d6 0x1292502ca590f0d 0xfbc44f842d0d0e) (w 0x26cc4ba844307da 0x1e443e185d30536 0x281432a8a3d0bea 0x22343ce89230f2e))))) (q (q (q (q (w 0x1e642bf818d0f1e 0x1d9a491c03f03fe 0x169c41b86b1098e 0x10d425347678caa) (w 0x1a1c4c249758942 0x227c26f84a51487 0x7ec28c83ed12ea 0x2e842a884430b96)) (q (w 0x174c3b387970f86 0x195451e85f50f22 0x248c446879d140a 0x1e640c6857f03fe) (w 0x4d43b0403f807e 0x40424f836483ff 0x131c3108559032e 0x205c40a860506be))) (q (q (w 0x1224376436594b2 0x28cc272819f0aff 0xdbc3a481010186 0x131c4ec880f06ca) (w 0xd7c52c8817032e 0xc1c3d78589102a 0x1fb4107884f0e1e 0x65c271803f061e)) (q (w 0x213c38783070f5e 0xd9601f830f041e 0xbfa2c4c4c50ec1 0x30c3b3c2f9059a) (w 0x138a44fc1dd0cca 0x2ee444f4923832e 0x227e3878815032e 0x135c4bac59f0c89)))) (q (q (q (w 0x17642f084c50ec2 0x13145dd82f8898b 0x18842b6856b10ee 0x131c266872d06be) (w 0x178630281970eca 0x141c43b86130989 0x177c0fb88cd126a 0x2e3c1af82f90bb2)) (q (w 0x294630287650186 0xdbc3a485e109c5 0x65c40b889f06ce 0xd940ee881514b2) (w 0xc1c18787af0e1e 0xd96107803f109e 0x20322f0c3eb0811 0x21243cd489f87c2))) (q (q (w 0x1e1c52c879d0bca 0xd943cc803f062a 0x1814113861e95f3 0x131c57c879b0be2) (w 0x1e1c52c879d032e 0x213c37d8799062a 0x138c1b2820f007e 0x1bec18a8787032e)) (q (w 0x1e64107803f109e 0x8a41d0422786ca 0x2024355879712ee 0x191c302861f0672) (w 0x132c264879b0e36 0x65c3a884c7099a 0x1cdc114c4e30bca 0x89c1b4836f06da)))))) (q (q (q (q (q (w 0x1e1c52c81970f3a 0xd943cc86fb062a 0x83c0c6803f109e 0xfb42c288ee807f) (w 0x7744db888e844f 0x1616160880e86cb 0x2a6403a8069079d 0xf3e0ee86bb01f2)) (q (w 0x158e2b183dd0a19 0x2ed235dc0e30dcd 0xaac2e346e789ae 0x23a449d89e50b2a) (w 0x1902155c9db0eca 0xadc2ca82390502 0xc345a0834b1186 0x10b4049838e909f))) (q (q (w 0x4ac22f83d90d16 0x5840b184a109c2 0x213c373874906de 0x63406180c701a6) (w 0x2edc3b28b750726 0x203c3ef80810c0a 0x18145db84a50326 0xada049c72d0fda)) (q (w 0x25bc22e40c78712 0x109a069c1dd14f6 0x206c46a89e5134a 0xd92095c20f11d2) (w 0x12a42fd4163861e 0x5bc089885a86cb 0x253c524821f06a6 0xd4c4b1416f861e)))) (q (q (q (w 0x1f743f587ad07aa 0xc3c1b2816302de 0xfec03f89c888bf 0x134c1c184370362) (w 0x114c2b489f709da 0x27d442d8967029e 0xd4c1df83b70c3a 0xb0453284ad0ba6)) (q (w 0x28f44a78a49043e 0x1a942e341b1861e 0x10de2778ad287f7 0x30c0aa802303d5) (w 0x40425f82350366 0x106c24a86190502 0x171c2e088f309b6 0x1654355850115ee))) (q (q (w 0xd841a68809056e 0x6ce50684ad0bca 0xe0a11acb2b0b91 0x106e30e83b90ada) (w 0x13ac1ea82e10da1 0x12fe078890e85c3 0xfb428c44ed8e96 0x18661f88a568a33)) (q (w 0x1c42345c0470d81 0x2b1432246a58632 0xf7c28646d182fa 0x11f4586484f83be) (w 0xfc0db849f085a 0x243e45886c088fb 0xf7c49dc5d50a11 0x664518496383be))))) (q (q (q (w 0x1bbc0cc84e4934b 0xff40618a91156e 0x27de52c88189393 0x17862f0802f0601) (w 0x2be60db8b0f131d 0xb3c1ea85e1094e 0x178601f87cd11fa 0x6a4586c8fb0ddd)) (q (w 0x1a2a58ec60d0302 0x2c7405b89a101c2 0x1f8458ec0810952 0x238439787ef0bc2) (w 0x60447d4b2b807e 0x2bf409386ef1683 0x17843f084a90102 0x249c470872f1656))) (q (q (w 0xc643f7803f13ee 0x208c01f45e1902a 0x17843888927832e 0x2bf60ce85528bc3) (w 0x8ec11b82790419 0x4c41e688629657 0x6740bc80bd026a 0x1dcc0ef84ec9697)) (q (w 0x13b618081ed046e 0x13b25bec36f1059 0x20642f285f9021e 0x13b618c82cf14b2) (w 0xcf41ca897710e1 0x7e417f82e706d2 0x13244e482cf0602 0x27263e6803f0996)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1769950938648330244),(6,119860593524869),(8,119860593524871),(9,549711874266461908909560070291),(10,119860593524883),(11,657604719426961424),(28,7969822190145161560199),(30,113263121064073),(31,92915846938676),(37,59848285179034901876375687),(45,136904701436071),(56,6789194545579271790725),(65,2821343744180241810753128682455294829202047109),(71,1040433780048076967),(73,23386869886714225362406135554209528021294594457665),(80,4503205020737253030085446568378502),(84,7674552683927042113669),(89,69823878770930476825772167),(93,75564874335441879278215315),(94,12081062043),(99,77077913191360984840945823),(101,7583899680),(105,69218382739865098597605545),(108,163423802254450952530827460612),(121,10604445847),(123,85772108734599),(124,9335083926778918805640),(126,1134995627454963740),(149,2854839792378200216739321712282270042204479645),(157,4503234731298638596562915014361230),(158,37887460549781589250162963966414012573),(160,3726571099749135671325),(162,349852646556287192490701929761965796819079),(164,547232367410423296172934414472),(173,178283313818643190094904737796),(177,9445854487954010316969),(179,67405731727066671241920652),(183,633901773859769341778349727808),(185,7584055369),(189,302202813264740286061927487985065131221127),(194,35736208482312),(198,67),(216,633901773859769341778349719616),(217,1569466270613211524786156089925752181126892140900596842521),(218,21103644531929143125007023640412209156),(219,1842008535035191302),(220,1810452),(221,218259904036963),(223,734156016010969188),(232,454892702778163205),(233,10773348923201055662084),(236,1139536614974136489),(240,828761848849604741),(243,810742502202318980),(244,1026915284316102788),(245,1026919682631049348),(248,144297005627753958997277645950011090026500),(251,9445881522749001416894),(254,314470926044019317778378194950),(255,9150512914244033552539),(257,5152326320370259973581691314823300),(259,62127306448925),(260,8523726913),(261,103908211294240),(262,126455515504774),(264,34156213174255427399245861),(269,314473646348532946165974966316),(271,9335174030108285902912),(275,572014334193557566),(276,2843683963960962776006239359666961213429121049),(277,2751668241),(280,5132066193081819435963857236787252),(282,633898146602641133521082065072),(286,1806001728584532012),(289,8412562077158187901096),(290,1643872141999194156),(291,1121531560635859097),(292,4685981958660092977200),(293,77378373727300121617735825),(294,3837283095438514528281),(295,102266259734690),(296,8412544059460136288360),(305,125355601207437),(307,614073876751733410592780206144),(311,8523227183),(312,869278299422359576),(313,468430992672546863),(314,112163609419913),(315,30831298194869440427122694),(323,153825244228829027910474014717492913881124),(326,77378373727310567179542673),(328,14610330271413866733609),(330,1368114),(332,30225802118760915273826308),(333,57181517684813),(335,292766963879641105),(337,5841613759645180657457954581348376),(341,42540468506038861280334425156087947417),(344,31435871794176986043678761),(346,52292277418492987725455495),(347,1085469776657326242),(350,9445818463005818855569),(353,8892159398779313856648),(366,2150098843603384418182525842767876),(368,549495786166624309),(377,77682818994166703393636500),(382,56629211316271),(406,9298023808193998979227),(408,628940642424295230179183345806),(409,1144046262788087982),(410,5152356035464600899817050412916891),(416,32038784983802034472189980),(417,1031430430090764457),(418,1148557009912316094),(420,851279847053607069),(424,5152348606011160997626084792279174),(426,869298643609600157),(430,77078356138407532338520233),(433,9408947493956987871391),(434,1153058407294894233),(437,72845455238512379174199438),(441,15053052129185043595296),(443,8523309087),(446,311992928795602618697247981598),(448,1148524020670759074),(449,869299742987010207),(454,144291687863810573522758799523398054625284),(455,1842008532686258180),(460,69823350931504),(480,1153058410314866869),(482,9408979020804116619421),(483,626466878297995236099029745817),(484,887298196832829572),(485,896305396087570564),(486,14631461010),(487,76473450452694305189732505),(489,262470492037462823644113813510),(493,11953940561512800755716),(496,112163609419908),(497,125358017388676),(505,508963939410526255),(507,1153060606586691772),(508,113263121064070),(509,633898146676189370099817848902),(513,2150192931580727473439604645994505),(519,9408965514402811355295),(520,237588),(525,42540427933786269572692149901135708319),(526,8818579613908676976836),(534,15053020595190753755202),(536,923326993851793540),(538,2150192940648704259828386703286293),(539,1148554810352263397),(540,14831984713),(541,626472620068435589684861837465),(542,119860593524899),(543,616563055752257290242543091865),(544,1837537925454864445),(545,8523726939),(546,57181383442509),(554,9334881263145278742681),(558,1031448572904898709),(559,633901773859499119202563653696),(560,56631627472937),(567,4665469252651981267735742023606408),(571,71939277553794800009076881),(574,230049657534187800864040487221293740105734),(576,22541666254855),(588,35738289045529),(590,1144046262788145326),(601,77380587377136758250799261),(602,50033148035099),(605,95668787273862),(607,1134994527540666500),(610,42374213582129864299169622234565435549),(627,50582904119313),(630,623997043881472647434057818165),(632,15436906723),(637,1067410293070250052),(639,1121523315975905402),(640,9445881516149314232496),(645,76473007717346079250292900),(652,495453140528414799),(656,4169459613797343305769),(657,9335174030111373131952),(658,1040415),(661,130857387475110),(663,140204444623032),(676,32946918338680239438708780),(677,1040491),(680,572019282063188006),(681,55616823422432118175875205),(682,2292112853262102820887915124539396),(683,555359600310595064787418343187663544172548),(686,1639371844329504817),(687,1639370194458083372),(689,1085493418036633764),(697,1080994217999302828),(698,1135039063399170220),(699,77380550699847784177467564),(703,136349106446417),(706,1116998822339616880),(707,2951771820407480795156),(708,631424381553873308824724824221),(709,13503584176538181550126),(720,1080995317645164718),(721,1144045712428294318),(722,1144045712428351662),(725,16912711733),(734,636377351706831180215142916232),(752,77682782096166704976298049),(759,1153054011597381808),(769,1783494729926393914),(774,9187383865151929393300),(775,224307217989731),(780,76775645059171651203686577),(795,2865992888066742328871473610975229720875139217),(800,1153061708313116862),(801,138553767559237),(807,140204444229813),(808,5192923314532387405344066262769809),(815,1751936540138848260),(816,1153058407294771353),(817,14942159959822749024260),(818,4362280980),(819,4362510361),(820,1823994134176776196),(821,129757741858885),(822,129757741858908),(824,1139514621720789020),(826,626472621728732638758307274921),(827,3186971),(829,3350811),(833,1319612968828518444),(834,16845365358),(835,1842008533156143110),(836,1769972931565568044),(837,1135016517638963332),(838,1148555905367113890),(839,14942340130748496445506),(840,1819512527466643500),(841,1842030525603495980),(843,1427699359885410348),(844,614081131044552415654418989201),(845,3837386693623442481193),(847,2150183033198643116711202311913476),(849,981897982156013608),(850,1135044007711547416),(851,1148557008569901229),(852,1801509128435875898),(853,9408979023553700946079),(855,1026900988382969956),(856,5192923331761019234943369325477916),(857,900800198816596040),(858,864771401797632064),(860,9335115471767989117038),(861,5192923311811972161726481297088580),(864,138548264091780),(865,69217792390001096586739844),(866,1121531561642467481),(867,1143994578694602878),(868,1080983771162443888),(869,77078356174462170833584300),(870,828755242786267145),(871,810728206269186100),(872,42374213577184149730500987348122329238),(874,5131905246367536240609938089713689),(876,3984965149811403989012),(880,1121531560635736217),(881,3984965149812410720297),(883,1148554259388268703),(885,32038895677780574146494492),(895,9445818463005751771311),(896,3837377668281373466665),(901,68916889154720540321357977),(911,8523301086745326813319),(916,623990696688986379089479933980),(921,711649014467035166),(925,1148557009375502556),(926,8892199939422498898056),(930,5192923322692562900758818080989252),(937,237593),(939,262473816583466763324588728326),(940,68915560935102388437680265),(944,136354073264332),(947,846776246755033150),(953,4362485791),(958,292763115857453076),(965,77380587633869427754893516),(970,52506615454187398789449212973820444700),(976,69823878703367138647023751),(981,8523325499),(986,1148557009912266936),(987,8449437547607555735699),(989,1035937877538168884),(990,77380587633794652440379460),(991,633902378470167539337812926622),(992,127008962543780),(993,8855473082259450224692),(995,1144039663100477509),(997,136349240836228),(999,71636529450430094686429320),(1001,6493974569610130817105),(1005,631425891234966891266946007070),(1012,1148550411634647206),(1018,495453140528185385),(1024,138004548853956),(1026,77378373727307818400473245),(1028,1139514621251829917),(1030,9298240002969432588484),(1037,6936804533563372576901),(1038,4026966041),(1039,869294245831483545),(1040,6912811049),(1041,3557031961),(1042,1220700),(1043,7047444454062500708488),(1044,130857387319462),(1045,1040446),(1046,507957),(1047,1062970470419120180),(1048,1085473625552068770),(1049,101709120864280),(1050,1067452075250319412),(1051,9335174030110769250488),(1052,42041825411449214021550671344788807833),(1053,65289115531152180200521864),(1054,1148557007965921468),(1055,1153061709319733436),(1056,141304358969408),(1057,141303955308608),(1058,1148557007965921461),(1059,101716973527080),(1060,1148557009912512728),(1061,131405062922374),(1062,17248010304),(1063,1062975419631083653),(1064,1153061709319864508),(1065,8412688188944011034756),(1066,534845713425740300353582661660),(1067,869283249036443676),(1068,57429843203460139597349006),(1069,1112492474403037332),(1070,869296994543542434),(1071,977380085454143540),(1072,140754603155640),(1073,9224493560170953719986),(1074,67101249760377172994998414),(1075,1135000025098764425),(1076,3557064724),(1077,1139548157295566941),(1078,9445872508951536042172),(1079,8449455563656138211497),(1080,262470492037476332793191841836),(1081,1810581),(1082,633883637795511625312764182688),(1083,631406246227570903356657623197),(1084,9445872513898734166197),(1085,1153060609606778941),(1086,846777897163571333),(1087,9445872513898734067869),(1088,77380587498732848208527522),(1089,6198831172421740118044),(1090,72543519098169630454317192),(1091,633901771793477300343650123924),(1092,9445872508949925167261),(1093,140754603155672),(1094,140204713124024),(1095,1153058410314768553),(1096,101166412488840),(1097,8523571262),(1098,1153060609606516829),(1099,140754200355032),(1100,1148554808674230456),(1101,8523224521153614774407),(1102,109961632350273),(1103,76171182104325591764893828),(1104,7121271971001933283464),(1105,8523301086745796616327),(1106,77380587377133459179020441),(1107,454896551270359060),(1108,67102393467516392284758158),(1109,1318992),(1110,77380550699847784177729740),(1111,5192923325110599020957758645354656),(1112,65288783422205409042309253),(1113,4362387487),(1114,76774132205442189797539982),(1115,86871619674145),(1116,55616823417928518548480145),(1117,9445881522749001547998),(1118,633901773084911518939671339176),(1119,633898145016036472503902929055),(1120,76171182140342292813521032),(1121,1139514621721690274),(1122,69822344118303),(1123,633902378211913112409670434975),(1124,77380144857966263435600069),(1125,1139536614974398660),(1126,1139536614974398628),(1127,56629010014249),(1128,1139516821281816738),(1129,1112492474403037348),(1130,846777897163399315),(1131,8523137055),(1132,572019282063188041),(1133,4169419059958408093734),(1134,69823350874150),(1135,6174449693),(1136,434205),(1137,3726683695789549985833),(1138,9445602264932789231649),(1139,1040450824827363480),(1140,1153060607526084765),(1141,869296994543485073),(1142,101716705206406),(1143,4685968447862754295870),(1144,434214),(1145,9445881522749001547966),(1146,4169292959168036388872),(1147,6778593309),(1148,626470505075494616231021109393),(1149,7583563793),(1150,6778749001),(1151,98966515687445),(1152,1787965337157812228),(1153,98966515908628),(1154,5132066193685692036443966587289748),(1155,67102393593621030745907350),(1156,1026930678283411508),(1157,9445872477612233072813),(1158,1613916),(1159,5111702065834015653545581921583238),(1160,508946894765236232),(1161,3557064729),(1162,62870636662092569238446216),(1163,125909248548901),(1164,1783483730447679532),(1165,14610298737421724516418),(1166,58337681405931764137058449),(1167,69827176570983),(1168,131954281513072),(1169,6174547993),(1170,1157562008733728868),(1171,761166618121740313),(1172,141303955308656),(1173,8707894651365222842565),(1174,1564710),(1175,4624934140076169162931527503552660),(1176,1121523316177813670),(1177,6778593300),(1178,1139536614974136484),(1179,125909249327124),(1180,105563585519641),(1181,135805055565988),(1182,98966515908633),(1183,869298644079460514),(1184,16912711829),(1185,1026930679088676884),(1186,56631627423782),(1187,314470321470415540720478142508),(1188,5192923330552536308345291025121442),(1189,468430990793400358),(1190,468430990793490470),(1191,1139547611097399480),(1192,633901773896662832675353378978),(1193,1026919675986346004),(1194,65289410679057909577621637),(1195,69826370846771),(1196,136904701575352),(1197,344407132535395854140784489207114683850852),(1198,77378373754333815083688096),(1199,125354795368513),(1200,508963937397014536),(1201,1112515015532159109),(1202,75564874335441879278280861),(1203,9445872513900143747260),(1204,139648446742548),(1205,1108012517093875847),(1206,9445881518900173889726),(1207,1022420481855627428),(1208,1022418282630906004),(1209,76774168810669170980536358),(1210,77078245480477032680243375),(1211,7583948832),(1212,10604437637),(1213,633901773785977887723682726069),(1214,9408924972108614082722),(1215,1085493419445952713),(1216,539803519761609985081052635269),(1217,5192928282312693481384988527288465),(1218,15053052129185043718210),(1219,344405636788797412577180640848649682845841),(1220,76473745654667422102782136),(1221,1116998822339616784),(1222,1148557009912176828),(1223,1837526928325197890),(1224,1116998822943662096),(1225,8449626709239144939652),(1226,1117018059497611305),(1227,745540),(1228,745504),(1229,549494684507324453),(1230,633901773896658352168154661036),(1231,725166955476254736),(1232,8412688185645274931336),(1233,8523726879),(1234,62128581517329),(1235,981897982156210240),(1236,314470926043960770983222427692),(1237,3355779079),(1238,1144034165945630846),(1239,62871559003799854209179781),(1240,75264155698204794329825360),(1241,572019281996062790),(1242,477902286077402023408285507729),(1243,9113723006690698633380),(1244,7583932448),(1245,614076294861681134167680811156),(1246,69826572509249),(1247,106115557138460),(1248,2150158270771006118223683948429316),(1249,77380587633858430155210914),(1250,77380587498732848476881044),(1251,57181517365255),(1252,23020702686577287327587769432134510232330002047041),(1253,75263048690883548272599190),(1254,108312969494662),(1255,633901773785923822537653264552),(1256,22542136057863),(1257,1026940575633997924),(1258,76473265944715673285705885),(1259,477901681466873220910678270105),(1260,1148557009375428796),(1261,1148557009375109293),(1262,1139547059999326365),(1263,981897982156251301),(1264,56826302738953897734586516),(1265,797227850733527078),(1266,1117025213370474697),(1267,9445872508951535780027),(1268,981897982156111924),(1269,4169450606598088564777),(1270,1148554810352263390),(1271,9335174030109158318237),(1272,1148557009912430780),(1273,77078245480477032680317118),(1274,103366442524835),(1275,17047715905),(1276,4624854909797813294788254985568404),(1277,846779546430898324),(1278,8412688185645274824836),(1279,9076838540037124849798),(1280,972891882211819653),(1281,58035117751989548841205824),(1282,105565196902452),(1283,633902378359608698477062373582),(1284,5132068672287477190466749028606100),(1285,77380661420849022000029855),(1286,140204444623064),(1287,68915708509049479213768845),(1288,9224480046622755741874),(1289,1144046262788169902),(1290,35736208482318),(1291,1148557009911980201),(1292,68916446482413364322566276),(1293,7416419876731041751079),(1294,136905171460322),(1295,1148554810150936802),(1296,532509),(1297,6936791021115223023769),(1298,65289410679069454651039877),(1299,9224480046622554079378),(1300,9445872513900143747292),(1301,9445818459157528420528),(1302,9408979019154983493822),(1303,9335174032858675683512),(1304,62128581246993),(1305,631425893006340754539971584148),(1306,69826572509246),(1307,1810464),(1308,8449491592453157101716),(1309,138553096519884),(1310,140754200355000),(1311,5369241631),(1312,129757876101284),(1313,279806488733494490923429699590),(1314,129757876101316),(1315,415998331756530938785947517062),(1316,1139547611433148600),(1317,136905171460325),(1318,1153058407227785368),(1319,1035947774888738918),(1320,347130056125328556043123218385139064307733),(1321,1946361876),(1322,8744783630414584029382),(1323,1144046262788145329),(1324,1040449),(1325,42041886142305917705258176469560131605),(1326,136904701681775),(1327,1121523314298650777),(1328,6174547997),(1329,9187591057124946780308),(1330,9335174018563480944821),(1331,77380661294709194334920854),(1332,7583555601),(1333,6174269469),(1334,1148544913740783817),(1335,4990044759108149104592609449640089),(1336,9445881521099398504670),(1337,72844237712862870622011528),(1338,9408979018054733668509),(1339,1148557007965921437),(1340,495231632537542992135985823772),(1341,8449478083853298245780),(1342,1148557009375518910),(1343,9445881516149314142367),(1344,9445872513899807908013),(1345,1148554810352263352),(1346,631425893006340754539904475289),(1347,55617266207346879662104724),(1348,1148550411634393254),(1349,9187325324955051303060),(1350,314468809833471633322033012780),(1351,9187347846801680384148),(1352,55616823417926319323906193),(1353,633901773896568260373860524053),(1354,4362469407),(1355,633901773564436797811642835076),(1356,1139543212245663908),(1357,6174269465),(1358,887308094182588581),(1359,8707894651363075195048),(1360,76473745654667421699965096),(1361,1153054009718079599),(1362,9150292209824074612868),(1363,16845127730),(1364,6912647209),(1365,137700584877318508524517469793920473009947284116717607),(1366,69825901109289),(1367,981897982155882520),(1368,8188084277),(1369,4026966036),(1370,564556274737573840324605558884),(1371,138551888052305),(1372,8523358261),(1373,12684009497),(1374,1153058410314670233),(1375,138550545940501),(1376,74960189938586197033123985),(1377,9445872506202622533789),(1378,131957436235919),(1379,184665178586120209),(1380,1139536614974202029),(1381,5192774760216294470220711923540121),(1382,1139543210634780829),(1383,1837530777488212000),(1384,623994323798635236740813848712),(1385,1148554810352263394),(1386,7121271967703196901512),(1387,1810629),(1388,77378373754336014710841497),(1389,1080994217999302797),(1390,5192923328738667914020240177209492),(1391,74960189979122442171498644),(1392,62870599741582824055120008),(1393,129757876101189),(1394,112163609419941),(1395,311315),(1396,9076838540037729075375),(1397,103907406004260),(1398,77380587633869977577595037),(1399,7564052382712339865754),(1400,1153060609606909972),(1401,1148544911861473446),(1402,9408965504507206557855),(1403,9408979025203304448222),(1404,2150192937625467260991539662462982),(1405,262470492037476333893240397830),(1406,55616823417928518548504709),(1407,508967238012313648),(1408,745492),(1409,136905774579814),(1410,2147721241),(1411,9445872508952139899081),(1412,262470492037476332790507159556),(1413,9335047910074916995096),(1414,138548129701920),(1415,57179906842692),(1416,1564725),(1417,9445872506201078988956),(1418,454892702778335252),(1419,55528894308372),(1420,6825750206022827573268),(1421,60754758119759446761586712),(1422,5111783783175973136557760243228785),(1423,828759099802173573),(1424,8744747577974843482260),(1425,9445800424966601416864),(1426,633902376256405123706484179104),(1427,1062975421309092040),(1428,101167217795220),(1429,8486331029157569429638),(1430,32071438946930506450836585654959448219),(1431,42041886251250686972304565190213214272),(1432,1112492474403037317),(1433,7969822190145161552008),(1434,4645149700917404220868956718833800),(1435,5192928283521803781958850932129951),(1436,486445941273698340),(1437,9445881521099197178046),(1438,9408699767386824523935),(1439,8707894651362471149736),(1440,10805452817),(1441,810734804546076693),(1442,59243416400319521383055493),(1443,14905446628856040955950),(1444,4219246329085289787507094672441476),(1445,340323743828110931053840872619521747394710),(1446,9445872513899338105005),(1447,126457663250583),(1448,7121294490099581730973),(1449,468429893160902701),(1450,9445881514501053210783),(1451,1080962876816883733),(1452,98966516727829),(1453,1026919681288339477),(1454,11207688242),(1455,125354795368501),(1456,1040457421158785193),(1457,5940558740992907526172),(1458,684616416888258584),(1459,7584055313),(1460,77380661420849021262028934),(1461,77380661434359819338760350),(1462,76472712479359561232523328),(1463,864770300876161056),(1464,7084274890166405832768),(1465,633901773896662843122056077474),(1466,633902378470253114877558464674),(1467,7583834129),(1468,344402313252265481938918461655029602459784),(1469,8744680039376146169992),(1470,4362510367),(1472,454899300049502253),(1473,139648446742621),(1474,299480554369947504708615573859592205213844),(1475,69218124444911820720062600),(1476,55616823422433217687486599),(1478,7121303497298836471967),(1479,136349912072213),(1480,936859236700323909),(1481,1144000077460652053),(1484,711654513232298005),(1485,16644276244),(1486,6936804533563976687785),(1488,75264081690514185203359796),(1489,8892235968219517862033),(1490,1116980129031184516),(1492,6174547999),(1495,16644276289),(1499,9445872513900613115997),(1502,1116971880008917041)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x209454884e70ddd 0x24a2273c4851392 0x82652585790412 0x18cc31886351695) (w 0x196c2d382088c63 0xe4c16f8a4b0c62 0x178427688e10e5e 0xfc5be874b102a)) (q (w 0x296427389288413 0x2df43a582090ff6 0x20542f084ed0632 0x17944fb4209807e) (w 0x8243f086e109cf 0x199c3884209902a 0x55a104c03f0412 0x5ea276cb8502da))) (q (q (w 0x2b420bdc2b3075e 0x2407545e189de 0x56205bc0b701ea 0x3ae15983af165a) (w 0x3d60ef85e11655 0x12a404088e110a9 0x178610487b0875f 0x258420380310ead)) (q (w 0xff432187ef161e 0x3d43604631890a 0x3d607880ef10ce 0x28d42bc8a4b0ff5) (w 0x3d43a5837b1346 0x190e408803f0c62 0x1d2c42ac37b1469 0x2c744ac80f50ff6)))) (q (q (q (w 0x1cbc32187e10952 0x63418a803f11c2 0x20542f086591022 0x3d6104884d0e22) (w 0x9bc2af86010489 0x2bfc2d6862904a6 0x292c0b985790996 0x1fec242863109e6)) (q (w 0x94e0c6824591b2 0x272c137c1ab0b55 0x1c4407a82530fc2 0x82401f884d1022) (w 0x20542f08659062a 0x157e0ca8a3081eb 0x1bbc18082bf1435 0x40412281950fc2))) (q (q (w 0x1f344268811059e 0xc5432c80f501a2 0x2054104803f0bc2 0x8261c4890681eb) (w 0x6ac122c8e10e59 0x12b444587128bc3 0x190e52c87b08c63 0x1c4418c84e70be9)) (q (w 0x249c3d8881501ea 0x2d44402488b8f62 0x249e1aa8b24920f 0x27260d58355077d) (w 0xef2493c1ab124d 0xe164938385054e 0xce44118181077d 0x249e16780d105ce))))) (q (q (q (q (w 0x8e24fbca3d0ff5 0xef4140828907f6 0x238439781ab1392 0xb0451e87fb07d2) (w 0x19843f082531022 0xc5407a803f0e22 0x94e3b488151116 0x1cbc377824b0e95)) (q (w 0x4042668195030e 0x94c0688769094a 0x222c18a80f5007e 0x6ac1c24253902a) (w 0x94c4308818870b 0x205407a888b062a 0xfbc1f68b0881eb 0x2e94458824484a7))) (q (q (w 0x20ec026896087db 0x1d221fdc1a507da 0x195c40783fb0a4a 0xf543878a590f5e) (w 0x2b7c0348aa490c3 0x6744588ba5024e 0x23845be872d0e92 0x12ac430884d1117)) (q (w 0x1f7c38780f5007e 0x15b411789d690c3 0xf4428285090c2a 0x6941f683fb1076) (w 0x8be32b880f0eca 0xfac1fdc02f0815 0xdec182817303fa 0x1fe4277822f0e92)))) (q (q (q (w 0x195c407848511b2 0x83c2558a590f5e 0xb3c3ef870f0f92 0xfc07a88610fda) (w 0x2134255888a845f 0x8be387803f045e 0x122437682bf0d31 0x13b426384df08f2)) (q (w 0x1d945d280ef01c2 0x172c555440b8356 0x224c18285810b06 0xdec4d183770c56) (w 0x1cb41ac840b0e92 0x2043e480f511c2 0xa1a276c03f059e 0x18041f98691039e))) (q (q (w 0x132c26485d10d1e 0x13ac16784a50a32 0x1e843fc81cf8af6 0xb7c2a980db0f96) (w 0x13b427987c9007e 0x1cb40d58adf0186 0x195c40784ed11c2 0x3d401f8a590f5e)) (q (w 0xfce52c87ae850f 0xf2c1d580bb10b9 0x20a42958239008e 0x15e40f687f90bfa) (w 0x268c1828a350c56 0x1d244bc82cf06f6 0x195c1ac880f0816 0x1d94470872d07e6)))))) (q (q (q (q (q (w 0x27945c840bb8102 0x13b626384cf0942 0xba414c801b094d 0x2b7c2a98aa48037) (w 0x23407545198356 0x11cc26c8433099e 0xeac0bd8b2d10b2 0xd6459a82b3057e)) (q (w 0x1292046c1ab0aa6 0x2343a4837b03fa 0x146456f802d0186 0x1d943e4820f0356) (w 0x23632b880f0c4a 0x1fb405d83f3048a 0x20407a803f050e 0xe5451b815c8177))) (q (q (w 0x71401182e50672 0xbfc18081ed046e 0x1d245d2819d01c2 0x238439682cf0ee6) (w 0x2caa075c081007e 0xe7a0bdc50909de 0x1a4a143c199054a 0x129419d844105fa)) (q (w 0xb3c2e88b8105ce 0x1e843fc84eb007e 0x154c06180db0f96 0x13cc07582df15be) (w 0x2ec42688e10e5a 0x1dcc3a4439f807e 0x1cb41cf819d07e7 0x213401f82cf11c2)))) (q (q (q (w 0x132c34f439f8176 0x6c25384a50006 0x4b433b868088e7 0xcf419d81d30992) (w 0xba42528003016a 0x2384167801b05ce 0x1f24107815f0c57 0x1f2c01680c307fa)) (q (w 0x1cb42a98adf01b6 0x2134075803f11c2 0x1d240ce80bb073e 0x238439682cf0ee6) (w 0x8bc01f80bb109a 0x296441940bb8e1e 0xc02075c20f0176 0x11f2117c3eb07f6))) (q (q (w 0x8bc26f84cb0992 0xe7e01f8485059e 0x161c17f43fb8f92 0x12141fd847d859e) (w 0x3ac40b8649101e 0x83c41980f50fbe 0x1282075c03f0176 0xfee4c7842d07b2)) (q (w 0x15ac23280830935 0x213c21384230c26 0x1d940888ba507be 0x205a041c19d0102) (w 0x126e324846594b2 0x2ec41980f5101e 0x2de40ff4553841e 0x67404087650c6e))))) (q (q (q (q (w 0x13a429441ff93ba 0x1aa423185d10af2 0xfee167898507f6 0xe5c17284f90b5d) (w 0x265c2c584e3072a 0x17a41fd842b0992 0x7ec01a80330ff2 0x1a4c48c86bf1202)) (q (w 0x2e040f68689047a 0x32416787c90602 0xda4312803f01ae 0x169c32e82ff06da) (w 0x1c3c16783130aa6 0xfc10780bb1066 0x16dc2418556806b 0xcf414e82e504ae))) (q (q (w 0x3240db89011232 0x7fc050423d81ae 0x14a41f886330b36 0x1fe42f484ef0a5a) (w 0x7b411e802d03f6 0x6741fe87c90602 0x203c1b6836906ce 0xdc440b86490106)) (q (w 0xd43f680c3105a 0x1cb416787730e92 0xfc107883311c2 0x3d438780bb01d6) (w 0x20cc24d80f4805b 0xfa01ac20f0176 0xe541b940a1905a 0x13245c082e70d26)))) (q (q (q (w 0x2841b4836d094a 0xb3c10788330f92 0xd4407802d007e 0x2c041b940358176) (w 0x28619e83950d26 0x419e868303a5 0xdb431582e705d2 0xb401a882d06d2)) (q (w 0xb3c07583fd0ee6 0xfc10780bb1066 0xde434b402d8f92 0x244c3d58255067e) (w 0x199c426881d1056 0xfc016803591c2 0x2ee0fd8300805b 0x14c2075c59913b9))) (q (q (w 0x2ae440b41d387f2 0x101a11ec03f03ff 0x2be4018c40d0062 0x20242688adc84af) (w 0x29f40fb859b0dce 0x2ec3fc85e91676 0x30c06480d70cd2 0xb3c30287650f92)) (q (w 0x129c220899a867b 0xcf425282e705d2 0x6745c086910d26 0xd9c1b4836d0e92) (w 0x238417f87730e5a 0xfc11e8625059e 0x8f6279802d01ea 0x1bb44078a690e91))))))) (q (q (q (q (q (q (w 0xd6415f82c11596 0x238439681ab114a 0x1ebc419833d8eca 0xfc107823d067f) (w 0x8f6387802d01ea 0x1b9a1b9c4d116f1 0x29c42c68397960e 0xe2c47943fb8c0a)) (q (w 0x1cb2206c5e90b36 0x1e84552442b899e 0x1f2a241cadf15fa 0x46406d80e10166) (w 0xd1c1c188748167 0x4660d28acb06ae 0x22941ac82a71101 0x175c2cf8588868f))) (q (q (w 0x20241c5863f0c82 0x1d9430d861f0ad6 0xf7c0bd44f98c0a 0x77c03a88b10956) (w 0x14c62b6885082f7 0x299c1048809049e 0x202415b86fe8aa7 0xadc2f74557869a)) (q (w 0xade2b0855713ce 0x13e430d856b0dcd 0x258c31f44f98c0a 0xbfc1cf83670fbe) (w 0xadc5d2880f094a 0x133c37387610aa6 0x181427c84c709a2 0x1d240ce8a59102e)))) (q (q (q (w 0xb3c47087730e5a 0x1d943e480f5007e 0x8f43f6870f005a 0xfc107870f067e) (w 0x186a11ec02d01ea 0xcfe2b583dd1002 0x155e01f86670479 0xeea2c3c2550dd5)) (q (w 0x6040ca83671316 0x1cb41ac810105fe 0x155c3d782cf0822 0xfc016823d01a2) (w 0x17fc1e9402d81ea 0x162607886c6847b 0x2044aa89cb1666 0x162e0ce83190952))) (q (q (w 0x12140b9849f04ad 0x634061860d0f46 0x1c7432987ad16e2 0xfc55c86fd11c2) (w 0x95e01680f50caa 0x23640ef87c10f4d 0x38430687a31286 0x3bc07886b48b3f)) (q (w 0x19ec09781648bdf 0x7f44c780050066 0xdec1bb8581060a 0x1e9a002c4c91346) (w 0x250c24288d91362 0x1ce42f789cb0f46 0x129c1e8859f000a 0x1c745b88257094a))))) (q (q (q (q (w 0x238441986fd0f5a 0x194c32a820f1572 0xb3c0c680f5005a 0x6341cf4033807e) (w 0x1d342c587e31252 0x1cc438982cf0ee6 0x191c01f884311c2 0x596019802d01ea)) (q (w 0x11f20fec48508f9 0x162c3f1848502ca 0x23843b987310e9a 0xcc42189290e26) (w 0x3d4323803f059e 0xfc3338033805a 0x7141e887c082cb 0x1e9c48984a71286))) (q (q (w 0x95e06883fd11b2 0x129c00c802f0719 0xc04081881d1226 0x20ac0ca837506f2) (w 0x1eb412b82cf0202 0xcc0688165109a 0xfc10786550ca6 0x1d5a00cc0f5005a)) (q (w 0x28f2018c3d50062 0x19843eb40338632 0x17f43de41658e0e 0x95e27583d505c2) (w 0x2af2170c4ad0be5 0x35439843058bca 0x1c4c01987fc86ef 0xb8418c888c8067)))) (q (q (q (w 0x166457b438d87fa 0x202430f8b0b09ae 0xca1cfc6f5081a 0x6452c8b03071a) (w 0x1bca1c6c0f5005a 0x17d418c86f7073e 0xcc302838d02ca 0x29643b988e11606)) (q (w 0xb3c07a802d0032 0x5cc409438d807e 0x174c30f8967098e 0x1f8c12b87f10bea) (w 0xe3438983190cc2 0xfc07a802d0032 0x13444d6439f94b2 0x1dac51482b7099e))) (q (q (w 0x2cac03a83e088fb 0xb940e2893b119a 0x95c3f8839f0672 0x67428780c31712) (w 0x1dcc3a688e10e62 0x1f8c2fa85d5059e 0xe3438983190cc2 0x3d4016801914b2)) (q (w 0x245c1744075807e 0x1d412b87f1094e 0x19843f185f50baa 0x296416787130632) (w 0xfc07a802d0032 0xc143184075871a 0xb452c83fd00ea 0x135c463439f8032)))))) (q (q (q (q (q (w 0x187458585690b3f 0x181450588090c3e 0x67c05245ff8dee 0x2bdc3698ac500fe) (w 0x97c13584d7134a 0x187436584c71616 0x17fc38686050c3e 0x4c451346318bca)) (q (w 0x12242d640bd817a 0x2f40aa819f0da6 0x2c2c30d855908ae 0x135426b8579155e) (w 0x20241c5834511e6 0x1bdc30284f10c62 0x18de2f285ff0e1a 0x1874585856d0b3d))) (q (q (w 0x1bdc30288090c3e 0x2abc585833e8b3f 0xe2c1a284d509ae 0x23ca2cfc5e50b3e) (w 0x2dc1c581750516 0x18dc404814d028e 0x1bcc37a859f0c62 0xe7c18286f70e06)) (q (w 0xe3428780750bca 0x3d416f88e10ee6 0xfc1678019005a 0x1faa03ac03f0cce) (w 0x1d04160837b146a 0x1e943918119114a 0x8f425040f58eba 0x6dc28b898f0ba2)))) (q (q (q (w 0xdec0fd88ef044e 0x3241f482cf118a 0x1ce45768746828f 0x5d62688b6c829b) (w 0x4643d68837056e 0x6f454c8762860b 0x20dc1a387ac837b 0x5340a384a5098e)) (q (w 0x6f42e9818d060a 0x3d42fa85d511b2 0x20cc01f88e104ae 0xbaa0a6c019041e) (w 0x1c5419c81c5028e 0x1cac08c89671532 0x23640de814d0e3a 0x3d42fa85d30baa))) (q (q (w 0x63400c88e104ae 0xfc167820f1066 0x1bc40c484e0828f 0x204c15f84c7090a) (w 0x1cc423e88a5068e 0x1dac08c874d11c2 0x17d42e985e50f66 0x1d741c287a4829b)) (q (w 0x53412b8b5f0fe2 0x20cc01f8019028e 0x29a43fb4147841e 0x229415f82c10dd2) (w 0x4643a188e10e4a 0xfc0a387a70ebe 0x641078833147a 0x1c4c46c870c828f))))) (q (q (q (q (w 0x1c1c2568899129e 0x28f41fe81470dfa 0x51e00c820f1066 0x29e41c288550fc5) (w 0x46439f88e10e42 0x5361b287a30eb6 0x1bd40d083830771 0x259c386857b1346)) (q (w 0x1bca175c6f706b2 0x764175830591c2 0xfa1c6c5d50ba6 0x1b458d4305860a) (w 0x53c2d180c10842 0x171c07982890286 0x123440283b7077e 0x1bd2060c6f70582))) (q (q (w 0x15ec15989a3100a 0xf44060870d0ae6 0x131c58584d10942 0xc141ac861f0c3a) (w 0x174c2eb85d9071a 0x1c0c44685f50e26 0x5940a686f70dfa 0x20cc51e803f028e)) (q (w 0x244a079c019041e 0x34418081030d9a 0x22343984143859e 0x20145c683b8828f) (w 0x251c342414f8342 0x244c19c82550c3e 0x131c26484cb103a 0x34417f84a506ea)))) (q (q (q (w 0x2aec30f4305859e 0xe3606884a5098e 0x17f427f439f8c0a 0xe343d3847d8bb6) (w 0xc541cf87b3060a 0x64079818d0286 0xd9437c40f3807e 0x72c0da44ff8eea)) (q (w 0x174c5a682ea836b 0x72e1ac87050bea 0x13fc175c1f50601 0x259a27fc0f3059e) (w 0x1ddc52483590ba6 0x137a28bc77f0e32 0x100c1104631893e 0x2ec1ba81b505d2))) (q (q (w 0x145c0fa88cf15ce 0xb3c46c88e104ae 0x9ec440440387d2 0x100c27f45178772) (w 0x1de2201c18d01e6 0x161c17444ff947a 0x13341ba837905ce 0x161e16784a505fe)) (q (w 0x12b438385e70bed 0xee40da8aea8cbb 0xdd41bd81f310ae 0x197417f830106ce) (w 0x13fc2c380d50192 0xb3c0c680f307fa 0x297c39244ff8806 0x28f4383465d8e42)))))))) (q (q (q (q (q (q (q (w 0x215c259865c8cf7 0xbfc266836706f6 0xbfa259c2cf094a 0x6ac1dc868186ce) (w 0x12cc06a865d06b2 0xb3c20184ff0cf6 0xf442ed85088807 0x129c30f8705038a)) (q (w 0x1bcc1ac8b1905d2 0xb3c25284c7099a 0x1b8a259c403062e 0x131c24f86230ab2) (w 0x130c4738aae89ff 0x55c30f8acd1292 0x130e1ac86f715ba 0x14b232ecb0b1101))) (q (q (w 0x130c2748b0b07e2 0x1972341c4f309fa 0x292c498827f11ce 0xb9412c86830e0a) (w 0x6840da89190776 0x7b40f986f51202 0xd9c1ba837b06f2 0x2d641ac82ff0602)) (q (w 0x12cc06180d70192 0xb7c0c687030be6 0x179c37b8833059e 0x6d620183170e0e) (w 0x1c1c1fe85e705c1 0x6d60da8403062e 0x54a259c2950a51 0x15b40f380bd0046)))) (q (q (q (w 0x133c28285090c22 0x20cc55481b48cbb 0x12a42f941b58806 0x1e52341c5e70807) (w 0xbfc32f83750d2a 0x35c06a82cf1356 0x1a3e1ea81cd0192 0x1a0c3d180f30ede)) (q (w 0x10c1fc46958f4e 0x24c439c846d116a 0xbfc0f6836706f6 0xcc2021c6250602) (w 0xcc62ce847108ea 0xa2414588b51261 0x10a34bc49d050a 0x292c2f981110236))) (q (q (w 0x179c16786950f4a 0x161c51e87a70d06 0xbac3b740438f4e 0x63437e8043059e) (w 0x247a021c0f3036a 0x2c3c01841b58b9a 0x18f2018c3d5090a 0x179438385990d02)) (q (w 0x2d641ac883d1616 0x1a56167860505be 0x1a7e27581cd09f9 0x167c353838116d5) (w 0x133c2f286f70e0a 0x1aa63818359107a 0x21442ac869f0d29 0xb7c5ac86a906b2))))) (q (q (q (q (w 0x1a541fe82e08d2b 0x1bca34ac5e50df2 0x129447084c714ee 0x3cc38986950d7f) (w 0xc5c2fa46958086 0x1b8e1b287e28d9b 0x23441c0859b0c79 0xd5c1ac87250e2e)) (q (w 0x2aa43c246eb8c0a 0x1bfe36685e51606 0x1a7a36cc5590db1 0x1bfc34a47158ab2) (w 0x100a34ac04301e6 0x2c4431e46ff8bca 0x233a3cac6050eaf 0x1e9c31f87a186ce))) (q (q (w 0x18143ca859908e2 0x5d4079876f0bca 0x7da3cac0d50e3a 0x1eae302863d08e2) (w 0x1e5630287950c3d 0x1d5e302859b0ead 0x244428f82170b61 0x1eb430d84850ab2)) (q (w 0x1eac2bc859502ea 0x2c441f486050c7a 0x1e5440487570f4e 0x35438e86ff0f46) (w 0x17943aa80f30ede 0x18fc19785e2842f 0x269c12784b70972 0x21444c6861f0ada)))) (q (q (q (w 0x147e2f286050eaa 0x181431fc1b90c3d 0x1d5e19c8ab28dff 0x1ecc10b87958dfe) (w 0x10e02186950dfa 0x2a3c10bc85f0bf5 0xd4c10b4695862e 0x1b4c0c08a308f7b)) (q (w 0x268c37a828d0836 0x259c263870d0af6 0xf042e989cf10f2 0x1bec18583530cf6) (w 0x1cfa138c6f704e2 0x273c10b467b9346 0x20061b287d6842f 0x15ec089841b0cf5))) (q (q (w 0xd943ad87dd0bf6 0xc5c10b89671002 0x1a5437185e70ba6 0x1ef436685d9062e) (w 0x10c0798271062e 0x216c2568a2e842f 0x9c637d830b06a6 0x1e3c48484eb0561)) (q (w 0x1e5a158c3fd0eda 0x1e3a33dc79111b2 0x236441a469591fa 0x1e44263869509e6) (w 0x216c30e861f0f3a 0x1b342f385d3062e 0x236441a8b3e8dc7 0x1e4415887bd89e6)))))) (q (q (q (q (q (w 0x1b8c1ab83530f3a 0x9c436685d50bce 0xc2c526427187fa 0x1e72371c3fd0df6) (w 0x273c34a467b8cf6 0x19ee4b3867a8d2b 0x20063928a6b0e85 0x23643bf81f51299)) (q (w 0x25ca400c80107d2 0x20043c28b0303ea 0x44c20d83b906ce 0x19ec4fa80e30bf6) (w 0x187c263869512ce 0x179c2e9831707fa 0x1ef44a941138d9a 0xd5c1a9879d0f22))) (q (q (w 0x1b342ea85e70226 0x85c13880c30dc6 0x2232089c04301e6 0x18945b28217862e) (w 0x1fd2089c0430226 0xfa4302863d0af2 0x19ee18885f484e3 0x179c3d988d90f4d)) (q (w 0xd943d1867b0bca 0x1e1c10f83110f5a 0x10e02181130dfa 0xcc42348a010bdd) (w 0x2822089c3f10a56 0xa54089469582ea 0x1ad214ac6950227 0x38406d89a107ea)))) (q (q (q (w 0x2bac14a4695822a 0x238438e8b630d2a 0x194c3d281cd08fa 0x17c4079876f1082) (w 0x1bf42928739059e 0x10c32a87a31086 0xfd40448430852b 0x4d40988931134e)) (q (w 0x12740ab815d050a 0x44e3aa811302ea 0x44c34ac8e10e39 0x1a52089ca4b059e) (w 0xcc434b4695833a 0xf7c30a8a448663 0xcc408485ef0226 0x210414a8a4b0227))) (q (q (w 0x149439c86950be2 0x1e8c32986fd1086 0x1e9a14ac0430caa 0x1dbc14a869785d6) (w 0x10c32a82cf01e6 0x3c442589fe852b 0x13bc52586cd8662 0x23643d380310f4a)) (q (w 0x1ce434a829507fa 0x1eb4420818d0a4a 0x3cc32a86fd0ca6 0x1bf214ac0431086) (w 0xa540218655048e 0x63401887a4852b 0x1a5436646e38f46 0x292c27785250e72))))) (q (q (q (q (w 0xfe414289308d9b 0x1b3437147bd893a 0x210c3d188d90f4e 0x1bf43c382950f5a) (w 0x10c32986551082 0x22ac497429581e6 0x1334338871d01c6 0x12143d288fd098e)) (q (w 0x79417946cd8f46 0x1ce4198810b0bde 0x210c32a86531346 0x15e418889591082) (w 0x121436688ab1496 0x194c3d68a5f0f46 0x1e8a085c3110caa 0x42c3d388d9048e))) (q (q (w 0x194c3d682950622 0x210c07986550dfa 0x1ac501410b8086 0x28942f781270246) (w 0x6040d18b6e852b 0x1ce45548787052a 0x23642bd89a30f46 0x179c2f585ed0f4e)) (q (w 0x1eb437e876f0216 0x10c32986551086 0x255c17f404381e6 0x164446883bb06ce) (w 0xb1424a85230af2 0x19543a8822b0dba 0x68e23e838c8217 0x172214ac1870201)))) (q (q (q (w 0x141c20b8a9d0576 0x19542b084ef0a0a 0x10c0d1810a8577 0x68c3b6447d8caa) (w 0x10c32a847d0a47 0x68c3cb447d81e6 0x11f632a804308fa 0x129426386850c3d)) (q (w 0x10c32a81a28bd7 0x18244ce88808d9b 0xeec47582ad0572 0xab41ac893c855b) (w 0x295c48a46e38ea2 0x239c20984150666 0x173418081ed1262 0x1b743718a4b1742))) (q (q (w 0x20ac39b83670456 0x11f42d386cd0a4a 0x148c2f9862501f6 0x3cc02186550782) (w 0x6b411586dc88fb 0x6b60c08b050e36 0x148c23e81811046 0x195402180f30782)) (q (w 0x84c27a877688fb 0x17440818913094e 0xb3c1c683010bfa 0x11f417044f581a2) (w 0x11f632a804301f6 0x1d7c1ac88eb0775 0x18241b387250dd2 0x10440c08195060a))))))) (q (q (q (q (q (q (w 0x4040c6838d1056 0x654563452381a2 0x12b424a85c88d9b 0x65447d46e38be6) (w 0x195423e85228feb 0x125455148018086 0x8ac36e851b058a 0xc0441085cf0f1a)) (q (w 0x1e443b6882383ea 0x173c28d48378782 0x1e443e181f50602 0x195441b83c11077) (w 0xee45a086da9097 0x20ac39a8367051a 0xc2c1a9857b1346 0x1db43bc874f0efe))) (q (q (w 0x1b6e32a88371096 0x31422182531365 0x11f440086da84a7 0x40a221c04301e6) (w 0x84e18089130426 0x174223ec0d1059e 0x17f4017837904ee 0x40c18082ff09e6)) (q (w 0xb3c06884f5071a 0xf0e1e183d284ef 0x141428383571539 0x17462b083d392ce) (w 0x179c32a85230085 0x208c41d46db8886 0x60420d48018f22 0x2a3a411c7430202)))) (q (q (q (w 0x20041a9887910e6 0x179c2ec85d30caa 0x200636d84430086 0xa540c0841b0e69) (w 0x273c20dc0c30202 0x1d3c1858353151e 0x3cc36d88010eda 0x17642e986550086)) (q (w 0xd4c4e744438886 0xbfa36dc6550616 0x71c1be480186f6 0xbfc40e891303de) (w 0x34416782950602 0x20ee021844306fb 0x20ec425c39f0f09 0x110c32a804301e6))) (q (q (w 0x1e741a98a8e9077 0xab2427c5dd0c0a 0x1f6c39b85a7070e 0x11e43e743878ea2) (w 0x13841d28381009a 0x57c0c38b6b020a 0x133c11586dd070e 0x1e743a888ff035a)) (q (w 0x187c263861d0616 0xe1e061884f0caa 0xe9632a850f0bea 0x20dc365892d1645) (w 0xe1c3ce81f5035a 0x213c30e80f30616 0x20ec1d286550186 0x19542fa80430886))))) (q (q (q (q (w 0xd641a988fe870f 0xe1e02183870f9f 0xc2c45781a112d1 0x19543ce876b0e9a) (w 0x20de0dc883c8fb7 0x20dc1ac83531205 0x3cc1c382950fb6 0xe1e021883b0886)) (q (w 0xe0426787ab13d1 0xf043ce875111fe 0x187c30e84530ada 0x1f3c061884f0caa) (w 0x1f6e32a83c08f9f 0x1eac427c4b713d1 0x20f4353838103ee 0x1f6c3ce8751131a))) (q (q (w 0x294c38d47db8caa 0x1f3c3ed835906a6 0x20ec2218043070e 0xe1c1e0876c870f) (w 0xe1e32a80f31076 0x1d3414686cd0de1 0xd4c54780c3052a 0x1dac1be879d0616)) (q (w 0xe1c2ec85e50f0a 0x110c32a804301e6 0xe1c23e876e870f 0x188a221c0f30086) (w 0x1b6625284c70db2 0xc9c096c6770259 0xb4c05a869d05ce 0x144253829907b6)))) (q (q (q (w 0x132c264805d00aa 0x34414a84a50206 0x166c404851e864f 0x1d542778a4b0b32) (w 0xb6c09889f88cef 0x108403980670d6a 0x6041e8847907e2 0x128426f87a30e72)) (q (w 0x5d447e8a9b09c6 0x19c438e80c3098e 0x4f2033c4f3019a 0x2b743048265133e) (w 0x19c443f89c50c46 0x15ec129407391d2 0x19c25087a707b2 0x13cc0398067898e))) (q (q (w 0x30c10f87ad0f3e 0x1b7c066871d019e 0x5d4236852c80e7 0x17f41808a9303da) (w 0x292c2bc86290b9a 0x4f6066871d09de 0x1e9c129c1f50aa1 0x8ac03987a5027a)) (q (w 0x1eb4079876f0086 0xe1c2218787043e 0x176c50e87a680e7 0x17ac43f85790af6) (w 0x129438e8671098e 0xf6610f87ad0822 0x247c3148a5d0f4d 0x1e1c03983d88e37)))))) (q (q (q (q (q (w 0x1d9a039c3870886 0x1e1c10f86cb04ca 0x1d9e1b383870886 0x1e9c3edc1f50605) (w 0x3cc3b787670cee 0x1e1c33888510186 0x5d43d583670886 0x181454980cd0e3a)) (q (w 0xe1c03987b30086 0x1d9e0dc887e8cef 0x20ee30284110e3a 0xe2c4618531118d) (w 0x19dc41d453183ee 0x1cc3d984430f0e 0x11fc4e04073870e 0x13944dc899900a2))) (q (q (w 0x261a33bc0cf020a 0x1eb43cf87a500ce 0x1c7406780c3043e 0x1282033c0cd0ce2) (w 0x20ee263861315c6 0x4d4127859d134d 0x55c04380850266 0x1d54525883b02ba)) (q (w 0x20ec2e686969077 0x19c438e80670e36 0x1b7c0c085250e72 0x30c0668677032a) (w 0x1e7c10f87ad1086 0x2b6c0ac40678ede 0x269c30381350c42 0x26a234bc48f0926)))) (q (q (q (w 0x156c2c08583151a 0x2b414785b70b6a 0x37c35a80970d2e 0x1e7c3d2898701ce) (w 0x1a722c1c21f0f5a 0x180405a812d825a 0x1c6c14c83db0b9a 0x132426e858309e6)) (q (w 0x129425384c70996 0x1b7c14a87390f3e 0x13410f87ad0fea 0x24e40c0805100aa) (w 0x1dbc081805d0f46 0x19c080818f0ce2 0x1cc021884301e6 0x10e1c384430f0e))) (q (q (w 0x87c18081b50f59 0x17943d98443140a 0x1dbc2f387a703ea 0x10e1c3804301e6) (w 0x1ea42a582171015 0xe7c38440738086 0x1954039854b1016 0x1e4a039c0430f52)) (q (w 0x1ea432a80730782 0x153c55840738086 0x209442d40f38a9a 0xd4c43c84c70616) (w 0x15342a78ab10f26 0x1ea403985d30caa 0x163c29540438086 0x2c2c38688e700e7))))) (q (q (q (q (w 0x6d638284c30a82 0x292c15d88e714ad 0x6841dd81b51262 0xd9c1bd87070dea) (w 0xc0417f81ed03ea 0x1be431285f3095a 0x2d641ac80c3062a 0x19541e085f5062e)) (q (w 0x2401d8a18836b 0x6d616781b4842f 0x6d432a8b190be9 0xd6437943878086) (w 0x15e425285eb099a 0x1c1c1c387051496 0x6d432a85f5062e 0x1be416782eb0086))) (q (q (w 0x19542fa8317062a 0xc5423e8276836b 0x9de32a85f5036a 0x6d413b850f0a45) (w 0x42c3cb41b58caa 0x6b429b85410f22 0x131c486865c8217 0x2e845a185fd0c3e)) (q (w 0x13bc15d87970a4a 0x1db40d685f3095a 0x23fc1ac80c3062a 0xf042fa83170df6) (w 0x23e45a141ad8caa 0x7d429d88d70f2e 0x23fc1ac81ad0f22 0x1e3c11586dd0ea2)))) (q (q (q (w 0x1bec18a876d0216 0x17d418b85f3095a 0xa620d6c6550782 0x120410c805515ce) (w 0x1db408581ad0206 0xc541e081b50df6 0x17cc25683fd031a 0x10c32a85f5062e)) (q (w 0x1c344be85008217 0x14dc2a08b0b0e0e 0x2d641ac86a9107a 0x2d9437b87130d7e) (w 0xff432a80430df2 0x6d62b48380835b 0x42c0d6837d1095 0xc5418b85f3095a))) (q (q (w 0x9de32a83c10bea 0x3343e786eb0749 0x17d43ce83150eda 0xaee32a83c10f22) (w 0x4040c786eb106d 0x19541e0879d0576 0x20d416286e28577 0xaec29b853b0f2e)) (q (w 0x9dc3b6822b0dba 0xc5c256810b035a 0xf042fa85f3062a 0x1c72085c0430caa) (w 0x2a8406a858f02ea 0x1eb43d385871496 0x150c2a2853d0f4a 0xc6441984a90f46))))))))) (q (q (q (q (q (q (q (q (w 0x1bf402185f50be6 0x44a0bac2df0216 0x292c29287390d2a 0x1e8c3d28a5f0952) (w 0x10c3b785450a82 0x44e32987ad0c4a 0x11a423a80a90595 0x77c3de823b14de)) (q (w 0xcc408785ef01e2 0x18944d1873916c6 0x15e4277871d0632 0x1e9427781d91496) (w 0x25643d188e10a7e 0x10c08986e10632 0x1e8a089c6530f5a 0x14ec29c876f0dc2))) (q (q (w 0x194c3d681130f4e 0x42c37e804302ea 0x13bc22e89048227 0x1dbc3d287a703ba) (w 0x1e8c2a2853f0a72 0x1b1418887ad0952 0x1e920bac755043e 0x150c3d687a7086e)) (q (w 0x12a43d185450a7a 0x1ecc2fa85f31066 0x5d43c381131086 0x44e08580430dfa) (w 0x5d608587a70346 0x34448984f7094d 0x20ea0d6c0430347 0xce419886df016e)))) (q (q (q (w 0x40440e8181032a 0x1ce416f862501f6 0x1e9452580d1052a 0x194c470871d035a) (w 0x44c08587a702ea 0x42c3cf8304816f 0x2520bac0b70226 0x95423186890ce6)) (q (w 0x1454264891308e6 0x65426e832303f2 0x2ec18082ff094a 0xa541678101103a) (w 0x44c3cf809581a2 0x1eb4299857b0a72 0x10c05b81750ca6 0x4f41ec40b78216))) (q (q (w 0x223c3b785410f4a 0x4f610f87ad0086 0x86438d85cd0601 0x19c2a081030f4a) (w 0x87c3d680430ede 0x2a1c03f8ae080cf 0x60449c84790dbe 0x138c26f855f0186)) (q (w 0x1d542798b2f094a 0x5d6187821f0f5a 0x1e945b0841901f1 0xc3c2fc84ad02ea) (w 0x3ec292873900ce 0x2dc3c387a7027a 0x25ba033c10b0226 0x1064284850d0c2a))))) (q (q (q (q (w 0xc3c0ee80f90bf2 0x1dbc3d187a5111e 0x19c29d85390a66 0x2dc3c3821f0f5a) (w 0x1dba033c10b0086 0x87c44787ad0a82 0x2de021839f0f0e 0x230c09ec39f0f0d)) (q (w 0x292c2cc859b0a3e 0x1d5405b87a509de 0x4f6447813c816f 0x14ec3d6821f0635) (w 0x1e9c09e876f02eb 0x210c3d985f5016e 0x42c08980fb00ce 0x85448940678086))) (q (q (w 0x60c0a040b791e2 0x1d0c452837b0e4a 0x1de43fb81190582 0x12a43eb85430a7e) (w 0x1c1c3af83170bf6 0x42e32a85e71606 0x44e37c84a90ee9 0x8cc58f835703d5)) (q (w 0xc041b381ed076e 0xf44060413d85fe 0x187c2638b0b0942 0x1c3447086f306b2) (w 0x175c2e9814d095a 0x14cc2f385e50bb2 0x14dc41985fb0226 0x1954021810b0a6a)))) (q (q (q (w 0x6c437d40c180ce 0x5bc4bd41418e1a 0x3040a0885f06a6 0x14cc41985fb0226) (w 0x10c08585350a6e 0x306279865500ce 0x23843928439068d 0x15143bc81630f22)) (q (w 0xd943eb89890fee 0x1c1c3af87e5062e 0x42e32a85e70baa 0x1c1429d85d10e19) (w 0xc2c18a83171066 0x50632a85d50ba6 0x141c1ab83531539 0x1c342b089670a0a))) (q (q (w 0x19542ea85d30e0a 0x1f744c487d482df 0x14ec29e816f0952 0x19542fd85d5041e) (w 0x14e44c4877e82df 0x1be408987770952 0x158416082348307 0xafc36941ad8caa)) (q (w 0x138c0c08191077a 0x133453586f50706 0x1c140ec81cb0de6 0x17942ea86f70e26) (w 0x23843c741cb8caa 0x1fc407a853908be 0x17ec25485e50faa 0x17ec0a6885e81eb)))))) (q (q (q (q (q (w 0x2ac4064823c829b 0x144425284a108b6 0x231426386c903f6 0x1d1c1a384d1099e) (w 0xb3c47081190e56 0x14e411881bd1026 0x3d40b18989029a 0x5bc0c181cb0952)) (q (w 0x10c08581410bf6 0x19c0c685e50baa 0x25ea060c0c10caa 0xd4c36d80f58362) (w 0x195429187910616 0x19c2f38b0301f6 0x1db2085c4f30182 0xc543c281418a46))) (q (q (w 0x19542f385e50616 0x1e1436d8140829b 0x50632a85e70bca 0xd9c46b85130c5d) (w 0xd6440283b70e6e 0x2d64481416f8ea2 0x4f42e6816f0307 0x19543cb82c101f6)) (q (w 0x3d209ec53309e6 0x1e7207ac65506a6 0x5040a180f5027a 0x53427980fb0bca) (w 0x19c060810b0a6e 0x1494411410b8086 0xc2c1a982f50186 0x17642e985230f22)))) (q (q (q (w 0x179c3af8b030caa 0xf4a09ec5e70fca 0x2dc3c78797106a 0x19542ea85d30a76) (w 0x50618a830b027a 0xc540a0838d0ed9 0x50632a85d30616 0x174c3c787530d61)) (q (w 0x21cc17a414d8caa 0x17640a6835314ca 0x50409e853b016e 0x4f60c08100816f) (w 0x20b419c83670772 0x53606882cf05ce 0x19542fd81ad1311 0x19540a0814c82df))) (q (q (w 0x10c03380c10216 0xd4c20d82f4829b 0x174c3bb874f0eda 0x1e3a0d6c6550bb2) (w 0x53c47f40f581ea 0xd640c1414f8bd6 0x1f0c4d18737029e 0x179c2f287510f3a)) (q (w 0x21ba0a7c65501f6 0x3d40b7814f06a6 0x3ec2ec85d5035a 0x50405b814d01eb) (w 0x19c02180c10216 0x306254894e816f 0x14cc3d188330f5a 0x42e37e85350a6e))))) (q (q (q (q (w 0x141c1ef826103cd 0x1e8c2b089670a0a 0xc4429d853d0f5a 0x174c2f688330632) (w 0x42c3d286fd0baa 0x1e8a0a0c5e70f4e 0x14ec29e87ad0182 0x262429c87ac8183)) (q (w 0x17bc1d7414d8f46 0x1eb42bd89a30e72 0xf1c4b1894f0f0e 0x3043b7814d0952) (w 0x1bf408587a50282 0x1ecc3aa85d50086 0x2dc2f387a70bca 0xc143c340c180ce))) (q (q (w 0x50610781748217 0x5043b7830f0215 0x1ecc0c680430bda 0x3ec2f387a70bca) (w 0x42e03380b70182 0x1eb4478821f0f0d 0x1e9c021853b03ea 0x50603380b70bce)) (q (w 0x1eb410f81430f0d 0x179c3d380430a66 0x1dbc08580c100ce 0xc020a7c0b70282) (w 0x25616780950a26 0x1b406186d501fd 0x3e417b804d00fe 0x258c04a878703ba)))) (q (q (q (w 0x53c3d2814d07fa 0x30408581410ede 0x179c0c680b70f4e 0x10c03385d50bb2) (w 0x1f9c4c487fe80cf 0x12a43ec85350a72 0x28f42fd85d50fe6 0x25632a83170bea)) (q (w 0xf0405bc0f30f25 0xc2c05b40c18bce 0xb044938792816f 0x14cc3bd87ff0362) (w 0x195404a87090a6e 0x259c3ff40f38f52 0x1e4c07a83530a76 0x174c07987e71562))) (q (q (w 0x3043f980b70bea 0x1ea432a80950e12 0x10c033854f0a9a 0x18742dd84b28087) (w 0x1a445a9860909d2 0xeec33482e51062 0xde40f980d70192 0xc0436c836706ea)) (q (w 0x19e0e682cf05fe 0x25653e81b510a1 0x20c405bc58f0b8d 0x181c304876113ca) (w 0x19c40b40c18eca 0x1cb41ac81ab012a 0xc243cc876511c2 0x1c3c0c6802d0f02))))))) (q (q (q (q (q (q (w 0x27942c785be80cf 0x259441840f38ec2 0x1f7c347893281eb 0x19a085c02d0f02) (w 0x186429640678086 0xc041b381ed0776 0x506259862505fe 0x50440b80eb1079)) (q (w 0x2862075c3590966 0x27fc234800900d6 0x13443b083f10a4e 0x4540594141899e) (w 0x2b0c2ac84fc8167 0x2cc56e814109d2 0xc243cc81cd09e6 0x6ac1ac802d0f02))) (q (q (w 0x2cc01887de8167 0xc243cc88e10e5a 0x2ce387818d101e 0xd9c156857f09bd) (w 0x456407876505fe 0x53640b86810f55 0x138c33e8b670335 0x742003c18d000e)) (q (w 0x7cc003414f81ae 0xc0429280078192 0x2384263814f0db2 0x13443b0814d059e) (w 0xb3c470872d099e 0x19c059414d8086 0x1292033c0430ff2 0x1e1678301000e)))) (q (q (q (w 0xb3c47084c7029e 0x16dc2aa82248167 0x240434882910ab6 0xba406b80c90cd2) (w 0xc041ba837903e6 0x734167818d1056 0x6344c78006829f 0x5be0c680d7036e)) (q (w 0x4ec0bac09d049d 0x136404580890862 0x4cc09881350ec2 0x2263b2815702ba) (w 0x10c016814f0f01 0x213440781838062 0x1e640c680670cae 0x19e021870f0612))) (q (q (w 0xf7454e80c11501 0x13bc2b085050a0e 0x116c0b784a4835b 0x131c26784d10ec2) (w 0x1cb4292802d0f02 0x3ac39641b18086 0x6942778799059e 0x1f7c0d685250e92)) (q (w 0x1fe418480670fda 0x2384021870f005a 0x10c38783090f32 0x114c25b876081d7) (w 0x166c4688851107a 0xe040fb8a2d0f56 0x2c9a0dec7650d4e 0x72e2778561159a))))) (q (q (q (q (w 0xa44558862715fd 0x6dc48083750c1e 0x35c167822f1056 0x203c0e8c4850192) (w 0x161c06a872d0396 0x6f440b80eb07fa 0xb43c087f9031a 0x1fb438783090f32)) (q (w 0x572075c04300ce 0x142428280230c26 0x2e9408483df03cf 0xccc14588b483d7) (w 0xc0425981ed0a5a 0x5bc22d808883f3 0x1e04044c70f0186 0x87e3968749005a))) (q (q (w 0x1c3c39681eb03f1 0x14943a484ef059e 0x1fe43f687df109a 0x7442c341f98086) (w 0x203c47081f903a3 0x192c1d483b3075a 0x6340758657109a 0xc243cc802d0f02)) (q (w 0x19e03380430e1e 0x2a741f0835707ed 0x158428285070052 0x3d42e340eb89de) (w 0x15a44f2858f0706 0x1d943ef80b3101e 0xd6440087490ff2 0x1cb426884cf0ec2)))) (q (q (q (w 0x3d602182cf11c2 0x187c07a83fd0215 0x238439683590c3a 0x205c2ec85d3031a) (w 0x1e643fc80670bd2 0xb43c0870f0612 0x40d8410b8086 0x23841678801000e)) (q (w 0x131c021802d0f02 0x259c30f880f0003 0x174c470872d06b2 0x1fe403385e9102e) (w 0x1fb438783090f32 0x60a003c0430216 0x42e0218817031a 0x11cc17485810421))) (q (q (w 0x26ac18084a50992 0x156410f8183859e 0x1f7c0f580010c42 0x1fb440087490e1e) (w 0x63440b88e10e5a 0xb43c082cf1356 0x203c08581d10086 0x1c32b83a9075a)) (q (w 0x205c4008749034a 0x19c2e985d50bd2 0x6341848799059e 0xb43c087f90e1e) (w 0x2cc31140078086 0x22fc1c1880f04be 0x22943b288010e92 0xd6438781ab0772)))))) (q (q (q (q (q (w 0x10c16788e10e5a 0x97c0a68a7480cf 0x25f42f48381101e 0x22941dc8067102e) (w 0x238439683590356 0x10c3fc87650e1e 0x1c021802d0f02 0xedc14485c68167)) (q (w 0x1224407883112a2 0xbd427085dd08f2 0xd4c3b284a50186 0x6040d784c70dda) (w 0xd4c4578243117a 0x1c3c01680b30f32 0x13cc00380430eca 0x42e2f481bc8167))) (q (q (w 0x5361ac85171149 0x4470872d16c6 0x1d9438782cf1002 0x203c0858817000e) (w 0x2cc3f682df035a 0x10c01687f90fbe 0x6ac07188868003 0xe0c53587488363)) (q (w 0x1d941dc83bf1216 0x6943a441bd86a6 0x6c439681bd14d6 0x6c439684cd0eca) (w 0x1c3c000879903a3 0x602180070eca 0x9ec44084c709bd 0x1cb41ac88a50772)))) (q (q (q (w 0x3ac40788e1090a 0xff43b282df0bc2 0x1bb424384e083f3 0x13340de8181035e) (w 0x6c63b281b10e5a 0xb400081f90f32 0x2cc3f680070e1e 0x2002000c0430ff2)) (q (w 0x53c40740b3859e 0x213401687810cae 0x16d20a7c0430002 0x12940b7858108fe) (w 0x238416789ab0166 0x9220dec02d0f02 0x6340db816f130a 0x84616789ab0166))) (q (q (w 0x60c25385590cd5 0x13240c688e10422 0x6941da828f037a 0x1e0438780b30e92) (w 0x1fe43f684ef005a 0x6f61b3882a8307 0x238439683590306 0x195c4078007029e)) (q (w 0x53e0218001109a 0x60e1ef80e103cd 0x131c266870b0e59 0x8465b3899083cf) (w 0x1f2c5d2806b023d 0x78607188d503c2 0x137c03e82630fa5 0x64406186ed05f6))))) (q (q (q (q (w 0x78439684e3094a 0x13cc0f3876513ae 0x1cb41318454843f 0x1d241c88a6b104e) (w 0xd4c12183b5043e 0x1f401684f303ce 0x8445b386ed035e 0xb4279824303ce)) (q (w 0x12a0d7c3530fbe 0x2e941fa806b040a 0x60c16c87cb049e 0x1d9440f88d503c2) (w 0x2d22025c4ef06a6 0x5f426c8467085e 0x2e45d287cb012e 0xcdc09c887d05ea))) (q (q (w 0x1f415c860905b2 0x12c5b386ed1322 0xd4c32b880f0c96 0x62427140b98756) (w 0x84640f82d91322 0x1d241088a6b0e59 0x2d7441440b98172 0x15e4396881f059a)) (q (w 0xe0c3a489a314d6 0xed210fc76506ce 0x138a05cc3530172 0x2b2410f80b90302) (w 0x81429640b989de 0xb643e5824f07ea 0x6ac46a81830bb2 0x2e4266872d103e)))) (q (q (q (w 0x6bc3f684ef1592 0x1f7c0a7879906a6 0x1c3fc87650e1e 0x195c407864b109a) (w 0x2ac205cc0430002 0x246c31081bb0bfa 0x2bfc2db85810ab2 0x132c263818d090a)) (q (w 0x1cb41ac828f0992 0x5cc0c6803111c2 0x213432b880f0172 0xed2018c0430002) (w 0x1cb41ac8031037a 0x1c38785e111c2 0xc60218001109a 0x53e27981e711f9))) (q (q (w 0x235401c81e50f95 0x133439680e308aa 0x29aa0d7c35302e6 0x1cb43a481bb899a) (w 0x6bc0f3c1ab034a 0xc43cc814f0fda 0x203c05c83fd0956 0x1c3c00380010cae)) (q (w 0x502000c043005a 0x187c07a85d90bbe 0x2b3406083590c3a 0x6b43f688e10e5a) (w 0x1c3c41982df0626 0x1e02187f90fbe 0x12940b7847f09bd 0x238416789ab0166)))))))) (q (q (q (q (w 0x93c1f88ae88063 0x174c30386090ec2 0xcfc311861f0ada 0x1cb41ac8031098e) (w 0x203c4ca84ef11c2 0x1fe43b28001000e 0x1e02188330fbe 0xb3c4d586250111)) (q (w 0x22639680b30e92 0xb3c180821505d1 0x1cb40f580890173 0xc427788e1098e) (w 0xea41d6880f132a 0x1d240d280070cae 0x1c3c00088330166 0x1e02187df0ff2))) (q (q (w 0x19c07ac33d0f01 0x19e00380430e1e 0x19c3f6833d0359 0x1f7c16f87f90e1e) (w 0x532033c0070086 0x2384018872d098e 0x1c3c033880f0bc2 0x3d40218765000e)) (q (w 0x19e00380430e1e 0x1d2207ac40b0905 0x13cc2f080f50166 0xd642a0878105be) (w 0x1f7c3fc88e10e5a 0x22207ac657101e 0x131c05c882b06ce 0xd640c18ba50062)))) (q (w 0x2384059872d0e92 0x203c2f087df0f02 0x3d43f684ef0cae 0x4387800700ce) (w 0x18c0430ff2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,76471679011276489138634776),(2,2576145826152606251233877103468572),(3,42040750329827671094507336664967716888),(6,119860593524869),(8,119860593524871),(9,549711874266461908909560070291),(10,119860593524883),(11,657604719426961424),(12,141298586435688),(13,247609770957038054304014024710),(22,136350784110696),(24,42040750287737709758804407318397493272),(25,77380624522814936037769240),(26,141294358143001),(28,7969822190145161560199),(30,113263121064073),(31,92915846938676),(33,16980582464),(37,23478191431493736336592846564849757441050526589081),(45,136904701436071),(51,42540427792630274275637785546035994648),(56,6789194545579271790725),(57,1085494517682454694),(58,92915846938689),(65,23478191431495231718088102176801633591682233720980),(70,23478191431493403299385057388534525323793807695978),(71,1040433780048076967),(73,23386869886714225362406135554209528021294594457665),(74,633902378470253129172015087778),(80,18777495539307656336634651899937013780),(84,7674552683927042113669),(89,8523259935),(91,9445818460257040064688),(93,6912622599),(94,619044376919506642146008735899),(96,5192923332063951882322653417644225),(99,77077913191360984840945823),(101,7583899680),(105,69218382739865098597605545),(108,163423802254450952530827460612),(117,5192923329041010089927335659077800),(121,633900262407324427805471113417),(122,2865990164976491893406442121114005584919199797),(123,85772108734599),(124,9335083926778918805640),(126,1134995627454963740),(133,77380661434360919723122881),(137,9187455922190305001496),(138,42540427928837835252849174388463599666),(140,633901771793477293746580349081),(149,2854839792378200216739321712282270042204479645),(150,11990789003765522595867),(157,4503234731298638596562915014361230),(158,10804731924),(161,101166411587609),(162,349852646556287192490701929761965796819079),(163,9335173998769788141596),(164,547232367410423296172934414472),(173,178283313818643190094904737796),(177,9445854487954010316969),(178,77380439969805804411355160),(179,67405731727066671241920652),(185,7584055369),(186,6862963503626974257287),(189,5030604613860430391736940293570693),(193,42706581381264996007602335250904195205),(194,35736208482312),(198,67),(209,57731138887705),(216,633901773822659682498889588809),(217,1569466270613211524786156089925752181126892140900596842521),(218,77078356138431722198392994),(219,1842008535035191302),(220,1810452),(221,253981),(222,1564799),(223,734156016010969188),(229,76473450461726244731363485),(231,2576145826153012246264724217831444),(232,633901773822659682498889662617),(233,609138438938087854518983508102),(236,1139536614974136489),(240,41210145099183798083279053960300961945),(243,136352395174041),(244,1026915284316102788),(248,144297005627753958997277645950011090026500),(251,9445881522749001416894),(252,348491185593017263772864736639006548762677),(254,508946894429790228),(255,139654620258357),(257,5152326320370259973581691314823300),(259,62127306448925),(260,77077212197062438848536726),(261,103908211294240),(262,126455515504774),(264,614076596834863600346478641183),(265,238718270792998932),(267,68916446482413364322820231),(269,314473646348532946165974966316),(271,5030609568341482378714037265358940),(275,572014334193557566),(276,2843683963960962776006239359666961213429121049),(277,2751668241),(289,8412562077158187901096),(290,16644276277),(291,1121531560635859097),(293,77378373727300121617735825),(294,3837283095438514528281),(295,102266259734690),(296,8412544059460136288360),(297,572019282063188009),(299,77380586976268557088268341),(305,125355601207437),(307,614073876751733410592780206144),(311,1135013219775225909),(312,5192928284428497916921365999984681),(313,468430992672546863),(314,112163609419913),(323,62126769553425),(326,77378373727310567179542673),(328,14610330271413866733609),(330,2080579604),(332,30225802118760915273826308),(333,57181517684813),(335,292766963879641105),(337,5841613759645180657457954581348376),(341,42540468506038861280334425156087947417),(342,42540427909027166555538650144137543825),(344,68915413302562317312532532),(346,52292277418492987725455495),(347,633901773564567407697119690909),(350,9445818463005818855569),(353,8892159398779313856648),(366,2150098843603384418182525842767876),(368,1153058410314924184),(373,6912622633),(377,77682818994166703393636500),(382,56629211316271),(403,3689646081457126604825),(406,9298023808193998979227),(408,42208039780445848928763135006575157398),(409,1144046262788087982),(410,5152356035464600899817050412916891),(414,633901773822659682498084282421),(416,32038784983802034472189980),(417,1031430430090764457),(418,1148557009912316094),(420,851279847053607069),(424,5152348606011160997626084792279174),(426,869298643609600157),(430,77078356138407532338520233),(433,9408947493956987871391),(434,1153058407294894233),(437,72845455238512379174199438),(441,42040993758369691959087138203828887688),(443,1144000075715223573),(449,869299742987010207),(450,633902376256387101061167685785),(454,1153060609605410841),(455,1842008532686258180),(459,5192928284428571933654917167259807),(460,69823350931504),(480,1153058410314866869),(481,32039854985041848588976134),(482,9408979020804116619421),(483,626466878297995236099029745817),(484,887298196832829572),(485,896305396087570564),(486,14631461010),(487,76473450452694305189732505),(493,11953940561512800755716),(496,112163609419908),(497,125358017388676),(502,5030572427419408971850892428107829),(505,136350045577266),(507,1153060606586691772),(508,113263121064070),(509,633902378470284659869515063455),(513,1153058410314932377),(518,9445881522747994398879),(519,9408965514402811355295),(520,237588),(526,8818579613908676976836),(533,1139547059999432732),(534,15053020595190753755202),(538,2150192940648704259828386703286293),(541,626472620068435589684861837465),(542,119860593524899),(543,616563055752257290242543091865),(544,1837537925454864445),(546,57181383442509),(554,9334881263145278742681),(558,1031448572904898709),(560,56631627472937),(562,17047683137),(567,4665469252651981267735742023606408),(571,71939277553794800009076881),(574,3557105689),(588,35738289045529),(589,1157564209100103745),(590,1144046262788145326),(602,50033148035099),(605,95668787273862),(607,1134994527540666500),(610,42374213582129864299169622234565435549),(627,138555177230401),(630,626472622171544575667648831624),(632,15436906723),(634,9445872501800615452697),(636,633902378470284653271706755229),(637,1067410293070250052),(639,5192923313018056930519191296221205),(640,9445881516149314232496),(645,76473007717346079250292900),(652,614076596945508035991717462150),(656,4169459613797343305769),(658,1040415),(663,140204444623032),(664,5192928284428498092626627888693407),(676,32946918338680239438708780),(680,572019282063188006),(681,42540468506033118181539328935534502038),(683,1116985623434821697),(686,1639371844329504817),(687,62128581189649),(689,1085493418036633764),(697,1080994217999302828),(698,1135039063399170220),(699,77380550699847784177467564),(706,1116998822339616880),(708,76772656299278158145814654),(709,628948803005596503704857682046),(719,42540468506039163069067458948919132184),(720,1080995317645164718),(721,1144045712428294318),(722,1144045712428351662),(725,16912711733),(734,636377351706831180215142916232),(752,1116998821265743925),(767,5192928284428498146635187190169624),(769,1783494729926393914),(774,9187383865151929393300),(775,224307217989731),(789,2028419243680498476238046723473414),(792,5369274389),(795,12857067688863428688394093591952260923239178584295568463896600),(799,1153060609606516756),(800,1153061708313116862),(801,16913006719),(807,140204444229813),(808,5192923314532387405344066262769809),(815,1751936540138848260),(816,1153058407294771353),(817,14942159959822749024260),(818,4362280980),(819,4362510361),(820,1823994134176776196),(821,129757741858885),(822,129757741858908),(826,626472621728732638758307274921),(827,34156065411117018152902677),(829,1153058410314768537),(832,1564722),(833,1153058409308299417),(834,16845365358),(835,1842008533156143110),(837,1135016517638963332),(838,1148555905367113890),(840,1819512527466643500),(841,1842030525603495980),(844,614081131044552415654418989201),(845,3837386693623442481193),(847,3984965150914136940585),(849,981897982156013608),(850,1135044007711547416),(853,9408979023553700946079),(855,1026900988382969956),(857,900800198816596040),(860,9335115471767989117038),(861,5192923311811972161726481297088580),(864,138548264091780),(865,69217792390001096586739844),(866,1121531561642467481),(867,1143994578694602878),(868,1080983771162443888),(869,77078356174462170833584300),(870,22541666254865),(871,810728206269186100),(872,42374213577184149730500987348122329238),(876,633901771608649527648584015892),(880,1121531560635736217),(883,1148554259388268703),(895,1153061709319471124),(896,3837377668281373466665),(906,8744225121931201257513),(911,8523301086745326813319),(916,623990696688986379089479933980),(921,711649014467035166),(925,1148557009375502556),(926,8892199939422498898056),(930,5192923322692562900758818080989252),(937,237593),(939,12684009492),(940,68915560935102388437680265),(944,136354073264332),(947,9445872513896116625428),(953,4362485791),(958,292763115857453076),(965,77380587633869427754893516),(970,1153061709318365204),(976,105010273099817),(981,9445881522749001294014),(986,1148557009912266936),(987,8449437547607555735699),(989,1035937877538168884),(991,633902378470167539337812926622),(992,127008962543780),(995,1144039663100477509),(997,136349240836228),(1005,6912720937),(1012,1148550411634647206),(1018,7583506449),(1024,8523235359),(1028,1139514621251829917),(1030,9298240002969432588484),(1037,6936804533563372576901),(1038,4026966041),(1039,869294245831483545),(1040,6912811049),(1044,130857387319462),(1045,1040446),(1046,507957),(1047,1062970470419120180),(1048,1085473625552068770),(1049,101709120864280),(1052,42041825411449214021550671344788807833),(1054,1148557007965921468),(1055,1153061709319733436),(1056,141304358969408),(1058,1148557007965921461),(1059,101716973527080),(1060,1148557009912512728),(1061,77380587264511574402203673),(1062,17248010304),(1063,8228243265655498244148),(1064,1153061709319864508),(1065,8412688188944011034756),(1068,57429843203460139597349006),(1069,1112492474403037332),(1070,869296994543542434),(1071,977380085454143540),(1073,9224493560170953719986),(1074,67101249760377172994998414),(1075,1135000025098764425),(1076,3557064724),(1077,1139548157295566941),(1078,9445872508951536042172),(1080,262470492037476332793191841836),(1083,631406246227570903356657623197),(1085,1153060609606778941),(1086,846777897163571333),(1087,9445872513898734067869),(1088,77380587498732848208527522),(1089,6198831172421740118044),(1090,72543519098169630454317192),(1092,9445872508949925167261),(1094,140204713124024),(1095,1153058410314768553),(1096,101166412488840),(1098,1153060609606516829),(1099,140754200355032),(1101,8523224521153614774407),(1102,109961632350273),(1103,76171182104325591764893828),(1104,7121271971001933283464),(1105,8523301086745796616327),(1106,77380587377133459179020441),(1107,454896551270359060),(1108,67102393467516392284758158),(1110,77380550699847784177729740),(1113,4362387487),(1114,76774132205442189797539982),(1115,86871619674145),(1116,55616823417928518548480145),(1117,9445881522749001547998),(1120,76171182140342292813521032),(1121,1139514621721690274),(1123,633902378211913112409670434975),(1124,77380144857966263435600069),(1125,1139536614974398660),(1126,1139536614974398628),(1129,1112492474403037348),(1130,846777897163399315),(1131,8523137055),(1132,572019282063188041),(1133,4169419059958408093734),(1134,69823350874150),(1135,6174449693),(1136,434205),(1137,3726683695789549985833),(1138,9445602264932789231649),(1139,1040450824827363480),(1140,1153060607526084765),(1142,101716705206406),(1145,9445881522749001547966),(1146,4169292959168036388872),(1147,6778593309),(1150,6778749001),(1152,1787965337157812228),(1154,5132066193685692036443966587289748),(1155,633883637758609121719283343517),(1156,1026930678283411508),(1158,1613916),(1159,5111702065834015653545581921583238),(1161,3557064729),(1166,58337681405931764137058449),(1168,131954281513072),(1169,6174547993),(1170,1157562008733728868),(1172,141303955308656),(1173,8707894651365222842565),(1175,4624934140076169162931527503552660),(1176,1121523316177813670),(1177,6778593300),(1178,1139536614974136484),(1179,125909249327124),(1183,869298644079460514),(1184,16912711829),(1186,56631627423782),(1188,5192923330552536308345291025121442),(1189,468430990793400358),(1190,468430990793490470),(1191,1139547611097399480),(1192,633901773896662832675353378978),(1194,65289410679057909577621637),(1196,136904701575352),(1197,344407132535395854140784489207114683850852),(1198,77378373754333815083688096),(1199,125354795368513),(1201,1112515015532159109),(1203,9445872513900143747260),(1204,139648446742548),(1205,1108012517093875847),(1206,9445881518900173889726),(1207,1022420481855627428),(1208,1022418282630906004),(1210,77078245480477032680243375),(1211,7583948832),(1214,9408924972108614082722),(1215,1085493419445952713),(1216,539803519761609985081052635269),(1217,5192928282312693481384988527288465),(1218,15053052129185043718210),(1219,344405636788797412577180640848649682845841),(1220,76473745654667422102782136),(1222,1148557009912176828),(1223,1837526928325197890),(1225,8449626709239144939652),(1226,1117018059497611305),(1233,8523726879),(1234,62128581517329),(1237,3355779079),(1238,1144034165945630846),(1239,62871559003799854209179781),(1242,477902286077402023408285507729),(1243,9113723006690698633380),(1245,614076294861681134167680811156),(1246,69826572509249),(1247,106115557138460),(1249,77380587633858430155210914),(1251,57181517365255),(1252,633883637574105654933947916441),(1253,75263048690883548272599190),(1254,108312969494662),(1256,22542136057863),(1257,1026940575633997924),(1258,76473265944715673285705885),(1260,1148557009375428796),(1261,1148557009375109293),(1262,1139547059999326365),(1263,981897982156251301),(1264,56826302738953897734586516),(1265,797227850733527078),(1266,1117025213370474697),(1267,9445872508951535780027),(1268,981897982156111924),(1269,4169450606598088564777),(1270,1148554810352263390),(1271,9335174030109158318237),(1272,1148557009912430780),(1273,77078245480477032680317118),(1274,103366442524835),(1275,1153060059783561318),(1277,846779546430898324),(1278,8412688185645274824836),(1279,9076838540037124849798),(1282,105565196902452),(1283,633902378359608698477062373582),(1285,77380661420849022000029855),(1286,140204444623064),(1287,68915708509049479213768845),(1288,9224480046622755741874),(1289,1144046262788169902),(1290,35736208482318),(1291,1148557009911980201),(1294,136905171460322),(1295,1148554810150936802),(1296,532509),(1297,6936791021115223023769),(1299,9224480046622554079378),(1300,9445872513900143747292),(1301,9445818459157528420528),(1305,631425893006340754539971584148),(1306,69826572509246),(1307,1810464),(1308,8449491592453157101716),(1309,138553096519884),(1310,140754200355000),(1311,5369241631),(1312,129757876101284),(1313,279806488733494490923429699590),(1314,129757876101316),(1315,415998331756530938785947517062),(1316,1139547611433148600),(1317,136905171460325),(1319,1035947774888738918),(1320,347130056125328556043123218385139064307733),(1321,1946361876),(1322,8744783630414584029382),(1324,1040449),(1325,42041886142305917705258176469560131605),(1326,136904701681775),(1327,1121523314298650777),(1328,6174547997),(1329,9187591057124946780308),(1333,6174269469),(1334,1148544913740783817),(1336,9445881521099398504670),(1337,72844237712862870622011528),(1341,8449478083853298245780),(1342,1148557009375518910),(1343,9445881516149314142367),(1345,1148554810352263352),(1346,631425893006340754539904475289),(1347,55617266207346879662104724),(1348,1148550411634393254),(1349,9187325324955051303060),(1351,9187347846801680384148),(1354,4362469407),(1355,633901773564436797811642835076),(1357,6174269465),(1359,8707894651363075195048),(1360,76473745654667421699965096),(1363,16845127730),(1364,6912647209),(1366,69825901109289),(1367,981897982155882520),(1368,8188084277),(1370,564556274737573840324605558884),(1371,138551888052305),(1373,12684009497),(1375,138550545940501),(1376,74960189938586197033123985),(1378,131957436235919),(1380,1139536614974202029),(1381,5192774760216294470220711923540121),(1382,1139543210634780829),(1383,1837530777488212000),(1385,1148554810352263394),(1386,7121271967703196901512),(1387,1810629),(1388,77378373754336014710841497),(1390,5192923328738667914020240177209492),(1391,74960189979122442171498644),(1394,112163609419941),(1399,7564052382712339865754),(1400,1153060609606909972),(1401,1148544911861473446),(1402,9408965504507206557855),(1403,9408979025203304448222),(1405,262470492037476333893240397830),(1407,508967238012313648),(1408,745492),(1409,136905774579814),(1410,2147721241),(1413,9335047910074916995096),(1414,138548129701920),(1415,57179906842692),(1416,1564725),(1417,9445872506201078988956),(1418,454892702778335252),(1419,55528894308372),(1424,8744747577974843482260),(1428,101167217795220),(1432,1112492474403037317),(1433,7969822190145161552008),(1434,4645149700917404220868956718833800),(1435,5192928283521803781958850932129951),(1436,486445941273698340),(1438,9408699767386824523935),(1439,8707894651362471149736),(1441,810734804546076693),(1442,59243416400319521383055493),(1443,14905446628856040955950),(1447,126457663250583),(1450,9445881514501053210783),(1451,1080962876816883733),(1452,98966516727829),(1453,1026919681288339477),(1455,125354795368501),(1456,1040457421158785193),(1460,77380661420849021262028934),(1461,77380661434359819338760350),(1465,633901773896662843122056077474),(1466,633902378470253114877558464674),(1467,7583834129),(1469,8744680039376146169992),(1470,4362510367),(1472,454899300049502253),(1473,139648446742621),(1475,69218124444911820720062600),(1476,55616823422433217687486599),(1479,136349912072213),(1481,1144000077460652053),(1484,711654513232298005),(1485,16644276244),(1486,6936804533563976687785),(1489,8892235968219517862033),(1490,1116980129031184516),(1492,6174547999),(1495,16644276289),(1499,9445872513900613115997),(1502,1116971880008917041)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x268c2d4800509bd 0x2340c18ba50e92 0x83c32b880f027e 0x1f7c16780310102) (w 0x3d43f684ef0bc2 0xd643fc870f000e 0x403388e10e5a 0x252003c043031a)) (q (w 0x26544078a7d0746 0x10c08587651066 0x29f40da85c08063 0x912033c97d0b1a) (w 0x1e043878031070a 0x1d94033880f132a 0x213440b80430216 0x10c3fc8001000e))) (q (q (w 0x1fb4075880e800f 0xc4c41985430a8a 0x1fb2018c3fd0e1e 0xcf43c081f90a86) (w 0xb7c021870f0062 0x49c03485188063 0x1d24167800480d3 0x1cb40b9806907da)) (q (w 0x151447087811066 0x195c40784ab0bc2 0x10c387818d0062 0x14fc407400587fa) (w 0x205c08580670fda 0x40038005109a 0x1602187f90eca 0x1e3b2830903a1)))) (q (q (q (w 0x8443a440318e1e 0x1bb2025c3090096 0x12940c880c31582 0x1ac3e5406989c6) (w 0xbd408f81e505b6 0x794284406b85f6 0x2e94034408987be 0x13bc0448a6b0e92)) (q (w 0x1cb43ef89950ff2 0xd4c10f83b50096 0x1fe42778ac90612 0x1f7c32b880f132a) (w 0x1a6022852c8097 0x176403587cb07ea 0x1cb440f80e311aa 0xc241a9804b099a))) (q (q (w 0x26543fc84ef0112 0x12e3ef8657101e 0x1fb2035c2030f95 0x1e041e3808984ce) (w 0xc442681e70096 0x1d94000818d0fbe 0x1c3c00287990612 0xfdc1f040318086)) (q (w 0x1584283850503ca 0x15143f6880f09de 0x1172025c3fd0a86 0x1fb42778a7b03ba) (w 0xff42a2853f0f02 0x203c32b8006811b 0x1e641a98031011a 0x10c38787f9000a))))) (q (q (q (q (w 0x2b5c44040018002 0xeec11682a70f82 0x277c24685c8800b 0x1414303883107ba) (w 0x217411c40078a0e 0x176c00340319122 0x1e2b0896713ce 0x8ca04ac59b0a51)) (q (w 0x7740ec885d011e 0x19b205cc4ef0686 0x2075c4c70c26 0x1e62000c0431006) (w 0x1e0438783091552 0x1e0207ac803005a 0xb3c401802d05d6 0x5065548780824f))) (q (q (w 0x3d4387876503a1 0x1fb207ac1270f32 0x14ec29b880f000e 0x6ec39641278eca) (w 0x4643a482c1114a 0x1e620a6c7650e1e 0x1c3c08c87490166 0x131c46f41198eca)) (q (w 0x205c1c2883d0e5a 0x1e643b2870f0232 0x203c29987ed078e 0x49c3c08833029a) (w 0x1d94387800101ea 0x1e0207ac0430fbe 0x203c401802d04a6 0x131c4ea41198cae)))) (q (q (q (w 0x16cc26f872d0ab2 0x1bb4244876511c2 0xa3c15f82a70566 0x1d944d18749166a) (w 0xf1c3cc8657101e 0x1e0441987ed0102 0x15ec08c853b0a66 0x3d432b884d101e)) (q (w 0x10c38787650fbe 0x11242e440f58002 0x4662b0886d1626 0xd4c3cc83590489) (w 0x3d602180f5029b 0xb41df85390b09 0x178455487811066 0x1c3c40180f50002))) (q (q (w 0xc240d8414f8086 0x1c3c07a814f0f32 0x53e021814d0086 0x2134407853911b1) (w 0x4021814f0cae 0xa543a4400181ea 0x3d606882450342 0xb7c0a7c20f063d)) (q (w 0x5be00080fb0086 0x3d40d0cb110771 0x10c000816f01eb 0x6041b3800482df) (w 0x68c08082ff0fda 0xb40688765059e 0x10c002c1431006 0x1fe40b787810002)))))) (q (q (q (q (q (w 0x12bc52a41438086 0x3043b0861d07e2 0x3064748acd13ca 0xab437681950ced) (w 0x203c3b287c91006 0x200c0c0867682df 0x6f40b741a38f92 0x2e3c060880f0346)) (q (w 0x3045cd416f81f6 0x4279816f01f6 0x1b3437640c18086 0x6f42798765055a) (w 0x13cc0b780c1027a 0x50c3cc87f90fbe 0x1bb2060c0010086 0x19dc3a481950ca2))) (q (q (w 0x1d943e488030a4a 0x203c0de80fb171e 0x68e3b2800702df 0x63c37686510e59) (w 0xa5408087f50e92 0x26c05341ad8eca 0x1c0d6880e835f 0xa62003c1a30eca)) (q (w 0x40c16b805500a2 0x1c1c187491002 0x1fb42778ac90346 0x1f7c3b287c90002) (w 0x1e643fc80c10086 0x452003c0430286 0xb343b087ab074e 0x30c5c782f911d2)))) (q (q (q (w 0x15cc13284c70bd2 0x2144085884508a6 0x99425280c305f6 0x214426384530ae6) (w 0x205c085884500ce 0x1d9400080fb000e 0x10c0a187990ff2 0x1f244018266800f)) (q (w 0x19d43f683070086 0x1c3c08043060e 0x10c3ef81430f32 0x53a003c043029a) (w 0x19e021805181f6 0x26c34c8a0f0155 0x134426f876108f2 0x2ae4c384c7099e))) (q (q (w 0x21c3b0848f0d31 0x55c0ae81350262 0x2ac27780eb0183 0x83c07d80c3171e) (w 0x1882075c22b0dda 0x29430380850ae6 0x123c24980970ec2 0x129434c87cb098e)) (q (w 0x25e05580e701be 0x131c309866b0945 0x30417889368157 0x1cb404b84ef0156) (w 0x404081818f009a 0x1d2411586ed01d6 0xec41d980670a4a 0x195c3fc87df0002))))) (q (q (q (q (w 0x83c003884d0086 0x423e879880cf 0x26d437640978086 0x19dc3a48367032a) (w 0xbd416c85251056 0x1d943e488030186 0x1d940de89b48157 0x4dc07440c18dda)) (q (w 0xcdc43e82f50266 0x304304837f05b2 0x3ec14a87f50e92 0x203c03380970156) (w 0x213402180010cae 0xd43cc4067800e 0xd2055c803060e 0x2e404440359006))) (q (q (w 0x1e0405580350f32 0x1d943e488030002 0x53403340b98086 0x10c3fc80070172) (w 0x1e6402880f4800f 0x872028c0430002 0x71434886ed052e 0x2e3c17c86690ca2)) (q (w 0x200c07d80c3019e 0x2202033c7650f92 0x12941dd84c7055e 0x15ec4078067027a) (w 0xfbc3a4836706f2 0x147446b83030a36 0xb342e782d505ae 0x402187650602)))) (q (q (q (w 0x144021812703ea 0x884026841e80cf 0xf440e283e5091e 0x128417c851d0dda) (w 0xc0416685cf0456 0x23a43b084af03ea 0x49c07d80c3171e 0x21144288453098e)) (q (w 0x205c42284c7094a 0x4021805100ce 0x1444553861e80a3 0xb3c2528301098e) (w 0x10c401802d01a2 0x19d404440678002 0x1f240338799060e 0x10c40180510f02))) (q (q (w 0xd601a879880a3 0x1f7c00380510002 0x14ec12940898086 0x19d429987ec8173) (w 0x2e43c0802d0156 0x213440180010112 0x1c0288657101e 0x2003c0430fbe)) (q (w 0x10c1a987991576 0x10c0a6800680a3 0x3400886b2800f 0x143fc4089802a) (w 0x4021805100ce 0x10c3cc80970f02 0x40218034800b 0x131c3a24005800a))))))) (q (q (q (q (q (q (w 0x129c06183d511fa 0x72c0b7403587aa 0x40c4108b8f0ff2 0x1fb402e80fb07fa) (w 0x10c0028353006a 0x1fe2028c001000e 0x144025c53d0096 0x10c0028353000e)) (q (w 0x19e18380d280a3 0x1fb418387c904cd 0xff4002835300ce 0x200c0288781000e) (w 0x18c412640518086 0x12142a2805d0206 0x23429c87f880cf 0x19c3c0802d011b))) (q (q (w 0x200c0288657101e 0xd4c00380010086 0xe343cc4005800a 0x20843fc40518c0a) (w 0x12c01a87ed0216 0x203a01ac05106a6 0xb4183808d06ba 0x1441a980350f02)) (q (w 0x10c401884d102e 0x600280070002 0xbb2002c3f100e5 0x252003c4a709ee) (w 0xd62f4824f011e 0x2da025c3dd1195 0x43d74051891a 0xc6c51e40018086)))) (q (q (q (w 0xfc44a440438d06 0x1d9430386110ec2 0x188c26780f280cf 0x41c9804280e7) (w 0x1824267861e811b 0x16442c7824f0ec2 0x19a047c8890eca 0x1f427640678ba6)) (q (w 0x141f88279058e 0x133c4f287610b8e 0x15a404780670c3e 0x222403988890726) (w 0x1c3c00088e10e5a 0x1d22039c08d0f32 0x10f4127408f96fa 0x182450e85910b1e))) (q (q (w 0x159c2b485db0c0e 0x188c033861e812b 0x129439684c71112 0x2343cc80d111c2) (w 0x16342c789ac80cf 0x19e0338072812f 0x93a039c569049d 0x29f420685690712)) (q (w 0x25430f40ab93e2 0x1f8a05bc4c70c46 0x1dcc39f80ab14b2 0x1f7c3ad878d059e) (w 0x1fb2033c00100ce 0x104c2e340438086 0x15a412e85c08183 0x3a616782e481a7))))) (q (q (q (q (w 0x2343cc80eb839a 0xe4c03380430672 0xce407440438002 0x1e343ea81cd00ce) (w 0x22c3b040438086 0x27740ab815d026a 0x194c24d800080cf 0x122c27040438086)) (q (w 0x34429b86d88117 0x3a638987f10ffa 0x17cc2e987150c39 0x1ff407485370952) (w 0x1a7a074c7e30fe2 0x12a43ea87d70a6e 0x28344f8831b0ab2 0x194c1c980e9111a))) (q (q (w 0xc6a074c0430002 0x223450680f390be 0xe4c074879d01eb 0x296400040e98002) (w 0x17cc254831a8217 0x3a608580e8822b 0x16fa093c5371671 0x223438941338b2e)) (q (w 0xce407541378636 0x1fc42548a0c81d7 0x13d409b80eb0faa 0x42c32980010726) (w 0x42c3ce40e981d2 0xe4c07480f5027b 0x2aa43fc40e98002 0x10c074879901eb)))) (q (q (q (w 0x3a612d85c88087 0x50e59f8507082e 0x225c49584ef148a 0x259a0a6c4ef148a) (w 0x15842e985d5153e 0x50c282414f8ca6 0x214450588088287 0x1f8a0b7c5610c0a)) (q (w 0x1c8439f816f11ba 0xb3c0fa88e10ee6 0xc6c254875b0fae 0x2a840a680010726) (w 0x53c2f98a490ac2 0x17cc07980430ca6 0xe4c329814f1492 0x141a079c0430002))) (q (q (w 0x176c4f28b3f01d2 0x1584311861d099e 0x2cfc12d850681d3 0x279409987608347) (w 0x176c51484d1099e 0x3a41b08809167e 0x10c12287650ac2 0x10e07987990fbe)) (q (w 0x3a630384cf0c41 0x4079849b0085 0x3ce52c87848087 0x43338113141a) (w 0x10e02187810eda 0x173c16982d103e1 0x1a6c3fe413385ce 0x202431f41ad8fe2)))))) (q (q (q (q (q (w 0x2df439187411416 0x1fc430285e511c2 0x432989330eba 0x2ac5be87408363) (w 0x6d6329875d0fe2 0x2540ddc89511f9 0x25c50e40958ca6 0x1cc42ed86071112)) (q (w 0x6d404a88510c3a 0x6c406a86530002 0x6b4263883e812b 0x2cf204bc54311fa) (w 0x9c43a081b58712 0x1f942f28b7d0a7a 0x15a404b875d0fe2 0x6b204bc6530002))) (q (q (w 0x25c42887f10a86 0x140a04ac653012a 0x25e2a181cd07aa 0x2df440486ab0e81) (w 0x6f63ae87f10e46 0x72e2a183d50e01 0x72c3f885e50379 0x6c406a80010672)) (q (w 0x131c47e4095812a 0x25c2ac86230363 0x2560858094812f 0xac43c880b711f9) (w 0x170205bc78f0ca6 0xcac127827b09f6 0x163453e84e901a6 0x2512069c65315a6)))) (q (q (q (w 0x1e3c3c881bd83ea 0x34c52c879c83a3 0x24242a180b703a2 0x404a87510f1e) (w 0x6ea04ac04307fa 0x2aa43fe40b78c0a 0x141c1fb8ae481a7 0x194c4b385db0a0a)) (q (w 0x26453941bb8ac2 0x54427181990dd2 0x2df439287431012 0x131c000875f11c2) (w 0x1414274851c82a3 0x131c2b081f5121a 0x46c0a8853d07d2 0x17d42f984ad023a))) (q (q (w 0x5341fe81bb0ca6 0x194c0a785611542 0x9c41b3894c823b 0x14f40fa8aad0f3a) (w 0x53408e87910f76 0x2542b08aa1029e 0x194c02183fd0002 0x194c05580f2812b)) (q (w 0x45be87350e9e 0x202435580f2823b 0x1c643a785e7023a 0x45be873511c2) (w 0x47629a825681e7 0x194c08e80f30ef1 0x119c0bb40f38eda 0x1a8c2cb809f0b7e))))) (q (q (q (q (w 0x52c26884cf1012 0x1dcc47087350e32 0xc6c08d8111059e 0x53c0dd8a490be6) (w 0x3cc3bb85611542 0x194c04a876d0e9e 0x10c1fe80010726 0xb9419c8096812b)) (q (w 0x7341ea88e30b9e 0x205c587821a812f 0x172c5c080970c92 0x169c471869b0b9e) (w 0x41ea85431006 0xa454b8118812f 0x141428381a304c2 0x3d42b084ef167e))) (q (q (w 0x1e643c080970fda 0x3ce02183fd012a 0x13442e185790d71 0xd8401483e1088e) (w 0x2cfc28285070346 0x3d62b083fd09de 0x1cb407a8aad0ff1 0x3cc324881711c2)) (q (w 0x1e0404b87ed0002 0x10e04a80430f32 0x2563f186830e25 0x4455786830d65) (w 0x2d6a04bc00d002a 0x56a079c7d50d06 0x66446d8225005e 0xa840e6818d09c6)))) (q (q (q (w 0x1a0c38640f58a82 0x3cc07a81198fba 0x406880d70192 0x5ac3a1411d894a) (w 0xb3c3b9812102a6 0x1ba403e81a9014a 0x12a412f826b134a 0x1ff438386cb13e2)) (q (w 0x52e00087f70fae 0x34c4f88559024d 0x73406880c30296 0x54a0a5c00114b2) (w 0x1b2c4f880bd04d6 0x1fc20a6c6050bca 0x1d040ce814d14b2 0x52c5ad82cf0ee6))) (q (q (w 0x52e06184f10002 0x133c08e84a501d6 0x1d020a7c043098e 0x1eac16787730716) (w 0x274c3f888090bca 0x12940a5814f0eba 0x131c26784d1023a 0x29a08ec0430002)) (q (w 0x296408e414b891e 0x150436c411d8002 0x5463338000829f 0x53e0a8814f0231) (w 0x7340a7833905d9 0x1a0c1938704829f 0x10c0a787d50f72 0x49c3fe414f827e)))))))) (q (q (q (q (q (q (q (w 0x188c30f85590c0a 0xce4453415b839a 0x15e42d7415b82b6 0x281c26d838b11e6) (w 0x20242ac842f0866 0x179430f861b0f16 0x1fc4150853b0c0a 0x56c3ae87eb0fca)) (q (w 0x15642d7415b8002 0x14ec2bd82a10c36 0x15ec34287eb0002 0x56c58b87eb0fca) (w 0x53e08e8043029e 0x136c0b8816902a9 0x3d20adc8f315ee 0x34406480d709fe))) (q (q (w 0x1c020b4c0010a82 0x5a419c80f5093e 0x407981190a82 0x3ce06480d701a2) (w 0x204c3fe85410d3d 0x188c30f85590c0a 0x4740a780f301d6 0x2f442c40eb8086)) (q (w 0x1d0431c8ac502ce 0xb3c3b98a0702b6 0x1e2c217843308ae 0x1fc430285e50c36) (w 0x13c406180eb16b6 0x408e814f01e6 0xce438040eb8086 0x452c80ea81e7)))) (q (q (q (w 0x133c268809681d7 0x3ac58b8b5e812f 0x1a0c554872481eb 0x3d406a8b590e42) (w 0x168447940eb81d6 0x2b14084885881eb 0xe2c05e88f302aa 0x1e2c40484570866)) (q (w 0x220c0dc861f0c36 0x17dc16787730e6a 0x179442586f90226 0x1d3c00087850c0a) (w 0x1dd404684f1027e 0x2343bc8533039e 0x1ddc3b8877b0eea 0x104438c408d8efe))) (q (q (w 0xe2c3d5408d811a 0x13440a686a31012 0x4762f2874f099e 0x115c21980bd02a9) (w 0x179408e861b0f16 0x26f43c2411d8c0a 0x1dcc39a8883023a 0x1dfc16787190002)) (q (w 0x1be4341877909e2 0x23406180d101aa 0x23602180eb0eea 0x29409a809b1359) (w 0x15cc042825f02b2 0x9f416440eb833e 0x21c2b880af014e 0x29e0cf80eb0926))))) (q (q (q (q (w 0x93c24e8085035d 0x26b2057c19f1426 0x9fc2ce80ad0926 0x182450e80af0516) (w 0x29c07486210bb6 0x2053c76b033e 0x2c5c49240eb8cca 0x236a08ec08d0216)) (q (w 0x2d1c172414d83de 0xb3c0e689ab0cd2 0x63406480d7029a 0x566405814f8002) (w 0x29643238929124a 0x4760468001023a 0x4740adc10b0f09 0x2bc2046c08d0c8e))) (q (q (w 0x454446411d8ad6 0xe4c3ee88130bca 0x82c30f41158002 0x25604a80d282d3) (w 0x64c45b859f0de5 0x34e2f285f30952 0x34c25284c702d1 0x415080950c0a)) (q (w 0x1f8a069c11501d6 0x23402180d30f2a 0x2d409683da81a7 0xcec00d84a70006) (w 0x2c04167877311c2 0xe1d084a50996 0xc416839505cd 0xb3c15087d11356)))) (q (q (q (w 0x406986471252 0x2d5a001c08d09e6 0x4da00dc7dd0806 0x186a05ac5f30952) (w 0x222069c56b09a2 0xd12044c4d509ae 0x1cfc06980890d02 0xb3c3b980b50e42)) (q (w 0x35406880010726 0x34404a85e50c0a 0xb92044c003011a 0xda45a38691038e) (w 0x26ac33482ff06da 0x22432382cf1016 0xc06b80c9031a 0x212c08940038002))) (q (q (w 0x1e1432385e50be6 0xcc452540038006 0xe08580028113 0x1eac4c6884f0c3d) (w 0xe841b38339068a 0x65c2f286050932 0x17cc42f86fb011b 0x179402187970542)) (q (w 0x4001876d0f3a 0x41c98a04812b 0x4f204ac003012a 0xe00180950c8e) (w 0x1c340cb805d020d 0x154c26a86c8812b 0x23843a3872b01a6 0x46c088859916fa)))))) (q (q (q (q (q (w 0x444b8a4b111a 0x4ca05ac6050ec6 0x131c1eb861f0672 0xfa43be84a5094e) (w 0x25405a87f70a7a 0x1ffc3e288130c0a 0x25649980010fd6 0x16dc2ac875713e1)) (q (w 0xa842a289330fe2 0x1482083c001090a 0x45652581138af2 0x42428545020e) (w 0x13243be8548820f 0x24cc0b9857d0996 0x1d0a08dc001031a 0xd9c1c5839d0316))) (q (q (w 0x27c447983391012 0x2c0c3fe87250ebe 0x16d42ac85790236 0xa8447081070b6e) (w 0x404a8545090a 0x2dc19c81ca812b 0x2d640980b50fd6 0x41e29e87a104e1)) (q (w 0x2d5c2f280b50fee 0x5643f840b59026 0xf5407980b6825b 0x103440440b78a8a) (w 0x1d04099cadd01e7 0x137c51f8181098e 0x2dc391875d09ca 0x121406a80c3025a)))) (q (q (q (w 0x12142a281150002 0x41c3f241378002 0x15140d685e5016e 0x127c20340b7826e) (w 0x41e242817307d2 0x4f64f885590b6d 0xd143d584d5149d 0x1d0c09e88090716)) (q (w 0x1d7c30280d316fa 0x41c58187fd0e4a 0x12141508137016e 0x25406a80b50a8a) (w 0x3cc30f40958002 0x28fc2638735016b 0x1c64302874f09be 0x2de000848511c2))) (q (q (w 0xa742be82d110e1 0x16dc2d682e704da 0x187c2ac83391012 0x131c26584c90c36) (w 0x1de40b98539020e 0x1dc43a7877b016e 0x121447087190c0a 0x2543bf87850002)) (q (w 0x2de3d580f4812b 0x252079c55913d5 0x45400040958216 0x46c2db40f59252) (w 0x4150854515fe 0x1fc407a87fd090a 0x24a424285451266 0x292c09640f58c8e))))) (q (q (q (q (w 0x45408387fc822b 0xa8407a8aff0af2 0x191c00089290a8a 0x56a07ac0950216) (w 0x25607a80950c8e 0x5cc26380f3105d 0x1e5c00084850a8a 0x10c00180950eda)) (q (w 0x10ac4e140958216 0x1d8437381f711c2 0x18143b2811d081a 0x3ce2778a6d0bd2) (w 0x134428389df0a09 0x93a07ac613099e 0x2c5c3f641158412 0x46e04a87990f02))) (q (q (w 0x2e943738af50229 0x18840c1856d0ad6 0x29b407a86050eca 0x2cfa07ac19d09de) (w 0x3d607a861506c2 0x13bc07986670e1e 0x238439687df0236 0x23c04a80010f32)) (q (w 0x3ce04a80010f32 0x1344249808708b1 0x1e62043c56b07ba 0x25407987f90282) (w 0x53a079c095102e 0x46e40781159006 0x29b44ee80f509f1 0x46c3f6808f09de)))) (q (q (q (w 0x205c00087810086 0x35439680d10e1e 0xe82047c0950f32 0x188437683390332) (w 0x1b9c4ee856b010e 0x87207ac60509ae 0x88a08dc1f505c6 0x46c1d0819900be)) (q (w 0x7d405d865f0cde 0x23c3fc853b059e 0x10c40782a10f92 0x35c3ef87810002) (w 0x1e6407980d10192 0x203a02fc10b012a 0x402f804303fa 0xf32047c0950f32))) (q (q (w 0x54a05fc0bf0982 0x4a405e8ba5003a 0x15640ce80e90246 0x12145be89eb0e92) (w 0x4543f684ef0956 0x1e0402f854507fa 0x1c3c0618043101e 0x23c06a872d01a2)) (q (w 0x205c2f486050f32 0x41c98095063a 0x2e9400e816681d3 0x2bd409181290c2e) (w 0x2df43a4819d081a 0x202430283fd0956 0x1c3c06180e90eca 0xc7406a872d01a2))))))) (q (q (q (q (q (q (w 0x1e6402f808f102e 0x760008393012a 0x1fe44078545020d 0x17c3c08043003a) (w 0x74a00ec095011e 0x10e04f809d0516 0x36202fc3191395 0xc1c5c3409d831a)) (q (w 0x3a61a4887681b3 0xf1a079c64916e9 0x2ca45434107861a 0x46e18683ce822b) (w 0x2b2a08ec9f513c1 0x191c055412d834a 0x4de324816e8157 0xdca021c2830085))) (q (q (w 0x19242ff413d80fe 0x5160cf81448283 0x13120a7c30f1209 0xd1452841598bba) (w 0x59e1af88d482b7 0x4a0b4c19f0569 0xc4c096401381b6 0x4b6031814481b7)) (q (w 0x167a0a2c38b02b1 0x179c52441598c8e 0x5ac446881282d7 0x5c61888a5e82df) (w 0x1f8c0b886650e25 0x85c47641738002 0x12341f88501000a 0x12b40e180ab09b6)))) (q (q (q (w 0x18145068ad314e2 0x1d9a055c98d0c8e 0x2aa0c1c6470c0a 0x1814538861f096e) (w 0x30454440ab8c8e 0x2ac461828104f6 0x2b4c53e84ad0386 0xc443238a0d0b1a)) (q (w 0x464529872a8157 0x5bc0c186470156 0x46626b88ba8183 0xe820b7c6470dfd) (w 0x1bd20d1c339032e 0x133453588c3081a 0x40d186f30dee 0xc440c1816f0347))) (q (q (w 0x28f400082a10c8e 0x3060b980c10c8e 0x187c16c8a110d91 0x6fc461824f131a) (w 0x191c30285e70a1e 0xf2c4ff416f95a6 0x54006843d0307 0x13bc47480d30022)) (q (w 0x704197824e835b 0x12dc25c81f710c6 0x179c4c6861f09a6 0x287c2cd86470c0a) (w 0x191c56481a309de 0x6b4277888d0622 0x16642cd816f0542 0x5cc3028647143e))))) (q (q (q (q (w 0x30427984ef1592 0x1be2060c5e70002 0x3043ba81710cca 0x17408140c18002) (w 0xff43e384a682df 0x162419841738182 0x59c22a819d03ca 0x68e525831102d6)) (q (w 0x121452585450225 0x1c4c188816b1026 0x304000817302de 0x223418884ac8227) (w 0x44c0b9c647112e 0x1e12089c0c107fa 0x3041fe811302e6 0x24a42fd40c1812a))) (q (q (w 0x5ce0e2821c8227 0x6b61af80e310b5 0x64c105817311a5 0x14ec15081ad0e62) (w 0x12a418886c50226 0x7d43f180eb0e26 0x17544c441138002 0xb3418041af9492)) (q (w 0xd7c07181b99516 0x5bc38981f512d2 0x44e3fe87850226 0x131c266887f0de5) (w 0x181432384a502df 0x2634177850c8377 0x2aba0dfc56b07ba 0x6ea0e0c4d709aa)))) (q (q (q (w 0x254060811301d6 0x6ec188888c8377 0x30604a80c10226 0x93a089c36f1299) (w 0x6ee2e485bf04fe 0x3020e1c31106c9 0x2b240dd40c18216 0x70a0ddc5db091a)) (q (w 0x6b452441c78ca6 0x73e52e862c8397 0x4620e8c6670f39 0x202430f8b0b0b32) (w 0x1dcc37986f5081a 0xb3c47086050c8e 0x3ac37d87130dee 0x30418c80010bce))) (q (q (w 0x1c3429987048233 0x1bcc37a814102b2 0x23842f280750ee6 0x1c0c3848707059e) (w 0x46407586fb0e26 0x46606080010632 0x22343f186e10e25 0x162c3a641d38bce)) (q (w 0x20f3c7e30e26 0x79c0a341d183a2 0xb3c07588e10ee6 0x30408c888d0f3a) (w 0x182403941198002 0x1ce404861f0c46 0x4620a3c1d9049d 0x14cc49241198216)))))) (q (q (q (q (q (w 0x71c0e181071026 0x3ac0e987130ffa 0x1dac40587e3007e 0x4641878a1705be) (w 0xb8208cc10b0182 0x1d20e3c5e50c8e 0x74e40588130a7e 0x1c4a0f5c001111a)) (q (w 0x7c61fe81c7838e 0x202c019853500e9 0xc640f5888d0ca6 0x464075800103e2) (w 0xc640e341eb8182 0x7f440941c787fa 0x22343ce87f1035e 0x3ac1fe8001038e))) (q (q (w 0x3ae0f580c10232 0x71e3c8816b0f2d 0x1c32075c10b01d5 0x25644a787070a72) (w 0x1aba0f5c3fd095a 0x2c0c52441f1956a 0x202c03a81d30a6a 0x45c25641d38002)) (q (w 0x58c4db82f30bf2 0x7de18780f903ba 0x7c20e9c1d30fe1 0x53c07280dd022e) (w 0x1f942f3895912b6 0x1faa06ec75d061e 0x37429c895f0396 0x1f9c03a866503d6)))) (q (q (q (w 0xc3c1fe81f71266 0x30408c80eb0002 0x2f609a80bc8183 0x1e6406081510e1d) (w 0x19241fd40e58182 0xdb4050800681d7 0x1f2416782ff06d2 0x296440b80eb101e)) (q (w 0x200c04785570f32 0x1f7a050c0010182 0x28606080a11266 0x1294263887b000d) (w 0x14040638640800f 0x1c2ab40c78b26 0x181406088030002 0x203c52c88170c92))) (q (q (w 0x155c05087f90a66 0x1e640008803011e 0x2bbc28240078182 0x27740ab40a18ad6) (w 0xd8c5d2859901c2 0xd3405086e70412 0x17a40ec80bd006a 0x18140ce876509de)) (q (w 0x192415b89dc8143 0x2ef205ec7650e76 0x21e37380f5010e 0x258c0ec81750f95) (w 0xff431540f58baa 0x1fe405d820f0f92 0x57c08588170142 0x238439680070fda))))) (q (q (q (q (w 0x416780e5011e 0x1f7a08bc0c10f32 0x2f440781170a72 0x42c40b80a10ff2) (w 0x238439680070fda 0x23c2ab80e50f32 0x1e06088030002 0x1c3a48b7d0f31)) (q (w 0x2003c0c10002 0x396060808f88ca 0xd7c40d88d500d5 0x3e4466827480d7) (w 0x45e27781dd16c2 0x19243028bb70949 0x30400380e5101e 0x135c2cc84768233))) (q (q (w 0x1334542872c82a3 0x1c06084a5098e 0x4ea0bac4f301ca 0x1d84074809f0716) (w 0x4c22b81350ada 0x5740ab86210412 0x38c1af819d010e 0x1d9426384cd0e5a)) (q (w 0x4e419b40138c0a 0x93c3b0838905b2 0x29b4564804b1186 0x18143b284ef15ea) (w 0x123c0a48864813f 0x1f40ce89dd0136 0x15ac0a280e88273 0x7943108b2105f2)))) (q (q (q (w 0x2e941af819d01c6 0x131c26680130e5a 0x1294009c6050eca 0x39400381750fda) (w 0x4332870f0232 0x2a543a4413b8182 0xa84060813b028b 0x1e043ef80010232)) (q (w 0xb343b9413b8182 0xd7c21d8a230e92 0x211c25284cd0e5a 0x410786650e1e) (w 0x4ee09d80c1000e 0x27ac26f835f10d5 0x151406581930e5a 0x2a120a4c4850002))) (q (q (w 0x23dc47e872d098e 0x524003415789e6 0x46409d80e50c0a 0x27ea0bac0c10f02) (w 0x24d422e80350696 0x1fb43fc81dd09de 0x5d42ab853f0a72 0x200c08c813b07fa)) (q (w 0x1c00080c10eca 0xb6401a400781ca 0x1fb408b87f8806b 0x3061fe853f0a72) (w 0x1402882790975 0x396004800d00a3 0x108208bca591359 0x239c00280510076))))))))) (q (q (q (q (q (q (q (q (w 0x1624680e507c6 0x2434210804d0209 0x13ac21a851d07ca 0x1ff43f881f50a6e) (w 0x1452c87851016 0x23a408b845b091a 0x65c329818d13de 0x296439840058002)) (q (w 0x279c0dd403b819a 0x1408b89670ac2 0xec1af89ef11d2 0x1c4a002c6530002) (w 0x4002805194b2 0x1452c876a800b 0x127c3a240058002 0x150406184e3098e))) (q (q (w 0x289a08cc001032e 0x93c007860905b2 0x45c473859d13fe 0x13bc5258ac90096) (w 0x23a43b580c314c6 0x204c2f881190fe2 0x296401d835f0f0a 0x10d2007c001000a)) (q (w 0x25dc27183010b9e 0x3c3fe81f50a76 0x1e144058197031a 0x40028a591026) (w 0x13442ce8116801f 0x1bc405380af099e 0x2874082804d00b2 0x1e143b5803b032e)))) (q (q (q (w 0x12e000839314b2 0x12c053c2eb0ff9 0x1d343c2803b06be 0x12e0008a590ee6) (w 0x29c1fa82051261 0x78c0f2824f0d8e 0xb342ef82d90096 0x3c46a82f505f6)) (q (w 0xd7c52c87850ed6 0x400280c30076 0x3e0858712800b 0xff40038003000a) (w 0x7c0148426800b 0x187417c856903d2 0x174c2ec848d12ce 0x27bc47485f3022e))) (q (q (w 0xec1af80c30ca6 0x12e0cb86768053 0x1e1440586771025 0x40cb802914b2) (w 0x14001800f031a 0x412001c00707fa 0x29643c287e300ba 0x40288001032e)) (q (w 0xd7c0dc40038006 0x145108730800b 0x30c3c287fd03ea 0x452c81710002) (w 0x3e0018007012a 0x53446d8663168d 0x23f435d8b828053 0x1ff43e387f10a7a))))) (q (q (q (q (w 0xc44329816b035e 0x81c398405d8fc6 0x6740d8892e814f 0x2a2c16687730e9a) (w 0x1fc447b873106be 0x2be00087e30622 0x1ff43b981a30e99 0x1454581f5059a)) (q (w 0x29c000839306be 0x1f8c02e8813015e 0x42c00080c30f0a 0x1c001800f012a) (w 0x231c3994003811e 0x10f400680150022 0x179445d85930b2a 0x135c21e40058c8e))) (q (q (w 0x57c355800501d2 0x191c47489db0bca 0x2c1e6400593de 0xb3417c85e303d2) (w 0x145b5836705fe 0x1794302835f11d2 0x22a002c9db0c8e 0x1184356898f088a)) (q (w 0x1c9434384eb0a6e 0x274411587270e46 0x3e0c68197019a 0x230c26a84d313b1) (w 0x191c3028b73166e 0x562f286ab13b6 0x17637b80cd0e2d 0x22cc00781f50e0d)))) (q (q (q (w 0x1402e80151732 0xff452480ab09e2 0x42d385e50186 0x225c2788004801f) (w 0x1c0a002c647095a 0x560b7870511fa 0x1c8439181bd0e49 0x225c0028015019a)) (q (w 0x1814061800f095a 0x440c140058c8e 0x362f28a6d001a 0x17940068681016d) (w 0x177c16d82e10c8e 0x90413282f9059a 0x21444c686cb047e 0x1794061835f11d2))) (q (q (w 0x1caa006c0050c8e 0x3e06687270096 0x29843794011831a 0x4323860502de) (w 0x4002800d0022 0x12b42ca88c8800b 0x17cc02e89510a1a 0x14bc1e2834b05de)) (q (w 0x1794302856112ce 0x248c000400d8c8e 0x191c302887f098e 0x1bd426b85308023) (w 0x4437b8aaf1752 0x23a443f80d3098e 0x191c2f280010c0a 0x14c40df81c08023)))))) (q (q (q (q (q (w 0x29ac3818b99111a 0x1bcc38681930196 0x4402e800f02de 0x1c002800d031a) (w 0x189400e80010c0a 0x1600186470bca 0xbea006c34b0485 0x230c127885104ca)) (q (w 0x19ec002400f9652 0x191c2f28625003a 0x28dc43f40058006 0x33438c86470c0a) (w 0x400386f9032e 0x140018625003a 0x742f286470cf6 0xfca002c0030c4a))) (q (q (w 0x1eac166800f0716 0x1d84598887d001a 0x222447481e90642 0xd7c4dd864913b6) (w 0x740008393171e 0x3600380c30c4a 0x200c006804b101d 0x43c0870f0f92)) (q (w 0x3600280070006 0x341e28677101d 0x1c3878b8f032e 0xc312801d0002) (w 0x143c087c91006 0x3a43738b54801b 0x49c3fc400f8eca 0x1f7c0e281e901ca)))) (q (q (q (w 0x1dcc16688fd05f2 0x15642c9800f0e92 0x2edc474885113ba 0x19244ed888913b2) (w 0x1fb430280070186 0x741af80010f02 0x55c3ef40118c4a 0x2140a9816d0272)) (q (w 0x19141b382870dda 0x17a457a859901d2 0x6741af87650c0a 0x25d200ac9dd09ae) (w 0x146a025c4d70716 0x176302863b0af2 0x11a40be81110839 0x22e26b864508ea))) (q (q (w 0x253437683e508ed 0x22c1b38635050e 0x12c07481e100ba 0x6741af87650c0a) (w 0xbe2025c7f909ae 0xf4402585d902e6 0x13ac47e87df0942 0x277400a87f903ea)) (q (w 0xd7c3f68a85098e 0x1c0618625003a 0x203c4ca80010542 0x1e04001800d0022) (w 0x203c1508145000a 0x143c080030022 0x140008baf0002 0x29f414087e88023))))) (q (q (q (q (w 0x12e25b8640802b 0x16fc3ef827b13ca 0x1762ca853d0b82 0x1704269827b0095) (w 0xf14514856116e6 0x18144b388c30b2a 0x278c2e2404b8c92 0x1b9c22684490a16)) (q (w 0x1aac1c585d50c82 0x1f7c1f481130e92 0x1fe40fa805d0096 0x28a44618595002a) (w 0x1814324856112ce 0x27a00ac7650002 0x5243ef404b810e 0x5440786050096))) (q (q (w 0x7400080050f02 0x12e00880030c4a 0x19c042809b0295 0xf7c0f28b4480bb) (w 0xe2c04c817d174a 0x1bb403e805d01d2 0x1d9404384e30332 0x2a543a4819d06be)) (q (w 0x1c0618625003a 0x440787810542 0x15c16b809c80bb 0x1c47a830100a6) (w 0x14e0fa82df0002 0x14c3ef801300b9 0x3ec09f804b0ff2 0xa840068a950e92)))) (q (q (q (w 0x1e040088015101e 0x40018625003a 0xfbc4a54003800a 0xc5d7400d8176) (w 0x287a001c001000a 0x1e72002c4ef0b32 0x744389401186ee 0x2cdc26b89e88027)) (q (w 0x27c44c684cf0ad2 0x65c3a881b300e6 0xc505814101a2 0x1c000839316b2) (w 0x54200ac5e50c0a 0x760998b0b11ce 0xa1c24c86f70da6 0x45ab8b590186))) (q (q (w 0xa1c24c86d28097 0x2d5c5ac804b033e 0x3443c8404b8002 0x1c00a804b02ca) (w 0x12e00185e50be6 0x1d431b80d10f25 0xc061850f0a66 0x1c5ad800116b2)) (q (w 0x1b3c098815280a7 0x133c4c0826b02d2 0x4cc09e89f10d96 0x1b74206819f1012) (w 0x7202bc7510f22 0x1bdc0b286d3033e 0xa3c152805701a2 0x765ab8b590186))))))) (q (q (q (q (q (q (w 0x3440cb87930451 0x59404b80b480af 0xdb43d580570dee 0x74025836706d2) (w 0x542f98b5700a6 0x63400986050bca 0xc000800716b2 0x1c4c068879c8027)) (q (w 0x4e00380130c8e 0x11ba00ac1990735 0x1fc09e89af07c6 0x281200ec495033e) (w 0x42c009404b81a2 0x1c0c068878c8027 0x225a009c0070026 0x2d5c3c880538ca6))) (q (q (w 0x1e4c01f853f0a6a 0x1c1a02ec003000e 0x14fc29a8b5700a6 0x174068870900ea) (w 0x2d6c00983fd095a 0x4e0008003000e 0xe6c1a0832505fd 0x14c1b4805680a7)) (q (w 0x6c046829d0526 0x12c0e885e5026e 0xff41c98b59027e 0x1d443c48001032e) (w 0x6e00380d10f26 0x191c025c04b0f39 0xe4c00380d10036 0x564028401b8002)))) (q (q (q (w 0x40038b590036 0x14e2f288488037 0x144025c0d10095 0x4c00d84ad00a6) (w 0x4e00380010726 0x4bc03080a30969 0x240432f86790cde 0x22cc50a8161005e)) (q (w 0xdbc3b982d5030a 0x22dc5ac813f041e 0x2d0c06280cf0002 0x34400187890026) (w 0x2df437d401b800e 0x1c0098b430002 0x4c1fe801a8027 0x12b4029804a8037))) (q (q (w 0xe4c00380130036 0x2df40f340138002 0x407d80070022 0x4c330864707fa) (w 0x6e0008a590006 0x1e443ce89bd0f2d 0x297c32386530036 0xc00983190cc2)) (q (w 0x22343f1401b8002 0x6bc29c8812805f 0x202c01981d300ea 0xc64017800101f6) (w 0x8ea019c319111a 0x11a40ef80a90596 0x76423a86c70b3a 0x256408780ef06a2))))) (q (q (q (q (w 0x2245c484ef1496 0x1d3429c819d0ffa 0x202c0e98b7d00ea 0x191c32989290022) (w 0x1c061802f0066 0xe4c00180130632 0x46085801b0002 0x6bc0e385350f1d)) (q (w 0x1e3a019c78d0b4e 0x14e429f8791039e 0x1e741b880330f2e 0x1e4c01f878d111a) (w 0x4c18c801b0022 0x592008c0010006 0xd7c5c9803b14b6 0x253c524816b14c6))) (q (q (w 0x1c061830f0ca6 0xc0088001142e 0x1fc429987fc8027 0xbec36381dd0406) (w 0xd7c0b3803f1036 0x30c5c9880b1026 0x285c18782df000e 0x4c52c80030022)) (q (w 0x1b41e440138002 0x28e43db80f907be 0x4c52c802e8037 0x40018011061e) (w 0x7dc52c81d28027 0xff425687b50002 0xc008830f0026 0x214c5a789fc8027)))) (q (q (q (w 0x41c092843f03b6 0x2ca425481710102 0x6b444e402f861e 0x2272019c0011492) (w 0x1f5c2f3814f1072 0x1f5401987dd0a66 0xbc3ec81f7007e 0xc1878b2905be)) (q (w 0x400880070186 0x14d401f402f8026 0x1c9c39287230067 0x5ac52481ad1442) (w 0xff40fb830f05be 0x11540d688388077 0xec1c989210fee 0x12e000830f07fa))) (q (q (w 0x1c9c2f38839029d 0x14fc47b82510fe6 0x30c59480dd0096 0xc3c1fe81f7000e) (w 0xc0088013005e 0x1ffc01987ea8097 0xdc416f804b146a 0xff40fb81d30076)) (q (w 0x4009802f061e 0x460018011142e 0x1f7c3fc80eb08c9 0x416787730e92) (w 0x1b9c06340138022 0x2024039888913ba 0x1902017c6490eca 0x19242ca838b072e)))))) (q (q (q (q (q (w 0x74376402f805e 0x1d941cc828f002a 0x1d24017881706e2 0x35439682cf0ee6) (w 0x1c00180010186 0x13cc2a340158022 0x1adc17e8b47002a 0x143c05d81b70cd2)) (q (w 0x1f2410785a70026 0x3243ef8803005a 0xc00082cf01ae 0x560088013800e) (w 0x1d9409e8b770dd9 0x15cc4ea401d901e 0x20242cc806713ba 0x743738af50c8a))) (q (q (w 0x1d9400182ff06ce 0x1c3c0ce85e90c0a 0xb3c3b9874901a2 0x4406a872d0002) (w 0xc05080070186 0x416787730e92 0x34438780d50e5a 0x7600880070f32)) (q (w 0x258c1ef8b690845 0x154c5d2811101e2 0x18140ce80810eca 0x1b4409880f4805f) (w 0x824588817902fa 0x1fb4043802f0106 0x181400e87f90a66 0x200c01687650186)))) (q (q (q (w 0xb3c3b98749033a 0x35439680030002 0x1c3cc80d10e1e 0x542328011101e) (w 0x443cc87df0002 0x440098798802b 0x2e240bd8ba48027 0x14cc0ce87ed15be)) (q (w 0x743b987f90e92 0xb400080c3059e 0x35439688030006 0x1c3cc80d10e1e) (w 0x4c0ff8011101e 0x1f7c0008799002a 0x1efc17c40138022 0x2954007822d08d6))) (q (q (w 0x21444f285930a02 0x192407984cf13ba 0x205c4ec83c513b6 0x2e3c2578a5906be) (w 0x83c00380c3108e 0xc00083930eca 0x3e00980110fbe 0xd7c095881b07c5)) (q (w 0x3cc3248b8f095e 0xaac04940158eca 0x169c0008649002a 0x1d94401800f0036) (w 0xc00980110fbe 0x423280070186 0x13c376400f8022 0x131c519819f020a))))) (q (q (q (q (w 0x30c56784e30d0e 0x1c5c787c91006 0x1c3c52c8817032e 0x4001820f108e) (w 0xa4c34940158022 0x2a5456782d5053a 0xe2c0a3401d8ee6 0xbe40ad85df05b2)) (q (w 0x1d2400a81dd010e 0xd7c52c8817003a 0x211c3878b8f032e 0x1f2410780070186) (w 0x200c00180010eca 0xbd200ac0110fbe 0x1ac100859b1052 0x1d9400d811506be))) (q (q (w 0x1fb429987f9175e 0x3c40780150036 0x1c06187df0026 0xc01680010eca) (w 0x2222007c0111006 0x29c420686e71012 0x2f43f685350ff2 0x296440b86050c92)) (q (w 0x43b28b7d0e92 0x3c4018003005a 0x4400380d50e5a 0x46c05e8b8e8027) (w 0x19245db88fd0fda 0x1e6408588170c0a 0x4400180070026 0x2842324013801e)))) (q (q (q (w 0x1fb40008b7d0e92 0x203c29c87f90a7e 0xc016800f0026 0x1c3c06a872d1006) (w 0x44003879901a2 0x205c01a82f8802b 0x211c5c78a5906be 0x76400a80c103ba)) (q (w 0x14e43f687f909de 0x3c009880f0a7e 0x1d9410780070186 0x200c001802d0002) (w 0x9ec12740018022 0x10bc21984da8007 0x3e1838b9c800f 0x19fa008c063023d))) (q (q (w 0x1aca009c19b1202 0x111c282401580de 0x247200dc4970896 0x7bc16e401d857e) (w 0x149c02484ba805b 0xa044ae402f8a52 0x360fd800c8067 0x1dc36b80ef002d)) (q (w 0x3bc00a401780fa 0xe400b873f0dca 0x230200ac1290246 0x24fc08e40178042) (w 0x19641b24021860e 0xa1424e4035862e 0x1b0201cc52d0a4e 0x66414f403b8002)))))))) (q (q (q (q (q (w 0x12e032889a8093 0xe0c04c83550039 0x7c01181d7014a 0x1a44ff401d857e) (w 0x554196815c803f 0x13e03b84268047 0x127402d803d1141 0x17c431980390cb6)) (q (w 0x1e6a01ec4710bce 0x8fc01740518002 0xfe4283846d0aea 0x11c40683df139a) (w 0x2e00584ef003e 0x93a017c0e10241 0x121429040538512 0x171c134805280af))) (q (q (w 0x1c2029c32b0b92 0x113c00b405b857e 0x5e0ef85070a12 0x1762f2896d1439) (w 0x28aa030c0bf0669 0x1a943c140638922 0xcac12e800280cb 0x1ec18c82c28007)) (q (w 0xfe423589f280cf 0x37c073803a80d3 0x1e0c02b87e080d7 0x114452240579022) (w 0x2dec522406f88ae 0x179c4b583f507ba 0x3c4008407189de 0x1ce32688968023)))) (q (q (q (w 0x14a007c34f001d 0x7744c940038006 0xf02029c4ef16c2 0x984015407d8cb2) (w 0x1124223802302ba 0x15406781028047 0x404472881c8057 0xf0c204405581a2)) (q (w 0xbe03b802e8107 0x1bba03bc1310d81 0x13403f8105032a 0xb0418983bc810b) (w 0xbc03b8178810f 0x1bc011402f833a 0x12fc00583df009e 0x17e40178109021a))) (q (q (w 0x2e254819d0d8a 0x1a0c44286351151 0x1cba011c58d0952 0x60409a802f960a) (w 0x8c0be817f0e22 0x28ec00f852d0082 0x17944b5807107ea 0x13bc40a80051496)) (q (w 0x13942648a42803f 0x248c0cb810113a2 0x1cbc470879a8047 0x1c44254800b0d8a) (w 0x1f34403801f0046 0x292c2c688110bca 0x2e3c187b1102a 0x18d424c86830e21))))) (q (q (w 0x1ec4150800b06ce 0x292c2c688110f06 0x1f8440a840f102a 0x15bc1ee8a448017) (w 0x1da4346860b1476 0xe4c18d401f800a 0x104074802e8083 0x1a0c3888769032e)) (w 0x15bc2f286330bea 0x135451d83dd148a 0x166c3f0801f0016 0xbe40a80051496)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,253),(1,9445818447611515347106),(2,1148554809681158351),(3,14966956190),(5,5172638446277362942887847202644040),(6,6980165639),(7,869294245831614633),(8,55616491376532992417734791),(9,10967429121153300227971513149017866244),(10,534845713462633787397194891280),(11,76171182104325590422462597),(12,141298586435688),(13,8855468603954093998280),(14,32071357780151774787145731236846248069),(15,631425591623566710154932592814),(16,7121258459653295325332),(17,4169441578507106066457),(20,18777495625963761391853148345422987268),(21,2751668229),(22,262463237744544753136515039236),(23,631425590885606840574688165953),(24,7121280983148990349448),(25,9445602261634188107936),(26,1121528811856863385),(28,76775866424604137023455430),(29,9798992004),(30,349852148927506240060309620129346600108201),(31,92915846938676),(33,74357461319985226751139983),(36,35738154770449),(37,8523224521153614848135),(40,1474612),(41,8523427196331791556740),(42,9445602264932789166105),(43,76171181973689310424924225),(45,7121271967703062683781),(46,9445881520549441364158),(47,9187383865151929393302),(48,628949711360424898034364817563),(49,9445818459157327061168),(50,1135044007710490648),(51,9187564009137426866321),(52,77078245480464937515466886),(53,99516339626118),(57,1148554810352263384),(58,92915846938689),(62,1121531563320287413),(65,2150192936718957386241499688140806),(66,1135017618358476825),(67,77380144655278988214927513),(89,8523259935),(92,69826572509225),(108,8449478080004202184840),(109,77378373745318368619258009),(116,77075699505508196780597405),(123,85772108734599),(126,1134995627454963740),(138,6789217066326523355284),(150,5213210680429446580833147017109639),(161,5192893616968836165804704277102760),(177,9445854487954010316969),(208,9445602263833815285813),(218,1148522919883980959),(219,1842008535035191302),(225,1153058407294869657),(262,126455515504774),(265,238718270792998932),(275,572014334193557566),(277,2751668241),(289,8412562077158187901096),(291,1121531560635859097),(293,77378373727300121617735825),(305,125355601207437),(311,1135013219775225909),(313,468430992672546863),(326,77378373727310567179542673),(328,14610330271413866733609),(333,57181517684813),(337,5841613759645180657457954581348376),(350,9445818463005818855569),(373,6912622633),(409,1144046262788087982),(420,851279847053607069),(434,1153058407294894233),(437,72845455238512379174199438),(449,869299742987010207),(455,1842008532686258180),(480,1153058410314866869),(493,11953940561512800755716),(496,112163609419908),(508,113263121064070),(534,15053020595190753755202),(544,1837537925454864445),(574,3557105689),(607,1134994527540666500),(627,138555177230401),(656,4169459613797343305769),(658,1040415),(663,140204444623032),(680,572019282063188006),(686,1639371844329504817),(687,62128581189649),(689,1085493418036633764),(699,77380550699847784177467564),(721,1144045712428294318),(722,1144045712428351662),(725,16912711733),(734,636377351706831180215142916232),(769,1783494729926393914),(774,9187383865151929393300),(775,224307217989731),(800,1153061708313116862),(801,16913006719),(807,140204444229813),(816,1153058407294771353),(818,4362280980),(819,4362510361),(820,1823994134176776196),(833,1153058409308299417),(837,1135016517638963332),(840,1819512527466643500),(864,138548264091780),(865,69217792390001096586739844),(866,1121531561642467481),(880,1121531560635736217),(911,8523301086745326813319),(916,623990696688986379089479933980),(926,8892199939422498898056),(937,237593),(940,68915560935102388437680265),(992,127008962543780),(1005,6912720937),(1018,7583506449),(1040,6912811049),(1045,1040446),(1046,507957),(1056,141304358969408),(1062,17248010304),(1075,1135000025098764425),(1076,3557064724),(1095,1153058410314768553),(1099,140754200355032),(1103,76171182104325591764893828),(1105,8523301086745796616327),(1110,77380550699847784177729740),(1113,4362387487),(1114,76774132205442189797539982),(1116,55616823417928518548480145),(1123,633902378211913112409670434975),(1131,8523137055),(1134,69823350874150),(1136,434205),(1150,6778749001),(1152,1787965337157812228),(1155,633883637758609121719283343517),(1159,5111702065834015653545581921583238),(1161,3557064729),(1172,141303955308656),(1175,4624934140076169162931527503552660),(1176,1121523316177813670),(1184,16912711829),(1194,65289410679057909577621637),(1196,136904701575352),(1207,1022420481855627428),(1208,1022418282630906004),(1215,1085493419445952713),(1217,5192928282312693481384988527288465),(1218,15053052129185043718210),(1223,1837526928325197890),(1233,8523726879),(1237,3355779079),(1242,477902286077402023408285507729),(1247,106115557138460),(1251,57181517365255),(1252,633883637574105654933947916441),(1270,1148554810352263390),(1275,1153060059783561318),(1279,9076838540037124849798),(1286,140204444623064),(1295,1148554810150936802),(1309,138553096519884),(1310,140754200355000),(1311,5369241631),(1312,129757876101284),(1315,415998331756530938785947517062),(1317,136905171460325),(1324,1040449),(1326,136904701681775),(1327,1121523314298650777),(1343,9445881516149314142367),(1345,1148554810352263352),(1351,9187347846801680384148),(1354,4362469407),(1357,6174269465),(1364,6912647209),(1368,8188084277),(1371,138551888052305),(1375,138550545940501),(1385,1148554810352263394),(1386,7121271967703196901512),(1388,77378373754336014710841497),(1401,1148544911861473446),(1405,262470492037476333893240397830),(1410,2147721241),(1414,138548129701920),(1418,454892702778335252),(1419,55528894308372),(1433,7969822190145161552008),(1443,14905446628856040955950),(1470,4362510367),(1489,8892235968219517862033)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1652298 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1ec432789130f35 0x1c443e081c5005e 0x18cc51d868307ba 0x7c002800b09aa) (w 0x2054525859b0fc2 0x193c55f81008017 0x7e38888150f62 0x61c00f82a11529)) (q (w 0x292c2c688110e22 0x2df43cd401f902a 0x12a434186c5109a 0x1f84005874b003e) (w 0x292c2c688110a8a 0x20542f286250f06 0x4140cb87b0805f 0xc0c02882190c9e))) (q (q (w 0x1743888367105a 0x1f84039858d0952 0x15042a188111252 0x1e0c40a802f0fde) (w 0x25fc51d402f8c4a 0x1d2c2ed84bd14fe 0xd9c1b786410c7a 0x193c3d885e50fb6)) (q (w 0x96c0744041902a 0x28ec397856300c6 0x13e3b484d5160a 0x16420b82bd0ddd) (w 0x15940f181050a1a 0x22cc3a5804f118e 0x7d402085930b2a 0x1da432787b1032e)))) (q (q (q (w 0x283425487110bca 0x2aa43cd4041902a 0x24a43f787e10082 0x14ec29b853d1022) (w 0x2054312802f0ff6 0x2afc58b402f8f06 0x196401a83c10f36 0x1fec2f385430fc2)) (q (w 0x190c40a87830a6e 0x152027c02f1032 0x50c2b285bb0706 0x225c18b84ad0e22) (w 0x1da452584ef147a 0x2cc3a5804f0fde 0x19643cd802f1032 0x2aa43fd404f902a))) (q (q (w 0x190c3cd8783009e 0x13e408802f1032 0x156115828d0ddd 0xd438888d70e96) (w 0x1fec29e81f50fc2 0x1ec432c830b147a 0x1da4408804f14b2 0xbc40c8783102a)) (q (w 0x9fc14580ac809f 0x24c41998413082a 0x18a42e6830103da 0x1c4411586ef034e) (w 0x169c18589590952 0x292c2bc89a30e96 0x206202cc819102a 0x864081405d8c86))))) (q (q (q (q (w 0xb3c3888abf0602 0xc5c52f40638f36 0x1fec02e805900c6 0x150429d87e10fde) (w 0x2054017804f0a8a 0xc5c4ac402f8f06 0x13e40a84a900ba 0xa241fc80471169)) (q (w 0x10e199846d0086 0x27fc2178009113d 0x3f2023c4ef0072 0x13c023804311c2) (w 0x20542f38a4b09de 0x13e059874b0c4a 0x139429082a30b69 0x35c06489010cfe))) (q (q (w 0x133416789ab0166 0x263c2c084c9130a 0x2c52031c2cf162a 0x1be16789ab036e) (w 0x32401484890025 0x238426f84e301ae 0x1bc0318b1505ca 0x3ec02787ef039a)) (q (w 0x169c01787cd100e 0x1e0c4d580b30ff6 0x2afc1094013859e 0xb3c3c180130e22) (w 0x26142d640138f36 0x28ec25884a7036e 0x15e41e88559089e 0x292c27787c10a0e)))) (q (q (q (w 0x7140e687ef000a 0xbc40a87cd100e 0x13e3c182cf1356 0xb424282590b61) (w 0x1284214821d07b6 0xca422086030522 0x183c5258ab10af2 0x1fec3e688070fde)) (q (w 0x6ac0d0402d8d42 0xa43d8884d062e 0x3243978901005a 0x238419c81b701ae) (w 0x1f3440382e505d2 0xb3c4d5802f102a 0x13c3c1847d0e22 0x27fa014c7fb1032))) (q (q (w 0x261f0800907f2 0x4e3cd80130051 0xb3c014c2eb0f05 0xb3c0148012805b) (w 0xb43cd40138f36 0xb3c06482e88053 0x196418b8ad8805b 0xd9c19c8b470f62)) (q (w 0x1cbc33482ff05ca 0x21a455f80d501ae 0x1f3440381f303de 0x1e6c01682cf102a) (w 0x4c40882cf0602 0x22016c7830f36 0x163c22785b90d06 0x292c2778a410f82)))))) (q (q (q (q (q (w 0xb40e281cd0fde 0x1fec2f3847d0e22 0x1e6c00988110052 0x190a004c783102a) (w 0x28f440c80138cb2 0x205400483111506 0x4c49440298ff6 0xb62d38013902a)) (q (w 0x13bc4c180071159 0x206456989ed0b1a 0x1ec42568a59092a 0x1bbc01683c1112e) (w 0x1da401487110456 0x1fec2f380090f06 0xc4451e4007902a 0x1f3440380230e22))) (q (q (w 0x204440a87fb0012 0x1ca2014c0070f06 0x1ec2027c4c7099a 0x179c00480290782) (w 0x26d2014c8150ff6 0xd9c06689bf0486 0x20ac25286ef0e96 0x12a4388822b1536)) (q (w 0x1da447e87e10bf2 0x1fbc3fd85e70f06 0x213400487b10616 0x1d2a031c029102a) (w 0x14943778367136a 0x1c44121822b1056 0x18c266804f137e 0x1da43d8884d0616)))) (q (q (q (w 0xa440a80090f06 0x1f842548014809f 0x98c5238af2802b 0x177c4b880690eb2) (w 0x166c2f38a1f0bb6 0x1bbc008801507fa 0x6d402483110e96 0x24bc19c835b0692)) (q (w 0x1c4418880e3033a 0x1da43e688070046 0x196c3fd8009102a 0xa8454a874b0726) (w 0x13c3c180071022 0x133439784c70052 0x297c47e87e08023 0x4401187110622))) (q (q (w 0x1f3440387ef009e 0x1fec40a80090f06 0x1e0a008c0071022 0x292c2bc802f0a42) (w 0x297c3f084850022 0x205400487fb0622 0x10a00ac0071022 0x268c023874b034a)) (q (w 0x543d8884d1082 0x179c004831114be 0x15e42778029000e 0x1fec40a80111496) (w 0x204402c805c802b 0x7c005874a8053 0x243c183fd0052 0x543fd8011000e))))) (q (q (q (q (w 0xc2c02b87b08017 0x5400584ad12b2 0x1c0088a4b0af2 0x2401788150ff6) (w 0x201c01187b0800f 0x2e40887830f9a 0x2c32780b91031 0x1e0c0038009102a)) (q (w 0xc2c02a400b9022 0x296446b87b10e96 0x2c01680411032 0x7d400488150ed2) (w 0x1c3c188210fc2 0x8742ad855c8017 0x1af434881c909fa 0xc0c1c7866904e6))) (q (q (w 0xb5c16a829b0056 0x2c3f784eb0602 0xbc3e68807001a 0x2e3c1800703ea) (w 0x1c3c188210fc1 0x21342a88810801b 0x343d88365006a 0xc443c181f5005e)) (q (w 0x2440a800b0e22 0x1794123400d800e 0x296441088190fc2 0xc440038783001a) (w 0x2440a800b0e22 0x1f8429c89f6800f 0x83c03287110cc2 0x2e599890e8013)))) (q (q (q (w 0x1a2a006c1a90b55 0x183402f8b33004e 0x12a42128427001a 0x121437787e100f6) (w 0x1c4427284790912 0x2054003820f00ca 0x460f688dc801b 0x4e00680131021)) (q (w 0xfa411389c70105 0x13443387fb0162 0x27240198031147a 0x1da426484cd0e5e) (w 0xcac1b383650fc2 0x83c03282c1077e 0x1d43d88087102a 0x13843888007100e))) (q (q (w 0x21c1df800308f2 0x201c03a87b10582 0x1c10780650ed2 0x1382001c711102a) (w 0xda00ac4a10802 0x19c04881b703da 0x2adc1b5842d094e 0x11e423d84050802)) (q (w 0x13243e6880709ca 0x1f8400180150996 0x83c032801306ca 0x344088815000e) (w 0xffc57d401f8e22 0x201c00f83eb07ce 0x5426584c90f9a 0x4c1b287e10006))))))) (q (q (q (q (q (q (w 0x2054003820f00ca 0xe388800d1022 0xc009c52f1031 0x2054003820f00ca) (w 0x14ba001c00d1022 0x2054003820f00ca 0x1ec200fc00d1022 0x1c44403807504de)) (q (w 0x1d2a011c003000e 0x6743d88ab7147e 0x133439781ab0352 0x190a00ac7e1002a) (w 0x20640118015006a 0x344088003003e 0x1bba001c711102a 0x62c0c487b1057e))) (q (q (w 0x12fc022874b0472 0x2040c089550016 0x1ec402d86ee8017 0x3b40c98191004a) (w 0x17c599800b0e5e 0x60404084a90c1a 0x14e402587fa8017 0x22e400e80190d82)) (q (w 0xafc3b488070496 0x29744d1400d800e 0x14e429f87fb0fde 0x20544038019109a) (w 0x272200ac393000e 0x343a580150066 0x1da415f82390476 0x241c06d400d800e)))) (q (q (q (w 0x12fc23a8176802b 0xf4021803900c2 0x292c2778959002e 0x14fc3fd87ef0bce) (w 0x5400c88410a72 0x1c40a8769100e 0x761c988110fc2 0x624377807b0019)) (q (w 0x1f840c0801d0e96 0x204440a80070016 0x1b0400d812c801b 0x22e400284ef002e) (w 0x1d2c32d87fb0fde 0x2429c853f0dde 0x1ec403a81990316 0x1f844038811001a))) (q (q (w 0x1c4410780650016 0x4a002c815000e 0x66437780670022 0x1c388820f00ca) (w 0x23843978005102a 0x1bba004c2df0006 0x1d2c019818900ce 0x196416080151392)) (q (w 0x1da400280090f62 0x83c032871105be 0xc0c08815000e 0x1ec2001c8e10e5e) (w 0x6403a85fb062a 0x160038815100e 0xc54004c6650f61 0x1429c87fb12b2))))) (q (q (q (q (w 0x1c40a83fd095a 0x1600180d101f6 0x2e00186670f61 0x654377807f15a9) (w 0xb3c18081ed0202 0x1c40a800b062a 0x143f0800301a2 0x199c00140059022)) (q (w 0x7b45d186ee8017 0xb3c0808301032a 0xc5432c85fb095a 0x344002800b0f62) (w 0x1c40a800301f6 0x63c4df83be8007 0x123421040058302 0x129c2d285a307a2))) (q (q (w 0x1cf406c8577050a 0xb043b480ff009a 0x3344df8a8e8017 0x12b4002800b0186) (w 0x179c160864f01f6 0x3c18786590bf6 0x144003807d0bb2 0x1fba002c8150006)) (q (w 0x70c3f081630a6a 0x179c3fd80050e22 0x2054028807d0cb2 0x201c0038003007e) (w 0x13bc00b8052800b 0x14e429f87fb0fde 0x1fba005c8110fc2 0x297c06c87fb0a66)))) (q (q (q (w 0x3618787690102 0xec01080df1281 0x14cc3fd88a30402 0x8e411d87ef03b6) (w 0x1bbc03f82bf01b2 0x2c00687110fea 0xc3c3b480051022 0xc01f881500a2)) (q (w 0x24002c807000e 0x33408a872e8013 0x8e410080090186 0xc40a8051061e) (w 0xaa45864009800e 0x297c38881971022 0xc3c403803f0016 0x2054003800300a2))) (q (q (w 0x1c7a006c0050f62 0x454074806b03aa 0x3c3a9872e801f 0x1da454a874b001a) (w 0x297c3888a3d0cb6 0xc3c403803f0016 0x2054003800300a2 0x2414780050f62)) (q (w 0xfc0058a5f0e22 0x1c028830f100e 0x1c4404288150006 0x201c01f800b14be) (w 0x1c0018051061e 0x3dc1064009902a 0x25c44b786e10692 0x1da432d85bd0bca)))))) (q (q (q (w 0x8dc13c800b000a 0x1fbc0ee830f0476 0x204400487fb0a66 0xc01f881500a2) (w 0x223a006c807000e 0xc40a805109ce 0x3e00287b1000e 0x1bbc39784cd0abd)) (q (w 0x1fc361806b0e22 0x3403c806d0102 0x1fec29987ef001e 0xfc408800b0012) (w 0xc028830f100e 0x190a004c815000e 0x242978819000a 0xc0038051061e))) (w 0x1102a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h11 h27 h28 h42 h43 h47 h48 h58 h59 h62 h64 h112 h116 h122
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u44 := (R u48 (R u43 (R u42 Z2224 42) 43) 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have u171 := (R (R (R (R u43 (R (R Z2193 u11 11) u41 41) 43) u44 44) u47 47) u59 59)
  have u205 := (R u171 Z3716 171)
  have u208 := (R u171 Z3718 171)
  have u209 := (R u171 Z3719 171)
  have u212 := (R u171 Z3721 171)
  have u213 := (R u171 Z3722 171)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u210 := (R u209 Z3861 209)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3883 u210 210)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u131 := (R Z3345 u211 211)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3463 u210 210)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3578 u214 214)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u167 := (R Z3683 u210 210)
  have u170 := (R Z3707 u206 206)
  have u176 := (R Z3758 u206 206)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4155,(R u1 Z3 1),(R u1 Z3 1)⟩,Z969,Z1830,(R u57 Z3118 57)⟩,⟨Z187,(R u85 Z1166 85),(R u48 Z2022 48),Z3488⟩,⟨(R (R (R (R Z588 u11 11) u28 28) u44 44) u140 140),(R (R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59) u155 155),(R (R Z2566 u58 58) u178 178),Z3927⟩,⟨Z777,Z1583,Z2814,(R Z4031 u60 60)⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1013 u28 28) u148 148),(R Z1867 u116 116),(R Z3209 u122 122)⟩,⟨(R Z349 u69 69),Z1200,(R (R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58) u170 170),Z3641⟩,⟨Z613,(R Z1445 u91 91),(R (R Z2620 u59 59) u179 179),Z3949⟩,⟨Z806,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2855,Z4066⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1061 85),(R u37 Z1910 37),Z3261⟩,⟨Z455,Z1226,(R u101 Z2320 101),Z3823⟩,⟨Z678,(R Z1525 u62 62),Z2660,Z3973⟩,⟨(R u85 (R u65 Z873 65) 85),Z1659,(R Z2907 u116 116),Z4092⟩⟩,⟨⟨Z164,(R u85 Z1107 85),(R u37 Z1970 37),Z3318⟩,⟨Z496,Z1296,(R (R u48 (R (R Z2457 u44 44) u47 47) 48) u176 176),Z3904⟩,⟨(R (R (R Z747 u11 11) u47 47) u143 143),Z1546,Z2790,Z4008⟩,⟨Z926,(R Z1760 u106 106),(R u121 Z2944 121),(R Z4112 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4159 u62 62),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z984 u91 91),(R (R Z1842 u44 44) u164 164),(R u121 Z3138 121)⟩,⟨Z291,(R u85 Z1170 85),(R u48 Z2031 48),Z3517⟩,⟨Z594,Z1432,(R (R Z2591 u116 116) u122 122),Z3934⟩,⟨(R u48 Z786 48),Z1595,Z2829,Z4036⟩⟩,⟨⟨(R u65 Z71 65),Z1020,(R u37 Z1875 37),(R (R (R (R Z3232 u47 47) u59 59) u64 64) u191 191)⟩,⟨Z402,Z1214,Z2269,Z3670⟩,⟨Z617,(R u21 Z1456 21),(R Z2642 u116 116),Z3956⟩,⟨Z814,Z1639,Z2865,Z4073⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1068 85),(R u101 Z1933 101),Z3292⟩,⟨(R u42 Z469 42),Z1230,(R u48 (R u42 Z2330 42) 48),Z3866⟩,⟨Z706,Z1532,(R u37 (R u21 Z2710 21) 37),(R Z3978 u60 60)⟩,⟨Z896,(R u101 (R u65 Z1692 65) 101),(R Z2911 u116 116),(R Z4097 u60 60)⟩⟩,⟨⟨Z175,(R u85 Z1111 85),(R u101 Z1987 101),Z3325⟩,⟨(R Z507 u106 106),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2488,Z3911⟩,⟨Z760,(R u27 Z1554 27),Z2794,(R Z4014 u62 62)⟩,⟨Z932,(R u43 Z1773 43),(R u121 Z3036 121),Z4143⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4163 u62 62),(R u65 Z27 65),(R u65 Z27 65)⟩,Z990,Z1846,Z3192⟩,⟨Z300,Z1189,Z2049,Z3524⟩,⟨Z601,Z1436,Z2598,(R Z3938 u62 62)⟩,⟨(R u48 Z792 48),(R Z1605 u91 91),Z2839,Z4043⟩⟩,⟨⟨(R u1 Z92 1),Z1036,(R u101 Z1890 101),Z3239⟩,⟨Z406,Z1218,Z2276,Z3767⟩,⟨Z645,(R u85 Z1487 85),Z2646,Z3960⟩,⟨(R Z825 u112 112),Z1650,(R Z2882 u184 184),(R Z4077 u62 62)⟩⟩,⟨⟨Z149,(R u21 Z1077 21),(R u101 Z1938 101),Z3299⟩,⟨(R u42 Z475 42),(R u57 Z1242 57),Z2375,Z3872⟩,⟨Z717,Z1538,(R u101 (R u85 Z2736 85) 101),Z3984⟩,⟨Z903,Z1712,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185),Z4101⟩⟩,⟨⟨Z179,(R u21 Z1133 21),(R u101 Z1998 101),Z3353⟩,⟨Z543,Z1328,Z2537,Z3917⟩,⟨Z766,(R u27 Z1560 27),Z2799,Z4020⟩,⟨Z943,Z1797,Z3097,Z4147⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4167 u62 62),(R u1 Z39 1),(R u1 Z39 1)⟩,Z999,Z1859,Z3204⟩,⟨Z334,Z1195,(R Z2059 u112 112),Z3610⟩,⟨Z607,Z1440,(R (R Z2615 u59 59) u179 179),Z3943⟩,⟨(R u48 Z797 48),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2849,(R Z4047 u60 60)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1040 u116 116),(R u101 Z1896 101),Z3257⟩,⟨(R u65 Z437 65),Z1222,(R u101 Z2307 101),Z3810⟩,⟨Z660,Z1500,Z2653,Z3966⟩,⟨(R u21 (R u1 Z847 1) 21),Z1655,Z2887,Z4087⟩⟩,⟨⟨Z158,(R u21 Z1085 21),Z1957,Z3308⟩,⟨Z480,(R u121 Z1268 121),(R (R Z2429 u107 107) u112 112),Z3899⟩,⟨Z721,Z1542,Z2753,Z3992⟩,⟨Z922,(R u42 Z1729 42),(R u121 Z2938 121),Z4108⟩⟩,⟨⟨Z183,(R u85 Z1156 85),Z2011,Z3445⟩,⟨(R (R Z564 u91 91) u107 107),(R Z1339 u122 122),Z2560,Z3922⟩,⟨Z773,(R u27 Z1571 27),Z2806,Z4027⟩,⟨(R u27 Z954 27),(R Z1813 u107 107),(R (R Z3102 u116 116) u122 122),(R Z4151 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4156 u60 60),(R u1 Z5 1),(R u1 Z5 1)⟩,Z972,Z1831,(R Z3129 u62 62)⟩,⟨Z284,(R u85 Z1167 85),(R u48 Z2025 48),Z3491⟩,⟨(R (R (R (R Z589 u11 11) u28 28) u44 44) u140 140),(R (R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59) u155 155),(R (R Z2567 u58 58) u178 178),Z3928⟩,⟨(R u48 Z781 48),Z1587,Z2815,(R Z4032 u62 62)⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1014 u28 28) u148 148),(R Z1868 u116 116),(R Z3210 u122 122)⟩,⟨Z360,Z1201,(R (R (R u42 (R Z2139 u41 41) 42) u44 44) u170 170),Z3661⟩,⟨Z614,(R u21 Z1449 21),Z2636,Z3953⟩,⟨Z808,Z1633,Z2856,Z4067⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1062 85),(R u37 Z1911 37),Z3262⟩,⟨Z459,Z1227,(R u101 Z2322 101),Z3824⟩,⟨Z701,Z1527,Z2663,Z3974⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 (R u1 Z1666 1) 37),(R Z2908 u116 116),Z4094⟩⟩,⟨⟨Z172,(R u85 Z1108 85),(R (R Z1983 u47 47) u167 167),Z3319⟩,⟨Z497,Z1305,(R (R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64) u176 176),Z3905⟩,⟨(R (R (R Z749 u11 11) u47 47) u143 143),Z1548,Z2791,Z4010⟩,⟨Z927,(R Z1763 u106 106),(R (R u121 Z2945 121) u122 122),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4160,(R u65 Z21 65),(R u65 Z21 65)⟩,Z985,(R (R Z1843 u44 44) u164 164),(R u121 Z3143 121)⟩,⟨Z293,(R u85 Z1171 85),Z2034,Z3519⟩,⟨Z595,Z1433,(R Z2592 u122 122),Z3935⟩,⟨(R u48 Z787 48),Z1599,Z2832,Z4037⟩⟩,⟨⟨Z87,Z1021,(R u37 Z1879 37),(R (R (R (R Z3234 u47 47) u59 59) u64 64) u191 191)⟩,⟨Z403,Z1215,(R (R (R Z2270 u106 106) u107 107) u112 112),Z3689⟩,⟨Z622,(R u85 Z1475 85),(R Z2643 u116 116),Z3957⟩,⟨Z815,Z1641,Z2869,Z4074⟩⟩,⟨⟨Z139,(R u85 Z1069 85),(R u101 Z1934 101),Z3294⟩,⟨Z471,Z1232,(R u48 (R u42 Z2340 42) 48),Z3868⟩,⟨Z707,Z1533,(R u37 (R u21 Z2716 21) 37),(R Z3979 u62 62)⟩,⟨Z897,(R u101 (R u65 Z1698 65) 101),(R u57 Z2923 57),(R Z4098 u60 60)⟩⟩,⟨⟨Z176,(R u85 Z1112 85),(R u101 Z1995 101),Z3327⟩,⟨(R Z509 u106 106),(R (R Z1313 u58 58) u154 154),(R u57 Z2490 57),Z3913⟩,⟨Z761,Z1557,Z2796,Z4016⟩,⟨Z934,(R u43 Z1774 43),Z3084,Z4144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4164,(R u65 Z31 65),(R u65 Z31 65)⟩,Z992,Z1849,Z3198⟩,⟨Z305,Z1191,Z2050,Z3525⟩,⟨Z604,Z1437,Z2601,Z3939⟩,⟨(R u48 Z793 48),Z1606,Z2840,Z4044⟩⟩,⟨⟨(R u1 Z100 1),(R Z1037 u116 116),(R u101 Z1891 101),Z3245⟩,⟨(R u1 Z411 1),Z1219,(R u37 Z2284 37),Z3769⟩,⟨Z647,(R u85 Z1490 85),Z2648,Z3962⟩,⟨(R Z828 u112 112),Z1651,(R (R Z2883 u64 64) u184 184),Z4078⟩⟩,⟨⟨Z151,(R u21 Z1080 21),(R u101 Z1939 101),Z3301⟩,⟨(R u42 Z477 42),(R u57 Z1245 57),(R (R Z2377 u106 106) u112 112),Z3895⟩,⟨Z718,Z1539,(R u101 (R u85 Z2742 85) 101),Z3987⟩,⟨Z906,(R u42 Z1723 42),(R u121 Z2935 121),Z4102⟩⟩,⟨⟨Z180,(R u21 Z1140 21),(R u101 Z1999 101),Z3384⟩,⟨(R (R Z561 u91 91) u107 107),(R Z1336 u122 122),Z2541,Z3918⟩,⟨Z770,Z1563,Z2802,Z4021⟩,⟨(R u27 Z944 27),Z1798,(R (R Z3099 u116 116) u122 122),Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1001,Z1862,(R Z3205 u122 122)⟩,⟨Z335,Z1196,(R Z2061 u112 112),Z3613⟩,⟨Z610,(R Z1441 u91 91),(R (R Z2616 u59 59) u179 179),Z3944⟩,⟨Z798,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2850,(R Z4048 u62 62)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1041 u116 116),(R u101 Z1901 101),Z3258⟩,⟨(R u65 Z443 65),Z1223,(R u101 Z2313 101),Z3816⟩,⟨(R Z669 u69 69),Z1501,Z2654,Z3967⟩,⟨(R u21 (R u1 Z849 1) 21),Z1656,Z2889,Z4088⟩⟩,⟨⟨Z160,(R u85 Z1103 85),Z1958,(R Z3314 u112 112)⟩,⟨Z486,(R u121 Z1271 121),(R (R Z2430 u107 107) u112 112),Z3900⟩,⟨Z722,Z1543,Z2766,Z3994⟩,⟨Z923,Z1735,(R u121 Z2939 121),Z4109⟩⟩,⟨⟨Z184,(R u85 Z1157 85),(R u48 Z2016 48),Z3449⟩,⟨Z565,(R Z1340 u122 122),(R (R Z2562 u58 58) u178 178),Z3923⟩,⟨Z774,(R u27 Z1572 27),Z2811,Z4028⟩,⟨(R u27 Z956 27),(R Z1817 u107 107),(R (R Z3104 u116 116) u122 122),(R Z4152 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4157 u60 60),(R u1 Z9 1),(R u1 Z9 1)⟩,Z981,Z1837,(R u121 Z3132 121)⟩,⟨Z287,(R u85 Z1168 85),(R u48 Z2028 48),Z3500⟩,⟨(R (R (R (R Z590 u11 11) u28 28) u44 44) u140 140),(R (R (R u27 (R Z1367 u11 11) 27) u59 59) u155 155),(R (R Z2588 u116 116) u122 122),Z3932⟩,⟨Z783,Z1588,Z2823,Z4033⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1015 u28 28) u148 148),(R Z1869 u116 116),Z3211⟩,⟨Z400,Z1202,(R (R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58) u170 170),Z3665⟩,⟨Z615,(R u21 Z1452 21),Z2639,Z3954⟩,⟨Z809,Z1637,Z2858,Z4071⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1064 85),(R u37 Z1913 37),Z3263⟩,⟨(R u42 Z463 42),Z1228,Z2325,Z3825⟩,⟨Z702,Z1529,Z2666,Z3976⟩,⟨Z883,(R u37 (R u1 Z1672 1) 37),Z2909,Z4095⟩⟩,⟨⟨Z173,(R u85 Z1109 85),(R u101 Z1985 101),Z3321⟩,⟨Z499,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64) u176 176),Z3906⟩,⟨(R (R (R Z750 u11 11) u47 47) u143 143),Z1550,Z2792,(R Z4012 u60 60)⟩,⟨Z929,Z1765,(R u121 Z3026 121),Z4141⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4161,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z988 u91 91),(R (R Z1844 u44 44) u164 164),(R u121 Z3144 121)⟩,⟨(R Z296 u69 69),Z1180,Z2043,Z3521⟩,⟨Z599,Z1434,(R (R Z2593 u116 116) u122 122),Z3936⟩,⟨Z789,(R Z1600 u91 91),Z2837,Z4038⟩⟩,⟨⟨Z88,Z1026,(R u37 (R Z1888 u5 5) 37),(R (R (R (R Z3236 u47 47) u59 59) u64 64) u191 191)⟩,⟨Z404,Z1216,(R (R (R Z2271 u106 106) u107 107) u112 112),Z3696⟩,⟨(R Z642 u5 5),(R u85 Z1481 85),(R Z2644 u116 116),(R Z3958 u60 60)⟩,⟨Z817,Z1645,(R (R Z2880 u64 64) u184 184),Z4075⟩⟩,⟨⟨Z141,(R u85 Z1073 85),(R u101 Z1936 101),Z3295⟩,⟨(R u42 Z472 42),Z1235,(R u48 (R u42 Z2342 42) 48),Z3869⟩,⟨Z709,Z1536,(R u37 (R u21 Z2719 21) 37),Z3980⟩,⟨Z898,(R u101 (R u65 Z1703 65) 101),(R u57 Z2925 57),(R Z4099 u62 62)⟩⟩,⟨⟨Z177,Z1129,(R u101 Z1996 101),Z3328⟩,⟨(R Z510 u106 106),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2511,(R Z3915 u60 60)⟩,⟨Z762,(R u27 Z1558 27),Z2797,Z4017⟩,⟨Z936,(R u43 Z1782 43),Z3085,(R Z4145 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4165 u60 60) u62 62),(R u65 Z32 65),(R u65 Z32 65)⟩,Z993,Z1853,Z3199⟩,⟨(R Z321 u5 5),Z1193,Z2056,Z3598⟩,⟨Z605,Z1438,Z2604,Z3940⟩,⟨(R u48 Z795 48),Z1609,Z2841,Z4045⟩⟩,⟨⟨(R u1 Z104 1),(R Z1038 u116 116),(R u101 Z1892 101),Z3246⟩,⟨(R (R (R Z429 u11 11) u41 41) u137 137),Z1220,(R u37 Z2285 37),Z3774⟩,⟨Z648,(R u85 Z1493 85),Z2650,Z3963⟩,⟨(R u21 (R u1 Z836 1) 21),Z1653,(R (R Z2884 u64 64) u184 184),Z4079⟩⟩,⟨⟨Z155,(R u21 Z1081 21),(R u101 Z1940 101),Z3303⟩,⟨(R u42 Z478 42),(R u57 (R u27 Z1248 27) 57),Z2424,Z3896⟩,⟨Z719,Z1540,(R u101 (R u85 Z2745 85) 101),Z3988⟩,⟨Z920,(R u42 Z1726 42),(R u121 Z2936 121),Z4106⟩⟩,⟨⟨Z181,(R u21 Z1144 21),(R u101 Z2000 101),Z3412⟩,⟨(R (R Z562 u91 91) u107 107),(R Z1337 u122 122),Z2551,Z3919⟩,⟨Z771,(R u27 Z1566 27),Z2803,Z4022⟩,⟨(R u27 Z945 27),Z1801,(R (R Z3100 u116 116) u122 122),Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z1011 u28 28) u148 148),(R Z1865 u116 116),(R Z3206 u122 122)⟩,⟨Z343,Z1197,(R (R Z2112 u106 106) u107 107),Z3632⟩,⟨Z611,(R Z1442 u91 91),(R (R Z2618 u59 59) u179 179),Z3946⟩,⟨Z804,(R (R Z1630 u64 64) u160 160),Z2851,Z4049⟩⟩,⟨⟨(R u65 Z118 65),(R u21 (R Z1059 u5 5) 21),(R u101 (R Z1904 u69 69) 101),Z3259⟩,⟨(R u65 Z449 65),Z1224,(R u101 Z2316 101),Z3817⟩,⟨(R Z670 u69 69),Z1511,Z2657,Z3968⟩,⟨(R u85 (R u65 Z862 65) 85),Z1657,Z2900,Z4089⟩⟩,⟨⟨Z161,(R u85 Z1104 85),(R u37 Z1961 37),(R Z3315 u112 112)⟩,⟨Z488,(R Z1282 u91 91),(R u48 Z2450 48),Z3901⟩,⟨Z723,Z1544,(R Z2777 u62 62),Z4002⟩,⟨Z924,Z1750,(R u121 Z2941 121),Z4110⟩⟩,⟨⟨Z185,(R u85 Z1158 85),Z2017,Z3470⟩,⟨Z576,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R Z2563 u58 58) u178 178),Z3925⟩,⟨Z775,Z1577,Z2812,Z4029⟩,⟨Z959,Z1818,Z3105,Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4158 u62 62),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z983 u91 91),(R (R Z1839 u44 44) u164 164),(R u121 Z3137 121)⟩,⟨Z288,(R u85 Z1169 85),(R u48 Z2029 48),Z3506⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1431,(R (R Z2589 u116 116) u122 122),Z3933⟩,⟨(R u48 Z784 48),Z1589,Z2824,Z4035⟩⟩,⟨⟨(R u65 Z70 65),Z1016,(R Z1870 u116 116),Z3226⟩,⟨Z401,Z1213,(R (R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58) u170 170),Z3668⟩,⟨Z616,(R u21 Z1455 21),(R Z2641 u116 116),Z3955⟩,⟨Z811,Z1638,Z2859,Z4072⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1066 85),(R u101 Z1932 101),Z3291⟩,⟨(R u42 Z466 42),Z1229,Z2329,Z3854⟩,⟨Z703,Z1530,(R Z2673 u60 60),Z3977⟩,⟨Z894,(R u37 (R u1 Z1678 1) 37),(R Z2910 u116 116),Z4096⟩⟩,⟨⟨Z174,(R u85 Z1110 85),(R u101 Z1986 101),Z3322⟩,⟨Z502,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z3910⟩,⟨Z757,Z1553,Z2793,(R Z4013 u62 62)⟩,⟨Z930,(R u43 Z1770 43),(R u121 Z3027 121),Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4162 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,Z989,Z1845,Z3155⟩,⟨(R Z298 u69 69),Z1182,Z2044,Z3522⟩,⟨Z600,Z1435,Z2594,(R Z3937 u60 60)⟩,⟨(R u48 Z790 48),(R Z1601 u91 91),Z2838,Z4042⟩⟩,⟨⟨(R u1 Z91 1),Z1027,(R u101 Z1889 101),(R (R (R Z3237 u47 47) u59 59) u191 191)⟩,⟨Z405,Z1217,(R (R (R Z2272 u106 106) u107 107) u112 112),Z3756⟩,⟨(R Z643 u5 5),(R u85 Z1484 85),(R Z2645 u116 116),(R Z3959 u62 62)⟩,⟨Z820,Z1647,(R (R Z2881 u64 64) u184 184),(R Z4076 u60 60)⟩⟩,⟨⟨Z146,(R u85 (R Z1075 u69 69) 85),(R u101 Z1937 101),Z3297⟩,⟨(R u42 Z474 42),(R u57 (R u27 Z1239 27) 57),Z2365,Z3870⟩,⟨Z710,Z1537,(R u37 (R u21 Z2720 21) 37),Z3982⟩,⟨Z901,(R u101 (R u65 Z1704 65) 101),(R u57 Z2927 57),(R Z4100 u62 62)⟩⟩,⟨⟨Z178,(R u21 Z1131 21),(R u101 Z1997 101),Z3351⟩,⟨Z539,Z1325,(R u121 Z2516 121),(R Z3916 u62 62)⟩,⟨Z763,(R u27 Z1559 27),Z2798,Z4019⟩,⟨(R u27 Z941 27),(R u43 Z1785 43),Z3088,(R Z4146 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4166 u60 60),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z995,Z1855,Z3200⟩,⟨Z331,Z1194,(R Z2058 u112 112),Z3602⟩,⟨Z606,Z1439,Z2607,Z3942⟩,⟨(R u48 Z796 48),Z1614,Z2842,Z4046⟩⟩,⟨⟨(R (R Z113 u11 11) u131 131),(R Z1039 u116 116),(R u101 Z1895 101),Z3247⟩,⟨(R u65 Z434 65),Z1221,(R u101 Z2304 101),Z3800⟩,⟨Z656,Z1496,Z2651,Z3964⟩,⟨(R u21 (R u1 Z842 1) 21),Z1654,(R (R Z2885 u64 64) u184 184),Z4080⟩⟩,⟨⟨Z157,(R u21 Z1083 21),(R u101 Z1941 101),Z3305⟩,⟨(R u42 Z479 42),(R u57 (R u27 Z1251 27) 57),Z2428,Z3897⟩,⟨Z720,Z1541,(R u101 (R u85 Z2746 85) 101),Z3991⟩,⟨Z921,(R u42 Z1727 42),(R u121 Z2937 121),Z4107⟩⟩,⟨⟨Z182,(R u21 Z1145 21),Z2009,Z3441⟩,⟨(R (R Z563 u91 91) u107 107),(R Z1338 u122 122),Z2557,Z3921⟩,⟨Z772,Z1569,Z2804,Z4026⟩,⟨Z946,Z1810,(R Z3101 u122 122),Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1012 u148 148),Z1866,(R Z3207 u122 122)⟩,⟨Z346,Z1199,(R u42 Z2135 42),Z3635⟩,⟨Z612,(R Z1444 u91 91),(R (R Z2619 u59 59) u179 179),Z3947⟩,⟨Z805,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2852,Z4065⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1060 85),(R u37 Z1907 37),Z3260⟩,⟨(R u65 Z450 65),Z1225,(R u101 Z2317 101),Z3820⟩,⟨Z671,(R Z1524 u62 62),Z2659,Z3969⟩,⟨(R u85 (R u65 Z868 65) 85),Z1658,(R Z2906 u116 116),Z4090⟩⟩,⟨⟨Z163,(R u85 Z1106 85),(R u37 Z1962 37),Z3317⟩,⟨Z491,Z1288,(R (R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64) u176 176),Z3903⟩,⟨Z724,Z1545,(R Z2778 u62 62),Z4004⟩,⟨Z925,Z1754,(R u121 Z2943 121),(R Z4111 u60 60)⟩⟩,⟨⟨Z186,(R u85 Z1159 85),(R u48 Z2019 48),Z3471⟩,⟨(R (R (R Z587 u11 11) u44 44) u140 140),(R (R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59) u155 155),(R (R Z2565 u58 58) u178 178),Z3926⟩,⟨Z776,Z1582,Z2813,Z4030⟩,⟨Z968,Z1821,(R u57 Z3117 57),Z4154⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
