import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s1652298 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12886237248) (lf 57349) (lf 57349)) (lf 1532079) (lf 5436448837) (lf 139105000063164)) (node (node (lf 6198790635083801870468) (lf 15772155968) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7084346957107568115856) (lf 2072795) (lf 3227943)) (node (lf 6789122479188201341064) (lf 33538661785629) (lf 66527500738601) (lf 3408215)) (node (lf 1859747) (lf 565315) (lf 140203907735759) (lf 125353990062096))) (node (node (node (lf 4630683653) (lf 2064419) (lf 4630683653) (lf 4630683653)) (lf 15906250925) (lf 7449731087) (lf 1148553160883421374)) (node (node (lf 82209907356971112272592904) (lf 2064579) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 1387141674136125460) (lf 14967070879) (lf 3375413)) (node (lf 33537050976269) (lf 139100905971869) (lf 128108608430249) (lf 3506533)) (node (lf 125906229502117) (lf 112713432342661) (lf 132507191877809) (lf 125354526933016))) (node (node (node (lf 11208302727) (lf 16912810024) (lf 11208302727) (lf 11208302727)) (lf 11745419407) (lf 132505178595529) (lf 3416479)) (node (node (lf 1677893651) (lf 139653278580836) (lf 1677893651) (lf 1677893651)) (lf 1396149973036711974) (lf 1876069) (lf 3408193)) (node (lf 35736342749209) (lf 69823216672799) (lf 909419) (lf 3539313)) (node (lf 22542605918217) (lf 40136939708425) (lf 2056419) (lf 109961632350236))) (node (node (node (lf 40133852274697) (lf 1597494) (lf 40133852274697) (lf 40133852274697)) (lf 62126769446929) (lf 2785300) (lf 3473689)) (node (node (lf 99516071190661) (lf 16913399920) (lf 99516071190661) (lf 99516071190661)) (lf 4228358203) (lf 1062977070777794724) (lf 3424585)) (node (lf 12953329823) (lf 11806208975238779502624) (lf 139104396091597) (lf 3416479)) (node (lf 128105521225897) (lf 8560262138234951729288) (lf 136905708339384) (lf 109961766567966)))) (node (node (node (node (lf 1204357) (lf 13423108168) (lf 1204357) (lf 1204357)) (lf 1053944579064430754) (lf 14027432133) (lf 69827243663455)) (node (node (lf 1171471) (lf 139650862661696) (lf 1171471) (lf 1171471)) (lf 3691421747) (lf 1679517) (lf 3408169)) (node (lf 7969822190145161576584) (lf 139101174472891) (lf 62129453998121) (lf 3539287)) (node (lf 29139809902597) (lf 1630403) (lf 140203773452463) (lf 16912613392))) (node (node (node (lf 11074084997) (lf 98967321215016) (lf 11074084997) (lf 11074084997)) (lf 1433647) (lf 16040730831) (lf 70927023743041)) (node (node (lf 7674566190327676371080) (lf 13422649416) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 103916265447589) (lf 1144036915530023070) (lf 3359031)) (node (lf 52231030448159) (lf 1564735) (lf 136904835899593) (lf 3178861)) (node (lf 1368103) (lf 1630279) (lf 8892402629997261095088) (lf 131951596797976))) (node (node (node (lf 11208417415) (lf 12080144436) (lf 11208417415) (lf 11208417415)) (lf 1450033) (lf 132505178579145) (lf 3383707)) (node (node (lf 1946361877) (lf 16644882552) (lf 1946361877) (lf 1946361877)) (lf 101716973658265) (lf 55531981545509) (lf 3547567)) (node (lf 35736342732817) (lf 106115691307167) (lf 1958123) (lf 3252619)) (node (lf 10920940892388331929636) (lf 12101532530700077023300) (lf 1126035161941164210) (lf 15771861020))) (node (node (node (lf 79791760533807327459983364) (lf 876598) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 132503030849705) (lf 22952001606) (lf 3522847)) (node (node (lf 87421443301511) (lf 17047715966) (lf 87421443301511) (lf 87421443301511)) (lf 8254906427) (lf 135805189808295) (lf 3162443)) (node (lf 106113677861009) (lf 11806492703664705503264) (lf 139104127590573) (lf 3441023)) (node (lf 8560118005452542083208) (lf 745549) (lf 2056315) (lf 15771877406)))) (node (node (node (node (lf 1597575) (lf 1884323) (lf 1597575) (lf 1597575)) (lf 7315267629) (lf 1941709) (lf 14093889002893577404478)) (node (node (lf 96217938927759) (lf 876611) (lf 96217938927759) (lf 96217938927759)) (lf 3691405331) (lf 1826911) (lf 3162411)) (node (lf 10404368998033204142098) (lf 106115557138605) (lf 136904835916005) (lf 3342687)) (node (lf 55528894275589) (lf 5167980613) (lf 1974385) (lf 10200834072))) (node (node (node (lf 11074183301) (lf 13087604776) (lf 11074183301) (lf 11074183301)) (lf 4228243495) (lf 14966972559) (lf 3187075)) (node (node (lf 1204243) (lf 16913072200) (lf 1204243) (lf 1204243)) (lf 828761849185206420) (lf 14966988961) (lf 3522871)) (node (lf 105014031999119) (lf 35738356211743) (lf 136905372803241) (lf 3244399)) (node (lf 10846928735012479320070) (lf 127007486189767) (lf 1007715) (lf 86871887822876))) (node (node (node (lf 40133315338247) (lf 15436513332) (lf 40133315338247) (lf 40133315338247)) (lf 62126769446959) (lf 14027399313) (lf 3408145)) (node (node (lf 3557007381) (lf 16108052592) (lf 3557007381) (lf 3557007381)) (lf 136902151184553) (lf 13134568226422340206628) (lf 3162439)) (node (lf 10625612834976808796176) (lf 140200551768223) (lf 62129722662989) (lf 3449251)) (node (lf 97318121824421) (lf 114912455614661) (lf 2039929) (lf 139648446742556))) (node (node (node (lf 110512261111943) (lf 2064438) (lf 110512261111943) (lf 110512261111943)) (lf 106114751766697) (lf 14564270233) (lf 3178789)) (node (lf 1261025489527668744) (lf 12819325107) (lf 9076843046387410583718) (lf 3342667)) (node (lf 1335331) (lf 106115691389105) (lf 1957999) (lf 9663963152)) (node (lf 876589) (lf 12175328519692063703106) (lf 17114833147) (lf 139648580960286)))) (node (node (node (node (lf 1089541) (lf 16107044899) (lf 1089541) (lf 1089541)) (lf 4094009357) (lf 6375989319) (lf 1148555360443678942)) (node (node (lf 783713206245908614) (lf 16107724912) (lf 783713206245908614) (lf 783713206245908614)) (lf 12550824083) (lf 6375989279) (lf 3309867)) (node (lf 981886983818403986) (lf 139101174472877) (lf 132506789404873) (lf 3309923)) (node (lf 125905692598437) (lf 5167947781) (lf 111225898279995991730552880) (lf 10200989720))) (node (node (node (lf 2617319431) (lf 11275165736) (lf 2617319431) (lf 2617319431)) (lf 12819243183) (lf 62127843434569) (lf 3260675)) (node (node (lf 10403111059) (lf 15772450916) (lf 10403111059) (lf 10403111059)) (lf 1396149973036711974) (lf 122060287901856) (lf 3277119)) (node (lf 1318945) (lf 34638576148511) (lf 8855486620552901755048) (lf 3375473)) (node (lf 127005338427527) (lf 1035941177349128326) (lf 2056439) (lf 98966515908636))) (node (node (node (lf 22541666164741) (lf 136351522422836) (lf 22541666164741) (lf 22541666164741)) (lf 62126769446957) (lf 14698569875) (lf 3227925)) (node (node (lf 99516071190675) (lf 2064619) (lf 99516071190675) (lf 99516071190675)) (lf 1116998273120764072) (lf 1062977070778040516) (lf 3293511)) (node (lf 106113677910169) (lf 35738356260897) (lf 13429720636300764741676) (lf 3187075)) (node (lf 101716168335497) (lf 119311039013061) (lf 25233924200) (lf 98966650126366))) (node (node (node (lf 92919001391241) (lf 109964048269376) (lf 92919001391241) (lf 92919001391241)) (lf 106114751733905) (lf 1794139) (lf 3309861)) (node (lf 1261025489527668744) (lf 35738222026781) (lf 66528037642341) (lf 3473749)) (node (lf 811043) (lf 869299194305118368) (lf 13503584176538449985582) (lf 9664118800)) (node (lf 1417379) (lf 1925327) (lf 17114816699) (lf 12080930868))))) (node (node (node (node (node (lf 155655) (lf 1597475) (lf 155655) (lf 155655)) (lf 1925295) (lf 7315529805) (lf 2089087)) (node (node (lf 9887797121271134789636) (lf 131954281152576) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 8855301943827497320616) (lf 1794205) (lf 3309863)) (node (lf 7969714099905612644488) (lf 11658630518499585654812) (lf 57731139051561) (lf 3424599)) (node (lf 1351717) (lf 581699) (lf 140203907735727) (lf 15436218384))) (node (node (node (lf 4630814725) (lf 2064547) (lf 4630814725) (lf 4630814725)) (lf 12684992677) (lf 100949364644900102929432590) (lf 9408965512754617893054)) (node (node (lf 82209907429028706310520840) (lf 17047249022) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 1387137825643986964) (lf 17114587343) (lf 3391797)) (node (lf 10537312397) (lf 139100905906333) (lf 136905372803301) (lf 3178857)) (node (lf 125906229436549) (lf 125907571875973) (lf 132506789224625) (lf 15436283928))) (node (node (node (lf 13355786375) (lf 139649252048936) (lf 13355786375) (lf 13355786375)) (lf 16040452263) (lf 16174948559) (lf 3449251)) (node (node (lf 1946329107) (lf 1884267) (lf 1946329107) (lf 1946329107)) (lf 106115288703145) (lf 57731139264581) (lf 3440961)) (node (lf 35736342749201) (lf 96114251527134608856825886) (lf 876643) (lf 3359091)) (node (lf 57727112241189) (lf 57729259986953) (lf 2056403) (lf 125354795368476))) (node (node (node (lf 40134926016521) (lf 13422362678) (lf 40134926016521) (lf 40134926016521)) (lf 91882494649641645491191824) (lf 22817570836) (lf 3490073)) (node (node (lf 702645114753925252) (lf 139654083887216) (lf 702645114753925252) (lf 702645114753925252)) (lf 4094124083) (lf 128108608413863) (lf 3457353)) (node (lf 106113677893785) (lf 11806492703664705601584) (lf 139104396091565) (lf 3359103)) (node (lf 6789194545579406164104) (lf 8560262142083443769480) (lf 136905708208312) (lf 125354929586206)))) (node (node (node (node (lf 1335429) (lf 15301640227) (lf 1335429) (lf 1335429)) (lf 1417261) (lf 1712333) (lf 69827243532351)) (node (node (lf 17043571204103) (lf 13423370312) (lf 17043571204103) (lf 17043571204103)) (lf 3959857203) (lf 2072733) (lf 3457321)) (node (lf 7969822190145161560200) (lf 103916399665309) (lf 66527500509225) (lf 3211615)) (node (lf 55528894308389) (lf 1728707) (lf 8855513644349823500462) (lf 139647641436176))) (node (node (node (lf 13221568645) (lf 11274731560) (lf 13221568645) (lf 13221568645)) (lf 3288719399) (lf 14966972615) (lf 70926621089857)) (node (node (lf 7674638256168252850316) (lf 15772221512) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 103915996881045) (lf 1827033) (lf 3408183)) (node (lf 10551960982613844549658) (lf 35738356244535) (lf 136904835899561) (lf 3244397)) (node (lf 30239724216359) (lf 5302198343) (lf 1085498367919390896) (lf 136349643374616))) (node (node (node (lf 13355901063) (lf 13087703092) (lf 13355901063) (lf 13355901063)) (lf 35737416622121) (lf 16174948557) (lf 3178761)) (node (node (lf 1677893637) (lf 2064614) (lf 1677893637) (lf 1677893637)) (lf 136901614280873) (lf 57731139018789) (lf 3178821)) (node (lf 35736342700049) (lf 140200686117039) (lf 1925347) (lf 3375481)) (node (lf 10920940888539839889416) (lf 12101532526851584983048) (lf 17114800375) (lf 131951865233436))) (node (node (node (lf 110510650499207) (lf 1925174) (lf 110510650499207) (lf 110510650499207)) (lf 106114751783057) (lf 2801758) (lf 3178785)) (node (lf 83573018345606) (lf 94905178124558541550665754) (lf 9076870068535266394310) (lf 3195211)) (node (lf 10805780625) (lf 11806492703664571285536) (lf 8855504637150434525356) (lf 3506559)) (node (lf 8560118009301034123400) (lf 876621) (lf 8523833435) (lf 131951999451166)))) (node (node (node (node (lf 1335443) (lf 1925155) (lf 1335443) (lf 1335443)) (lf 4094009381) (lf 1679501) (lf 14093889002893577273406)) (node (node (lf 113810124972175) (lf 1925187) (lf 113810124972175) (lf 113810124972175)) (lf 92484965266054652776169490) (lf 8523604059) (lf 3195179)) (node (lf 87421711769747) (lf 106115557138589) (lf 128108608659657) (lf 3514795)) (node (lf 88255274378863047984037892) (lf 6778593349) (lf 111225898279995991999184976) (lf 10939990040))) (node (node (node (lf 13221666949) (lf 109962437656616) (lf 13221666949) (lf 13221666949)) (lf 7449468967) (lf 16040714383) (lf 3195139)) (node (node (lf 3422724115) (lf 139651399532616) (lf 3422724115) (lf 3422724115)) (lf 846776247694688404) (lf 1777873) (lf 3359035)) (node (lf 8191075032088930599054) (lf 69823350956087) (lf 132506789159081) (lf 3285391)) (node (lf 96218610196615) (lf 127007083520135) (lf 1007667) (lf 10469269532))) (node (node (node (lf 22541666164743) (lf 12080472116) (lf 22541666164743) (lf 22541666164743)) (lf 35737416605737) (lf 132505178546321) (lf 3522833)) (node (node (lf 3556941829) (lf 16643981419) (lf 3556941829) (lf 3556941829)) (lf 136902151184537) (lf 13134550210374361710628) (lf 3211591)) (node (lf 106113677910173) (lf 864796144299262110) (lf 62129722662957) (lf 3473785)) (node (lf 101716168335525) (lf 119310502125765) (lf 206716776947816) (lf 10603487262))) (node (node (node (lf 92919001325701) (lf 17046683702) (lf 92919001325701) (lf 92919001325701)) (lf 132503030833321) (lf 16711884953) (lf 3195173)) (node (lf 153933775577108) (lf 12819325083) (lf 9076870068535266164902) (lf 3359055)) (node (lf 303139) (lf 106115557171377) (lf 69826572574799) (lf 10939924496)) (node (lf 876603) (lf 1695949) (lf 16980599003) (lf 11274616867)))) (node (node (node (node (lf 1409359877) (lf 16107462768) (lf 1409359877) (lf 1409359877)) (lf 11879686309) (lf 5302181903) (lf 1148555360443678910)) (node (node (lf 927837190414786694) (lf 16643981379) (lf 927837190414786694) (lf 927837190414786694)) (lf 1482805) (lf 8523603999) (lf 3326251)) (node (lf 1286173) (lf 139101174472861) (lf 132506789404841) (lf 3342691)) (node (lf 99517145063557) (lf 6778560517) (lf 111225898279994892218925104) (lf 105563317338136))) (node (node (node (lf 4764803079) (lf 15771959336) (lf 4764803079) (lf 4764803079)) (lf 11879702671) (lf 62127843418185) (lf 3293443)) (node (node (lf 7748434236364146507923) (lf 131956697071716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 170428463505458) (lf 1859683) (lf 3326271)) (node (lf 18144022470681) (lf 69823216705591) (lf 9150666052578913616040) (lf 3441009)) (node (lf 783718705347707014) (lf 1646665) (lf 2023651) (lf 10469425180))) (node (node (node (lf 40133852209157) (lf 16912908340) (lf 40133852209157) (lf 40133852209157)) (lf 35737416572945) (lf 119860928987282) (lf 3375385)) (node (node (lf 99516339626131) (lf 17046683755) (lf 99516339626131) (lf 99516339626131)) (lf 1116994424494424216) (lf 1062977070778040484) (lf 3342663)) (node (lf 10805829785) (lf 70922862583869) (lf 139104396091621) (lf 3219847)) (node (lf 101716705222821) (lf 8560262142083443769540) (lf 206716776947816) (lf 10603642910))) (node (node (node (lf 110511187435657) (lf 125357211287616) (lf 110511187435657) (lf 110511187435657)) (lf 132504104607913) (lf 8255168603) (lf 3326245)) (node (lf 101715094462601) (lf 35738221977645) (lf 62129454227529) (lf 3490133)) (node (lf 1351843) (lf 869299194305052832) (lf 140203907735783) (lf 105562780467216)) (node (lf 1532077) (lf 1925339) (lf 16846119099) (lf 442403))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1597603) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1532067) (lf 7315497029) (lf 70927023824991)) (node (node (lf 918828891648401540) (lf 136352327729216) (lf 918828891648401540) (lf 918828891648401540)) (lf 8855234388183685070992) (lf 16980336797) (lf 3326247)) (node (lf 7969822190145161576596) (lf 106115557187765) (lf 66528037642313) (lf 3473751)) (node (lf 29140078370853) (lf 811075) (lf 132507191861423) (lf 15771762704))) (node (node (node (lf 9463472261) (lf 17046683683) (lf 9463472261) (lf 9463472261)) (lf 15906218149) (lf 14027448519) (lf 70927023808625)) (node (node (lf 82209907429036952849072140) (lf 125357748158536) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11363464594523139899412) (lf 14966972575) (lf 3506485)) (node (lf 6936696433977169445004) (lf 7084401006900703232156) (lf 132506789388489) (lf 3211625)) (node (lf 6641602578041397330052) (lf 918844288368394372) (lf 1085498367919587536) (lf 10201423896))) (node (node (node (lf 11208351879) (lf 12080037940) (lf 11208351879) (lf 11208351879)) (lf 12819226767) (lf 14027448465) (lf 3514795)) (node (node (lf 3556941843) (lf 1925350) (lf 3556941843) (lf 3556941843)) (lf 106115288703129) (lf 57731139264549) (lf 3506497)) (node (lf 18143888220177) (lf 106115691405471) (lf 1007723) (lf 3391859)) (node (lf 26940786663433) (lf 44535120437257) (lf 2056371) (lf 15436316700))) (node (node (node (lf 40134926082057) (lf 15301640246) (lf 40134926082057) (lf 40134926082057)) (lf 106114751783081) (lf 22817570836) (lf 3522841)) (node (node (lf 810733704834072708) (lf 16913465464) (lf 810733704834072708) (lf 810733704834072708)) (lf 4094124059) (lf 135805726941383) (lf 3490121)) (node (lf 10805813401) (lf 11806492703664705601568) (lf 132507057627309) (lf 3383707)) (node (lf 8560118009301034123428) (lf 8560262142083443753096) (lf 1121531562716496056) (lf 15436333086)))) (node (node (node (node (lf 1597573) (lf 15302156388) (lf 1597573) (lf 1597573)) (lf 3288703013) (lf 1679557) (lf 69826438225983)) (node (node (lf 9961593105864873598982) (lf 15302418532) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 3557187603) (lf 16980222109) (lf 3506473)) (node (lf 32437673631771) (lf 139100906021045) (lf 13282160193960214593576) (lf 3277151)) (node (lf 55528088969221) (lf 1859779) (lf 9372026984762365821102) (lf 85772107743256))) (node (node (node (lf 10000375941) (lf 105564391079976) (lf 10000375941) (lf 10000375941)) (lf 4228259887) (lf 16040714439) (lf 1729453183866896448)) (node (node (lf 7674638256168252850312) (lf 131954818023496) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 846777897163571364) (lf 1826977) (lf 3473719)) (node (lf 10551960982613844549646) (lf 69823350956091) (lf 128108474212521) (lf 3309933)) (node (lf 30239321546759) (lf 4899528711) (lf 1085498367650955440) (lf 16912678936))) (node (node (node (lf 13356032135) (lf 109963242962996) (lf 13356032135) (lf 13356032135)) (lf 26941189333009) (lf 14027432081) (lf 3178765)) (node (node (lf 3556974613) (lf 17047535742) (lf 3556974613) (lf 3556974613)) (lf 136901614280857) (lf 59930162274341) (lf 3227973)) (node (lf 10625473221738958618640) (lf 140200686117023) (lf 2056427) (lf 3408249)) (node (lf 10920940892388331929608) (lf 12101532530700077023240) (lf 16712130791) (lf 136349911810076))) (node (node (node (lf 92919001325703) (lf 16107044918) (lf 92919001325703) (lf 92919001325703)) (lf 132504104607919) (lf 2801734) (lf 3211553)) (node (lf 86871553228934) (lf 12819341499) (lf 9076870068535266394278) (lf 3244363)) (node (lf 12953329817) (lf 106115691421881) (lf 9298240007368015970476) (lf 3342721)) (node (lf 8560118009301034107016) (lf 745551) (lf 8523833403) (lf 136350046027806)))) (node (node (node (node (lf 1597587) (lf 1335403) (lf 1597587) (lf 1597587)) (lf 3020201997) (lf 1695823) (lf 14093889002892771967038)) (node (node (lf 113810124955783) (lf 1925315) (lf 113810124955783) (lf 113810124955783)) (lf 12550840499) (lf 6376087583) (lf 3244331)) (node (lf 102815008792731) (lf 139101174472885) (lf 128108608659625) (lf 3195235)) (node (lf 88255274414894044026257412) (lf 4899512325) (lf 111225898279995991999184944) (lf 92369177608216))) (node (node (node (lf 13221798021) (lf 125355600674856) (lf 13221798021) (lf 13221798021)) (lf 7449600047) (lf 8781650092566125265038) (lf 3227907)) (node (node (lf 1234013787435204627) (lf 15436906596) (lf 1234013787435204627) (lf 1234013787435204627)) (lf 846777897163456660) (lf 1777825) (lf 3178813)) (node (lf 8191210140627843104910) (lf 69823350956079) (lf 136904835670185) (lf 3309935)) (node (lf 127005338443943) (lf 927851487757353094) (lf 811059) (lf 10940022812))) (node (node (node (lf 40133852209159) (lf 15772057652) (lf 40133852209159) (lf 40133852209159)) (lf 26941055115281) (lf 16174948497) (lf 3522835)) (node (node (lf 83417800140907063963435012) (lf 16644923512) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 136901614182553) (lf 13134568226422339960868) (lf 3227975)) (node (lf 10805829789) (lf 1144019871287689390) (lf 62129722466349) (lf 3506553)) (node (lf 101716705222823) (lf 119311039013063) (lf 206716776947816) (lf 10940039198))) (node (node (node (lf 110511187370117) (lf 12885450816) (lf 110511187370117) (lf 110511187370117)) (lf 106114751766673) (lf 136903761928345) (lf 3227941)) (node (lf 153933305774088) (lf 1548349) (lf 9076870067985174806694) (lf 3375445)) (node (lf 319523) (lf 7121298999747529801888) (lf 69826572574767) (lf 92368640737296)) (node (lf 10994736881380318609442) (lf 1925325) (lf 16980598971) (lf 11275624488)))) (node (node (node (node (lf 4630585349) (lf 16643981347) (lf 4630585349) (lf 4630585349)) (lf 12685025453) (lf 7449862223) (lf 1148555360443547838)) (node (node (lf 1187857) (lf 16644595832) (lf 1187857) (lf 1187857)) (lf 33538661720085) (lf 12913288357382577569822) (lf 3178801)) (node (lf 33537051025429) (lf 103915996946589) (lf 136904835915977) (lf 3391845)) (node (lf 125906229469349) (lf 97926681079912863791333380) (lf 132507192107217) (lf 13087473688))) (node (node (node (lf 4765048839) (lf 131952670539816) (lf 4765048839) (lf 4765048839)) (lf 16040468655) (lf 62127843385361) (lf 3326211)) (node (node (lf 1220629) (lf 136354743648356) (lf 1220629) (lf 1220629)) (lf 170427993702438) (lf 13060772240729089523746) (lf 3350935)) (node (lf 35736342749213) (lf 69823216705567) (lf 1925227) (lf 3457393)) (node (lf 1035923583015338118) (lf 44535120453701) (lf 2023635) (lf 105563585773596))) (node (node (node (lf 40134925950981) (lf 139650057355316) (lf 40134925950981) (lf 40134925950981)) (lf 62126769446953) (lf 2785348) (lf 3408153)) (node (node (lf 86321931657349) (lf 17047576702) (lf 86321931657349) (lf 86321931657349)) (lf 1116998273120665752) (lf 1044961022799544484) (lf 3375433)) (node (lf 106113677910161) (lf 35738356162593) (lf 132507057823949) (lf 3309947)) (node (lf 128104984289445) (lf 7969930299079227113608) (lf 136905775456441) (lf 105563719991326))) (node (node (node (lf 110512261177481) (lf 15436611648) (lf 110512261177481) (lf 110512261177481)) (lf 132503030800529) (lf 1827035) (lf 3162407)) (node (lf 119309428007063) (lf 35738221977629) (lf 62129454227497) (lf 3539285)) (node (lf 1368227) (lf 869299194036617376) (lf 132507192058063) (lf 13087408144)) (node (lf 1925293) (lf 1053962173398220994) (lf 16980598973) (lf 1335350))))) (node (node (node (node (node (lf 1106053) (lf 13422362659) (lf 1106053) (lf 1106053)) (lf 1925307) (lf 5167947789) (lf 70927023595583)) (node (node (lf 918828892453707908) (lf 16913006656) (lf 918828892453707908) (lf 918828892453707908)) (lf 1466419) (lf 2072781) (lf 3375401)) (node (lf 7969822186296669536392) (lf 106115557187741) (lf 66528037642281) (lf 3490135)) (node (lf 55528357437477) (lf 1614019) (lf 140203773452495) (lf 136349106503696))) (node (node (node (lf 10000343173) (lf 17046986878) (lf 10000343173) (lf 10000343173)) (lf 15906349229) (lf 14966989007) (lf 70927023808577)) (node (node (lf 6493974569610265067656) (lf 15436677192) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1387141674136010772) (lf 17114587295) (lf 3522869)) (node (lf 1302559) (lf 9298023808194401632412) (lf 132506789388457) (lf 3342697)) (node (lf 8412490009117514285188) (lf 1026932878448541828) (lf 1085498367919587504) (lf 15771828248))) (node (node (node (lf 13355835527) (lf 105565196386356) (lf 13355835527) (lf 13355835527)) (lf 16040583343) (lf 14027432137) (lf 3547567)) (node (node (lf 29139004497941) (lf 16108011632) (lf 29139004497941) (lf 29139004497941)) (lf 136902151184565) (lf 59930162520133) (lf 3522881)) (node (lf 35736342732825) (lf 140200686117051) (lf 1941739) (lf 3506547)) (node (lf 57727112241161) (lf 57729259970569) (lf 1859763) (lf 10469859356))) (node (node (node (lf 79790579942186610048679940) (lf 1884214) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 97318524493969) (lf 22952001606) (lf 3277083)) (node (node (lf 87421443301523) (lf 139654620758136) (lf 87421443301523) (lf 87421443301523)) (lf 8254890043) (lf 131407143297191) (lf 3539273)) (node (lf 12953329821) (lf 96718788228421268288176160) (lf 139104127590605) (lf 3408255)) (node (lf 8560081976655523119240) (lf 647245) (lf 136904768684216) (lf 10604077086)))) (node (node (node (node (lf 1335431) (lf 1884195) (lf 1335431) (lf 1335431)) (lf 4094042157) (lf 15906480325) (lf 14093889002893577404510)) (node (node (lf 87420906365063) (lf 1884355) (lf 87420906365063) (lf 87420906365063)) (lf 3959873587) (lf 138553096503452) (lf 3522857)) (node (lf 50029859676187) (lf 139100906021021) (lf 132506789404901) (lf 3318163)) (node (lf 55528894341157) (lf 1613893) (lf 9372022478413690945710) (lf 86871619387416))) (node (node (node (lf 11074117765) (lf 11274838056) (lf 11074117765) (lf 11074117765)) (lf 7449485359) (lf 16040845519) (lf 3162371)) (node (node (lf 7674638256168252833928) (lf 136352864600136) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 846777897163571348) (lf 14967054497) (lf 3506487)) (node (lf 105014032031887) (lf 35738356211759) (lf 136905372803273) (lf 3211631)) (node (lf 10846892702916925472774) (lf 12027628456416746422278) (lf 1085497268139327664) (lf 139648178307096))) (node (node (node (lf 1122313) (lf 125356405981236) (lf 1122313) (lf 1122313)) (lf 62125695688745) (lf 16174948553) (lf 3211535)) (node (node (lf 1946329093) (lf 16107044971) (lf 1946329093) (lf 1946329093)) (lf 106115288604825) (lf 13134568226422340206660) (lf 3342661)) (node (lf 10625612834976808796184) (lf 140200551866527) (lf 1941613) (lf 3424633)) (node (lf 10920940892388331913224) (lf 12101532530700077006856) (lf 17114783975) (lf 16912711708))) (node (node (node (lf 110511187370119) (lf 16643981366) (lf 110511187370119) (lf 110511187370119)) (lf 132503030849681) (lf 16711885001) (lf 3277089)) (node (lf 1253401) (lf 12685107355) (lf 8781695141208057757862) (lf 3293515)) (node (lf 12953329809) (lf 106115691421873) (lf 9298226494919463764140) (lf 83572547584016)) (node (lf 385069) (lf 876635) (lf 13946306040904549089338) (lf 16912728094)))) (node (node (node (node (lf 873787397950718084) (lf 1925283) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315234853) (lf 6376005711) (lf 14093884496544365527102)) (node (node (lf 113811198828687) (lf 16107044931) (lf 113811198828687) (lf 113811198828687)) (lf 12148170899) (lf 8523604047) (lf 3260715)) (node (lf 120407194820755) (lf 106115557073053) (lf 136905372803303) (lf 3228003)) (node (lf 99517413531813) (lf 6778626117) (lf 111225344864161882050265136) (lf 98966247473176))) (node (node (node (lf 1105927) (lf 15436415016) (lf 1105927) (lf 1105927)) (lf 11879702695) (lf 1712209) (lf 3252619)) (node (node (lf 10134659219) (lf 15301697636) (lf 10134659219) (lf 10134659219)) (lf 34638307680295) (lf 1712289) (lf 3211583)) (node (lf 8191210140627843072142) (lf 69823350956063) (lf 9150666052579048063144) (lf 3342703)) (node (lf 127004935774343) (lf 1035937878814244998) (lf 203417839222834) (lf 92369446043676))) (node (node (node (lf 40134925950983) (lf 131953475846196) (lf 40134925950983) (lf 40134925950983)) (lf 62125695672361) (lf 8855378520966094717072) (lf 3178773)) (node (node (lf 86321931657363) (lf 2064491) (lf 86321931657363) (lf 86321931657363)) (lf 864792845361676440) (lf 130307766132901) (lf 3260743)) (node (lf 88521357598865) (lf 1581121) (lf 13429734148749316948012) (lf 3539321)) (node (lf 128104984289447) (lf 128107668906183) (lf 25233981561) (lf 92369580261406))) (node (node (node (lf 110512261111941) (lf 13087801408) (lf 110512261111941) (lf 110512261111941)) (lf 132504104607917) (lf 136354006106264) (lf 3260709)) (node (lf 153933775577096) (lf 35738222026805) (lf 1908841) (lf 3391829)) (node (lf 417827) (lf 869299194305118384) (lf 13503521126143666798638) (lf 98965710602256)) (node (lf 1433773) (lf 1794255) (lf 17114816731) (lf 12080021539)))) (node (node (node (node (lf 2483200005) (lf 16644333688) (lf 2483200005) (lf 2483200005)) (lf 11879686285) (lf 6375989263) (lf 1148555359906676926)) (node (node (lf 82208726765350394861289480) (lf 2064451) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 1387141674136125476) (lf 17114587355) (lf 3277107)) (node (lf 33537319477269) (lf 139100905971885) (lf 136904835915945) (lf 3457381)) (node (lf 125905424130181) (lf 125907840344261) (lf 132507192107185) (lf 109961363914776))) (node (node (node (lf 10134560903) (lf 136350717116456) (lf 10134560903) (lf 10134560903)) (lf 12819226791) (lf 14027448521) (lf 3350935)) (node (node (lf 29138736029715) (lf 16913301604) (lf 29138736029715) (lf 29138736029715)) (lf 170428463505446) (lf 15504023779) (lf 3375425)) (node (lf 18144022437905) (lf 69823216672815) (lf 893035) (lf 3482023)) (node (lf 1384489) (lf 57729259987013) (lf 2023603) (lf 13087506460))) (node (node (node (lf 22541666230281) (lf 12885426230) (lf 22541666230281) (lf 22541666230281)) (lf 62125695639569) (lf 22817570836) (lf 3424537)) (node (node (lf 99516339658901) (lf 136355548954736) (lf 99516339658901) (lf 99516339658901)) (lf 1531963) (lf 1062975421309026468) (lf 3408201)) (node (lf 10805829777) (lf 70922862567457) (lf 132507057823917) (lf 3342715)) (node (lf 128104447385737) (lf 8560226109437932765320) (lf 136905708339416) (lf 13087522846))) (node (node (node (lf 110512261243017) (lf 12885778496) (lf 110512261243017) (lf 110512261243017)) (lf 132504104607889) (lf 1794259) (lf 3211559)) (node (lf 119309428007049) (lf 35738221912093) (lf 66527500738633) (lf 3359063)) (node (lf 1466531) (lf 869298094524989600) (lf 132507192058031) (lf 109960827043856)) (node (lf 1433763) (lf 1679437) (lf 16980484285) (lf 12885426211))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd922f7c5450bdd 0x822475c13d0662 0xf7a1a3c3470696 0x1d8438e48ed8a42) (w 0x192437f84688e3b 0xa2406682a091df 0x23ce3b286fe91e3 0x1d9435448f58dba)) (q (w 0x3cc15d865b11ef 0xae247cc0cd0512 0x64c0fa833f0356 0x18c431b86710d2a) (w 0x23ee002862f0c6a 0x23f62df85c709d9 0x16f62de85c30c31 0x11ac2e1c8f30cb5))) (q (q (w 0x184c2d982ba91ff 0x190c32287690d5e 0xaea321c7030e0e 0x1d943b146458512) (w 0x44c06d81248e07 0x44e321846a81b7 0xb5441646438936 0x156c4274763910a)) (q (w 0x1fba3b4c85710b6 0x422480c88702c2 0xb14416490382b6 0xd2410449058592) (w 0x11c44574345868a 0x11bc3cf490788e6 0x179a484c9070f56 0x1d9437a490b8a6a)))) (q (q (q (w 0x584442490d8dfe 0x1d84360490f8fda 0x244e16987629223 0x1d8c48982cf107d) (w 0x119c48684628ec7 0x19243a185b69227 0xb24166883e8e87 0x245e1a88208922b)) (q (w 0x4240b6815b0fb9 0x1c1639f87049233 0xae448dc8f70d41 0x247e3b086f6923b) (w 0x248642f82cf1055 0x244435149238f32 0x1e6c16887aa924b 0x1e6a3b1c7630f2a))) (q (q (w 0x249e48287950586 0x22ca494c47110f1 0x11c43f0492b88e2 0x20a416a8858925b) (w 0x17c4300492f922a 0x67445c82089263 0x184a499c17b032e 0x14bc2f349358666)) (q (w 0x24e62df82ae926f 0x1f5a49dc2710411 0xdfa49ec7dd059e 0x11c43e0493f84f6) (w 0x250e14482a29283 0x241442382cf1051 0x1a6438786ee920b 0x8224a2c1f507e2))))) (q (q (q (q (w 0x106c23349478b06 0x252613d83768837 0x1a6a4a5c5830b4d 0x250a34dc1f50c7e) (w 0x1d843a6491d923a 0x250c2eb894d8d46 0x2476144891c929f 0xc540cb834706ed)) (q (w 0x254e2da84d292a3 0x255642282c91055 0x10261f0840907c5 0x1a8a4abc21b0411) (w 0x227400b49598ec2 0x1c4c352489d903e 0x2576151895b8df6 0x2586144895f88c6))) (q (q (w 0x258e38f873f0df1 0x1e824b2c4d308c6 0x1bea4b3c7a909f2 0x172c2f049698e26) (w 0x25b616585e092d7 0x7a24b7c16d108d 0x1d3a4b8c17b02fa 0x17543a7c6c30ea2)) (q (w 0x1d324bac36912e7 0x175c2318977923e 0x1a6634c81f492f3 0x12e24bdc5cb0bc5) (w 0x7aa4bec15b094e 0x16924bfc521036e 0x10341fe4981881e 0x260e25c842b08fa)))) (q (q (q (w 0x2616138819703d9 0x261e2b182730b5d 0x192632486ff08d5 0x1a8c15d86410d55) (w 0x262e4a189898512 0x1f7e3ea87df002d 0x26360b1831b06fd 0x21124c7c07b0205)) (q (w 0xae24c8c799059a 0x1d8434449938666 0x17c430c49958d46 0x2666031876e932f) (w 0x1434a87490c69 0x1374112856c9337 0x8940f6499d89b2 0x8224cfc56d0442))) (q (q (w 0x1bb24d0c30d063e 0x1d8436f49a38e92 0x159c26c49a58dee 0x26a62b384da934f) (w 0x8224d5c2890571 0xd52191c30f0646 0x26b609b813305e6 0x2ea31ec63f0c79)) (q (w 0x1bdc22e40bb852e 0xe3c26c463f8c82 0x1c4c38349af88ba 0x3aa4d8c6af0e0f) (w 0x62c0e440eb8172 0x26aa4dac4fd1367 0xe4c43c49b78666 0xbd41bd49b990f6)))))) (q (q (q (q (q (w 0x10942b283fc9377 0x15961c485ad0b4e 0x26f62d682210b49 0x6ea4dfc5a50ade) (w 0x8224e0c23703aa 0x26c415e49c38bf2 0x11a614484691363 0x1992372c7130dc9)) (q (w 0xc5c1a246658c8e 0x27160a9837f06fa 0x1ee24e3c39308b9 0x18d400249c98192) (w 0x1bdc23046358c6e 0x8fc11b837a8c6f 0x19428183ca9397 0x21341c9884e939b))) (q (q (w 0x21941c98862939f 0x1a3e323868e93a3 0x822358c6470d61 0x3344a149d3836a) (w 0x191e32386a693ab 0x3e2353c99b03e9 0xe3c26e499b8192 0x1a540fa49d78306)) (q (w 0x276628188ba8d2b 0x822376c6ed07e1 0xc2c10449db860a 0x22043de830b863a) (w 0x1cf639f873c93bb 0x277e1c984fb0791 0x1a8e35187610cb9 0x1f024dac25d1369)))) (q (q (q (w 0x88c15749e18192 0x279606682a293c7 0x1b8a4f3c34111f1 0x3344e449e98e7e) (w 0x27ae4d284629393 0xaca4f6c5b31269 0x1b0c1b449ef850e 0x27ce2b484da93e3)) (q (w 0x19724fac5b30c25 0x27e623189f7923e 0x18be318862f0009 0x18da318c341057d) (w 0x190632e86378c82 0x1984345c73f0d15 0x3cc2e1846c93f7 0x27f64d8846c8b87))) (q (q (w 0x15344e149ff8512 0x11844fb80f29387 0x5cc0bb89e49403 0x281622c85c89407) (w 0x197a503c38f08b9 0xcc415f465f8ea2 0x282e2f8861a9413 0x1bda4e0c17d1381)) (q (w 0xca415f46f79222 0x1bfe37f846c9223 0x3ae09a80eb026d 0x277a506c34f0c45) (w 0x1c8426a49df8dba 0x1d943434a0f8e26 0xd0432146a98d52 0x284619889aa8c87))))) (q (q (q (q (w 0x2832509c0bd08c1 0x1fc0854a0d8bf2 0x285e1308366942b 0x276a50cc2cd0bc9) (w 0x11cc2ef49db8622 0x177c23783b49437 0x8fc310842b8856 0x1341c4817d0376)) (q (w 0x216c4ff8870943b 0x287e1d481a90be2 0x177a510c91b0541 0x10ac30c4a2388de) (w 0x138c50e896d143e 0x1341c484e70b9a 0x28762e68a228857 0x27fa50fc5cd0bbd))) (q (q (w 0x14240e649ff8752 0x1d94471868704ba 0xed421286ff0b5a 0x8dc03282c71112) (w 0x25b40dd88430bc2 0xea40be89ff10ba 0x21cc50e88b30712 0x10ac0d4804d0f5e)) (q (w 0x173427184e71436 0x138e2398a188857 0x139e24d83370c25 0x1bfe15185b509a1) (w 0x14240e689fb01f1 0x1940e649ff80ca 0x3243dd4a198a12 0x180426b82ac943b)))) (q (q (q (w 0x178c2dc85bf09af 0x15a41a34a258bce 0x17c418a860106f2 0x171410d82ac944f) (w 0x2512514c2210c02 0x1782086c10d021e 0x13c2087c5cd0a2e 0x28ae2e68511097e)) (q (w 0xf3a516c5890411 0xe4c23149a5934a 0xdfc10d82b4945f 0x28ce24d88e69463) (w 0x28d6235890d08c1 0x1dfe032805f0efd 0x276e18a88d913b5 0x82251bc0bd055d))) (q (q (w 0x187251cc307062e 0xe3c26f4a3b894e 0x28fe32080f0947b 0xab2520c9b908c5) (w 0x290e0fd8295034e 0x1b8e371870508d9 0xf2a382c42d0b19 0x23d41e546e38dc6)) (q (w 0x1cee3a8873a91eb 0x133a3a8c7390b31 0x153c300496392c6 0xdfc13b8344948b) (w 0x273c2314a4786f2 0x110c25c4a498776 0x2936486845c9497 0x293e474849b0fdd))))))) (q (q (q (q (q (q (w 0x1c7a37dca0f0df5 0x14442f2471f8e7e 0x1cec370473f8b9a 0xdfc13a83448dc3) (w 0x291426a473b86f2 0xad415781830b8a 0x6a41d484f0941f 0x294e479874a94a3)) (q (w 0x118252ac5d308d6 0x295e2e9897792ee 0x180252cc50b114d 0x180446c4a5b8ab6) (w 0x255e11c895694bb 0x255a52fc04309e1 0xdfc15782b5052a 0x298e2e382ac94c3))) (q (q (w 0xf3a532c5cf09e1 0x171c1584a67887a 0x29a622785ac8b8f 0x18f40024a6b8a4a) (w 0x29b62e784ec8c7b 0x22ea537c063079d 0x11aa538c5070a02 0x29d61c98a73949a)) (q (w 0xac253bc4430b59 0x1c07649e393c6 0x121c2b540098012 0x16e43008a25044a) (w 0x29e62f185bf055a 0x1b1a4f5c9eb0795 0x270c30d46c78d92 0x1e2412f88e094f7)))) (q (q (q (w 0x113c28c83e284bf 0x5841a2837c94fb 0xc64184820894ff 0x19a636486689503) (w 0x24da37dc6fb08b9 0xecc53e493788de 0x175c3a7836894fb 0x18742c189c29507)) (q (w 0xca430e4a858c42 0x2a1e2d985e90576 0xe741f889a30d99 0x189c31588e28d9b) (w 0x2a2631588e09347 0x2a2e28585071159 0x15ec50689171509 0x9dc1bf49178b9e))) (q (q (w 0xd3c30e4a0d8622 0x1802546c9c30412 0xabc53085c50a8e 0x23a2530c31506f2) (w 0x16e43104a8f8c4a 0xe4c45f461f8c3e 0xa5c07646219162 0x163e2a4858e81db)) (q (w 0x162a1dcc3890771 0xe241da458b8a92 0xe2e1c5845a876b 0xe921d3c387074d) (w 0x5f40dd43a5870e 0x6f60be81bc8377 0x16321dbc389076d 0x151c2b5445b8a92))))) (q (q (q (q (w 0x15b62a3856c8ad7 0x69a2b7c5470add 0x5ec0d241a782f6 0x16360bd8956834b) (w 0x1562382c5490e09 0x14fc2ab45598a7e 0x6c60ba81b08aaf 0xa4a0d7c175035d)) (q (w 0xe041ce429382ee 0xebe1c183ae873b 0x15da2bcc5410af1 0x150c25e45778a82) (w 0x64e0b98192897b 0x25fa0cac1730329 0xb0c4c2495780e2 0x261640089dc92ff))) (q (q (w 0x260a4eec31f1451 0x7f42b24983870e 0x267e2a3899e8acb 0x1cea102c2051485) (w 0x125c20d473b82ba 0x25460bd89508837 0x1247dc17311f5 0x18cc002463b8c76)) (q (w 0x1631c80048c67 0x7d205ac6550169 0x1a4c0fa46398d22 0x7d634b81f48cab) (w 0xbaa149c69f0525 0x1ba41f842eb8d66 0x1a4e37583f08d23 0xfc234bc6ef07e1)))) (q (q (q (w 0x1bcc21143f18de2 0x1a7e38b84bc8847 0x12f2359c71b0979 0x1c6425e46e98e2a) (w 0x1bae3a285b6897b 0x17ba2dbc7470b6d 0x1d742f746ef8ebe 0xbae3b282ea8bdf)) (q (w 0x1baa211c7650845 0x1c4c33146eb8ec2 0x194e36486528cc7 0x19f205ac6c90169) (w 0x1d64368467d8eb2 0x18e63ac86388d93 0x19ca348c7590d21 0x1d6c31946738eb6))) (q (q (w 0x19563ad86548c67 0x1ba2349c75b0d25 0x1d2432c46d18eb6 0x19d63a486748cb3) (w 0x1b52340c7490d01 0x1d2434f46d58e92 0x19de39986768d3f 0x1236bc7330dad)) (q (w 0x1ccc0fa40058e66 0x1b6638786d883eb 0x1a5a31dc70f0c75 0x1af435d46978e1e) (w 0x19ee35e867a8d77 0x5a342c6bd0d09 0xe1c00b46bd912a 0x1ba64018016870f)))))) (q (q (q (q (q (w 0x5a1c4c389002d 0x20c400b438d871a 0x1bce44680168de3 0x5a387c88b002d) (w 0x228400b471390ee 0x1c5e45180168e2b 0x5a38cc899002d 0x223c00b471b90c2)) (q (w 0x1d163ce80168e67 0x5a3a3c84b002d 0x1efc00b47498efa 0x5600a83fc802f) (w 0xff23acc80507f9 0x441fe400d801a 0xff640b87588023 0x1ba235ec8170d79))) (q (q (w 0x6041c646e982e2 0x1ace0bc86b2871b 0x1b4225ec1790979 0x5e434f46d182f2) (w 0x1bc63fa86f08d3f 0x1c3a379c80d0de5 0x2004389470f9012 0x1c5641187148e27)) (q (w 0x1c6238bc8270e2d 0x1ff438d47199036 0x1cce40887328e37 0x1d1a3a2c7930e89) (w 0x1dcc3a447478ff2 0x5e3da80168e93 0x1bfa3acc2c312a1 0x25cc1b546ff8316)))) (q (q (q (w 0x62c4a9829e8eb7 0x1be0378a7c8ebb 0x22923afc2fd0f9d 0x1a9a3b0c50b0a02) (w 0x69a145c28d0516 0xa615889e30052 0xa364ac871d0eb9 0x3400880151139)) (q (w 0xe8c1f246a791aa 0xaea3aec525089e 0x1ac415d47658662 0xa542af83268ee7) (w 0x171c15a82b109b6 0x1692193c527033a 0x423bec55d0896 0xa823cec49f0946))) (q (q (w 0xa242ea87bf929a 0x200e3a783648bab 0x2016227853307c5 0xd4a418c57b0b4d) (w 0x17c44cb861d048e 0x126424a86969097 0x23041c988b290c3 0x222e144876490ef)) (q (w 0x2236315826112e9 0xac2447c97311d5 0x13e442748958336 0x13e4471489990ae) (w 0x13e443648a19182 0x13fc46048a390ca 0x13fc3f048eb9166 0x1414452494d8fc6))))) (q (q (q (q (w 0x13fc431495189f2 0x189c474495390ca 0x25d627c88e092e7 0x13e44634a29917e) (w 0x213427f884e9487 0x22fc27f88b094fb 0xa2451086449523 0x1d3c2eb4a218662)) (q (w 0x2a4e01882ac8e9f 0x824102c205052a 0xdfc1bc89dd0472 0x32422f4a9594c2) (w 0x1044112856a952f 0x16e42df8601055a 0x2a6e48f84629533 0x165254ec5f10c39))) (q (q (w 0x2a5254fc54f0ae2 0x8141574a95862a 0x9ac1044205852a 0x15042ca4aa184ea) (w 0x5cc0e44aa38a7e 0x1ac44e4aa582ea 0x1a5c396855880d7 0x2aa614882ba954f)) (q (w 0x2aae28384fd1179 0x15aa556c0c101e5 0x1c4a557c6010822 0x2ac60068011002a) (w 0x2ace0328393079d 0x1c5a55ac1ad0579 0x1c5e46e800d0022 0x184a55bc34d06f5)))) (q (q (q (w 0x7d435c433d867a 0xdea35cc2e10686 0x18ec33c4ab98652 0x8bc3084abb832a) (w 0xe0422e4abd845a 0x2b0616e82b4957f 0x2b0e13186390d39 0x1342562c18313dd)) (q (w 0x90c4d04ac78a86 0xafa564c17d0a92 0x72a565c22d0456 0x1f3a566c17502e6) (w 0x1d5a567c3150626 0x16d415d4ad18cca 0x2b56174834295a7 0xd1256bc57b0b59))) (q (q (w 0x1941e64ad98ac6 0x2b1e29f8ac695b7 0x69a56ec035070d 0x14c07b4adf8ac6) (w 0x5400886f295c3 0x70415e46f3801a 0x3e44fd81ce95c7 0xc5441189da93f7)) (q (w 0x2b760bd8adc95cb 0x238a558c8811561 0x133a3c5c78b04fe 0x1842267c53f0a86) (w 0x16044cb4ae78bda 0xc7c2b1893095d3 0x2bb614382ae95d7 0x2b661bd8ad90b5d)))))))) (q (q (q (q (q (q (q (w 0x2bbe12582530d31 0x23dc38189ed0575 0x9b41a38a7a93db 0x5741bd4a7b84ee) (w 0x57456c4af184fe 0x1a9a0aec27f08a6 0x1802229c4410892 0x158c3004ad98bea)) (q (w 0x2b72579c2091342 0x5438b4af58022 0x15c430a471791ba 0x276628489d895ef) (w 0x2be613b826d0411 0x2bee2a6861911b9 0x2bf60bf817b0559 0xd1a57dc54915f5))) (q (q (w 0xc4c57e4aff95d6 0x4438c4b018f6a 0xaea581c8d1002a 0xf82582c6bf11ee) (w 0x27b2204c409074e 0x90c0dd49ed8666 0x27c2121c4f109d6 0x2a4c15749f18cbe)) (q (w 0x2c1e20889309527 0x2c262c183510c35 0x1722585c5cb0bbd 0x2b7c1564b0d88fe) (w 0x16e42df86011526 0x2b7e214845a9527 0x1172587c0930d4d 0x79a588c72112d2)))) (q (q (q (w 0x60c1584b13837a 0x247c3a685d6962b 0xe6c065845e962f 0x13ac21584ec9633) (w 0x21a215c5cb0c06 0x2ae05580ad004a 0x129458dc43f0971 0x104c0918086963b)) (q (w 0x2a4056821f005a 0x1d4070810a805b 0xd1c1888a308247 0x28c65308840843f) (w 0x119a58fc2251261 0x10941da4b218922 0x173c2bd8a7a9647 0x297e0208a5e94f7))) (q (q (w 0x25ea592c55d0b5d 0x191c152497b88e6 0x13e441e42a58306 0x3a40844b27906a) (w 0x48c07386f09653 0x2a4e5498a989657 0x2cb6082803f0215 0xe72597c5c709b9)) (q (w 0x136a598c62f0d96 0x20f2599c55f0342 0x17342f04b358a0a 0x2ce60688a34966f) (w 0x1bea59dc3930c7d 0x1d2c2e946fb8726 0x2cfe25f84da967b 0x13625a0c5230bc1))))) (q (q (q (q (w 0x2a5a5a1c511097e 0x14442f04a978726 0x106c2114b458b9a 0x106e47985730756) (w 0xde430f823d1471 0x108e4e28153069a 0xf3251cc49b1469 0x113c2d746dd8dba)) (q (w 0x2d264b18462968f 0x12e25a5c2610b31 0x5dc15c4b4d889e 0x294c2eb4b4f82ea) (w 0x24fa5a8c46d14a7 0x23dc3a5493f8586 0x3ca5a9c2bb0bae 0xa5c56e49f993f2))) (q (q (w 0x170a56ec2b5055e 0x3240794b558192 0x175a5acc14716af 0x23cc2364b5b8e96) (w 0x2d725afc74b16bb 0x1d2c2ec4b5d8706 0x2d7437a4b6191e6 0x161c1d884ea96bb)) (q (w 0x67415a4b638b9e 0x15ec30c4b658592 0x2d7455f4b678b9e 0x2d761628378957f) (w 0xad25b4c0d10541 0x11b25b5c19d0586 0x1d342ec4b6d96c2 0x2dc6289824296df)))) (q (q (q (w 0x2dce2f883190c01 0x2dca5bac3290575 0x1dcc3844b738ad2 0xcc40a088f896ef) (w 0x2dee2f88b0896f3 0x172c2f883511475 0x51c06489f896fb 0x263e0ab898e96ff)) (q (w 0x4025c0c2c7055d 0x287a0abc15700f2 0x25a42324b838a3a 0x179a232c2a10d4a) (w 0x177a5c2c47305a6 0x287a5c3c5cd0a2e 0x156c26d4b898a22 0x2e361d284dc9717))) (q (q (w 0xaa426d4b8f9352 0xc5449b8a789723 0xb3c0f54a79858e 0x16cc5a94b9380da) (w 0x2e5e28585d8972b 0x29925ccc2c514c1 0x29961d984bf036e 0xa825cdc2890dd5)) (q (w 0xe0c5b64b9d8512 0x2e860ce82b0973f 0x17625d1c23d0b49 0x8fc1be4ba58a02) (w 0x1d3c1b54ba783ca 0x2b662ad8ad88e9f 0x13723aec0750eb9 0x5b45304ba9897e)))))) (q (q (q (q (q (w 0x247c5b74bab858a 0x2eb6199836296df 0x109e21384290c3d 0xa245d7c3330575) (w 0x2ece12e85989763 0x17824fbc9f701e9 0xc8452d4bb5858e 0x2f45764bb78be2)) (q (w 0x2ee622085ac95db 0x7a25ddc18309c1 0x113c1f24bbd836e 0x2f065298466977f) (w 0x2f0e0158033020d 0x13c4276842d0769 0x67406c82b0978b 0x2f2603f8108978f))) (q (q (w 0x128c5744bcb88e2 0x2f3606680f295d3 0x2f3e0ce82950559 0x7aa49dc2651275) (w 0xee25e8c1b504d2 0xf6c1f2842d0086 0x2f4e01983a68773 0xf2a5eac5cf09d5)) (q (w 0x173c2794bd78382 0xcfc4a24bd98af6 0x10341d24bdb8676 0x136426d803517bb) (w 0x12fc5f0c55b17bf 0x145c2e685df08de 0x2f9601a81a497c7 0x136c5f3c4d90446)))) (q (q (q (w 0x2fae19087bc97d3 0xaac0f6823703d1 0x58455b4bed9342 0x314069863c956f) (w 0x4400a874497df 0x4623a2c7a7001a 0x111c0084bf185e6 0x14144634bf3887e)) (q (w 0x23440068b0297eb 0xbc01281e29607 0xc401381e2804b 0xbe14582a0804f) (w 0x11aa099cbf10265 0x2ad40c9428b94a6 0x1a6434a863b0cea 0xaf401e846c94a7))) (q (q (w 0x1d5c3a586b111e6 0x1a1c47b82bc97e3 0x206412e8aa517ef 0x5dc0ba84f70a5e) (w 0x2fee2e6880e97f3 0x14444074bfd8bbe 0x1abc383846a97ff 0xa2a601c6451803)) (q (w 0x2b442ec4c058936 0x2f451a4ad181e6 0x302628f880e980f 0x5cc605c39309a5) (w 0x1d4c2ec4c0d82f2 0x3843744c0f8d16 0x189c6024c1181b2 0x16a622785a8980b))))) (q (q (q (q (w 0x2b2609c49b08d5 0x118260ac45502d6 0x9745524c1796de 0x2cfa60dc5071833) (w 0x202c407819d0ab6 0x178a60ec4f709fe 0x1ac415e4c1f97f6 0x5d42ec87571843)) (q (w 0x30963fd8c2382ee 0x13dc613cc1f103a 0x26846088adc9853 0x2f4403783e51857) (w 0x203c40c844f00fe 0x5c427f84f9100e 0x30a460f881d1026 0x1fc5f64c2d984e))) (q (q (w 0x136c40385c714c6 0x204c0b8855b183a 0x6dc6154bed833a 0x12fc0f484dd036a) (w 0x1414403880f00fe 0x202c0ce8bed1032 0x20744098171185a 0x2fb66138c29183e)) (q (w 0x13642bf89a115b9 0x1bc2ad85a51822 0x202c40c844f097e 0x14042838807101e) (w 0x309c5f687f30a16 0x207440981711852 0x543744add983e 0x104c23e800d0022)))) (q (q (q (w 0x305405784b90862 0x96c3b8816b08aa 0x2a9440c804f0492 0x204c6078c1b159a) (w 0x15fc56c82088dd3 0x136c2d282a90342 0x202c22784bf0ab6 0x140440c8807101e)) (q (w 0x1ba427b85070a16 0xb1440e87f30ffe 0x5c456e82cd0592 0x173c51d46e99026) (w 0x1fec2858c22954b 0x141460e8818959b 0x2b343f98c2315bb 0x201c239881d0ff6))) (q (q (w 0xaf2374c6e908e2 0x1eca566c17702ea 0x1abc331848b16b2 0x1fec3748791159a) (w 0x2b7428587f296b3 0x24ec0da81e495bb 0xb0c0ce8bcf0412 0x206428387f3101e)) (q (w 0x204c0b8855b0ad2 0x2d1a5f6c4f7062a 0x1fcc283881904da 0x136c0d0819d0412) (w 0x2fb430085c10bea 0x1ffc18a881302e2 0x2b7440384f716b2 0x4e45004171984a))))))) (q (q (q (q (q (q (w 0x13e43f98819127e 0x3240b8880b0a02 0xc54612848b0f66 0x1ba43c88b590ffe) (w 0x20745fd8bb482e3 0x2fec2f04add82e2 0x121c0d183a496b3 0x12fc2ad84db09b2)) (q (w 0x203c40c880b17db 0x1fcc40385090a06 0x207427b8b590596 0x11bc5fe4bfb82e2) (w 0x5c440e84f717f6 0x1ecc0a3899a97f7 0x72c34686630916 0x1fcc5fd817302ea))) (q (q (w 0x1ba43c88b590596 0x5c440e8add0ffe 0x4e45aa87b28d1b 0xf941d489830916) (w 0x1dc4237845107c6 0x13c032805f100e 0x2d6416587f30d1a 0x207437487911026)) (q (w 0x2fe43ff43e382e2 0x2074409846f14f2 0x1a363fd83e302e2 0x201c0328bf70395) (w 0x5cc0bb81750d1a 0x2fec37487910ff6 0x1a3460487f28d1b 0x5c60b8881d07c6)))) (q (q (q (w 0x27ca1f1c9b108d5 0x11cc2f1468d8342 0x264c4bd88248dd3 0xde23b8c17702ea) (w 0x173c505481382b2 0x23f24d8c57b1337 0x14c42f04a79847a 0x103e20783a495bb)) (q (w 0x18725fbc2c902ad 0xc145e74bf98b9e 0x5c44104bfb8586 0x2ee62c08bb882e3) (w 0x10aa1dcc4370771 0x145c4074bfd8af6 0x304623985e6981f 0x5cc4ea891b1599))) (q (q (w 0x179a48dc1710fee 0xd6c4d54acd88de 0x5d416787ff0ff6 0xde260dc1710fee) (w 0xca41ad87ff02c6 0x2d3c3fd416385ea 0x1eca0b1cc1b02c6 0x1fdc245846101a2)) (q (w 0x11c450a4c1b82e2 0x306e60d8820942b 0x140440c8a5b1015 0x58c3f94c1d8a0e) (w 0x34417a87b3183a 0xa8c14f85d90f22 0x1fdc0b981771406 0x1d342f485d702e2))))) (q (q (q (q (w 0x247c35886470e86 0x207460d86fd0dea 0x58e410817902ee 0x30343908969138d) (w 0x5cc5ff880a82e7 0x203a0b9c16309ee 0x58c0b988070a3a 0x246c3c881631822)) (q (w 0x1fec48d879105a6 0x1aac4db417382c6 0x17a42f886eb104a 0x1fdc0bc817702ea) (w 0x173450d417782e2 0x246c3c88163101e 0x209451d87d282f3 0x2d3c4db8a110652))) (q (q (w 0x206460c868711ee 0x5e427b8c0f0bba 0x58c0ba82d50fe6 0x1ffc0bb891b0f22) (w 0x20840b887f702e6 0x1ab43458c1882e3 0x13dc60787711032 0x5cc3ff816302f2)) (q (w 0x5ce0b8891b0f22 0x5cc3f98c0916b1 0x58e3fd816302e2 0x40a0b8c2cf1025) (w 0x17ac375410380fe 0x5d64ad846082e7 0xf820bbc51717f9 0xd41d241798752)))) (q (q (q (w 0x158422585ae806b 0x5ac22a84b88bd3 0x12f61c284bc8e43 0x1aca34fc3850d3d) (w 0xe1436846b3870a 0x1b462068bd2870b 0x1d72037c47100dd 0x146c5e8475d88e2)) (q (w 0x1e461648bc68ee3 0x2aca3d9c2c714c1 0x14fc55347d38a06 0x1fde1328ba68fe7) (w 0x13ca20dc4970835 0x1e42277c4ef0b76 0x10e420d44f3852e 0xf8401984088837))) (q (q (w 0x1fee28088b48f23 0x1ffe41f80711139 0x20da403c01515e9 0x26643cf480b94b2) (w 0x1efc2ec477f8efe 0x203e35987428f7f 0xe4c409c9a508b9 0x20760b18b309033)) (q (w 0x1184410c95b054d 0x246e30082f5104b 0x1ef24cccb7b1519 0x145c43e49a58916) (w 0x28462e6887c9407 0x290252cca0312da 0x3d432e891f17c6 0x177c237887900ca)))))) (q (q (q (q (q (w 0x1ef4064887d0b9a 0x2964416879b0916 0xb346084a599406 0x3ca501ca0314b2) (w 0xb8c15c4a5991fe 0x2a3c47042e385c2 0x2a9e2f88bf8951f 0x121c379c8b90de5)) (q (w 0x2bd65748ab38902 0x210a598c6970979 0x1c2c24e4b4f8a02 0xa4415e4b598d26) (w 0x2f1e1198578974f 0x58c317865701a9 0x119c20b83cc97a3 0x8340ca4bd38756))) (q (q (w 0x3340608aba97c7 0x72c07a820d0196 0x2aee0b18065039a 0x22b25b0cb6108d5) (w 0x25464a888bb09fe 0x78a5fec5890c45 0x15245164bff8366 0x1d22516c5cf09ea)) (q (w 0x1e14008800d002a 0x30361a68a3a9813 0x164c2cc82110fe5 0xa2458283628423) (w 0x154c4a24b058666 0x58c26984d1080a 0x306624a846a981f 0xeba5cacb950c21)))) (q (q (q (w 0x307631e8c1b8db6 0x3dc079803b0196 0x118a556c163155a 0x1a4c31980cb0732) (w 0x2aa401e83af0da6 0x11b45568129057e 0x1ac4332891f11e6 0x1d5c3a6874b092a)) (q (w 0x2ab60b185d916c2 0x19bc12b824f03e9 0x2fc40a881cd051e 0x199401e8ae100a6) (w 0x23cc23687570d1e 0x32460e81630e96 0x23cc23680cb0182 0x11820fac1630e96))) (q (q (w 0x125c4a2466f962e 0x3da58bc1630926 0x58c0864c1d8282 0x18be0b1862e821b) (w 0x18ca002c1630009 0x58c31e463382c6 0x18d60b186348c7b 0x1a6231dc1630c75)) (q (w 0x58c34d469982c6 0x1a560b186948d37 0x195231cc1630c71 0x58c4a2465582c6) (w 0x2bbe0b18aee928b 0x1ae2561c1631585 0x58c5ed46b982c6 0xbe0b1802e97b7))))) (q (q (q (q (w 0x294a5f7c16317dd 0x1734433416382c6 0x1a0c0d745e58bca 0x1fc4314a538c76) (w 0x308e317864a983f 0x30960c9863b0cf1 0x21c4613c5cb132d 0x17344664c2990e6)) (q (w 0x32452c4c2b8b96 0x158422485a4985b 0x30c631e83f0985f 0x1e9c57f89b10f45) (w 0x11f43a24c338f26 0x173c5058a9d0b0e 0x1e8c18a89310822 0x30de2518744986b))) (q (q (w 0x16fc15980bd182d 0x120461b89969873 0x24c411284111872 0x30cc3d484f9062a) (w 0x30d41a38b730f42 0xdfa112c7a70f26 0x265c16385e3095e 0x88411287ab0b96)) (q (w 0x1e9c3c98c35068e 0x1e8a112c3151262 0x24c420887450b0e 0x8962408225062a) (w 0x113c257c55b0b5d 0x30d60c582a29867 0x274a4f3c13b13cd 0x30e627789d382fa)))) (q (q (q (w 0xa7c150801f1849 0x89c110837a984b 0x30ee16281228443 0x30f624b83ab08cd) (w 0xc9261fc14114b1 0x15da620c1f70402 0xbf45b4422f845e 0x310e315888696d3)) (q (w 0x2952622c3911861 0x2972623c1350922 0xdbc52ec5470a9a 0x234413d883a86df) (w 0x312e27c85011893 0x151c2a4844f0b49 0x151c2a68600989b 0x23742e78afa989f))) (q (q (w 0x142c2828c4898a3 0x10e02183b49893 0x13640e883d309dd 0x152c2a3854909b6) (w 0x16941ec84d887a7 0xf4c41d850711a2 0x312c45c8c491156 0x152c2a3854909ee)) (q (w 0xf6628784ec87a7 0x13aa625c18b039d 0x152c2a484ed009a 0x1bb436a83ae98a7) (w 0x42405b810a98ab 0x315e0668c16816f 0xf3c51ec1831479 0x1d5434786e5039e))))))))) (q (q (q (q (q (q (q (q (w 0x152c2a38b970eae 0x4fe09f80f6972f 0x3d262cc37314b9 0x199407a4c5b819a) (w 0x317e248846a98bb 0x2b32630c5490c3e 0x2b946274acd8a52 0x1f22631c20311b2)) (q (w 0x21523dfc7bf018e 0x2e0c4624c6598c6 0x73c4ca829e98cf 0x215417a818b0512) (w 0x21ac46c8c63189e 0x147c379883b00ca 0xfd412484f70a22 0x22ac46283fb07f2))) (q (q (w 0x13ac62983b4932b 0x152c1fc8549132a 0x319a4cac8c50b9a 0x26564ca8c6788de) (w 0x186a634c62516a1 0x26c0754c6b8b9e 0xfe410181bb04f2 0x12409b40eb86de)) (q (w 0x1fa40b080eb008a 0x11ac60980eb8922 0xea43a584ef11e6 0x23743128c690bae) (w 0x15241b788c518d6 0x235462688d10a9a 0xfe41fd8745132a 0xea42774c6d87ea)))) (q (q (q (w 0x9e43c24c6f8352 0x2b6c1e6883b00c2 0x2b6e4ca88d51892 0x1ac4324863101d5) (w 0x21ac2ec87570e96 0x2374075c4ef0352 0x15241b788c518d6 0x23544558c490a9a)) (q (w 0xfe41fd8745132a 0x2c8425c4c7187ea 0x234421e878502de 0x1b9456d84370b4a) (w 0x17643a5875511e6 0x22ac62485490a8e 0x31c41d4899511aa 0xfe41fd874518da))) (q (q (w 0xe4c3794b2187ea 0xf2c0c1838f09c2 0x9e441d8065039e 0x1694468843d0f0a) (w 0x1a3c3728adb086e 0x22ac2ec87570eaa 0xfec1fc83f50492 0x265446a85490a8e)) (q (w 0x31a44684c6d8752 0xea463683d50b4a 0xdbc63588dd0a8e 0x23141e9854d0a92) (w 0xf4c075899511aa 0x231463588dd1642 0x23542a6854906de 0xfe41fd8745132a))))) (q (q (q (q (w 0x58409b40eb87ea 0x1fa42488049008a 0x75c31886490376 0x21ac1b782030352) (w 0x1940fa846087a7 0x247c27b88930a7a 0xdcc15841f58e9a 0x58a1eac5bf0566)) (q (w 0x62c0c280bf0676 0xf5442a82890c8a 0x3d40c180bd003e 0x23440d581f5039e) (w 0x27413c827f1076 0x224c29e83570492 0x1d5c34786650d62 0x231463588dd0bb2))) (q (q (w 0x13dc2a6854906de 0x2d8205fc99511aa 0xf564ca88d509ee 0xf5424d8497017d) (w 0xfec3a280eb10d6 0x31ac46e83f507f2 0x15342a4836f118a 0x148428c8284817f)) (q (w 0x80c0fe84771643 0x23440fa81cc98d3 0x9e413f80bf1076 0x125c24d8c69013a) (w 0x9241e984f507aa 0x1ac43a5854b06ae 0x21ac2ec87570d1e 0xdbc4628c6b11ba)))) (q (q (q (w 0x3ac27b854d0a92 0xfec3a2899511aa 0x306a04ec3f507f2 0xe4c4e640bf8c7a) (w 0x9ec287883b0de6 0x23141fd83f907ea 0x73c51e83ca83eb 0x9e441d853b00ca)) (q (w 0x7d4468843d0f0a 0xea41eb88ab15b6 0x152c2a38249013a 0x1d5437287570d1e) (w 0x235407584f70bb2 0xfe41fd8745132a 0x12445b0409d87ea 0x5bc22881f58972))) (q (q (w 0x231410181fd1642 0xf4e4ca88d509ee 0x5bc07b80611811 0xfec1fc83f50272) (w 0x17643ab866503ea 0x14ec0328b9683eb 0x168c22b82791076 0xfd412481f5086e)) (q (w 0x265446a84f707f2 0x1d1407583d31156 0x2741fa83f907f6 0x3ae1d4846c813b) (w 0x22aa0fac0330749 0x313446843d3938e 0x312446e88ab0c4a 0x175c2ec8c6b09ee)))))) (q (q (q (q (q (w 0x23141b785490a9a 0xf5e16986e887ab 0xf5446a84578b9a 0x312a1eac09d118a) (w 0x143c45586f300c6 0xfe41fa84f70a32 0x31bc1e645a387f6 0x22ac6248063039a)) (q (w 0x168c2d28c4d086e 0x302441d8c6310aa 0x1894468827f04f6 0x31ac46e845711aa) (w 0xfd42a4854d0492 0xdbc2a383fb07f2 0x1d5c347809d118a 0x115e1ea87550dca))) (q (q (w 0x265626d8be509b1 0x2d424e6c2891841 0x23542778a3d8752 0xaf256dc549170a) (w 0x2b6c0d4886b0512 0x115c1ea87570d62 0x302256dc8c5013a 0xfd4124827f0b46)) (q (w 0x168e46283fb07f2 0x236418d80d10f91 0xbd427b84570baa 0x5a41b7837915b6) (w 0x2b6c41d85a3050a 0x27410181fd0d1e 0x31641ea875711aa 0x14741e986f282d3)))) (q (q (q (w 0xfec1fc83f50a22 0xf543a6891f118a 0x5a64358adb02d2 0xa2414f82f506f1) (w 0x1a4c249846a87a7 0xf3c02881af0cfe 0x15cc4e683d3099a 0x191c449853d0aea)) (q (w 0x2740b68551087a 0x1b943a588f30eae 0x16640f081bf0eaa 0x166c46c899b11ba) (w 0x302429088ab087a 0x1cf412484f704f2 0x234422b83d50ea6 0x5a428a86f304f6))) (q (q (w 0xfe41fa83fb15b6 0x21ac2a4836f118a 0x36407086bc80a3 0x1460288c64813b) (w 0x7f428c85210505 0x16920b4c0510406 0x11c4d6436f88aa 0x15241b740478096)) (q (w 0x7f414082830a8e 0x2972140c0510406 0x18fc3a643d385ea 0x22ac1c98ba507ab) (w 0x22e428b88d502d2 0x7f414182810a1e 0xa0641d820300a2 0xd4a141c6271759))))) (q (q (q (q (w 0x176c46a43f5894e 0x136a22bc4f70a3e 0x81c10188b91266 0x1d2a266c54b0a8e) (w 0x27d415c453d91de 0x1d5c3a586b10e06 0x265c46c45a38bae 0xab22eac5490b9e)) (q (w 0xa0c4c982f5050e 0x7540e885d511ba 0x220414082490352 0x1d5c35886c700a2) (w 0x176e1d48b5e8bab 0x15242ea889389de 0x236424587c88bab 0xd8c499c2fd11df))) (q (q (w 0x1b1c02888810492 0x23742e78622939b 0x15242a683290666 0x1d5c4e688548c47) (w 0x220431185d70baa 0x176c27a45d580a2 0x115c0eb854b0a92 0x21522edc2810baa)) (q (w 0x7742df82ad1266 0x1b1c1b182f50bb6 0x17540f084570eae 0x220431182810492) (w 0x189c62841dd80a2 0x776028888103ba 0x7862f1846f0769 0x13b462984eb03aa)))) (q (q (q (w 0x77446a85cd0a3e 0xa042a583f90a92 0x21c05441dd90d6 0x18ac29e85d28bab) (w 0x147c28d88d511a2 0xa04028888109ee 0x14f60ee83a90922 0x237446a86271781)) (q (w 0x176e27685cf0b9a 0x152c2a4804d0a7a 0x77424880511102 0x84c32a453d8752) (w 0x12444f646238cfe 0x18ac22b874b03ba 0x144440851b11a2 0x115e140851f11aa))) (q (q (w 0x14f61fc853d0769 0x13bc516845711b9 0x81c40b854903fa 0x168a22bc86b0a96) (w 0x23542d1c3330c4e 0x13ac5ea85cd11ba 0x21ac22b81a903ae 0x144440854b0a92)) (q (w 0x75e0ee84910502 0xfe42d181e111a9 0x31aa0f0c86b0922 0x13a40f088dd07ea) (w 0x15242a681a903aa 0x14444082070406 0x75c29e83b303ba 0x14f40b485db0502))))))) (q (q (q (q (q (q (w 0x77424881d70752 0x144440854b0a92 0x12ac2ef4051918a 0x172c2a4899702d3) (w 0x776492836283af 0x1af20f0c48b0649 0x308c03440318062 0xa0633a869480d3)) (q (w 0xc9624581470f91 0x6ea1fac183053d 0x23142e684ed18a6 0x15242a5820305a2) (w 0x7f416681e088af 0x2d5c3e444e9840e 0x197c27487a70916 0x313c17a83650d86))) (q (q (w 0x21ac22b88810666 0x14f646c81d711ba 0x14f427483250f4d 0x237422b88810c52) (w 0x234446c8c4f03ae 0x151c2a480510b4e 0x172c253861883af 0x2312192c5490a9a)) (q (w 0x1e9a0ebc1d7166e 0x115e4b48473152e 0x115c35244e98f92 0x22ac0c580d1054e) (w 0x14742f1883b1172 0x75c2e6851f0a22 0x60c15344578f92 0xbd422b88c48a7b)))) (q (q (q (w 0x313c18a88550636 0x147c462445791b2 0x23122d1c83b03ae 0x23442edc1d70a2e) (w 0x1b0e2a889448cbf 0x147446245538aa6 0x24962e685e2902f 0x16440eb8c670a72)) (q (w 0x24ce2d181bf0cbe 0x122c1b584e90d89 0x197c12e8c4f05ea 0x23642d184571102) (w 0x22e463388ab1266 0x2bec25585e289d3 0x14e42e684e90c52 0x115c44081d718ce))) (q (q (w 0x197c2c885a3037e 0x168e28888c489d3 0x2312274c1d709d2 0x51c4774933924a) (w 0x115e22b888109d2 0x115c3d384731265 0x186c1b68a5c88af 0x75c22b85dd11ba)) (q (w 0xd4a274c5490a9a 0x81c1018325864a 0x115c2ee88dd0c36 0x13a42a4854d03ae) (w 0x23be0c5829e89d3 0x256446285111172 0x2a5a499c3630d82 0x1f241b586c1123e))))) (q (q (q (q (w 0x2736627848b05ea 0xa7c3528969152d 0x313c18d82f50f92 0x20ec0c5886b0512) (w 0x115c163885505a2 0x231428e88ab11b2 0x22e24fac7a703ae 0x75c4fa85a38b46)) (q (w 0x7f416581e093eb 0x115c62789f5040e 0x273440b88aa83c3 0x1e9c24587c9028e) (w 0x78441d825d03ae 0x168c32f89f51102 0x24ca0f0c8d903ae 0xa242ed88d104ba))) (q (q (w 0x20ec42a833307a6 0xb54166888110d6 0x115c27481e105a6 0xc9450541e183ae) (w 0x220431488d911ba 0x177410382030a92 0x197c0f081d708ae 0x75c16989f483af)) (q (w 0x1b943e941d788ae 0xc6c3df41e18eaa 0x7f60eb88d505ea 0x1762192c0cd145d) (w 0x22e4455883b03c2 0x1e9c28785190a36 0x169c27b81d711aa 0x23442a485ab086e)))) (q (q (q (w 0x137a0f0c0510a8e 0x78446243d38306 0x115e266883a83c3 0x13a606683931535) (w 0x168e0c38253039d 0x6360c6839b09a5 0x295a2edc49707e1 0x177624587c90192)) (q (w 0x141c3d381d711aa 0x20ec0eb88d50c4a 0x118232fc8d903c2 0x313c18d87c9018e) (w 0xf3a063cc6310aa 0x6b431a43cf80ca 0x9741b147bf8d2a 0x318444083290c56))) (q (q (w 0x1b1c48f88f3018e 0x1d5c3a6874b05ea 0x78428385d9189e 0x75c46a87a71076) (w 0x31e46c865f11ba 0x25e232fc0cd1469 0x177446c4817871e 0x17763d381d711aa)) (q (w 0x21ac42a828903f9 0x2374440893118c6 0x151c2ee86250c56 0x7843d381d711aa) (w 0xec23641fd91b2 0x60c066891a8bbb 0x22e426684db10aa 0x23640fe84f709f2)))))) (q (q (q (q (q (w 0x23542a585470a9a 0x31c0f087a703ae 0x78601e863c818f 0x1a620fec6550cfd) (w 0x295a196c335065a 0x23541b48363023e 0x23c62344cd83ae 0x2fdc06c809d0232)) (q (w 0x75c46a83fb040e 0x225208cc0c702b6 0xaec04e86bd050e 0xb2408c80e701d2) (w 0x974130883b0f0a 0x31c36386b1099a 0x220446c848b0f92 0x1d5c2ec409d98c6))) (q (q (w 0x2cf208cc1d711aa 0x2743f4849b13da 0xd540eb88d50232 0xccc3018203040e) (w 0x276631888110d6 0x1e142ec81491005 0x16ac627845505ea 0x151c2a4809d11a2)) (q (w 0x1f240eb88d500a2 0x236443583330916 0x22043138c631102 0x2760eb88d518c6) (w 0x3440eb8c1711a9 0x27442a848b0f92 0x173c462409d91b2 0xd560d482be8233)))) (q (q (q (w 0xd4c2538119132d 0x17643a588f318c2 0x235410382030a92 0x27446e88d903ae) (w 0xca4322411998c6 0x1d2c35888f318c2 0x237443585d90eae 0x235408c8855013a)) (q (w 0x13fc22b409d83ae 0x13dc0eb88d50a16 0x27427b8c4c8233 0x13e428384568407) (w 0x464455820311a2 0x27427b81d711aa 0x23442d488aa8233 0x151c2a485070a16))) (q (q (w 0x13dc0eb88d500a2 0xa245a94203813a 0x2354313811910aa 0x466435833303ae) (w 0x7b2103c5a711a1 0x28544ab80b70062 0x13dc028847100fe 0xb3c0b688c5013a)) (q (w 0xc6101883b018e 0xc44558505040d 0x235402885470a92 0xc604e84f703ae) (w 0x14601881191101 0x3134468862b16a1 0xc444083f9076a 0xea462981d711aa))))) (q (q (q (q (w 0x14446e85cf17aa 0x13dc2a488c50a96 0xac1d24031813a 0x2760d6863a80a3) (w 0x732063c1870d31 0xebc01d8119807a 0x1662101c46d03af 0xcb2103c41d082e)) (q (w 0xd8a1a9c75b05fe 0xfe6541811f823e 0x11721fdc81d08b9 0x232a22bc6cf073a) (w 0x1172266c7c50916 0xa4c3a14547872e 0x2a220f9c54503e6 0xf7a149c7cb0916))) (q (q (w 0x173c4cb4549889e 0x3d22a6c57b0a97 0x18ac14945a9809e 0xea42d485488527) (w 0x1af636483ae8b53 0x18f423680530231 0x1b2624587ba8233 0x8bc57346cf90e2)) (q (w 0x189c1968497045f 0x7ce2a181f28eb7 0x8be398822f0d29 0x1d32398c0c90d9d) (w 0x1cc460b47859676 0x1edc24588408e63 0x2fa3d3cc170192 0x30406584190f0a)))) (q (q (q (w 0xafc1ae81cc8f0b 0x1e1457081ad00a6 0x1a3c33286b1182e 0x11ac2368abf0eae) (w 0x1e9c2ec874b11e6 0xc545f547c98e62 0x73c11581b08fd3 0xc1d748038396)) (q (w 0xf40e5483b88da 0x21ae029846d10ab 0x195458b86b70685 0x61c556822d0a8e) (w 0xeb415f828f039a 0x6b45f8805310d6 0x1d5c34786b10f0a 0x106460b874d123e))) (q (q (w 0x1d2c479846b08da 0xc4c4f743438bb2 0x21fc3e387430306 0xd0c2a28543158e) (w 0x1cc460b80bd0192 0x1d343a5871d157e 0x2a9a1a1c7c90bb2 0xd0c3d34547869a)) (q (w 0x84631282108687 0x21ca257c525095d 0x21943dd886d176e 0x7340f781b08cab) (w 0x6c64018be3032a 0x18cc31d867f0cf2 0x1cc624588868d6f 0x46431e8be310d5)))))))) (q (q (q (q (q (q (q (w 0x65443541198cf6 0x7c40f98677000a 0x106405f419591e6 0x97433a822e83e3) (w 0x8341258be306ba 0x3dc0f8886b03ae 0x1b6c23684190e06 0x7ce0ca88f30232)) (q (w 0x14e0f98053017d 0x1d0a0f9c3330c21 0x19405f422f8bde 0x92e0a08c1d15c2) (w 0x115c03283ad0d6d 0x1ef21aec49d07d2 0x19de06485ef8e62 0xe4402946db982e))) (q (q (w 0x1994249862707e2 0x23cc08c846d0832 0x32c0608b9f032a 0x17643a587570d1e) (w 0x10643a6891f06ba 0x2e7c08c871108da 0x1d2c47980cb0182 0x14e2ec87570d1e)) (q (w 0x6b41f88391017d 0xccc5ca82bf0a82 0x1d5c35884930c4e 0x11b420c8b9f0e06) (w 0xd762ec874b11e6 0xa3c5778b15039d 0x1acc31d8743050e 0x11ec22b8065075a)))) (q (q (q (w 0xd7424e83ef07d2 0x174436d805305ba 0x11b420c80bd01de 0x2e7c08c871116c2) (w 0x23cc60b80cb0182 0xd0c3ab868f0e96 0x1d3448f845d0536 0x14942a440538bb2)) (q (w 0x14c12585ee85bb 0x32c06487570cca 0x10645cf8c170182 0x17643a588f308da) (w 0x122c45f405396c2 0x2b14435424b8f86 0x23cc3ab868f17e2 0x1b3c398c0bf0e96))) (q (q (w 0x2e7c2368419159e 0x1e162ec874b11e6 0xfc43e3848b11ad 0x28a435c4930f93) (w 0x1a6412a81cf042a 0xfbc23d8743051e 0x6ac046886b093a 0x19fc33c81510362)) (q (w 0x18ec55d864f0cda 0xeb407b86b30c66 0x1e140328391077a 0x247c329866508ba) (w 0x106406480bd0e9a 0x2e7c08c871108da 0x1d2c47980cb0182 0xa6c2ec87570d1e))))) (q (q (q (q (w 0xc4c398415186ae 0x1a3c14d87c7032a 0x7320cac74b0eae 0x1b3a10ac1cb17c6) (w 0x2e7c2368195155a 0x6562ec874b11e6 0x11740ca83910f91 0x1d3448f81511832)) (q (w 0x11b420c80c9017a 0x32c0608b9f0232 0x1d5c347874b11e6 0x305c029829b0bb2) (w 0x2dc2029c34316c2 0x20dc42184bf0b9e 0x207436680370926 0x20d441c882f1066))) (q (q (w 0x1e9a01bc4190752 0xe0c05f405380a6 0x5461a98a828233 0x216a0cac0150e8d) (w 0x14c06689c90916 0x440ca4053982e 0x63c1534343801a 0x14642a4435385f6)) (q (w 0x1e3424587ac8cdb 0x2fcc00681948d9f 0x1cc655f8c54832b 0x173c2bd84a7132d) (w 0x1e9e3158bb28f0b 0x30c23e4c49f0e89 0xdfa435c3950756 0x9745514881862a)))) (q (q (q (w 0xb9c3a148958c56 0x1eb411287ae9157 0x7c0e742258f2e 0x150c3a148b98036) (w 0xe441f848c58a8a 0x5b457e8a6091a3 0x235618a8799058a 0x2202126c24d0d29)) (q (w 0xcf246cc2c502da 0x17ac1f8433d8bda 0x841c986b691bb 0x137c25f88508d6f) (w 0x113c29283da9267 0x29403449cd88e2 0x83c10c80a5839e 0x61447d4219957e))) (q (q (w 0x221a4f6c18b0512 0x12fc5ea49f58c4e 0x1a52516c50f0af6 0xeac5984a5d8d3e) (w 0x2a5c34b822e952f 0x12f43a1422f8756 0x1eec18d885e952f 0x95c12786949547)) (q (w 0x93612a824c849f 0x1f0212ac48b0f85 0x149427042578916 0x122c3e54abb8ab6) (w 0x8ac03481ca958b 0x2afc31a8695049a 0x8ae1e086b680d3 0x1ade43888d51089)))))) (q (q (q (q (q (w 0x7260e481ab0d29 0x1bba1fdc3e707f5 0x27143c74adb85ce 0xc43c9878d05b6) (w 0x2b862ff84de938b 0x2b9e3f7848b0f61 0x23a457dc48b0fa1 0x5b41bd8ae7069a)) (q (w 0x131c2cb8249138a 0x17bc18182e70e86 0x250a316c2f50c5a 0x7224e2c0d30312) (w 0xa7c17d82f715de 0x7044d541c98512 0x2346468845c95cf 0x1a610782e300d1))) (q (q (w 0x245a052cabf0149 0x22ec45a87e3094e 0x83e01888c1101a 0x12fc4d08b7b0fc9) (w 0x24cc57085bb0302 0xb8e0188a5b0ab6 0x3032499c4bf15c1 0x4741b04b158b9e)) (q (w 0xae41748742823b 0x21442f88b149643 0x2cc624587c6962b 0x21ae1c883ad10d5) (w 0x2a144cb82ed128d 0x13640bd82230b76 0x296c2ad85251576 0x11b24a3c0310be2)))) (q (q (q (w 0x31424a8abb90d6 0x2d5e0628aba96a7 0x1ec25a6c4711699 0xec42a4b5f82b6) (w 0x96c0a6485588da 0xa74196836306ca 0x5945af432d830a 0x2dc6245878c96bf)) (q (w 0x2e5e20084050b35 0x3443644b9f8d9a 0x247c2308871175b 0x219a5dbc5d90e9a) (w 0xc041534bc18b9e 0x10642364301830a 0xcac57383cc97d7 0x1bbc20c841707f6))) (q (q (w 0x2b9e23d8711093a 0x1d0c57386270659 0x1b1c3b281c90d66 0x1d3448f868f0d62) (w 0x1d2c46287550dca 0x18d431d8bef01a2 0x305c062862f0cd6 0x271455f828917e2)) (q (w 0xcb62ec87570c8e 0x2d4c573c0bf08d9 0x2a5a5a9c0c50932 0x1bba54bc28908f6) (w 0x26ac359874305d2 0x2b6c3a142e98512 0xba40e086b3053e 0x106420b83fb079a))))) (q (q (q (q (w 0x2a5c3888289093a 0x2d4c062863b17de 0xba64798289118a 0x23ec19d85ed05d5) (w 0xa761448185053a 0xc0c0f7808d0431 0xa7c359874305ce 0xfc41c88401053a)) (q (w 0xba424984970222 0x23144798b53029e 0x19ac5f780d10512 0x14333862f0d6a) (w 0x2afc06286330c9e 0xaec305880e800b 0xcb4002845c811b 0x247c329868f0d62))) (q (q (w 0x1d2c3aa86e50e9a 0x191c4e28b61182e 0x17641448bf10eae 0x164a002c053176e) (w 0x53c35a82190c5a 0x44655f862f0cd6 0x173c0f7c48b0f89 0x26ca14ec5f10c3a)) (q (w 0x2b9a034c18b00d2 0xba61c988f3157e 0x284263811104c5 0x29417381c50e86) (w 0x107410c80830606 0x6ac1748417083e 0xe5c5a9814f00d2 0x2314479829b0726)))) (q (q (q (w 0x1db4068818b0512 0x1a74335864d17de 0x2afc062862f0d6a 0x1a424985da80d3) (w 0xa24462845d072e 0x18d40e48abf17de 0x250c14f80c50c76 0x23145f880050316)) (q (w 0x17445db8289138a 0x1d2c5b08053157e 0x194c323868f0d62 0x1cf43a6891f0eae) (w 0xf62002c5d90ea6 0x1a62e784bf0af6 0x20e23683c10361 0x189c12d814902a1))) (q (q (w 0x29610b81ce8143 0x1b34088c3ad08d9 0xfe20a7c00117d6 0x2f8c10141518652) (w 0x121c57483428363 0xc442e88570902 0x12640a78c30838b 0x1a0c04141c9892a)) (q (w 0x53c36680838cf2 0x125424c802110c2 0x218c4a3886c8407 0x10b42d2421790ca) (w 0x149422789cd0e2e 0x238c45984810ab6 0xe4410b87af1182 0x2afc434820307fe))))))) (q (q (q (q (q (q (w 0x8661c788710922 0x9743158b970405 0x1a3c55f8219112a 0x1cf43a588f30eae) (w 0x1d3448f845d0ea6 0x8ac23642038bb2 0x6044cc4219957e 0x21540c18ae10b76)) (q (w 0x1f6c5758a5b0432 0xe3c2f8821710da 0x211432a80c310ca 0x85e439803110e2) (w 0xfe41948bc11475 0x17c424587bb0fb6 0x21cc2ec87570d8e 0x80c10b825d0c56))) (q (q (w 0x1d5c347849108ba 0x1d2c479874d123e 0x217a101c8710bb2 0x80c10bc84511aa) (w 0x20a101c0bd10e2 0x841c8814f0d2e 0x2afc5cf8083957e 0x86612e845d1172)) (q (w 0x1f04115c15b1699 0x218a131c7b10f96 0x1f6c041815b169a 0x12443cc886910da) (w 0x1d2c47987570d1e 0x125c249849b0bb2 0xb9e1ea85d88107 0x862041c2030106)))) (q (q (q (w 0x1a3c3138083112a 0x23cc3a6891f0eae 0x17643a9873d0e96 0x85c10184970926) (w 0x2d840298871017a 0x1d0a041cc17000a 0x1a446742038c16 0x173c2c48996842f)) (q (w 0xba628784d88433 0x1d6c57742eb8ab6 0x740e7825304ba 0xfc439a863d0046) (w 0x94e24b814f0d2e 0x80e14882031551 0x18f4011801d0395 0xfe45e841cb974e))) (q (q (w 0x2afc12e862b1172 0x214403488568607 0x230a196c84f10ba 0x85e45b88db042e) (w 0xf36010886b017d 0xc0c10b83d988ba 0x282455481a9035a 0x1ac43638abf0662)) (q (w 0x1d3448f87570d1e 0x17643a588f308da 0x12e421f8194842f 0x30c435884d08e2) (w 0x121c24584810f72 0x25bc22e803110a6 0x22220cacabf0f2e 0xfee3d788271756))))) (q (q (q (q (w 0x2cc5548339045d 0x126424d81c90d9a 0x84479846d092a 0x5b410f83788393) (w 0x2bf4117c031058a 0x107e1128315058a 0x10fc1ed851310f9 0x21ec55888791252)) (q (w 0xfec240841f0f36 0x2afc0e484870722 0x11b40ca83a90d62 0x1d3448f874b11e6) (w 0x125410b85d90eae 0x305c05e849b0932 0x8ba1edc38f0922 0x1e9443f841f862a))) (q (q (w 0xf6c22e45db902a 0x85c0ca83fb0bb6 0x2f43a6891f0922 0x125424c849b182e) (w 0x17643a588f308da 0x232c03488e0832b 0x2aa40d481ad0606 0x28a10bc3311412)) (q (w 0x97c05880bf0116 0x114438a804f0f12 0x30ec25c8b2d0216 0x101c4588471139a) (w 0x840e484010722 0x194c3588491071e 0xea424c80bd0eae 0x17643a588f308da)))) (q (q (q (w 0xb140b688bf11ae 0x85c443845d10b6 0x6543d688bf149e 0x1ac43638abf024e) (w 0x1d3448f87570d1e 0xc0a045cc170bb2 0x173c0e28a3b0652 0x21742f883ad10a2)) (q (w 0x2c601d82148147 0x207433d8195835a 0x1b1c55f80a308ae 0x1d3448f87570d1e) (w 0x122c3dc80c30042 0x305c2ec808b0fb2 0x1d2c47983e908da 0x2c423640a38bb2))) (q (q (w 0x2c63398633035a 0x2c438580a30939 0x22c24587b90186 0x1d2c4798c170042) (w 0x2afc2ec87570d1e 0x28c20a83428147 0x28e01884870902 0x1d40d2c5690349)) (q (w 0x144c08584d909ba 0x12fc1c8884d08e2 0xccc554885104a6 0x2afc1c780a30926) (w 0x23cc3ab868f0d62 0x2f42ec874b0e06 0xd5c16c8853182e 0x1f640ad884f0ba2)))))) (q (q (q (q (q (w 0x1e5c5b080830116 0x247c22e800500a6 0x1af203ac5d90e9a 0xe7433d86cb032a) (w 0x231a051c3e908ae 0x60c17182b31266 0xc0c0e7820b041e 0xadc0d58aef0d32)) (q (w 0x1d0c10a8287051e 0x18bc31d86b30ce2 0xe3c05e8abf0c7a 0x2a920e4c5f10042) (w 0x2aa43d887c50652 0x17c424581c90186 0x1d5c34786b10d8e 0xf042ec874b075a))) (q (q (w 0x73c2a783d28393 0x85e12e862b0b36 0x12fc10b82eb11c5 0xf040e488cd1182) (w 0x1d5c34780a3077a 0x1d4c39e874d123e 0xfbc010838f0bb2 0x2d84029846d08f6)) (q (w 0x17643a588f3000a 0x94e1c883ae8393 0x2cc23688c516b2 0x1c3405886d70006) (w 0x2afc0e4849d0e16 0x1d5c347800516c2 0x842ec874b11e6 0x17643a588f317d6)))) (q (q (q (w 0x14041808b182e 0xb9c03a805316c2 0xafc0d6863c80eb 0x1ac41998aa906ba) (w 0x840e4c5d90eae 0x1d3448f845d157e 0x1a212fcc170bb2 0x19c447082150352)) (q (w 0xef41e0862f042e 0x1c2c24e80a3075a 0x247c3ab868f0162 0x1cf43a588f30e9a) (w 0xe3c47485d90ea6 0x22c210bc8bf097e 0x144c2b88bb3077a 0x13c427a88e11512))) (q (q (w 0x85c5d381a900d2 0x1d5c35885cf097e 0x22fc2ec87530e7a 0x11b446583a911d2) (w 0x17643a588f3157e 0x8412f80750116 0x2d840028083182e 0x1d2c4798beb00a6)) (q (w 0x247c22e8b610bb2 0x2c0a03ac5d90e9a 0x1a44cb82178b0e 0x107c43e425f8b9e) (w 0x121c12f87a31022 0x83e19683fb041e 0x83c12780a50b2d 0x6ac5e386950416))))) (q (w 0x1d0c10a828f0352 0x18d431786b30ce2 0xeb41de83c10c7a 0xfbc23c847b0146) (w 0x2c4385872f093a 0x28e4798491157e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,756671264831479849),(4,10604437637),(6,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(18,6789194545579405975685),(19,6789194545579406041221),(20,68915560935102388437680265),(22,7674566192526900969608),(23,51177427936563469212387987540404125700),(24,235),(26,112163609419941),(27,27915816387675178209468213299723255812),(33,113263121064073),(35,628940642682630719701058314375),(40,112163609419913),(41,92367097757721),(52,1148550411634647206),(53,74960817064829909455634552),(55,1085494517279432839),(58,6198651001502637236265),(65,6198651001502637146153),(69,2454429083796674099861100165324824),(70,1022661794320878137077051875378),(78,122406174453919455710953476),(80,8194407953219170559360770983043089),(81,765237360631697394121865196643119109146539735735593676126994345783110712577638404),(85,515044718053547161499015979150),(88,534980711300385834152638033530160599416836),(90,1950086128187113491),(91,7969822190145161552008),(93,7748447747163028619411),(95,23576710133423741717233668),(99,122105418945716624359235621),(109,56826191963905616159858828),(117,2801863),(118,815249949449183366),(129,65289410611503914898604180),(134,2150128559605231334346751075393563),(135,136905372786872),(136,22951829511),(137,576530577600528439),(140,2878016373705731522564),(142,792301272474824569175759085589),(143,792320313167227023218662678549),(145,65289410679069454651039877),(153,4503234731599910820776388678795406),(159,1261024939771830280),(167,6936846557963850562713725272866823),(168,792339356073441428640438132757),(171,55616823417926319323906193),(174,42041724006838508032711102438137127057),(177,3456759802112509794809503356645026060241616900),(180,136905708339423),(184,7121298999746523029657),(185,1878070870179274802),(186,2531348),(187,1148554810352263394),(188,8560262138234817019975),(198,13134550210374361489413),(201,10773348923201055662084),(202,49187358565167907521739501772449308676),(210,76473302878739515617616004),(211,1026915284316102788),(215,1324083581899038726),(216,3813871206342560026126871845181440841318965252),(221,95668787273862),(222,126455515504774),(226,9335160485769869393972),(228,21103948862167824039992134806416990212),(229,67963069564372893894241612690201296902),(235,807226369961993509482862608425),(238,11400664334043095466032),(240,15089756444154457636868),(247,16980426780),(248,28714644866785915709734916),(249,115457138711704186097508407),(250,112163609419925),(254,1328620168083259436),(257,124833028428547197332021267),(258,8412562077158187901096),(259,111225898279992692591681584),(264,4103510000078896115692321176743685211910930498),(267,77077876514075309638254704),(268,1148557008704356527),(271,5172593863207279797479064707793044),(272,1067459227310989472),(274,869278299422359576),(277,1085489569477157017),(279,77076142290421308395298964),(289,74357498236005667501834374),(293,15301640220),(294,14610298719827592028177),(295,14610330271413866733609),(297,12027628459165525516294),(298,139103522553884),(299,139101643276316),(305,67101139061875237047222300),(320,1319612968828518444),(321,96718751587136349269319728),(325,8590925918),(326,126034354072493372836585513),(329,1080934837189615644),(334,1148557008100114460),(338,15975623494759893843988),(366,8892362078356879474824),(371,8121024580),(372,8892393620049026105540),(384,11363433064927097757716),(389,8633927506343123763357),(401,9335106447525364908189),(402,1531279403542552601),(403,5111763976437244051550882002862228),(414,14093889002891697938463),(418,8633945526239057166495),(419,9408893426020367302818),(425,11363649248705133256724),(426,170435509993527),(439,1085498367919587473),(450,26374602851),(451,887298196832829572),(452,896305396087570564),(453,14631461010),(454,124804368744580),(466,112163609419908),(467,125358017388676),(471,1468216364308684806),(474,113263121064070),(475,126457260597382),(476,72241878047170969462145105),(486,2150158270770821664316285723492358),(487,99135754491495030840434713),(490,3088452),(491,136905708019865),(492,6896281735733605397956858008977414),(497,51680737902630),(504,15053020595190753755202),(506,1387199398966370354),(508,792320315233275877970602598421),(509,76776124413263154497716248),(510,119860593524899),(516,70126110225834137407783044),(519,130305551278212),(525,1860056472676327497),(527,77078355922228151678345364),(529,631420150387215060626339782813),(531,140201759989950),(533,9408961004756541432034),(553,9150670547930928717944),(557,1144046262788145326),(562,306277763567206420),(564,423376851571220518),(599,9335137994715271078064),(606,27112800355),(614,1884188),(615,1603340298196131908),(619,626473226339342499452137414834),(625,1121531562716209305),(627,14093889002893577035807),(628,1878056574850080793),(631,1071984270166769830),(633,1031423831812808851),(670,1387199398966370324),(675,9408979015306088816799),(676,8892375589155761586312),(677,1148557009174192350),(678,1148557009375518942),(681,2292182188181463838263381710028846),(683,1639371844329504812),(684,1639370194458083372),(690,72846562326915467196104877),(693,1080994217999302828),(694,1135039063399170220),(695,1135037413527748780),(699,1648379043718479918),(700,1648386740299874350),(709,1080995317645164718),(710,1053947328648847525),(711,1144045712428351662),(721,89464348029149190027550728),(724,693319268340639316834523488276),(731,235303676428338),(734,140203706269907),(737,38485054660628),(739,1022418282630906004),(746,4219246329085289787507094672441476),(750,22951305223),(754,1121523865061097526),(756,1139543212446818480),(759,12885426204),(783,140203706269886),(784,138553767559237),(785,10884056418588134064165),(791,1751936540138848260),(792,1396185707164516383),(793,1769950938648330244),(794,1787965337157812228),(795,3416084),(796,1751958533056086060),(797,1823994134176776196),(798,1842008532686258180),(799,3416132),(800,2301972),(801,70377267453983),(802,170428463505461),(803,3547445),(804,3383390),(812,3252501),(815,6308667417),(817,3514649),(818,3547417),(820,3547423),(822,8892371085556134215816),(823,8590925844),(825,3219749),(826,3252517),(827,105557411438613),(830,3186983),(832,3252519),(834,3350823),(837,3481897),(838,9335097462319832539309),(839,3547433),(840,14352044320389790793794),(841,14499618272979467206722),(842,1783483730447679532),(843,14942340130748496445506),(844,1819512527466643500),(845,1842030525603495980),(847,26643038307),(849,2531609),(851,1117012568181407864),(852,2548009),(856,3547447),(857,27381235811),(859,869276095567265816),(860,311992928795602618697247981598),(861,3350847),(865,18777556485582551763053622968556306476),(867,3547457),(868,16978984988),(871,10200776728),(872,15302434965),(874,3252551),(875,3285319),(876,3318087),(877,864757655888461849),(878,15200585535083281694728),(880,3023177),(881,468414498119122952),(882,3514697),(884,136905707946137),(885,229256362475570),(886,14610298737421724516418),(888,756685010740740136),(889,1026940575633997924),(891,2793793),(893,486445941139251236),(895,881506399244266231986032812052),(897,3383679),(898,1144046262788087982),(899,3514711),(903,900800198816596040),(905,864771401797632064),(906,138548264091780),(907,1144034165945630846),(908,1080944183911415920),(909,80273342496822),(910,3416421),(911,3481957),(912,1085489570483740817),(920,32039854985043498058178566),(921,126453636186244),(925,70729281737446154495582353),(926,3481969),(927,1121523316177961144),(929,227057339220018),(930,981897982155882520),(931,810728206269186100),(932,657604719426961424),(935,4722911454162711871520),(936,124524082295756912652320816),(940,631425893227580086235621040293),(942,1085493417767805061),(943,1134992872366907445),(944,1026930674324283433),(945,833231906056503320),(946,1396151622304153631),(948,1067452075250319412),(952,8892371076208741654664),(953,238048428613682),(958,1085498367651127501),(959,900803498021822473),(962,1148557009375518879),(965,9371815281487770419216),(968,70126110225834137407889544),(974,1148546562806874247),(979,911160443089542838655633596457),(985,76473745438468247414636692),(991,17613609726801645310645872814238875652),(996,9408843893572164059160),(1001,12101519019901194674201),(1007,711649014467035166),(1012,1139514621720789020),(1017,32946918338680239438708780),(1019,70124818809619494066225312),(1021,1035953266741813289),(1023,74960817064825511073480744),(1025,732949363141852782238491541510),(1026,8892303531561723437192),(1027,8634058124478226407589),(1029,1035937876733272169),(1033,468418346611146760),(1035,108310486261780),(1036,468429891953041416),(1038,247610980104290664207699984388),(1040,1535760461839237140),(1042,32988905898004),(1048,9408924974860010840240),(1053,1540410298191118355),(1061,77078356160941473930887326),(1066,12618906069084391374855),(1077,32039854962522750940889106),(1083,1144039663100477509),(1088,9334921797192333525152),(1093,1396151622304178207),(1094,36574175475913290428973073),(1095,316949223900316227203116556317),(1097,1697987916973531302),(1098,111225640025577310529265705),(1100,8855464075059792781364),(1102,1116972980930379896),(1104,9372026978707803414633),(1105,1080989263015518262),(1109,1860040526267899954),(1122,27716837426),(1128,123322977864093342074740802),(1132,1139516820744962201),(1134,123315119627687931564097602),(1141,9371972920119112179817),(1142,69823140833611887920095368),(1143,11363649245956354228265),(1144,1387141674270367769),(1145,3383639),(1146,12654934849062871531528),(1147,3383607),(1148,279253417023766553),(1150,1071984270166614182),(1151,2302046),(1152,138549270151198),(1153,7969822189595405762696),(1154,833250047998459944),(1155,119307280253000),(1156,119305065267224),(1157,1121515067961442473),(1158,2810197),(1159,1116981226327506974),(1160,170437120548902),(1161,51681744683028),(1162,833265447134494760),(1163,631422266450292401673656877215),(1164,65288783350142316036227102),(1165,9335178530949804883988),(1166,2287643992259098345492),(1167,3416405),(1168,833250047998476328),(1169,833201119059836952),(1170,136904701575352),(1171,833265441161150488),(1172,977386682523910208),(1173,1144033612632408136),(1174,977367990826237982),(1175,833250051756556328),(1176,140204713017532),(1178,115457138711704185023766583),(1179,136905372541112),(1180,1112492474403037332),(1181,8633945523490613698722),(1182,6826006960130593456158),(1183,8892199941622327484576),(1184,977366891314610204),(1185,1387138925356941332),(1186,262470492037476332793191841836),(1187,77078356138427326098120900),(1188,8892199942722308997289),(1189,9408924974860010389679),(1190,8412616104406569263134),(1191,4722911448664683872276),(1192,1080989268317249641),(1193,1026930674324283446),(1194,833250047327371304),(1195,8523301086745796616327),(1196,3416373),(1197,2793781),(1198,1535756613347213332),(1199,306273915075067924),(1200,306275014788022292),(1201,12581165904211053658180),(1202,3837377684774584614932),(1203,8855464059666629992472),(1204,3514709),(1205,140204444549304),(1206,1121531562716209321),(1207,810736453880905780),(1208,1044936279962443912),(1209,1144052852475240513),(1210,1135039055613730917),(1211,3088404),(1212,70376864907284),(1213,140204444156057),(1214,1148536666195222681),(1215,8560158544446727987336),(1216,8892402627796627202245),(1217,8634049118378147750048),(1218,7084401004151520624668),(1219,9335137996364538290345),(1220,169878707691573),(1221,279253417023799316),(1222,9334921797191997825177),(1223,65289410566464070132859025),(1224,1121498015665127448),(1225,11437553318590417354790),(1226,71335183677961894102401192),(1227,1148557009711120606),(1229,1148557009174192318),(1230,623994323983129723818510745796),(1231,623994324093810174514053849224),(1232,9335106447525834768546),(1233,1144046255405473857),(1234,139101106339868),(1235,9335097462319832735940),(1236,9335097462319832735908),(1237,1396149973036736550),(1238,628940642424295230179183345806),(1239,1531353631249178850),(1240,1148557009375518910),(1242,89464680070542517336350758),(1243,11437553318590417379366),(1244,1026930679088717888),(1245,869299193499615293),(1246,1085498367650955437),(1247,623994626362167588914137268428),(1248,101716705206406),(1249,1148555905367113890),(1251,22817841225),(1252,98966515687445),(1253,869298093920936096),(1254,8892362078356879474841),(1255,1026930678283411508),(1256,125357747904566),(1257,8634116660276118233255),(1258,1387138925356941337),(1259,1044961022798503973),(1260,1080989261941514281),(1261,869298644079460514),(1262,1139511872942645421),(1263,15200626079025269907526),(1264,900805692213108757),(1265,828761849185280148),(1266,1387137825643986969),(1267,4685720721840870236185),(1268,3481929),(1269,3837251568591855321096),(1270,3456788386828252150479121295447848218536230916),(1271,846776246755033139),(1272,10367646665915360477216),(1273,9335097462319832473764),(1274,1135012667871715449),(1275,187468410421256),(1276,37385543032852),(1277,257506036793989633953746812936),(1278,38486598369318),(1279,279796513545776008663348224020),(1280,2147688468),(1281,9335174030108285902912),(1282,9224480046622621188243),(1283,2785477),(1284,1396151622304055327),(1285,1148557009711120574),(1286,8892199939423304261792),(1287,7221164273386175812283920135528516),(1288,136905775120448),(1289,2785429),(1290,7416419872882147139732),(1291,792320314938127972792055103505),(1292,89464679944432381115809817),(1293,136905708339353),(1294,85765531050005),(1295,136904768807128),(1296,2398346975800010727444),(1297,136905708339401),(1298,76473745600617077198487733),(1299,5172640917321664286063109030035616),(1300,1135039062794510441),(1301,1121523316177813670),(1302,1148550411634647238),(1303,186923755315220),(1304,477900472430337107544534843432),(1305,1144050652847792159),(1306,770068),(1307,846777897163571221),(1308,8523079700),(1309,1148555360443285663),(1310,13355712633),(1311,17593863929864),(1312,12544812900801583775764),(1313,1080990362527146085),(1314,139104999669869),(1315,596757828217290738655873466527),(1316,12544812889798481444884),(1317,1085489570484183200),(1318,2809924),(1319,139654889455711),(1320,9076843046387409543207),(1321,19948973304261589440970756),(1322,70376865202270),(1323,70376865202196),(1324,51679194193940),(1325,1139548160853319868),(1326,3911160158018880258092),(1327,9076843046387410083975),(1328,76471679362599595298521236),(1329,1022420481855627428),(1330,77077581330140232613699719),(1331,99136086640974748669059080),(1332,1085498367650898096),(1333,1085498367449571504),(1334,9408911461862038323366),(1335,99135754491495030840434705),(1336,1080989263015518249),(1337,770116),(1338,6778765385),(1339,1085498367650947248),(1340,8560329680133324923046),(1341,77077913385045457242562722),(1342,8412616116501197168692),(1343,70729281719427358610702495),(1344,9335106449725394895010),(1345,4722911454162846089248),(1346,77078097884006443725979810),(1347,11438129878859730870327),(1348,1135039056150732865),(1349,1080973869852729385),(1350,631423777607526361175199858847),(1351,1144052859924390009),(1352,1135032463845695593),(1353,76473671809121789301661864),(1354,5132029054578151165235470724776096),(1356,76473671863186975331123381),(1357,27984953364),(1358,1148557009710989502),(1359,111229994015636605253779504),(1360,8633945523490613641361),(1361,1139514613868970012),(1363,1148557008704356542),(1364,170428463505427),(1365,1117018059497611305),(1366,2454434036765129948267213997989913),(1367,9335178533160573436076),(1368,981897982156210240),(1369,139103523422308),(1370,1396146124410396679),(1371,1148524020469465247),(1372,869298093987987519),(1373,103367068692158524131131410),(1374,14093889002893576904751),(1375,67),(1376,614076294861681134167680811156),(1377,277330607695589446404865884176),(1378,139104327958556),(1379,1603340298196131876),(1380,1139542110049312935),(1381,170427993694255),(1382,136904567234744),(1383,106115557138460),(1384,544992731664162836),(1385,170430946590775),(1386,96114251792847536963043358),(1387,9408924972660920287408),(1388,1139543212245352635),(1390,1121531563320213673),(1391,1144046262788169902),(1393,11437229051169969840137),(1394,106115557138606),(1396,1148557009711145167),(1397,1148557009375109293),(1398,846777897162530837),(1400,8892199942722308792465),(1401,626473226634512921529914081442),(1402,9408979023553701380196),(1403,14094388903002306756670),(1404,8892384591956164354210),(1405,139654956302364),(1406,103366442524835),(1407,631425893486019157450353451170),(1408,869295895300300828),(1409,1080983771162443888),(1410,38690311993429820636045360),(1411,140204712763580),(1412,9408965512754818834591),(1413,140204444549336),(1414,1126035161941237938),(1415,74961444515344891086233720),(1416,2924612),(1417,574473697957081921931403395206),(1418,9408978994412549038132),(1419,314468810017930061361778638892),(1420,186923754921989),(1421,999917878425231520),(1422,972891332455694495),(1423,1148557005818273957),(1424,124833028297921364977139750),(1425,114912388505734),(1426,8892375604549595537584),(1427,8855464068462723014696),(1428,65288783381672462371586183),(1429,294037365605496480590579132713720918097960),(1430,7969822190145161560199),(1431,70126147029240945290018964),(1432,16979419164),(1433,8892375604550803300525),(1434,8855193826645483528232),(1435,136904768807096),(1436,6308667421),(1437,27985223753),(1438,226507986247784),(1439,1062977070912282788),(1440,1121531563320582328),(1441,1121526065091354820),(1442,136904701681848),(1443,1085497268139270320),(1444,3984965149814424109076),(1445,911162558709727164256689332241),(1446,1085489569477165209),(1447,9371702663459204046949),(1448,8590925894),(1450,38485054693401),(1451,846783026726162629682228797461),(1452,311992929939422357805041467422),(1453,27649900665),(1454,7121298999747328344217),(1455,88520953937948),(1456,8121024606),(1457,9408884439714182586569),(1458,8449455562006065258644),(1459,1148555360108077278),(1460,1387144422915194909),(1461,8449478083853298245780),(1462,8121024582),(1463,22885113960),(1464,139098421690392),(1465,1148557008569901229),(1466,170437120548914),(1467,188570405363762),(1468,292764215905869849),(1469,9408979023553700946079),(1470,1148557009911931039),(1471,37387757658137),(1472,9187347846801680384148),(1473,136904701575369),(1474,136904768495769),(1475,136905372786904),(1476,136904701681880),(1477,9335137996365948010660),(1478,70126147164359930502480004),(1479,76473118411324069437014148),(1480,71335183677961894706487477),(1481,70124818773587398310961287),(1482,115457138711703636341669943),(1484,76471679349078350921670804),(1485,1878068121399910453),(1486,1387141674270367764),(1488,8449437547608159887508),(1489,8892393620597372231855),(1490,206716307021865),(1491,170427993604115),(1492,1044962122512498852),(1494,139091845226517),(1495,1396185707835744306),(1496,1396185707835744309),(1498,1121531562716307637),(1500,9408924972659309617328),(1501,1062977070777794597),(1502,70126220762165797121491079),(1503,8892375597402300121224),(1505,7969880750134456926341),(1506,74357498236005667636035718),(1508,65289410679062857581273238),(1509,7416419872882147139734),(1510,153935184920601),(1511,8449455565305607004329),(1513,12619050184275017670664),(1514,9408911461862038323398),(1515,812120100536059364814025449509),(1516,9408924972660920205478),(1517,2576128490155799620174094440783916),(1518,13423386756),(1519,1062977070778040520),(1520,9335137996365948010696),(1522,887308094182588581),(1523,584377824689863841435209760933),(1524,71335183677961894706446504),(1525,22952009807),(1526,76473450466230945816576181),(1527,1842008535035191302),(1528,207261633232903),(1529,1053962173599522951),(1530,1080990362527146057),(1532,1148555359436914878),(1533,1031430430090764457),(1534,77078245480481981489201327),(1535,55617081744409742328004743),(1536,2547806),(1537,51681207705653),(1538,69827109068831),(1539,1220702),(1541,13134550210374361751588),(1542,1148555360443310239),(1543,3969686470582679748221268326546125840978395172),(1544,136904768422041),(1545,22952271903),(1546,8892123361184792559752),(1547,8121024532),(1550,1261043631872221192),(1551,761192458859642934),(1554,51177306242105847302383458256748167174),(1555,1148557009912447198),(1556,1121527163998158902),(1557,16712130686),(1558,51679194226713),(1559,9335137999664684048585),(1561,9335137996365947805872),(1562,11363649242107862130708),(1563,9408843900169233825816),(1564,589330189420618157237992784041),(1565,65289410719601851297374341),(1566,188025011822665),(1567,423374101181308948),(1568,864795044384989340),(1569,1135012667871666289),(1570,2150158270770895451292580360273924),(1578,262470492037476336092599304198),(1579,66527433236505),(1581,153935184863240),(1582,238045945298952),(1583,2801887)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa72052c3fb10b9 0x28c0618aa90652 0x2f405280210922 0x265c2bd82168147) (w 0x28c236420f8b9e 0x2c5442340a391e6 0x107c3a242158fb2 0x120424383fd1562)) (q (w 0x2940518415042a 0x12fc17440a3817a 0x21443b48857042b 0xc41a34217909e) (w 0x826018820884bf 0xd1214ec0311305 0xc43ac42b78062 0xb8e018832285b3))) (q (q (w 0x2672174c0310615 0xc451342eb8062 0xc2e01889be8607 0x245a191c031148d) (w 0xc42c6432d8062 0xd16018873a8687 0x2a021a3c03114fd 0xc44d0435d8062)) (q (w 0xf4e0188a8c873b 0x2a52006c0310019 0xc455043db8062 0x46018801087df) (w 0x1e7200ac0310029 0xc40ae43fb8062 0x101e0188af282bb 0x2be210fc031043d)))) (q (q (q (w 0xc457f441f8062 0x13d60188a7a88af 0x24ea211c0310845 0xc45f9458d8062) (w 0x176e01888068b2f 0x274a305c0311871 0x56c5cc40318062 0x20543d287e710fe)) (q (w 0x9341068ac28c5b 0x75c14786751596 0x21ac5f88855032a 0x1ac405886d3079a) (w 0x1d2c47987570d1e 0x94c34b424d8042 0xc10184bd0db2 0x2afc10b862d049a))) (q (q (w 0x2f43ab86b10e96 0x93624b8493071e 0x75c1478675049d 0x21ac3698bf1032a) (w 0x1d5c34780b1079a 0x2c6010874b11e6 0x30c0cac48b0f71 0x125c24988530162)) (q (w 0x1a5c2aa859484a7 0x12f434f8695049e 0x80c0d5860d0676 0x18b40588ba71552) (w 0x2afc126862504a6 0x28c24b8493017a 0x1d4c39e8c170116 0x1ac4347874d123e))))) (q (q (q (q (w 0x11b42ec874b0eae 0x17643a588f305ce 0x1d402980050106 0x2c82051c1bf16c2) (w 0x151c42840b1851e 0x9363ec884710ba 0x233a127cad50e85 0x236c44a88c30a9a)) (q (w 0xf3614788aa84a7 0x6ac059824f1551 0x1aec01081cb0c7a 0x6c60d888548397) (w 0x209c40d80691021 0x20a127c17d101a 0x16245724083837e 0x151e1a6861f06f2))) (q (q (w 0x1bb431e869f0405 0x124c24b814f07e2 0x2404162854711d2 0x1eb444388cb0fde) (w 0x2afc00288d710b6 0x6fc5b0849100a6 0x23cc3ab86b10146 0x8404185d90e96)) (q (w 0x1b5c0d881ca829f 0x1c343888673070a 0x84479849d0e16 0x41407387148363) (w 0xb142388c3b165a 0x1eb444389011162 0x6c43018a4f10b6 0x53c1f383e90722)))) (q (q (q (w 0x14c55f800516c2 0x1d2c05e80a3037e 0x17643ab868f0d62 0x8f44ed40a38106) (w 0xb140b6822f06fa 0x2d8404580a2829f 0x20c0df8053000a 0x17643a6891f08ba)) (q (w 0x5b40b0878e8107 0x87c0a7861e8117 0x6c600687468147 0x166a041c083182d) (w 0xcbc34c41cb84ba 0x6fc03a8082843f 0x6c00f880280eb 0xde200dc0d50002))) (q (q (w 0x1a0400d401f8626 0xce45ac401b8cb2 0x1e8a041cbdb128a 0x1ebc3c787a9065a) (w 0x1adc42f422f8f26 0x1d3448f8461017a 0x6fc02980050bb2 0xce65678b5c865b)) (q (w 0xce4126c24d10b5 0x124c2f786cf0116 0xca420c8c55092a 0xc55480c308da) (w 0x232a19cc491157e 0xe163f788e90a8e 0xc542a3cafd07b5 0x89404582c5070a)))))) (q (q (q (q (q (w 0x2c745584385849a 0x24a4240848702b6 0x1e6c44389b90fba 0x130424881bf070a) (w 0x126424a86ec870b 0x15361cb8abf070a 0x8b404184950709 0xafc0c3841903ae)) (q (w 0x18d40d6885508da 0xce4347854d0daa 0x11741cb8abf0736 0x1d3448f8461138e) (w 0x1d5c358874b11e6 0x141968075174a 0x8b60df805316c2 0xafc0c3833f162d))) (q (q (w 0x2fc40d68855051e 0x124c24b86ed0c6a 0xe6c1cb8339045a 0x23cc23089c708ba) (w 0x1d2c358868f123e 0xcb45d287570e9a 0x14c55f800516c2 0x1c6a116c075037e)) (q (w 0x165c196c00d002a 0x56c4be8b1d0673 0x120424384710fb6 0xe16431879910e6) (w 0x54612e862b02a1 0x11b4107825d03ad 0x1244240848710ce 0x1d2c47987570d1e)))) (q (q (q (w 0x126437686d5138e 0x1d3448f845d072e 0x125403a822d0bb2 0xe144398abf16c2) (w 0x1d3448f89c700a6 0x21c403a81bf0bb2 0x6fc029879883af 0x14c41d801a870b)) (q (w 0x23cc3ab868f000a 0x1b5424b85d90e96 0x12e200dc1bf16c2 0x2843bc854d88a2) (w 0x218c0ad84710036 0x1bb424d84910fb6 0x11741cb84970d2e 0x11840eb8abf0926))) (q (q (w 0x17643a6891f138e 0xe145b08075045a 0x31540d68a088037 0x1d5c3588abf16b2) (w 0x11741cb89c70036 0x8b42ec874d123e 0x2865b0841900ea 0x340ebc0150e29)) (q (w 0xe16223843f0b2e 0x11e424a87ef12fa 0x11c44748b610142 0x1d3448f89c71162) (w 0x14c3d680750bb2 0x1d2c479846d037e 0x28423645558bb2 0x17643a588f30bdf))))) (q (q (q (q (w 0x2a742e787a28c1b 0x82458f8ac08c9b 0x19341a8834f073a 0x1ebc30684950f1e) (w 0x14c2e887930f2e 0xd5c5b08491000a 0x247c23080bd0aaa 0x6fc11685d90e9a)) (q (w 0x193e31d80c68c9b 0x265c21b85710f4d 0x250413185cf12fa 0x194e24584cd0f62) (w 0x1956223843f0e2d 0x28424a865315f5 0x23cc5b0849108da 0x15543a9873d0e96))) (q (q (w 0x17643a6891f138e 0x2863268075045a 0x3400a80110e65 0x1204243820f0ca7) (w 0x22cc11588e28cb3 0x2d34463422b8fe2 0x199e243820f114e 0x14dc3d384710771)) (q (w 0x187c2e78571114e 0x18ac1fc83291476 0x56c333859104ba 0xee62f881bf0ba2) (w 0x121c54e8151041d 0x12441dc87e50b9e 0x1efc0e641518982 0xec41ee804f0b46)))) (q (q (q (w 0x233432a84870e2e 0x18ac1fc832f0656 0x24ac459822b04ba 0x2afc306847902a2) (w 0x1a3c3638b610922 0x6c3a9873d0eae 0xe6c1c789c70aaa 0x30c326807508ba)) (q (w 0x1d3448f84610142 0x17ba050c22d0bb2 0x23cc5b080a1092a 0x722050c5d90e96) (w 0x2d8403a8abf0736 0x117400d822d0142 0x6e2ec874d123e 0x2054162816d07b5))) (q (q (w 0x1d4c39e82528143 0x1244050887f0bb2 0x1e9403a84c116c2 0x6fc002885300a6) (w 0x21a203ac01b11ae 0x2f4316862703e6 0x1c0c2a0854508c2 0x17643a6874b123e)) (q (w 0x214c46b80750936 0x14c5b080050036 0x14c3ca4005837e 0xd3400f401b800a) (w 0x1632029c1550586 0xd341be8379060a 0x1e6c3d7878f0116 0x1f3a03ac9270f26))))))) (q (q (q (q (q (q (w 0x32444387ef00a6 0x17643a6891f08c2 0x6c002807511d2 0x247c4e38aac80a7) (w 0x1d655f85d90e9a 0x2f406489850569 0x1eb403a88708143 0x216a029c0530932)) (q (w 0x247c2308151819a 0x14c3d685d90e9a 0x726002884080a7 0x22c2116c28917e1) (w 0x1d3448f89c7142a 0x8b45f742538bb2 0x9ec5068346869b 0x2c00787148773))) (q (q (w 0xdfc188825e8a6f 0x97c1bc455586fa 0x1554132827113b6 0x1c3c5b789c68aab) (w 0x305c05e82528bdf 0xb3c02981c902da 0x2efa029c0530392 0xe3c129c07f0a66)) (q (w 0x271c22e88791252 0x1fc07588048c1b 0x14c44340eb88e2 0x6742938b2e80a7) (w 0x2dac0648ace8c5b 0x193605e88bf0f5a 0x19560b381610f61 0x305c00d80530c99)))) (q (q (q (w 0x5460a887ac80a7 0x193600a80110361 0xde41bf827104bd 0x305c02981508ccf) (w 0x5fc0bd82b080a7 0x19d40b680a28ceb 0x28e24882cf017a 0x1f3a29bc0130a6d)) (q (w 0xb3c24887ef0846 0x23cc5ab845c8cf3 0x22c43a6874b123e 0x19e424a8a150bb2) (w 0x216c06882cf157e 0x72405e80a302da 0x1382029c53700a6 0x28e29381990abe))) (q (q (w 0xdf20e4c6b10c89 0x2dac4ed858d0692 0x14c474453797f6 0x1cc0f64053982e) (w 0xfa424e4679874a 0x14c44343e787ce 0xfa606486c880a7 0x1f6224ecb0114c1)) (q (w 0x12743fc89c90846 0x108e06480bd0caa 0x1d233dc48b1391 0x19ec16184230932) (w 0x6c248822507d2 0x3340688b7087d3 0x14c60b83e90847 0xadc2c6837487d3))))) (q (q (q (q (w 0x1ebc0648afa8d03 0x14c1f48c170d3b 0x2dc4068822487d3 0xc545b5824a8d3f) (w 0x2f434f80c90cf6 0xfa400d8053182e 0xb6414a858c8497 0xc5457e82b5055e)) (q (w 0xfa622b894885b3 0x115e00680150de1 0x120421f85978b2e 0x20cc23884870972) (w 0x5b43a6891f138e 0xdf234fc0050bb2 0xc2435ac25f0b1a 0x17ba35bc6670632))) (q (q (w 0x4c005800f142a 0xb3c05e816d0d6e 0xc5457e83e88bdf 0x2bf40b6866687d3) (w 0x1ada35dc2cf062a 0x1af616787f912de 0x305a365c16d0d6d 0x14c125869f0bde)) (q (w 0x122c3db45ef8922 0x20a4366c0d10d3f 0x187c23080bd029e 0x2dcc3a6825f123e) (w 0x143fa88350bb2 0x3c2458016829f 0x34435b80130016 0x305c35e82cf02da)))) (q (q (q (w 0x12442f7814f0d76 0x2bea005c24b00a6 0x2f4052814f81a2 0x17d455740a581de) (w 0x27742c68bfb0bdf 0x1af618a8881127e 0x92c00580a5182d 0x32460b400b80a6)) (q (w 0x2c3cd848b0f7a 0x2c241e940a580a6 0x1b561a882088497 0x1b5e2df82951095) (w 0x212c376c5cf10f9 0x15ac5bd83d28ddf 0x16fc36b81970822 0x2d9415782b51262))) (q (q (w 0xd443768a9c8de3 0x1bc4186839d0dde 0x2004002882d0922 0x3444d246ed817a) (w 0x1bb637688470ddf 0x3a404a8133026d 0x22243768c168267 0x1bb60058053014a)) (q (w 0x1d3448f86ef08c1 0x29437689050bb2 0x2e00280530016 0x14e42280cd0f31) (w 0x2cba052c5dd0c79 0x22fc458819d0a5a 0x3040528c1c8ddb 0x2afc5ac83f10f5a)))))) (q (q (q (q (q (w 0x19940058beb014b 0x843a588f30eae 0x174c3a6891f08ba 0xf0405f470b94ae) (w 0x1d5c33280f70bba 0x174c3a588f308da 0x1f447688ca8783 0xe3c2608621070a)) (q (w 0x1d2c479846d0752 0x3041e0814b0f12 0x247c22e8a570042 0x15b203ec5d30e9a) (w 0x171c26f831d0822 0x22fc0ce862d056a 0x1eb406487cf00fa 0x6c38583ed08f2))) (q (q (w 0x295c05e8abf0016 0x1d3448f845d071e 0x784236431d8ba6 0xfc41988a091552) (w 0x145446541e196b2 0x18840ce85c709ba 0x12543f7815b142a 0x21044388beb03c2)) (q (w 0x2afc0058005063a 0x23cc3ab86b1017a 0x1174010838f0e96 0x295c2e9874d123e) (w 0xe3c05e86ec863b 0x247c22e8391072e 0x1d34002831d1082 0x2ea218eca570ba6)))) (q (q (q (w 0x67446583c18a2a 0x29423c807d117e 0x1d5c3328abf0016 0x247c22e8021071e) (w 0x11b420c8a570e9a 0x1442082c90f5a 0x174c3a588f3063a 0x137425f88ca80fb)) (q (w 0x22fc458819d0a5a 0x210403e83970722 0x1d3448f845d071e 0x75a03ec0050ba6) (w 0x1522052c00d0022 0x2ec299871500ee 0x254098812f08ee 0x10d430f85bd0972))) (q (q (w 0x122405285810886 0x11e424a87ef02aa 0x1f3c1d4841903c2 0x17443d680c908da) (w 0x188204ac0bd0922 0xe3c164862d01d6 0x307412587ee8177 0x13c2dd85c10302)) (q (w 0x149c05182dd09ba 0xea445f88b1033a 0x25423683970722 0xe3c01080bb0f5a) (w 0x23cc230845d017a 0x1d2c3588665123e 0x21c42ec87570e9a 0x1f44b98a891082))))) (q (q (q (q (w 0x2afc0058491000a 0x256238810280fb 0xa7c612820d06c5 0x3ae25e86ea8177) (w 0xaec15e832f035d 0xbdc17d86988207 0x18ec3418102825f 0x216c062822d0512)) (q (w 0x1ac455f800510e2 0x118422e80210eae 0x1f42ec874d123e 0x1fc402407d8016) (w 0x121c3a2410388e2 0x4c62e789970b0e 0x1ea41ce8a450b25 0x173c4cb857b0b12))) (q (q (w 0x124420b841d0f46 0x2a720aac5f10f26 0x2fc2e7803d1222 0x4c43d141d78f46) (w 0x5540f0820d88f2 0x1ac43d7807d0922 0x1cf43a588f30eae 0xe5c23080210ea6)) (q (w 0x17643a6891f08ba 0x126411741558016 0x1254117424b8922 0x1ea4575824b03c2) (w 0x841cb81550c56 0x247c479846108ba 0x1d5c3a6874b0d62 0x12443cc87af0bb2)))) (q (q (q (w 0x55655f807d0016 0x173c01e89111475 0x122c3d887c5017e 0x1b24236841900ea) (w 0x1ac455f807d0be2 0x271c3a588f30eae 0x118406080c91632 0x5542ec874d123e)) (q (w 0x1184064807d15f6 0x5542ec874d123e 0x149c2ad84e080eb 0x124443581d682ab) (w 0x118401087570d62 0x17643a6891f08ba 0x124410687af00fa 0x1d120ebc7af00fa))) (q (q (w 0x75c236420d8ace 0x30c3a588f3157e 0x1d3448f84610d9e 0x23cc5f587990bb2) (w 0x1f120ebc5d90e96 0x122c3e1819d0782 0xe3c23080c900fa 0x17643a6891f08ba)) (q (w 0x1d600d807503ae 0x56c4be8b1d0b2d 0x12540f041d788e2 0x75c3eb822f8932) (w 0x1ac44798481090e 0x20cc2ec87570e96 0x2c00288431056 0x75e03a8abf00fa)))))))) (q (q (q (q (q (q (q (w 0x21b4479862b1679 0xf941d4853308da 0x1fc50a84b707ba 0xb241c789d108e2) (w 0xb760ad8a148497 0x17643a588f317d5 0x28ec2e788a6863b 0xb240ad8351142a)) (q (w 0x12dc1ee43ed8be2 0x24b43f0807f142a 0x1bc41ce83ed0592 0xea416480bd0cea) (w 0x21dc16e87f087db 0x27e090809e85bb 0x23cc1ab83ed08d9 0x125416e85d90e96))) (q (q (w 0x1ac4479831d03c2 0x92c2ec87570e96 0x1f40058491017a 0x75c164838f157e) (w 0x13041c983970736 0x11c4129412180ea 0xb9c0908c1683af 0x1b5c1a88a9c8243)) (q (w 0x2d94158839d0b7e 0x7a20f0c19d0cea 0x149c1ce824b8366 0x3c036886d14b6) (w 0x38452b871b0c56 0x67427981e1017a 0x20ac4aa88650be2 0xa6c1ab800510e6)))) (q (q (q (w 0xde01b846c801f 0x9843ba816b0a99 0xdc20084050b36 0x20cc2388947107a) (w 0xde41a838f0922 0x164c2cc82590ab1 0x1cac2e789970ae2 0xef41d68635106e)) (q (w 0x23cc55f883d08da 0x17643a9873d0e96 0x187a129c391000a 0x223c2c187d706a2) (w 0x94c52d82f5073a 0x122c3db80c3006e 0x1fd442188350be2 0x1d2c4798491000a))) (q (q (w 0x842ec87530e7a 0x94e16481e0806f 0x28ec16ec5cf1169 0xe7444787e306a2) (w 0x122c37887c305ea 0x19d41ab85f104a6 0x1454466431d8592 0x23040ce85c709ba)) (q (w 0x124401b82c9063a 0x20da01bc38f017a 0x210c2408487041e 0x22ec16e8af4863b) (w 0x18b44d1425384a6 0xc7416482531182 0x2f41c780370c56 0x1d3448f846108ba))))) (q (q (q (q (w 0x14090800f0bb2 0x1f400583570922 0x33442b400f80ea 0x3443cb40378f52) (w 0x1e8203ac9c90f1a 0x1d2090c84f019a 0x118403e82538916 0x3c2ec874d123e)) (q (w 0x5e60bc846c85bb 0xd445fe431d81fa 0x24c58143ed8b9e 0x11845d688448803) (w 0x3c2ec874d123e 0x2c434a440580fa 0x94412c84c7035e 0x105c20e82070b26))) (q (q (w 0x26ac11985948163 0xbec34a832f04a2 0x131c264829f05ee 0x2c45ac847b0dd6) (w 0x1f2058c62b0512 0x3a40d842f78916 0x254243848101ce 0x8bc3ec815b163a)) (q (w 0x273c4278471072e 0x2c413141b19052 0x1f0c1f38683138e 0x1c4431d86350eca) (w 0x8b414480d1018a 0x1417b81b1069a 0x1ac455f807d0922 0x1d2c47987570c8e)))) (q (q (q (w 0x8405e87530e7a 0x1d3448f846108ba 0xb74005800f0bb2 0x273442640b1880a) (w 0x11b41c888570752 0x1ddc198822f111a 0x4e40ad816b0fb2 0x23cc3ab86b1157e)) (q (w 0x1174010838f0e96 0x17643a6891f08c2 0x2c420282dd0016 0xc7450a41b1801e) (w 0x98e03f852d012a 0x1da42dd852709b1 0x71626081c510ae 0x81c5e9826100cd))) (q (q (w 0x15e2033c62b000a 0xef42cd859304a2 0xbde2a7820788da 0x15642e7820b07a5) (w 0x21343fc820710a2 0x19c17b89311882 0x18ec32587290e6a 0x18ac42684c10c5e)) (q (w 0x1f62103c49106ae 0x4441c88207045e 0x6c4131884d038a 0x20a424587b90186) (w 0x1ac455f807d000a 0x1b943a588f30eae 0x2f43a9873d0eaa 0x118422e8021071e)))))) (q (q (q (q (q (w 0x3c2ec874d123e 0x101416e80ef0016 0x1434f41b18162 0x2d6423d80ea838b) (w 0x1d2c479874d00ce 0x1d4c39e87550dca 0x1d941a6871107ce 0x192c3ab86b10512)) (q (w 0x1764116863b0c5e 0xbd41fa4067818a 0x122c3e58a5b02aa 0xf9c40e81c500ce) (w 0x34406287110eca 0x6c41a6822d0512 0x17c420280b10982 0x191c3588abf00fa))) (q (q (w 0x1174010838f0eae 0x17643a6891f08c2 0x2e16e80ef0016 0x2c033c14f10b9) (w 0x17643a6891f08c2 0x2852005c00f00fa 0x3e42088b10592 0x26e403ec19d0781)) (q (w 0x11c408340b1871e 0xc5c35a40eb80fe 0x8220d8c667060e 0x1f6a0e2c26904e6) (w 0x2f2443c420782c2 0x8943cd422f9252 0x16bc11e839c844b 0x15842248c2f0c02)))) (q (q (q (w 0x7142c185aa84c7 0x1804205830d073a 0x5a16ec5f10ac2 0x5e00680150022) (w 0x134217bca1d0f31 0x2c5b043078306 0x18b4306887a8017 0x21f218bc45d071e)) (q (w 0x13cc3a440b18162 0x1b403c80730f02 0xfd6238890287cf 0xe3c436862d13a1) (w 0x171c28a84dc880b 0x102e4e8819d10ce 0x16b220bc38f03ad 0x1f6a20ec44f0a66))) (q (q (w 0x10f45a54479894e 0x12c42c5899688f7 0xf841ee8521087e 0x53623d814c87bb) (w 0x121c22bc01108ad 0x131e25387ee8963 0x6ba196c0110659 0x2e9c55484c98462)) (q (w 0x2f40b68a3089a3 0x1184002801b0fea 0x1764482874d123e 0x1400d882d1052) (w 0x45608a86808a93 0xdd420982790109 0x45608a82b7024a 0x45608a848b149d))))) (q (q (q (q (w 0x66c08a8a610f9d 0x195415a817b032e 0x22c5304115959e 0x45406487930f5a) (w 0x19dc3cd4115817a 0x152424d8c17022a 0x1e5a08ac00b0c06 0xdd642d8c170cf6)) (q (w 0xcfc0d74115822a 0x4da2a6c2bb057a 0xb0c36d45598652 0x4541ba8005124e) (w 0x174a08acb610a92 0x18841dc8a8f07aa 0x5ec50a86bd149e 0x5b430182b516d6))) (q (q (w 0x18f446843758016 0x247c47981110af3 0x2a3c2e9874d0e96 0x293c06780c30772) (w 0xc545678823001e 0x180c00280bd06ea 0x5b424b8493157e 0x16340f6400f8016)) (q (w 0xdd60ce8bfb0a5a 0x293c1dc8a8f14ad 0x2c0b686030d7a 0x2b9457e400f801e) (w 0x24142a4800f03fe 0x402007c005022a 0x1c4a0ffc06d01d2 0xad4157819b052e)))) (q (q (q (w 0x33c06185788b17 0x2c605884628af3 0x247c47981110af2 0x21e455f874d0e96) (w 0x153c26a4593942a 0x1be421b871f0b5e 0x77c0c183171032 0x21ec4dc82b1009e)) (q (w 0x39c27982970202 0x1cc3b8887c862f 0x165c18b87128b2f 0x174c312888304d2) (w 0x162c1ce87e90b26 0x124c50a81ff10f2 0x1f740ad8801092e 0xc5e443800b0936))) (q (q (w 0x174c3a6891f0161 0x6740aa40b18776 0x8222c5c38f1372 0x153c3b886010bea) (w 0x67443d84d510fa 0x164e4008183032e 0xa5420381c517fd 0x20042c982ad0b8a)) (q (w 0x6cc13481e28b27 0x1c7c2c9839d0556 0x220c2c584630df2 0x8bc1dd80b10c4a) (w 0x384389806d01d2 0x221c18b80bd01b2 0x3c40087dd02b6 0x45400289050a92))))))) (q (q (q (q (q (q (w 0xada007c00b0936 0x5c41bf80b184e2 0xc242c6834682e3 0x8be0b881b38632) (w 0x25bc42387d910b6 0x2c24d800f0ff2 0x45400289050a92 0x45657e86bc801f)) (q (w 0x2d82138c6490de9 0x2cb4595400f801e 0xaae0ad8471020a 0xc5e1438baf1055) (w 0xc843db857914ad 0x11b41d68317055e 0x1d3448f87570d62 0x189c2e9874b11e6))) (q (q (w 0x20cc24b8493105e 0x2c24d87d70556 0xaae00288410036 0x189c15580bd14ad) (w 0xe6422e42ab8016 0x6bc33f86930c66 0x2e5415f8233007a 0x1d3448f823388da)) (q (w 0x20bc3a5870311e6 0xccc55484970926 0x189c2e987570d62 0x311218bc0050016) (w 0xc5c4aa4549872a 0x6c002800f0556 0x2c3138a548037 0x6e007801b0557)))) (q (q (q (w 0xc5e06080cb0c79 0x295c2c5c48b05ed 0x3c438800b0c4e 0x247c00282328b27) (w 0x1d2c38188f30e9a 0x2aa455f84970926 0x174c3ab86b10666 0x164c119c00b0c4e)) (q (w 0x28544314593801e 0x16f63ed815b0b2f 0xef430482110809 0x354059846d0e86) (w 0x1a5c34884bd0cae 0x23cc1dd83910726 0x124c3a9873d0e96 0x2afc00d82c9092e))) (q (q (w 0x1174010859301de 0x189c2e9874d123e 0x2d7c2cb800b001e 0x164c164800b0936) (w 0x23cc55d40b38036 0x117455f84930e96 0x189c2e9874d123e 0x2cc061800b001e)) (q (w 0xb24005849b0b7a 0x102a059c01b0b26 0x16f41c782c90776 0x1d3448f80b308c6) (w 0x126c00786270ba6 0x6c2c982c90016 0x6dc28a81e88167 0x674036886701ab))))) (q (q (q (q (w 0xb241dd89d10e36 0x2f423180e101b2 0x189c2e9874d123e 0xef603f83f48423) (w 0x56c03f84711651 0x8443ed88630e36 0x3c05980d901c2 0x6c164800b0936)) (q (w 0x295400782330b26 0x6e005800f0c4e 0x2ea2059c6b302e5 0x12943264173833a) (w 0x6c42242118942 0x6c11982aa8037 0x8bc42f400f801e 0x56c117401b9242))) (q (q (w 0xaae55e83628467 0x6e0ad87fd0035 0x56c1c08abb0b2d 0xe042498aba87eb) (w 0x1d2c47980c505ce 0x189c52b800f0ba6 0x1f6c00288710036 0x219a202c00b0936)) (q (w 0x307c04a831d0a42 0x23cc1fa840510c6 0x295c3a580bd018a 0x21c400d86270ba6) (w 0x3c00287db02b6 0xe3c00584930936 0x315c3cc401b85ce 0x14415800f0036)))) (q (q (q (w 0x84c0c9401b96c2 0x1a0c36c83ae85cf 0xfd623684970a9a 0xe4c2a4863d0165) (w 0x15241fa40b3872a 0xa240028493092e 0x1d5c358874b11e6 0x2afc116845d0016)) (q (w 0x1d3448f8461018a 0x2e007801b0bb2 0x2d7c04a82571161 0x3c12987ac801f) (w 0x2c5b0400f817a 0x6e20f837a8017 0x3e14d80d1001d 0xb0c0b086bd11ad))) (q (q (w 0x18443f3833310fe 0x1d2c47987031826 0x15042a288150ba6 0x1f9c24d8b6087eb) (w 0x235c16186bd02c2 0x20541fa862710fe 0x21a4002800b1072 0x2a1fac00b10a6)) (q (w 0x1f445b440590d2 0x2c41c88c30726 0x2e82205c38f000a 0x133c23188b7017a) (w 0xac4183881c897b 0x14fc52b80bd0042 0x1014148889107d6 0x1bac14384bd0816)))))) (q (q (q (q (q (w 0x247c38e85430a8a 0x174c00288390e9a 0x28da010c00b10a6 0x17c41f68461073a) (w 0x230c50487e711ae 0x2054010846d007a 0x124420283f511b6 0xa1c47987570d62)) (q (w 0x247c2a185450dd6 0x214c2e9874b0e9a 0x284c16c40218016 0x247c010887f11ae) (w 0x1441c85d30e9a 0x2c1fa88db10a6 0x233c5b388c28043 0xfd446d85f10c56))) (q (q (w 0x1e92183c00b11ae 0x1aec09c80bd15a2 0xc1c43f855505b2 0x20e440a802111ae) (w 0xfd446d8853000a 0x7c2010c4910016 0x3d420585dd003a 0x2b1c45b401d88c6)) (q (w 0x1f1a0f8c183033a 0x2f406482b30642 0xa440f888d7003a 0x1c7437588f3050e) (w 0x1d2c5b68665123e 0x17643d287570e9a 0x150c2a280210592 0x214c00288391122)))) (q (q (q (w 0x165b084050016 0xa242ec88c50e95 0x16005800510d2 0x1eaa005c51f1789) (w 0x242a00ec7cd0192 0x14ac4b5402188de 0xa461c783de83e3 0xc1e3e880c90f5d)) (q (w 0xfae3d880c90f1d 0x303a1f6c1970559 0x16c42f585750ae6 0x101628f8b3687eb) (w 0x4d2205c19913e5 0x227225ec241047e 0x13b228ac0e701d2 0x27dc23145418afe))) (q (q (w 0x56c09185148a9b 0x48e45787ab1212 0x29c012844d010d 0x24413381b5015a) (w 0xef2012c39d063e 0x1a9a053c8af0246 0x1dc44644123894a 0x182c59185ac877b)) (q (w 0xac40ef88c90afe 0x1b444e829701b2 0xc3413483bd00e6 0x23221dec81f073a) (w 0x66c28a444d804a 0xab20abc157056a 0x13bc1de829503a2 0x15f44c3860b0b5a))))) (q (q (q (q (w 0x11b41d488c90a36 0x22bc4e386f511e6 0x1a9c2528443169a 0x164e0ad8481090e) (w 0xbe424985750d85 0x11ac23d859b05fe 0x23cc20d873d06ce 0x1bf437a86f90d8e)) (q (w 0x9840a489c7087a 0x29e07780a685f3 0x239a17cc33305f1 0xe741b382190666) (w 0x239a23dc81f05ea 0x153c23d82f91262 0x524130843d0b36 0x1be439e86fd0d8e))) (q (q (w 0x23cc464846b0922 0x11ee00289c70dea 0x1114049802d02ad 0x11ec3c38079004a) (w 0x120424387cd0d4e 0x164c46f88c90916 0x56c40f886f157e 0x16aa012c005014e)) (q (w 0xe742ff82690b0a 0x384099889c805b 0x94472407981b2 0x51c5004025800a) (w 0x1eac3e6801d0267 0x11ee05e8a0082af 0x942cdc48b02ad 0x7aa012c00511ca)))) (q (q (q (w 0x1fc299841d1592 0x207c1ce83bd04d2 0x22bc20b863e877b 0x142358a750e02) (w 0x239c10788c8882f 0x121c20b84910936 0x166c2c880050902 0x1084086420f800a)) (q (w 0x4b4095861504b2 0x1b1c334876b06ce 0x126c23587090e0e 0x864464410d827a) (w 0x11ac1cb8a4c825b 0x4b2086c49b021a 0x120424386a70946 0x8a43e6810d11ce))) (q (q (w 0x2afc17a839d0642 0x83c46f8331103e 0x105e002886f0fda 0xcf430a818307e9) (w 0x1c743b582b509ce 0x28d43808707017a 0x212a19ec49b08d6 0x1a9c2b584a303f6)) (q (w 0x24c454c8481090e 0x130455f833d11ce 0x1fb4198835711ca 0x105c00288df10de) (w 0x943f688e5041e 0x2bdc20e4025800a 0x29d438388af0ed6 0x239c1a0849b08d6))))))))) (q (q (q (q (q (q (q (q (w 0xf720fdc3e904f6 0x2a741d486d10696 0x239c457846d05b2 0x126c027806111e6) (w 0x118451a8a3f0dea 0x7ec54c84b5095a 0x5bc00e87ab0f0e 0x4e40b3890f02da)) (q (w 0xc54260881f0d7a 0x21bc4728025110a 0x99c0f14025800a 0x22f40ce878707ce) (w 0x78c0a18a1683c7 0x1ac419882c10352 0x1aaa0a1c7090d8e 0x124c2bc41e38c6e))) (q (q (w 0x404039889c83f7 0xeac36e410183fe 0x11343c341ff8836 0x2322107c15b103e) (w 0x38444e806d01aa 0x156c29384da84cf 0x4440fd84608583 0x23cc20d891f08d6)) (q (w 0x9841b386bf0d82 0x1454039820f0292 0x1f340ad80a70202 0xbd419984f30916) (w 0x171c16088df056a 0x11aa080c8bd033a 0x4043f6849b0286 0xe7414382c111be)))) (q (q (q (w 0xad415885c705ea 0x99c45e819d103e 0x22f427988e5033a 0x121c3534101800a) (w 0x784251849f0287 0x40447381e184ce 0x6744378abf06ae 0x1445e84f311ca)) (q (w 0x2fec2c688d88203 0x22f440f8101110a 0x822080c00511ca 0x38c2b48027047e) (w 0xddc2e282970c02 0x2fec2c682b5055a 0x4040ab8885062a 0x22f40ce881f0916))) (q (q (w 0x4da013c00511ca 0x27cc10441018472 0x960128026841f 0x1240f485211191) (w 0x1fc07582b101da 0x99e2908bbc804f 0xe9a19ec16d0d79 0x1e421f3c1d7090e)) (q (w 0x83a1fac5210766 0x8dc1ce8bcf14c6 0x14b4107c1e903da 0x92a20bc19d00fe) (w 0xcc1c382090ffe 0xab426e89f3052e 0x6fc5e782b514c6 0x92e296819d103e))))) (q (q (q (q (w 0x108603680e91205 0x232a226c5310bcd 0x145601284e7880a 0x179a299c40f09b5) (w 0x16ae29a859b88ea 0x16f615885bf0dd1 0x304c39984210fc9 0x118437a88f31856)) (q (w 0x108623986e90b9a 0x16f405e80d901c2 0x17165888a0e8b7b 0x922e3cb1109a5) (w 0xbe43c145d38dd2 0x231c0ef810b02d6 0x1f14239844d0bce 0x2afc4338c2b10fa))) (q (q (w 0xc8418a80250b9a 0x1f822ecc5151272 0x77c085815b021a 0x11cc22685e7115a) (w 0x22cc3e083331166 0x8a42ec886310f2 0xbd418a8321073a 0x2afc2e985cb1272)) (q (w 0x9428a85bd02f6 0x2f406c8420821b 0x942de819b021a 0x1ba42e688b4821b) (w 0x83a086c025021a 0x2e3a0efc19d12e2 0x77c039806d071a 0x434295819d09e6)))) (q (q (q (w 0x942d58515004a 0x83e11e84ee821b 0x1e0a210c6b116e9 0x4e40b780f100c2) (w 0x155640887a30aaa 0xaea2dec03d017d 0x15d452945d38d56 0x3d4088861100b6)) (q (w 0x1bd433288f30e06 0x317438445d98dfa 0x182620288668bd7 0x21f418a81610229) (w 0x304c3f28b7f0c1b 0x32423186f511e6 0x1014615848b0f8a 0x171419087c48c2b))) (q (q (w 0x1762316c0bd0192 0x2aa415d82bf0b66 0x176637e86b10666 0x6fc60987e50c1a) (w 0x21f2306c6f511e6 0x2334266855516fe 0x118c37e86650c1a 0x185456e88c70c5a)) (q (w 0x2afc20283930f46 0x94304810d004a 0x1014453410d8a2a 0x436012810d0a2b) (w 0x9408684051169 0x136c019840e821b 0x16fc158803389ba 0x6744b6840f8b76)))))) (q (q (q (q (q (w 0x9408685558a56 0x18364f880f2821b 0x9601280210219 0x822086c07104cd) (w 0xabc15a8295032e 0x1856073874684cf 0x18b624184890029 0x2142325c96308b9)) (q (w 0x199e42c8657880a 0x2392012c005004a 0x221433ac1570916 0x6fc33bc92f0586) (w 0x19fe01282cb000a 0x4422eec5dd01e9 0xafa340c9c7121a 0x122c00e4691807a))) (q (q (w 0x1a5e1c789f88d27 0x1a6608883ad11e9 0xc5c1f883ab0dc5 0x173442846b58d32) (w 0x65235dc46f0bbe 0x216c1298a01028e 0x211c0df892f0f2e 0x94002885905a2)) (q (w 0x28ac42840258cfe 0xafc23681a90752 0x1bf437a86b111e6 0x1b0e239844c8cff) (w 0x231a016c4430059 0x113c14e46cf8c52 0x1b6e0eb810302da 0x29ca18fc31f0779)))) (q (q (q (w 0xef62c987ed0936 0x1447285938726 0x1cc036838c8dbb 0x13cc29381df0582) (w 0x2d9c464406d833a 0x1ce45e8a750922 0x239c372c5f100da 0x239403688bd0dba)) (q (w 0x122c3e646dd800a 0x141c98b7f0ddb 0xac24383a48de3 0x67429381df02aa) (w 0x1b743d586f1117a 0x55600288e5115e 0x22f418f86d10b89 0x140eb806d071e))) (q (q (w 0x1447281550cea 0xc7e0048bc282ab 0x1a9c46485870a95 0x129c293c481090e) (w 0x4b6096839c8a97 0x29d436ec4910a4d 0x13cc0f046f1917a 0xd5c00286f1033a)) (q (w 0x128c40f812c83c3 0xab40cb856a825b 0x128c36b812d1262 0x105c24084870d4e) (w 0x207c0f088af014e 0x237c31488e706ae 0x55c00288e502aa 0x4b600288e50916))))) (q (q (q (q (w 0x120424385870d4d 0x5562e785f10c32 0x124424d88c911ce 0x3c432d88f308d6) (w 0x28e447340f180c2 0x1af40b3801d07d2 0xf720abc81f067a 0x18641a5804f085a)) (q (w 0x18743688a3f0d4e 0x120424384b5095a 0x28e447385f105b2 0x22bc12581571532) (w 0x5bc00e878701e2 0x1eac09c890f02ce 0x221419e86bd062a 0x207c01288e5025a))) (q (q (w 0x9a453540f1800a 0xe7c270412d8b06 0x19dc07841578aba 0x712078c005037e) (w 0x298c01941e1869e 0xb2c27342ad96d6 0x3c416586c28697 0x3c41658405118e)) (q (w 0x1f121eec0250c52 0x14541c987a316fe 0x22d4165848b080a 0xb2c01082cb080a) (w 0x14540ce82c08a2b 0x231c1658add0b76 0xb2c202862907ba 0xf7601280f10696)))) (q (q (q (w 0xb2c202897b1199 0x1e8c5bf84cc8a2b 0x7c445a46778726 0xb2c2aa41f1919a) (w 0x101433b81f08aab 0x101445382cb0a2a 0x3c4165802107ba 0xf760a28a0083e3)) (q (w 0x24fa1a5c34b01e1 0x11345018315096a 0x126c53a444d8596 0x19de25a85e28a2b) (w 0x21f418a81151532 0x11342aa82cb080a 0xb2c0f8834b0042 0x7c642d811581e2))) (q (q (w 0x6521a5c0050ccd 0x1e5c4e7819596fe 0x67c2f483a4889b 0x85c25f82c103b6) (w 0x164422684c110a2 0x6fc1a5892f0a62 0x14c435d800510b2 0x454002885903e2)) (q (w 0x211c1688656842f 0x1442c8217089b 0x6543cb4217822a 0x6fc4e7834b125e) (w 0x11bc5854195800a 0x21740ca85318a6a 0x215c00288590c52 0x2164168834a832b))))))) (q (q (q (q (q (q (w 0x6560ca8847000a 0xd2e24084870c99 0x12fc21586678b0e 0x217436bc8510d77) (w 0x1442c852b0c52 0xde42b482b68de3 0x5840d9870b8c02 0x654378844c8e1b)) (q (w 0x21640f8821710ae 0x960028025022a 0x11b424b803b18a9 0x197438080f508d6) (w 0xbc19a82aa8077 0x191c15383530322 0x2a6c36087670dfa 0x14472411588c6))) (q (q (w 0x197402a80f4832b 0x1561c984e9022a 0x138208ac2d50f59 0x7c6296819f0746) (w 0x23c210bc96908c1 0x16ec26e42ab82ea 0xaf420c85bc86a7 0x229a226c46d08d6)) (q (w 0x27f2274c51f0a6a 0xe61d686990072 0x75a2dec1a90579 0xa762278103053a) (w 0x22bc3d589090db5 0x1bf409481c88db7 0x3342308a351402 0x1b0e16a86c28393)))) (q (q (q (w 0x3ca378c0cd0555 0xe4c23247118282 0x1ca60f186448e37 0xd64394472b8666) (w 0x1cbe3788a01019a 0x179c399c51f1195 0x6543d682d508e6 0x11942d980548e6b)) (q (w 0x1cbc4384055819a 0x9439a80cd110e 0x16ae16a85aa8e5f 0x7920d8c1670361) (w 0x2a39ac17b02fa 0x4e41bc400b8b9a 0x2e1239dc2f50652 0x65439787ad0e66))) (q (q (w 0x2f3439d88f08e67 0x199432388710c8a 0x1cee16886fd0d62 0xa240c1817513c9) (w 0x14ac2f0887106a6 0x1cec231838f0c42 0x65439782d10042 0x6560128733019a)) (q (w 0xaf411882130d71 0x19ac0a683688e5f 0x294c31782510aea 0x1cf44db8aa90222) (w 0xbf436386b111e6 0x64437e86f50df2 0xe4c4b0846308ca 0x53632183330512))))) (q (q (q (q (w 0x6461d4838f1225 0x11b2128c52d14c9 0x1abc383811107b2 0x125c19982890576) (w 0x94062891f0926 0xa242e9891f08c2 0x44a1ecc333004a 0x2ddc23544658666)) (q (w 0x174e14081928a5b 0x177632e87010bb9 0x94317c0d10dd9 0x2da2335c005032a) (w 0x122c3e6873382ea 0x94335886f0512 0x50a335c005032a 0x28cc3f641438902))) (q (q (w 0x1d8c0b6822f0d6e 0x1eac40f81bf110a 0x2c7424086a68e77 0x1d264578909090e) (w 0x140ca866b0e75 0x1d563178a348ea7 0x143a98195004a 0x119631484648ea7)) (q (w 0x282a10fc32b043d 0x1d662e7858906a2 0x1d223adc3310e51 0x1cca3a4c7ab02b6) (w 0x122c3e6876781a2 0x1d5639d87548ed3 0x23c23b6c5691261 0x14b41ac87090c8e)))) (q (q (q (w 0xa240668a5908d6 0x2da43518bcc86b3 0x1da23c8c289028e 0xca44dd47698512) (w 0x191447882790f3b 0x51435886470f0e 0x280423087cd0dfa 0x9e606681610916)) (q (w 0x21bc13c81c90fd9 0x943a9819504f3 0x1d4e002866b110a 0x1c4a3d3cb3b0d55) (w 0xf023d8c0e701d2 0x21b23f3c183071e 0x3042361c7990d86 0x11cc25c47e985aa))) (q (q (w 0x200e16a86088fff 0x9414d80530ea6 0x95a1eccabf07b2 0x6541ec8b710b56) (w 0x9406880cd0ea6 0xa24199852c87b3 0x3343a986c30b57 0x14a402c3d9004a)) (q (w 0x1d4c14d84651006 0x14e40283d9004a 0x921ecc5cd0f45 0x1b0c402c0530e56) (w 0x51c36446c38ea6 0x18dc32e80f3100f 0x1cac3618053032a 0x1aca361c053004a)))))) (q (q (q (q (q (w 0x1c0423546b38c7a 0x17345118862901f 0x200c3cc481d90ce 0x15417e86c89007) (w 0x1b0c40186290726 0x2afc01281950ea6 0x2b7c056877880ab 0x116c21980610272)) (q (w 0x3cc0ec81d5036a 0xea451584eb01ea 0x11b425f851f0b9a 0x1bf437a866511e6) (w 0x11843a984050b22 0x180c433805510ca 0x1d4c02986c31006 0x156274881c80a7))) (q (q (w 0x14e40280530ea6 0x172c0ecc2d50dd1 0x1204243832c88b7 0x21cc61488670b0e) (w 0x14c361c49109d3 0x13a2402c1950ea6 0x30fa23cc87308f2 0x201423c881d819a)) (q (w 0x6543a980251006 0x14c4431480380a6 0x7643d7453190e6 0x4c6240813083b3) (w 0x147c2ef88058956 0x30ac0ec845b0f46 0xb5429a879e83b3 0x20ee48485e30bbe)))) (q (q (q (w 0x14c3a981d90329 0x21863c88afa9097 0x2a74446c3290e51 0xd6424888610b96) (w 0x14c401884b019a 0x14e3a98195004a 0x6560bd82c11035 0x1e8a1acc2b706f1)) (q (w 0x17440df8763080a 0x1f1424d8b389007 0x5b4117848b0fca 0x9443e8811045f) (w 0x17440df8763080a 0x116c466484b9006 0x1d8c20288031096 0xde222dc1bf0ba2))) (q (q (w 0x2c60b0837f0162 0xbd405881c90fc9 0x116c43e88110de2 0x18263048405004a) (w 0x280455881391639 0x126c3ee84870902 0x200e066846f0cbe 0xcec19f8623035d)) (q (w 0x191c32282bd13aa 0x290401c86fd0d62 0xa2406684c10726 0xe92311c8790de2) (w 0xf044d4800b000e 0xaf4005c1830352 0x5d40f184bf13aa 0x147c311887b1097))))) (q (q (q (q (w 0x116c066880310fa 0xb4442f8289037e 0x187228fc0250c12 0x172c32f8491111a) (w 0x217c28f88890be2 0x116c066860905a2 0x6244f64025804a 0x147e2e686e888b7)) (q (w 0x257a304c8370f2a 0xde2311c18b0726 0x118417a86fd0842 0xa240b681750542) (w 0x1e845a287a28843 0x182414486230842 0x1ba42e681ee8843 0x108412980d11007))) (q (q (w 0xf3422d44218536 0xf3637e86f50d62 0x1182210c0250841 0x22d40c5845b92ba) (w 0x229c4018acd01a2 0x18242f185cd0f46 0x200e14485d11212 0xa8c0c486b30799)) (q (w 0xa2437e86470542 0x942108802879b 0x147448485de8843 0x17342e8879f0d67) (w 0x108416988038f46 0x10841698422911b 0x2afc1e68460911f 0x6b41d689fc9123)))) (q (q (q (w 0xb9419f869a912b 0xaec04682a10602 0x1bd43588647016a 0xa242308a350dfa) (w 0x6a41d489fc816b 0x2242172c4ed09d6 0x2254245878d016a 0x223444782890c46)) (q (w 0x108416985d10ec6 0x147423a85de8603 0x144450d44218b9a 0x2236144862310f6) (w 0x21f421088790b9a 0x1e6c012882d0dde 0x144443243018602 0xe3c409488f90ce))) (q (q (w 0x22760318a669123 0x22ae28b85231169 0xb4c45cc51f10cd 0xc0442f83010f32) (w 0x23465b9825e8603 0x1e7c2e585d10d65 0x14440b446b38f46 0x97c54e87a30b96)) (q (w 0xa2431187a116e6 0x1acc2e587930f32 0x943ca87af0846 0x30ac1eb41698602) (w 0x25942da86228847 0x5a246ac18b0d67 0x21f20b4c3010846 0x10bc54e44238842)))))))) (q (q (q (q (q (q (w 0x217a30dc5f10c36 0x21e443e85cb111a 0x20b444486ef0846 0x9418081690f36) (w 0xc0618a885082d3 0x1734211ca9310a1 0x11d429485e68ddf 0x17161c985c4911b)) (q (w 0x1e8a47ac4b507b5 0x178c2f088f50a22 0x1e5c1ec82c70f26 0x17d414a84d687b3) (w 0x135e57e89dd0412 0x108c42884731449 0xc041eb85cd05a6 0x941ec83d70b9a))) (q (q (w 0xb34374430182d2 0x1e6c4238a1107b3 0x17ba0b4c1690602 0x9d61bd83ef04ea) (w 0x218a180c2b706f5 0xfbe43289d111aa 0x2d0c26d84870069 0x108e25f80358ab6)) (q (w 0x25a401d839708c5 0xee4ea86a512b2 0xea2f7c0cd0e51 0xa24066818b0c46) (w 0x196c34d808c8077 0x1944ea80f5030a 0xec45281e302ea 0xa242f7833b067e)))) (q (q (q (w 0x3341f78493019a 0x63c0fe43ef957e 0x275419d833f035e 0x1ac43238645057a) (w 0xe4c23180390dfa 0x3d201cc289019a 0x1c244ea86650382 0xa24235817507c6)) (q (w 0x17ac235418f819a 0xea40d48a2a835f 0xf8e23783ee83fb 0x1a6c07a808d0cb5) (w 0xaf44ea81850382 0x78c0ba833b067e 0x23606682890bde 0x3342f5c64101e9))) (q (q (w 0x23443180650c47 0x197c1f184c108de 0xfbc32f43e38bbe 0xf8e1f1851d0a22) (w 0x174a1f7c51d1445 0x16c19d833f0426 0x5d4311864513aa 0x20cc378803903c6)) (q (w 0x3341f1882b07de 0x62c1c986b28073 0x1476046818e87c7 0x12e458e84810671) (w 0x81c3ed84870673 0x174c01d808c8ba7 0x197c248849b0926 0x229a046cabf08de))))) (q (q (q (q (w 0x147443345d387c6 0xe4066808d0ba6 0x174e2408456811b 0xe601c808d106d) (w 0x1522046c49b035d 0xb1c42845498702 0xe41f7846f0bc6 0x1906163867a8c47)) (q (w 0x32405e849d0cf5 0x178a24ec641096a 0x292224ec49d0c82 0x1304426806513ee) (w 0x2bf447a85e28c83 0x190434dc2c7062a 0x156415f46b38982 0x90c0d48049008a))) (q (q (w 0x23cc23683a91456 0x124432d816111ee 0x2340d780f50fb2 0x213c0328511097e) (w 0x23d22acc845109a 0x2bf45da85e30a22 0x1acc2ac82c7062a 0x19dc3d9449d893a)) (q (w 0x2144163831515fa 0x9ac26b4559817a 0x5be18a816f1102 0x22041bc834909ad) (w 0x2343f2831502c2 0x178c47a816f0efe 0xb1c18a8afd176a 0x188c24e855910a2)))) (q (q (q (w 0x20da0b7c03901de 0x2ed42f188f50a22 0x5bc41487f5058e 0xe60b480250072) (w 0x197c01dc4930075 0x5be55f88670a3a 0x126c135c13b14b1 0xe42e6816e89af)) (q (w 0x1734012883702d2 0xc54549416f8072 0x4e425c4559858e 0x28d4500843f0922) (w 0x11bc245834b1392 0x19de58e834a8c47 0x1ece2e6855910a1 0x220624d83410a59))) (q (q (w 0x188e56682c70c45 0x2f4385808d0fc9 0x2e040328a25096a 0x204445382c7062a) (w 0x16e43d9862310a2 0x5a401285cd0b7e 0x1f5a046c16f0072 0x1edc05e870b09ae)) (q (w 0x2e042ac8a25096a 0x1fd416383150916 0x16fc0b7808d1052 0x5a401280390b72) (w 0x191c38f86fe8073 0xcb2046c6fd0df2 0x1566583816f88fa 0xf8c45983ef1199)))))) (q (q (q (w 0x197c2488a9d1182 0xea42e14623819a 0x233435c8a2b0252 0x2a740c281a90356) (w 0x78c24889d5057a 0x188c378818f02ea 0xe414485ef0652 0x21920c2c169019a)) (q (w 0x24c42a78461011a 0x62c412408d819a 0x23417a80cd10ca 0x1444466408d90e6) (w 0x120430d832c831f 0x188e58387fd04be 0x3034248826b0fb5 0x17c41b68aa3153a))) (q (q (w 0x9ac44785e084d7 0x13044398b730c46 0x5a40668185011a 0xfbc428408d8072) (w 0x213c24589c90d66 0x63c5da41858d36 0x1244616418f90ba 0x1f643dc8a9d0276)) (q (w 0x1fe4606848b04be 0x12d4181436d8be2 0xb1c18a8afd144a 0x6140c78b7306da) (w 0x23401c8169004a 0x11b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,991336),(4,10604437637),(5,42041886261163275890644362772233904165),(6,119860593524869),(7,51082650226228507739095061),(8,119860593524871),(10,119860593524883),(11,981897982155915292),(13,72844901930781155439952032),(14,1116978479696379925),(15,7121298997548305088669),(16,136902688047273),(18,9335173990520095309888),(19,41210145089279370631868909523637010552),(20,68915560935102388437680265),(22,76473450353617862166651042),(23,51177427936563469212387987540404125700),(24,1040433780048076967),(25,8560320698774136848533),(26,626472924403049035415598940360),(27,1080962876816883733),(28,76473745438438556842131520),(29,2576128493480972768370786537119769),(33,113263121064073),(35,628940642682630719701058314375),(40,112163609419913),(41,92915846938689),(42,136900539646006),(51,1144053405653647381),(52,1148550411634647206),(53,74960817064829909455634552),(54,76473450452694305189732505),(55,1085494517279432839),(57,77078245489494678704160841),(58,98966516727829),(60,337596998484531842653266002896216002830456),(62,1040457421158785193),(65,17614197995915266153719024705901805612),(69,106113676853272),(70,626472924587340767039360335913),(74,7416352313939464470676),(78,122406174453919455710953476),(79,5516966455386337729319392757530632),(80,475424592351793369685568987157),(81,1085493417432424617),(82,138553096519884),(83,614073876751733439733328445512),(85,515044718053547161499015979150),(88,7121289990348245057695),(89,69288585408775268712773307288669798406),(90,2576128493177265515386739131318291),(91,7969822190145161552008),(93,29233467235619820632305282683280144284232951414790),(95,23576710133423741717233668),(99,122105418945716624359235621),(106,69823915520285844989608071),(109,56826191963905616159858828),(117,7416419872881677353108),(118,815249949449183366),(120,9150400305008338599988),(128,67101913924231918769062030),(129,1085478024403820697),(134,8523301086745326813319),(135,136905372786872),(136,22951829511),(137,576530577600528439),(138,1135044007711547416),(140,2878016373705731522564),(142,792301272474824569175759085589),(143,792320313167227023218662678549),(144,1026919681288339477),(145,9150589483137300160632),(150,9408924971009639309481),(151,14905446628856040955950),(152,9408979015306088480792),(153,35736074264596),(159,1261024939771830280),(161,139104865599608),(166,11693429349792241901112484735862375816036490608660),(167,1144053402029170709),(168,138550545940501),(170,9408979024652541870200),(171,8892375604549394178212),(174,5132046386947922168615372374401169),(177,3456759802112509794809503356645026060241616900),(180,9335173955885344489496),(183,122609372594230),(184,477901681466841690215594320025),(185,8560329707622390735017),(186,2531348),(187,1148554810352263394),(188,12618617900291629547656),(194,5132066198220787227519950688428057),(198,13134550210374361489413),(200,109414628179988),(201,10773348923201055662084),(202,9335083949867857633392),(210,76473302878739515617616004),(211,1026915284316102788),(215,51678724390920),(216,9408708773486366310557),(217,76471679385119243172593823),(221,95668787273862),(222,126455515504774),(226,1085469776657326242),(228,30240126787609),(229,911162558709718157057434591273),(235,1085478024269602969),(236,1139547606264823832),(238,11400664334043095466032),(239,76473118411300978417803400),(240,77077913191360984840945823),(241,2547732),(247,16980426780),(248,1062975419631083653),(249,115457138711704186097508407),(250,112163609419925),(253,56494765949350591555292981641659719686),(254,1121523316176773159),(255,38387564205343481669427208),(257,124833028428547197332021267),(258,8412562077158187901096),(259,106113677049886),(260,102266259734690),(262,76473302878760408888573976),(263,8560329690578685386918),(264,1004414879170551860),(266,1085497268072390852),(267,3514388),(268,1148557008704356527),(271,14905446628856175190060),(272,1067459227310989472),(274,684616416888258584),(277,76774980589017699371778078),(278,207261633257479),(279,5132019140479403851607498703233077),(281,76471679362592998228746393),(289,74357498236005667501834374),(293,5132063717201777776708053196152952),(294,8191165085933495549982),(295,89618654298212),(296,9408879935013365555335),(297,139100301754389),(298,139103522553884),(299,139101643276316),(303,1148524020670759074),(305,626473226634503924777362038946),(307,56826302738953897734586516),(309,42374274424398754294332070790330261524),(312,2793566),(314,5132043909858622616824215166517393),(316,76473708544973500106317849),(320,1319612968828518444),(321,96718751587136349269319728),(325,8590925918),(326,126034354072493372836585513),(328,8560226109437932273733),(329,1080934837189615644),(334,8892303531559777206425),(338,15975623494759893843988),(341,270246217768968212),(342,4706086065038592513243473882980516),(347,869299742987010207),(352,9335137994716478775460),(364,77078355922229802220986516),(366,77078356138414129206861986),(369,1139514621251829917),(370,74357719601440902301016114),(371,10773348932546904498180),(372,851279847053607069),(373,76171182117838041390874820),(379,85772107956245),(380,1427420574925851351199705387407558250229637137),(384,58337607564905675761123487),(385,631425893043112647148128452768),(387,1144000077460652053),(389,76171219038349435975893196),(395,1842008533156143110),(398,846821111985211681396432756872),(399,7969880750134792495237),(401,72844901921771755551326367),(402,1531279403542552601),(403,5111763976437244051550882002862228),(406,119860593524790),(412,626464763231303315696320241718),(414,76471679362599595768299673),(417,105015844151461),(418,7121289990347775271057),(419,7121271971551890391199),(421,139102046814260),(422,15091134545641507037205),(425,1112516666678870180),(426,170435509993527),(428,58337607600934472780087455),(430,1139516821281816738),(438,631425893670301943454625071129),(439,1085498367919587473),(442,567037293636411775320296013960),(450,138553096544457),(451,887298196832829572),(452,896305396087570564),(453,14631461010),(454,124804368744580),(462,1139514621721690274),(466,112163609419908),(467,125358017388676),(471,1468216364308684806),(474,113263121064070),(475,126457260597382),(476,596745436395566761936331997343),(478,344406966280375388541633739031722572161092),(480,1040457421158686884),(486,464166252124776175647764857670213266718726),(487,99135754491495030840434713),(489,77078097798411661318832287),(490,3088452),(491,136905708019865),(492,136905707921561),(493,626466575771392427262316134560),(494,15944596488209),(497,3837377671029682675732),(499,76473450448200050605760644),(500,77078356138407532338520233),(501,711654513232298005),(502,6936804533563976687785),(503,136905708331209),(504,15053020595190753755202),(506,571997214891462477152714293383),(508,792320315233275877970602598421),(509,140202699489415),(510,119860593524899),(512,72543592876115632736821360),(514,136904701313193),(515,76473782548131927001776290),(516,70126110225834137407783044),(517,9335097462319832473769),(519,74659729681887830950191268),(523,626466878297995236099029745817),(525,1860056472676327497),(526,1085498365570318505),(527,1085473625552068770),(528,136904701452441),(529,76473745654669071706005704),(531,140201759989950),(533,9408961004756541432034),(550,846844681278848656221547937796),(553,9150670547930928717944),(555,981897982156013608),(557,29140413874196),(562,572019281391788087),(564,423376851571220518),(572,1139547603378552862),(573,9999482905),(590,344407132535403281781352184312198366306329),(599,9335137994715271078064),(600,1139530566317965352),(606,8191142590481790394522),(611,140204645802014),(612,1324092927747874822),(614,1884188),(615,1603340298196131908),(616,11438305414229623201798),(619,571974197052645396),(625,1121531562716209305),(627,138555176714409),(628,1139547609821593654),(631,1071984270166769830),(633,1031423831812808851),(634,9408924972108614082722),(650,69825766957087),(654,38387305932898305585782809),(655,136904701313177),(659,1148557009845207160),(662,51681207705650),(664,1121489224404107318),(665,70126147164357731277897860),(667,4645149699708662868695064706801812),(670,1387199398966370324),(672,74357830281905344559308966),(675,626466575771410443310965522592),(676,32039854985041848588976134),(677,1148557009844691064),(678,37385073229832),(681,2292182188181463838263381710028846),(682,1121522214719889577),(683,1639371844329504812),(684,9408979010906968522806),(690,72846562326915467196104877),(693,1080994217999302828),(694,1135039063399170220),(695,1135037413527748780),(699,1648379043718479918),(700,6896281735733605406964057800613894),(709,139098421903381),(710,869296994543542434),(711,1144045712428351662),(713,344406966280375388541633739031722572161097),(715,55616823422429918816436278),(717,1121523864054464665),(721,89464348029149190027550728),(724,693319268340639316834523488276),(725,572008834085085237),(731,235303676428338),(734,170435509936178),(737,38485054660628),(738,626454486181141358698677706825),(739,468429893160960036),(745,1139523969113980968),(746,4219246329085289787507094672441476),(748,464166418704238438995981536182251573944340),(749,981897982156251301),(750,228700096462855),(754,1121523865061097526),(756,1139543212446818480),(757,1677885448),(759,34088551882777),(772,1121497473559625752),(773,71939646596761015184359593),(774,38688024583647283156033556),(778,54407528636407517608443956),(781,1148557009710866622),(783,140203706269886),(784,138553767559237),(790,13825712275),(791,1139547053220077589),(792,1396185707164516383),(793,1769950938648330244),(794,1787965337157812228),(795,3416084),(796,1751958533056086060),(797,1823994134176776196),(798,1842008532686258180),(799,3416132),(800,60452932263490146592301076),(801,70377267453983),(802,170428463505461),(803,3547445),(804,3383390),(805,486445941139456068),(806,981897982156111924),(807,17614319630945720442027993338986151940),(809,126458468614348),(810,106113676853276),(811,1121497474365988916),(812,1148557008100245616),(815,6308667417),(817,3514649),(818,3547417),(819,9408979019704739201076),(820,3547423),(821,1116985623434821697),(822,8892371085556134215816),(823,8590925844),(825,3219749),(826,136349643374657),(827,76472527989387629713154100),(828,4706024168036775800163521241841817),(829,139100300714005),(830,3186983),(831,103070113632119119375949876),(832,6778593287),(834,3350823),(837,3481897),(838,9335097462319832539309),(839,3547433),(840,1396154921308839943),(841,1139547055368110101),(842,1783483730447679532),(843,108304043024404),(844,468414497984413703),(846,1144053403774599189),(847,139099495530524),(849,2531609),(851,1117012568181407864),(852,2548009),(856,3547447),(858,17614380537601094445171577320827428872),(859,77078355922229801415622816),(861,631425893781158076323722592308),(862,76471679362599595768299680),(865,1139547603378888758),(867,3547457),(868,16978984988),(869,77078355922229801415622809),(870,1139503068258566165),(871,1080990363064197185),(872,15302434965),(874,9408699767386824523935),(875,77078356174457772854116404),(876,3318087),(877,74962293016038181704368152),(878,1148557009844371551),(880,3023177),(881,468414498119122952),(882,42374274429365021376823570035423248457),(884,136905707946137),(885,229256362475570),(886,139104864895004),(887,626472924624391926259083706420),(888,32989040255001),(889,1026940575633997924),(891,2793793),(893,486445941139251236),(897,3383679),(898,1144046262788087982),(899,3514711),(902,626473226191606415075845619871),(903,900800198816596040),(904,1261043631872221204),(905,864771401797632064),(906,138548264091780),(907,1144034165945630846),(908,1080944183911415920),(909,3726571098651033485332),(910,3416421),(911,3481957),(912,1085489570483740817),(916,34088551882772),(917,571992890495377428),(919,51510140682738183651674896389533638686),(920,32039854985043498058178566),(921,292763116192899092),(922,1044936280432255139),(925,76473708436860169336913944),(926,3481969),(927,1121523316177961144),(929,227057339220018),(930,981897982155882520),(931,810728206269186100),(932,9335169481423849062424),(935,4722911454162711871520),(936,124524082295756912652320816),(937,136350784110696),(938,76473708436860167256449048),(940,1148557008703971487),(941,292764215905869844),(942,1085493417767805061),(943,1134992872366907445),(944,1026930674324283433),(945,833231906056503320),(946,1396151622304153631),(947,35737685082141),(948,9335169459979681194037),(950,1148557008569860269),(952,8892371076208741654664),(953,238048428613682),(958,1085498367651127501),(959,900803498021822473),(962,1148557009375518879),(965,9371815281487770419216),(968,292764215905853465),(974,869291495843684413),(979,20871684169),(984,7084265880767993774144),(991,17613609726801645310645872814238875652),(996,9408843893572164059160),(1001,12101519019901194674201),(1007,711649014467035166),(1011,1040457419345928229),(1012,136904768299161),(1017,32946918338680239438708780),(1019,70124818809619494066225312),(1021,1035953266741813289),(1023,1121518366965891225),(1025,136899398795288),(1026,9408979015305752936472),(1027,1139446443476787225),(1029,1035937876733272169),(1031,3407966),(1033,468418346611146760),(1035,108310486261780),(1036,468429891953041416),(1038,423374102657753113),(1040,1535760461839237140),(1048,9408924974860010840240),(1053,9187586527132476047384),(1061,2821383227403874763531872251609477731104006164),(1066,12618906069084391374855),(1072,76776124165519540494966809),(1077,32039854962522750940889106),(1083,1144039663100477509),(1088,69822679760927),(1093,1396151622304178207),(1094,1121522214787023001),(1096,887266306565939208),(1097,1697987916973531302),(1098,328793012723589127),(1100,8855464075059792781364),(1102,99136086640974748669255697),(1104,9372026978707803414633),(1105,1080989263015518262),(1109,136905372803172),(1116,136901546942518),(1122,27716837426),(1128,9408979014204631015586),(1132,1139516820744962201),(1134,123315119627687931564097602),(1141,9371972920119112179817),(1142,69823140833611887920095368),(1143,11363649245956354228265),(1144,1387141674270367769),(1145,3383639),(1147,3383607),(1148,279253417023766553),(1150,1071984270166614182),(1151,2302046),(1152,138549270151198),(1154,833250047998459944),(1155,119307280253000),(1156,119305065267224),(1159,1116981226327506974),(1161,51681744683028),(1162,833265447134494760),(1164,65288783350142316036227102),(1165,9335178530949804883988),(1166,2287643992259098345492),(1167,3416405),(1168,833250047998476328),(1169,833201119059836952),(1170,136904701575352),(1171,833265441161150488),(1172,977386682523910208),(1173,1144033612632408136),(1174,977367990826237982),(1176,140204713017532),(1178,115457138711704185023766583),(1179,136905372541112),(1180,1112492474403037332),(1182,6826006960130593456158),(1183,8892199941622327484576),(1185,1387138925356941332),(1189,9408924974860010389679),(1190,8412616104406569263134),(1191,4722911448664683872276),(1192,1080989268317249641),(1193,1026930674324283446),(1195,8523301086745796616327),(1196,3416373),(1197,2793781),(1199,306273915075067924),(1202,3837377684774584614932),(1203,8855464059666629992472),(1205,140204444549304),(1206,1121531562716209321),(1207,810736453880905780),(1208,1044936279962443912),(1209,1144052852475240513),(1210,1135039055613730917),(1211,3088404),(1212,70376864907284),(1213,140204444156057),(1214,1148536666195222681),(1215,8560158544446727987336),(1216,8892402627796627202245),(1219,9335137996364538290345),(1220,169878707691573),(1221,279253417023799316),(1222,9334921797191997825177),(1223,65289410566464070132859025),(1224,1121498015665127448),(1225,11437553318590417354790),(1226,71335183677961894102401192),(1227,1148557009711120606),(1229,1148557009174192318),(1231,623994324093810174514053849224),(1233,1144046255405473857),(1234,139101106339868),(1235,9335097462319832735940),(1236,9335097462319832735908),(1237,1396149973036736550),(1238,628940642424295230179183345806),(1239,1531353631249178850),(1240,1148557009375518910),(1242,89464680070542517336350758),(1243,11437553318590417379366),(1246,1085498367650955437),(1248,101716705206406),(1249,1148555905367113890),(1251,22817841225),(1252,98966515687445),(1253,869298093920936096),(1254,8892362078356879474841),(1258,1387138925356941337),(1259,1044961022798503973),(1260,1080989261941514281),(1261,869298644079460514),(1262,1139511872942645421),(1263,15200626079025269907526),(1264,900805692213108757),(1265,828761849185280148),(1267,4685720721840870236185),(1268,3481929),(1269,3837251568591855321096),(1271,846776246755033139),(1274,1135012667871715449),(1276,37385543032852),(1277,257506036793989633953746812936),(1279,279796513545776008663348224020),(1280,2147688468),(1282,9224480046622621188243),(1283,2785477),(1284,1396151622304055327),(1290,7416419872882147139732),(1292,89464679944432381115809817),(1295,136904768807128),(1296,2398346975800010727444),(1297,136905708339401),(1298,76473745600617077198487733),(1300,1135039062794510441),(1301,1121523316177813670),(1302,1148550411634647238),(1303,186923755315220),(1306,770068),(1308,8523079700),(1309,1148555360443285663),(1310,13355712633),(1311,17593863929864),(1312,12544812900801583775764),(1313,1080990362527146085),(1316,12544812889798481444884),(1317,1085489570484183200),(1320,9076843046387409543207),(1324,51679194193940),(1325,1139548160853319868),(1326,3911160158018880258092),(1327,9076843046387410083975),(1328,76471679362599595298521236),(1332,1085498367650898096),(1333,1085498367449571504),(1334,9408911461862038323366),(1335,99135754491495030840434705),(1336,1080989263015518249),(1338,6778765385),(1339,1085498367650947248),(1340,8560329680133324923046),(1342,8412616116501197168692),(1345,4722911454162846089248),(1346,77078097884006443725979810),(1347,11438129878859730870327),(1348,1135039056150732865),(1349,1080973869852729385),(1351,1144052859924390009),(1352,1135032463845695593),(1353,76473671809121789301661864),(1357,27984953364),(1358,1148557009710989502),(1359,111229994015636605253779504),(1363,1148557008704356542),(1364,170428463505427),(1365,1117018059497611305),(1368,981897982156210240),(1369,139103523422308),(1370,1396146124410396679),(1371,1148524020469465247),(1372,869298093987987519),(1373,103367068692158524131131410),(1375,67),(1378,139104327958556),(1380,1139542110049312935),(1382,136904567234744),(1383,106115557138460),(1385,170430946590775),(1387,9408924972660920287408),(1388,1139543212245352635),(1391,1144046262788169902),(1393,11437229051169969840137),(1396,1148557009711145167),(1398,846777897162530837),(1400,8892199942722308792465),(1402,9408979023553701380196),(1406,103366442524835),(1409,1080983771162443888),(1410,38690311993429820636045360),(1411,140204712763580),(1413,140204444549336),(1414,1126035161941237938),(1415,74961444515344891086233720),(1417,574473697957081921931403395206),(1419,314468810017930061361778638892),(1421,999917878425231520),(1422,972891332455694495),(1426,8892375604549595537584),(1427,8855464068462723014696),(1432,16979419164),(1433,8892375604550803300525),(1434,8855193826645483528232),(1435,136904768807096),(1437,27985223753),(1439,1062977070912282788),(1440,1121531563320582328),(1441,1121526065091354820),(1442,136904701681848),(1443,1085497268139270320),(1444,3984965149814424109076),(1446,1085489569477165209),(1447,9371702663459204046949),(1448,8590925894),(1450,38485054693401),(1453,27649900665),(1455,88520953937948),(1457,9408884439714182586569),(1458,8449455562006065258644),(1459,1148555360108077278),(1460,1387144422915194909),(1461,8449478083853298245780),(1465,1148557008569901229),(1468,292764215905869849),(1470,1148557009911931039),(1471,37387757658137),(1473,136904701575369),(1474,136904768495769),(1475,136905372786904),(1476,136904701681880),(1477,9335137996365948010660),(1478,70126147164359930502480004),(1480,71335183677961894706487477),(1481,70124818773587398310961287),(1482,115457138711703636341669943),(1485,1878068121399910453),(1486,1387141674270367764),(1489,8892393620597372231855),(1491,170427993604115),(1496,1396185707835744309),(1498,1121531562716307637),(1500,9408924972659309617328),(1501,1062977070777794597),(1509,7416419872882147139734),(1510,153935184920601),(1511,8449455565305607004329),(1514,9408911461862038323398),(1515,812120100536059364814025449509),(1516,9408924972660920205478),(1518,13423386756),(1519,1062977070778040520),(1520,9335137996365948010696),(1522,887308094182588581),(1523,584377824689863841435209760933),(1524,71335183677961894706446504),(1526,76473450466230945816576181),(1527,1842008535035191302),(1530,1080990362527146057),(1532,1148555359436914878),(1533,1031430430090764457),(1536,2547806),(1537,51681207705653),(1538,69827109068831),(1539,1220702),(1541,13134550210374361751588),(1542,1148555360443310239),(1545,22952271903),(1546,8892123361184792559752),(1550,1261043631872221192),(1555,1148557009912447198),(1557,16712130686),(1559,9335137999664684048585),(1561,9335137996365947805872),(1562,11363649242107862130708),(1563,9408843900169233825816),(1565,65289410719601851297374341),(1566,188025011822665),(1567,423374101181308948),(1569,1135012667871666289),(1578,262470492037476336092599304198),(1581,153935184863240),(1583,2801887)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x63e14481e30579 0x23601c8c2b0119 0x1edc064813b1401 0x172c60687d70916) (w 0x23409dc8430be2 0xe60b480250072 0x19425c846f10f1 0x19943bd80f5088a)) (q (w 0x2ac437e8139028a 0x269424084611402 0x14a4511408d890e 0xe743b683d2896b) (w 0x28d21a8ca9d06a2 0x324416808d0922 0x940b4848b0f7a 0x3340c740258072))) (q (q (w 0x2361c98b488073 0x2b8c4ea4169916e 0x196c35086ab01ea 0x21a414488c50dd6) (w 0x150c2a282d11072 0x1444461418f819a 0x22a4311c08d116e 0x63c2f185e108de)) (q (w 0x1e9406685430a7e 0x324598469b87ae 0x178c23788a90c46 0x150c29f82c7176a) (w 0x214a1ebc3d70f4a 0x9443f83d70d36 0xd660b0835887af 0x941eb85cd1185)))) (q (q (q (w 0xf5e2be84ee804b 0x118a311c56304bd 0x191c48f89d50996 0x33423587090e02) (w 0x1e8421187a88d37 0x1e8c1dd85030a12 0x13dc2e889090ec6 0xee01d869a8847)) (q (w 0xec359c46f10c5 0x11b235ccabf0a06 0x199447980f50786 0x118c37fc6fd0dea) (w 0x11bc419870b8726 0x127235cc0cd0d72 0x1276414885108de 0x218c284803510d9))) (q (q (w 0x219c432846f097e 0x1db635c84f70a3a 0x136c11e855b0e09 0x60c0b0837b1456) (w 0x27543eb83290352 0x126c17a8645057a 0x12fc0f1817505ca 0x20d4144865f0de2)) (q (w 0x1ae43b688371056 0x177c211849d019a 0x178416982d1176a 0xb96301802509ee) (w 0x71c4ea86a301e9 0x61406680390316 0xb442ef85030d66 0x130401284f70bc2))))) (q (q (q (q (w 0x5d40e189d4830b 0x156201cc0cd0072 0x21cc274826b0946 0xb9409d80cd0072) (w 0x177c16882d30846 0x71e01284f70bc2 0x21744278b7306d9 0x108c09d8185038e)) (q (w 0xb4c1688bb50bbe 0xb9401284f70bc2 0x33437f8a408277 0x140c416896d108e) (w 0x61643c84f70982 0x13dc28480351105 0x212a01ac4bf10f2 0x217c0e3c289019a))) (q (q (w 0xd4416896d108e 0x11cc3cd818510f6 0x9427b85df08de 0xd609d887d0276) (w 0x9427b8b850f45 0x20da09dc0350b9a 0xb1c16888510076 0x11bc38588a68077)) (q (w 0x1f14064803b0bce 0x13dc61588670916 0xd455f85cd004a 0x147441b403b8276) (w 0x61616382d110a2 0x15543f289e710a1 0x231c28488370e1a 0x61456688a717c2)))) (q (q (q (w 0x204445a848b0f8a 0x16e427b8c2b10ce 0x4ec01d85cd0b76 0x173443e8035004a) (w 0x2cdc4614035806a 0x214a01dc4f705a6 0x173459b8bb5031e 0x21fc01d87a51186)) (q (w 0x9601284f7006a 0x169201ac57d0b59 0x18bc22d403b8afa 0x62c09dc86f0512) (w 0x20fc3d582c510b2 0x61601280050ea6 0x24c4208847d0d4d 0x266c30d858906ba))) (q (q (w 0x207c5b9825f153a 0x156c2878bde831f 0x2d41e6426b897e 0xa2444a80d108c2) (w 0x2164437848b0f9a 0x5d415040b5858a 0x2d605a874885cb 0x63c47388810fda)) (q (w 0x232455f8185117a 0x21641448753107e 0x143d5886f058a 0x61405a436d804a) (w 0x1fb43a9883f157e 0xdb42e788e71102 0xb1442c82891192 0x9400287ab10de)))))) (q (q (q (q (q (w 0x62c002813a816b 0x13040b683db10b2 0x1d4c41f881f0f56 0x4ee05a8025000a) (w 0x22020c2c5cf031d 0x301c530418f8512 0x126c437818f10b2 0x239c40f87490fda)) (q (w 0xdb63d5816d030a 0x137c031843d1121 0xd142b4821b0f0e 0xd1640f837f06b2) (w 0xc6c3e680d105c9 0xa243f6834505ea 0x1d4c41f88bd031e 0x9ac46f886f000a))) (q (q (w 0x22f40c288e7097e 0xd161dd816d000a 0xd64211ca390fd9 0x236453089dd017a) (w 0xdb41a28859062a 0x22f40c288e702da 0x232440f87ab0276 0x2d605a8025000a)) (q (w 0x137209dc23709dd 0x21ba0d2c4d9034a 0xd163a487ed031e 0x10f641f836d1555) (w 0x2dc004848b01c9 0x285426fcbcb093b 0xd16012834489d3 0x15ec4d886230b4d)))) (q (q (q (w 0x1d8c36544f589ea 0x13d446f8aab107e 0x13dc1a288e7030a 0x232440f87ab016a) (w 0x9ac46f4345804a 0x1d8c2818509117a 0x140c45e45598776 0x15a61dd883f04d6)) (q (w 0x3443fb82a50e11 0x1f3417a835d08d6 0x1cec13d898d06fe 0x13dc43782890ad2) (w 0x1eac0b68559103e 0x1d5441f42a5804a 0x9415288df0a12 0x9446480b5068a))) (q (q (w 0x5b41b683da854b 0x1eac162881f0db6 0x237c19e843c868b 0x1eac162881f068a) (w 0xe8c0d184dc868b 0xf6e02484f086db 0x216446483450169 0x2f721a2c025054a)) (q (w 0x2fb446f41a38346 0x13dc2818509117a 0xcf441f443d8776 0x10f6162881f087a) (w 0x12fc5b5819d0065 0x142427d883f117a 0xd122acc3bb09ee 0x23241528859087a))))) (q (q (q (q (w 0xa9605a80250f56 0x169c2f9857d0bb5 0x2f9418c827714b6 0x156c26d84d9073e) (w 0x141c3d087a9097e 0xd1627b87950a02 0x15fc15b835d06f5 0x22c227841d130e)) (q (w 0x1e4c491818f0f1e 0x1e3a21ec27b037e 0xc643cc82b7031e 0x15a63c9837f06fa) (w 0x22c311c18f0f31 0x10f613d843d0ad2 0xdec0ed8a070781 0xc6c03a82a083b7))) (q (q (w 0xadc04581db05ea 0x1d343c78647123e 0x175c144818f0eae 0x18940df87931246) (w 0x13e43d084bf0816 0xa6c1a2843d0f52 0xa9427b87a30f3e 0x188c3c7443d816a)) (q (w 0x188e3c980b10ad3 0x10f431181b30ad1 0x1e8c3cf83450f26 0x6ce05a82a50536) (w 0xd7423e820d1261 0x2a744cd861b0b12 0x13e43d08b7304be 0x1ebc2e784f50f52)))) (q (q (q (w 0x13dc3c987a30366 0x1a7a0d9c2a5016a 0x58a106c2550a02 0x6245d389ab067e) (w 0x58e14485010386 0x120422b8b1d1279 0xa84109816308e2 0x1bf435886471286)) (q (w 0x158410680d108c2 0x107c16f85f50c02 0x2d1a0b1c18f0512 0x1f8c150c2b70ac6) (w 0x1404150893c85bf 0x58c27b837b05be 0x11042d74163831e 0x17cc20f839f0bb6))) (q (q (w 0x2b64150c4db09b2 0x58c25f855b14b6 0x2c741fe416389ee 0x1f5423884870902) (w 0x2afc0c7808b02c6 0xcb42ad803a8117 0x113c243848110ca 0x13dc04589230a02)) (q (w 0x20cc13587608117 0x58c04581b282c7 0x29a2045c0b5054a 0x17fc5a342df89ee) (w 0x58c27b808b06e6 0x1f8a045c0b5054a 0xd161ac8865031e 0xd643eb818f1055))))))) (q (q (q (q (q (q (w 0x107c56c83450a02 0x5b41bf427784ee 0x14045c5880c868b 0x13dc0bd81810fea) (w 0x6cc13b834486e7 0x2d415283730116 0x107c2bf82de8117 0x22c184835d04ef)) (q (w 0xa9405a816306e6 0xb7e5388b268117 0x2c741fec4811605 0x63c23887eb090e) (w 0x2c742e9443d90da 0x24f4311c4870bff 0x141c490818f08e2 0x2a2c41946a3887a))) (q (q (w 0x1a8e0b686a28d67 0x20aa21ec16d0879 0x1ac41bc83290c8a 0x141c2eb875702da) (w 0x6cc351843d0c4a 0x2d4152808b0d66 0x1edc28387ca887b 0x21b414482e48d47)) (q (w 0x191c29e84dc85cb 0x25e435cc757071e 0x34417286250bae 0x10f417a831b0d46) (w 0x13dc04582df097e 0xd12045c2a5016a 0x285221ec2cf04f6 0x8cc4968919093a)))) (q (q (q (w 0xb3c27b807f12e2 0x165c23884de893b 0x8cc14d849d031e 0xb3c27b807f12e2) (w 0x63c431449d82da 0x127440482330fc2 0x2d40d9808b059e 0x25c42c681ea8117)) (q (w 0x2b642e082a089bf 0x2d1a150c55b14b6 0x156c1508309083e 0x20dc3fd8507118e) (w 0x219a2cbc81109ee 0xb3c11746db831e 0x22c40888a70b2e 0x22e0d982a5016a))) (q (q (w 0x13d4117cb4f1181 0x13dc0b183730542 0x210c28388e28dff 0x1fd4283824e8e0b) (w 0x341c381a48e17 0x186c23e8011002a 0x104438588d1153a 0x12fc38285cf1262)) (q (w 0x13dc37f82df0982 0x169c2ad88c0834b 0xd74421857f0a02 0x13dc1b9841f09ea) (w 0x16244cd46ff8612 0x1c2c468835d0e1b 0x1bfc16f87050982 0x1b2c47141a5834a))))) (q (q (q (q (w 0x5b427446ff859e 0x1fc16782331256 0x1b2e16786ca8e17 0xa6c365870b1165) (w 0x202403f89708e17 0x1d562c484ec8e77 0x694167873b0e15 0x252a385c29b09ee)) (q (w 0x296c184835d083e 0x1fec28388c70ab6 0x1d8e2f8881109ee 0x20443b186cb106d) (w 0x6cc045870b119a 0x1e82045c2a5016a 0x1e7c3ca82a10a02 0x213a0d9c37309ee))) (q (q (w 0x1c2e16289050a02 0x1db642785011051 0x1c2c3b6816d0a8d 0x13640d1884c8e17) (w 0x12fc2ad82a109b6 0x13dc1b981b30e16 0x6ce04582a5016a 0x1c2e3ca85070f51)) (q (w 0x1ece42b85071051 0x29843f580bd1471 0x1a34162816d06b2 0x190c41547d5897e) (w 0x189428383590fae 0x13dc34682c50faa 0xb1457e82df097e 0x2d40d9870b0f66)))) (q (q (q (w 0x169a0d9c08b054a 0xd662ad841f0afe 0x1fe43b687b306ba 0x13dc0d98309062a) (w 0x6ce04582a5016a 0x1e5c167896f06fd 0x12043a247d584f6 0x1e7c2f4841d0afa)) (q (w 0x13dc3ea88d904f6 0x6cc13d808b016a 0x1e4c16787348fab 0x25bc23884e88fef) (w 0x2134167823300fe 0xc40f244e98f2e 0x2fec0ce840b0b1a 0xcf44b34809897e))) (q (q (w 0x13dc27489271012 0xb3c39d44e9837e 0x1f5427448258f26 0x6cc412808b054a) (w 0x137a274c0b509ee 0x1e5c42682cf00fe 0xc6418483150062 0x2d427b81b309d2)) (q (w 0xa8446341b38116 0x204427b87fb0a0e 0x13a419e883689d3 0x229c42882c5062a) (w 0x2d40d987a31022 0x23020d9c08b054a 0x22cc42182a10a02 0xc0a3eac4f709ea)))))) (q (q (q (q (q (w 0x1f5416f870502da 0xc0e0d282c515fa 0x1d8e4668763106d 0x1d8c0d283150605) (w 0xcf4365885c8607 0x8941818825059e 0x2d427b808b0366 0x68c26c408b854a)) (q (w 0x20f413588348347 0x2f7426c41b39016 0x12fc160855b033e 0x1e841678344844b) (w 0x9ae27b827b044a 0x8cc3f5818f10d9 0x9ac3d4881b059e 0x1e84161833c84d7))) (q (q (w 0x9ec11287f7109e 0x206c16188088607 0x9ac181885712a2 0x894475426b89ee) (w 0x1ea2181c4f709ea 0x9ac12783030dfe 0x2fd421e87a284d7 0x141427f81b304d6)) (q (w 0xed2135c3bb0a16 0x156c21287a11726 0x15fc2d685a70c16 0xc413d87f706ba) (w 0x1bfa181c3090632 0x8cc3f5886d031e 0x1ea440d8857059e 0x2332181c3150606)))) (q (q (q (w 0x1f942d385830db6 0xb3c119835d0ab6 0x204445a885104f6 0xc541818bf50f46) (w 0x141427f81b304d6 0x13dc04583bb0a16 0x231a045c2a5016a 0xf0205ac8370a0e)) (q (w 0x137a119c3a3033e 0xa84467426b8062 0x20542808507116e 0x127442942a589ee) (w 0x22dc365880911b6 0xb3c21e88cf09f2 0x1e9440a82a51072 0x234c00284f71186))) (q (q (w 0xa9604588a9004a 0x9ae167807f04d5 0x141c45b8359119d 0xd7413588390a02) (w 0x22a415283190612 0x13dc46187a5102a 0x9404588d3000a 0x233c11288b684d7)) (q (w 0x142c28284ff1072 0x1427b826b0776 0x9404588d31186 0x20f415088348117) (w 0x1f8a135c8330fea 0x20d2152c7e10542 0x26ba181c8331866 0xcf62ad8a5b0b82))))) (q (q (q (q (w 0x9414d81bf05b5 0x13d21a2c08b01de 0x4e45e643598a32 0x1914437443d86f2) (w 0x1aac32e843d0652 0x22c1a280cd0c6e 0x9413c4345804a 0xd1421ec83f0116)) (q (w 0x3bc3494345804a 0x5741ee8786893b 0x122c3e684d70fda 0x22c24e881f0a32) (w 0x6b462a46cb804a 0x118c23681cd072e 0x198448f88f30d16 0x125c249865d0cb6))) (q (q (w 0x1e1c02f81af01ea 0x234c1bd82750492 0x9d6260881f1136 0x4e452c849b121d) (w 0x121c58780ac8db7 0x17c3c384510902 0x135c3f685eb009e 0x9d41b8848b0f9a)) (q (w 0x22bc24e86cb0db6 0x22c012886f1192 0x21c04980a884eb 0x114424084870d4e) (w 0x6bc0a2804f0f0e 0x83a0a2c7cd14b2 0x2e4035420f9396 0x24c09b81350152)))) (q (q (q (w 0xec421f820f050a 0x120424386a7010e 0x1fb40a2849106f6 0x6fc24587cd09ae) (w 0x1274346881f0542 0x1ae28984bf06da 0x1b6c03582b70845 0x144c25f868d093a)) (q (w 0x22bc40f808b117a 0x2aac46f406b804a 0x1ac26086cb04ea 0xd1442c88c9115e) (w 0x22043f6406b804a 0xabc4378153050e 0x207c05e801d14c2 0x9436d85468153))) (q (q (w 0x1b6c1bc41458116 0x1bb20a9c08b004a 0x54c15b87ed09ae 0x51428984bf0d1a) (w 0x2a4012881f0116 0x22bc04580ef00d6 0x941a288591192 0x2aa405f406b837e)) (q (w 0x11b419480590832 0x23cc2ee822101ea 0x247c09c86b10cca 0x280451a86fd0dea) (w 0x15ac437869308c2 0x6141ac89310822 0x22c077806b11ce 0x2324457881f1136)))))))) (q (q (q (q (q (q (q (w 0x28e44874059804a 0xb0c012881f0d7a 0x22c077848b003a 0x25fa054c02500d7) (w 0x2f451f856b009e 0x1adc16c84110272 0x2a447383591262 0x20fc29082c30496)) (q (w 0x22c1a2885900b2 0x9446488af103e 0xc6412f870c80b3 0x1bc443740a986ba) (w 0x16417a831510b2 0xa8202cc0250116 0x113c25741458a4a 0x21b40a2886482a7))) (q (q (w 0x2a2a125c7fd10c6 0x58e0df88a702c6 0x141c0df83731035 0x215c0a2876c84eb) (w 0x9d428381bf109a 0xc660df820c8543 0x9d428381451589 0xd1419e8a8a868b)) (q (w 0x247c00284f70632 0x28d4064846b0e02 0x1f040a286a2868b 0x9d40df848b0632) (w 0xdc600280c90633 0x83201cc0390495 0x5743c0837387ba 0xde627b8145054a)))) (q (q (q (w 0x1428385010071 0xdc40df83788073 0x140413a83450936 0x12042004371800a) (w 0x8ee11d8285090e 0x121c1428adf0ba9 0xfc024820f09de 0x4dc05c87190766)) (q (w 0xc6408d823b026a 0x5841b682b706f6 0x22ec3f584bf0d1a 0x6fc27b84e906e2) (w 0x180c01c82a10922 0x141c13a83450936 0x6a01fc0050a02 0x1a3456c8161056e))) (q (q (w 0x1d8454587e1097e 0xfc13a84f7114e 0xe415083450936 0x234454e401b800a) (w 0x238c45d80398b9e 0x124400d87630faa 0x141c28081bf068a 0x215a00dc00504ea)) (q (w 0x1d8a01fc85104ee 0x1bc443640b9834a 0xc2417a859704ee 0x58c01f800506ba) (w 0x6c184831506ba 0x140df850704ea 0x113c4c382b68037 0x9ec10387db06f6))))) (q (q (q (q (w 0x34008870e807f 0x15f41a5411b802a 0x9ec09bc41d10a2 0x197c414884d10ae) (w 0x32410641638036 0x20cc0a28a35034b 0x1072103c01b000a 0x65c14a8209048e)) (q (w 0x32415a82af04ae 0xb0c13d8377017a 0x24fc09c8a59041f 0x28e2103c163040e) (w 0x59c3f587cb0192 0x20f416186bd0162 0x58e00d8163040e 0x13c3fc80cd035d))) (q (q (w 0x9ec39a81e70586 0x5ec0be87f51036 0x6c00284f702c6 0x58c312828a82c7) (w 0x1fd43ea876282c7 0x214427a885c840f 0x218c1ac88668477 0x8ec34d828590e6)) (q (w 0x22ca150c00509ee 0x2ae20a2c8c1028a 0xa2452c852d0272 0x296c125884f0242) (w 0x3bc15081450be2 0x2bb429642a184f6 0x4e4194887314b2 0xb0c49f83e906ee)))) (q (q (q (w 0x2032150c27b0542 0x296c3fc87fd0d36 0x209c39a85f10586 0x13dc103827b0542) (w 0x301c16c42a1800a 0x197c42b82c30633 0xa86150883d11c6 0x23440d8816703b5)) (q (w 0x2724090885110ba 0x23c2090c0ef019a 0x28d20edc9d505ce 0x11ac380891f0242) (w 0x1415080b909f2 0x186c208816e8243 0x173c46889310c3a 0x21cc43388a30be2))) (q (q (w 0x186c208845682df 0x23442e789310902 0xb9e41a80b51086 0x13dc45088091199) (w 0xb0c18c83458586 0x1427c859105ce 0xe2a090c2a10242 0x17c42e785c908fe)) (q (w 0x5fc0c088271022 0x6c0b181210026 0x1f5c0b083228027 0x1314375412185b6) (w 0x1814322898b0d56 0x25e20b1c2890c0e 0x58c150c94f0996 0x4dc4264163800a)))))) (q (q (q (q (q (w 0x3bc090827b02c6 0x4c33d849b0036 0x20ac01f88628243 0x1427b8121007f) (w 0x486009849b0036 0x169c2c782250de5 0x261c2b18443089e 0xdec24082b70692)) (q (w 0xa9413d85e902c2 0xdcc3ba413784d6 0x20cc3eb81a502ba 0x1a4405f415d89ee) (w 0x130c1cd88f70406 0x27e42e183290cb6 0xb0c09c837701e6 0x57413d820f127e))) (q (q (w 0x130424b849b157e 0x4dc090803f000a 0x180c00d800509ee 0x76a01fc0130936) (w 0x18e44bc83990ce2 0xcfc19d86070106 0x78c4ea86450426 0x215c0b186f102ea)) (q (w 0x2c443682c3006e 0x233c41e88970fd6 0x126c00d80ef007e 0xde0098493092e) (w 0x19ba01fcb9b10a5 0x20e01b86250cf6 0x2c623080c90d3d 0x2f40648b6b04a9)))) (q (q (q (w 0x247c0588461017f 0x189404185d70e9a 0x6c002803709f2 0x20e0b187fc806f) (w 0x6541c7862512f1 0x19ec041880d09ba 0x5ec00284f70ff2 0xb0c57e40838302)) (q (w 0xdc3fa80830163 0x1201bc0130036 0x22c02c80370172 0x261c1804083804a) (w 0x22cc3f8844f02c2 0x2adc3f240b984f6 0x72413d80b909ea 0x161c32c40b98476))) (q (q (w 0x4862f885cf0c32 0x13dc05c88e31486 0x22c01b80130922 0x1427c8083004a) (w 0xa1445140b980b2 0xdc00284c10172 0x2e6012808b00b2 0x296c15281c9109d)) (q (w 0x51413d85f1156e 0x20c01b800509ee 0x22c02c80250172 0x27543978644826f) (w 0xa240ba81e30de2 0x22dc01c88da82bb 0x57412640399186 0x4a434b83c082f7))))) (q (q (q (q (w 0x23344ea86450306 0x4a6002885d1142 0x226442888d117f1 0x5ec09485f10392) (w 0x1401c817503c6 0x572094c08b0922 0x4dc094415d8392 0x16401b80130cf6)) (q (w 0x2e404180250116 0x92c2c8816e8107 0xdc00280b90106 0x20e012808b00b2) (w 0x13e44088b671035 0x3340ae87fc8173 0xdc04188150ff2 0x20e012808b00b2))) (q (q (w 0x4a6260820705bd 0x24fc09c820f1401 0xb6409c847a826f 0x4dc471815d8d6e) (w 0x1427c81290586 0x23445fc80b48253 0x9ac41a85f10b22 0x51209bc4f71086)) (q (w 0xd120a2c2c307d2 0x4dc161814502ba 0x4a624880050252 0x20c09480b10fe9) (w 0x16400d8013006e 0x20da009c0250116 0x130441982df04ee 0x20e2bf841c806f)))) (q (q (q (w 0x1a6c058c84d10a2 0x20c4334129800a 0x1304094808392a6 0x1a6c4514129800a) (w 0x130427c812910ae 0x58c0584129800a 0x20e00284c10106 0x20c42b81631145)) (q (w 0x13e401b858d0252 0xde4e480050982 0x14f2041c41f0605 0x12fc35c40b18c8e) (w 0x189441b89790bae 0x20a441a8083107a 0x218a041c00509ee 0x1bc4427412982a6))) (q (q (w 0x15fc0a988a6826f 0x13dc09b855b0b4e 0x4a44324137800a 0x1bc442b4129826e) (w 0x2c41e041378c4a 0x175c058c38f0eae 0x219c436862512f2 0x19ba0a2c865108a)) (q (w 0x16340948145026e 0xbd41ae80370106 0xc5418d89c90612 0x1fe437887fc806f) (w 0xc5417a801b006e 0x217405488508037 0xc5418d89c90556 0x54c459403785ea))))))) (q (q (q (q (q (q (w 0x21cc05488668107 0x164009801b006e 0xaac3fe401b8116 0xc544e4801b0ff2) (w 0x22c00982f50636 0x6e28183e28027 0x4c00d851d10dd 0x9442c80cd11a6)) (q (w 0x9442c843d0116 0xf1c1e18912806f 0x1ca202cc005035e 0x33433780590c0e) (w 0x215c11288508153 0x219a094c4f714fa 0x13dc09bc865044a 0x6cc4368005028b))) (q (q (w 0x1428284ff0a16 0x4dc436415d8776 0x4a4054815c826f 0x142c28284ff0366) (w 0xeec0458037000a 0x124425c40378026 0x1f4c2358139086e 0x197436f870101ee)) (q (w 0x3bc1dd84771676 0x1a4c2f540a980ca 0x4c032802501de 0x674156415d8116) (w 0x1ac01b41a58586 0x1ae012815d107e 0x170a0aec5591191 0x4e405f89f9077e)))) (q (q (q (w 0x6cc0d288bb127e 0x141428583150776 0x1ac00284f709fe 0xde009808b006e) (w 0x1ae45e81851191 0x2fe42c80cd0036 0x216405f8279107d 0x1ae054806a817f)) (q (w 0xb0c0ae83e911bd 0xc54035883f0ea6 0x9446988e7017e 0x1ae01b80130116) (w 0x124401c81c902f5 0x4a4066824f00b2 0x141427f850b0366 0xeec01b806b000a))) (q (q (w 0x5ba01cc08b0026 0x6cc1278039028a 0x1414285803709fe 0x1ac00280130776) (w 0xbd437881368073 0x13dc04581290072 0x141428584ff0366 0x1ac00280130776)) (q (w 0x23041f488ba8073 0xe418a82c3034a 0x141427f84f70366 0xdc03580050a16) (w 0x2ac2009c0130776 0x296c2d385f30afa 0x1364111821b081a 0x156c25f84db132a))))) (q (q (q (q (w 0x141c43d888310fa 0xde27b81bf0a02 0xa7201cc2a10009 0x20b443c892902b6) (w 0x1f743cd8005006e 0x944428847031e 0x63c00740598026 0x25e43f3894e801f)) (q (w 0x21f411987b1001e 0x220c27c862510f6 0x211c0c787dd00b2 0x22140028037105a) (w 0x4c3cd8879004a 0x2b640e28152801f 0x3c42f405990f6 0x58c34d400f8026))) (q (q (w 0xf5a035c0cd000a 0x121c558408b8762 0x1ac42f40a98902 0x4c0128885108e) (w 0x200402c806b801e 0x21e40028037105a 0x1660098025110a 0x16444186250cdd)) (q (w 0x2214423800f019a 0x21f202cc013004a 0x13fc441887b044a 0x16405fc3bb0a0a) (w 0x1401b882d09ee 0x1660098025110a 0x1ef2094c27d0b5d 0x7143bd830f07ba)))) (q (q (q (w 0x4c400815304fa 0x25e4058887c826f 0x4dc44186250bae 0x1ac43d800f019a) (w 0xdc416884710f2 0x4c0128885000a 0x2fa007c05905ea 0x16601b882d09ee)) (q (w 0x12441948c0310bd 0x17c44238b671362 0x1402c800f1112 0x21f40098025110a) (w 0xc43aa406b8026 0x269a058c5cf0412 0x116455880bf873e 0x2d8c05882990b92))) (q (q (w 0x12fc11987130816 0x21ec43e82510b9e 0x17c4035888309f2 0x16443c800f1112) (w 0x13dc4008037105a 0x940098885000a 0x168436888ec801f 0xecc0db895709de)) (q (w 0x99c07080d90e26 0x1e6c493807f0ee2 0x28201bc82d1002 0x16b40ea81b503a2) (w 0x2ac4220857d0116 0x3243de8485091a 0xd6220803480b3 0x2ac422485610b5d)))))) (q (q (q (q (q (w 0x17cc2fa81c5006a 0x64319406b9002 0x19b43698aa9074e 0xea420c83af0c0e) (w 0x17742eb8a35009e 0x199435880f508da 0x1d3437a88f30dfa 0x16442f8461123e)) (q (w 0x98c2608875006e 0x1404416887d00d6 0x21e400784f71002 0x94442800509fe) (w 0x9a420e40198026 0x641ce857f0143 0x1404416800f1002 0x1443e84ff10f2))) (q (q (w 0x660098025110a 0x20b401b80591469 0xe7201bc00509ee 0x15ec24880370142) (w 0x1ac00c888916ce 0x13fc416887910fa 0x13dc40084c10a02 0x940098885000a)) (q (w 0x11042d24019801e 0x17cc1048ab10afe 0x156c4008a5b15b2 0x169c1e8813a806f) (w 0xdc1ce857f0b4a 0x12fc34684d9073e 0x2004285887910fa 0x21f201bc55b09ee)))) (q (q (q (w 0x20b40ce84db097e 0x6443d855b006e 0x4c442800509ee 0x2a200cc00f004a) (w 0x175c312888916c6 0xe3c22e891f0e9a 0x21e443e84bf02e6 0x13e4282882d10f6)) (q (w 0x3c00c88830a0e 0x4c442800509ee 0x1c41fa400f804a 0x6616b8b368027) (w 0x21ba012c5cd07dd 0x9442c80378ed2 0x15f438b4059801e 0x12ac5b3406b8af6))) (q (q (w 0xbf441040a18be2 0xb5a054c25708c2 0x2424007835701de 0x1644578b37143e) (w 0x145c28c88ae80b3 0x11cc16b405980b2 0x116c144886681c3 0x3440f741378316)) (q (w 0x177a09bc1370277 0x22d20a2c5e101c2 0x1644288059026e 0x4de2c285a480b3) (w 0x18c20aec15b0ced 0x16ba0b1c49b1802 0x2fa452d416f8436 0x148c2ad85b90b76))))) (q (q (q (q (w 0x3c1ab814482e7 0x1640a2c52302e6 0x26540b784da82e7 0x180424285c108a6) (w 0x136a0b7c5250ab6 0x1a9a0bdc9950436 0x12342428453026e 0x207c2ad816f05c6)) (q (w 0x28843f6416f8a4a 0x1e4406882fd0e92 0x3c437816f0f9a 0x5cc42c88af00b2) (w 0x1f5c0ad862280b3 0x210c41582d7031e 0xd5c49b846f1616 0x20cc2978829001e))) (q (q (w 0x1bea02cc059107e 0x1b520b7c5030316 0x153c0b74173869e 0x2cdc3d1416f9262) (w 0x7ba0c2c35705ae 0x61423981a5943e 0x140c1f180cd01a2 0x145c0f74185801e)) (q (w 0x140c1f180d1030a 0x2c2c50f88cc830b 0x6160c280588367 0x22d20e4c5cb15e9) (w 0x1e8423988ab143e 0x21940e488c10a3a 0x287a0c2c185116e 0x72628b810f01c2)))) (q (q (q (w 0x3c1ab818510a2 0x296c2e08bde830b 0x3820eac5230ab6 0x6120edc00f06ae) (w 0x72441b4145828a 0x5160a2800f06ae 0x23220c2c62f0035 0xa9c0c184db0a1e)) (q (w 0xbf423086fd0c8e 0x170424587cd01a2 0x22f42ad800f14b6 0x143c59f41c9830a) (w 0x246c0c188c90407 0x61445e855b0bfa 0x21643e680d10392 0x1640a2883f0916))) (q (q (w 0x22940c580a880b3 0x1f12054c5cd07de 0x1bf432382a705fa 0x22d4007818b08c2) (w 0x2a6007848b0152 0x1d43e084210f89 0x2a605480d10916 0x5164198025106d)) (q (w 0x1aa44d540a98152 0x61619781ab136a 0xe5c14686c106c5 0x2fbc31d83f1025e) (w 0x72655f80c501a6 0x6b45d886a91369 0x97419981850392 0x2eec48d41c989fa))))))))) (q (q (q (q (q (q (q (q (w 0x12d2103c567081a 0x2a6c360420f8b96 0xb5c56682568437 0x3bc00783570f22) (w 0x218c10788728447 0x14a40d9420f8446 0x2c2c28888a68367 0x83c48481b31166)) (q (w 0xb5c56641b38152 0x3bc0078357041f 0x22a428e88628447 0x7ba111c4c10446) (w 0xce2112c00f05fa 0x18a458287db02b6 0x124424d82e504ba 0x81c16b8225146a))) (q (q (w 0x177c50f85e70b72 0x89600783570a52 0x2424112872b10c5 0x2a40d9800f0446) (w 0x56c2ff422380b2 0x81c415818f0fae 0x11bc25a820f0b72 0xd5c11188330a52)) (q (w 0x6ce0d980a9001e 0x229c06885290349 0x6cc06689091712 0x100c3f940a98152) (w 0x6ce1d48242834b 0xca41988a3b0fb1 0x21340128850841f 0x25aa054c0a90447)))) (q (q (q (w 0x2e24288847305ae 0x3c1ab801b1176 0x8ee0688ac4844b 0x62112c8e3044a) (w 0x665c4851108e6 0x3c1ab801b1182 0xa24399414f829e 0x122c3e188650497)) (q (w 0xd5c00c801b001e 0xa34407424d801e 0x1f0c1c9816f05ea 0x1d20b7c0d10916) (w 0x9465c4848b08e6 0x894284824d02de 0x121c00b416f829e 0x6c068848b0902))) (q (q (w 0x76c5c440179566 0x161c00b8511166e 0x53c0b78491132e 0x92c3e240178b9a) (w 0x4ec245800f10ce 0x1e444154017802e 0x3c09dc48b0f6e 0x20d4144871a829f)) (q (w 0x1e542398b891056 0x122c3db82fd029e 0x1b3400b8837001e 0x18a40894017802e) (w 0xccc0ee8b68829f 0x97431488650512 0x643e188bb05fa 0x6c00b83570916))))) (q (q (q (q (w 0xa245b44019801e 0x77200dc7c510ce 0x219c00d82fd0666 0x231c12e86290f8a) (w 0x5c00780190916 0x10e420d89de8033 0x94c00c401b8756 0x29d424981c882df)) (q (w 0x1f1c3e187bb0036 0x2e2411d86290916 0x5c007816f08e6 0x3440f7801901a2) (w 0x4ec3ca40198032 0x20d209dc00f0032 0x2e2441584f7029a 0x4ec0778473143e))) (q (q (w 0x6441e8629105e 0x6441b800f002e 0x1d4200bc0190d9a 0x6621c841b0ae6) (w 0xd2a09dc4c11491 0x129c4be89970852 0x154a0a6c4730b96 0x6ac24a808d0932)) (q (w 0x282423585b5051e 0x26440a687d90eca 0x23cc320879712f6 0x4ec37e86f50d62) (w 0x212442983bb001e 0x53642e88570a12 0x53442785110d75 0x5c42e882910a2)))) (q (q (q (w 0x30720a6c0590152 0x199c4cb416f91fe 0x21442e58a750922 0x213c12888508393) (w 0x5c42e814d0392 0x15320a6c0a900b2 0xd2a0e4c39300ca 0x121c10884b9088a)) (q (w 0x5ac42286430fb2 0x1ddc0e4879708e6 0x4ec37c89e9113a 0x3c31485090726) (w 0x2e2407085e08277 0x4ec070c84f0a22 0x20a442b800f06ae 0x206209dc5cd002e))) (q (q (w 0x5ba0edc0650a12 0x121c10842258936 0x1dda108c15b0ffe 0x1ee41a582f9088a) (w 0x190c3ec82110916 0x214c33d8797108a 0x215c31485091092 0x173409d80e1001e)) (q (w 0x5c414800f06ae 0x2a400b814d10a2 0xdc007401780b2 0x2a600b803790b2) (w 0x22a070c52502ad 0x6040ca408b8a32 0x53616183748277 0x22720abc2c9082d)))))) (q (q (q (q (q (w 0xb2403641958a12 0x846238829c80db 0x21aa125cafd04cd 0xb24053424d8706) (w 0x94616183b8814f 0x20ea0acc15902e1 0x14fc2a941718ba2 0x99e2918be084c7)) (q (w 0x1342135c2c30a6d 0x10e40ff40038006 0x576238815c83ff 0xc7203cc3f700f1) (w 0xe0405940fb81f6 0x9de55f844c8167 0x94213cc6290bb1 0xb3c0ac425182c2))) (q (q (w 0x1e606f807882b3 0xa160a3806513f5 0x3a146c0251165 0xb344bd42998266) (w 0x1f0414c879f053b 0xa3614680250916 0x2c1c14a8b0d1605 0x1734127839d0412)) (q (w 0x3d20bbc1770be2 0xf643d740f580ca 0x118c37e866501ea 0xa341dd85cd10ee) (w 0x238c12e8a18849f 0x13ac0d48ac903aa 0x1a2c23683a91456 0x3d432d866111e6)))) (q (q (q (w 0x12fc28883bb0b9a 0xa8427187ae8543 0x1734007824f0a22 0x284585424f851a) (w 0x28bc55940a18a2e 0x124448f8c270b0e 0x19407a81af0cba 0xa962488a748543)) (q (w 0xa7415081310f42 0x11b40fe8a188543 0x196c33088f30d16 0x5dc12e880501ea) (w 0x10ac16685870b12 0x12fc5c4896b0d1a 0x93c15084c10a22 0x1a7a0bbc28d001e))) (q (q (w 0x93e00781fd96fe 0xa863ca82cd0c11 0x174a127c393049e 0x161c2c4839d160e) (w 0x20d428884bf0856 0x5dc42187f5049e 0x24e20bbc017051a 0x99a06fc32101be)) (q (w 0x1332127cb410b76 0x99e3d1800f0266 0xd3c203428d82ee 0x233414e828c8557) (w 0x1e820bbc01702ee 0x129c1a8428d853a 0xb660128862855b 0xb6e2ad8b9114b5))))) (q (q (q (q (w 0x1cc216cc2d910cd 0x196c24988f70d22 0x3cc52c8419072e 0xccc0a38b5516fe) (w 0x122c46188b50f8a 0x18a430642e3801e 0x1f14463814704ba 0x16ec24582db0666)) (q (w 0x14a425a8acd0b72 0xb64007802505c6 0x4ce099825685b7 0x166a16dc00f05b6) (w 0x14bc171c7a3059a 0x5c0bb82db004a 0x11d437785e285cb 0xd8a173c29b059a))) (q (q (w 0x97431484610dee 0x56c58e42f9918e 0xb9c17a82f88603 0xb9e00787a30666) (w 0xb94173852905c5 0x5dc16c82db004a 0xb3428f42d9802e 0x5dc16d879f114e)) (q (w 0x5160a282d9002e 0x1bf4332880701f1 0xb660328865145e 0x156c0ea82a90405) (w 0xeec08782d905b7 0x13b216cc00f10ce 0x6a426d873d153e 0x3e44ff81830cc2)))) (q (q (q (w 0x122c3dd8147050a 0x1942e68511097e 0x2194433825d0a12 0xb6443686290392) (w 0x28ac4614285801e 0x118c1d4824d116e 0xafc554846d0352 0x247c47b88f3145e)) (q (w 0x6bc32e865b0926 0x194142833301ea 0x22e43cc40f5801e 0x6be07a829b1322) (w 0x1522126c2630119 0x1a3c4798aa910aa 0x98e3a087390d62 0x23cc55481110a91))) (q (q (w 0xf140e7868711ee 0x153c0c182630396 0x14241c784d909ba 0x6942cc41cf84ba) (w 0x117c37c873d0b2a 0x69610d836305fe 0x6344b281ab0c9d 0x16cc2d885ed1326)) (q (w 0x153c1b7877e8437 0x12ec0d4808d039a 0xea42b884eb09de 0x140c1dd84670c2e) (w 0x1c0c47986fd0d1e 0x264a131ca2f0dea 0x23426a85b50382 0x17431e83f10806))))))) (q (q (q (q (q (q (w 0x140c1c989eb0792 0x1c7c4f486fd0d62 0x18020e0ca2f0df2 0x15fc2e0854f073a) (w 0x16d427784f1011a 0xea415f82bb0352 0x140c24984970382 0xccc37e86b11552)) (q (w 0x1bd44798111001e 0x11543b74285945e 0x15c4124825b0b5a 0x86c142861704c6) (w 0x1c0c38f8aa90222 0x1bd437c86b111e6 0xe4c2818a2f0dfa 0x1e4c0078333157e))) (q (q (w 0x145c2e684e30f4a 0x98c16d87a084c7 0x1734087851709c6 0x5240f742638776) (w 0x11ac24887210f06 0x1e0a142c00f06c2 0x96c23584910e42 0x1bd436388f3050a)) (q (w 0x3c1998a2f0dfa 0x2a4c2f388ab05ea 0x1e8c16686e908e6 0xa1607a81af04c6) (w 0xa1412782cd0f45 0x6bc07a83bb04c6 0x16d4147824c84c7 0x24d42ba84930576)))) (q (q (q (w 0x2aa4088821b0c22 0x1ac447987030e3e 0x28bc37e86f50df2 0x97431480190726) (w 0x2afc3d287a90f42 0x179a126c9d90666 0x1ba423985cd0a72 0xeec007824d059a)) (q (w 0x93613181af01ea 0x1dfa142c465001d 0xda40e681390156 0x2aa0e6c6c70d1e) (w 0x1b9c0ca876f02be 0xfcc2128097039a 0x1341da89c10376 0x15c427684eb0352))) (q (q (w 0x73c245878d034a 0x190c3c782850926 0x142412e86290032 0x138c34687a50f52) (w 0x173428884bf166e 0xccc07a8abf0776 0x1304131800f035e 0x53c4634097849a)) (q (w 0x1524231414f8666 0x247c55481111186 0x1afc36088f711e6 0x124c24b86cf06c6) (w 0x231a0a7c333029e 0x289417a814f04ba 0x25c3d182cd08e6 0x3c0d78263049a))))) (q (q (q (q (w 0x3d6415809781ea 0x53e007839303f9 0x1e540a782db1069 0x25c1dd810f059a) (w 0x28ac47b8354821f 0x2d5407983a90cb6 0x20d424587b7028e 0xccc4178279145e)) (q (w 0x3d4007810f107a 0x20dc04b82a1012e 0x5c0bb8145012e 0x3d64548052812f) (w 0x2172087c531012d 0x14d407a414590c2 0x51400740f589ee 0x21343c88256828b))) (q (q (w 0x3d40a28b0b08de 0x172c0b8414f801e 0x25c16a814f0f5e 0x84459410f821e) (w 0x25c07a810f12d6 0x15404b410f801e 0x3c395822280ab 0x8202ac10f00aa)) (q (w 0x8600781330596 0xb2c01089090bcd 0x25c00780f500aa 0x11e4361881c8043) (w 0x5a202ac00f108a 0x3d6029853f0a86 0x11b41e184cf00a5 0x1bd437c88f30e3e)))) (q (q (q (w 0x43e1c98a2f0a9a 0x3c427879104a9 0x1e440e381ee8267 0x1b5c295800f0776) (w 0x43c09981450a56 0x1e6202ac055001e 0x1540ec413385aa 0x3e202ac0970042)) (q (w 0xcb2030c14b00c2 0x17a42d684810afa 0x1843bc845504fa 0x14c27d886710da) (w 0x28bc37e8665001e 0x1de422a8128828b 0x18dc2ad865d00c2 0xcd412c802e80c3))) (q (q (w 0x3e41b2836b00b6 0x122c3dd814705fa 0x1b1c33286470bba 0x18a423086fd123e) (w 0x2114432806110da 0x21a40a2800f157e 0x13dc29580f4805f 0x213c33f846080b7)) (q (w 0xbc395810f0666 0x1e62017c00f00b6 0x3c02d85e508e6 0x1e5a030c02f0266) (w 0x1bf43f486b11762 0xbc007805b145e 0x2c15140f580c2 0x1bf43588647136e)))))) (q (q (q (q (q (w 0x1e8c14484bf08c2 0x3c3f487970f42 0x154017806101ea 0x25c010805b0776) (w 0x43c3d1400b801e 0x1fa420288b5001e 0x16c00582cb0aaa 0x3c04b80210776)) (q (w 0x8624087168017 0xbe0ad8b1d0961 0x1da202ac4a10245 0x2164437800f0016) (w 0x78430f405b8016 0x75a030c5811772 0x1bb204bc1030322 0x21ba07ac7ab028e))) (q (q (w 0x3d452c40f98016 0x43e005800f0f56 0x2c091c675001d 0x239c3a484228253) (w 0x2c09480ef0776 0x1c7c10d89348253 0x1bd437c86b10e06 0xe4c51785030dfa)) (q (w 0x77c4d480508267 0x14625f819d00fa 0x23cc5548abb13f1 0x124c079865b11ee) (w 0x234c3d5810f01ea 0x3c07c83331136 0x2c09488af11ce 0x12fc0d1820281eb)))) (q (q (q (w 0x1e1a087c55b0a1e 0x51621b845514de 0x120402a80790d4d 0x155c1ce83ff0566) (w 0x18d434a872d0452 0x6340c181870c76 0x16d414784d3011a 0x207c44d88d3050e)) (q (w 0x28bc37c85030e3e 0x28ba03cc15b0726 0x2c09488af04e2 0x1fb403c82ba811b) (w 0x3d402d808d0936 0xccc37e86b11552 0x23cc08888e7001e 0x22bc51780f90dea))) (q (q (w 0xef203cc00b0252 0xe4c03c883f122a 0x4a445788e700b6 0x1e600588df01ea) (w 0x22f4046c10f1191 0x237c094805b00f2 0xd5427740798016 0x18440e085710752)) (q (w 0x4cc10d88c90926 0x1c0c38f8aa90222 0x20fc29d86b111e6 0x3c437e86f50df2) (w 0x13ec1c9801b145e 0xa6c44d88d30982 0x18a42c888af0666 0x18d402e88128037))))) (q (q (q (q (w 0x119403c405d8876 0x2c00788e701f2 0x1a5402e8b1681e3 0xd8c24587cd05fe) (w 0x152423186fd0d8e 0xafc14781ad0356 0x124c0f18aa90576 0xccc44d88d301e2)) (q (w 0x18a412e801901f2 0x22bc03c8509001e 0x17600588e70252 0x24543d5827908bd) (w 0xe3c1d2802b03be 0x232425f807d1352 0x20fc335819d09ee 0x1e400d88bd00ba))) (q (q (w 0x3e402d889b11a6 0x4a445788e7001e 0x164c45e401b8016 0xaac4d8405b80da) (w 0x28d202ec5f10eb2 0x2e00d800b0dba 0x13ec45e80511191 0x6ea00dc3bb09ee)) (q (w 0x14640458035046e 0x2b4218814280a3 0x1e1c03d816b0e42 0x1e6227824904b6) (w 0x2c6a03dc06f00a1 0x2b645781430946 0xf9a078c4ad0a4d 0x1b7a07ac1d7063e)))) (q (q (q (w 0x1ad421d83cf0c7e 0x27409740f9839e 0xda204ec185136a 0x3243da411f823e) (w 0x8fc03441298f26 0x14442c3842a8267 0x162c005414f897e 0x69c0ad800882d3)) (q (w 0xac44f1810b020e 0x11cc2f185bf0052 0x27843cf4009859a 0x1aac569864a8053) (w 0xe4c3008b3b0a9e 0x6ac1478694820f 0x1a2415f82bb0b46 0x1a6431a8b3b0d56))) (q (q (w 0x1f0c0b8c5030726 0x32406080650f8e 0x3c1998abf0196 0xa3c06385c682ef) (w 0x2f5c2e340c78b6a 0x150427784bb0752 0x27a406382b90352 0x271c37e86f90d62)) (q (w 0x15fc11483930a06 0xafc528846c830b 0x41c35587010b82 0x18ec0c2418d9676) (w 0x1a620c2cabf0d02 0x6141ce405780ae 0x140c06780c3031a 0x5dc3d287a10f1a)))))))) (q (q (q (q (q (w 0x3c19981290a2e 0x2401280290b9a 0x76a0bbc0bd0916 0xc5c24983f10876) (w 0x18a40ff80570226 0x1f1c3e187cb0726 0xccc55f80c900ca 0x1b020c2c9d9001e)) (q (w 0x9740c6c11f1676 0x1e843c687a90c52 0x3c1998177030a 0x122c00480250052) (w 0x3243db4177817a 0x240bb81858f2a 0x1f120bbc0bd0916 0x5dc0c8c7a30192))) (q (q (w 0x122c0048169060e 0x5a600b800b017a 0x3e20bbc0250f89 0x142408981ff0926) (w 0x12fc28887cb0c52 0xa403287c5021e 0x2afc06487c702ee 0x1d1207cc00f0666)) (q (w 0x120424384b3026e 0xaa426d85bb0bbe 0x754291824f073a 0x7ec08941378ab6) (w 0x23cc48f8111157e 0x640bbc6bf0d82 0x18a412e8509023e 0x200c1dd81370f52)))) (q (q (q (w 0xccc07c87a50f1a 0x122c0948307030a 0x5c007800b0b16 0x5dc08f40f982d2) (w 0x18a412e8415023f 0x230c3e288c70ca6 0x233445386090666 0x37c240848710ce)) (q (w 0x178c446824f0e7e 0x3e407782cd08e6 0x5c007800b02d2 0x122c012819081bf) (w 0xca41ce810681f3 0x172c2f88a3b16fa 0xbd43628360826f 0x50460e81070cc6))) (q (q (w 0x97409b83eb0662 0x1943e185030f96 0x122c094800f0192 0xa9409841378be2) (w 0x6440508137051a 0x61417b80f90052 0x2624580bd0012 0x12042e480150715)) (q (w 0xe741048b07052a 0x53c215868d0b12 0x172c2f884bf0a22 0x133406487a28053) (w 0x2424581290052 0x2c00b80df053a 0x5e06887c48013 0xa600485f100e5))))) (q (q (q (q (w 0x1ce48380f10159 0x2c245801d0052 0x242a540298012 0x124410c839c8143) (w 0xcc453a81071192 0x3c45e80a10fda 0x207c054886f0be2 0x20fc01488df1556)) (q (w 0x122c00e80730012 0xd82014c00b0012 0x18c0a4825b013e 0x10d404480930f0e) (w 0xea40a184ab0afa 0x239c00783330f9a 0x1944360886f0052 0x140c59d86df028a))) (q (q (w 0x241c45e8393107e 0x24005848b003a 0x305408089ac80e7 0x18c3c381430126) (w 0x1cc23383cb0922 0x1b7c38080ff01fa 0x3c1ab8b3b0b8a 0xe4c41f85030052)) (q (w 0x740ad88bd120e 0x2c05e80a90916 0x29d448340638012 0x2c245801d117a) (w 0x1dcc37e40738012 0x124c2bc80c70113 0xe741148073092e 0xccc40f88d300c6)))) (q (w 0x18ec01488e7001e 0xe4c054886f00ae 0x20fc00e89070a06 0x1f3406180cf117a) (w 0x2444d800b0916 0x2bc0091192 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1396277516385452051),(2,991336),(4,139104932397176),(5,16979525652),(6,119860593524869),(7,2072640),(8,119860593524871),(9,69823878770930478168055943),(10,119860593524883),(11,126454306611221),(12,38690312209626793616416816),(13,5132063703600624350676944742588489),(14,1116978479696379925),(15,7121298997548305088669),(16,1144053407399116926),(18,16711999689),(19,41210145089279370631868909523637010552),(20,1148557008502587512),(22,76473450353617862166651042),(23,626463554305470172126254407720),(24,1040433780048076967),(25,8560320698774136848533),(26,8892375605649040023728),(27,139104865386616),(28,4722911473953585668116),(29,8892393620598915989711),(31,15385395272484083482679),(33,113263121064073),(35,628940642682630719701058314375),(40,8892371088854870196358),(41,92915846938689),(42,1117015316825890936),(43,76473450448208846631723128),(44,1139543208956854392),(45,42041866001022386296586149784145821769),(46,77078356138428422857965727),(48,5172611206156000335771904756695199),(51,1144053405653647381),(52,1148550411634647206),(53,8892407130847169839230),(54,9335137994713458876569),(55,1085494517279432839),(58,98966516727829),(60,42041866001032058440940754025784418345),(61,8892371088854870196377),(62,1040457421158785193),(65,76776124683523665716822088),(68,187470893735986),(69,1085494517682479270),(70,76473708761179272938692728),(74,7416352313939464470676),(75,8892235959972106321940),(78,3300664114626700120080608365352217005864927236),(80,1148557004475981944),(81,1085493417432424617),(82,138553096519884),(83,74960079298657450158129224),(84,139100301885560),(85,515044718053547161499015979150),(88,631419546256495266526410383522),(89,8458079273532137294039709288382470),(90,1080990365681393769),(91,7969822190145161552008),(92,77078245372358200258273381),(93,29233467235619820632305282683280144284232951414790),(95,9335097462319832735945),(106,69823915520285844989608071),(109,56826191963905616159858828),(112,1085493418036633764),(117,7416419872881677353108),(118,815249949449183366),(122,5132046385739549787349552951705753),(125,103371717771632285326712983),(129,1085478024403820697),(134,8523301086745326813319),(135,9335137995816191983797),(136,22951829511),(137,576530577600528439),(138,1135044007711547416),(140,2878016373705731522564),(141,981897982156275784),(142,792301272474824569175759085589),(143,174245675508082137531230295153421542727701),(144,1148557008704356464),(145,139104865157240),(150,9408924971009639309481),(151,14905446628856040955950),(153,9408924972111030116527),(157,1139536611148849264),(159,1261024939771830280),(161,139104865599608),(166,69218419633349396719222920),(167,1148554809681158351),(168,138550545940501),(169,1139543212245459120),(170,9408979024652541870200),(171,76473007604734096521314457),(172,7121289982101438062745),(174,9334957823788852650036),(177,69822679662623),(183,423374101181308936),(184,144296506558704021870456067983026564431876),(185,1148522919883980959),(186,2531348),(188,12618617900291629547656),(189,71335183677961894102442152),(194,756690509506084885),(198,316943178127520022586292674581),(199,69822679785503),(200,126454307422229),(201,10773348923201055662084),(216,9408708773486366310557),(217,74357498236005665488289863),(221,95668787273862),(222,126455515504774),(226,1085469776657326242),(228,454903697290502164),(229,911162558709718157057434591273),(235,1085478024269602969),(238,11400664334043095466032),(241,2547732),(248,1062975419631083653),(249,115457138711704186097508407),(250,112163609419925),(257,1085497268072390820),(258,8412562077158187901096),(259,76473782507623171465060372),(260,102266259734690),(262,9335079414379171356700),(263,631424986975878622458354786356),(264,1085478022457589913),(266,1085497268072390852),(267,3514388),(271,14905446628856175190060),(272,1067459227310989472),(274,571992888884535304),(277,76774980589017699371778078),(278,207261633257479),(279,9371972902526926135401),(281,1040457421494231173),(285,1139542654636695573),(289,74357498236005667501834374),(293,6936804533563708219540),(296,8892199937773231423647),(297,139100301754389),(298,139103522553884),(299,139101643276316),(303,1148524020670759074),(307,139103657197588),(309,567034875341983123852542337172),(314,1139500324043431977),(315,103374594882665907455410180),(320,1319612968828518444),(321,96718751587136349269319728),(325,8590925918),(328,8560226109437932273733),(329,1080934837189615644),(332,139090167275540),(342,77078356160945321483190431),(347,869299742987010207),(352,9335137994716478775460),(366,77078356138414129206861986),(367,1080989266169765993),(372,851279847053607069),(373,76171182117838041390874820),(379,85772107956245),(384,972891332455686297),(389,76171219038349435975893196),(402,1531279403542552601),(403,5111763976437244051550882002862228),(406,119860593524790),(414,12544925513334942113980),(417,105015844151461),(419,7121271971551890391199),(421,139102046814260),(422,15091134545641507037205),(425,1112516666678870180),(426,170435509993527),(438,8560320698774204096645),(450,138553096544457),(451,887298196832829572),(452,896305396087570564),(454,124804368744580),(462,1139514621721690274),(466,112163609419908),(471,1468216364308684806),(474,113263121064070),(475,126457260597382),(486,464166252124776175647764857670213266718726),(489,77078097798411661318832287),(490,3088452),(493,74357498236005667501695111),(499,76473450448200050605760644),(502,6936804533563976687785),(504,15053020595190753755202),(508,792320315233275877970602598421),(509,140202699489415),(510,1139542660946165872),(514,136904701313193),(516,70126110225834137407783044),(517,9335097462319832473769),(519,74659729681887830950191268),(531,140201759989950),(555,981897982156013608),(564,423376851571220518),(602,136905708314825),(606,8191142590481790394522),(611,140204645802014),(612,1324092927747874822),(614,1884188),(619,571974197052645396),(623,70124818818631641123307656),(627,138555176714409),(631,1071984270166769830),(633,1031423831812808851),(650,69825766957087),(665,70126147164357731277897860),(672,74357830281905344559308966),(690,72846562326915467196104877),(692,711652312531509272),(694,1135039063399170220),(695,1135037413527748780),(699,1648379043718479918),(710,869296994543542434),(711,1144045712428351662),(721,89464348029149190027550728),(724,693319268340639316834523488276),(725,572008834085085237),(731,235303676428338),(734,170435509936178),(749,981897982156251301),(757,1677885448),(759,34088551882777),(773,71939646596761015184359593),(778,54407528636407517608443956),(783,140203706269886),(784,138553767559237),(790,13825712275),(794,1787965337157812228),(797,1823994134176776196),(798,1842008532686258180),(801,70377267453983),(802,170428463505461),(803,3547445),(804,3383390),(806,981897982156111924),(809,126458468614348),(810,106113676853276),(811,1121497474365988916),(812,1148557008100245616),(817,3514649),(818,3547417),(820,3547423),(823,8590925844),(825,3219749),(828,4706024168036775800163521241841817),(830,3186983),(834,3350823),(837,3481897),(841,1139547055368110101),(842,1783483730447679532),(845,3874271170722108186649),(846,1144053403774599189),(849,8855193845888011018268),(856,3547447),(857,8855337967673156640840),(867,3547457),(868,16978984988),(876,3318087),(880,3023177),(881,468414498119122952),(882,42374274429365021376823570035423248457),(888,32989040255001),(889,1026940575633997924),(897,3383679),(898,9372026945722454581353),(899,3514711),(901,8855193843688987762712),(904,1261043631872221204),(906,138548264091780),(907,1144034165945630846),(910,3416421),(925,8560118005452340666440),(929,227057339220018),(930,981897982155882520),(931,810728206269186100),(932,9335169481423849062424),(935,4722911454162711871520),(937,136350784110696),(941,292764215905869844),(942,1085493417767805061),(943,1134992872366907445),(944,1026930674324283433),(947,35737685082141),(952,8892371076208741654664),(958,1085498367651127501),(962,1148557009375518879),(965,9371815281487770419216),(974,869291495843684413),(979,20871684169),(985,8855247895680609230900),(991,17613609726801645310645872814238875652),(996,9408843893572164059160),(1001,12101519019901194674201),(1007,711649014467035166),(1012,136904768299161),(1021,1035953266741813289),(1029,1035937876733272169),(1035,108310486261780),(1048,9408924974860010840240),(1088,69822679760927),(1093,1396151622304178207),(1097,1697987916973531302),(1098,328793012723589127),(1100,8855464075059792781364),(1104,9372026978707803414633),(1105,1080989263015518262),(1134,123315119627687931564097602),(1141,9371972920119112179817),(1143,11363649245956354228265),(1144,1387141674270367769),(1145,3383639),(1147,3383607),(1148,279253417023766553),(1150,1071984270166614182),(1152,138549270151198),(1155,119307280253000),(1156,119305065267224),(1162,833265447134494760),(1166,2287643992259098345492),(1167,3416405),(1170,136904701575352),(1176,140204713017532),(1185,1387138925356941332),(1190,8412616104406569263134),(1191,4722911448664683872276),(1192,1080989268317249641),(1193,1026930674324283446),(1195,8523301086745796616327),(1196,3416373),(1197,2793781),(1199,306273915075067924),(1203,8855464059666629992472),(1209,1144052852475240513),(1210,1135039055613730917),(1211,3088404),(1212,70376864907284),(1213,140204444156057),(1214,1148536666195222681),(1216,8892402627796627202245),(1220,169878707691573),(1221,279253417023799316),(1223,65289410566464070132859025),(1229,1148557009174192318),(1231,623994324093810174514053849224),(1233,1144046255405473857),(1237,1396149973036736550),(1238,628940642424295230179183345806),(1239,1531353631249178850),(1240,1148557009375518910),(1246,1085498367650955437),(1249,1148555905367113890),(1254,8892362078356879474841),(1258,1387138925356941337),(1259,1044961022798503973),(1261,869298644079460514),(1271,846776246755033139),(1274,1135012667871715449),(1280,2147688468),(1282,9224480046622621188243),(1283,2785477),(1284,1396151622304055327),(1290,7416419872882147139732),(1296,2398346975800010727444),(1300,1135039062794510441),(1301,1121523316177813670),(1302,1148550411634647238),(1306,770068),(1309,1148555360443285663),(1310,13355712633),(1313,1080990362527146085),(1317,1085489570484183200),(1325,1139548160853319868),(1326,3911160158018880258092),(1327,9076843046387410083975),(1333,1085498367449571504),(1334,9408911461862038323366),(1339,1085498367650947248),(1340,8560329680133324923046),(1342,8412616116501197168692),(1345,4722911454162846089248),(1346,77078097884006443725979810),(1347,11438129878859730870327),(1348,1135039056150732865),(1349,1080973869852729385),(1351,1144052859924390009),(1352,1135032463845695593),(1363,1148557008704356542),(1364,170428463505427),(1369,139103523422308),(1370,1396146124410396679),(1375,67),(1378,139104327958556),(1383,106115557138460),(1387,9408924972660920287408),(1391,1144046262788169902),(1396,1148557009711145167),(1400,8892199942722308792465),(1402,9408979023553701380196),(1409,1080983771162443888),(1417,574473697957081921931403395206),(1422,972891332455694495),(1426,8892375604549595537584),(1432,16979419164),(1433,8892375604550803300525),(1434,8855193826645483528232),(1441,1121526065091354820),(1442,136904701681848),(1446,1085489569477165209),(1448,8590925894),(1453,27649900665),(1455,88520953937948),(1457,9408884439714182586569),(1458,8449455562006065258644),(1459,1148555360108077278),(1460,1387144422915194909),(1468,292764215905869849),(1471,37387757658137),(1473,136904701575369),(1475,136905372786904),(1476,136904701681880),(1478,70126147164359930502480004),(1482,115457138711703636341669943),(1486,1387141674270367764),(1489,8892393620597372231855),(1491,170427993604115),(1496,1396185707835744309),(1511,8449455565305607004329),(1514,9408911461862038323398),(1516,9408924972660920205478),(1523,584377824689863841435209760933),(1530,1080990362527146057),(1533,1031430430090764457),(1537,51681207705653),(1538,69827109068831),(1541,13134550210374361751588),(1545,22952271903),(1559,9335137999664684048585),(1562,11363649242107862130708),(1563,9408843900169233825816),(1565,65289410719601851297374341),(1566,188025011822665),(1567,423374101181308948),(1569,1135012667871666289),(1581,153935184863240),(1583,2801887)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1652298 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x15c031c5150fd9 0x122c00e88bd120e 0x2401488e70016 0x1a5417f836080af) (w 0x6ac38486350d8e 0x58c147846b035a 0x4f419b886f1102 0x1d2403c87ed0936)) (q (w 0x20fc44d88d3115e 0x30c06780c9003a 0x3c005848b0f9a 0x15c004802911ce) (w 0x50c02a8a4a80e7 0x1cc031815b090e 0x122c00e88bd00ae 0x2401488e70016))) (q (q (w 0x21bc199818c80ab 0x2c24587cd117a 0x20fc12e88e70c52 0x21ba02bc00f0012) (w 0x1d243f680638c86 0x15446f862900ae 0x324007802911ce 0x2c004848b0f9a)) (q (w 0x15608e812a8053 0x22bc464807b0285 0x1ce004812280af 0xeec014808d00b1) (w 0x1cc07780090e92 0x21bc199811e80b3 0x18a400c848b0f9a 0x97428480a111ce)))) (q (q (q (w 0x1d24007805911be 0x2441f88d30016 0x23202cc07301de 0x1cc01480570776) (w 0x152014c0a90012 0x11ac38486c70cd2 0x12440aa4055827a 0x1f3419888c900aa)) (q (w 0x1fb4005848b10de 0xa446f825d00b2 0x1560078009107e 0x154473862900c5) (w 0x1fb4007802911be 0x462004c00900b2 0x32c23682bf007a 0x94c00540299552))) (q (q (w 0x344598805280ab 0x3c3f4865709ee 0x2402a82d50016 0x1fa4245819080ab) (w 0x15416584050016 0x230c02940578012 0x3c202805709ee 0x15600480550596)) (q (w 0xda02bc39d0495 0x2454349403780aa 0x15400481bf0016 0x242407a4059806e) (w 0x18e03688af014e 0x324031805b11cd 0x7400480590f9a 0x15401b800b0916))))) (q (q (q (q (w 0xdc00480630dca 0x1f34064801d00b2 0x16e00580550916 0x239c1a1823d1335) (w 0xd9c018862903d6 0x1b1c17a830d073a 0x11b40768709055e 0x21bc1d4804b0662)) (q (w 0x1e1c20482611192 0x4e40b5819b032e 0x1fc0ab87ed004e 0x29c4848a1501d6) (w 0x16c46f801b115e 0x122c3e6801d0192 0x1d4c27b803700b2 0x2400580bd001e))) (q (q (w 0x2602a881f11a6 0x1f8a005c7611065 0x20da00dc7d70a02 0x19bc004401d8ff6) (w 0x122c2808184804f 0x83423080c90f42 0x2c27f8834806f 0x141c3eb40558ec2)) (q (w 0x2cd435940598fd6 0x9d43fa405b9516 0x13fc285883480c7 0x7403d8ab280db) (w 0x24002806d0016 0x210c285808280e7 0x2400284f702f6 0xa9a03cc55b097e)))) (q (q (q (w 0x34417e897913ae 0x1d5c323800509ee 0x141c436407b8bae 0x6a450440839056) (w 0x1d5c1d486b109e2 0x1427b85d716a2 0x24e31583fc811b 0x27e1568059011a)) (q (w 0x120401785071605 0x2d425f80bf0602 0x16c23882df09ee 0x1bcc28084568143) (w 0x173c6178ae9093e 0x13dc2f8857b16ce 0x14036800b003a 0x1404432401d8012))) (q (q (w 0x247c01b40a79056 0x3c31385d70e9a 0x24002801d045e 0x1204280802e806f) (w 0x6c01b847100e6 0x8bc31380a70c86 0x14036800b003a 0x1e2005c009001e)) (q (w 0x1427b817b1062 0x2c25f855b0012 0x156c25f89ae8037 0x121c2c08652803b) (w 0x233422785a50902 0xbe2ad84f71016 0x113c2d2848100d5 0x6c26c810f073e)))))) (q (q (q (q (q (w 0x1427b802f097e 0x6e005855b0012 0xbe25f8be70405 0x4e417781350fb5) (w 0x8242178329066e 0x10cc1b1874f0506 0x92410e823d0b1e 0x202c22781530b4a)) (q (w 0x156c03184f7005e 0x175c3ab86c70c06 0x54a017c2f50c4e 0xe74405844f1746) (w 0x247c19e802f003a 0x6c31385d70e9a 0x3c27b800b0ab6 0x2e004800500c6))) (q (q (w 0x3c03d848b0d45 0x1405a82df097e 0x2d8c04980090016 0x2d425f80bf001e) (w 0x1ecc16f84f700b6 0x6e004800b000a 0x20a00ec0a10e15 0x175c3ab86b11762)) (q (w 0x1ecc00d89a30e0a 0x240058005001e 0x2d8c04f80828037 0x18c00787050b9e) (w 0x16c05a84bf017e 0x1400582df09ee 0xa200dc01b0012 0xa2c230802f892e)))) (q (q (q (w 0x1d3448f87570d62 0x742eb874b11e6 0x20c199864300b2 0x16c1dd801b0c4e) (w 0x24002800f0016 0x7142b280b08017 0x19c01c88728037 0x1e1400488c110ba)) (q (w 0xe3c0eb87ae803b 0x1fc403389790e22 0x2c007800511d6 0x242eb87570cca) (w 0xd2c4d5832c806f 0xea45ec81a9090e 0xca4248849f08ce 0x26c45b385cf15d2))) (q (q (w 0x23cc00e80370be2 0x175c3ab874b0d62 0x76004800509ee 0xde04b869b0f5d) (w 0x1bc41ad835f11f1 0xdc248822b0f5e 0x2c007812710e6 0x2400284ff0b22)) (q (w 0x1660a08a00806f 0xf9c1d883a10041 0x1643d7810303ae 0x217403380370fe2) (w 0x7400288c111d6 0x76004800f0016 0x3400a8c030e8d 0x127c248832d07f6))))) (q (q (q (q (w 0x112c2b085a48043 0x173c57483290042 0x17c44d8857b16ce 0x2400284f7003a) (w 0x229c0308658803b 0x1427b84ff0172 0x17c42c8800b0012 0xd6c15d4037894e)) (q (w 0x56c108405983c6 0x233401b88b480b7 0x2da43e24037803a 0x1914355848b12b2) (w 0x219c3f283310512 0x744288037001e 0xe3c2d48b50803b 0x1427b80cd12f2))) (q (q (w 0x189c2eb87570cca 0x1e641298038806f 0x16c004800f0c4e 0x2c004800f006e) (w 0xe4068825680c3 0x1427f806112a6 0x24007801d0c4e 0x1924017866e8073)) (q (w 0x21140ae83330f2e 0x1ac4479803914fa 0x13fc2eb87570e96 0x3c00e8627000a) (w 0x2ec443240398012 0x213c2eb87570d62 0x3c00e86270072 0x281c0eb40398012)))) (q (q (q (w 0x253201bc0370ad2 0x1401b8953031e 0x211432187d8806f 0x175c3a6891f006e) (w 0x3c00e86270016 0xea00ec0390012 0x121c1d285db089e 0x80c26c819f0902)) (q (w 0x2400284f7097e 0xde00e855b0016 0xe3c14f895b08b9 0x156c16084d90306) (w 0x194c2dd8ae88073 0x120424382f50072 0x233443389310512 0x2c00284f70ab6))) (q (q (w 0xe60048037003a 0xccc144822d0175 0x175c3ab86470d8e 0xcf417a88670c4e) (w 0x9c3a680c5123e 0xe431385d7157e 0x2400284f7001e 0x74260800b037e)) (q (w 0x7601b8851006e 0x1d5c358802f0515 0xbe2eb874b11e6 0xde45a84ff114d) (w 0x122c50081470fa1 0x543ef4039801e 0x128c1fd800d187e 0xb7402e8491093e))))))) (q (q (q (q (q (q (w 0x3c01c85f116ce 0x29b201cc01d0016 0x5f40c088270af6 0xb7424f8c368077) (w 0xe43d785f116ce 0x2c00284f70076 0x19ba01cc009003a 0x3c01c805d8c4e)) (q (w 0xe245ea40398012 0xfec00a800d071a 0x2d9c16e849f0946 0xec34e85f10af6) (w 0xccc017403b89ee 0x122c12a82f709fe 0x240078627000a 0x14005803b0192))) (q (q (w 0x18600e80390012 0x1e3401a824907f1 0x1204243848b0e8a 0x1e7c2eb87570d8e) (w 0x1e643d0833309fe 0xe401d862700c2 0x74005800509ee 0x99c01cc009001e)) (q (w 0xec06484cc8077 0x40a01cc0390f46 0xee47587170762 0x2bd404b84ff0235) (w 0x2d9c2e784910946 0x1204243803b0be2 0xe40058009000a 0x1dc4021860a8077)))) (q (q (q (w 0x1cea021c2010afe 0x18627b880d09fe 0x24007805d0075 0x11c402d80f48077) (w 0x29dc021405b8592 0x15c0fb82690afe 0x16c01b803b017a 0x13dc01c82c900c2)) (q (w 0x740058009000a 0x54006838c8073 0x170452d802d0022 0x4ec1608481090e) (w 0x164400e8039033a 0x290c45a401d8016 0x175c14c8292805b 0x24007801d12ee))) (q (q (w 0x24002801d12ce 0xccc55388a08073 0x124420c80290652 0x23cc451828b08da) (w 0x175c3ab874b0d62 0x259c01c80c90526 0xb44a883bb001e 0xa60048005003a)) (q (w 0x1d2c1c788f302f1 0x1427b85d712f2 0x11ac24881208073 0x18ac23086f511e6) (w 0x3c23880391346 0x2544014807f005a 0x2c004801d000a 0x206c27c880c8073))))) (q (q (q (q (w 0x1ac447982768077 0x10e1dd87570e96 0x10c2eb862b1589 0x31406988a30512) (w 0x2544007889901a2 0xe40048005003a 0x2d444cd89a280b7 0xd0c11e860b0752)) (q (w 0x8040da81e903d6 0x16c164805703ee 0x1fc01c80bd0076 0x3c4a8802d0052) (w 0x2c004800509ee 0x745624029803a 0x3c01484bf00f6 0xa2413b40398012))) (q (q (w 0x34c01c85050d92 0x1ac403d8027018a 0x175c3a588f30eae 0x1401484bf001e) (w 0x3a430a40398012 0x1f643cb815b012a 0x21341998643005e 0xf4c3ec402f817a)) (q (w 0x83c04682010042 0x17c42e780b116c6 0x2fc337802f10ba 0x2114282884d0466) (w 0x102c01c88570ff2 0x2c00284f7097e 0x240078029003a 0x34c02188a68043)))) (q (q (q (w 0x219c144866f018a 0x175c0108bf510a2 0x86004801d000a 0x28843f5834f1475) (w 0x122c3e580d105fa 0x12fc2e7840b0162 0xa4005800509ee 0x215c40d89a30be2)) (q (w 0x3c010862b10da 0x1bc2017c01d0012 0xff201cc28900b2 0x1faa01dc4710602) (w 0xe43d4803b0eb6 0x17c401484f7040e 0x22b443688571346 0x18ac002802f17ea))) (q (q (w 0x74004800f0042 0x8431588570476 0x8600e8009001e 0x24017c3d50bad) (w 0xa4010807d071e 0x27bc13b40398016 0x64406080cb0642 0x1ac45fa819d0f46)) (q (w 0x175c3a588f30eae 0x8401380bd10ce 0xe4002800b0052 0x229a013c009003a) (w 0x9c164873b02ae 0x1427b803917ea 0xa400e800b0012 0xb243d440278042)))))) (q (q (q (q (q (w 0x2c45bf830d179e 0x12fc03e840b071e 0xa4005800509ee 0x206c01082931346) (w 0x2400780270c56 0x9c31588c7003a 0x26004800f003a 0x224a005c2390411)) (q (w 0x1c0c5ca85d70ae2 0x26aa007c8f706aa 0x23ba00ec33f0356 0xb0c1f6402183ba) (w 0xa62de84f0804f 0x84201cc49f16cd 0x9bc055403b82da 0x146401a404383ee))) (q (q (w 0x10e0488042806b 0x15e30782350aed 0x1a0a014c3a90051 0xccc00740598db2) (w 0x23f411e81e680b7 0xe1c018820914be 0x1762df8297052a 0x257a030c1ab0f7d)) (q (w 0x4fa031c189072a 0xac0f3406780be 0x1a2036c19f09ba 0x208a039ca2d009a) (w 0x256c4ea40798012 0x316a03dc18b064a 0x2438a408380ca 0x17e400d8bd4811b)))) (q (q (q (w 0x15ec28d85c10bee 0x29e4125401b96ce 0x244744091855e 0x25e1ed82428127) (w 0x27e161827b03c9 0x7c41f28447133d 0x2442d40a18746 0x2a61238208814f)) (q (w 0x2a2055c6e10395 0xbb42d785ad044e 0x2b62248b248153 0xed2058c55d0429) (w 0x184a039ca2d00e6 0x9fc057405780ae 0x2d6179800a815f 0x71205cc1151081))) (q (q (w 0x2ee2d686190bf2 0x2e176821d0015 0xaca05fc4a10149 0x30e0d084db044e) (w 0x239447489f516a1 0x310c5448882818f 0x1d7c44340cf91ca 0x16426440df853e)) (q (w 0x3c5ad4059875e 0x13b40da82e8801f 0xcc2078b65064e 0x146c16484bf033a) (w 0x3ae03c825e81d3 0x3b615d84c90579 0x10d402282410375 0x11c418040f189de))))) (q (q (q (q (w 0x9e188802681eb 0x2a2056c5250159 0xf402c40a98016 0x166313805a807b) (w 0x18a02dc17f00b9 0x1dc050405d81a6 0x434119808c80c7 0x66433c80a28143)) (q (w 0x2a3c40b83e081f3 0x39404681b10096 0x1e400284f70012 0x18c514404b817a) (w 0x42405b810b0096 0x13dc004807f059e 0x12e0b68471000a 0x18e420850711c1))) (q (q (w 0x12e00280090096 0x396002800900c5 0x2dc01680130119 0x39403f8a15029a) (w 0x5b402582c51876 0x4e03c800508e2 0x2a3c56f829112f1 0x2405e80e30362)) (q (w 0x4c03c800509ee 0xc14048808d00e2 0x255c26f84ef04ca 0x53401683b3036e) (w 0x1427b808d00e2 0x28a2016c2c300f2 0x232a025c0050012 0x163410481e5036a)))) (q (q (q (w 0x12c0ce8bfb004e 0x13dc004802d052e 0x9e1618079000a 0x9c03b814d0095) (w 0xfc434402780f2 0xa02016c5450a86 0xaf40c9823105c2 0x78c10982bb0046)) (q (w 0x21c4378828913aa 0x247c016846310b6 0xf2011c00912b2 0xaf4236846b0832) (w 0x216c43882890c8a 0xb638086ab0012 0x143d689750045 0x9c0df80130012))) (q (q (w 0x9c009800902a2 0x8e00488ca8027 0x6fc01380130059 0x1400480630776) (w 0x25450380fa8027 0x247c00284f7142a 0x175c3a588f30e9a 0x17440048013019e)) (q (w 0xecc465402781ca 0x25e4046838f07c2 0x9c05e80d701ba 0x4c067800509ee) (w 0x1fc23880090ba2 0x354046402781ca 0xb240ce84f306da 0x1427b800910b6)))))))) (q (q (q (q (q (q (q (w 0x8c25f80e500fe 0x3445ce8870805b 0xf644387cf0ebe 0x175c3ab8647005a) (w 0x17440048013019e 0x240028a29004e 0x67427980a0804f 0x232c01e885b0592)) (q (w 0x1401381651452 0x33c2eb87570c8e 0x3942e880090026 0x30c1438276804f) (w 0x15b405e80cb0182 0x136c1cf887112ee 0xeec27b819d00fa 0x1d2c47987570d62))) (q (q (w 0x28a446584bf0f5a 0x25da016c0050012 0x33c2eb802d02a2 0x39401385d10012) (w 0x16447440138026 0xea4516888710e2 0x242eb8b510e96 0xba2013c00509ee)) (q (w 0x1e43e788e9025a 0xac4161802713ea 0x2405e80c90566 0xdb40098b3300b6) (w 0x1f400284f7097e 0xea45164027833a 0x27a016c88908da 0x2ccc0ce8bfb0062)))) (q (q (q (w 0x131c00d4031897e 0x1e401689730e22 0x1bd433288f313ea 0x9c4bc84630dfa) (w 0xc403e838f0012 0x9e00284f70026 0x6c5b1849f0149 0x3643cd802d92e6)) (q (w 0x43405e838712f2 0x1427b80090562 0xf603c838f0026 0x9c01e82c90f59) (w 0xdb4070805b0062 0x240ce807d1666 0x12fc009800509ee 0xf61a68978804f))) (q (q (w 0xec08189f51479 0x1eb401fc0130012 0x2d8c3e4404b8012 0x16e03c87af0036) (w 0x175a031c49f0035 0x2224439802d007a 0xe3c00a806310ba 0x1d74037808d0762)) (q (w 0x16c01d810303ae 0x12fc00480e10096 0x16440df850d0e4e 0x2afc01384c10026) (w 0x1427b83bb00f2 0x2401f88e8805b 0x1a201ec0090f5a 0xf401fcad703a2))))) (q (q (q (q (w 0x4c22784f7005a 0x181c324402d800a 0x27544a7898b0d42 0x29c438803d819a) (w 0xfc474804b8012 0x1427b80090306 0xb40138013089e 0xcb4234864c807f)) (q (w 0x18c1d481a90922 0x28b4034801b16c6 0x1427b80790126 0xfc0708027097e) (w 0x78c076403f8026 0xa2410981930002 0x12c43880cd0de2 0x1c943398009014e))) (q (q (w 0x6fc28687230cfa 0x1426080130b22 0xfc01680270776 0x9e0b68b4c8003) (w 0x250c1e681c3174d 0x1bf43588ab50c8e 0x2fc013402d8512 0x1174016815101ea)) (q (w 0xe3c1cf802f13ea 0x235c2608013000a 0x2442d818f0fde 0x2c743168714805f) (w 0x1d740378b5f0f9e 0xb40a880d108e2 0x2afc2608013000a 0x1fbc46b80011082)))) (q (q (q (w 0x2442d8871031e 0x1c541d8862c805b 0x1d7403789cd0f9e 0x118442d815101a2) (w 0x2104438802f005a 0x2afc00080130012 0x36c2098084805b 0x5241b187cf05ea)) (q (w 0x96c3ab8a830d8e 0x27d444385d70666 0x4144c782c50f12 0x364238815b01ce) (w 0x9c23e84a8805f 0x190c0d489f50116 0x1c5401787ef02c6 0x180c009800900de))) (q (q (w 0x15c413f8a6a804f 0x1dac03386170f12 0x16cc32487070cb6 0x22041a0888708d6) (w 0x4c0048c050936 0x276c1898042805f 0xfe13f8af1015a 0x15f425283b101e1)) (q (w 0xe7c0584043889e 0x45c0af84bc8097 0x10438a80810376 0x16e25084ef07be) (w 0x29ac01f826d0135 0x45c0b082b7026a 0xea41d98389018e 0x180c22785d100b6)))))) (q (q (q (q (q (w 0x12c05284a11046 0x1eb401787ef0086 0x12fc599836d004e 0xb400284f70026) (w 0x24000884110e2 0xe242728a04807f 0x3242f5405b8766 0x18e00484830f9e)) (q (w 0x16c1ef804f809e 0x15fc10482950bf6 0x294411844f007e 0xbc3f780430096) (w 0x2ccc1b680270f5a 0x1427b8013097e 0x44208871005a 0x2404057403f8012))) (q (q (w 0x17c5bf8789110e 0x120c03187cf010e 0x1eb4009844f009e 0x29401f838f0012) (w 0x1eb401787ef0086 0x244208871004e 0x12fc1b68b330002 0xb4025800509ee)) (q (w 0xe2451640278026 0x1c5c00a8011001a 0x1bc03387ae801b 0x222453580510f16) (w 0x1c2435886651412 0x6a424887f108d6 0x3c4021884310e6 0x341d88b630116)))) (q (q (q (w 0x164400284f700d6 0x425f8013089e 0x4c025802700f2 0x562fb80388003) (w 0x9c009800111d2 0x9aa000c0230012 0x2f40a888871202 0xb60648976804f)) (q (w 0x1eb40098a3d0205 0x1404420402f8012 0x240178039917e 0xc2a017c001000a) (w 0x25cc444403f9302 0x75c01f857b0087 0x113c27b80390076 0x27d401d8038807f))) (q (q (w 0x2401787ad007e 0x8c0008013000a 0x9ec56b88e8805f 0x113c00284f70012) (w 0x169201dc0230026 0x10c2bd830b0822 0x13dc00480390076 0x4009844f000a)) (q (w 0x10442d7403b8046 0x9ec22784f7007f 0x14000803913ea 0x10e004803b0026) (w 0x1bd430284c50e85 0x118451a803d0512 0x135c3f7825110b6 0x29424187cf0192))))) (q (q (q (q (w 0x9ec01a88710086 0x27d441188bf0072 0x4c00280090076 0xd601780230002) (w 0xd42eb802d005d 0xca40078870805b 0xfc2b7400f8442 0x16bc0008009001e)) (q (w 0x8c227800509ee 0x9ec609802d0caa 0x175c3a588f30026 0x240028039006a) (w 0x16443840018002 0x1427b8009110e 0xd42eb874b0046 0x8dc27640018002))) (q (q (w 0x3e2e785c11386 0x2b5c0078c5f16cd 0x113c00284f70af6 0x175c3a588f30026) (w 0x23a40118079006a 0x24a007c0010012 0x15ec4de40018002 0x113c011800f0002)) (q (w 0x600284f70026 0x46c00684ff0de5 0x544de84430896 0x7e430184f70af6) (w 0x1c0158b12801b 0x6642d7844b074a 0xdc139855f0146 0x13dc0fb800d1016)))) (q (q (q (w 0x8c0398a90801b 0x1400080090946 0x15409989c2801f 0x15ec00d8b670c3e) (w 0x110c21a401380f2 0x15740e88b8c802b 0x2472011c5a50b5a 0x74c053810900ea)) (q (w 0x12dc2418183033a 0x441d284dd0966 0x16ec00a80230896 0x12402680450c32) (w 0x6f44e180070082 0x187c19481a9047e 0x120c4c480de802b 0x1eb2011c2890012))) (q (q (w 0x8c428402d82ca 0xd4c017c183033a 0x441d285f70c32 0x202c27b84430896) (w 0xca40098867006e 0x34007861f01d6 0x4600380050002 0x49201ac1751285)) (q (w 0xd405e80cd005a 0x6744288023091e 0xe9404284dd0306 0x157413e80b50b76) (w 0x16942d680bb0152 0x13dc00480070022 0x4c43380371016 0x3c30f80eb0652))))))) (q (q (q (q (q (q (w 0x14000800d00f2 0x91413e80988023 0x8e22184350b5a 0x219c01b802f1015) (w 0xb600280010ca6 0x2144144808908b9 0xe94036800b0566 0x16fc26e8033071e)) (q (w 0x17dc30c85bb005a 0xedc3be80230ca6 0x3ac0b980150022 0x1e427b861f0652) (w 0x4c43380371016 0x14000800d001e 0x1d7c51087ee8017 0x1f1444380d10012))) (q (q (w 0x3cc3d640118012 0x13842ce84b90272 0x118437e866503ea 0xacc16480bd08ee) (w 0x120c0088851179e 0x202c27b85d10012 0x16043298867006e 0x5cc075800f0026)) (q (w 0x160c10482f105da 0x403c800d0016 0xca4075802d000a 0x3c009800b0b02) (w 0x460028001001a 0x214424180170069 0xdc4058183033a 0x2c2c0865310ce)))) (q (q (q (w 0x4007800d0026 0x1c5894015800a 0x136c1d2802b0b3e 0x2a142dd801506a6) (w 0x202c03c84f70022 0x340078013006e 0x2c2c18001000a 0x214406880348017)) (q (w 0x1f142708183033a 0x2c2ae8489081a 0x4c405803710ce 0x1427b800d001e) (w 0x1414470400b8002 0x24005800d9162 0x14ca005c001000a 0x3e25f807d033a))) (q (q (w 0x3600280090019 0xd3400180b312f1 0x1d3455f82890d0a 0x23cc61e87570d62) (w 0x1912001c5d70e96 0x1bc406681e30f3a 0x22c428588408023 0xfc424980568027)) (q (w 0x2a4400240158e6e 0x7b200bc0010012 0x3a426d802b0b3e 0x12fc03e819d001e) (w 0x52007c2c90062 0xe441ea401591ba 0x4442858003002a 0x30f446b870310e2))))) (q (q (q (q (w 0x23a42eb874b11e6 0x3c42d88b10b22 0x3400b88230026 0x1427b80010016) (w 0x9a001c009113e 0x1fbc001897700b2 0x208c2eb86430e96 0x4c438800b11d2)) (q (w 0x1427b80170002 0x112c07c40038012 0xb3c1be83470152 0x240400887ad02b2) (w 0x9ec42d818f0fde 0xc4b989f50062 0x208c474801310e2 0x1427b8009002e))) (q (q (w 0x232c000800b001a 0xb1c00f40018012 0x29c16685e28007 0x1f3c1448766800b) (w 0x23cc014846c8017 0x3e2738840801b 0xb545d8815103c5 0xb2c42d82d1110e)) (q (w 0x46420800f10e2 0xcbc2db82fb14b9 0x191454388f10656 0x85c27d86af0d4a) (w 0x177c253846f1162 0x14c5bc84f70fde 0x221c16a88d702a2 0xb2c42d828905a2)))) (q (q (q (w 0x210400788710172 0x4600888e90b96 0x2ec447484a70035 0x1fbc10b88cb0d5e) (w 0x44470815116f2 0xb2c443885b10e2 0x3c05c82d505a2 0x5ba007c8231082)) (q (w 0x300c002401180ca 0xcc400887ad08e6 0x3c2e584a70fde 0x173400240138922) (w 0x2e1c47040159196 0x562398014802f 0x4c47484910b56 0x97431480208027))) (q (q (w 0x3c4658b8711c2 0x1f3a00dc2890666 0x12940a380a50912 0x196c3f780f70942) (w 0x1eb403286490022 0x4600784910026 0x2d0c06481c9117d 0x122420684110f9e)) (q (w 0x543d6800f1196 0xa6c00a40138536 0x154405587d2802b 0xeb431e83f10876) (w 0x124c37180cb0182 0x235c08986210392 0xccc03283bb113e 0x18a412e85090032)))))) (q (q (q (q (q (w 0x1c0d94019917e 0xbac1c783a50dc6 0x6425f8511000f 0x4c5c388e10a12) (w 0x1941dd81bf014e 0x17bc00788cb0b9a 0x2e2446540198666 0x6a010c8bf003f)) (q (w 0x18ec3d3801d025e 0x62c1c9895f018a 0xa2444a805d0042 0x643d6801510b6) (w 0x56007889f11ae 0x28ac04781b91359 0xea43c48243012e 0x3dc23681390296))) (q (q (w 0x17341ab86630e0e 0x11a00cc511097e 0x238407b85410272 0xed438486290cca) (w 0x15c4216846d03e6 0x6a451584ed0752 0x1dac15d82bf0b66 0x12fc28880190d5e)) (q (w 0x1734199860306ae 0x302a00cc2250fde 0x168c0c386890e3a 0xafc2da828f00c2) (w 0x5c200dc5030576 0x22fc0e480cb0182 0x1eb403288cb0032 0x235c199801508e6)))) (q (q (q (w 0xeec00781bf113e 0xca421340158022 0x120c24482bb014a 0x1fbc068897d0f9e) (w 0xa240c5888b12be 0x172c0078473000a 0x1e9c1c9801511d2 0x82c2c489c28033)) (q (w 0xca410f861d0c3e 0x232c00d83ad0c76 0x72437180cb0182 0x1e9c00c87ad00ca) (w 0x227c46b85030726 0x172c008800f1046 0x1a008c01511d2 0xb5c47080130a12))) (q (q (w 0x12fc2888b4500e6 0x3bc03288cb029e 0xeec1ab800f037e 0x22fc00a88e90b96) (w 0x11cc00f40078022 0x4445f80070f5a 0x120c1c288b0800f 0x172c002800b000e)) (q (w 0x5a005c47312fa 0x31406988cb013a 0x12d445f8c3511de 0x1ab445889590d16) (w 0xa2444580070d56 0x25ec1698871110e 0x14007889f11ae 0x221a002c4730b96))))) (q (q (q (w 0x25ec16988710016 0x232a002c0050fde 0x221a005c4731706 0x461698871002a) (w 0x22c2009c9251195 0x14474800b0022 0x232a002c4730026 0x1c458400b804a)) (q (w 0x12fc00640078016 0x22fc0f1865b0a22 0xa2403d80cd0106 0xd0c15a400d8b9a) (w 0x59c001837f040a 0x2f406487cf159e 0xb1c5a288bf0392 0x2c458800d014e))) (q (w 0x6fc00388871196 0x21c400287ad001e 0xc00088e48007 0x12) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h11 h28 h42 h43 h44 h51 h58 h59 h62 h91 h110 h112 h122 h128
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u46 := (R u110 Z2329 110)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3988,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1066 85),(R u37 Z1906 37),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z188,Z4074,Z188,Z188⟩,Z1229,(R u112 (R u110 Z2358 110) 112),Z3501⟩,⟨Z612,Z1517,Z2662,Z3718⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 (R u1 Z1666 1) 37),Z2840,Z3910⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4013 u62 62),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1106 85),(R u37 Z1974 37),(R Z3262 u128 128)⟩,⟨⟨Z375,(R Z4100 u62 62),Z375,Z375⟩,(R (R Z1311 u28 28) u58 58),(R u112 Z2412 112),Z3563⟩,⟨Z688,Z1545,Z2683,Z3782⟩,⟨Z927,Z1751,Z2895,Z3932⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4032 u62 62),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1167 85),Z2043,Z3331⟩,⟨⟨(R u42 Z463 42),Z4147,(R u42 Z463 42),(R u42 Z463 42)⟩,(R (R Z1367 u11 11) u59 59),Z2541,Z3615⟩,⟨Z783,Z1572,(R u37 (R u21 Z2716 21) 37),Z3832⟩,⟨Z992,Z1822,(R u121 Z2939 121),Z3949⟩⟩,⟨⟨⟨Z159,(R Z4052 u91 91),Z159,Z159⟩,Z1202,(R (R (R (R u42 (R Z2140 u41 41) 42) u44 44) u46 46) u58 58),Z3436⟩,⟨⟨Z499,(R Z4163 u62 62),Z499,Z499⟩,(R u21 Z1449 21),(R Z2593 u122 122),Z3654⟩,⟨(R u112 Z813 112),(R Z1627 u28 28),Z2793,Z3875⟩,⟨Z1033,Z1868,(R (R Z3100 u122 122) u128 128),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3994,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1932 101),Z3225⟩,⟨⟨Z300,Z4078,Z300,Z300⟩,(R u57 Z1239 57),(R u112 (R u110 Z2370 110) 112),Z3509⟩,⟨Z616,Z1530,Z2666,Z3724⟩,⟨Z897,(R u101 (R u65 Z1698 65) 101),Z2850,(R Z3916 u62 62)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4017,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1129,(R u101 Z1987 101),Z3273⟩,⟨⟨Z401,Z4108,Z401,Z401⟩,Z1325,(R Z2434 u107 107),Z3572⟩,⟨Z734,Z1553,Z2687,Z3810⟩,⟨Z936,Z1765,Z2908,Z3936⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4036,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1182,Z2049,Z3341⟩,⟨⟨(R u42 Z472 42),(R Z4151 u51 51),(R u42 Z472 42),(R u42 Z472 42)⟩,Z1434,Z2551,Z3620⟩,⟨Z791,Z1587,(R u101 (R u85 Z2742 85) 101),Z3854⟩,⟨(R Z1011 u28 28),(R Z1839 u44 44),(R (R u121 Z2945 121) u122 122),Z3956⟩⟩,⟨⟨⟨Z163,(R Z4059 u91 91),Z163,Z163⟩,Z1215,(R (R u43 (R (R Z2192 u11 11) u41 41) 43) u44 44),Z3467⟩,⟨⟨Z543,(R Z4167 u62 62),Z543,Z543⟩,(R u21 Z1462 21),Z2640,Z3661⟩,⟨Z820,(R Z1631 u28 28),Z2797,Z3883⟩,⟨Z1039,(R u37 Z1875 37),Z3105,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4004 u51 51),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1080 21),(R u110 (R u101 Z1939 101) 110),(R Z3233 u59 59)⟩,⟨⟨Z334,Z4091,Z334,Z334⟩,(R u57 Z1251 57),Z2382,Z3517⟩,⟨(R Z640 u5 5),Z1537,Z2675,Z3757⟩,⟨Z903,(R u42 Z1723 42),Z2859,Z3920⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4021,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1140 21),(R u101 Z1999 101),Z3318⟩,⟨⟨Z406,(R Z4112 u62 62),Z406,Z406⟩,(R Z1338 u122 122),(R u112 Z2470 112),Z3579⟩,⟨Z767,Z1559,Z2691,Z3821⟩,⟨(R Z962 u51 51),Z1797,(R u57 Z2923 57),Z3940⟩⟩,⟨⟨⟨Z148,(R Z4043 u51 51),Z148,Z148⟩,Z1191,(R u112 Z2055 112),Z3393⟩,⟨⟨(R u42 Z478 42),Z4155,(R u42 Z478 42),(R u42 Z478 42)⟩,Z1438,(R Z2563 u58 58),Z3642⟩,⟨(R Z801 u48 48),Z1599,Z2765,Z3861⟩,⟨Z1016,Z1845,Z3052,Z3960⟩⟩,⟨⟨⟨Z177,(R (R Z4063 u62 62) u91 91),Z177,Z177⟩,Z1219,(R u112 Z2267 112),Z3488⟩,⟨(R (R Z587 u11 11) u44 44),(R u85 Z1484 85),Z2644,Z3670⟩,⟨Z830,Z1637,Z2806,Z3898⟩,⟨(R u21 Z1048 21),(R u37 (R Z1888 u5 5) 37),(R u121 Z3132 121),Z3980⟩⟩⟩,⟨⟨⟨⟨Z35,Z4009,Z35,Z35⟩,(R u21 Z1084 21),(R u37 Z1969 37),(R Z3258 u128 128)⟩,⟨⟨(R Z347 u69 69),Z4096,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u121 Z1280 121),(R u43 Z2400 43),Z3524⟩,⟨(R Z669 u69 69),Z1541,Z2679,Z3773⟩,⟨Z922,(R u42 Z1730 42),Z2884,(R Z3924 u91 91)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4028,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1157 85),Z2017,Z3323⟩,⟨⟨(R u65 Z443 65),Z4143,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1363 u28 28) u59 59),(R (R u112 Z2486 112) u128 128),Z3610⟩,⟨Z777,Z1565,Z2696,Z3826⟩,⟨Z981,(R Z1817 u107 107),(R u121 Z2935 121),Z3944⟩⟩,⟨⟨⟨Z155,Z4047,Z155,Z155⟩,Z1197,(R u121 Z2109 121),Z3415⟩,⟨⟨Z488,(R Z4159 u62 62),Z488,Z488⟩,(R Z1442 u91 91),(R Z2588 u122 122),Z3649⟩,⟨Z809,Z1609,(R Z2778 u62 62),Z3866⟩,⟨Z1023,Z1855,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z3964⟩⟩,⟨⟨⟨Z184,Z4067,Z184,Z184⟩,Z1225,Z2276,Z3495⟩,⟨(R (R Z591 u28 28) u44 44),Z1503,Z2658,Z3712⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1655 u128 128),(R Z2832 u51 51),(R Z3902 u91 91)⟩,⟨(R u85 Z1061 85),(R u101 Z1896 101),(R u121 Z3144 121),Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3990,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1068 85),(R u37 Z1908 37),Z3211⟩,⟨⟨(R Z272 u5 5),Z4075,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1230,(R u112 (R u110 Z2359 110) 112),Z3505⟩,⟨Z613,(R Z1524 u62 62),Z2663,Z3719⟩,⟨Z883,(R u37 (R u1 Z1672 1) 37),Z2841,(R Z3911 u51 51)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4014 u62 62),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1107 85),Z1983,Z3263⟩,⟨⟨Z376,Z4102,Z376,Z376⟩,(R (R Z1312 u28 28) u58 58),(R u112 Z2416 112),Z3564⟩,⟨(R u110 Z715 110),Z1546,Z2684,Z3793⟩,⟨Z929,Z1754,Z2904,(R Z3933 u51 51)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4033,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1168 85),(R u112 Z2045 112),Z3333⟩,⟨⟨(R u42 Z466 42),(R Z4148 u51 51),(R u42 Z466 42),(R u42 Z466 42)⟩,Z1431,Z2544,Z3616⟩,⟨Z785,Z1577,(R u37 (R u21 Z2719 21) 37),Z3833⟩,⟨Z993,Z1828,(R u121 Z2940 121),Z3953⟩⟩,⟨⟨⟨Z160,(R Z4053 u91 91),Z160,Z160⟩,Z1206,(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3437⟩,⟨⟨(R Z507 u106 106),Z4164,(R Z507 u106 106),(R Z507 u106 106)⟩,(R u21 Z1452 21),Z2630,Z3656⟩,⟨Z815,(R Z1628 u28 28),Z2794,Z3880⟩,⟨Z1036,Z1869,(R (R Z3101 u122 122) u128 128),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4001,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1076,(R u110 (R u101 Z1933 101) 110),Z3227⟩,⟨⟨Z305,Z4080,Z305,Z305⟩,(R u57 Z1242 57),(R u112 (R u110 Z2371 110) 112),Z3512⟩,⟨Z617,Z1532,Z2667,Z3752⟩,⟨Z898,(R u101 (R u65 Z1703 65) 101),Z2855,Z3917⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4018 u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1130 21),(R u101 Z1995 101),Z3282⟩,⟨⟨Z403,Z4109,Z403,Z403⟩,Z1331,(R u112 (R u110 Z2462 110) 112),Z3574⟩,⟨(R Z747 u11 11),Z1554,Z2688,Z3813⟩,⟨Z941,(R u43 Z1770 43),(R Z2909 u128 128),Z3937⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4037,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1187,(R u112 Z2051 112),Z3351⟩,⟨⟨(R u42 Z474 42),(R (R Z4152 u51 51) u62 62),(R u42 Z474 42),(R u42 Z474 42)⟩,Z1435,Z2557,Z3632⟩,⟨Z794,Z1588,(R u101 (R u85 Z2745 85) 101),Z3858⟩,⟨(R Z1013 u28 28),(R Z1842 u44 44),(R u121 Z3026 121),Z3957⟩⟩,⟨⟨⟨Z174,(R Z4060 u91 91),Z174,Z174⟩,Z1216,(R (R (R u43 (R (R Z2193 u11 11) u41 41) 43) u44 44) u59 59),Z3469⟩,⟨(R (R Z562 u91 91) u107 107),Z1470,Z2641,Z3663⟩,⟨(R u112 Z821 112),(R Z1632 u28 28),Z2802,Z3885⟩,⟨Z1040,(R u37 Z1876 37),(R u57 Z3117 57),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4006,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1081 21),(R u110 (R u101 Z1940 101) 110),(R Z3234 u59 59)⟩,⟨⟨Z335,Z4092,Z335,Z335⟩,Z1256,(R u43 Z2394 43),Z3519⟩,⟨Z645,Z1538,Z2676,Z3763⟩,⟨Z906,(R u42 Z1726 42),Z2880,Z3921⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4022,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1142 21),(R u101 Z2000 101),Z3319⟩,⟨⟨(R u1 Z414 1),Z4113,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1339 u122 122),(R u112 (R u110 Z2472 110) 112),Z3589⟩,⟨Z772,Z1560,Z2692,Z3823⟩,⟨Z968,Z1801,(R u57 Z2925 57),Z3941⟩⟩,⟨⟨⟨Z149,Z4044,Z149,Z149⟩,Z1193,Z2056,Z3399⟩,⟨⟨(R u42 Z479 42),Z4156,(R u42 Z479 42),(R u42 Z479 42)⟩,Z1439,(R Z2565 u58 58),Z3644⟩,⟨Z806,(R Z1600 u91 91),Z2766,Z3862⟩,⟨Z1017,Z1846,(R (R (R Z3073 u44 44) u58 58) u59 59),Z3961⟩⟩,⟨⟨⟨Z181,(R Z4064 u91 91),Z181,Z181⟩,Z1221,(R u112 Z2268 112),Z3489⟩,⟨(R (R (R Z588 u11 11) u28 28) u44 44),(R u85 Z1487 85),Z2645,Z3680⟩,⟨(R u21 (R u1 Z836 1) 21),Z1643,Z2814,Z3899⟩,⟨(R u21 Z1057 21),(R u101 Z1889 101),(R u121 Z3137 121),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4010,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1103 85),(R u37 Z1971 37),(R Z3259 u128 128)⟩,⟨⟨(R Z349 u69 69),Z4097,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1288,(R u43 Z2401 43),Z3525⟩,⟨Z671,Z1542,Z2680,Z3774⟩,⟨Z923,(R u42 Z1732 42),Z2885,Z3925⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4029,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1158 85),Z2023,Z3325⟩,⟨⟨Z455,Z4144,Z455,Z455⟩,(R (R (R Z1364 u11 11) u28 28) u59 59),Z2488,Z3612⟩,⟨Z778,Z1566,Z2699,Z3828⟩,⟨(R Z983 u91 91),Z1818,(R u121 Z2936 121),(R Z3945 u91 91)⟩⟩,⟨⟨⟨Z156,(R Z4048 u62 62),Z156,Z156⟩,Z1199,(R (R Z2112 u106 106) u107 107),Z3432⟩,⟨⟨Z491,Z4160,Z491,Z491⟩,(R Z1444 u91 91),(R Z2589 u122 122),Z3651⟩,⟨(R u112 Z810 112),Z1610,Z2790,Z3868⟩,⟨Z1026,Z1865,(R (R (R Z3077 u28 28) u44 44) u59 59),(R Z3965 u91 91)⟩⟩,⟨⟨⟨Z185,Z4071,Z185,Z185⟩,Z1226,(R u37 Z2290 37),Z3496⟩,⟨Z599,Z1511,Z2659,Z3713⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1656 u128 128),Z2837,Z3903⟩,⟨(R u85 Z1062 85),(R u101 Z1901 101),(R u121 Z3150 121),(R Z3985 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3992,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1069 85),(R u37 Z1911 37),Z3214⟩,⟨⟨(R Z296 u69 69),Z4076,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1231,(R u110 Z2365 110),Z3506⟩,⟨Z614,Z1527,Z2664,Z3721⟩,⟨Z894,(R u37 (R u1 Z1678 1) 37),Z2842,Z3913⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4015,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1109 85),(R u101 Z1985 101),Z3269⟩,⟨⟨Z377,Z4106,Z377,Z377⟩,(R Z1313 u58 58),(R u112 Z2417 112),Z3569⟩,⟨Z718,Z1547,Z2685,Z3794⟩,⟨Z930,(R Z1760 u106 106),(R Z2906 u128 128),Z3934⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4034 u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1169 85),(R u112 Z2046 112),Z3337⟩,⟨⟨(R u42 Z469 42),(R Z4149 u51 51),(R u42 Z469 42),(R u42 Z469 42)⟩,Z1432,Z2545,Z3618⟩,⟨Z788,Z1582,(R u37 (R u21 Z2720 21) 37),Z3835⟩,⟨Z995,Z1831,(R u121 Z2941 121),(R Z3954 u51 51)⟩⟩,⟨⟨⟨Z161,(R Z4057 u91 91),Z161,Z161⟩,Z1213,(R (R (R u42 (R Z2142 u41 41) 42) u46 46) u58 58),Z3439⟩,⟨⟨(R Z510 u106 106),(R Z4165 u62 62),(R Z510 u106 106),(R Z510 u106 106)⟩,(R u21 Z1455 21),Z2637,Z3658⟩,⟨(R u112 Z816 112),(R Z1629 u28 28),Z2795,Z3881⟩,⟨Z1037,Z1870,(R Z3102 u122 122),(R Z3974 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4002,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1077 21),(R u110 (R u101 Z1936 101) 110),Z3231⟩,⟨⟨(R Z326 u5 5),Z4088,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u57 Z1245 57),(R u110 Z2375 110),Z3514⟩,⟨Z621,Z1533,(R Z2670 u51 51),Z3754⟩,⟨Z899,(R u101 (R u65 Z1704 65) 101),Z2856,Z3918⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4019,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1131 21),(R u101 Z1996 101),(R (R Z3288 u48 48) u62 62)⟩,⟨⟨Z404,Z4110,Z404,Z404⟩,(R Z1336 u122 122),(R u112 (R u110 Z2465 110) 112),Z3577⟩,⟨(R Z749 u11 11),Z1557,Z2689,Z3816⟩,⟨Z944,(R u43 Z1774 43),(R Z2910 u128 128),(R Z3938 u62 62)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4038,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1188,(R u112 Z2052 112),Z3372⟩,⟨⟨(R u42 Z475 42),(R Z4153 u51 51),(R u42 Z475 42),(R u42 Z475 42)⟩,Z1436,Z2560,Z3635⟩,⟨(R Z799 u48 48),Z1589,(R u101 (R u85 Z2746 85) 101),Z3859⟩,⟨(R Z1014 u28 28),(R Z1843 u44 44),(R u121 Z3027 121),Z3958⟩⟩,⟨⟨⟨Z175,(R Z4061 u91 91),Z175,Z175⟩,Z1217,(R (R (R u43 (R (R Z2194 u11 11) u41 41) 43) u44 44) u59 59),Z3470⟩,⟨(R (R Z564 u91 91) u107 107),(R u85 Z1475 85),Z2642,Z3665⟩,⟨(R u112 Z822 112),Z1633,Z2803,Z3892⟩,⟨Z1041,(R u37 Z1879 37),(R u57 Z3118 57),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4007,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1082 21),Z1958,(R Z3236 u59 59)⟩,⟨⟨Z344,Z4094,Z344,Z344⟩,(R u121 Z1268 121),(R u43 Z2395 43),Z3521⟩,⟨Z647,Z1539,Z2677,Z3767⟩,⟨Z908,(R u42 Z1727 42),Z2881,Z3922⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4026,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1144 21),Z2009,Z3321⟩,⟨⟨(R (R Z429 u11 11) u41 41),(R Z4141 u51 51),(R (R Z429 u11 11) u41 41),(R (R Z429 u11 11) u41 41)⟩,(R Z1340 u122 122),(R u112 (R u110 Z2474 110) 112),Z3598⟩,⟨Z774,Z1562,Z2693,Z3824⟩,⟨Z969,(R Z1813 u107 107),(R u57 Z2927 57),Z3942⟩⟩,⟨⟨⟨Z150,Z4045,Z150,Z150⟩,Z1194,(R u112 Z2057 112),Z3410⟩,⟨⟨Z480,Z4157,Z480,Z480⟩,Z1440,(R Z2567 u58 58),Z3645⟩,⟨(R u112 Z807 112),(R Z1601 u91 91),Z2769,Z3863⟩,⟨Z1020,Z1849,(R (R (R Z3074 u28 28) u58 58) u59 59),Z3962⟩⟩,⟨⟨⟨Z182,Z4065,Z182,Z182⟩,Z1222,Z2269,Z3491⟩,⟨(R (R (R Z589 u11 11) u28 28) u44 44),Z1500,Z2646,Z3707⟩,⟨(R u21 (R u1 Z842 1) 21),Z1653,Z2815,Z3900⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1892 101),(R u121 Z3138 121),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4011,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1104 85),(R u37 Z1972 37),(R Z3260 u128 128)⟩,⟨⟨Z353,Z4098,Z353,Z353⟩,Z1305,(R Z2406 u48 48),Z3545⟩,⟨Z677,Z1543,Z2681,Z3776⟩,⟨Z924,Z1735,Z2888,Z3927⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4030,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1159 85),Z2030,Z3327⟩,⟨⟨Z459,Z4145,Z459,Z459⟩,(R (R (R Z1365 u11 11) u28 28) u59 59),(R Z2511 u51 51),Z3613⟩,⟨Z780,Z1569,Z2700,Z3829⟩,⟨(R Z988 u91 91),Z1819,(R u121 Z2937 121),Z3946⟩⟩,⟨⟨⟨Z157,Z4049,Z157,Z157⟩,Z1200,(R (R (R (R u42 (R Z2138 u41 41) 42) u44 44) u46 46) u58 58),Z3433⟩,⟨⟨Z496,Z4161,Z496,Z496⟩,(R Z1445 u91 91),(R Z2591 u122 122),Z3652⟩,⟨Z811,Z1614,Z2791,Z3871⟩,⟨Z1028,Z1866,Z3087,Z3966⟩⟩,⟨⟨⟨Z186,(R Z4072 u51 51),Z186,Z186⟩,Z1227,(R u110 (R u101 Z2304 101) 110),Z3498⟩,⟨Z601,Z1512,Z2660,Z3715⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1657 u128 128),Z2838,Z3905⟩,⟨(R u85 Z1064 85),(R u101 (R Z1904 u69 69) 101),(R u110 Z3194 110),(R Z3986 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3993,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1073 85),(R u37 Z1912 37),Z3221⟩,⟨⟨(R Z298 u69 69),(R Z4077 u62 62),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1235,(R u112 (R u110 Z2369 110) 112),Z3508⟩,⟨Z615,Z1529,Z2665,Z3722⟩,⟨Z896,(R u101 (R u65 Z1692 65) 101),Z2849,Z3915⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4016,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1111 85),(R u101 Z1986 101),Z3271⟩,⟨⟨Z400,(R Z4107 u51 51),Z400,Z400⟩,(R (R Z1314 u28 28) u58 58),(R u112 Z2418 112),Z3570⟩,⟨Z724,Z1550,Z2686,Z3800⟩,⟨Z932,(R Z1763 u106 106),(R Z2907 u128 128),Z3935⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4035,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1170 85),(R u112 Z2048 112),Z3339⟩,⟨⟨Z471,(R Z4150 u51 51),Z471,Z471⟩,Z1433,Z2547,Z3619⟩,⟨Z789,Z1583,(R u101 (R u85 Z2736 85) 101),Z3840⟩,⟨Z999,Z1834,(R u121 Z2943 121),Z3955⟩⟩,⟨⟨⟨Z162,(R (R Z4058 u51 51) u91 91),Z162,Z162⟩,Z1214,(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3446⟩,⟨⟨Z539,Z4166,Z539,Z539⟩,(R u21 Z1456 21),Z2639,Z3660⟩,⟨(R u112 Z819 112),Z1630,Z2796,Z3882⟩,⟨Z1038,(R u37 Z1873 37),(R (R Z3104 u122 122) u128 128),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4003 u51 51),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1078 21),(R u101 Z1937 101),(R Z3232 u59 59)⟩,⟨⟨Z331,(R Z4090 u51 51),Z331,Z331⟩,(R u57 Z1248 57),(R u110 (R Z2380 u106 106) 110),Z3515⟩,⟨Z622,Z1536,Z2674,Z3756⟩,⟨Z901,Z1712,Z2858,Z3919⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4020,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1133 21),(R u101 Z1998 101),Z3317⟩,⟨⟨Z405,Z4111,Z405,Z405⟩,(R Z1337 u122 122),(R u112 Z2468 112),Z3578⟩,⟨Z764,Z1558,Z2690,Z3820⟩,⟨(R Z959 u51 51),(R Z1788 u51 51),(R Z2911 u128 128),Z3939⟩⟩,⟨⟨⟨Z141,Z4042,Z141,Z141⟩,Z1189,(R u112 Z2054 112),Z3384⟩,⟨⟨(R u42 Z477 42),Z4154,(R u42 Z477 42),(R u42 Z477 42)⟩,Z1437,(R Z2562 u58 58),Z3641⟩,⟨(R Z800 u48 48),Z1595,Z2753,Z3860⟩,⟨(R Z1015 u28 28),(R Z1844 u44 44),(R u121 Z3036 121),(R Z3959 u62 62)⟩⟩,⟨⟨⟨Z176,(R Z4062 u91 91),Z176,Z176⟩,Z1218,(R u112 Z2266 112),Z3472⟩,⟨Z565,(R u85 Z1481 85),Z2643,Z3668⟩,⟨(R u112 Z823 112),Z1634,Z2804,Z3895⟩,⟨(R u21 Z1044 21),(R u37 Z1885 37),(R Z3129 u62 62),(R Z3979 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4008,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1083 21),(R u37 Z1960 37),(R Z3237 u59 59)⟩,⟨⟨Z346,Z4095,Z346,Z346⟩,(R u121 Z1271 121),(R u43 Z2399 43),Z3522⟩,⟨Z657,Z1540,Z2678,Z3769⟩,⟨Z920,(R u42 Z1729 42),Z2882,Z3923⟩⟩,⟨⟨⟨Z88,(R Z4027 u51 51),Z88,Z88⟩,(R u85 Z1156 85),Z2011,Z3322⟩,⟨⟨(R u65 Z434 65),Z4142,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1352,(R u112 (R u110 Z2476 110) 112),Z3608⟩,⟨Z775,Z1563,Z2695,Z3825⟩,⟨Z972,(R Z1815 u107 107),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3943⟩⟩,⟨⟨⟨Z151,Z4046,Z151,Z151⟩,Z1195,Z2060,Z3412⟩,⟨⟨Z486,(R Z4158 u62 62),Z486,Z486⟩,(R Z1441 u91 91),Z2580,Z3647⟩,⟨Z808,Z1606,(R Z2777 u62 62),Z3864⟩,⟨Z1022,Z1852,(R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59),Z3963⟩⟩,⟨⟨⟨Z183,Z4066,Z183,Z183⟩,Z1223,(R (R Z2273 u106 106) u107 107),Z3493⟩,⟨(R (R (R Z590 u11 11) u28 28) u44 44),Z1501,Z2647,Z3708⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1654 u128 128),(R Z2829 u51 51),Z3901⟩,⟨(R u85 Z1060 85),(R u101 Z1895 101),(R u121 Z3143 121),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4012,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1105 85),(R u37 Z1973 37),(R Z3261 u128 128)⟩,⟨⟨Z374,(R Z4099 u62 62),Z374,Z374⟩,(R (R Z1310 u28 28) u58 58),(R u112 Z2411 112),Z3559⟩,⟨Z683,Z1544,Z2682,Z3780⟩,⟨Z925,Z1750,Z2889,Z3928⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4031,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1166 85),(R u112 Z2042 112),Z3328⟩,⟨⟨Z462,(R Z4146 u62 62),Z462,Z462⟩,(R (R (R Z1366 u11 11) u28 28) u59 59),(R u121 Z2516 121),Z3614⟩,⟨Z782,Z1571,(R u37 (R u21 Z2710 21) 37),Z3830⟩,⟨Z989,Z1821,(R u121 Z2938 121),Z3948⟩⟩,⟨⟨⟨Z158,(R Z4050 u91 91),Z158,Z158⟩,Z1201,(R (R (R u42 (R Z2139 u41 41) 42) u44 44) u46 46),Z3434⟩,⟨⟨Z497,Z4162,Z497,Z497⟩,Z1447,(R Z2592 u122 122),Z3653⟩,⟨(R u112 Z812 112),Z1622,Z2792,Z3872⟩,⟨Z1031,Z1867,(R (R Z3099 u122 122) u128 128),Z3968⟩⟩,⟨⟨⟨Z187,Z4073,Z187,Z187⟩,Z1228,(R u110 (R u101 Z2307 101) 110),Z3500⟩,⟨Z611,Z1514,Z2661,Z3716⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1658 u128 128),Z2839,Z3906⟩,⟨(R u85 Z1065 85),Z1905,(R u110 Z3204 110),Z3987⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
