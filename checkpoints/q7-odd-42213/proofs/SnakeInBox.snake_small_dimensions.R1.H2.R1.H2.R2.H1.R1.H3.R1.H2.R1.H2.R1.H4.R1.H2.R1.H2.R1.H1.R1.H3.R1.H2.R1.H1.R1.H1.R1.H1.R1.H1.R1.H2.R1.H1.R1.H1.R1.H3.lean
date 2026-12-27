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
private def s1227000 : Store4 := (node (node (node (node (node (lf 57349) (lf 97318524493969) (lf 14966972575) (lf 3326269)) (node (lf 82209907356971112272592904) (lf 106115557187765) (lf 136904835670185) (lf 3342701)) (node (lf 35736342749213) (lf 6778626117) (lf 17114800375) (lf 17046683672)) (node (lf 483373) (lf 100949364644900102929432590) (lf 3178761) (lf 1884214))) (node (node (lf 4630683653) (lf 12550840499) (lf 59930162520133) (lf 3293511)) (node (lf 1677893637) (lf 35738356244535) (lf 139104396091597) (lf 3252619)) (node (lf 417827) (lf 1646665) (lf 8255135803) (lf 98966650126366)) (node (lf 3020201997) (lf 132505178595529) (lf 3293467) (lf 1884355))) (node (node (lf 13355786375) (lf 3691405351) (lf 9076843046387410583718) (lf 3293521)) (node (lf 1677893641) (lf 140200686117023) (lf 132507191861423) (lf 3408255)) (node (lf 125905692598437) (lf 12175328519692063703106) (lf 69827243663455) (lf 13423108168)) (node (lf 7449485359) (lf 778311) (lf 3375401) (lf 136354743648356))) (node (node (lf 110512261111943) (lf 8254873627) (lf 128108608659657) (lf 3277149)) (node (lf 51131384569877) (lf 11806492703664571285536) (lf 1085498367919587504) (lf 286744)) (node (lf 1384489) (lf 14027432133) (lf 70927023743041) (lf 139649252048936)) (node (lf 1450033) (lf 1567303803656044572) (lf 3375413) (lf 17047715966)))) (node (node (node (lf 1335429) (lf 106114751766697) (lf 14967054497) (lf 3375425)) (node (lf 7674638256168252850316) (lf 139100906021021) (lf 909419) (lf 3309935)) (node (lf 35736342700049) (lf 125907840344261) (lf 206716776947816) (lf 98966515908636)) (node (lf 10994736881380318609442) (lf 16040714439) (lf 3244301) (lf 16643981366))) (node (node (lf 11074117765) (lf 29140480991253) (lf 13134568226422340206628) (lf 3424585)) (node (lf 3556941829) (lf 35738356211743) (lf 8855504637150434525356) (lf 3449251)) (node (lf 1466531) (lf 12101532530700077023300) (lf 16980598971) (lf 125354929586206)) (node (lf 90673421238059478307602444) (lf 16174948557) (lf 3211553) (lf 125357748158536))) (node (node (lf 40134925950983) (lf 136902151184565) (lf 66528037642341) (lf 3424597)) (node (lf 10404369013426501148690) (lf 1144019871287689390) (lf 140203773255855) (lf 3342721)) (node (lf 125906229436549) (lf 1925327) (lf 14093889002893577404478) (lf 16107462768)) (node (lf 4228243471) (lf 1794139) (lf 3522857) (lf 16108011632))) (node (node (lf 9887797121271134789636) (lf 12819325083) (lf 132506789404841) (lf 3244383)) (node (lf 85837127663781805736280076) (lf 869298094524989600) (lf 1007715) (lf 442392)) (node (lf 26940786647049) (lf 15906480325) (lf 3187075) (lf 125356405981236)) (node (lf 35737416622097) (lf 16980353181) (lf 3522869) (lf 35737416622097)))) (node (node (node (lf 1597587) (lf 132503030800529) (lf 122060556402848) (lf 3522881)) (node (lf 221203) (lf 106115557073053) (lf 1958123) (lf 3441009)) (node (lf 10625612834976808763408) (lf 5302198343) (lf 136904835801273) (lf 125354795368476)) (node (lf 1532067) (lf 1712209) (lf 3178773) (lf 125357211287616))) (node (node (lf 1105927) (lf 1387137825643986964) (lf 1062977070778040516) (lf 3162443)) (node (lf 204807) (lf 69823350956063) (lf 13503584177088541573198) (lf 3187075)) (node (lf 55528357437477) (lf 128107668971721) (lf 139105000063196) (lf 16912728094)) (node (lf 12684992677) (lf 16174948497) (lf 3178789) (lf 131954818023496))) (node (node (lf 22541666230281) (lf 136352328261812) (lf 66527500738601) (lf 3359063)) (node (lf 981886983818403986) (lf 35738356162593) (lf 1974385) (lf 109960827043856)) (node (lf 30239724216359) (lf 5436448837) (lf 1148555360443678942) (lf 11274731560)) (node (lf 12819243183) (lf 6376087579) (lf 3260715) (lf 16107044971))) (node (node (lf 918828892453707908) (lf 33539064504349) (lf 136905372803301) (lf 3228003)) (node (lf 8117414155484147122316) (lf 1614019) (lf 2056439) (lf 13422362648)) (node (lf 10920940892388331913224) (lf 1695823) (lf 3260675) (lf 136351522422836)) (node (lf 62125695672361) (lf 6376087583) (lf 3473719) (lf 62125695672361)))) (node (node (node (lf 2483101701) (lf 3959857203) (lf 1859683) (lf 3260741)) (node (lf 1946329107) (lf 139100905971869) (lf 62129722662957) (lf 3539313)) (node (lf 12953329823) (lf 113812943986823) (lf 136904768684216) (lf 16912711708)) (node (lf 4094042157) (lf 62127843385361) (lf 3473689) (lf 16913006656))) (node (node (lf 319495) (lf 846777897163571348) (lf 1062977070777794724) (lf 3293515)) (node (lf 450591) (lf 106115691405471) (lf 132507192058063) (lf 3342715)) (node (lf 55528894341157) (lf 745549) (lf 139104060407996) (lf 442403)) (node (lf 15906218125) (lf 186923151294484) (lf 3211559) (lf 15436906596))) (node (node (lf 79790579942186610048679940) (lf 4094124083) (lf 62129453998121) (lf 3539287)) (node (lf 33537319477269) (lf 11806208975238779502624) (lf 111225344864161882050265136) (lf 16912613392)) (node (lf 96218610196615) (lf 7315497029) (lf 1148553160883421374) (lf 15436415016)) (node (lf 16040452263) (lf 9224371956933029675162) (lf 3522863) (lf 17046683755))) (node (node (lf 96217938911367) (lf 33538661785629) (lf 136904835899561) (lf 3457381)) (node (lf 999903581619609754) (lf 1613893) (lf 2056371) (lf 1925144)) (node (lf 8560118009301034123428) (lf 7449731143) (lf 3416479) (lf 548918)) (node (lf 62125695639569) (lf 12913288357382577569822) (lf 3178813) (lf 62125695639569))))) (node (node (node (node (lf 9518817198302440767492) (lf 132503030849705) (lf 17114587295) (lf 3244351)) (node (lf 82209907429028706310520840) (lf 106115557187741) (lf 9150666052579047833768) (lf 3211631)) (node (lf 18143888220177) (lf 5167947781) (lf 16712130791) (lf 86871887822876)) (node (lf 876589) (lf 14027448519) (lf 3211529) (lf 876598))) (node (node (lf 4630814725) (lf 12148170899) (lf 55531981545509) (lf 3342663)) (node (lf 3556974613) (lf 35738356244511) (lf 139104396091565) (lf 3375481)) (node (lf 811043) (lf 44535120453701) (lf 13946306040904549089338) (lf 10603642910)) (node (lf 7315234853) (lf 16174948559) (lf 3440925) (lf 16107724912))) (node (node (lf 13356032135) (lf 4228309031) (lf 9076870068535266164902) (lf 3342673)) (node (lf 2214797321) (lf 140200551866527) (lf 140203773452495) (lf 3441023)) (node (lf 125906229469349) (lf 1695949) (lf 69827243532351) (lf 15302156388)) (node (lf 4228243495) (lf 22952001606) (lf 3408169) (lf 16913301604))) (node (node (lf 110512261177481) (lf 94905178124558541550665754) (lf 128108608659625) (lf 3293533)) (node (lf 51131384569869) (lf 869299194305118368) (lf 1085498367919390896) (lf 1335320)) (node (lf 26940786663461) (lf 14832771277) (lf 70926621089857) (lf 12080037940)) (node (lf 35737416622121) (lf 16980353243) (lf 3391797) (lf 35737416622121)))) (node (node (node (lf 1597573) (lf 132503030833321) (lf 14832836817) (lf 3408193)) (node (lf 7674638256168252850312) (lf 106115557138605) (lf 876643) (lf 3342703)) (node (lf 10625473221738958618640) (lf 125907571875973) (lf 206716776947816) (lf 10469425180)) (node (lf 1433773) (lf 13893165199) (lf 3211535) (lf 2064438))) (node (node (lf 13221601413) (lf 33538661720085) (lf 13134550210374361710628) (lf 3457353)) (node (lf 83417800140907063963435012) (lf 69823350956087) (lf 1957999) (lf 3473785)) (node (lf 1859747) (lf 12101532526851584983048) (lf 17114816699) (lf 15436333086)) (node (lf 11879686309) (lf 14027432081) (lf 3244321) (lf 15436677192))) (node (node (lf 22541666164741) (lf 136901614280873) (lf 62129454227529) (lf 3473749)) (node (lf 87421711769747) (lf 1581121) (lf 8855513644349823500462) (lf 9663873040)) (node (lf 6641602578041397330052) (lf 1925339) (lf 14093889002893577273406) (lf 2064547)) (node (lf 7449600047) (lf 6376104027) (lf 3162411) (lf 16644882552))) (node (node (lf 86321394720901) (lf 1548349) (lf 136904835915977) (lf 3318163)) (node (lf 85837127663781805736230924) (lf 565315) (lf 1007667) (lf 12885426200)) (node (lf 10920940892388331929636) (lf 13758931085) (lf 3195139) (lf 15436513332)) (node (lf 62126769446959) (lf 139103053652125) (lf 3359031) (lf 62126769446959)))) (node (node (node (lf 873787397950718084) (lf 132504104607889) (lf 122060556337312) (lf 3547567)) (node (lf 417811) (lf 139101174472877) (lf 2056427) (lf 3457393)) (node (lf 106113677910173) (lf 4899528711) (lf 136905708339416) (lf 15436316700)) (node (lf 1053944579064430754) (lf 62127843434569) (lf 3211543) (lf 15436611648))) (node (node (lf 73735) (lf 1387141674136010772) (lf 1062977070778040484) (lf 3195211)) (node (lf 450585) (lf 69823216705591) (lf 13503521126143666798638) (lf 3219847)) (node (lf 29139809902597) (lf 119311039013001) (lf 139105000063164) (lf 139648580960286)) (node (lf 11611185293) (lf 119860928987282) (lf 3309861) (lf 136352864600136))) (node (node (lf 40133852274697) (lf 136351858458792) (lf 57731139051561) (lf 3408215)) (node (lf 981886983952621714) (lf 35738221944865) (lf 62129722499121) (lf 125353990062096)) (node (lf 10846892702916925472774) (lf 6241787981) (lf 1148555360443678910) (lf 11274838056)) (node (lf 16040468655) (lf 8255135771) (lf 3309867) (lf 16108052592))) (node (node (lf 9961593105864873598982) (lf 35738221977645) (lf 132506789388489) (lf 3309923)) (node (lf 8117414157133615890572) (lf 1630403) (lf 2023651) (lf 15301640216)) (node (lf 101716168335525) (lf 5436465223) (lf 3293443) (lf 16912908340)) (node (lf 62126769446957) (lf 8523604047) (lf 3506487) (lf 62126769446957)))) (node (node (node (lf 4630585349) (lf 3557187603) (lf 13060772240729089523746) (lf 3293509)) (node (lf 3556941843) (lf 139100905906333) (lf 13429734148749316948012) (lf 3359091)) (node (lf 12953329821) (lf 127007083520135) (lf 2056315) (lf 139648446742556)) (node (lf 3288702989) (lf 12396576851988690042896) (lf 3522841) (lf 139650862661696))) (node (node (lf 581639) (lf 846776247694688404) (lf 9076870068535266394310) (lf 3342667)) (node (lf 450567) (lf 140200686117051) (lf 132507192058031) (lf 3416479)) (node (lf 55528894275589) (lf 745551) (lf 2089087) (lf 1335350)) (node (lf 1433647) (lf 22817767444) (lf 3227943) (lf 15301697636))) (node (node (lf 79791760533807327459983364) (lf 8254890043) (lf 66527500509225) (lf 3178845)) (node (lf 51129505521685) (lf 11806492703664705601584) (lf 111225898279995991730552880) (lf 139647641436176)) (node (lf 127005338443943) (lf 5167947789) (lf 9408965512754617893054) (lf 131952670539816)) (node (lf 12819226767) (lf 1810525) (lf 3244337) (lf 17047576702))) (node (node (lf 113810124955783) (lf 11658630518499585654812) (lf 128108474212521) (lf 3506533)) (node (lf 8191210140627843104910) (lf 5167980613) (lf 1859795) (lf 16107044888)) (node (lf 8560081976655523119240) (lf 5302181903) (lf 3514795) (lf 1597494)) (node (lf 62126769446929) (lf 17114587355) (lf 3244349) (lf 62126769446929))))) (node (node (node (node (lf 1106053) (lf 132504104607919) (lf 14967087321) (lf 3326271)) (node (lf 82209907429036952849072140) (lf 139101174472891) (lf 9150666052578913616040) (lf 3244399)) (node (lf 35736342732825) (lf 6778560517) (lf 17114783975) (lf 10940022812)) (node (lf 483375) (lf 14966989007) (lf 3326217) (lf 1925174))) (node (node (lf 9463472261) (lf 1482805) (lf 57731139018789) (lf 3375433)) (node (lf 1946329093) (lf 69823350956091) (lf 139104127590605) (lf 3408249)) (node (lf 1351843) (lf 40136939708425) (lf 17114833147) (lf 13087522846)) (node (lf 4094009357) (lf 14027448465) (lf 3522845) (lf 17046683715))) (node (node (lf 891803995215036551) (lf 1396149973036711974) (lf 9076870067985174806694) (lf 3375445)) (node (lf 1261025489527668744) (lf 140200551768223) (lf 140203773452463) (lf 3473791)) (node (lf 125905424130181) (lf 1925325) (lf 69826438225983) (lf 1884323)) (node (lf 3154436111) (lf 16711885001) (lf 3424553) (lf 139653278580836))) (node (node (lf 1155085) (lf 12819341499) (lf 136905372803303) (lf 3342685)) (node (lf 85835946946058649289785356) (lf 869299194305052832) (lf 1085498367650955440) (lf 11274616856)) (node (lf 22542605918217) (lf 15906513101) (lf 1729453183866896448) (lf 105565196386356)) (node (lf 26941189333009) (lf 139103053766813) (lf 3473717) (lf 26941189333009)))) (node (node (node (lf 1597575) (lf 132504104607917) (lf 14832836769) (lf 3440961)) (node (lf 7674638256168252833928) (lf 106115557138589) (lf 1007723) (lf 3375473)) (node (lf 10625612834976808796184) (lf 918844288368394372) (lf 25233981561) (lf 105563585773596)) (node (lf 1532077) (lf 16040845519) (lf 3244303) (lf 17046683702))) (node (node (lf 11074183301) (lf 1387141674136125476) (lf 13134568226422339960868) (lf 3490121)) (node (lf 204819) (lf 35738356146207) (lf 69826572574799) (lf 3506553)) (node (lf 1351717) (lf 12101532530700077023240) (lf 139105067049149) (lf 10604077086)) (node (lf 12685025453) (lf 16174948553) (lf 3277089) (lf 13422649416))) (node (node (lf 40133852209157) (lf 136902151184553) (lf 62129454227497) (lf 3490133)) (node (lf 102815008792731) (lf 35738356260913) (lf 9372026984762365821102) (lf 9664118800)) (node (lf 8412490009117514285188) (lf 1053962173398220994) (lf 14093889002892771967038) (lf 17046986878)) (node (lf 91277957943850287122137102) (lf 8255152219) (lf 3195179) (lf 2064614))) (node (node (lf 112710479126669) (lf 35738222026805) (lf 136904835915945) (lf 3342687)) (node (lf 8117288054694580748428) (lf 581699) (lf 811059) (lf 548888)) (node (lf 10920940888539839889416) (lf 15906611405) (lf 3227907) (lf 12080472116)) (node (lf 35737416605737) (lf 1826911) (lf 3408183) (lf 35737416605737)))) (node (node (node (lf 1089541) (lf 1466419) (lf 122060287901856) (lf 3178821)) (node (lf 1220629) (lf 139101174472861) (lf 1941613) (lf 3482023)) (node (lf 10805829789) (lf 12027628456416746422278) (lf 136905708339384) (lf 131951865233436)) (node (lf 1417261) (lf 62127843418185) (lf 3277079) (lf 12885778496))) (node (node (lf 2617319431) (lf 103916265447589) (lf 1044961022799544484) (lf 3244363)) (node (lf 253971) (lf 69823216672815) (lf 13503584176538449985582) (lf 3277179)) (node (lf 55528894308389) (lf 8560226109437932765320) (lf 139104999932092) (lf 11275624488)) (node (lf 15906218149) (lf 6241689621) (lf 3326245) (lf 16913072200))) (node (node (lf 40134926016521) (lf 136352328261800) (lf 66528037642313) (lf 3424599)) (node (lf 1286173) (lf 70922862567473) (lf 111225898279995991999184976) (lf 15436218384)) (node (lf 10846928731713944436742) (lf 7315529805) (lf 1148555360443547838) (lf 109962437656616)) (node (lf 12819226791) (lf 14967087323) (lf 3326251) (lf 2064491))) (node (node (lf 87420906365063) (lf 35738221977629) (lf 132506789388457) (lf 3342691)) (node (lf 122606352326811) (lf 1728707) (lf 2023603) (lf 1884184)) (node (lf 101716705222823) (lf 6376005711) (lf 3326211) (lf 139650057355316)) (node (lf 35737416572945) (lf 6375989279) (lf 3522871) (lf 35737416572945)))) (node (node (node (lf 4630618117) (lf 3959873587) (lf 15504023779) (lf 3211591)) (node (lf 1946361877) (lf 7084401006900703232156) (lf 13429720636300764741676) (lf 3391859)) (node (lf 303139) (lf 127007486173319) (lf 8523833435) (lf 10940039198)) (node (lf 7315267629) (lf 12396716465226540220432) (lf 3244315) (lf 13422362691))) (node (node (lf 4765048839) (lf 846777897163456660) (lf 9076870068535266394278) (lf 3359055)) (node (lf 10256632915856673882118) (lf 106115691307167) (lf 140203907735759) (lf 3359103)) (node (lf 88255274378863047984037892) (lf 876623) (lf 70927023824991) (lf 12886237248)) (node (lf 3288719399) (lf 22817570836) (lf 3309863) (lf 15772450916))) (node (node (lf 79791760605864921497911300) (lf 4228341787) (lf 132506789404901) (lf 3195229)) (node (lf 51131384602653) (lf 11806492703664705601568) (lf 111225898279994892218925104) (lf 10469212184)) (node (lf 127004935774343) (lf 7315628109) (lf 70927023808625) (lf 136350717116456)) (node (lf 16040583343) (lf 6241869853) (lf 3277107) (lf 16913399920))) (node (node (lf 113811198828687) (lf 11658617006051033448476) (lf 136905372803241) (lf 3244397)) (node (lf 999903581619609742) (lf 6778593349) (lf 1859763) (lf 16643981336)) (node (lf 8560118005452542083208) (lf 7449862223) (lf 3547567) (lf 13422362678)) (node (lf 91882494649641645491191824) (lf 14967070879) (lf 3277117) (lf 91882494649641645491191824))))) (node (node (node (node (lf 1204357) (lf 132503030849681) (lf 14967054545) (lf 3350935)) (node (lf 7674638247921714299016) (lf 139100906021045) (lf 893035) (lf 3285391)) (node (lf 35736342732817) (lf 97926681079912863791333380) (lf 2039929) (lf 92369446043676)) (node (lf 876603) (lf 14966972615) (lf 3178765) (lf 16107044918))) (node (node (lf 13221568645) (lf 33538661834789) (lf 13134568226422340206660) (lf 3408201)) (node (lf 3557007381) (lf 35738356211759) (lf 139104127590573) (lf 3424633)) (node (lf 1368227) (lf 44535120453641) (lf 16980599003) (lf 109961766567966)) (node (lf 7315365933) (lf 14027432137) (lf 3178785) (lf 17047249022))) (node (node (lf 1122313) (lf 106115288703145) (lf 1908841) (lf 3391829)) (node (lf 10404368998033204142098) (lf 864796144299262110) (lf 131407143362735) (lf 3539327)) (node (lf 125906229502117) (lf 1794255) (lf 14093889002893577404510) (lf 1925283)) (node (lf 7449468967) (lf 16644776136) (lf 3457321) (lf 1884267))) (node (node (lf 9887797121270329483268) (lf 12685107355) (lf 132506789404873) (lf 3211615)) (node (lf 85837127663781805736280084) (lf 869299194036617376) (lf 1085497268139327664) (lf 12080021528)) (node (lf 26940786663433) (lf 14832738501) (lf 3162371) (lf 109963242962996)) (node (lf 62125695688745) (lf 16980353229) (lf 3506485) (lf 62125695688745)))) (node (node (node (lf 1335443) (lf 132504104607913) (lf 999920078052524192) (lf 3473729)) (node (lf 172051) (lf 139101174472885) (lf 1941739) (lf 3408241)) (node (lf 10625612834976808796176) (lf 1630279) (lf 25233924200) (lf 109961632350236)) (node (lf 1532079) (lf 16040714383) (lf 3522833) (lf 109964048269376))) (node (node (lf 13221798021) (lf 1387141674136125460) (lf 130307766132901) (lf 3539273)) (node (lf 253977) (lf 69823350956079) (lf 69826572574767) (lf 3539321)) (node (lf 29140078370853) (lf 12101532530700077006856) (lf 139104127525053) (lf 131951999451166)) (node (lf 15906250925) (lf 14027399313) (lf 3326241) (lf 15772221512))) (node (node (lf 40134925950981) (lf 105565532881064) (lf 66527500738633) (lf 3539285)) (node (lf 120407194837147) (lf 35738356260897) (lf 9372022478413690945710) (lf 105562780467216)) (node (lf 1368103) (lf 1679437) (lf 14093884496544365527102) (lf 98967321215016)) (node (lf 11879702695) (lf 8255168603) (lf 3244331) (lf 17047535742))) (node (node (lf 918828891648401540) (lf 35738222026781) (lf 128108608430249) (lf 3514795)) (node (lf 8117414157133615939732) (lf 811075) (lf 203417839222834) (lf 1597464)) (node (lf 10920940892388331929608) (lf 15906480269) (lf 3252619) (lf 131953475846196)) (node (lf 26941055115281) (lf 8523604059) (lf 3424567) (lf 26941055115281)))) (node (node (node (lf 1409359877) (lf 3691421747) (lf 120960776274080) (lf 3227973)) (node (lf 1677893651) (lf 139100905971885) (lf 62129722662989) (lf 3506545)) (node (lf 10805829777) (lf 127007486189767) (lf 136905708208312) (lf 136349911810076)) (node (lf 3288703013) (lf 44535388905489) (lf 3408153) (lf 131954281152576))) (node (node (lf 4764803079) (lf 846777897163571364) (lf 1062975421309026468) (lf 3260747)) (node (lf 450579) (lf 96111964126363120197550110) (lf 140203907735783) (lf 3309947)) (node (lf 55528088969221) (lf 647245) (lf 1139548160517701820) (lf 12080930868)) (node (lf 15906349229) (lf 22817767492) (lf 3162407) (lf 139651399532616))) (node (node (lf 40134926082057) (lf 4228358203) (lf 66528037642281) (lf 3490135)) (node (lf 18143888236565) (lf 70922862469153) (lf 111225898279995991999184944) (lf 9664552976)) (node (lf 10846928735012479320070) (lf 6241755205) (lf 1148555359906676926) (lf 125355600674856)) (node (lf 11745419407) (lf 14832853203) (lf 3522861) (lf 2064619))) (node (node (lf 96217938927759) (lf 35738221912093) (lf 136904835899593) (lf 3391845)) (node (lf 999887088878043278) (lf 1859779) (lf 2056419) (lf 876568)) (node (lf 101716705222821) (lf 6375989319) (lf 3350935) (lf 12885426230)) (node (lf 62126769446953) (lf 8523603999) (lf 3359035) (lf 62126769446953)))) (node (node (node (lf 2483200005) (lf 92484965266054652776169490) (lf 1876069) (lf 3227975)) (node (lf 29138736029701) (lf 1564735) (lf 139104396091621) (lf 3424627)) (node (lf 319523) (lf 927851487757353094) (lf 8523833403) (lf 92369580261406)) (node (lf 4094009381) (lf 14027448521) (lf 3277083) (lf 15302418532))) (node (node (lf 11208302727) (lf 4228309043) (lf 8781695141208057757862) (lf 3211601)) (node (lf 2214797333) (lf 140200686117039) (lf 140203907735727) (lf 3383707)) (node (lf 88255274414894044026257412) (lf 876635) (lf 70927023824959) (lf 1597603)) (node (lf 4228259887) (lf 186923151294484) (lf 3326247) (lf 131956697071716))) (node (node (lf 79791760605869319544422404) (lf 8254906427) (lf 136904835916005) (lf 3244381)) (node (lf 51129237020685) (lf 11806492703664705503264) (lf 1085498367919587536) (lf 10603446296)) (node (lf 783718705347707014) (lf 6241755149) (lf 70927023808577) (lf 16912810024)) (node (lf 16040452239) (lf 6241755165) (lf 3309875) (lf 139654083887216))) (node (node (lf 927837190414786694) (lf 11658630518499183001628) (lf 132506789159081) (lf 3309933)) (node (lf 1318945) (lf 4899512325) (lf 1126035161941164210) (lf 2064408)) (node (lf 385069) (lf 6375989263) (lf 3383707) (lf 15301640246)) (node (lf 106114751783081) (lf 17114587343) (lf 3309885) (lf 106114751783081))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb72291c48d0a45 0x64a3f1c1010552 0x19da15dc2bb057e 0x28c11742bf8d76) (w 0x1f9635f86508cef 0x1afc2f547e78c4a 0xad40a882448fd3 0x16c42e7813d0312)) (q (w 0x159c2b685690ade 0xff41a647eb8006 0x1afc35e47ed8802 0x1dcc24f87688fdf) (w 0x13c429847f18ede 0xae415e81928fe7 0x1bf41e286f08573 0x1fde29285348feb))) (q (q (w 0xee432886bf0c89 0x1aec30546518786 0x1fee14787f68ff3 0x15fe2bf869b09dd) (w 0x14d234dc55f0a95 0x64a3fec525052e 0x1aec32347ff858a 0x1fe63fc85e29003)) (q (w 0x9861e982610191 0x1b94375824d0df9 0x168c354864887a7 0x1baa075c0eb077e) (w 0x14ca1dfc6e5048e 0xaac2a545a38a4a 0x200e35f86088c93 0x64a402c5930179)))) (q (q (q (w 0x71412248078412 0x83c17448098392 0x20361d684169017 0x1a32407c2170461) (w 0x127c29c48118d7e 0x174c33586389027 0xf0a40ac1890682 0xa3c29a481786f6)) (q (w 0x6242bb85d49033 0x178c35d86a48bab 0x2076407850d1037 0x10aa40fc2c101f9) (w 0xa6429a482189da 0x209629481929047 0x178a413c1ab0325 0x128429c48298d76))) (q (q (w 0x19bc2f343eb87d6 0x20b6118882b8c9a 0x20c610b882f877a 0x20ce33c86950c95) (w 0x1bca41ac42b077a 0x1af241bc6fb0892 0x1fe417048039006 0x1936337864c9073)) (q (w 0x5f241dc24b0a29 0x14e20bec125024e 0x1aa4353483d892a 0x20fe28586a78c1a) (w 0xef4420c8010d49 0x622422c50d1087 0x204435e45d38ba6 0x20461f488228d7b))))) (q (q (q (q (w 0x139a423c3e90db9 0x207a424c4a30416 0x4a40fc1190806 0x8ca38ec71d0e4a) (w 0x1c9609a81f71072 0x170a41cc2ab0489 0x5ac2f1884b8d76 0x4d40fb844d045a)) (q (w 0x15ec32b83c28bc7 0x1aa432a457b8be6 0x195629285508be7 0x91436186a90bdd) (w 0x15436545ef8a96 0x173c350856c8caf 0xa5c0c9484d8006 0x171635485c4909f))) (q (q (w 0x18d2427c287109d 0x1aec31348518d42 0x129421948538c8e 0x215e10b824490ab) (w 0x2166144829b0325 0x3f407b82690591 0xb262bb857484d3 0x15d62bc8647076d)) (q (w 0x15de1db82f90861 0x15e614f851b0a95 0x216e226813502d5 0xb7242ec2ab10ad) (w 0x57a3fcc22f0ff2 0x64a0bac1cf02ea 0x19bc316485f8a56 0x166e2be859a8c5b)))) (q (q (q (w 0xba417382910571 0xbf41db466f8226 0x1c2604e870890c3 0x15b62b7856d0005) (w 0xb922b7c84b0c8d 0xcaa323c1d5039e 0x1df2425c05708a6 0x1722431c77f05fa)) (q (w 0x15f42fa45c98afa 0x21960ad81928beb 0x6222bec57d0bd1 0xbe421a45e9909a) (w 0x173c0c4484d825a 0x219e22987be8b9f 0x64a31ac6350681 0x1a5434948698502))) (q (q (w 0xbf422583288d27 0xf6606783d890d7 0x216a436c2bf0c4d 0x274387485b83ee) (w 0x21c6051823090df 0x1c22315c6950c55 0x214c1de47098146 0x21ce253843290a7)) (q (w 0xa43ac4eb0a95 0x171a2b3c5690ace 0x171e2cc85698d2a 0xeda249c49310bd) (w 0x33c1a6485f85f2 0x21e6292855290ef 0x1c8a0bac12702e9 0x27c062487b815e)))))) (q (q (q (q (q (w 0x156e161855a813f 0x170243ec62510d5 0x156a2f5c5eb0d7e 0xa2c434452b8a56) (w 0x151c35e84d68ab7 0x1bfc059878a90d3 0x22061e2851290ff 0x1e32441c5030a25)) (q (w 0x221e38088858166 0x3f407c838b10ed 0x5aa1c5c2f30fda 0xac42a547ed8b92) (w 0x13b4214487787ee 0x171c06248898462 0x222e02b845902de 0x1c2a446c05702dd))) (q (q (w 0x10bc11b488f813a 0x6ac11b48918a66 0x224e0d7853309f2 0x136a44ac0770115) (w 0x119428a46bd8d7a 0x107422048978a06 0xef244cc50308be 0x144368489b85fa)) (q (w 0x1f5c2ad489d80ae 0xa440c9455b851e 0x100c2aa42838506 0x8840a682368523) (w 0xe24266418d831a 0x1f9e3f3832a8faf 0x136a348c6a90d21 0xe9c20b468d8d1a)))) (q (q (q (w 0xc9c26d43a787ce 0x20ce4198426913f 0x19e2450c4950a65 0x1a4431446798d2a) (w 0xe6419784dd0c53 0x334077469180aa 0x142442083ba8d2b 0x228e22d87aa9083)) (q (w 0x209a452c49f0a65 0x104220482783a2 0x8f411088268083 0x3f2413c2e90472) (w 0xe6419748a787da 0x22ae1d684e49153 0x10f2164c2c90005 0x11443df48ad8a0a))) (q (q (w 0xebc04548af88ae 0x1e1c05c872e9163 0x200e401854c9167 0x1842429c8530655) (w 0x124c2a946118c26 0x46415c82e6916b 0x22e61cc86ca916f 0x22ee14982850325)) (q (w 0x22f628686a705bd 0x15642aa84bf0925 0xd044288616917f 0x158c3ef4617860e) (w 0x115c3d848518abe 0x1ffc45f48c188b6 0x14ae28284b70a56 0x10da3ffc0b90f15))))) (q (q (q (q (w 0x155245fc53109ee 0x124e24981930586 0x209c27c848f0a65 0x209e14782e30472) (w 0x155e2ab84f10ab1 0x156639580b90f01 0x49401481b30299 0x6ce24884ce8053)) (q (w 0xc7a265c4910995 0xbd41d9431f85e6 0xc36178830c85eb 0x13320afc12702bd) (w 0x123c25443b38922 0x536092814c891f 0x1f5a0a5c1250295 0x121c24e44918922))) (q (q (w 0x126e243849a893b 0x55a0aac11f02a9 0x47c0a94157823e 0x486090821e823f) (w 0xc520a9c2eb060d 0x122425a421f85da 0xc5624484b0860f 0x106a254c4890965)) (q (w 0x47409e441b8916 0x4fe08e813e827b 0x1dda258c2971125 0x4541c544b38166) (w 0x6360c8818c8717 0x1a420c8c3f3102d 0x4743f541f983f2 0x12d62b98002823b)))) (q (q (q (w 0xa266c56b0005 0x172c0c440038ae2 0x15ae2e68188899f 0x6a20c4c5d10311) (w 0x17640e641a98bae 0x15c62ee8120839b 0x98a090c5df0241 0x18c41a042638bee)) (q (w 0x172e31983408ae7 0xd022e6c6370681 0x18ec1a045d18c72 0xe0631e83808683) (w 0x106a2ebc6710835 0x19cc20d45d98cea 0x177634e84ee8837 0x148a277c69f09dd))) (q (q (w 0x1ae429145df8d6a 0x148e35b85228bef 0xe02131c6bf04c5 0x1aec2ee43818d7e) (w 0x13be35484ee8bbb 0x163a2d2c6130b49 0x184c0d4458f8c26 0x73630981cc8353)) (q (w 0x133a2dbc6b10b6d 0x1ac42b944cf8d62 0x184e359865c8ae7 0x15aa266c6b30999) (w 0x1acc2e5456b8d66 0x16ee35085ba8b97 0x175a30fc6a10c3d 0x1a1c30c45d78d42))))))) (q (q (q (q (q (q (w 0xe34380028c33 0x17320c4c6870311 0x19ac2d045cd8d0e 0x186e335861a8b43) (w 0x1902310c66b0c41 0x19ac33146318cd6 0x12d633584b48c67 0x18122e8c66b0ba1)) (q (w 0x181c2da46058c0e 0x16fe30385be8b6b 0x18022c2c6070b09 0x181c2d746018c0e) (w 0xbc617880128b5f 0x4a179c2f30025 0x1e7c00942f785ee 0x18de3d380128c0f))) (q (q (w 0x4a31cc7a30025 0x1e84009463b8ef6 0x4e37780128c7b 0xd32008c0110699) (w 0x2c1a646418e7e 0x36006834c8017 0xbda1a6c7470c81 0x48c2ec42f78256)) (q (w 0x106e091841a8bb3 0x181a091c1230bad 0x1d3431b45d78e86 0x18de3a486388c0f) (w 0x18f231cc73b0c75 0x1b8c009463b8e8a 0x7e622c81f88027 0xb8231ec1351111)))) (q (q (q (w 0x4d42164641907e 0x4d4410822c8cbb 0x116c22887a88cc7 0x86c10c85e88cd7) (w 0x20a415f86628bd3 0x14a4105829c8cc7 0x127c29c853109ce 0xffc006467188ea)) (q (w 0x6dc29a467387f6 0x206c1174675891e 0x1a4635382dc8d0f 0x1a762af82b10a1a) (w 0x143a34fc2750c81 0x1a4428546a19086 0x1a4613a869c8a17 0xb1a34ec4b709c1))) (q (q (w 0x149432a855503ba 0x1dfc2248786858f 0x1edc22787c48d53 0x1ca422787268d63) (w 0x1dfc227877c8d67 0x19d633a85308d6b 0x10a2353c6a70a19 0x8da35bc5e50cf2)) (q (w 0x64c0c68221005a 0xba417184b103a2 0xa4079418d904e 0x1ae640083bc83a3) (w 0x14e429a81af1049 0x1afe29285548d77 0x1bbe24a84ab09ad 0x5320c6c28f0319))))) (q (q (q (q (w 0x8dc11c802d036a 0xb629c853509f2 0x31a39fc14f02d5 0x90c0b740918122) (w 0x121c24484d68e8f 0x1e7e04e83ba8ef7 0x19fe2e8867f0939 0x123a3d0c3db1079)) (q (w 0x14d23d1c53306da 0x6242fe47a78a52 0xdac03847d784fa 0x1fae275824486d7) (w 0x205e02b82fd065d 0x1f6c005800d0c0d 0x6fc0e085488c0f 0x123424485489037))) (q (q (w 0x209612a823c9043 0x20f625182b905c9 0x6fc0de87eb1035 0x20fe15982448fd7) (w 0x20fa0cec19d0935 0x122c214483f843a 0x2226147823a9087 0x224e02580a10189)) (q (w 0x10b20cec3550339 0x14e2461c35706ba 0x13e429a483d907a 0x12242a348c58476) (w 0x147c34d4489891a 0x1fec3ec48c7854a 0x109a3eac7d50f2a 0x15c19648c986ba)))) (q (q (q (w 0x210e24388429197 0x175a466c02f05e1 0x175e0058011001a 0x233e09b804b02e1) (w 0x171e06285c702e1 0x20f20e8c1d11049 0x1ebc36887270426 0x84e3da87b10e82)) (q (w 0x10b23d7c1251199 0x122c21347b5825a 0x147c2a4483d890e 0x234625e8654919b) (w 0x234e14b84a30b45 0x174a46ac68b0951 0xb7a46bc1e303da 0xaec45a48039006))) (q (q (w 0x64a45ac20d040a 0x14a4220843b03b2 0x14e429a84a309ee 0x236e294853291b3) (w 0x1eba46ec4bb0885 0xa6446247af801a 0x1f6c008860691bf 0x1f6e22c88668c0f)) (q (w 0x64a433c49909a9 0x8da102c20d040a 0xaea470c129024a 0xa3447048e391a6) (w 0x3431b48e58e0a 0x57a31bc7d30022 0x239e220843b03b2 0x154a474c1dd0995)))))) (q (q (q (q (q (w 0x144a475c4bf058a 0x19341db48ed8a02 0x165405e467b8cf6 0x9403845958006) (w 0x1052012c0890116 0x1fa038c401073e 0xff407c80f703b6 0x127c298407f868e)) (q (w 0x76e0da85a28113 0x22d21a3c69309a9 0x10220ac505096e 0x11243ad403f807e) (w 0x18540a940418eae 0x140c28a48b58ace 0x15d617e857491df 0x1452478c41d0865))) (q (q (w 0x107421848f388e2 0x117c28a48f588be 0x2c416448f78a06 0xe0247cc341015a) (w 0x1f9425683110322 0x23ee24a83468703 0x1fce24f87f311e5 0xb8c2ab81d30505)) (q (w 0x44e33781130582 0x139a47ec5010d7d 0x20cc1de48ff875a 0x240e0fd84da9203) (w 0x202a482c3cb0775 0x20ac117480b848e 0x242625f8556920f 0x242e2ab81df01f9)))) (q (q (q (w 0x10ea486c3b10825 0x12dc2a84317862e 0x29c117490f8a0a 0x244e14a85389223) (w 0x8f248ac8bb0fed 0x143a11ec143048e 0x2cc3bc49178d4a 0xa4c29946ed8dda)) (q (w 0x20423bcc4a70a4a 0x149447549198a4a 0x149416282909237 0x1784117491d8a02) (w 0x1194289491f8afe 0x117c44149218a06 0x249624f84329247 0x1552493c1150821))) (q (q (w 0x1546280855111d2 0x222474c1d309bd 0x114428749298a4a 0x1a9e35382e09257) (w 0x10d246dc49f11b5 0x200448b492d883a 0x241e48383bc922f 0x136a497c2ab05b5)) (q (w 0xa7c07c493183ee 0x24d612485149267 0x229249bc2991025 0x5ba49cc5250532) (w 0x404348493b829e 0x10f41c4831e8d23 0xffc46843898882 0x1ddc05983d291a3))))) (q (q (q (q (w 0x50c1108236927b 0x201e0ff8806846f 0x216425d820309c1 0x141421d493f8a72) (w 0x250e0b2832a9283 0x251625b85050885 0x6c44a3c02f0295 0x252e21989498862)) (q (w 0x127c409853109ee 0x253e14c870c929b 0x254604d80a90591 0x2c00680110025) (w 0x11543e449538df2 0x6dc132819292ab 0x18da132c5350a62 0x8ba31bc7d30016))) (q (q (w 0x8c2ca45e98bd2 0x8bc11982170436 0x2ec25a4595876a 0xe3c26547d38ba6) (w 0xdcc10f495783be 0x13bc361854a92b3 0x245e48b83ba89df 0x1b8639c80b30dc1)) (q (w 0x21e239cc14710e5 0x257625b895b8a0a 0x8da46ec15b11b9 0x110211bc2470502) (w 0xf1428c431b8636 0x217e1ed885e92bf 0x123e1b781b9091d 0x22524b0c3e90a69)))) (q (q (q (w 0xe1420b49638402 0x157c15882dc870b 0x259e28e85dc92cb 0x1e824b4c82b0775) (w 0xbc186496b84d6 0x12841d484e692db 0x25c614a83ea92df 0x48a20dc2ef0835)) (q (w 0xbbc2ec412385de 0x676269819c85df 0x205a269c46911b9 0x121c33f45d988a6) (w 0xe061f983808cff 0x110a234c469127d 0x253221fc43f09e6 0xe4c1c0444388e2))) (q (q (w 0x205e22887b88703 0x24da46ec1351039 0x443d7493787d2 0x228e45187588f5f) (w 0x195e44e86570de1 0x198c430896b0cb9 0x143c3528801057e 0x123c079493f889e)) (q (w 0x1a1c287448f8a72 0x253609d82308d0f 0x8ca45ac6e11169 0x9ac1dd896b9056) (w 0x25ce298853307b6 0x3cc003811501a5 0x1e014814d01e2 0xa629383e51045)))))))) (q (q (q (q (q (q (q (w 0x1baa069c3690a71 0xd9c4b643698966 0x127c3f984310866 0x104c1d683c687cb) (w 0x96412247f38822 0x1ef42eb425984ae 0x128c14b85388baf 0x172c33383f8852f)) (q (w 0x1e963d287d90f7b 0x1b842b385910155 0xf0c1ba832c8157 0x65c09f45918622) (w 0xe161c284108fb3 0x2cc05b80bb0155 0x6f40e384da92eb 0x25e6160829092ef))) (q (q (w 0x1a942be82bf0c79 0x25ee051850f0d5e 0x151a35ec6bd0a99 0x87a4bec51d07de) (w 0xfcc40a497f8c46 0x19da40ac6e107de 0x1b842b346778432 0xe37080028acf)) (q (w 0xb22266c6e10999 0x1b842b642c98dc2 0x12d637084b48adb 0x17522e9c6e10ba5) (w 0x1b842e745d58dc2 0x133e37084ce8b9f 0x6222b5c6e10ad5 0x1b8446b41898dc2)))) (q (q (q (w 0x1f5e37087d691af 0x165247cc6e111f1 0x1b842f445958dc2 0x254637089508bd3) (w 0x1ee2370c6e10fa5 0x47a3e9c46d08f2 0x1f224c0c4b50b7a 0x1b2a4c1c47d08da)) (q (w 0x159c2c0498580c6 0x4f425a85b2930f 0x1e2c28086549313 0xfcc2a6498b8f1a) (w 0x140428187ce931b 0x26461648340931f 0xb7417082a111ad 0x238c4ae86f49327))) (q (q (w 0x254a471c6e30df2 0x21e435f84c307aa 0x168c3fd836d0a0a 0x254a4cac6f5051e) (w 0x25448b499787fe 0x19524ccc4f50476 0xf6c4cc83e3132e 0x168c0da87fb06da)) (q (w 0x238c37d8449051e 0x265415d87790de6 0xba2471c6f90dc6 0x195412485170812) (w 0x6bc47186fd0a02 0x1be437189950576 0x1bd20d7c28f0b46 0x1fec1b689530986))))) (q (q (q (q (w 0xf8c0d7828f0b46 0x2e436f41af8ff6 0xb0437cc6e90813 0x265624f84e691c7) (w 0x3d40794997875a 0xd9c06940f181e2 0x1bec45c86f081a7 0x6e40db80f281eb)) (q (w 0x2196093886486cf 0x8b4117801f1311 0xfcc18883c29173 0xc4c4a882ee9313) (w 0x201626688049333 0x62e0c5818f0539 0x12a24cdc08f0155 0x9d448841c18382))) (q (q (w 0x267617d89909223 0x87a4cfc14f0879 0x1aba30fc6350c3e 0x26423f6c92b0fda) (w 0x28c48b49a18176 0x257e23b895e9347 0xd2c4a980b30f09 0x25fa1a2c3450692)) (q (w 0x251c21843498592 0xc3c1e1434b8866 0x25fe1d884de8f0b 0x912497c55f125d) (w 0x1a8c2fa87ef10ea 0xf1418f49a58d5e 0x26a61648622934f 0x1a2a4c3c98700b5)))) (q (q (q (w 0x4b411949ab8baa 0x109c4368328935b 0x4c40f68170884f 0x4dc182842a90db) (w 0x26be1f98340826f 0xb224d8c3730785 0x21124d9c0ad0162 0xa942e949b585f2)) (q (w 0xde41a042a5855e 0x244e1f48912936f 0x198a4dcc1970459 0xde426d49bb85fa) (w 0x133430e8959043e 0x26f61e180ad0162 0x26fe2b9865b07c1 0x5ba4e0c1310ba5))) (q (q (w 0xde10f8037007a 0xf61be837509b5 0xa924e1c90511f2 0x26f24e2c64104ee) (w 0x266a4dec3c305da 0x1a8c3f283c30076 0x26f24e3c6ed0a1e 0xef41ab82eb1386)) (q (w 0xb6a4dec77b0776 0x272645e89c381b2 0xdc4e5c33b07c1 0x27363118665006f) (w 0x273e3fb82a50fbd 0xeda4d4c9a912b1 0xa944c649d1916a 0xc0446483b693a7)))))) (q (q (q (q (q (w 0x61c2b8857e9193 0xfa446f4187891a 0x241433283e08ae3 0x1a8c3f283c31366) (w 0xeec1de835705d6 0xcd246fc6a51002 0x141432a4335875a 0x1b6636d86d9096e)) (q (w 0x1fcc36c81170e45 0x1b6236dc5070abe 0x1cca36bc6d7054a 0x1cb439882a512ba) (w 0x9dc3f986d7022e 0x1b6c45e8641053e 0x12d406280510a0e 0x2b405883ed020a))) (q (q (w 0xcd418783c311be 0x1a8c3f286af0b36 0xbe41dd83db015e 0x1a9440083bd05d6) (w 0x237a36bc4670a1e 0x4143118665006e 0x1b5c02380c51366 0xbac35785c90b36)) (q (w 0x20041dd83bd06ae 0xc1417e850f0d4a 0x143c3528801077a 0x237c4d989cc806f) (w 0xd5c17586af0b92 0x1a9440083bb077a 0x158c3c346d78a1e 0x9ac13b89ce8db3)))) (q (q (q (w 0x12d445e86410fba 0x1b5c08280ad0162 0xef417583bb07b6 0x1aac34989bd0fa2) (w 0x1a9440086a30fca 0xbf401b86d90a1e 0x1a9440083bd060a 0xfb436d40378a1e)) (q (w 0x11c19a830f0786 0x1b5e23382d7018a 0xf8436dc33b043d 0x41431186650e5b) (w 0x11c06280b11366 0x392399c30f066a 0x174c137850b04ba 0x161c0b480671086))) (q (q (w 0x41425a8567018a 0x1ccc46f80ad0162 0x1abc2d2859b0dae 0x2bc35187e5057e) (w 0xd5c17582f907b6 0xef418282fd0776 0x7d428786a51002 0x97623381e303da)) (q (w 0x188c332872d11bd 0x31405889b3020a 0xd5c17586af0b36 0x1a9440083bb077a) (w 0x7dc12e87868a17 0x105a01bc781006e 0x142c44e83b1022e 0x1a9440083bb07b6))))) (q (q (q (q (w 0x1c9c28383c7060a 0x20041de82fd015e 0x26f212ec50f0d4a 0x97436c87b103ee) (w 0x1a4c35187e5006e 0xef418282fd0d56 0xde28786a51002 0x1d4212ec4031219)) (q (w 0x9f416c4037806e 0x5bc0ab81850386 0x16e405f80c110da 0x2742b684cd0bf6) (w 0x184405880a1012e 0x1bb428786af0b92 0x15c4385427d844a 0x5b4096878b0a17))) (q (q (w 0x143c35785c90182 0x233236bc09d012a 0xa941f9872d8382 0x22762e788438abe) (w 0x1b5a0c3c48b030d 0x28426685b902ae 0x173a36bc1e3012e 0x1b5a342c6850e5a)) (q (w 0xdc376827d0162 0xa641f481d084fb 0x454057871e83a3 0x1d7c165850703a2) (w 0x2743838095083e 0xde059827d006e 0x1e320e8c28f129d 0x9f63bb828f0fee)))) (q (q (q (w 0x119c250834d11b1 0x149c3c0877d0f0e 0xa3c40c853909e2 0x1fbc2a3855d0eee) (w 0xd143f283c3061e 0x146c40c87768daf 0xf6c01b827d0dae 0xd241bc83710776)) (q (w 0x20041de82fd060a 0xf0c05680b10d4a 0x1e2c28786a30fca 0x5c40de81568daf) (w 0x2044385471f82da 0x74411d84f90e5b 0x27404a80370ebf 0x13342dc871f025a))) (q (q (w 0x1b5c06080ad0142 0x143c35785c90162 0xebc20946d78f16 0x253e3be86cd119b) (w 0x237c32d83770ae5 0xef41ab890507c2 0x237e35288010776 0x1e0c47c83f304f9)) (q (w 0xeec1ab83db120a 0x1a9440083bd060a 0x1c7a13ec78b0a1e 0x2c426685b90182) (w 0x25c05086af0b92 0x4b43af878a937b 0x9f404a809d137a 0x2cc28780370dae))))))) (q (q (q (q (q (q (w 0x123a01bc7510dda 0x9f608d83e90fe6 0x48201bc0b3006d 0x1c7c2bf813f0302) (w 0x23e42dc85b3079a 0x12d417780570622 0x2cc4d988b5099a 0xf0c17680b1015a)) (q (w 0x110236bc3570fca 0x11cc4ca475f829e 0x1e1c49c878c932b 0x1b5a49cc77f0e16) (w 0x2b40598003030e 0x1f941e182ed0162 0xcec08283e08daf 0x16f43098621043e))) (q (q (w 0x8c449871f0b72 0x12cc36b82ff0036 0x8941dd83bd06ae 0x200435785c90b36) (w 0x1a8c3f283c30d4a 0x184e05880b30a1e 0x4fc0b7817f02ad 0x16e42d9871f0fb2)) (q (w 0x3044dec4cd096a 0xdc11286130142 0x2b405986af0b92 0x1f941e182ed0162) (w 0x1102309c50f0d46 0x118440c841d09e2 0x53c3bf877d0f02 0xbfc00d802302da)))) (q (q (q (w 0x1abc2e482250dae 0x1f941e1830f0166 0xeec1de83db0d46 0x1e2c28786a51002) (w 0xbb44de44618166 0xf0c11286af0b92 0x30428786a30fca 0x2c430984610142)) (q (w 0x118601b80b3015a 0x61c46583750681 0xbac4d98003116a 0x61e1e080ad0166) (w 0x24e41f988210ae5 0x1ddc0fb82d105ae 0x1fbc3c583e10cb6 0x1e3c46686ce8c27))) (q (q (w 0xfb430981050206 0xbfc05982eb07b6 0x6c2e4802302e2 0xd5c0c3889301fe) (w 0x18b41de89050162 0x89401b86a30d5a 0x20041dd86af0b36 0x184e230850f0d4a)) (q (w 0x1e0c32d83f30ae5 0xf6c3fd83e10f1a 0x40c4a746cf8f16 0x224c07f86130d9e) (w 0x894059818705fe 0x1ab431686a3006e 0x2c4230890507da 0xbac1ed86af0b36))))) (q (q (q (q (w 0x20041dd83bd06ae 0x26f2081c50f0d4a 0x40c05080c1012e 0x1abc2e480b30162) (w 0x1bb411280370a1e 0xd0417d8348806f 0x1c4413e87c28207 0xe4407f840e830f)) (q (w 0x5b43ec816e881f 0x184e059875088c3 0xc9445a4037806e 0x6c06246cf8036) (w 0x233619b83488f87 0x24e61f0833b0691 0x24e24a7c1fb09b9 0x2c417e893985da))) (q (q (w 0x20041dd83bd06ae 0xbb44d986650d4a 0x2b435187e50786 0x22fa4dec0d50a1e) (w 0x1b643bf878b093e 0x235c44681c305b6 0x86411385d30966 0xf8419f83cd0afe)) (q (w 0x199417c83db0c22 0x12d420d80d51366 0x22d438f812f025a 0x2b436784cd0b72) (w 0x1f941e182ed0162 0xeec36b80b306ae 0x17243528801077a 0x26f428786a30d5e)))) (q (q (q (w 0x223617683488387 0x157c46b89c51179 0x9d411949bd918e 0x24e43bb8763026a) (w 0xeec1ab80b30afa 0xbb44d986650162 0x2b435187e50786 0x20041de82fd0d5e)) (q (w 0x23e249cc50f0d4a 0xbb41ee81050f2a 0x31438583c30622 0x70c49c86cf116a) (w 0x2b405986af0b36 0x1f941e182ed0162 0xeec1de83570d46 0x70e28786a51002))) (q (q (w 0x66413d81890bf9 0x1d9443882330432 0x8cc3b145fd8f2a 0x8ca3cac0b305a6) (w 0x1d942fe893981ba 0xeec357857d0f2a 0x6f428786a51002 0x8c449816d02e2)) (q (w 0x166c1de81c30036 0x1a9440086af0b92 0x28c3b141c38a1e 0xdc05981c30bfb) (w 0x1e562ae84d48387 0x1e2a4e2c0b30ec5 0x8cc24a826b0a72 0x15f44e2897b026a)))))) (q (q (q (q (q (w 0xf6c05986af12f7 0x143c35288010776 0x5bc0e28082939b 0x15fc10c85d303ca) (w 0x1a4087833f079a 0x1e0c47c41c587c2 0x1c7c09781c507ba 0x31419183110836)) (q (w 0x273436b86cf116a 0x1abc2c785c90b36 0x12d416580af0166 0x16e42d489b30cca) (w 0x2b42b38587099a 0x1a8c3f283c305da 0xeec1de83570162 0x17f428786a51002))) (q (q (w 0xcfc1f041c58166 0x17e42ff84cf0c66 0x86406e819904f6 0xb2c3b188710466) (w 0x8c0b68171037a 0x224c1dd83bd06ae 0x70c0e280a10096 0x15f42e4859b0166)) (q (w 0x143c35288010d5e 0x103c06241c3806e 0xc8402b88cb078e 0xfb405683c1116a) (w 0xd5c1ed82eb0162 0x25ea0e2c3bb077a 0x71405983bb07b6 0x1a9440086ad0c5a)))) (q (q (q (w 0x141c28786af0b36 0x17f20e1c1c3006e 0x12d409041c58166 0x9f614a827c8243) (w 0x70e0e180370389 0xe7c1d7800b00dd 0x6e42528527078e 0x14d420980f30822)) (q (w 0x46c1f48913052a 0xdc4e241b9868a 0x15ac2dc871e806f 0x1e0c0b68171037a) (w 0x21c411982190332 0x2cc0118171006e 0x4050804b077a 0x1abc2be85c90386))) (q (q (w 0xde28786a51002 0x26cc45a83110681 0x12e17680b1015a 0x70e13981390465) (w 0x1a6c2a683cd136d 0x103e25a855f054a 0x28c18281c31366 0x15ae05880ad06ae)) (q (w 0x184a2c3c4670669 0x192437445ff806e 0xf343f786eb0abe 0x1b5e28786a30bfe) (w 0xde42a3851b1021 0x1b741f0865b0ae6 0xf0c1ab87ef0dda 0xa92449c6ff0fca))))) (q (q (q (q (w 0x37402d82db10da 0x161446b89bd020e 0x231c37683410ba2 0xaac37445858abe) (w 0x224c2c28379131a 0xd5c35785c90c22 0x1f941e1803b0776 0x20041de82fd060a)) (q (w 0x143c35187ef0d4a 0x1b5c37386eb0abe 0x1a9440083bb0bfe 0x246437f45858a1e) (w 0x1b5e37387010dba 0x131443c82c50df1 0x1fdc42786f50a0a 0x1bfc449c3450dc6))) (q (q (w 0x17fc37387011197 0x20041dd858507b6 0x1cb22c2c50f0d4a 0x158c498472d8a4a) (w 0x254c25086fa9233 0x25641b883790f2a 0x2dc266861d0692 0x14e429384950dd2)) (q (w 0x6bc14788190e02 0xec37686e70dfe 0x1aac34985ff0c3b 0x143c35187e50786) (w 0x16144bdc2fd060a 0x20041de83bb07b6 0xd222c2c50f0d4a 0xcf4245857f0126)))) (q (q (q (w 0xc1417e8585091a 0x1a9440083bd0dda 0x1a8c3f283c30076 0x164431a40938a1e) (w 0x15b436788b5079a 0x1bb437480b70c92 0xd5c356862d0fde 0x1a8c3f283c30076)) (q (w 0x26522c2c55f0a1e 0x7dc36586fb075e 0x1bc40b881e103ea 0x161417f801b0046) (w 0x143c35785c90dfe 0xf6c46545858de6 0xef42c287010dce 0x143c35288010776))) (q (q (w 0x164608c84088b0b 0x12ac22286470dd2 0x64c2ae85470dea 0x14e440984a70df6) (w 0x13c427b851b0a52 0xf0c187828f1032 0x1bfc4dbc3450dc6 0x1a8c3f283db0fde)) (q (w 0x273637986e70a1e 0x273438087fb0dfd 0xf6c37385850dd6 0x143c35288010776) (w 0x1da4494876e8b0b 0x106a4e6c7730eea 0xf3410f857f0c42 0xc444c849cf8676))))))))) (q (q (q (q (q (q (q (q (w 0xa3c17449d585fe 0x24c2ff858493af 0x158c0fb877a8127 0x17fc37b80928b0b) (w 0x103e164840e8127 0x1dee2e781310fd9 0x91427481630851 0xb44169821d04c6)) (q (w 0x96c2bf416391ae 0x108c2e982db0fdb 0x5c40a882430482 0x21b424d816302de) (w 0x1bfc0d7870082c7 0x15e417141af8dce 0x12543da45798a6a 0x26423dac539118a))) (q (q (w 0x276605283dd07be 0x276e2ff855f0dd5 0x20124eec5ff0dd5 0x1c2c05280db12ca) (w 0x23c376826b0532 0x2542ff87b512cb 0x1abc30883b507b6 0xf0c01d86a5057e)) (q (w 0x143c35180930fca 0x4c420749df93ba 0x13a446481370856 0xed437689df0c92) (w 0x1a9415f8801011e 0x12243f283c30076 0x1a8c3f7809313b6 0x1e02464c9dd0a1e)))) (q (q (q (w 0x10bc2a384ab0876 0x231427884f70a36 0x5c24efc5350a72 0x1dfa4f0c017003e) (w 0x2542ff896513be 0x1fbc357861107b6 0x1f941e1803b061e 0x24c4ed850f0d46)) (q (w 0x702464c8c913ba 0x27840fb81ed1356 0xde40e389d9138e 0x1bb4155854d134a) (w 0xec35785c9011e 0x231c24487e50786 0x259628786a30fde 0x27744b288c90f15))) (q (q (w 0x232604985ff13b6 0x2596246848b0afd 0xbba449c8930e01 0x5ac2bf85cf0262) (w 0x8fc121852312ca 0x36c16c82a1054e 0x15b416483dd01c2 0xec04780a5096a)) (q (w 0x1bfc1ed88928263 0x1bca291c5ff1192 0x1bfc14789b70f6a 0xed41ed80950bfe) (w 0xafc11285230126 0x1a8c3f287ef0d4a 0xde426a48938a1e 0x24bc05e48c986e6))))) (q (q (q (q (w 0x26f446b80d90202 0x23c37b86eb118e 0x153c2ae84a8817b 0x26ae19d851d0a96) (w 0x16cc23088610691 0x26ac08149bd896a 0x276e0a882430207 0x12d426685930179)) (q (w 0xedc010899b011e 0x1bb444986a51002 0x1fbc3f283c30076 0x143c35786110d46) (w 0x2f62ff82250126 0x26dc37988610c39 0xf0c35586930fde 0xedc01086a30fca))) (q (q (w 0x224c28786a51002 0x17fc05e82250126 0x7960f285ce8b27 0x914192805b043a) (w 0x160c2b683b7137a 0x40a02dc6ed099a 0xae40ca805b02a2 0x1fbc0f082e5053e)) (q (w 0x1bb4164868b076e 0x344499405b868a 0x8541108223048a 0x276c0b5812d0476) (w 0x254c1b8840100b6 0x4642c983e707c6 0x17d437b86e30dbe 0x3543f786af0b92)))) (q (q (q (w 0x84164868b1336 0x224c3528801076e 0x23c37683c30076 0x2f437480b9051e) (w 0x17fc1128093012a 0x1bfc28786a30fca 0xb3443a405b8bfe 0x8c118823302e2)) (q (w 0x9cc49740bd8036 0x15b425a85cf11ae 0x2a405e83bc81ab 0x2dc42e815101aa) (w 0x1bac463855f0dd2 0x17fc37686f70dce 0x17242fa861100b6 0x1a9440086af0afa))) (q (q (w 0x1f941e1803b0fde 0xd0205ec50f0d46 0x15342a583790a3a 0x14741bc89be81ab) (w 0x40e2af869b0a9a 0x27540c282b31355 0x4bc34588b5023a 0x2dc40782c9026a)) (q (w 0x1abc2be85f5042e 0x1f941e1803b0fde 0xeec1de83570d46 0x164e28786a51002) (w 0x10b433181a704f5 0x17fc373461d857e 0x10dc20e876a8d37 0x1a6e02d869a9127)))))) (q (q (q (q (q (w 0x1ba440781330b25 0x143c357857d0dda 0xae417145938dee 0x1ba405c82530dbe) (w 0x244c14a83e906ce 0x25405386dd0236 0x17fc28386e30b26 0x2144c34593868a)) (q (w 0x6944cdc1711267 0x4720d2c6ed0332 0x164a4d5c217025e 0x16e34d80bd00b6) (w 0x1bfa05ec1351355 0x152a02dc5ff00b6 0x136212bc51f04ae 0x164e0f3816f038e))) (q (q (w 0x54a34dc9290fa1 0x19842b986190622 0x18661ab83e10cb6 0xf34330c41b0afd) (w 0x1f3422e89448fa3 0xc1c0b484d8928b 0xd741a98185065e 0xf342b283e10bee)) (q (w 0x29c18889990afe 0xed4364868b0cca 0x79c2e741698452 0x7bc0f249ab83e2) (w 0x7be1f4870e83cb 0x26de24f84730871 0x173a466c8cd1169 0x14842b2849d0b26)))) (q (q (q (w 0x266417d86350afe 0x4bc18883250646 0x261c0b642298452 0x15b42e781e5037a) (w 0x148c4e641bd8dda 0x173a291c05b07b6 0x1ba2151c2a3055a 0xcdc4e542ad8bfe)) (q (w 0x7f231ac3490b27 0x24cc0b741fd8102 0x26f633286349267 0x199405480a70c69) (w 0x1bb4499463592a2 0xd5c3e889d49267 0x203c1dd83bd026a 0xcba3e8c21712ca))) (q (q (w 0xd4c4e5c85702ca 0xf342fb83e10542 0x85c09a89990afe 0x173a4edc3b50cca) (w 0x9b44eec16b02a2 0x85c11682d504e6 0x54440481cc93bf 0x148437088d7054e)) (q (w 0xedc2bf82fb13aa 0xc543e889db1332 0x1a9440085f50622 0x1a8c4b286ad0c5a) (w 0x2444164868b096a 0x85c28786af0afa 0x22d218ac12f026a 0x278e1dd83bd06ae))))) (q (q (q (q (w 0x274619b859313a1 0x4d418a89e58692 0x17242b1891113be 0x1a9440086af0afa) (w 0x143c351821712ca 0x277e16486650ada 0x17da0b4c13502d1 0x27a61e689e784b6)) (q (w 0x1f3412c85050ebd 0x24fc30e84850fc2 0x15fc20c8999083e 0x13440b4822d13d2) (w 0x1bb428383b50aca 0x1abc2be85f50d4a 0x1aac34986ad0c5a 0x143c3518217061e))) (q (q (w 0x29c19085fb0d92 0x66412d85ce82d3 0x5c4116857f02a2 0xc94114841b02da) (w 0x1f440b483b710c2 0x2004357857d0b92 0x259435586930d4a 0x15b428786a3042e)) (q (w 0xb243648681096a 0x278a0b4c6ed13be 0x1bfa114c80f026a 0x12161a286e3122a) (w 0x1b74129866f0dbd 0x26f2129c3450dc6 0x5a411480a70592 0x1abc2be86a51002)))) (q (q (q (w 0x10da337c6ed0a1e 0x23341db475f8a5e 0x5a409a866f0f9b 0x2ec28786a51002) (w 0x2792337c6ed016e 0x245637682c90cca 0x108426c81e104a5 0x1bac13d825b0afe)) (q (w 0xde41bd81a50aca 0x18d41db834912b2 0x434337822d122a 0x277c0b48229014e) (w 0x188c36485ab0bf6 0x1bb428382c90ada 0x2ec05c80b70bfe 0x1abc2c7857d0b92))) (q (q (w 0x1aac34986a51002 0x143c3518217044a 0x2a4099880e82d3 0x23743e889e28453) (w 0x1d1a129c229096a 0x7dc1db82db064a 0x184418a822b13b6 0x1ab431685c90bea)) (q (w 0x94c05382290592 0x1abc2be86a51002 0x143c35180b70176 0x9b446b89dc862b) (w 0x19be10b822d04e6 0x85c4b285c9062a 0x15f411484b50ada 0x1a8c05b80bb0d5e))))))) (q (q (q (q (q (q (w 0x59442b43158a1e 0xd4c12f89ca8e8f 0xed41e683e10bee 0x5ba1e6c0a70cca) (w 0x1b840a88857037e 0xc9417d83410a42 0xc4409783cd076e 0x6641928170837f)) (q (w 0x96c4f4827b076e 0x29c10b81bf045a 0x85c4b289990afe 0x227c0b841bf8bf6) (w 0x59c0ce832e879b 0x61412c8307079a 0x230c0d3861d0936 0xbf443089bb0cba))) (q (q (w 0xc4418a81bf026a 0x18b415f85c90bea 0x1a0435586930d5a 0x15b42fd82c90d16) (w 0x200412980a70452 0x2ec357857d0d4a 0x67628786a3016e 0x69e164866513a1)) (q (w 0x24520dfc1c900e5 0x1bb44cd41c9814e 0xc540b381fc862b 0x96c2bf842109aa) (w 0x1a413d818504b2 0xc041bc837b034a 0xedc1a48959021a 0x4d431a822d0cde)))) (q (q (q (w 0x85c4b288010392 0x16241648623096a 0x15b42fd85db0b56 0x94c0ce80a70dda) (w 0x17fc376822902d2 0x17d405d80b9016e 0x1abc2c7857d0b92 0x1a4c35186a51002)) (q (w 0x1b4a034c50f0d56 0x1f143df872904ba 0x1cc4494872e82d3 0x100c1e38410830b) (w 0x2244284185830a 0x141c0b481850fc2 0x1ca4201852a82d3 0x1f143a187bf0f72))) (q (q (w 0x246c3954185868a 0x13cc095841d109e 0x229424f88930ebe 0x6761878945068a) (w 0x18dc24984c90ca9 0x1f241f384030a0a 0x6743ee87491166 0x10743af419d868a)) (q (w 0x1f8442887cf114a 0x3fc0b48185033a 0xf242bf82d90a36 0x53c12182410aca) (w 0x20c0b784d90682 0xbe4192832305f6 0x1cc18389d9076e 0x60c0cf81a30342))))) (q (q (q (q (w 0x4fc3ec819502fe 0x184405c86a3025a 0x2004357858f0b92 0x143c35586930d4a) (w 0x163416486c90d16 0xc4419085b30ada 0x2ec05b84b50836 0xedc4b289d882d3)) (q (w 0x5c40b583250482 0x3a4130857e833b 0xbec0b680670482 0xb5c29183b7064a) (w 0xb2c2b182d503ea 0x16742c485a50172 0x67425a841b0ada 0x24c4e3831102d2))) (q (q (w 0x1f941e1805b00d2 0x1abc2e486a51002 0x143c35180b70176 0x7262ff86ed055a) (w 0xbec2bf85210681 0x27642e783b7043a 0x7242b281e70dee 0x106c16486c90ada)) (q (w 0xc440b4819d096a 0x16c0348093138e 0x1a9440087e50786 0x2dc05d86af0b92) (w 0x1bb4156850f0d46 0x7c42b241c98bfe 0x5a40ce81c903da 0x1a9440086af0b92)))) (q (q (q (w 0x16c0348093138e 0x1bb405d82c90d92 0xf0c18880b70bfe 0xab428786a30fca) (w 0x218441e89d882d3 0xc440b481c985fa 0x200405d80b70dda 0x17fc4e386a5057e)) (q (w 0x1f941e180690126 0xab402d850f0d46 0x1a8c09887cc82d3 0x200435785c90c22) (w 0x2ec05b850f0d4a 0x14144bc41318dda 0x7f6390876b03cf 0x1b9a129c1af0dd5))) (q (q (w 0xf9c4a942599196 0x96416ac3e304bb 0x223437f870106e2 0x1a405b80bb02d2) (w 0x16c35187e50786 0x5a6156850f0bfe 0x1a42ff897b0dd5 0x143c35187e50786)) (q (w 0x1bfa12cc05b055a 0x96612c85ff05aa 0x79e3b5852503cd 0x15fc088826101d1) (w 0x20c121824105b6 0xedc192832308c2 0x5fc0c1807313b2 0x67409f819f0342)))))) (q (q (q (q (q (w 0x15b42d5859d0b1a 0x60e37684b50b66 0x15fc46b852113a9 0xbec230824112ca) (w 0x7dc29183b7064a 0x106c0c185b30596 0x5a418886ed096a 0x16c0348093138e)) (q (w 0x1a9440087e50786 0x18442e485a50b1e 0x2dc05c80bb0d5e 0x17fc156850f0d46) (w 0xb5e08880e8833b 0x173c0f281990336 0x9042bf82610a42 0xbec4ea846102a2))) (q (q (w 0x1bdc4ec83b7064a 0xc4420d8183033a 0x16942e486110172 0x1a9440086af0b1e) (w 0xf0c0348093138e 0x16c28786a30fca 0x16cc2b685ab0b3a 0x17fc37680b7096a)) (q (w 0x60e0b482ad0176 0x1a8c3f288cd0785 0x2ec37680b70a1e 0x6763ea876c8337) (w 0x4fc2bf81810bed 0x24cc18a841b0482 0x6744ec837306f6 0xf6c06f83dd01b6)))) (q (q (q (w 0x1724098819b076e 0x1a9440086af0b1e 0x143c35187e50786 0x12d42d982c9138e) (w 0x37e05d86ed016e 0xb2c0fb85230f99 0x200405d80b70dda 0x24c0c180df0d4a)) (q (w 0x1a8c3f283c300d2 0x17fc02d82ad0a1e 0xf0c03485ff04a6 0x16c28786a30fca) (w 0xc440e440df855a 0xafc4e383490263 0x2dc05d86a51002 0x1a404985ff0dda))) (q (q (w 0x143c35187e50786 0x60606f805b055a 0x90c15382a10ef5 0x60419e82531392) (w 0x5a42b686af0c22 0x1a404989c701be 0x1a8c3f283c300b6 0xab405b80bb0a1e)) (q (w 0x58a0c0c5ff0dda 0xa8413782dd01ae 0x7d40fb88d7130e 0x1bb41648681096a) (w 0xd241b8833d04b2 0x17242fa86110602 0x37c09881690d5e 0x16c0348093138e))))) (q (q (q (q (w 0xafc35187e50786 0x2ec28786a51002 0x17fc37682ad016e 0x264c12940d78302) (w 0xedc41e80e101b6 0x12d4357861101ae 0x24c4e380df02d2 0x1f941e1805b00d2)) (q (w 0x1a9440082bf0d46 0xab405b80bb0a1e 0x1b5a06bc5ff0dda 0x24c06b80a50bfe) (w 0x1a8c3f283c300d2 0x16e156850f00b6 0x1e643c889290f2d 0x24e12182da80d3))) (q (q (w 0x35e3c789b70f2d 0x273440c80690f35 0x37e002806e80d3 0x22fa098c27f04c5) (w 0x127c409826b135a 0xbec18989d482c7 0xe4019816c82d3 0xb740fa810a8303)) (q (w 0x4bc11582a505b6 0x66e08a87f28307 0x67636e81b90de5 0x15fa0e4c56d0cf9) (w 0xf2c1f04227844e 0x2dc2b342599186 0x9be1ab83e10cb6 0x12d405e85df0cc1)))) (q (q (q (w 0x17d413880b70006 0x2ec35189650452 0x200410b822f120a 0x1abc2be880f0d4a) (w 0xef4482826f0a1e 0x8a435288010776 0x143c05d86af0afa 0xa843a3832c84df)) (q (w 0x17dc1bb8375034e 0x9fe1e7866d07f2 0x15fc13f855f0305 0x184405c866f05de) (w 0x1a9440085c90bea 0x1a8c4b286ad0c5a 0x15b425a8951014e 0x9bc04d85670b4e))) (q (q (w 0x8a437682170176 0x60e28786af0afa 0x9fe10b83cf0cc1 0xbbc2bf825f0bed) (w 0x15fa12fc21710ae 0x594177822d13ce 0xdd40d3832d04be 0x19b410b83f906ee)) (q (w 0x2544053827f034f 0x97e05c809b096a 0x474159851f04c5 0x4be10b812f0456) (w 0x9ec0bf80730349 0x5fe177857f04b6 0xbec1a8812f045a 0xfbc1f980c70682)))))))) (q (q (q (q (q (q (q (w 0x259405c810d04be 0x169c4a880a7042e 0xc2cf85670bf2 0x1bb404d84cd0b16) (w 0x29c05c81a6834b 0x5fa0d3c09b12a2 0x4bc11683c10652 0x69c1fb810d018e)) (q (w 0xf2c1f0859306a6 0x17d40c181a5076e 0x1a94400858f0b92 0x1a8c4b286ad0c5a) (w 0x169c4a88665014e 0xc2cf85670bf2 0x9bc04d84cd0b16 0x1abc2be822900b6))) (q (q (w 0xab428782170176 0x1e42063c5ff0dda 0xfa438940d781ae 0x14942aa85050a6a) (w 0x9ac38088e30dfe 0x4be05383ed0dd6 0x4bc0bfc3ef135d 0x259412c83b70602)) (q (w 0x19940538135042e 0x15b433786ed12a2 0x203c116809b096a 0x259405d80c7026a) (w 0x1bb415682170452 0x1724351805b0bfe 0xafc40086af0afa 0xcaa063c50f0d4a)))) (q (q (q (w 0x1bea097c3130092 0x150433041838fe6 0x54c30d85b2834b 0xcc01c832d08c2) (w 0x69e000837706ea 0x16cc024803908c1 0x40d385d10c2e 0x12627b84308073)) (q (w 0x1952114c09913b1 0x213c115c505098a 0x2243a487c904b3 0x14d429881b7030a) (w 0x10c20dbc3450a4a 0x107424f825b88ba 0x6dc3e287cf0fbe 0x7dc2b1803c84bf))) (q (q (w 0x1a6a12fc3ed04be 0x1e943de87bb0b0a 0x210c46b426384be 0x6c0b881ed03ee) (w 0xd0434482c90046 0x20841f980390ba2 0x98c155855f016e 0x1a8c3f786af0b92)) (q (w 0x1aac34986ad0c5a 0x9643c9426385f2 0xd143fd87f70e7a 0x9be1f6870104b3) (w 0x14c43c8849f0f2d 0x9040b6427f9032 0x15fc16480230036 0x5b2183c41b016e))))) (q (q (q (q (w 0x2dc16480230036 0x5c40f8827e8627 0xb2440a80230036 0xc1c05b851b0a3e) (w 0x17441a0831302a2 0x1bdc1f986ed0072 0x1724373826304de 0x1ab431686a30d5e)) (q (w 0xef41ab83db120a 0x143c35288010776 0xe637f86ed0172 0x158c4f089c90155) (w 0xcba055c6ed03ee 0x2ec2664263802e 0x9fe253814a84df 0xc1e2ff80c70dcd))) (q (q (w 0x2aa189c8d30a55 0xbbc0db857f047e 0x23ac2494373811e 0x4ac20e8483058e) (w 0x61421b843909e6 0x8ec0ca82870a5e 0x2ac0b5812d027e 0x874120823f11ae)) (q (w 0xbbc1b9857f042a 0xbe416580950a0e 0x159c2d884b50592 0x149401086ed011e) (w 0x16c1f68185868a 0x31c35785c90c22 0x17fc28786a30176 0x2ec45a87010642)))) (q (q (q (w 0xcfc19c83cf011e 0x8402d85ff0dda 0x199c05b826e832b 0x16c376819507f2) (w 0xc4c31b41958042 0xa8431d871d0156 0x340058011069a 0x6141f383e30bee)) (q (w 0x84376808f0592 0xf9c1f18607068a 0x97c04788b50642 0xcdc19d833d034e) (w 0xbe4010819506e2 0x172430883ed0dda 0x1ab431686a30d5e 0xe428786ab0d26))) (q (q (w 0x16c06382ad0172 0x1b5a0c2c3070bfe 0xfe4333826f014a 0x20041db808f0796) (w 0x143c37680b90d4a 0x6dc38041958072 0x6541ba837d1232 0xfb40c283b707b6)) (q (w 0x1aac34986a51002 0x31c15680b90a1e 0x61618385ff00b6 0x70444e848d0a91) (w 0x12d44e481e303da 0x2ec4ba80ab0ada 0x1bb4010826f0d06 0x1a8c3f785c90c22)))))) (q (q (q (q (q (w 0x1abc15580b707e6 0xb720cac50f0abe 0xb7206dc0e101b6 0x6243eb85ad0216) (w 0x1a14091857f0a3e 0x7b40fa824112ca 0x7c4f0816d03c6 0x2ac06d8975002e)) (q (w 0x2dc0ca83b70176 0x1bb41f982ab0abe 0x200435785c90c22 0x143c35187ef0d4a) (w 0x1bfa055c0b90072 0x31c15680ab030a 0x18da055c5ff00b6 0x141432a84b70986))) (q (q (w 0x149403483e70dea 0x6840cf80e880d3 0x1a44d5816b027e 0x90423080550222) (w 0xf4445a857f043a 0xcfc19c83c9079e 0x199c17785b107f2 0xb242b685670b52)) (q (w 0x23c05d897504de 0x841da83ed0dda 0x79c3b240698e02 0xb5412c41238e42) (w 0x1c0403483710246 0x107412d406987da 0x1da43b587f10ede 0x6161a282ba8247)))) (q (q (q (w 0xae20c4c3450325 0xd1442c4193868a 0x69e1a28282832b 0x14aa0dbc3450715) (w 0xd1445b41c1868a 0x79e1a288ba83c7 0x124a0f6c345109d 0xd14005423f868a)) (q (w 0x6361a2818c8017 0x3212dc3450d75 0xd14008400d868a 0x97e1a286728023) (w 0x812141c34511b1 0xd1420a4205868a 0x44e1a281128543 0x201a132c34504c9))) (q (q (w 0xd1423442b9868a 0xb1e1a287ae8577 0x7f216ac34510c9 0x1c0429286eb0ff6) (w 0x2ac03483b707b6 0x17242d280390172 0x16c06386a30d5e 0x143c3528801006e)) (q (w 0x1752034c161055a 0xbbc04886010262 0x15040d2857f0b42 0x1bea048c79503e2) (w 0x90404886f31026 0x27840b681510486 0xd741a98017003e 0x27644df897503a2))))) (q (q (q (q (w 0x23c05d86e70dee 0x1a8c35785c90dda 0x2ac05c86ab0d26 0xfbc01b80c70072) (w 0xf6c02d806907e6 0x143c3528801076e 0x26aa048c161055a 0x135426e81a5043a)) (q (w 0x20fc0f241318aba 0x1bb42b6898702ce 0x7940cc82d682cf 0x15fc28f8261037a) (w 0x1f640b384610482 0x16c4001859f0ada 0x6a20b3c6ed0ace 0x1cc2e9831501b2))) (q (q (w 0x150c122815102ca 0x17242fa857f0a3e 0x36637684b50b1e 0x5ac096888901ad) (w 0x44206bc2150482 0x67c03980e90106 0x5c40b7811d02a2 0x15fc06c851f04c2)) (q (w 0xd6c098816701ae 0xd041a882fb06b2 0x16942e485f50dee 0xed417c80950b1e) (w 0x167c25a856d0592 0x1bb4010808f0006 0xd441ac813080e7 0x1cc3b681230682)))) (q (q (q (w 0x12d42c585a905de 0x25d413782c90ada 0xbe4010808f0176 0x1a8c35786ed0122) (w 0xe428786ab0d26 0xdc06382ad0172 0x1a41f983ef0156 0x1fb201cc16100b6)) (q (w 0x68c09f4069843a 0x1bb4047880480e7 0x2ae0b082ac8123 0x35e0b080370dfd) (w 0x46436f40398072 0x3a60fb84dc81b3 0x1bd2088c28d05c5 0x1c0436f86fb0382))) (q (q (w 0x31c12941238dc6 0x2682098c161006e 0x2dc09883ef07e6 0x20041db83050602) (w 0x16c055892b0d4a 0x4c601c81610dda 0x6ba09fc2290779 0x59e0b080c7006e)) (q (w 0x1d943cc82590f35 0xf6c1f680c702ce 0x59e0b0805b0262 0xd941e3839f12a5) (w 0x104c20885390a4e 0x141c06b828f1032 0x36409883db07da 0xdc02d816707ee))))))) (q (q (q (q (w 0xdc06386e702c2 0xdc375413182c2 0x18e2098c13102c2 0x1ef20b3c00b0022) (w 0x246437d41a58172 0x1ef425584b706ea 0x1bd428280b90caa 0x1a4c02d83ed0dda)) (q (w 0xc0406b80ab0d56 0x143c3528801076e 0xdc38080390262 0x141437a41a982c2) (w 0x76c41241bd8d7e 0xb1416181ed0312 0x6a41f886df037a 0x141c37186e70e02))) (q (q (w 0x16c1f680c7006e 0xeec04a80d70596 0x4c428786a51002 0x12d44e041a982c2) (w 0x44006863a8383 0x2e405541d18016 0x6f4162823e83b7 0x1bd436f87fd0a0a)) (q (w 0x76c37186e70e02 0xdc06b81a907b6 0x58402d83ed018e 0xc1418089a081af) (w 0xfcc1f780390dda 0x58406b80b700b6 0x7c46141a98156 0xef406d89bf12ea)))) (q (w 0x157c15581a9076e 0x2ac06b83ef07e6 0x1a943088801057e 0x16c098850f0d5e) (w 0xe40b086ed018e 0x7e0b080370dee 0xde00f85ff0dc9 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(3,37887460549781589250162963966414004372),(5,119860593524869),(6,119860593524871),(8,119860593524883),(9,80273342496792),(15,8121024553),(18,515044718053547161499015979150),(20,139102919237789),(22,76472970796818191319736488),(27,11275280488),(30,111225898279992692591681584),(31,9076843046387410083975),(32,8855464068462723014696),(36,1130533264413204676),(37,262473514794747229884674940932),(52,1860040526267899959),(56,972891332455694495),(57,10773389486384832880644),(63,8080394567646673240198),(68,1139548160853319900),(72,1992383481145001558020),(73,96718788228420168441004071),(79,10330415389651463372805),(94,3456788386828252150479121295447848218536230916),(105,139101979844796),(106,67798375982450341819159346552366448702),(108,106113676853272),(109,96718788354523707256053781),(111,918828891648401543),(116,911162558709718157057434591273),(117,27807802878564067291856908),(120,67405731857672160349945996),(122,1080973871396036632),(129,4259615216468468461198438954293855456258932764),(136,7121298997548305088669),(137,77077212224097230953635997),(142,28318010464902690997973752619012672195767316824068),(143,1324083581899038726),(144,163425616602537183589726994436),(145,8191129057139697631256),(151,12101532526851450544135),(155,13134550210374361489413),(158,10773348923201055662084),(159,841831266679724090473270452230),(165,810742502202318980),(166,1026915284316102788),(169,11953940561512800755716),(170,1324087979945549830),(171,1324087980348203014),(175,95668787273862),(177,762647537650246963435265237012),(179,981897982155735094),(180,32039854962522750940889106),(186,101716705206406),(190,1044936279962443912),(191,15053115179580162408514),(192,1333122667058069511),(193,9150584980634231242776),(194,1148524020670759074),(195,614087176448490317032073232412),(196,102266259734690),(197,864795044384989340),(198,626466575771392427262316134560),(200,188025011822607),(201,869299742987010207),(202,1139514621251829917),(205,9150670550130689826973),(206,626472621470442170933483634712),(210,311992929939422357805041467447),(211,869298643609600157),(215,106111328223256),(217,1144045712428351662),(219,918843738142531741),(220,76473708707132228649590932),(223,9961593115210722435078),(224,17614319630945720442027993338986151940),(225,11363649248705133256724),(226,12079800341),(228,1643850149081956356),(230,130870278536229392593764366),(232,126458468614348),(241,7121271971551890391199),(243,1139516821281816738),(246,1139514621721690274),(247,1139532215181967388),(252,38689795678257688443428881),(258,1085473625552068770),(265,4462625347156689138193445266112528),(271,1468216364308684806),(275,15237560097918792671269),(276,32039965665502439871258630),(277,1148557008704356527),(283,1031430430090764457),(286,8449478083853298245780),(287,77078097798411661318832287),(297,69273527943192),(299,14093889002891697954875),(301,9335043396581027332258),(302,1139532216391024664),(303,140202699489415),(305,99135754491495030840270853),(306,9335178522162974015650),(308,76774980764684476340232334),(318,76473708702628629022220436),(319,76473302878739515617616004),(321,5132058769069541985837987443212450),(328,1148555360443285663),(331,1139543211641315501),(336,9408924972108614082722),(337,14610298723676822274079),(338,14905541226988472623148),(348,869296994543542434),(349,626470506366937855769185632413),(351,3416421),(355,981897982156251301),(356,1842008532686258180),(362,1040433780048076967),(375,27381235811),(376,887298196832829572),(377,896305396087570564),(378,14631461010),(379,124804368744580),(390,112163609419908),(395,74357719601440902302261449),(397,74357498236005667703144583),(399,113263121064070),(410,8892375589155761586312),(416,15053020595190753755202),(419,128453091209504457738747984),(420,23576710133423741717233668),(421,71335183677961894102401192),(435,8744747577974843482260),(436,1572928),(437,887303695062114436),(448,1860056472676327497),(450,120960776265888),(452,74357498236005667636035718),(467,1139529466739499168),(473,1144046262788145326),(479,833265441161150488),(489,833231906056503320),(492,75566055071195379098968221),(498,626472924403049034315885772984),(501,1139543210634739869),(516,10603651096),(519,285857938254313010250855316796008561849728771368730628),(531,267426484283635819374929559620),(543,1071984270166769830),(545,76473745654667421699965096),(578,1148538864211968024),(580,1720445434923409502),(583,626470203840285489743847989396),(584,1144046262788087982),(590,1639370194458083372),(596,1648379043718479918),(600,1139511872942645421),(601,12885426201),(602,1823994134176776196),(613,1080995317645164718),(614,1769950938648330244),(615,1751958533056086060),(617,9076883578782177681577),(631,38690312250155892734410802),(645,9334867742999473209372),(680,77078245493997728710770894),(683,140203706269886),(684,1884318),(685,869298644079460514),(691,1751936540138848260),(692,3481897),(693,285874471558507970621728919239787335581919378363818009),(694,1787965337157812228),(695,2793769),(696,1139510222534189204),(697,14352044320389790793794),(698,229254953140297),(699,12544848947193273139292),(700,63475768793111411696942294612004823134),(701,20871626822),(702,3547445),(703,227057339220018),(707,8892371085556134215816),(711,3547409),(712,106113677058072),(713,191321265004572),(714,6247212435628427200122084271521798),(717,3547417),(721,140204713017532),(722,3547421),(727,3350817),(730,3350821),(731,3186983),(733,3252519),(735,3350823),(738,3449129),(739,257506036793989633953746812936),(740,3547433),(741,14499618272979467206722),(742,14794766178158820032578),(743,1783483730447679532),(744,14942340130748496445506),(745,1819512527466643500),(746,1842030525603495980),(747,1026940575633997924),(748,12101519019901194674201),(750,229256362475570),(753,279804976653788186214161260582),(756,51177427936563469212387987540404125700),(757,2548009),(759,316951037953259041289128001574),(761,3449175),(762,3547447),(763,1837537925454839866),(766,98959670583317),(768,3350845),(770,3350847),(771,1144034165945630846),(776,3547457),(777,11274616857),(780,2150183034105780180760295616249860),(783,262470492037476336092599304198),(784,3318087),(788,3023177),(789,3481929),(790,3514697),(792,3318097),(793,3318109),(796,80273342496822),(798,881506399244266231986032812052),(800,38690090808144070703448096),(803,869298093920936096),(804,115457138711704185023766583),(806,3514709),(808,423388947205881876),(810,1148557009711120606),(811,109960826789897),(814,107598382910851808959569961),(817,126034354072493372836585513),(821,1026930674324283433),(824,5132046386041928847735396098187420),(826,9335178533160573698252),(827,1387141674538803225),(828,3481957),(829,23958618180),(831,32946918338680239438708780),(835,4464580473187864035348),(838,124524082295756912652320816),(840,4686017966014822866973),(841,3481969),(842,66497856896837421320347796),(846,9408924974860010840240),(847,316949223900316223354356105245),(848,66527433359380),(851,4722911454162711871520),(852,1080989263015518262),(856,9371972920119112179817),(857,8412616104406569263134),(858,1026930674324283446),(859,11400574283493642354724),(860,27984953364),(862,2596462900193605457090606491222064),(863,1148557009710989502),(871,247610980067397176060280905734),(875,69272722440216),(876,1080934837189615670),(877,1468223511134265350),(886,67),(887,111229994015636605253779504),(892,1294360),(900,98966515687445),(910,711649014467035166),(911,732949363141852782238491541510),(914,2596428234244067602451461721817108),(918,1148557005347536924),(921,209542891183330601699414768575994742880940092198912004),(924,9335097462319832539309),(927,10921224649951651635236),(956,1148557008569901229),(962,22952861790),(975,186923150975001),(976,139100838273117),(977,76473782543651419803058348),(979,139102986404027),(986,7221164283057729943153543209590852),(990,311992929939422357805041467422),(993,10330487447245501399045),(1001,136904835407972),(1005,1080989261941514281),(1009,96718788228420168440864797),(1010,3383639),(1011,12654934849062871531528),(1012,3383607),(1013,115463853331053361089617967),(1015,3383679),(1017,1117025213639000224),(1018,119305065267224),(1019,140204712886460),(1020,316932297389292598356305248276),(1021,1148557007965921461),(1022,1148557007965823149),(1023,2064415),(1024,3416405),(1025,316951037510537185169835950112),(1026,19949268407122526182883332),(1028,1396146124410445839),(1029,8892199941622327484576),(1030,1085488470972506272),(1031,1387138925356941332),(1032,139104999612573),(1033,1139543212245614780),(1034,314468810017930061361778638892),(1035,1035953266741813289),(1036,1139548159443738805),(1037,14093889002893576904751),(1038,4722911448664683872276),(1039,140200685854862),(1041,1139548159443640477),(1043,76471679362599595298521236),(1044,3416373),(1045,2793781),(1046,1535756613347213332),(1047,306273915075067924),(1048,306275014788022292),(1049,12581165904211053658180),(1050,3837377684774584614932),(1051,1080989263015518232),(1052,11437553318590417354790),(1053,1121531562716209321),(1056,576527279736979476),(1058,70376864907284),(1059,139103052202008),(1060,9335137996364538290345),(1061,99135643779503741924089881),(1062,1044961022798503973),(1064,1144046255405473857),(1065,3837251568591855321096),(1066,9335097462319832735908),(1067,1396149973036736550),(1069,89464680070542517336350758),(1070,11437553318590417379366),(1071,22818824389),(1072,186923755470921),(1073,125357747904566),(1075,911162558709727164258098741293),(1076,2596462902913799258717260348112944),(1077,12101573074642065236038),(1078,89464348029149190027550728),(1079,900805692213108757),(1080,1387137825643986969),(1081,9335097462319832473764),(1082,14093889002891697963059),(1083,14093889002893577035807),(1084,1148557009711120574),(1085,10603642905),(1086,15200626079025269907526),(1087,252),(1088,136905708339401),(1089,136904768807128),(1090,17046683673),(1091,2080894),(1093,279796513545776008663348224020),(1095,85765531050005),(1096,626473226339342499452137414834),(1098,62870636662092569238446216),(1099,136905372786872),(1100,1121523316177813670),(1101,186923755315220),(1104,139104999669869),(1105,1035937876733272169),(1106,1139548160853319868),(1107,855771900802089055),(1108,99136086640974748669059080),(1109,1085498367650898096),(1110,9408911461862038323366),(1111,1080989263015518249),(1112,7416383839136319127688),(1114,247610980104290664207699984388),(1116,51177306242105847302383458256748167174),(1118,4722911454162846089248),(1120,1080973869852729385),(1122,9335043396581295685780),(1123,14093884495993535733819),(1124,111225898279994892218916935),(1127,89464348029139843910148101),(1128,1148557009711145167),(1129,1148557009375109293),(1130,1837530228068040750),(1133,1139543212245352635),(1135,933438829660575141922131312644),(1136,103366442524835),(1137,140200686116888),(1138,869295895300300828),(1139,74357498236005667501834374),(1140,8892393620597372231855),(1142,140204444549336),(1143,136904768807096),(1144,1062977070912282788),(1145,1121531563320582328),(1146,1121526065091354820),(1147,136904701681848),(1148,32039854985043497655148548),(1149,128457112667268170233217104),(1150,1148557009912316094),(1151,1085497268139270320),(1152,3984965149814424109076),(1153,911162558709727164256689332241),(1155,306277763567206420),(1156,1148550411030347951),(1157,9408839381174497575071),(1158,1085489570752233617),(1159,1148555360108077278),(1160,1387144422915194909),(1161,139104060186781),(1163,66527433555988),(1166,1148557009911931039),(1167,4501446939737518915604),(1168,136905372786904),(1169,136904701681880),(1170,9335137996365948010660),(1171,999920078052122781),(1172,1148557009375502556),(1174,1044962122512498852),(1175,96718751587136349269319728),(1176,911162558709727164256689332265),(1178,1121531562716307637),(1179,1139543212245295261),(1180,93090719443434730103742484),(1181,10921224649951651635208),(1182,864792841334292520),(1184,9408911461862038323398),(1185,812120100536059364814025449509),(1187,887308094182588581),(1188,584377824689863841435209760933),(1189,71335183677961894706446504),(1190,11363649242107861958661),(1191,911162558709718157057434591249),(1192,1842008535035191302),(1193,119860593524760),(1194,1080990362527146057),(1195,131957436235919),(1196,1468218013576126470),(1197,1148557009174192318),(1198,1148557009375518910),(1199,136904567234744),(1200,139104999669917),(1201,62870599741582824055120008),(1203,1878070870179274802),(1204,20737392660),(1205,1535760461839237140),(1206,112163609419941),(1207,1139543212446818480),(1208,1139543210634780829),(1209,9335178530949804883988),(1210,2435217944298347732996),(1211,111225898279992691584786471),(1212,1148555360443310239),(1214,1720445434923434075),(1215,1085498367919587473),(1216,19948973304261589440970756),(1217,136904835407984),(1218,905316443028127760),(1220,188025011822665),(1221,1121527163998158902),(1222,14093889002892771844158),(1223,16712130686),(1224,262470492037476332790507159556),(1226,9335137994715271078064),(1227,9335137996365947805872),(1230,2150158270770895451292580360273924),(1231,9076870068535266394151),(1233,544992735690924057),(1234,113945981437170503245029414),(1235,1121515618052923526),(1236,24483404498134713598263300),(1237,14610330271413866733609),(1238,1387199398966370324),(1240,188022797246543),(1241,224854557270020),(1242,108310486261780),(1244,11363464594523140005933),(1246,8275453396900473101676371440091140),(1247,32039965719552235623956508),(1248,122105418945716624359235621),(1249,792320313167227023218662678549),(1250,12080021529),(1252,792320315233275877970602598421),(1255,1022568699026718737659295318022),(1257,8195039304755601077921806696325164),(1258,2150158270166432550494117516427270),(1259,9334921797192333525152),(1260,262471398731795987425350795270),(1265,841829452516177347846678298628),(1268,1837537925454864445)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1227000,get4 s1227000 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1227000 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x45412382c10221 0xb8c14082b88073 0x1b7c06c82c105ce 0xefc37186eb0e02) (w 0x1cc401c871880b7 0x20041dd809d0f32 0x16c3f0850f0d4a 0xe63ff8037003e)) (q (w 0x20041dd80a30ee5 0xe437f850f0d4a 0x1d944d186ea8073 0x1dd44d187008157) (w 0x35e05d8950818f 0xb9c174828b0309 0x156c0c282e28223 0x44608881ff0412))) (q (q (w 0x4c608d81190e05 0x1c820d4c8e5104d 0x6a439b87090226 0x44e04e80950262) (w 0x4c604a827d0e11 0x4c412380af0225 0xdc1f68507035e 0x9f436e4113883e)) (q (w 0x25408980a3014e 0x245c20f83ed0a0e 0x9f438d41138072 0x245c3808095013a) (w 0xfb4283841f0226 0x29c0d741138072 0x1c22098c095033a 0x28c04a87690372)))) (q (q (q (w 0xa3c11e8186833b 0x254098809d033a 0xe41f68507122e 0x1e8a089c113006e) (w 0xae412d82370a52 0x275c40581ff0962 0x27448b4131851e 0x1bac05588110e1a)) (q (w 0xe4089879b0a4a 0x7b416289088073 0x44e05186e88157 0x28c39041878ec6) (w 0x13f421a419d8dbe 0x118c49641a98476 0x22e40cb82da835f 0x9cc2e941bd845a))) (q (q (w 0x97413241db84da 0x195435f84c50986 0x228426a41e58a0a 0x12dc26286fb03da) (w 0xdf437a85050caa 0x149437183ed06ea 0x149437181e483e3 0xf240fec6f503cb)) (q (w 0x21fc1f681f1034a 0xc0435586930e02 0x143c3528801076e 0xfb41fa812283e3) (w 0x6941f88122842b 0x158c37d88d3042a 0x20041db830103e2 0x1ba4380850f0d4a))))) (q (q (q (q (w 0x1bb443f803907da 0x21fc059872c83e3 0x1a9440083bb013a 0x7c444281f10a1e) (w 0x11d424f843883e3 0x1954264823e842b 0xf9c27a84a712a6 0x1b8c3fb823b0a66)) (q (w 0x12944a9423d8a4a 0x13cc26484370483 0x7b416286bf0aae 0x19a41fc83c9047a) (w 0x2e405d86df0ada 0x25437186ed07da 0x1b5c04c87010042 0x1bcc0a183b705f2))) (q (q (w 0x89443f803703e2 0x143c35288010776 0x72424e423d8dd2 0xf426a81f30176) (w 0x8f419b837506fa 0x1bec2b186d70132 0xedc01082f9042a 0x1aac40086930776)) (q (w 0x1bcc0a1850f0d4a 0x89443f80390dd2 0xf60f886ed006e 0x1c4a0d4c47b0351) (w 0x20443888143035e 0xeec04e887f0a4a 0x1a9440083b705f2 0x7c401e88850a1e)))) (q (q (q (w 0xfc40d2403d806e 0x255c07e41a587ea 0x62428282c30aae 0xb1448541c9847e) (w 0x8f6162855683e3 0x90e37d80a30edd 0x1c2436e80a70dcd 0xb74154819c84b3)) (q (w 0xd9420980ff022a 0x1fdc298867504d6 0x1fcc12c83e90a4a 0xc040d2819d022a) (w 0xfa41f68507083e 0x28c379425d84b2 0x8f40ca42618ed2 0xccc26a817d0956))) (q (q (w 0x104c1e383910662 0x90c1f481150822 0x125405c8929033a 0x97413087f70a62) (w 0x1abc30886ed07da 0xdc1db86ab0d26 0xb2c2838251030e 0x31c12c83e90a4a)) (q (w 0x143c35288010776 0x5f643f8039007a 0x9840ce83010349 0x90c3f98929022a) (w 0x9641f4817d0ac6 0xfb42838187018e 0xeec1db86ed10fe 0xf428786a51002)))))) (q (q (q (q (q (w 0x7ec02c40398072 0x31e0f881c8807b 0xfa43fb81f10329 0x6960ca87f682fb) (w 0x18e2055c0ab0fed 0x1b34035806d001a 0x32c06780650102 0x1b72035c0ef01e6)) (q (w 0x23ea036c70b0166 0x1e1c355837506fa 0x143c3de85310db2 0x1c8c39d83df0156) (w 0xf2c1f687770e5a 0x21fc3fd85250dda 0x1b5a0e4c03907b6 0xd1c355423d8166))) (q (q (w 0x14c42878563092a 0x16c36f80ab0df6 0xdd41be80b30dc6 0x72411e83df0f7a) (w 0xf2c1ed83ed003e 0x149401b86ed0072 0x2bc374405b90fe 0x16e02d80b90157)) (q (w 0x1b9a0e4c143035d 0x1d8c02d823d8166 0x82c0c4405b80b6 0x2dc2b6420b8406) (w 0x35c11883bd0046 0x1abc2be80bb042e 0xef2128c6a51002 0xfe41ab866d12a2)))) (q (q (q (w 0x197a12ec3cb0f7a 0x9742c9866504a2 0x94635288010176 0x864041819904f5) (w 0x8cc30085af021e 0x7433280c50462 0xdfc2c9801b0046 0x200412e83bd06ea)) (q (w 0x42cd857d0b1e 0x143c46f86af0d4a 0x7602d80390146 0x16dc26781550399) (w 0x86416982cf04e6 0x8cc1bf837d0cb6 0x26fc1f080c50462 0xd5c00d80230002))) (q (q (w 0x1bb41de801d11be 0x1a942cd857d1002 0x1ba4051850f0d5e 0x16c01c83cb003e) (w 0x46439140018156 0x255a087c777003b 0x207c35f85570a0a 0x1c8c3c587770582)) (q (w 0x1e02087c10f0fe6 0x1b6414f8557096e 0x19c0f4869f05b2 0x32407281a10bd2) (w 0x8c2b685890b3a 0x9d408286770466 0xef405880ad021e 0x15f42d288010dda))))) (q (q (q (q (w 0x143c35786a50c22 0xf6c1f685070dd2 0xf7c02d80a70796 0x605580390002) (w 0x942033c22b0f01 0x143c37680390172 0x4f2128c05b0002 0x17dc2d8857f0846)) (q (w 0x9e405b82c90ace 0x8bc1de802304e2 0x200412880a7101e 0x1abc35286a30afa) (w 0x143c05d82170dda 0xf2c00f805b0002 0xe63c680018072 0xe400080b30e01))) (q (q (w 0x1d8c12387768003 0x16e05480908073 0xb2421189e90afd 0x82c25f84e284a3) (w 0x14cc1b1828703da 0x97629284a10a62 0x8c4117894d04a1 0x1e40224251877a)) (q (w 0x223c374404582b2 0x9be057801c82b3 0x1ba43bb87630222 0xe601b80390e76) (w 0xe601c80b304a5 0x2bc39184030335 0x7b2088c6e90e16 0x1c8c29a840300ce)))) (q (q (q (w 0x1ba43c580af0a4a 0x1e7c396406787b6 0x1ba439d878b00ce 0x1d8c28786a51002) (w 0x19040fd86ca80cf 0x31c13580ff022e 0x100c37187fd0fee 0xf8c0fe419b8df6)) (q (w 0x234c091419b8336 0x48e36f84030df6 0x100c09184d10335 0x2e437f86e70dbe) (w 0x66e03380b30072 0x66c2b181230dfd 0x19c05986e70172 0x11fc27240398072))) (q (q (w 0x100c3914067875a 0xc444ea813e8247 0x278a09fc3df07ba 0xeec11882510046) (w 0x9b42e9419b877a 0xe6448141fd9172 0x2bc091810e84a3 0x20041dd83db0dd2)) (q (w 0x44c283850f0d4a 0xae4172410f8072 0xeea066c1a7019a 0x1b7412c819b027e) (w 0x100c07c81f1019a 0x1b7c06c88e30786 0x2dc2be88010fca 0x1abc35286a30172))))))) (q (q (q (q (q (q (w 0x2ec37686e30dd6 0x43c05982170a1e 0xdc01c82250002 0x3e60898038819b) (w 0x14e43668495129d 0xa6c1e38391075e 0x1b6406384110826 0x1c2c08881150f0e)) (q (w 0x1c8c201873b0a0e 0x7a436c869e818f 0x174c3c0805d0b0e 0x133425a81c30b06) (w 0x31401180470d9e 0x41410c82330efa 0x31c4888275027e 0x15f42cd801f0f16))) (q (q (w 0x1bb435586930d5e 0x1f941e1803b061e 0xeec1ab83db0d46 0x1a9440083bd05f2) (w 0x1ba405680af0a1e 0x401c80cd01f2 0x1b8c0be86fe8003 0x244436e81150806)) (q (w 0x143c357857d042e 0xe406680b90dbe 0x42a000c0010166 0x94408540398106) (w 0x20e006816680bb 0x2642000c001110d 0x1a540c440c7860a 0x3e60dd80cd832a)))) (q (q (q (w 0x42e06c80b30039 0x43e37181310dfd 0x42c39d81310f15 0x4464e286e68217) (w 0x43e0598591021d 0x2ac01b82470215 0xda401b8247021e 0x8240c9410b8222)) (q (w 0xa1415c81e2821f 0x2e43b141318526 0x71c08f417d8e42 0xef400b832a8337) (w 0xbfc4ce401785fe 0xef41ca8262834f 0x1a2c181821f0952 0x16fc2e584cd0c42))) (q (q (w 0x71c08f85b90b7a 0x15344d2851d06f2 0x7c1558649016e 0x18b43f786a51002) (w 0x1f941e1803b0d5a 0x42af85090d46 0x78e18289b2838f 0x25e04b80a10591)) (q (w 0x18c03b82011161 0x1dfc0a181a880c7 0x1e2a0d4c2f90602 0x50c28541e98f6a) (w 0x7a63c581e90efe 0x7a40d381a90ef9 0x25c1f482990682 0x1ba43768159013a))))) (q (q (q (q (w 0x4143e141a98f16 0xd044df81e99366 0x6a442083bd06ae 0x1bb437480ad0162) (w 0xafc40086af0b36 0x42c2af85090d4a 0x41f983ef006e 0x10d420e86f48353)) (q (w 0x7c6379814308f6 0xb2437883410602 0x80617c8021034e 0xc64030804504d1) (w 0x1bc44a9801300f6 0x3bc19480cf0196 0xa641a78353002a 0x1b44df8975022a))) (q (q (w 0x8041db83db0452 0x1a9440082cb0a76 0xfb401b86ad0c5a 0x2dc37683f307de) (w 0x2ec1e0855f0a12 0x1bfc00083f70dbe 0x4e0d4810b0166 0x1bc4164830503e1)) (q (w 0xbe41ab81a70682 0x2ec0098841077a 0x6a437680b70166 0x157c28486a51002) (w 0xfcc1f780370216 0x7a437440138002 0xd04357859b137e 0xfcc1f7884106ae)))) (q (q (q (w 0x200404a83bd05d6 0x42af85090d4a 0xc140f886f0808b 0x2dc05d82c9034e) (w 0xd5c1a080450166 0x21041de82f905d6 0x1a944008013012a 0xdc085855f0a12)) (q (w 0x4e00083f307de 0x18b43528801002d 0xe4420b40178d5a 0x1c2c0608115065e) (w 0x1ab431686e90e46 0xef42838321078e 0x1a9440083b707b6 0xef41db808f13b2))) (q (q (w 0x200437480af0076 0x26241e182ed0d4a 0x157c28486a30fca 0xbbc4b340458002) (w 0x5a44d9812100db 0x11405682ff05fa 0x1fbc46386a50dd2 0x1f941e1803b05da)) (q (w 0x157c00985090d46 0x26f2022c0010216 0x1ba4050809d012e 0x1f941e1803b05da) (w 0x23c1db80450d46 0x14243528801077a 0x42c00980010abe 0xdc40c8806a80f7)))))) (q (q (q (q (q (w 0xa641f4821f12b2 0x1c8c3c58159022a 0x188c04a86af0b1e 0x24406080bf0592) (w 0xec05582ed0042 0x1a8c04787e50786 0x42c000855f0a12 0x86009804500f6)) (q (w 0x1e1a035c1431259 0x1ccc4ac837910ce 0xc14311840f0692 0x11bc035877f03c6) (w 0x1fbc357859b0f02 0xec17686ab0d26 0x142435187e50786 0x157c420835705f2))) (q (q (w 0xdc374877d0002 0x42c0108013008a 0x2b4374402180f6 0xf0c17681c70042) (w 0x142435187e50026 0x4e000810b0abe 0x4e009823d0ec6 0x9640ce81150305)) (q (w 0x1a82010c2250146 0x1160098225030e 0xe72035c3a30825 0x41c2a2832d09ae) (w 0x68407282db0066 0x5a406481a3032e 0x86c10c813d034e 0x18b434989110466)))) (q (q (q (w 0x1aac308857d0b4a 0x9d428486af0d5a 0xfdc009801f0abe 0x167c2e5863f076a) (w 0xd5c1a085b50b9a 0xbac00083f307de 0xb6a019c2fd05fe 0xa9440a807b9036)) (q (w 0x8543a5408f8386 0x12bc26b4091824a 0x8c0478152812f 0x244411984eb0432) (w 0x1a8c308857d0fde 0xcc13a85090d5e 0x17441da80130abe 0xfcc1ab85730c2a))) (q (q (w 0xce175800107de 0x6c0118939013d 0xd041da80131366 0x41f983ef06ae) (w 0x1abc2be859b05d6 0xd5c4df401b8a1e 0x1ba44d1801b011f 0x41f983ef0026)) (q (w 0x26fa00dc04505d6 0xfcc1f783570066 0xf0a019c2eb0002 0xbbc2ee409f8fce) (w 0x2014139821b0baa 0xac4157851d0b2a 0xd5c17581030c32 0xbf417f88c70076))))) (q (q (q (q (w 0x1a4413a85948143 0x127c02440ab85d6 0x1d2205fc08908ea 0x23544be40918122) (w 0x28430c82af1366 0xbfc1ab82eb0206 0x12c05540c185fa 0xbfc01d835707ba)) (q (w 0x68c26e404b85fa 0x103c16782d10466 0x28406080ad018a 0x2624192804b0206) (w 0xbac00082ff0646 0x166c3528357076a 0x1a4c3f786af0afa 0x1f941e1803b0d56))) (q (q (w 0x4c00d85090d46 0x8c16782328097 0x2b436789e3018a 0xd5c1da82eb0ad6) (w 0x10044a940a18076 0x28443a40c187fa 0x2ae01d89110156 0x18843198593043d)) (q (w 0x2842ca8273054a 0x12c05581030562 0xd5c17580130002 0x2004357857d0b36) (w 0xf0c01d87ef0d4a 0x6c28486a30fca 0x1bec05f86f28097 0x2fc3c340a18dfe)))) (q (q (q (w 0x86415b40ab8aba 0x180c2ee81cb0197 0x14744be80d505de 0xbf40b489b30ada) (w 0x2b405782eb05fe 0x1840b340e58162 0x25bc19a83fd0802 0x464107847f0fe6)) (q (w 0x273c30280ca80c3 0xc14311854b0396 0xd2410f851d12fa 0x244c24a88c90c3e) (w 0xbac00980010e16 0xf0c3f7878b06ae 0x32e3bb801b0fca 0x13ac29c826b0d0d))) (q (q (w 0xde44648547092a 0x1aac34986a30fde 0x32c1ee861f0a1e 0x3943be80610f0e) (w 0x4283804b0eee 0xed417582f907b6 0x1a943c5804506ae 0x2b435586930fde)) (q (w 0xc3c05787230162 0x143c35187e50786 0x12e00d80130dd2 0x1ddc3c3806110c5) (w 0x12c2af855d0156 0xbe41ed80010a0e 0x2bc391878b008a 0x1a8c3f283c3061e)))))))) (q (q (q (q (q (q (q (w 0x6e00d86e90a1e 0x4c00d89a30dd1 0xca200dc01f0ea2 0xb240d3834106a6) (w 0x2ec1e08017016e 0x143c356862d0dda 0x41f983ef0036 0x12e310821e808b)) (q (w 0x1fac40480391179 0x9cc0fe40398556 0xe408f4061837a 0x16ac2c085b900be) (w 0x159c266835306be 0xef405489bf0ada 0x1a94400858f0dda 0x17d442e86a30fde))) (q (q (w 0x143c357857d1222 0xfbc05c8033042e 0x2ec02280b707e6 0x6c009801f0002) (w 0xd5c01189908067 0x10b2022c3bd0462 0x173c17784990272 0xad415985dd0952)) (q (w 0x26fc06a851d12fa 0x1a2c15f86ed042e 0x215c0cd854c8157 0x2140cc89b88197) (w 0xad415981bf0b9e 0xd7c19780590196 0x16e408680ab06a6 0x13342c685ab0b02)))) (q (q (q (w 0x2a406b856d0ace 0x15f410b801f077a 0x1ab431687ef0b1e 0x71c35785f50172) (w 0x200409f80011312 0x1a8c3f283c30d4a 0x4c05b850f0176 0x1b2042c01b0dda)) (q (w 0xbfc17e81a70592 0x44c4808500db 0x1a9437680bb042e 0x2dc28786a30fca) (w 0x352042c01b0026 0xb242b685cf056a 0x8c412b8023033e 0x2ae1da83570b2a))) (q (q (w 0x25412c81b904f9 0x1bac37f804501cb 0xfcc0598033016e 0x428383ed07de) (w 0x1bb405d8217044a 0x1a9440086af0afa 0xce009801b0a1e 0x302022c3fd12a5)) (q (w 0x1bfc4df80e5069e 0x188c33286db0b26 0x141c1de80a701ae 0x200437680bb044a) (w 0x1a8c3f283c30d4a 0x2dc05580b90dbe 0xf0c0e380850dd6 0x2ec10b80330166))))) (q (q (q (q (w 0x1fbc3f2857d0dda 0x143c35780b90d46 0xce00d80130002 0x85c155803900c1) (w 0x39437f40398dda 0xd6c1a880390dd6 0x69c1a0805f0602 0x141c1f683ef07e6)) (q (w 0x15f43088225003e 0x2e435187ef0b1e 0x268c00086af0bea 0x12d406b80a7076e) (w 0x159c2c0856d0b56 0x26c37680bb0152 0x1a9440080330776 0xe6009801b0a1e))) (q (q (w 0xff4078836f12a5 0xfa448982950802 0x1bac12c86ff01ca 0x71c030c0950dbe) (w 0xcc4d183bb0072 0x200437682250a0e 0x4c28780b90d4a 0xd4c1a040338036)) (q (w 0x69c00b83290592 0x22d200bc6ad0c5a 0x8c41ab80230846 0x5c0108039877a) (w 0x1bb405d850707b6 0x157405c88010afa 0x17741f983ef07da 0xf0405b86a50a7a)))) (q (q (q (w 0x1abc10b80330002 0x5e009801b0a1e 0x2cc00b80610775 0x1a9440082250a0e) (w 0x6c009850f0172 0x5e00080330abe 0x10041fe897112a5 0x96437f86fb0042)) (q (w 0xef411286df0dd6 0x85c283898900da 0x1a9440086ed0176 0xcc2ae855f0172) (w 0x1a8c3f280b30002 0x6c00980b70a1e 0x894030402187b6 0x11fc4c2817a80c3))) (q (q (w 0x20410986fb041e 0x1bac06e80e301b2 0x25641f0805f029e 0x19942c088571012) (w 0x147429f85cf0c46 0x1a4164856d0ace 0x8c135819f0bba 0x8bc01c8357025a)) (q (w 0x85c03083bd0462 0xdc1ed88010dda 0x2ec00f85070042 0x2e42c7857d0d4a) (w 0x15742af86af0bea 0xf0c05980010066 0x2dc28786a30fca 0x5e00d8013002e)))))) (q (q (q (q (q (w 0x2cc00b80610775 0x200405c80330abe 0x4c00d850f0d4a 0x1bda000c5070002) (w 0x43c180010166 0x4e23683888003 0x5e38b809d0df9 0x6e38d809d0e01)) (q (w 0x7e381809d0dbd 0x21ca010c46d11dd 0x12ec21e40338282 0x17e18089be806f) (w 0x138a030c40100d5 0x7b429782030982 0x1e2405986fc80d7 0x10ca042c0010103))) (q (q (w 0x622055c49f08ea 0x19ec21540c1894e 0x38e42a830c81af 0x1e02072c0b30de9) (w 0x8407240ef8042 0x3c604280ef010a 0xc7c0ad83b30875 0xeda081c5030026)) (q (w 0xe94037410b9066 0x3c41258084821b 0x51418640f18222 0x13dc218843306c2) (w 0x249a08fc4790a62 0xe8c035412187d2 0xe4420c842680d7 0x134c2728037061e)))) (q (q (q (w 0x65410582d50976 0x4f6281847d0512 0x1ea09fc13b1061 0x70c09d85e9055e) (w 0x1b04327857d0466 0x1ee1de86b90c16 0x19120a0c1eb012d 0x54e1de8835044e)) (q (w 0x1eaa0bdc8a70785 0x20320c1c46d0902 0x140c0094191878a 0x17602e82de8027) (w 0x159c0f584af0b4e 0x217405b80bb1302 0x9d430885f50d26 0x241c09d864f0c96))) (q (q (w 0x85c17e8831077a 0xcaa09dc0b90556 0x17d4315811d0032 0x193c325827304da) (w 0x85c41883bd120e 0x1fbc2dc80ca8033 0xbfc2f084cd0fd2 0xaac10b88310462)) (q (w 0x278c01183bc823b 0x65e41488010462 0x6664a883950681 0x1a4c0f584af00b9) (w 0x1b1c36289810c22 0x16ac15586490bde 0x1b04065405d8ada 0x18a426a419b8bda))))) (q (q (q (q (w 0xd741a985410652 0xbbc1a083b70bba 0x2ec1e08951034e 0x20041f783f3042e) (w 0x26fa0cfc0f10136 0x67c1de83bb05f6 0x67e1f783f31002 0x69c19481990031)) (q (w 0x189c05b80bb0782 0x3c41f983ef033e 0x1b1434989768333 0xaac42e80cb1302) (w 0x1372065c4cd0b72 0x18ac349832f007a 0xd741a980cb0be2 0x85c0368341076e))) (q (q (w 0x159c2c089511002 0x15ec065403d8152 0x58401e83930622 0x3c405480b70176) (w 0x1742dc851d0336 0x85c0b080a9099a 0x2dc05d80b901e2 0x17c1dd403d8556)) (q (w 0x20a44008911077a 0x17e18080c680bb 0x1ea036c305027d 0x1ee27684eb02a6) (w 0x502063c21b00be 0x15b41a085cf092e 0x9b42be894d0592 0xef4483864f04e6)))) (q (q (q (w 0x12d4152405f80be 0xe5402688f88197 0x192c31583290656 0x4fe05681a7077a) (w 0xf84256863313a5 0x1a3c02f408f811e 0xb8202fc0c700ba 0x20a4152860b03e6)) (q (w 0x9d408289110ff2 0x26cc25a866507c2 0x28c1de83bb060a 0x136a063c0b1015a) (w 0x8bc4d8898d059a 0x15f43f287ef0d26 0x31c32786450c96 0x2c402f84ad066e))) (q (q (w 0x31e07880a3015a 0xdec0aa81eb0399 0x70c1e185d3054a 0x12d42be85f30b72) (w 0xc1436386c3099a 0x13ac10c807b0a8e 0x58402f84ad018e 0x2b405980f10146)) (q (w 0xa94277405f8162 0xbf41dd81c30072 0xe61de8305096a 0x17843f286db0785) (w 0xc144d986230072 0x2b405183bd05fa 0x152a01cc51d0162 0x1fbc0e1894d0196))))))) (q (q (q (q (q (q (w 0xe432786450afa 0x147405880ad0146 0x1af4084839a8073 0xa940f584af1006) (w 0x126435b40c78ba6 0x190c06381c30272 0xbf418289b3096a 0xe4276821900f6)) (q (w 0x2c402f833b0672 0xe607880a3015a 0xf202fc31f0889 0xf607880a70ac2) (w 0x2aa03dc3e90349 0x241a063c08909ee 0x437e40cb85f2 0x54e25385a28273))) (q (q (w 0xb1a01cc5610071 0x2fc29383a30752 0x2fe04480c70ce2 0x6ba0aac0b30f11) (w 0xa0a0cdc12d05f2 0xa6c06f419f832a 0x33c29a807f01da 0x18448689530a4e)) (q (w 0x1b7436f83e9022a 0x25441a0834f0df6 0x1bb405380950176 0xfbc1f983f707da) (w 0x3c4051887f0dd2 0x1b7409086de80ff 0xedc1ca89be819f 0x37e32286250652)))) (q (q (q (w 0x502076c11301e1 0xca44c0862d0d2e 0x1fa41ca849710ba 0xbf44a880df0682) (w 0x3b40cc80bb0782 0x2a4053809b02c2 0xfbc1f980f10dda 0x33a03fc07f0ac2)) (q (w 0xfb41fb807f0fea 0x29c051887f0002 0x149c4b0407f81e2 0x12843798953027a) (w 0xaec24a8367093e 0x25437a83e90dc6 0x45437d83e900c2 0x1ba405c86dd0dbe))) (q (q (w 0x28c053887f010a 0xbf405040cf81e2 0x1b741f480cf05f2 0x3c443f80a3014e) (w 0x2840c886f08143 0x1b7436f83e9022a 0x21fc37480b90df6 0x3c405380a3010a)) (q (w 0x89401e81868143 0x1fc07880a30dda 0x140c37a403d8142 0x1204050c51300ff) (w 0xf4067c7f50de2 0x3c405180850002 0xca41cb8058807b 0x189c2c083410656))))) (q (q (q (q (w 0x1b402e85670592 0x85c37681a70032 0x2ec05b83c10033 0x3c40b083f307de) (w 0x1763748059807a 0xbe443183db02c5 0x20a440083bd0776 0x12e403a816681bf)) (q (w 0x1394045896f07c6 0x1b3408b8211121a 0xcac1c8804700a6 0x2b41e081a70652) (w 0x1c8c06f86270162 0x260c3c086ed0f0e 0xfb401e887f010a 0xc841f783f307ee))) (q (q (w 0x17405980f100ba 0x9d4423828280bb 0x69c187890704d6 0x6610b86e30032) (w 0xbf403ac2c905dd 0x22e483891f05fe 0x4541f5806112a5 0x9ac13a86dd07d2)) (q (w 0x22e1e4851d0116 0xf8401185670cb5 0x244411883bd0776 0x1964329857d1002) (w 0x6419b83110786 0x58437a85030116 0x21423e803d10fe 0x1b7c10b80b70176)))) (q (q (q (w 0x1bec37480f10172 0xa0a00cc05d0dda 0x9ac385802387d2 0x15f439d89071222) (w 0x67a045c3bd0c9e 0x32407340ed87d2 0x22c10c88f907be 0x5a41de864f0b4a)) (q (w 0x9d41e18311061e 0x31402680030b3e 0x2b40588597020a 0xc8405980df0ca6) (w 0xc9403280ea8007 0xec4046800307ba 0x14c36681170422 0x9d408280c5008e))) (q (q (w 0xc3c26980ed0e16 0x37c2cb86530786 0x140c3c3873b0e46 0xc8437689830f02) (w 0x6405780038166 0x21443f80f100ba 0x11f40504019807a 0x21400086fb0fea)) (q (w 0x22043be405d8032 0x260c032c7810a06 0x21400c805d0166 0x2c41e0813e8033) (w 0xfbc1f986ed00bb 0x22e01e80190dd2 0x6dc293829d0a69 0x12440ee800d031e)))))) (q (q (q (q (q (w 0x226421e8013063a 0x10d425384a502e6 0xeec17c83db11ea 0x842368503077a) (w 0x45c07e408d883a 0x10041c7829f0d9a 0x12ac081854d04a2 0xc3c44c843b02ba)) (q (w 0x1f943f786930786 0x107404686450c96 0xe4281846d0efe 0x2bc37687230f02) (w 0x3c4112808b0dd2 0x14ec165808510fe 0x642b084d1007a 0x60c03240398642))) (q (q (w 0xe601c808500cb 0x5442e81411301 0x125418685f50d26 0x10cc42a864f0c96) (w 0x1bcc20e808d086a 0x47409686df0dea 0x4ec05d80b70fa6 0x214112816100b2)) (q (w 0xf429d82cb10fe 0x3c405c86ed09a2 0xc8401c80190ac2 0x33a00cc0390166) (w 0xe404280010166 0xf9c04140198032 0x130c115826507c6 0x262c3c085250d7e)))) (q (q (q (w 0xe64c7878d0e76 0x1ba4057878d0246 0xf600c887f010a 0x16612c86e300f5) (w 0x89402c891d0811 0x8ac1f182648117 0x1b8c29286bf03ca 0x33e20184088193)) (q (w 0x263c38086f50192 0x64042887f01cf 0x6601e80b3007a 0xf609280ab0e91) (w 0x5841e980210de9 0x43c17140858a0e 0x1f3a075c11905d2 0x2cc04240ed8fee))) (q (q (w 0x14186408581de 0x53c0d788550026 0x93449e40ef825a 0x2162838161010a) (w 0x20ba05ec1330179 0x1bd2078c13505fa 0x85c07886f311ee 0xa544b041038dca)) (q (w 0x23bc22f848e821f 0x46c14a83e9112e 0x40c04a82590dea 0x1a405e4103844a) (w 0x1a632786450bea 0xeea05ec0850205 0x1fc28b4103905a 0x1a2089c5070fea))))) (q (q (q (q (w 0x8bc118813300ea 0x1a610b864f0afa 0x197203ac0bd0225 0xf6c1da8539092a) (w 0x11ac3fa8512817b 0x140c28386f10227 0x144421e411d8dea 0x254c3238385098e)) (q (w 0x149c294836f0312 0x25841b380f309ee 0xa5408d891307d2 0x1b8c112809504b2) (w 0x46e03a86f50a06 0x269c1c383830825 0x129c0a5800511ce 0xf6c17c8431086a))) (q (q (w 0x1a406c83bb077a 0x144c05b80b90176 0x3c4379845f083a 0x1bd4281811d0236) (w 0x85c11286ed010a 0x1a603a850707a6 0x131c1c6838f04d1 0x1a603486ea80eb)) (q (w 0x22a208dc8ef0f01 0x1a4374405580aa 0x154c160840880d3 0x1de40c241238a4a) (w 0x89408782588267 0x141c089410f8a4a 0x44e37a86f10a02 0x131428984050909)))) (q (q (q (w 0x1afc37a850108be 0x3c43798779030a 0x1b8c37482170246 0x1c0408781130a02) (w 0x1a603480850dca 0x3c641a84ed01e1 0xe3435f410f826a 0x1baa089c5250aa6)) (q (w 0x1034016406980d2 0x1bd2016c28f031a 0x145c28a802d08be 0x1b9c03f82490dc6) (w 0x14a411088908247 0x4ee47084b10312 0x1bac03480850245 0x218c087877c80d3))) (q (q (w 0x43e05180b30efe 0x23d421983e712d9 0x1074091c49f0886 0x8941e2810f027b) (w 0x1194289861308ca 0x5061e2810e827f 0x5b4187814f1131 0x17943f285690786)) (q (w 0x16ec4d5414b8bc2 0x13620aec71f02e2 0x10ec24a89ab0956 0xc3c19185390ada) (w 0xef41e183db05fe 0x20043f286990776 0x5742e185c10b92 0x21c4119821904d6))))))))) (q (q (q (q (q (q (q (q (w 0x2c4059841d0296 0x52e0518057015a 0x191447387e50f09 0xbe418683bd000a) (w 0x52c096843510aa 0xf14059877d0f0e 0x1bb40518141083a 0x1e1a0a0c513027e)) (q (w 0xf14059877d00ba 0x144c0a083f307de 0x17609f86ed0146 0x174235845f021d) (w 0x43e235888080bb 0x3c202ec05d0c25 0x1e02078c13505fa 0x17602e813f8166))) (q (q (w 0xb20a0c2eb034d 0x238449a851708be 0x52e4e28249051e 0x275c17182bd0275) (w 0x2bc395828f0232 0x238449a8517005a 0x52c3b58249051e 0xb6034808500ba)) (q (w 0xb402ec503027d 0x19e431e402d80d2 0x216327864b0afa 0x1a208cc3d50105) (w 0x25e443d413b8166 0x1a409d878d0a4a 0xb6016898f005a 0x220209dc57d0465)))) (q (q (q (w 0x54c11f413f88ee 0x52e35f82c503da 0xb601684b300d1 0x1eec034c2fd1201) (w 0x1bdc059878282a7 0x128c0c2402d805a 0x1bcc09e86fa82bb 0x1bd4190845308b2)) (q (w 0x111c28387f507a6 0x2cc1e2877c827b 0x1e1a0b1c61308a6 0x10743be84590246) (w 0x2cc3c0877f078a 0x4f43098163088e 0x145412689350a26 0xb61b4802d088e))) (q (q (w 0x174016407f80fe 0x12e4272402d80fe 0x1fe25c84de80bb 0x251c186829301a5) (w 0x11742188433005e 0x4e2017c41d093e 0x9fc21a4123805a 0x57427041398862)) (q (w 0x4f615084b712ba 0x5240aec0d30619 0x59e01686fc82c7 0x138429384b9058d) (w 0x251c149820d114a 0x127c21984310612 0x115c37986fb083a 0x5a622386e508a2))))) (q (q (q (q (w 0x12ec0c981e705c9 0x3641d680671092 0x1b8c37480b90dbe 0x217c12d416d841e) (w 0xb940bb81ff035e 0xa5412c822e82e7 0x64c06c817304d6 0x1a9436f857d1002)) (q (w 0x143410b80b90d5e 0xcc2ae86e30dd2 0x1bec22486f3083a 0x1bc4112816902da) (w 0x48c0b384470dea 0x1b8c07586f881b3 0x5b409886f882db 0x1bc40b486e301b2))) (q (q (w 0x48c0b382250dea 0xf5412085a281b3 0x44c262848503ce 0x1de40c286bf12b6) (w 0x4f437d84490de6 0x1bd406c87010a0a 0x59c09184470dc6 0xb1c1d084e681b3)) (q (w 0x10c429382050612 0xbc33541318866 0x111c45541698eaa 0x1dfc05c872882db) (w 0x1144492874282ef 0x111c092812b0e6a 0x81425d816c8307 0x106457804082db)))) (q (q (q (w 0xbe42be89ad0869 0x2e43be418d8d5e 0x13dc09841918e4e 0x4c624f88a511b6) (w 0x4c4142820511fd 0x205c22b87c9093e 0x6663a284470eb2 0x10f20cfc4c512b5)) (q (w 0x114437941a1898a 0x1bc437281310347 0x1d3a0d2c183088e 0x48a0d3c76908a2) (w 0x1bea0d2c167034a 0x1d3a0d4c6e508ae 0x6a20dcc76f08ae 0x6960b38123034a))) (q (q (w 0x127c10284bb09c1 0x1cdc0d381b903ce 0x111c0d28285051e 0x69606c81670246) (w 0x254c29483e31031 0x212425c84bb0312 0x1bc41d6896f00ce 0x48c22386e7041e)) (q (w 0x69e37181a501b2 0xcc15c82d502f1 0x5e620e82370286 0x111c37383bf106e) (w 0x3640b381a702c2 0x1bd409181a50dc6 0x10c4147816281b3 0x107424f802f0866)))))) (q (q (q (q (q (w 0x111c451875b0eae 0x5140ae8430805f 0x57620e80ab093e 0x1bd437d84470de6) (w 0x116c22a844f005e 0x127c37941638642 0x1b8c0f384bb09c2 0x58c37a86fb041e)) (q (w 0x116c22a844f005e 0x48c22380d90642 0x115c3e440d982ce 0x5140d741238eb2) (w 0x265c3ab41638616 0x13dc2bb41678eaa 0x127c40988a507b6 0xeec3d0863c834b))) (q (q (w 0x69e4148801057e 0x36209ec4670279 0x5ca016c02d02aa 0x2cc06c41b99002) (w 0xa4c0c2819e837f 0x11cc098418583ce 0x67e1d689948263 0x1df43c381310efd)) (q (w 0x5a446041318e76 0x1d220b4c1610f56 0x60e22b81610306 0x11440e1c0b30261) (w 0x1e1a0e3c00108ae 0x6640b681cb8166 0x5a400081e7050a 0x115c0c181c7051e)))) (q (q (q (w 0x184c0b4c00102c2 0xeb442481928333 0x83c00e872305ca 0x2cc22380af038f) (w 0x107c05986b50002 0x72c0cc81c30002 0x70e059826e8333 0x6640e6c0b30e75)) (q (w 0x2b400a88b48333 0xeec09c83570162 0x1a94422880105f2 0x48c28680a3083a) (w 0x111c3a9874f0eae 0x64c0b940158002 0x2bc0e187230af2 0x20043f783bb07b6))) (q (q (w 0x143401986a50d46 0x111c3c086a9083a 0x542fe80b30002 0x2cc000844909a2) (w 0x5e435440158aba 0x1d4412384470f02 0x2cc00084d1002a 0x5a40cc80b30e76)) (q (w 0x1df409e8780802b 0x73405981238f1a 0xdb408c41398396 0x1fdc2d185550226) (w 0x1aa429285050266 0x2cc08cc78d0f02 0x4ce000813909a2 0x14d427f83d705e9))))) (q (q (q (q (w 0x1d343a285250a0a 0x4cc00781290256 0x1094422400f802a 0x71c3be4015903a) (w 0x422380b30ea2 0x72c00783f702d2 0x64c0dc86a48253 0x107407580330a1a)) (q (w 0x1e043548723003a 0x5a40598751088e 0x4268800f07ee 0x3e0e681290aba) (w 0x107c0df81230d51 0x364016800f0002 0x4c42688118803b 0x3c000801d037e))) (q (q (w 0x3640e680d9005a 0x1040b68758801f 0x19a00ec41f0eaa 0x2cc35a87810976) (w 0x3ae000841f0083 0x3ac08cc0b30d51 0x7415c8001083e 0x8140b3401d8002)) (q (w 0x48e2be89ac81d7 0x2114286841d0319 0x3ac3ad855d0eb2 0x4223874f0eae) (w 0x1dfc0cf877c81d7 0x48c0d741298166 0x211428682f90d5e 0x1d8c3c087870aba)))) (q (q (q (w 0xae409480b30efe 0x9ac0f3801d01d6 0xa3c14a8709050a 0x1eda00ec169039a) (w 0x6143c040eb833e 0x3c00e80b30f1a 0x3640e680d9005a 0x7622980f0801f)) (q (w 0x57427084bb03cd 0x83c3bf8781093e 0x242091c001088e 0x494095874301c6) (w 0x48c3c340098012 0x111c22d802f0012 0xc840008455089e 0x3c06c802d0166))) (q (q (w 0x21841ed87b48013 0x3e17e8801057e 0x1baa00ac0150001 0x66c40e402d8012) (w 0x24259402f908a 0x8442734009805a 0x62416a81a0805b 0xe8402e40918a0a)) (q (w 0x12ec101806680bb 0x36612788ee80cf 0x38e3fa88830df9 0x554091c503021d) (w 0x12dc25c86068253 0x38e09480e28263 0x7bc1dd827512d5 0x128c0c4412987b6))))))) (q (q (q (q (q (q (w 0x24165824e8267 0x38c3d988ef0273 0x119423387b281c7 0x81c44a40e381c6) (w 0x55625c8316827b 0x1eaa0aec1cf09c1 0x93c28a4167878a 0x5b626084de82d3)) (q (w 0x1e020aec1d902b9 0x38e071817381ca 0x13c4279894b1149 0x5a20bcc471093e) (w 0x11c40bc80090596 0xd2c0d5843282d3 0x93c47786f482f3 0x114c07880a30596))) (q (q (w 0x119437a41858012 0x114c07880a3030a 0x23b444187ce81e3 0x3c607880e2830b) (w 0x6363bf80b30de5 0x93c44b40f181e2 0xb2c078876b0327 0x34c4b640f18012)) (q (w 0x229427b84310866 0x3c20ccc471093e 0x64c3ac40f182d2 0x3c607880090596) (w 0x5a600e80a30df9 0x10cc0c9c45d0f95 0x193c2be8233025a 0x1c5c05382750776)))) (q (q (q (w 0x204c27b83db07d2 0x1f0424f8009114a 0x64c1a5419b82d2 0xfa414d808909ee) (w 0x66c0b487c1093e 0x38c07887710eba 0x68622e88f08327 0x25cc09681ab8f96)) (q (w 0x5a43e0849f0a5a 0x6c40d541b98336 0x6e40448529053a 0x1f0424f80090596) (w 0x1c5c053819b02d2 0x3c43ae81930ee2 0x11343e440e381c6 0x1f3c2d184950852))) (q (q (w 0x19e409a810309da 0x4ea078c3bb0c96 0xeec078864f04d6 0x146c43440f1826a) (w 0x40e29c8535092a 0x11342d184950109 0x9ac13a87150e36 0x193c2be81350466)) (q (w 0x1ec48e81908277 0x140c08787410f6e 0x15620c8c7cf02d3 0x19d41a185510806) (w 0x5a41f481910a4a 0x16f4318839a82d3 0xeec1a98051095a 0x216c0b884d702ae))))) (q (q (q (q (w 0x2c4042809701d2 0x69c24a85c30d1e 0x158422681f70a72 0x5c2028c1350012) (w 0x8cc2f285690186 0x2cc028826b0e4a 0x242b0844d03ee 0x1ea43788051826a)) (q (w 0xfa4281810f0f62 0x14437a408582d2 0x1460b483e90f92 0x1c41d383fd0bad) (w 0xf140bb81150242 0x38c04280510f52 0x136405a89a880a3 0x12ac39380350786))) (q (q (w 0xa4442d817107da 0x15a434988fd10f2 0x17842f282650fca 0x8cc182818b092a) (w 0x4a41de85350a62 0x4d409d852504ea 0x1edc38781f7089a 0x1d043ce87b10f52)) (q (w 0x241658503021e 0x1c62658878806b 0x2e413282910e55 0x1d143e787810a4a) (w 0xf6c076818b131e 0x2401a82cb01e2 0x11201ac0350f72 0xe1420884170756)))) (q (q (q (w 0x41c3fa87270da2 0x4a407f81050202 0x158409a82750e4a 0x43c3d887a90e1e) (w 0x9d438940858a06 0xeec327857d0466 0xebc36a4097826a 0x1c9407f8107082e)) (q (w 0x1c4c3d5816704ea 0x1f242b0809707b6 0xd404287b90012 0xd600480e300a2) (w 0xd601a80a30239 0xd43aa81230eb1 0x233c2b783bc806b 0x17ac42b4051860a))) (q (q (w 0x216153815110b6 0x178c414860b0125 0x2ec25a81db045a 0x21410b813503ee) (w 0x24e2e18180810b 0x4fa04bc60b05b5 0x1ae430540b58a02 0x30629480c08187)) (q (w 0x2cc3be80b50f19 0x3b623b8184816b 0x1edc476845f0f55 0xd405a87f501da) (w 0x3b6127895e816b 0x1df2078c0090596 0x1462078c0f10166 0x1c3a080c4770272)))))) (q (q (q (q (q (w 0x9ac13a851b12c2 0x182c36082db0c92 0x85c05d80b7032e 0x25a083c0090556) (w 0x2ec387819704ea 0x41c1f68121016e 0x85c05c82ab0e4e 0x1ec40fb85610efa)) (q (w 0x3c437687f50202 0xd405a841f0012 0x3b43aa409781c6 0xd400482cb012e) (w 0x248c08087aa812f 0xd404b80a30fea 0x25e1aa867e806b 0xd43b381230ed5))) (q (q (w 0x2d622f80d8806b 0x24165801d0f8a 0x364051870081b3 0x1ec48e817681b3) (w 0x247413240ed8e86 0xa4432683bb07b6 0x2e448887290bce 0x3b4388877f042e)) (q (w 0x149428180090e86 0x2416580b5003a 0x28c045818681db 0x14e2045c0d901da) (w 0x3060ca85350182 0x1b8a06cc08b0f9d 0x24742ac40ed839a 0x1ee076807b01e3)))) (q (q (q (w 0x25a2038c11300e1 0x85c132891107b6 0x1c43c087130e8a 0x3c428085250012) (w 0x28c37a407180f6 0x22c06c807100f7 0x22e30986e480e3 0x740c6407180e2)) (q (w 0x5cc00482cb016a 0x125c15180d4803b 0x25442b6805b0932 0x19e404983c30cba) (w 0x192c40087e50fde 0xbf409a84590c8a 0x28c37680a9010a 0xe0443e405b8136))) (q (q (w 0x2f206cc3110726 0x2f615f866304d6 0xc9c2de897702ad 0x216c0b883c3096a) (w 0x170c329868f0126 0x21402d8861017a 0x1164376809b0152 0x4d4004856103ee)) (q (w 0x151426d405b85fa 0x198c305868f05b6 0x104c247839104d6 0xfb41fb819d022a) (w 0x25413082fd00b6 0x7dc22c80a30dee 0xfa400482430ac2 0x2416580b504b2))))) (q (q (q (q (w 0x7403d801d00e2 0x12b4346401d8116 0x226202dc3930702 0x24c418783271276) (w 0x17242f986930786 0x25f436386c30d8a 0x442038c1f708b2 0x760718035003a)) (q (w 0x26cc1ca82a501a9 0x21b405684b50782 0x15c02885d91096 0x1164097856103ee) (w 0xfa4060403585fa 0x1e40ef805e80a3 0xac1b5405f80fa 0xf6095803c8057))) (q (q (w 0x15203cc46702a9 0x130c03a405588b2 0x21623883e480eb 0x32202fc1d700bd) (w 0xbb406a408b8a0a 0x15c2e340938912 0x100c43d40ad820a 0x22a01cc6e90072)) (q (w 0x221c01c80b3019e 0x23cc27980848073 0x1b7c201814a810b 0xe40b940b58dc6) (w 0x1e04091877c8073 0x48c37a40bd8166 0x2f437840c1817a 0xa6401140bd8182)))) (q (q (q (w 0x166c06281050e16 0x226c429864f061e 0xc843bf886308a6 0x682011c73b00ae) (w 0x30624f8199046a 0x140c44b84650046 0x8e00487810642 0x1fbc31584890069)) (q (w 0x192c17683c10b92 0x226c429864f0c8a 0x10ea01ac05705fa 0x100426384130706) (w 0x45429c84a50106 0xa6401483e900a2 0x10f2064c41d0e76 0x53c21986930dde))) (q (q (w 0x314445812d0b32 0x3243858105015a 0x15c281845f083a 0x1dfc3c081f708b2) (w 0x1e1c22c8561006a 0x2405780230e46 0xd637480238166 0xe54056c04f1321)) (q (w 0x18ac17e886b10a6 0x1cfa067c89b0c96 0x12ac363843d0b92 0x1474038812d0c92) (w 0x140c17c8141086a 0x116402d841d08be 0x1c605b80bb03ee 0x200416d80dd0771)))))))) (q (q (q (q (q (w 0x200c36386c10c22 0xf7405640d58a9a 0xc3c328809f07be 0x1c406a84ab0876) (w 0x140c15580bb016e 0x116402d841d08be 0x2ec0a0407183ee 0x25c26d40ad816e)) (q (w 0xee4325869309ae 0xb6c16f827701ba 0x5440e040978186 0x147c41c8137106a) (w 0x195a061c4eb09d2 0x1a40b7849512fe 0x10ec21f8419029e 0xf0c2a7830f0956))) (q (q (w 0x193c2e484530642 0x226c32287ef0fca 0x13b40b2883881ab 0xd041aa8069085a) (w 0x214c194804f0592 0x193c2fa845305fa 0x226c32586790c56 0x2dc1f783f30782)) (q (w 0x1b2a027c0bb0012 0x7840fa84e50762 0x13c2a780d50956 0x19e405b80bb0186) (w 0x191432585f50fde 0xbf4229889b0c9e 0x1bdc00482ab0dda 0x1bca027c4650a06)))) (q (q (q (w 0xc8444b804f0182 0x13e01180350dea 0x19241f783c1019d 0x19e405b80bb0186) (w 0x191432585f50fde 0x16c17e889b0c9e 0x1bec37981f70ac2 0x243ed86ed0dee)) (q (w 0x1a602780350046 0x10f421d81d5036d 0x14e408184a50956 0x1b7414c83e900a2) (w 0x1b8c20e86ed00e2 0x1b7c0fb84590dee 0x117c00485610172 0xe9436540718a06))) (q (q (w 0x125425281f912a6 0xa408a85390826 0x195a060c29907d2 0xb7c0b780ff004a) (w 0x92061c6110b92 0x18bc02a86cb022e 0xd0c1c1807d0186 0x10c18f817502be)) (q (w 0x12ac21e843b029e 0x2b406086dd012e 0x1b7c03883ed07de 0x7dc2b0805b0172) (w 0x1ce437b86fb08b2 0x140c22f841d11de 0xaac01186ed0642 0x107c0278009006a))))) (w 0x24c1e1402580d2 0x2dc3f287ef0592 0xaac16d86090176 0x6b))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,991336),(1,2821383216933790385417535463558385952876601364),(3,37887460549781589250162963966414004372),(4,2072640),(5,119860593524869),(6,119860593524871),(7,1032518464258888779179355840585),(8,119860593524883),(9,75264155684696198229573766),(10,4722911473953585668116),(11,136349911810069),(12,92915846938689),(13,139648446742549),(14,1139547607003365496),(15,86871887822869),(16,136904701313193),(17,626472922188966781735542136852),(18,5132066193685581297409633322082324),(20,139102919237789),(21,108313439338637),(22,8892393620597372166289),(23,571997515388594648713924091924),(25,9335097462319832473769),(26,21270224031334017140091908595233718276),(27,74357830281905344559308966),(28,16980582526),(30,1139536611148849264),(31,9076843046387410083975),(32,596756014201313463161741713433),(34,1004415980292792344),(36,1130533264413204676),(37,1824000734870953990),(40,1139536611484385437),(44,9408978987265319698453),(46,8892375605649040023728),(47,74357461319985226751139983),(48,1085488470368190623),(49,7416379340485500854417),(50,136900539646006),(51,1085494517279613097),(53,626470505813427430125217325218),(54,454893802491117573),(57,10773389486384832880644),(58,8818584112559427944607),(60,9076883578784056991945),(61,15435472917),(63,8892393620598915989711),(64,2031736),(65,119860593524790),(66,9335174030110769086648),(68,1139548160853319900),(69,1148557008704356376),(70,31059742332329032814676110655854357016744102715412),(71,34894779011850233023436937081189076322049174372380),(72,631419546256495266526410383522),(79,3837346145833432154120),(80,136904768684056),(85,9335137994716478775460),(90,77078356160945321482108952),(94,2039880),(95,626470506108633883748926300316),(99,9335137994716076122276),(100,5132058766349421989188282032037942),(101,887242115498000404),(102,5131994375935777747448446611333268),(105,139101979844796),(107,3837377684776195489828),(108,572019281861664841),(109,96718788354523707256053781),(111,126039851832803853479616532),(114,1884215),(115,1139547603378561048),(116,911162558709718157057434591273),(117,76776124683523665716822088),(119,42041886261163275890644362772233904165),(122,1080973871396036632),(124,5131994375330945893751908688101423),(133,3984965149814424305732),(134,7711671380095188181124),(136,1474612),(140,1080989263015518233),(141,136904768421942),(142,16710696984),(143,626472924218568077830964969641),(144,1139532766012235933),(145,16711999689),(152,8892407130847169839230),(153,9335137999111840972962),(158,72845455265533977341075592),(159,136905708314825),(166,1026915284316102788),(169,68912756696696125531955220),(172,10469425173),(174,1085497268139057319),(177,1040457421494231173),(182,8892393620597372477615),(185,230),(186,101716705206406),(187,15302115428),(188,71335183677961894102442152),(189,12618428718318135394374),(190,12080889908),(191,15053115179580162408514),(193,1139500324043431977),(195,12080037909),(196,102266259734690),(198,1867876),(202,1139514621251829917),(203,8458012414493703604840307800293382),(204,9335174030110769086652),(206,98966649946133),(207,1139543212245459120),(208,1085497268072390820),(209,1026887242540720152),(210,12544925513334942113980),(212,1080956277666684952),(215,1040457421158686884),(217,1144045712428351662),(219,918843738142531741),(222,29233467235619820632305282683280144284232951414790),(226,12079800341),(228,1040457421158785193),(230,1335321),(232,126458468614348),(237,14905446628856040955950),(246,1139514621721690274),(266,9335137994714465509540),(276,32039965665502439871258630),(289,131953475846165),(300,12080873493),(302,77078356138414129206861986),(303,140202699489415),(328,1148555360443285663),(331,1139543211641315501),(338,14905541226988472623148),(349,626470506366937855769185632413),(355,981897982156251301),(362,1040433780048076967),(376,887298196832829572),(377,896305396087570564),(379,124804368744580),(390,112163609419908),(397,74357498236005667703144583),(450,120960776265888),(467,1139529466739499168),(492,75566055071195379098968221),(501,1139543210634739869),(543,1071984270166769830),(584,1144046262788087982),(602,1823994134176776196),(696,1139510222534189204),(698,229254953140297),(702,3547445),(717,3547417),(721,140204713017532),(738,3449129),(756,51177427936563469212387987540404125700),(762,3547447),(771,1144034165945630846),(776,3547457),(789,3481929),(811,109960826789897),(828,3481957),(841,3481969),(846,9408924974860010840240),(851,4722911454162711871520),(856,9371972920119112179817),(857,8412616104406569263134),(858,1026930674324283446),(875,69272722440216),(886,67),(892,1294360),(910,711649014467035166),(921,209542891183330601699414768575994742880940092198912004),(924,9335097462319832539309),(979,139102986404027),(986,7221164283057729943153543209590852),(1009,96718788228420168440864797),(1010,3383639),(1012,3383607),(1015,3383679),(1018,119305065267224),(1019,140204712886460),(1024,3416405),(1032,139104999612573),(1041,1139548159443640477),(1044,3416373),(1045,2793781),(1051,1080989263015518232),(1053,1121531562716209321),(1058,70376864907284),(1060,9335137996364538290345),(1062,1044961022798503973),(1064,1144046255405473857),(1066,9335097462319832735908),(1070,11437553318590417379366),(1072,186923755470921),(1079,900805692213108757),(1082,14093889002891697963059),(1083,14093889002893577035807),(1087,252),(1089,136904768807128),(1091,2080894),(1100,1121523316177813670),(1101,186923755315220),(1105,1035937876733272169),(1106,1139548160853319868),(1110,9408911461862038323366),(1122,9335043396581295685780),(1128,1148557009711145167),(1140,8892393620597372231855),(1146,1121526065091354820),(1158,1085489570752233617),(1159,1148555360108077278),(1160,1387144422915194909),(1168,136905372786904),(1169,136904701681880),(1172,1148557009375502556),(1175,96718751587136349269319728),(1179,1139543212245295261),(1184,9408911461862038323398),(1185,812120100536059364814025449509),(1188,584377824689863841435209760933),(1193,119860593524760),(1194,1080990362527146057),(1201,62870599741582824055120008),(1207,1139543212446818480),(1216,19948973304261589440970756),(1231,9076870068535266394151),(1241,224854557270020),(1242,108310486261780),(1248,122105418945716624359235621),(1249,792320313167227023218662678549),(1252,792320315233275877970602598421)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1227000 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x8e01180250de9 0x8c37280b30ea2 0x8e00e8039017a 0x111c24087ad0031) (w 0x14e42948132804b 0x8a021c1950a6a 0x1fd4050404f80ca 0x13c0598009004a)) (q (w 0x122c0a940258046 0x312027c019090e 0x20a029c10900a6 0x25bc27283e30972) (w 0x45c1d88211121a 0xc1f680530d9a 0x1d8c3c087870e46 0x2400c844b015e))) (q (q (w 0xe44d864f0b36 0x15608f820309cd 0x14c36683b10059 0xc8406f849f0b2e) (w 0x258c20380fc805b 0x4c21e803f03ba 0x1074281815b00ee 0x7cc2f4403f822e)) (q (w 0xb74170804d055e 0x1c2c0828275018a 0x14c366803f00a2 0x18442cd857d0162) (w 0x1e04441808d0c9e 0x1c8c01687870ac2 0x1bb43b1873b0efe 0x14ec19082cb015e)))) (q (q (q (w 0xe3c180030012 0xb62238479009d 0x2401680b30005 0x24016811a8007) (w 0x13e00186e8809b 0x1b740dd83e90085 0x1b405b89111302 0x1b8c42e80bb042e)) (q (w 0x1bec2fa857d0dce 0x58444d844b0c9e 0x13c00186ed0012 0x23d413580ca80a7) (w 0x8c202dc49f0332 0x17d42be885d01de 0x1b7c02d808d0c9e 0x1bd410b80b9083a))) (q (q (w 0x2416586e70de6 0x1bdc00c80530a76 0xc8401c8003009e 0x240118025005a) (w 0x84072804c8007 0x8c01280030496 0xe141d380448007 0x8e1f481150242)) (q (w 0x14da001c0030101 0x961ed82f90092 0x34c26f84bb03d9 0x10c40a4830d0752) (w 0x127c22e841d0342 0xe64e182de805b 0x116371809d0e09 0x231429481b5000d))))) (q (q (q (q (w 0x204414c80290a72 0x740ac800787d2 0x1bc2024c003012a 0x267c122404d90de) (w 0x1d408584ed0832 0xf9c206849512a6 0x14d429983db07c6 0x1d44a9404f8a06)) (q (w 0x53c1f3840d087a 0x13b433c82450f6a 0xbf443080d70c96 0x532029c00f0bda) (w 0xa5c1b884a10016 0x14c1ed82290a72 0x13e4293823b025a 0x3c2f6804f09ee))) (q (q (w 0x119449085030dda 0x1bcc17e86dd0dee 0x2540038123009a 0x8744e080d6801f) (w 0x250c06b404f89da 0xdc21f8419061e 0x18ac0278245029e 0x2184327864b0bea)) (q (w 0x12ec0dd82fd08a6 0xec408b813c809f 0xfcc04f80470cae 0x7b402782290622) (w 0xb2c05d84b5001e 0x140c00482ab0dda 0xbf422986f708ca 0x1b7404c80a50de6)))) (q (q (q (w 0x114091804d0166 0x182a007c095000e 0x36401c82290aea 0x1bec2b081f70176) (w 0x2cc37b86f30dba 0x2415586ed001e 0x2540038123009a 0x1b9404e8706801f)) (q (w 0x13605c801e808f 0x2540038047001e 0x1bd404e8712801f 0x12400d800f009f) (w 0x740018095000e 0x1c8c0648780800f 0x5c42e087ef10ee 0x15c2b081f708b2))) (q (q (w 0x1df43c687510f0e 0x4b409f86e9085e 0x2314278851b0a72 0xfa440889370532) (w 0x3e004809502b2 0x1004079810d0825 0x254c05c86df022a 0x51c0a484a50166)) (q (w 0xa6401488c50a72 0x5b44a9402987d2 0x2241f183e70816 0x10cc27984f70a26) (w 0x11c404281ed046a 0x3da024c49f0332 0x10340c480d100be 0x88411183e3080a)))))) (q (q (q (q (q (w 0x14e281823b118a 0x12440ee81df02f5 0x226421e8117061e 0x5ac0b8814f0cae) (w 0x15e22f841d0a06 0x17c21e8175010d 0xe4407a8005004e 0xac18681ed0956)) (q (w 0x215402984d701d2 0x15c0968073086a 0x1bec0fb841f044a 0x1ce449180090092) (w 0x140c22f8515083a 0x2ec25a85b30dea 0x183c3f285c50d26 0xe400f86090c1a))) (q (q (w 0x15840fb84590172 0x47419080490df6 0x2cc36e80a50132 0x11400d80470556) (w 0x25400786ed0052 0x1c00e80090006 0x22c201804c800b 0x13c29288110166)) (q (w 0x14292881102b2 0x8e2002c003003a 0xa6441184f904aa 0xfa400487710596) (w 0x25437e80170146 0xa002c0050006 0x2e40ce4007838a 0x3e12c83c50046)))) (q (q (q (w 0x13ec20383d912a5 0x139408a806109ee 0x56c25d86df006e 0x128410185031242) (w 0x1bd405c80430576 0x9641f4844b0486 0x61c00786f10dc6 0x2437b8019088e)) (q (w 0x5e0038003000a 0x1c00180e7030d 0x7e24f8054803b 0xfb40ed834f0069) (w 0x3f425a81b703f6 0xfc0ee80310d96 0x10f4009844100be 0x140c20e892302b6))) (q (q (w 0x7c12185610dea 0x7405c86df022a 0x5c37980510376 0x2a42238187001e) (w 0x1bdc37380190136 0xfa400386ed0dc6 0xc12c80050012 0x13c4408804e800f)) (q (w 0x92c01080031076 0x62001c005000e 0x8400184470f8e 0x14003824b0012) (w 0x20a430481bc8007 0x76c42e85ed0fd2 0x12d415582171302 0x1e0c78090800b))))) (q (q (q (q (w 0xeea001c0030101 0x42238845004a 0xc28686a51002 0x4e0d186e4801f) (w 0x3aa00bc1830e69 0x111c0bc876108b6 0x127c20e80030002 0x149c03c86068033)) (q (w 0x12fc26f401d89e2 0x149445283ad03da 0x2134119401f893e 0x111c0538275108a) (w 0x1434357857d0002 0x1d4422b87868043 0x1d44228877e8047 0x940598012804b))) (q (q (w 0x62009c0030002 0x422381790d3a 0x4c20e849f0006 0x22427880368033) (w 0xedc0f683db02ba 0x107421882f9034a 0x12f40e84025893e 0x24a426f83e307ce)) (q (w 0x111c45187cf075a 0xf8c0984027893e 0x7c00e84df0a62 0x10c40168309075a) (w 0x111c013841d0032 0x127c0018001002e 0x25240d040198026 0x3ec391401f883a)))) (q (q (q (w 0xa7c15880ff04ce 0x1a9c4978189071a 0x74c0d9838f05b6 0x67c26f81e1035a) (w 0x111c00f88a3075a 0x184429d849f002e 0x9ac2af850d0d5e 0xeb4474819e803f)) (q (w 0x7c01281ed1146 0x14343528801034a 0x4c24f80190abe 0x400b8009088e) (w 0x2cc0d440138006 0xc00980010046 0x4405c871c8027 0x100c041825f0016))) (q (q (w 0x128426f401787f6 0x141446880170752 0x221c29284b7121e 0x5e0018001088e) (w 0x26cc0bf401982e6 0xd5c18287330786 0x28c42283bb05f2 0x1bb4000844f088e)) (q (w 0x1a9440086af0b36 0x157c28686a30fca 0x3e200fc0b30f06 0x26041f48023822a) (w 0x2dc04a80a904b2 0x1ba442e80150176 0x17d4376801302c2 0x242af850d0d5e))))))) (q (q (q (q (q (q (w 0x212400f86e30006 0x42238009075a 0x1bc200ac0130006 0x113c00a86b50166) (w 0x44400180190002 0x7c37c4015831a 0x1ad405c86b2803f 0x640be8001003e)) (q (w 0x5dc00a80030012 0xfa415d4015802a 0x66268803d093e 0xc3416383ad00fd) (w 0x6405f83e307ce 0x10740d08431028a 0x241658001088e 0x5424f80130006))) (q (q (w 0x8b441583b68033 0x2ac218812d05f2 0x4b410a401f893e 0xef413582f90466) (w 0x15f424f8013001e 0x143435288010d5e 0x13cc468400f8006 0xf9c135801f03a2)) (q (w 0x168c10b83db07c6 0x127c3e787811252 0x540098001088e 0x6f200fc0030032) (w 0x184415582170176 0x157c28686af0afa 0x20040d2826b0f02 0x1bb400786a50136)))) (q (q (q (w 0x2400f855f0a1a 0x5840018001088e 0x6400a841f0026 0x622007c0190ed6) (w 0x19c00ac1ed0f4e 0x1d3425b88ac8033 0x10200fc1270256 0x73400a40258406)) (q (w 0xa5c0098001004a 0x1a9440083bb07b6 0x1bc2013c00f0006 0x1b8c227801500ce) (w 0xf6c14b80270de6 0x143435288010776 0x4c00080170abe 0x5e0018009001e))) (q (q (w 0xa6427b83eb0039 0x6e358801b1022 0x2c17b82f31281 0xfec1ff825f0022) (w 0x149425b890f04ba 0x6e223801f0036 0x761f480b302b1 0x25409285710089)) (q (w 0xa5c0128014803f 0xc0008013003a 0x560078017003e 0x1b7402e81e11391) (w 0xf8c1f383e912a6 0x6428686af0c22 0x113c37883ad1092 0x5437486f30556))))) (q (q (q (q (w 0x5c00d855f003e 0x3c0098001088e 0x560b980030012 0x34008800b05ed) (w 0xf9c27b88a500d6 0xf406380ab07c6 0x134400780150286 0x46441b400b8026)) (q (w 0x3600180010016 0x1a9405d80b7032d 0xec02582a4801f 0xcec1f783c310ea) (w 0x9cc3fb878d011e 0x4b4119823104d6 0xf6c1ab81af08aa 0xeec17c87870f06))) (q (q (w 0x4c0008845005e 0x1abc2be86ed0016 0x1fbc3f286a51002 0x1074010850d0d46) (w 0x460018009001a 0xfa400280230df1 0x1b8c37b87010176 0x107c0b0818704b2)) (q (w 0x107401980090dda 0x4223800d0026 0x26c05180950006 0x162002c0110152) (w 0x28c00286e3000e 0x4c20e80330022 0xc0008447001a 0x85c00740058222)))) (q (q (q (w 0x1dac3c0807b0a1a 0x2c000800512aa 0xc376800d083e 0x1cbc1618290800b) (w 0x141401980910172 0x4c0008447083a 0x1d244288525001a 0x1bea003c5630f0e)) (q (w 0x158c3c3800f8166 0x2c0018009000a 0xc4da81c8800b 0x46009800d000a) (w 0x88c17882d50635 0x8ec0b184f50442 0x56422a82990efa 0x7240a1873b0f0e))) (q (q (w 0x254223841d0066 0x34002800f002b 0xc00080130016 0x2c0598014801f) (w 0x44009800d000a 0x1ba00bc0030002 0x33414c80f300c6 0x36c36f86dd022a)) (q (w 0x215401982ab0172 0x18440a18447083a 0x20041db83db0d5e 0x254004850d0d4a) (w 0x4400a81c905f2 0xc000800b000a 0x340b180170dc6 0x1f8c05a40198026)))))) (q (q (w 0x1c0436b850501c2 0x64378401b844a 0x3c22a80170036 0x184440083b7002a) (w 0x428686af0d4a 0xbe400580030012 0x3400280110392 0x1c000c1730026)) (q (w 0x1f2400580030012 0x2400580010ac6 0x87f0006 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h28 h42 h43 h44 h51 h58 h59 h62 h76 h91 h112 h122 h128
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s1227000 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1214,(R u112 Z2417 112),Z3604⟩,⟨Z375,Z1527,Z2693,Z3817⟩,⟨Z780,(R u42 Z1729 42),(R u121 Z3026 121),(R Z3939 u76 76)⟩,⟨(R u21 Z1046 21),Z1983,Z3351,(R (R Z4058 u51 51) u91 91)⟩⟩,⟨⟨(R u1 Z44 1),(R u121 Z1268 121),Z2547,Z3649⟩,⟨(R u42 Z474 42),Z1554,Z2793,Z3854⟩,⟨(R u21 (R u1 Z847 1) 21),Z1818,(R u57 Z3124 57),Z3964⟩,⟨(R u21 Z1082 21),Z2043,Z3447,(R Z4090 u51 51)⟩⟩,⟨⟨(R u65 Z118 65),(R u11 Z1355 11),Z2644,Z3694⟩,⟨(R u11 Z567 11),Z1589,Z2842,Z3882⟩,⟨Z922,(R u37 (R Z1888 u5 5) 37),Z3225,Z3994⟩,⟨(R u21 Z1133 21),(R u43 (R u11 Z2188 11) 43),Z3508,Z4145⟩⟩,⟨⟨Z177,(R u21 Z1467 21),Z2676,Z3746⟩,⟨Z690,(R Z1632 u28 28),(R Z2907 u128 128),(R Z3920 u76 76)⟩,⟨Z989,(R u101 Z1932 101),Z3273,Z4033⟩,⟨Z1182,(R (R Z2353 u48 48) u62 62),Z3563,(R Z4167 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1219,(R u112 Z2468 112),Z3614⟩,⟨Z403,Z1536,(R u37 (R u21 Z2716 21) 37),Z3824⟩,⟨Z794,Z1750,(R (R (R Z3073 u44 44) u58 58) u59 59),Z3944⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1996 101),Z3375,(R Z4062 u91 91)⟩⟩,⟨⟨(R u65 Z67 65),Z1296,(R Z2563 u58 58),Z3654⟩,⟨(R u42 Z479 42),Z1559,Z2802,Z3861⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1839 u44 44),(R u121 Z3138 121),Z3973⟩,⟨Z1102,(R u112 Z2051 112),Z3470,Z4106⟩⟩,⟨⟨Z151,Z1433,Z2658,Z3710⟩,⟨(R Z644 u5 5),(R Z1601 u91 91),Z2852,Z3892⟩,⟨Z929,(R u101 Z1896 101),(R Z3233 u59 59),Z4010⟩,⟨(R u21 Z1143 21),Z2276,Z3515,(R Z4150 u51 51)⟩⟩,⟨⟨(R Z272 u5 5),(R u85 Z1487 85),Z2680,Z3753⟩,⟨Z695,(R Z1658 u128 128),(R u57 Z2923 57),(R (R Z3924 u76 76) u91 91)⟩,⟨Z1001,(R u101 Z1937 101),Z3318,Z4042⟩,⟨Z1190,(R u112 Z2371 112),Z3570,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1227,(R (R u112 Z2484 112) u128 128),Z3619⟩,⟨(R u11 (R u1 Z417 1) 11),Z1540,(R u101 (R u85 Z2742 85) 101),Z3828⟩,⟨(R Z802 u48 48),(R u43 Z1770 43),Z3098,Z3953⟩,⟨(R u85 Z1069 85),Z2011,Z3412,Z4071⟩⟩,⟨⟨Z88,(R (R Z1312 u28 28) u58 58),(R Z2588 u122 122),Z3661⟩,⟨(R u43 (R u11 Z521 11) 43),Z1563,(R Z2827 u51 51),Z3866⟩,⟨Z896,Z1861,(R (R Z3205 u122 122) u128 128),(R Z3979 u62 62)⟩,⟨(R u85 Z1107 85),(R u112 Z2057 112),Z3488,Z4110⟩⟩,⟨⟨Z158,(R (R Z1443 u76 76) u91 91),Z2662,Z3716⟩,⟨(R Z669 u69 69),Z1614,Z2859,Z3906⟩,⟨Z941,(R u37 Z1906 37),(R Z3258 u128 128),(R Z4018 u91 91)⟩,⟨(R u85 Z1157 85),(R u37 Z2291 37),Z3522,Z4154⟩⟩,⟨⟨(R Z298 u69 69),Z1506,Z2684,Z3769⟩,⟨Z722,(R u101 (R u65 Z1692 65) 101),(R u121 Z2935 121),(R Z3928 u76 76)⟩,⟨(R Z1015 u28 28),Z1958,Z3323,Z4047⟩,⟨Z1195,(R u43 Z2395 43),Z3577,Z1195⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 Z1242 57),Z2488,Z3637⟩,⟨(R u42 Z466 42),Z1545,Z2766,Z3832⟩,⟨(R u112 Z813 112),Z1798,(R (R Z3104 u122 122) u128 128),(R Z3959 u62 62)⟩,⟨(R u21 Z1078 21),Z2030,Z3436,(R Z4077 u62 62)⟩⟩,⟨⟨(R u11 (R u1 Z102 1) 11),(R Z1337 u122 122),(R Z2593 u122 122),Z3668⟩,⟨(R u43 (R u11 Z531 11) 43),Z1582,Z2838,Z3872⟩,⟨Z901,(R u37 Z1875 37),(R (R Z3210 u122 122) u128 128),(R Z3985 u91 91)⟩,⟨(R u85 Z1112 85),(R (R u42 (R Z2139 u41 41) 42) u44 44),Z3500,(R Z4141 u51 51)⟩⟩,⟨⟨Z162,(R u21 Z1452 21),Z2666,Z3724⟩,⟨Z683,(R Z1627 u28 28),Z2882,(R Z3916 u62 62)⟩,⟨Z968,(R u37 Z1911 37),(R Z3262 u128 128),(R Z4027 u51 51)⟩,⟨(R u85 Z1168 85),Z2325,Z3543,Z4160⟩⟩,⟨⟨Z343,Z1517,Z2688,Z3780⟩,⟨(R Z773 u75 75),Z1712,(R u121 Z2941 121),(R Z3935 u76 76)⟩,⟨Z1037,(R u37 Z1970 37),Z3331,(R Z4051 u91 91)⟩,⟨Z1201,(R Z2406 u48 48),Z3598,Z1201⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1215,(R u112 Z2418 112),Z3609⟩,⟨Z376,Z1529,Z2698,Z3820⟩,⟨Z788,(R u42 Z1730 42),(R u121 Z3027 121),Z3940⟩,⟨(R u21 Z1048 21),(R u101 Z1985 101),Z3352,(R Z4059 u91 91)⟩⟩,⟨⟨(R u1 Z45 1),(R u121 Z1271 121),Z2551,Z3651⟩,⟨(R u42 Z475 42),Z1556,Z2794,Z3858⟩,⟨(R u21 (R u1 Z849 1) 21),Z1819,(R Z3129 u62 62),(R Z3965 u91 91)⟩,⟨(R u21 Z1083 21),(R u112 Z2045 112),Z3454,Z4096⟩⟩,⟨⟨(R u65 Z130 65),(R u11 Z1358 11),Z2645,Z3696⟩,⟨(R u11 Z570 11),Z1595,Z2849,Z3883⟩,⟨Z924,(R u101 Z1889 101),Z3227,Z4002⟩,⟨(R u21 Z1140 21),(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3509,(R Z4146 u62 62)⟩⟩,⟨⟨Z186,Z1470,Z2677,Z3747⟩,⟨Z691,(R Z1655 u128 128),(R Z2909 u128 128),(R Z3921 u76 76)⟩,⟨Z990,(R u101 Z1933 101),Z3282,(R Z4034 u91 91)⟩,⟨Z1187,(R u112 Z2358 112),Z3564,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1221,(R u112 Z2472 112),Z3615⟩,⟨Z404,Z1537,(R u37 (R u21 Z2719 21) 37),Z3825⟩,⟨(R Z799 u48 48),Z1754,(R (R (R Z3074 u28 28) u58 58) u59 59),(R Z3945 u91 91)⟩,⟨(R u85 Z1060 85),(R u101 Z1997 101),Z3384,(R (R Z4063 u62 62) u91 91)⟩⟩,⟨⟨(R u65 Z68 65),Z1305,(R Z2565 u58 58),Z3656⟩,⟨Z480,Z1560,Z2806,Z3862⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1842 u44 44),(R u121 Z3144 121),(R Z3974 u51 51)⟩,⟨(R u85 Z1103 85),(R u112 Z2052 112),Z3471,(R Z4107 u51 51)⟩⟩,⟨⟨Z155,Z1435,Z2659,Z3712⟩,⟨Z645,Z1606,Z2855,(R Z3895 u76 76)⟩,⟨Z930,(R u101 Z1901 101),(R Z3234 u59 59),(R Z4014 u62 62)⟩,⟨(R u21 Z1144 21),(R u37 Z2278 37),Z3517,(R Z4151 u51 51)⟩⟩,⟨⟨Z284,Z1500,Z2681,Z3756⟩,⟨Z697,(R u37 (R u1 Z1666 1) 37),(R u57 Z2925 57),(R Z3925 u76 76)⟩,⟨(R Z1011 u28 28),(R u101 Z1938 101),Z3319,(R Z4043 u51 51)⟩,⟨Z1191,Z2375,Z3572,Z1191⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1228,(R (R u112 Z2485 112) u128 128),Z3620⟩,⟨(R u11 (R u1 Z420 1) 11),Z1541,(R u101 (R u85 Z2746 85) 101),Z3829⟩,⟨Z806,(R u43 Z1774 43),(R (R Z3099 u122 122) u128 128),(R Z3954 u51 51)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2017,Z3424,(R Z4072 u51 51)⟩⟩,⟨⟨(R u11 (R u1 Z90 1) 11),(R (R Z1314 u28 28) u58 58),(R Z2589 u122 122),Z3663⟩,⟨(R u43 (R u11 Z522 11) 43),Z1566,(R Z2829 u51 51),Z3868⟩,⟨Z897,Z1862,(R (R Z3206 u122 122) u128 128),Z3980⟩,⟨(R u85 Z1108 85),(R (R Z2112 u106 106) u107 107),Z3495,Z4111⟩⟩,⟨⟨Z159,(R (R Z1444 u76 76) u91 91),Z2663,Z3718⟩,⟨(R Z670 u69 69),Z1620,Z2875,Z3910⟩,⟨(R Z959 u51 51),(R u37 Z1907 37),(R Z3259 u128 128),Z4020⟩,⟨(R u85 Z1159 85),(R u37 Z2296 37),Z3524,Z4155⟩⟩,⟨⟨(R Z326 u5 5),Z1511,Z2685,Z3773⟩,⟨Z723,(R u101 (R u65 Z1698 65) 101),(R u121 Z2936 121),(R Z3932 u76 76)⟩,⟨Z1017,(R u37 Z1959 37),Z3325,(R Z4048 u62 62)⟩,⟨Z1197,(R u43 Z2399 43),Z3578,Z1197⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 Z1245 57),(R Z2511 u51 51),Z3639⟩,⟨(R u42 Z469 42),Z1546,(R Z2777 u62 62),Z3833⟩,⟨(R u112 Z819 112),Z1801,Z3105,Z3960⟩,⟨(R u21 Z1079 21),(R Z2033 u48 48),Z3439,Z4078⟩⟩,⟨⟨(R u11 (R u1 Z103 1) 11),(R Z1339 u122 122),Z2641,Z3670⟩,⟨(R u43 (R u11 Z532 11) 43),Z1583,Z2839,Z3875⟩,⟨Z903,(R u37 Z1879 37),Z3211,(R Z3986 u91 91)⟩,⟨Z1129,(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3501,Z4142⟩⟩,⟨⟨Z163,(R u21 Z1456 21),Z2667,Z3742⟩,⟨Z684,(R Z1628 u28 28),Z2884,Z3917⟩,⟨Z969,(R u37 Z1912 37),Z3263,Z4030⟩,⟨(R u85 Z1169 85),Z2329,Z3547,Z4161⟩⟩,⟨⟨Z344,(R Z1524 u62 62),Z2689,Z3782⟩,⟨Z774,(R u42 Z1723 42),(R u121 Z2942 121),(R Z3936 u76 76)⟩,⟨Z1038,(R u37 Z1971 37),Z3337,(R Z4052 u91 91)⟩,⟨Z1202,(R u112 Z2411 112),Z3601,Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1217,(R u112 Z2462 112),Z3612⟩,⟨Z377,Z1530,Z2699,Z3821⟩,⟨Z789,(R u42 Z1732 42),(R u121 Z3036 121),Z3942⟩,⟨(R u21 Z1050 21),(R u101 Z1986 101),Z3359,(R Z4060 u91 91)⟩⟩,⟨⟨(R u65 Z62 65),Z1288,Z2557,Z3652⟩,⟨(R u42 Z477 42),Z1557,Z2796,Z3859⟩,⟨(R u85 (R u65 Z862 65) 85),Z1822,(R u121 Z3132 121),Z3968⟩,⟨(R u21 Z1084 21),(R u112 Z2046 112),Z3458,Z4101⟩⟩,⟨⟨(R Z139 u75 75),(R (R Z1363 u28 28) u59 59),Z2646,Z3707⟩,⟨(R (R Z591 u28 28) u44 44),Z1599,Z2850,Z3884⟩,⟨Z925,(R u101 Z1892 101),Z3231,(R Z4004 u51 51)⟩,⟨(R u21 Z1141 21),(R u112 Z2266 112),Z3510,Z4147⟩⟩,⟨⟨Z247,(R u85 Z1475 85),Z2678,Z3749⟩,⟨Z692,(R Z1656 u128 128),(R Z2910 u128 128),(R Z3922 u76 76)⟩,⟨Z992,(R u101 Z1934 101),(R (R Z3288 u48 48) u62 62),Z4035⟩,⟨Z1188,Z2365,Z3568,Z1188⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1223,(R u112 Z2474 112),Z3616⟩,⟨Z405,Z1538,(R u37 (R u21 Z2720 21) 37),Z3826⟩,⟨(R Z800 u48 48),(R Z1760 u106 106),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59),Z3946⟩,⟨(R u85 Z1062 85),(R u101 Z1998 101),Z3385,(R Z4064 u91 91)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1310 u28 28) u58 58),(R Z2567 u58 58),Z3658⟩,⟨(R u43 (R u11 Z516 11) 43),Z1561,Z2814,Z3863⟩,⟨Z883,(R Z1843 u44 44),Z3194,Z3975⟩,⟨(R u85 Z1104 85),(R u112 Z2054 112),Z3472,Z4108⟩⟩,⟨⟨Z156,Z1438,Z2660,Z3713⟩,⟨Z647,Z1608,Z2856,(R Z3902 u91 91)⟩,⟨Z932,(R u101 (R Z1904 u69 69) 101),(R Z3236 u59 59),Z4016⟩,⟨Z1154,(R u37 Z2284 37),Z3519,(R (R Z4152 u51 51) u62 62)⟩⟩,⟨⟨Z288,Z1501,Z2682,Z3757⟩,⟨Z719,(R u37 (R u1 Z1672 1) 37),(R u57 Z2927 57),(R Z3926 u76 76)⟩,⟨(R Z1013 u28 28),(R u101 Z1939 101),Z3321,Z4044⟩,⟨Z1193,Z2382,Z3574,Z1193⟩⟩⟩,⟨⟨⟨Z35,Z1235,(R (R u112 Z2486 112) u128 128),Z3632⟩,⟨Z459,Z1542,Z2753,Z3830⟩,⟨(R u112 Z807 112),(R Z1788 u51 51),(R (R Z3100 u122 122) u128 128),Z3957⟩,⟨Z1076,Z2023,Z3427,Z4073⟩⟩,⟨⟨(R u1 Z91 1),Z1325,(R Z2591 u122 122),Z3665⟩,⟨(R u43 (R u11 Z525 11) 43),Z1571,(R Z2832 u51 51),Z3870⟩,⟨Z898,Z1867,(R (R Z3207 u122 122) u128 128),Z3982⟩,⟨(R u85 Z1109 85),(R u42 Z2135 42),Z3496,(R Z4112 u62 62)⟩⟩,⟨⟨Z160,(R (R Z1445 u76 76) u91 91),Z2664,Z3719⟩,⟨Z671,Z1621,Z2880,(R Z3911 u51 51)⟩,⟨(R Z960 u51 51),(R u37 Z1908 37),(R Z3260 u128 128),Z4022⟩,⟨(R u85 Z1166 85),(R u101 Z2304 101),Z3525,(R Z4158 u62 62)⟩⟩,⟨⟨Z331,Z1512,Z2686,Z3774⟩,⟨Z754,(R u101 (R u65 Z1703 65) 101),(R u121 Z2938 121),(R (R Z3933 u51 51) u76 76)⟩,⟨Z1020,(R u37 Z1960 37),Z3327,Z4049⟩,⟨Z1199,(R u43 Z2400 43),Z3579,Z1199⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u57 Z1248 57),(R u121 Z2516 121),Z3644⟩,⟨(R u42 Z472 42),Z1547,(R Z2778 u62 62),Z3835⟩,⟨(R u21 (R u1 Z836 1) 21),Z1810,(R u57 Z3117 57),Z3962⟩,⟨(R u21 Z1080 21),(R Z2035 u48 48),Z3445,Z4079⟩⟩,⟨⟨(R u1 Z104 1),(R Z1340 u122 122),Z2642,Z3680⟩,⟨(R u11 Z533 11),Z1587,Z2840,Z3880⟩,⟨Z906,(R u37 Z1880 37),Z3214,Z3988⟩,⟨(R u21 Z1130 21),(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3505,Z4143⟩⟩,⟨⟨Z164,(R u21 Z1461 21),Z2674,Z3743⟩,⟨Z687,(R Z1629 u28 28),Z2885,(R Z3918 u76 76)⟩,⟨Z972,(R u37 Z1913 37),Z3269,Z4031⟩,⟨(R u85 Z1170 85),(R u42 Z2336 42),Z3559,(R Z4163 u62 62)⟩⟩,⟨⟨Z346,(R Z1525 u62 62),Z2691,Z3813⟩,⟨(R Z775 u75 75),(R u42 Z1726 42),(R u121 Z2943 121),(R Z3937 u76 76)⟩,⟨Z1039,(R u37 Z1972 37),Z3339,(R Z4053 u91 91)⟩,⟨Z1206,(R u112 Z2412 112),Z3602,Z1206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1218,(R u112 Z2466 112),Z3613⟩,⟨Z402,Z1533,(R u37 (R u21 Z2710 21) 37),Z3823⟩,⟨Z791,Z1735,Z3052,Z3943⟩,⟨(R u21 Z1057 21),(R u101 Z1995 101),Z3372,(R Z4061 u91 91)⟩⟩,⟨⟨(R u65 Z65 65),Z1293,(R Z2562 u58 58),Z3653⟩,⟨(R u42 Z478 42),Z1558,Z2797,Z3860⟩,⟨(R u85 (R u65 Z868 65) 85),Z1825,(R u121 Z3137 121),Z3969⟩,⟨(R u21 Z1085 21),(R u112 Z2048 112),Z3469,Z4102⟩⟩,⟨⟨Z141,Z1431,Z2647,Z3708⟩,⟨(R Z640 u5 5),(R Z1600 u91 91),Z2851,Z3886⟩,⟨Z927,(R u101 Z1895 101),(R Z3232 u59 59),Z4008⟩,⟨(R u21 Z1142 21),(R (R (R Z2273 u76 76) u106 106) u107 107),Z3512,(R Z4148 u51 51)⟩⟩,⟨⟨(R Z270 u5 5),(R u85 Z1481 85),Z2679,Z3752⟩,⟨Z694,(R Z1657 u128 128),(R Z2911 u128 128),(R Z3923 u76 76)⟩,⟨Z995,(R u101 Z1936 101),Z3317,Z4038⟩,⟨Z1189,(R u112 Z2369 112),Z3569,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1226,(R u112 Z2483 112),Z3617⟩,⟨(R u11 (R u1 Z408 1) 11),Z1539,(R u101 (R u85 Z2736 85) 101),Z3827⟩,⟨(R Z801 u48 48),Z1765,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z3949⟩,⟨(R u85 Z1066 85),(R u101 Z2000 101),Z3399,Z4067⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1311 u28 28) u58 58),Z2580,Z3660⟩,⟨(R u43 (R u11 Z519 11) 43),Z1562,Z2815,Z3864⟩,⟨Z894,(R Z1844 u44 44),Z3204,Z3977⟩,⟨(R u85 Z1106 85),(R u112 Z2055 112),Z3475,Z4109⟩⟩,⟨⟨Z157,(R (R Z1441 u76 76) u91 91),Z2661,Z3715⟩,⟨Z648,Z1609,Z2858,Z3903⟩,⟨Z936,Z1905,(R Z3237 u59 59),Z4017⟩,⟨(R u85 Z1156 85),(R u37 Z2290 37),Z3521,(R Z4153 u51 51)⟩⟩,⟨⟨(R Z296 u69 69),Z1503,Z2683,Z3763⟩,⟨Z720,(R u37 (R u1 Z1678 1) 37),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),(R Z3927 u76 76)⟩,⟨(R Z1014 u28 28),(R u101 Z1941 101),Z3322,Z4046⟩,⟨Z1194,(R u43 Z2394 43),Z3575,Z1194⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 Z1239 57),(R (R u112 Z2487 112) u128 128),Z3635⟩,⟨(R u42 Z463 42),Z1544,Z2765,Z3831⟩,⟨(R u112 Z812 112),Z1797,(R (R Z3101 u122 122) u128 128),Z3958⟩,⟨(R u21 Z1077 21),Z2024,Z3433,Z4075⟩⟩,⟨⟨(R u1 Z92 1),(R Z1336 u122 122),(R Z2592 u122 122),Z3666⟩,⟨(R u43 (R u11 Z528 11) 43),Z1574,Z2837,Z3871⟩,⟨Z899,(R u37 Z1873 37),(R Z3209 u122 122),Z3984⟩,⟨(R u85 Z1111 85),(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3498,Z4113⟩⟩,⟨⟨Z161,(R u21 Z1449 21),Z2665,Z3722⟩,⟨Z672,Z1626,Z2881,Z3912⟩,⟨(R Z962 u51 51),(R u37 Z1910 37),(R Z3261 u128 128),Z4026⟩,⟨(R u85 Z1167 85),(R u101 Z2307 101),Z3534,(R Z4159 u62 62)⟩⟩,⟨⟨Z334,Z1514,Z2687,Z3776⟩,⟨(R Z772 u75 75),(R u101 (R u65 Z1704 65) 101),(R u121 Z2939 121),(R Z3934 u76 76)⟩,⟨Z1026,(R u37 Z1969 37),Z3328,(R Z4050 u91 91)⟩,⟨Z1200,(R u43 Z2401 43),Z3589,Z1200⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1256,Z2541,Z3645⟩,⟨Z473,Z1553,Z2790,Z3837⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1813 u107 107),(R u57 Z3118 57),Z3963⟩,⟨(R u21 Z1081 21),(R u112 Z2042 112),Z3446,Z4088⟩⟩,⟨⟨(R u65 Z117 65),(R u11 Z1353 11),Z2643,Z3690⟩,⟨(R u11 Z566 11),Z1588,Z2841,Z3881⟩,⟨Z908,(R u37 Z1885 37),Z3215,Z3992⟩,⟨(R u21 Z1131 21),(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3506,Z4144⟩⟩,⟨⟨Z165,(R u21 Z1462 21),Z2675,Z3745⟩,⟨Z689,(R Z1631 u28 28),(R Z2906 u128 128),(R Z3919 u76 76)⟩,⟨(R Z983 u91 91),(R u37 Z1914 37),Z3271,(R Z4032 u62 62)⟩,⟨(R u85 Z1171 85),(R u42 Z2347 42),Z3560,Z4164⟩⟩,⟨⟨(R Z349 u69 69),(R Z1526 u62 62),Z2692,Z3816⟩,⟨Z777,(R u42 Z1727 42),(R (R u121 Z2945 121) u122 122),(R (R Z3938 u62 62) u76 76)⟩,⟨(R u21 Z1044 21),(R u37 Z1973 37),Z3341,(R Z4057 u91 91)⟩,⟨Z1213,(R u112 Z2416 112),Z3603,Z1213⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
