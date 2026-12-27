import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2733475 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457353) (lf 57349) (lf 57349)) (node (lf 53330676293663) (lf 17047576702) (lf 53330676293663) (lf 53330676293663)) (lf 69823216607263) (lf 9371954918371161194702)) (node (node (lf 79790579942186610048679940) (lf 105562780467216) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 127005338443943) (lf 127007486189767) (lf 15638012073)) (node (node (lf 1220629) (lf 11274616867) (lf 1220629) (lf 1220629)) (lf 3154436111) (lf 7449731143) (lf 17114816731)) (node (node (lf 1261025489527685140) (lf 12885778496) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12282405017) (lf 15101272279) (lf 3375385))) (node (node (node (lf 1409359877) (lf 3375457) (lf 1409359877) (lf 1409359877)) (lf 123705863954585) (lf 140200551833759) (lf 1053968771944571074)) (node (node (lf 110512261243017) (lf 100065759117336) (lf 110512261243017) (lf 110512261243017)) (lf 10920940892388331929636) (lf 12101532530700077023300) (lf 139104127590573)) (node (node (lf 86321931657349) (lf 100066832859176) (lf 86321931657349) (lf 86321931657349)) (lf 8781505959783715618958) (lf 53331750412305) (lf 1720445434923434046)) (node (node (lf 10404369013426501148690) (lf 1925187) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12685107355) (lf 14967070875) (lf 3309861))) (node (node (node (lf 7231862348606289805445) (lf 3342703) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 319523) (lf 1597507) (lf 61029808136231)) (node (node (lf 17043571204103) (lf 92369446043676) (lf 17043571204103) (lf 17043571204103)) (lf 385059) (lf 8560262138234951729288) (lf 140203773452463)) (node (node (lf 30238247673863) (lf 12080144436) (lf 30238247673863) (lf 30238247673863)) (lf 106114751766673) (lf 14027432081) (lf 70926889590849)) (node (node (lf 10478020867438799962124) (lf 139651399532616) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 68723839311901) (lf 2072733) (lf 3309867))) (node (node (node (lf 13355901063) (lf 3539325) (lf 13355901063) (lf 13355901063)) (lf 125906229502117) (lf 125907571875973) (lf 57731273498665)) (node (node (lf 7674638247921714299016) (lf 92369580261406) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879686309) (lf 7315529805) (lf 2056371)) (node (node (lf 118209782161559) (lf 117659958689846) (lf 118209782161559) (lf 118209782161559)) (lf 12685058213) (lf 118761350267028) (lf 3547567)) (node (node (lf 105014032031887) (lf 126459138850916) (lf 105014032031887) (lf 105014032031887)) (lf 139100905971869) (lf 123710025195735) (lf 3350935)))) (node (node (node (node (lf 548871) (lf 3195211) (lf 548871) (lf 548871)) (lf 35736342732817) (lf 140200686117051) (lf 70925010329681)) (node (node (lf 92918464454791) (lf 123154966773776) (lf 92918464454791) (lf 92918464454791)) (lf 127005875364007) (lf 127007083520135) (lf 1941739)) (node (node (lf 15944596496389) (lf 548899) (lf 15944596496389) (lf 15944596496389)) (lf 7449468943) (lf 14966989007) (lf 2072701)) (node (node (lf 88520954929301) (lf 139650862661696) (lf 88520954929301) (lf 88520954929301)) (lf 12953493673) (lf 123709622509721) (lf 3490073))) (node (node (node (lf 2483200005) (lf 3514795) (lf 2483200005) (lf 2483200005)) (lf 88521223381137) (lf 1581121) (lf 130307766132933)) (node (node (lf 7379454317793767399556) (lf 109961363914776) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 97318121824421) (lf 12101532530700077006856) (lf 1957999)) (node (node (lf 99516339626117) (lf 109962437656616) (lf 99516339626117) (lf 99516339626117)) (lf 35737416605737) (lf 12396644407632502292496) (lf 140204511707358)) (node (node (lf 102815008776339) (lf 16912449603) (lf 102815008776339) (lf 102815008776339)) (lf 12550824091) (lf 15101288605) (lf 3309863))) (node (node (node (lf 4764803079) (lf 3408249) (lf 4764803079) (lf 4764803079)) (lf 29139809902597) (lf 1630403) (lf 13208364209916567142438)) (node (node (lf 96216999387271) (lf 10469531676) (lf 96216999387271) (lf 96216999387271)) (lf 1925293) (lf 12175328519692063703106) (lf 16040960209)) (node (node (lf 47832447049751) (lf 123157382692916) (lf 47832447049751) (lf 47832447049751)) (lf 12953460905) (lf 15101206673) (lf 3162371)) (node (node (lf 10537361549) (lf 14362173526) (lf 10537361549) (lf 10537361549)) (lf 106115557187765) (lf 53332690034775) (lf 3211569))) (node (node (node (lf 13745036271623) (lf 3506559) (lf 13745036271623) (lf 13745036271623)) (lf 1026915284316102788) (lf 8412634141899923931268) (lf 66527500738633)) (node (node (lf 1204243) (lf 10603749406) (lf 1204243) (lf 1204243)) (lf 12684992677) (lf 14027432133) (lf 137454121795762)) (node (node (lf 100615985488007) (lf 12214689846) (lf 100615985488007) (lf 100615985488007)) (lf 34638307581975) (lf 188022797295638) (lf 3211529)) (node (node (lf 8191210140627843104918) (lf 138553766936676) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738356244535) (lf 140202833862871) (lf 3473729)))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 1204357) (lf 1204357)) (lf 53328528744465) (lf 106115691307167) (lf 1585337444088922144)) (node (node (lf 84122371432581) (lf 9664659472) (lf 84122371432581) (lf 84122371432581)) (lf 1035923583082487942) (lf 127008023044231) (lf 1941613)) (node (node (lf 10182836929063844724740) (lf 15033172003) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 11879702671) (lf 16040714439) (lf 16980484285)) (node (node (lf 10268876937) (lf 14362894422) (lf 10268876937) (lf 10268876937)) (lf 100067639099544) (lf 14564270233) (lf 3391773))) (node (node (node (lf 10000343173) (lf 3539303) (lf 10000343173) (lf 10000343173)) (lf 123705863905425) (lf 11806492703664705601568) (lf 1062977070778040516)) (node (node (lf 95117487743109) (lf 126454038577176) (lf 95117487743109) (lf 95117487743109)) (lf 128104984289447) (lf 110514274869385) (lf 13503584176538449985582)) (node (node (lf 6641530511650192507012) (lf 126455112319016) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11215908654132681342992) (lf 15101206735) (lf 1148555359906676926)) (node (node (lf 981886983952629915) (lf 117661166649416) (lf 981886983952629915) (lf 981886983952629915)) (lf 35738222026805) (lf 1843405) (lf 3424553))) (node (node (node (lf 79187223900077411688054791) (lf 3506553) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 88255274414894044026257412) (lf 55530505183301) (lf 1071984270166999238)) (node (node (lf 113811198713999) (lf 123155772080156) (lf 113811198713999) (lf 113811198713999)) (lf 128655344124076) (lf 1695939) (lf 130857723298000)) (node (node (lf 87421443301523) (lf 15772057652) (lf 87421443301523) (lf 87421443301523)) (lf 12282405043) (lf 14698602707) (lf 3252619)) (node (node (lf 12684861581) (lf 139652339056726) (lf 12684861581) (lf 12684861581)) (lf 106115557138605) (lf 69825498701911) (lf 3522869))) (node (node (node (lf 13745036271621) (lf 3309953) (lf 13745036271621) (lf 13745036271621)) (lf 30239321546759) (lf 56630687899719) (lf 15638257893)) (node (node (lf 10134659219) (lf 123155906297886) (lf 10134659219) (lf 10134659219)) (lf 15906349229) (lf 1941709) (lf 1024101)) (node (node (lf 6715326495144419672198) (lf 139650191573046) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1396149973036613654) (lf 122610110881943) (lf 3211535)) (node (node (lf 1318945) (lf 15436021862) (lf 1318945) (lf 1318945)) (lf 35738356211743) (lf 140202833862815) (lf 3178821)))) (node (node (node (node (lf 1597587) (lf 3490135) (lf 1597587) (lf 1597587)) (lf 88521357631633) (lf 140200551866551) (lf 15101321377)) (node (node (lf 110512261111941) (lf 86871619387416) (lf 110512261111941) (lf 110512261111941)) (lf 57727649128487) (lf 1646665) (lf 15906676909)) (node (node (lf 10268876947) (lf 983075) (lf 10268876947) (lf 10268876947)) (lf 16040452263) (lf 16040714383) (lf 70927023726655)) (node (node (lf 1269787) (lf 15302418532) (lf 1269787) (lf 1269787)) (lf 4228358203) (lf 1827035) (lf 3490079))) (node (node (node (lf 11074117765) (lf 3211631) (lf 11074117765) (lf 11074117765)) (lf 8265006124671624773784) (lf 12953575585) (lf 1062977070777794724)) (node (node (lf 112711552868493) (lf 138548666662936) (lf 112711552868493) (lf 112711552868493)) (lf 11879653513) (lf 119311039013001) (lf 17114718415)) (node (node (lf 47830433718291) (lf 138549740404776) (lf 47830433718291) (lf 47830433718291)) (lf 12953460911) (lf 14027432137) (lf 70927023808609)) (node (node (lf 33537051025429) (lf 13422649416) (lf 33537051025429) (lf 33537051025429)) (lf 35738221977629) (lf 15101173917) (lf 3162411))) (node (node (node (lf 13355786375) (lf 3375485) (lf 13355786375) (lf 13355786375)) (lf 99517145063557) (lf 13758963909) (lf 1071983720075411622)) (node (node (lf 1187857) (lf 10469965852) (lf 1187857) (lf 1187857)) (lf 3288702989) (lf 1925339) (lf 130857454665904)) (node (node (lf 100615985504407) (lf 105565330604086) (lf 100615985504407) (lf 100615985504407)) (lf 12282388627) (lf 1777861) (lf 3350935)) (node (node (lf 86441664369572614550798350) (lf 15772418144) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 139101174472877) (lf 69825498701855) (lf 3506487))) (node (node (node (lf 22541666230281) (lf 9663963152) (lf 22541666230281) (lf 22541666230281)) (lf 56628540137479) (lf 56630687883271) (lf 15638257833)) (node (node (lf 12013723795) (lf 15771877406) (lf 12013723795) (lf 12013723795)) (lf 3288719399) (lf 5436465223) (lf 206716776947816)) (node (node (lf 18143619768341) (lf 117660629778496) (lf 18143619768341) (lf 18143619768341)) (lf 105015642742935) (lf 999917878962176150) (lf 3277077)) (node (node (lf 18144022437905) (lf 1925240) (lf 18144022437905) (lf 18144022437905)) (lf 69823350956063) (lf 140202699579599) (lf 3227975))))) (node (node (node (node (node (lf 286725) (lf 3490121) (lf 286725) (lf 286725)) (node (lf 18143888220177) (lf 16912449656) (lf 18143888220177) (lf 18143888220177)) (lf 96114251527134608856825886) (lf 8265145767599913156766)) (node (node (lf 79791760533807327459983364) (lf 9664225296) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 127005875314855) (lf 113812943986823) (lf 1049465172316979368)) (node (node (lf 15944596496403) (lf 12080021539) (lf 15944596496403) (lf 15944596496403)) (lf 7449468967) (lf 5302181903) (lf 17114816699)) (node (node (lf 1261021641035644936) (lf 15772155968) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12953510057) (lf 14564384969) (lf 3408153))) (node (node (node (lf 4630585349) (lf 3408225) (lf 4630585349) (lf 4630585349)) (lf 106113677910161) (lf 140200551768223) (lf 1876069)) (node (node (lf 6198790635083801870468) (lf 105563317338136) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 10920940888539839889416) (lf 12101424440460528091144) (lf 130307497500845)) (node (node (lf 99516339658901) (lf 105564391079976) (lf 99516339658901) (lf 99516339658901)) (lf 1450033) (lf 53331750395977) (lf 1720445434923302974)) (node (node (lf 87421711769747) (lf 1597547) (lf 87421711769747) (lf 87421711769747)) (lf 16845873339) (lf 16846119067) (lf 3326245))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (lf 1351717) (lf 565315) (lf 1612349146718330950)) (node (node (lf 9961593105863934074886) (lf 98966515908636) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 10994736881380318609442) (lf 8560262142083443769480) (lf 131407143362735)) (node (node (lf 47830433718279) (lf 13087703092) (lf 47830433718279) (lf 47830433718279)) (lf 12953460909) (lf 15101206729) (lf 70926889394241)) (node (node (lf 10478020867438799912972) (lf 123159664394326) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 33538661785629) (lf 16980222109) (lf 3326251))) (node (node (node (lf 13356032135) (lf 3359103) (lf 13356032135) (lf 13356032135)) (lf 125905692565637) (lf 15369609413) (lf 66527500755017)) (node (node (lf 7674638256168252850316) (lf 98966650126366) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12685025453) (lf 5436448781) (lf 1859795)) (node (node (lf 100615985488019) (lf 123157516910646) (lf 100615985488019) (lf 100615985488019)) (lf 12148056213) (lf 1761367) (lf 3383707)) (node (node (lf 122608365592731) (lf 15301697636) (lf 122608365592731) (lf 122608365592731)) (lf 7084401006900703232156) (lf 140202833862875) (lf 3375425)))) (node (node (node (node (lf 548883) (lf 3244363) (lf 548883) (lf 548883)) (lf 53328528777233) (lf 106115691372719) (lf 53332689952801)) (node (node (lf 110510650499207) (lf 125353990062096) (lf 110510650499207) (lf 110510650499207)) (lf 127005875298439) (lf 127008023109831) (lf 1958123)) (node (node (lf 29139004497941) (lf 1597475) (lf 29139004497941) (lf 29139004497941)) (lf 91277957943850287122137102) (lf 16040730831) (lf 1711438235534458940)) (node (node (lf 10805780631) (lf 13422362691) (lf 10805780631) (lf 10805780631)) (lf 12953493657) (lf 119311441666201) (lf 3522841))) (node (node (node (lf 4630683653) (lf 3539297) (lf 4630683653) (lf 4630683653)) (lf 123705863938201) (lf 35738356162593) (lf 130307766132901)) (node (node (lf 1155085) (lf 117657945423896) (lf 1155085) (lf 1155085)) (lf 11342766245) (lf 114912455614661) (lf 69826438291535)) (node (node (lf 10537312389) (lf 117659019165736) (lf 10537312389) (lf 10537312389)) (lf 35737416605713) (lf 123709085573321) (lf 140204511707326)) (node (node (lf 120407194820755) (lf 16913031292) (lf 120407194820755) (lf 120407194820755)) (lf 16845856923) (lf 2072795) (lf 3326247))) (node (node (node (lf 4764852231) (lf 3424633) (lf 4764852231) (lf 4764852231)) (lf 55528894308389) (lf 1728707) (lf 1612349146650951718)) (node (node (lf 113809185431687) (lf 13087506460) (lf 113809185431687) (lf 113809185431687)) (lf 1532079) (lf 1695949) (lf 16040927409)) (node (node (lf 47832446984199) (lf 125356405981236) (lf 47832446984199) (lf 47832446984199)) (lf 11879653521) (lf 1761491) (lf 3187075)) (node (node (lf 12684861595) (lf 15772336214) (lf 12684861595) (lf 12684861595)) (lf 139101174472891) (lf 69825498701915) (lf 3309873))) (node (node (node (lf 22541666164743) (lf 3539327) (lf 22541666164743) (lf 22541666164743)) (lf 1368103) (lf 1630279) (lf 66527500738601)) (node (node (lf 1543675923) (lf 13087522846) (lf 1543675923) (lf 1543675923)) (lf 11611185293) (lf 1712333) (lf 1024121)) (node (node (lf 118208171532423) (lf 15772074038) (lf 118208171532423) (lf 118208171532423)) (lf 170428463505446) (lf 188022327394326) (lf 3178765)) (node (node (lf 8191210140627843104910) (lf 139653278580836) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 35738356244511) (lf 123710025162911) (lf 3506497)))) (node (node (node (node (lf 1597573) (lf 3359063) (lf 1597573) (lf 1597573)) (lf 53330676293657) (lf 140200686117039) (lf 12987084341976450596896)) (node (node (lf 92918464454789) (lf 138548129792016) (lf 92918464454789) (lf 92918464454789)) (lf 1035927981531652230) (lf 7896134315035445444742) (lf 13429720636300764741676)) (node (node (lf 10182836931262867980292) (lf 15301640227) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 16040468655) (lf 13893165199) (lf 139105000063164)) (node (node (lf 14563942553) (lf 15033172035) (lf 14563942553) (lf 14563942553)) (lf 105565331456152) (lf 123709622395033) (lf 3440925))) (node (node (node (lf 11074084997) (lf 3178861) (lf 11074084997) (lf 11074084997)) (lf 123708011454609) (lf 11806492703664705503264) (lf 1062977070778040484)) (node (node (lf 112709673787525) (lf 10201423896) (lf 112709673787525) (lf 112709673787525)) (lf 11879653541) (lf 119311039013063) (lf 17114718439)) (node (node (lf 1237015) (lf 11275165736) (lf 1237015) (lf 1237015)) (lf 97318524493969) (lf 123709085573265) (lf 70927023841401)) (node (node (lf 981886983818403986) (lf 123158724870216) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738222026781) (lf 2072801) (lf 3457321))) (node (node (node (lf 9597689991) (lf 3539321) (lf 9597689991) (lf 9597689991)) (lf 99517413531813) (lf 42336097181701) (lf 1071984270166999206)) (node (node (lf 96217938911367) (lf 125354795368476) (lf 96217938911367) (lf 96217938911367)) (lf 1417261) (lf 1794255) (lf 130857723297968)) (node (node (lf 100615582834835) (lf 12080578612) (lf 100615582834835) (lf 100615582834835)) (lf 12550840499) (lf 14430134419) (lf 3260675)) (node (node (lf 6936696433977169445004) (lf 125359358771296) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115557138589) (lf 53332690001951) (lf 3359031))) (node (node (node (lf 22541666164741) (lf 83572547584016) (lf 22541666164741) (lf 22541666164741)) (lf 56628540153895) (lf 47833655336967) (lf 128108608659657)) (node (node (lf 10403094675) (lf 125354929586206) (lf 10403094675) (lf 10403094675)) (lf 15906218125) (lf 1679501) (lf 1024053)) (node (node (lf 7895918115861830975622) (lf 12885450816) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12282388647) (lf 119311441649815) (lf 3293455)) (node (node (lf 18144022470681) (lf 138553901154406) (lf 18144022470681) (lf 18144022470681)) (lf 69823350956087) (lf 140202699612375) (lf 3227973)))) (node (node (node (node (lf 106662426886276) (lf 3539287) (lf 106662426886276) (lf 106662426886276)) (lf 106113677910173) (lf 140200551866527) (lf 15101206689)) (node (node (lf 92919001391241) (lf 10200834072) (lf 92919001391241) (lf 92919001391241)) (lf 57727112241161) (lf 57729796874311) (lf 16980484301)) (node (node (lf 99516339626131) (lf 16912449571) (lf 99516339626131) (lf 99516339626131)) (lf 12819226767) (lf 8781650092566125265038) (lf 70927023595583)) (node (node (lf 17044376608787) (lf 15435874371) (lf 17044376608787) (lf 17044376608787)) (lf 4094124059) (lf 2056411) (lf 3522847))) (node (node (node (lf 13221601413) (lf 3244399) (lf 13221601413) (lf 13221601413)) (lf 8265006124671624773776) (lf 12953559217) (lf 1892455)) (node (node (lf 918828892453732493) (lf 139648178307096) (lf 918828892453732493) (lf 918828892453732493)) (lf 15637749897) (lf 8560262142083443769540) (lf 17114718383)) (node (node (lf 17044108140551) (lf 139649252048936) (lf 17044108140551) (lf 17044108140551)) (lf 11879702673) (lf 114912724066449) (lf 70927023808577)) (node (node (lf 85835946946058649289785356) (lf 15772221512) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 68723839311925) (lf 16980385949) (lf 3195179))) (node (node (node (lf 11208351879) (lf 3391869) (lf 11208351879) (lf 11208351879)) (lf 125906229469349) (lf 125907840344261) (lf 1908841)) (node (node (lf 82209907356971112272592904) (lf 138548935098396) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 7315267629) (lf 1053962173398220994) (lf 129757943038128)) (node (node (lf 118208171548823) (lf 12214362166) (lf 118208171548823) (lf 118208171548823)) (lf 837769598330101906) (lf 1777813) (lf 3449251)) (node (node (lf 86441664369572614550765582) (lf 15033368672) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 139101174472861) (lf 69825364451415) (lf 3522871))) (node (node (node (lf 40133852274697) (lf 92368640737296) (lf 40133852274697) (lf 40133852274697)) (lf 88858040197222780681601030) (lf 98531217785703672605851654) (lf 15638241481)) (node (node (lf 12013756563) (lf 10604183582) (lf 12013756563) (lf 12013756563)) (lf 4228259887) (lf 6376005711) (lf 17114833147)) (node (node (lf 13745439023113) (lf 123158187999296) (lf 13745439023113) (lf 13745439023113)) (lf 855784546461073558) (lf 972895731106496662) (lf 3293461)) (node (node (lf 35736342749209) (lf 16912449643) (lf 35736342749209) (lf 35736342749209)) (lf 69823216705591) (lf 122609976598687) (lf 3293511))))) (node (node (node (node (node (lf 548869) (lf 3539273) (lf 548869) (lf 548869)) (node (lf 35736342732825) (lf 17046683768) (lf 35736342732825) (lf 35736342732825)) (lf 106115691405495) (lf 9371954918371161129118)) (node (node (lf 79791760605864921497911300) (lf 109960827043856) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 127004935774343) (lf 127008023060679) (lf 893035)) (node (node (lf 29138736029715) (lf 12214255651) (lf 29138736029715) (lf 29138736029715)) (lf 4228243471) (lf 7449862223) (lf 16846119099)) (node (node (lf 1261025489527685128) (lf 12885884992) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12953510041) (lf 14564384921) (lf 3424537))) (node (node (node (lf 1409392645) (lf 3440993) (lf 1409392645) (lf 1409392645)) (lf 123705863954577) (lf 7084410014100092207262) (lf 128108474425509)) (node (node (lf 7379454317793297612932) (lf 10201096216) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 10920940892388331929608) (lf 12101532526851584983048) (lf 139104127393965)) (node (node (lf 10268876933) (lf 11274838056) (lf 10268876933) (lf 10268876933)) (lf 35737416622121) (lf 53331750395921) (lf 14093889002892771967038)) (node (node (lf 102815008792731) (lf 983107) (lf 102815008792731) (lf 102815008792731)) (lf 12819325083) (lf 1843419) (lf 3211559))) (node (node (node (lf 1543577607) (lf 3252619) (lf 1543577607) (lf 1543577607)) (lf 29140078370853) (lf 581699) (lf 1612349146718330918)) (node (node (lf 9961593105864873598982) (lf 100066027552796) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1433773) (lf 8560262142083443753096) (lf 140203773255855)) (node (node (lf 47832447000599) (lf 109963242962996) (lf 47832447000599) (lf 47832447000599)) (lf 11879686289) (lf 123709085524113) (lf 70926620958785)) (node (node (lf 103914654638235) (lf 125358687682646) (lf 103914654638235) (lf 103914654638235)) (lf 68723570810909) (lf 1135030266031079580) (lf 3457327))) (node (node (node (lf 7305658333200028598407) (lf 3383707) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 125906229436549) (lf 13758931077) (lf 66527500754985)) (node (node (lf 7674638256168252850312) (lf 100066161770526) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879686285) (lf 7315497029) (lf 1859763)) (node (node (lf 118208171532435) (lf 125356540198966) (lf 118208171532435) (lf 118208171532435)) (lf 846776247694688404) (lf 52232641372183) (lf 3490055)) (node (node (lf 7010483411371519295630) (lf 15772450916) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 9298023808194401632412) (lf 123710025195679) (lf 3408193)))) (node (node (node (node (lf 9518817198302440767492) (lf 3293515) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 53330676293661) (lf 106115691372703) (lf 1585337444088922192)) (node (node (lf 110511187370119) (lf 126453501706256) (lf 110511187370119) (lf 110511187370119)) (lf 819750800968704134) (lf 118211393151111) (lf 1925347)) (node (node (lf 29138736029701) (lf 13422362659) (lf 29138736029701) (lf 29138736029701)) (lf 11879702695) (lf 14027448463) (lf 139105067180221)) (node (node (lf 10268893321) (lf 13423370312) (lf 10268893321) (lf 10268893321)) (lf 12148088985) (lf 15101272265) (lf 3326235))) (node (node (node (lf 4630814725) (lf 3359079) (lf 4630814725) (lf 4630814725)) (lf 106113677893777) (lf 11806208975238779502624) (lf 128108474179749)) (node (node (lf 9887797121270329483268) (lf 123155503644696) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11879653543) (lf 119310502125765) (lf 69826438291503)) (node (node (lf 12147990677) (lf 123156577386536) (lf 12147990677) (lf 12147990677)) (lf 35737416572945) (lf 14027448521) (lf 140204511576254)) (node (node (lf 120409073901723) (lf 17046683715) (lf 120409073901723) (lf 120409073901723)) (lf 9224227824150620029082) (lf 1794205) (lf 3375401))) (node (node (node (lf 2617434119) (lf 3449251) (lf 2617434119) (lf 2617434119)) (lf 55528088969221) (lf 1859779) (lf 131407277777063)) (node (node (lf 96217938927759) (lf 109961632350236) (lf 96217938927759) (lf 96217938927759)) (lf 1925295) (lf 1679555) (lf 15906709681)) (node (node (lf 84023517438318590189256710) (lf 126455917625396) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12953460881) (lf 1794259) (lf 3195139)) (node (node (lf 12684894365) (lf 14362280022) (lf 12684894365) (lf 12684894365)) (lf 103916399665309) (lf 53332690034719) (lf 3391797))) (node (node (node (lf 40133852209159) (lf 3178881) (lf 40133852209159) (lf 40133852209159)) (lf 30239724216359) (lf 47834058006599) (lf 57731139051561)) (node (node (lf 1812111379) (lf 109961766567966) (lf 1812111379) (lf 1812111379)) (lf 15906218149) (lf 15906513101) (lf 991333)) (node (node (lf 118209782210711) (lf 12214796342) (lf 118209782210711) (lf 118209782210711)) (lf 170428463505430) (lf 1540282755446259734) (lf 3244301)) (node (node (lf 8191210140627843072142) (lf 15435915366) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 69823350956091) (lf 140202833862863) (lf 3522881)))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 1204359) (lf 1204359)) (lf 53330676293649) (lf 140200686117023) (lf 12987084341976450596896)) (node (node (lf 110510650499205) (lf 139647641436176) (lf 110510650499205) (lf 110510650499205)) (lf 1384489) (lf 8486430125394151096454) (lf 16980484325)) (node (node (lf 86321931657363) (lf 15435874339) (lf 86321931657363) (lf 86321931657363)) (lf 12819226791) (lf 16040845519) (lf 2089087)) (node (node (lf 14563877001) (lf 15033983072) (lf 14563877001) (lf 14563877001)) (lf 105565197238424) (lf 1008925627905540248) (lf 3522845))) (node (node (node (lf 13221568645) (lf 3309933) (lf 13221568645) (lf 13221568645)) (lf 7084274890716363292816) (lf 11806492703664571285536) (lf 1044961022799544484)) (node (node (lf 95118293082253) (lf 15771828248) (lf 95118293082253) (lf 95118293082253)) (lf 97318121808009) (lf 119310502125705) (lf 16040911055)) (node (node (lf 17044108140563) (lf 15771959336) (lf 17044108140563) (lf 17044108140563)) (lf 11879702697) (lf 14027448465) (lf 70927023841377)) (node (node (lf 981886983952621714) (lf 125357748158536) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723839311931) (lf 1843357) (lf 3506473))) (node (node (node (lf 10134560903) (lf 3187075) (lf 10134560903) (lf 10134560903)) (lf 95119098552453) (lf 55530236715013) (lf 1044962122311188646)) (node (node (lf 113811198828687) (lf 126454307012636) (lf 113811198828687) (lf 113811198828687)) (lf 3288703013) (lf 1925327) (lf 1071986469257216176)) (node (node (lf 118207768879251) (lf 138550545711156) (lf 118207768879251) (lf 118207768879251)) (lf 12148170899) (lf 14698569875) (lf 3293443)) (node (node (lf 1302559) (lf 126458870415456) (lf 1302559) (lf 1302559)) (lf 139101174472885) (lf 69825498701903) (lf 3424567))) (node (node (node (lf 40133852209157) (lf 85771570872336) (lf 40133852209157) (lf 40133852209157)) (lf 56627600613383) (lf 56629748359175) (lf 128108608659625)) (node (node (lf 12013707411) (lf 126454441230366) (lf 12013707411) (lf 12013707411)) (lf 8707709976289488437388) (lf 15906480269) (lf 827445)) (node (node (lf 7896026202252887867526) (lf 13087801408) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12819292311) (lf 122609976533143) (lf 3522833)) (node (node (lf 35736342749213) (lf 139653412798566) (lf 35736342749213) (lf 35736342749213)) (lf 35738356146207) (lf 122610245099679) (lf 3293509)))) (node (node (node (node (lf 1089541) (lf 3359067) (lf 1089541) (lf 1089541)) (lf 88521357598865) (lf 105015642808479) (lf 1013431976446263456)) (node (node (lf 110511187435657) (lf 92369177608216) (lf 110511187435657) (lf 110511187435657)) (lf 57727649128457) (lf 44535120453641) (lf 16980484269)) (node (node (lf 10537312403) (lf 17046683683) (lf 10537312403) (lf 10537312403)) (lf 16040583343) (lf 1712209) (lf 69826438225983)) (node (node (lf 32437673631771) (lf 15436636262) (lf 32437673631771) (lf 32437673631771)) (lf 4228341787) (lf 1794203) (lf 3178789))) (node (node (node (lf 11074183301) (lf 3285391) (lf 11074183301) (lf 11074183301)) (lf 8265006124671490523280) (lf 12953559201) (lf 61029942616135)) (node (node (lf 918828892453707908) (lf 86871887822876) (lf 918828892453707908) (lf 918828892453707908)) (lf 8560081976655523119240) (lf 7969930299079227113608) (lf 16040714415)) (node (node (lf 30238650343447) (lf 100067638165556) (lf 30238650343447) (lf 30238650343447)) (lf 97318390276241) (lf 15101206733) (lf 70927023611969)) (node (node (lf 10477894764999764770828) (lf 13422755912) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 35738221912093) (lf 2072781) (lf 3244331))) (node (node (node (lf 13355835527) (lf 3416479) (lf 13355835527) (lf 13355835527)) (lf 125905424130181) (lf 15369576645) (lf 66527500755045)) (node (node (lf 6493974569610265067656) (lf 139648446742556) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094009381) (lf 1679437) (lf 2056419)) (node (node (lf 100615582834823) (lf 13087719478) (lf 100615582834823) (lf 100615582834823)) (lf 1482805) (lf 14564237461) (lf 3482023)) (node (node (lf 105014166282391) (lf 138553498501216) (lf 105014166282391) (lf 105014166282391)) (lf 103915996946589) (lf 69825364418639) (lf 3277117))) (node (node (node (lf 40134926016521) (lf 98965710602256) (lf 40134926016521) (lf 40134926016521)) (lf 88859811084653856798556166) (lf 98531217821735768159698950) (lf 15638241449)) (node (node (lf 14161240211) (lf 138549069316126) (lf 14161240211) (lf 14161240211)) (lf 7449485359) (lf 7449747535) (lf 16980599003)) (node (node (lf 10330320810210796666888) (lf 125357211287616) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12953510069) (lf 999917878962077846) (lf 3227927)) (node (node (lf 53328528793625) (lf 16913358972) (lf 53328528793625) (lf 53328528793625)) (lf 69823216672815) (lf 140202699579551) (lf 3375433))))) (node (node (node (node (node (lf 286727) (lf 3162443) (lf 286727) (lf 286727)) (node (lf 53328528777241) (lf 139654889193596) (lf 53328528777241) (lf 53328528777241)) (lf 106115691405471) (lf 1843297)) (node (node (lf 84122371432583) (lf 117657408552976) (lf 84122371432583) (lf 84122371432583)) (lf 100617059360903) (lf 118210990497927) (lf 909419)) (node (node (lf 29139004465171) (lf 12885426211) (lf 29139004465171) (lf 29139004465171)) (lf 7449600047) (lf 14027448519) (lf 9372081034554964132026)) (node (node (lf 1261025489527668744) (lf 138551351017536) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12282306713) (lf 123709622509769) (lf 3473689))) (node (node (node (lf 2483134469) (lf 3490145) (lf 2483134469) (lf 2483134469)) (lf 123708011454623) (lf 9371810785588751548590) (lf 130307497681061)) (node (node (lf 7379454317793767399558) (lf 13087473688) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 10920940892388331913224) (lf 12101532530700077023240) (lf 9298226494919463764140)) (node (node (lf 12147957909) (lf 13087604776) (lf 12147957909) (lf 12147957909)) (lf 35737416622097) (lf 53331750363153) (lf 140203773386943)) (node (node (lf 120407194837147) (lf 1597560) (lf 120407194837147) (lf 120407194837147)) (lf 16845889723) (lf 16980386011) (lf 3227943))) (node (node (node (lf 2617319431) (lf 3375481) (lf 2617319431) (lf 2617319431)) (lf 55528357437477) (lf 1614019) (lf 1612345848116068390)) (node (node (lf 87420906365063) (lf 105563585773596) (lf 87420906365063) (lf 87420906365063)) (lf 1532077) (lf 630851) (lf 9372022478413690945710)) (node (node (lf 47832446984211) (lf 117659824472116) (lf 47832446984211) (lf 47832446984211)) (lf 106114751733905) (lf 14027399313) (lf 14167680482238421467200)) (node (node (lf 103914386186381) (lf 126458199326806) (lf 103914386186381) (lf 103914386186381)) (lf 95509714816837451367415836) (lf 1826911) (lf 3178801))) (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (lf 810742502202318980) (lf 15369543813) (lf 57731273269289)) (node (node (lf 7674638256168252833928) (lf 105563719991326) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 15906250925) (lf 7315496973) (lf 1728691)) (node (node (lf 118209782145171) (lf 126456051843126) (lf 118209782145171) (lf 118209782145171)) (lf 1499191) (lf 188022797295686) (lf 3178761)) (node (node (lf 8191075032088930599054) (lf 15301804132) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1564735) (lf 123710025162959) (lf 3440961)))) (node (node (node (node (lf 1106053) (lf 3342667) (lf 1106053) (lf 1106053)) (lf 35736342700049) (lf 140200686117047) (lf 1585320401457250336)) (node (node (lf 110512261111943) (lf 15771762704) (lf 110512261111943) (lf 110512261111943)) (lf 1035927981531660455) (lf 127007486173319) (lf 2056427)) (node (node (lf 29139004465157) (lf 14362001443) (lf 29139004465157) (lf 29139004465157)) (lf 12819243183) (lf 14966972615) (lf 16980598973)) (node (node (lf 14563877015) (lf 14362001475) (lf 14563877015) (lf 14563877015)) (lf 12953395353) (lf 15101272217) (lf 3375389))) (node (node (node (lf 9463472261) (lf 3457383) (lf 9463472261) (lf 9463472261)) (lf 123708011454621) (lf 11806492703664705601584) (lf 130307497435301)) (node (node (lf 86321394720901) (lf 125354526933016) (lf 86321394720901) (lf 86321394720901)) (lf 97318121824393) (lf 128106595147973) (lf 13503516619794991923246)) (node (node (lf 12147925125) (lf 125355600674856) (lf 12147925125) (lf 12147925125)) (lf 11215841098488869093392) (lf 114912858284177) (lf 140203706269886)) (node (node (lf 981871590655615122) (lf 17047249022) (lf 981871590655615122) (lf 981871590655615122)) (lf 1548349) (lf 16980336797) (lf 3408169))) (node (node (node (lf 4764917767) (lf 3473785) (lf 4764917767) (lf 4764917767)) (lf 88255274378863047984037892) (lf 1613893) (lf 131407143297191)) (node (node (lf 113810124972175) (lf 117658213859356) (lf 113810124972175) (lf 113810124972175)) (lf 1925307) (lf 1925325) (lf 15906513073)) (node (node (lf 84023517546408279781031942) (lf 12080472116) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 7084346957107568115856) (lf 1728659) (lf 3227907)) (node (node (lf 10537312397) (lf 138552827412566) (lf 10537312397) (lf 10537312397)) (lf 139100906021045) (lf 53332690001999) (lf 3424565))) (node (node (node (lf 40134925950983) (lf 3211649) (lf 40134925950983) (lf 40134925950983)) (lf 56628003282983) (lf 56630151028807) (lf 66527500509225)) (node (node (lf 1812127763) (lf 117658348077086) (lf 1812127763) (lf 1812127763)) (lf 12684992653) (lf 1679557) (lf 991285)) (node (node (lf 118209782145159) (lf 138550679928886) (lf 118209782145159) (lf 118209782145159)) (lf 170427993604118) (lf 1540282755446259734) (lf 3293453)) (node (node (lf 8191210140077751713934) (lf 15772467302) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 35738356211759) (lf 123710025097375) (lf 3547567)))) (node (node (node (node (lf 1597575) (lf 3473751) (lf 1597575) (lf 1597575)) (lf 88521357631641) (lf 105015911309471) (lf 1585337444088807456)) (node (node (lf 110511187370117) (lf 85772107743256) (lf 110511187370117) (lf 110511187370117)) (lf 26940786663433) (lf 8486466157489704943750) (lf 15906676941)) (node (node (lf 99516071190675) (lf 1925155) (lf 99516071190675) (lf 99516071190675)) (lf 11745419407) (lf 14966972559) (lf 70927023726687)) (node (node (lf 7969714099905612644488) (lf 15301640259) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1531963) (lf 190221820583962) (lf 3359007))) (node (node (node (lf 10000375941) (lf 3162479) (lf 10000375941) (lf 10000375941)) (lf 8264866511433774596240) (lf 12953575613) (lf 1062975421309026468)) (node (node (lf 112710479126669) (lf 10201530392) (lf 112710479126669) (lf 112710479126669)) (lf 11342749833) (lf 119311039013061) (lf 16040911023)) (node (node (lf 30238247673875) (lf 11275272232) (lf 30238247673875) (lf 30238247673875)) (lf 106114751783057) (lf 123709085556937) (lf 70927023841345)) (node (node (lf 1286173) (lf 126457259802696) (lf 1286173) (lf 1286173)) (lf 35738221977645) (lf 16980385997) (lf 3522857))) (node (node (node (lf 11208302727) (lf 3219847) (lf 11208302727) (lf 11208302727)) (lf 125905692598437) (lf 11953940561512599404548) (lf 1071984270166769830)) (node (node (lf 783713206245908614) (lf 15771861020) (lf 783713206245908614) (lf 783713206245908614)) (lf 4094042157) (lf 1794243) (lf 130857723101360)) (node (node (lf 87421443301511) (lf 139650057355316) (lf 87421443301511) (lf 87421443301511)) (lf 12550856883) (lf 1777875) (lf 3326211)) (node (node (lf 86441664369572614550798358) (lf 15033262176) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115557073053) (lf 53332689936415) (lf 3473719))) (node (node (node (lf 40134925950981) (lf 86871082516496) (lf 40134925950981) (lf 40134925950981)) (lf 56628540203047) (lf 56630687948871) (lf 15638257865)) (node (node (lf 10403111059) (lf 10604077086) (lf 10403111059) (lf 10403111059)) (lf 1433647) (lf 1695823) (lf 8658034793)) (node (node (lf 1253401) (lf 109964048269376) (lf 1253401) (lf 1253401)) (lf 12282290327) (lf 999917878962176198) (lf 3227925)) (node (node (lf 53328528793629) (lf 983147) (lf 53328528793629) (lf 53328528793629)) (lf 69823350956079) (lf 140202699612319) (lf 3342661)))) (node (node (node (node (lf 872488965) (lf 3318163) (lf 872488965) (lf 872488965)) (lf 106113677910169) (lf 140200551833775) (lf 15504023779)) (node (node (lf 110512261177481) (lf 98966247473176) (lf 110512261177481) (lf 110512261177481)) (lf 10920688686960707141640) (lf 57729796874249) (lf 15906480301)) (node (node (lf 12147925139) (lf 98967321215016) (lf 12147925139) (lf 12147925139)) (lf 16040452239) (lf 53331750412361) (lf 1720445434923434078)) (node (node (lf 50029859676187) (lf 876611) (lf 50029859676187) (lf 50029859676187)) (lf 12819341499) (lf 16846151899) (lf 3195173))) (node (node (node (lf 13221798021) (lf 3309935) (lf 13221798021) (lf 13221798021)) (lf 303139) (lf 869299194305052832) (lf 61029942616103)) (node (node (lf 1171471) (lf 10469269532) (lf 1171471) (lf 1171471)) (lf 483373) (lf 8560226109437932765320) (lf 140203773452495)) (node (node (lf 47830836387863) (lf 105565196386356) (lf 47830836387863) (lf 47830836387863)) (lf 11879686313) (lf 123709085556881) (lf 70926889590881)) (node (node (lf 10478020867438799962132) (lf 138551887888456) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 68723839311917) (lf 1679517) (lf 3260715))) (node (node (node (lf 11208417415) (lf 3506557) (lf 11208417415) (lf 11208417415)) (lf 99517413499013) (lf 13490495621) (lf 57731273498697)) (node (node (lf 7674566190327676371080) (lf 10603487262) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7315234829) (lf 5436448837) (lf 2056403)) (node (node (lf 118207768879239) (lf 109963377180726) (lf 118207768879239) (lf 118207768879239)) (lf 1387141674136010772) (lf 1613973) (lf 3514795)) (node (node (lf 87421577519247) (lf 139653010145376) (lf 87421577519247) (lf 87421577519247)) (lf 139100905971885) (lf 69825364418591) (lf 3162431))) (node (node (node (lf 40134926082057) (lf 100065222246416) (lf 40134926082057) (lf 40134926082057)) (lf 96218610196615) (lf 118211393167559) (lf 128108474212521)) (node (node (lf 7748434236364146507923) (lf 139648580960286) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228243495) (lf 6375989319) (lf 16980598971)) (node (node (lf 10330320810210796666888) (lf 126456722931776) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12282405033) (lf 999917328870719638) (lf 3277079)) (node (node (lf 53328528793617) (lf 17046683755) (lf 53328528793617) (lf 53328528793617)) (lf 69823216672799) (lf 140202699514015) (lf 3424585))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x7d4504c3f10861 0x283623885669417 0x2092507c5c111b1 0x284e3c28a11909a) (w 0xffc3914a158c22 0x102420982d0942f 0x1d8c409856c8813 0x174c50cc1850f02)) (q (w 0x28762e9856c9437 0x204a50fc5f90aed 0x20bc3234a2190ca 0x15b43aec8170eba) (w 0x288e238866704e6 0x1e04512c8650fa5 0x604514c36d144f 0x176439a8a169457))) (q (q (w 0x216e42e885a945b 0x28be03580730019 0x9b61fe826d06d5 0x382518c1450301) (w 0x32e26d80bd0196 0x1e02519c6df0e51 0x28de2b48a359442 0x28ee03d8a39830a)) (q (w 0x20543ad88670e45 0x28f60a4836c8eb7 0x218a51fc15b0af1 0x46c0e94a4190ca) (w 0x55c00d4a438346 0x5242b54a4582a2 0x29263ad8568948f 0x15f2525c1490bbe)))) (q (q (q (w 0x1582526c5e708fe 0x2872527c12f08be 0x1a544a54a1d827e 0xf543894a5192aa) (w 0x261c11388fc94a7 0xe2c4914a5593ba 0x10441684a57871a 0x16444de4411880e)) (q (w 0x21743c84a59916e 0x26141c789368f23 0x2976432882094b7 0x298630a8a5f90c6) (w 0x1852531c38d126d 0x1cec3914a658e8a 0x29a621182d094cf 0x29ae2c785911365))) (q (q (w 0x1923e7c84d0f9d 0x10543964a6d890e 0x205a538c5fd14df 0x18c2539c82f1086) (w 0x29de22e8a758d2a 0x256253cc59112ed 0x248253dc923070e 0x29ee53d8385071e)) (q (w 0x159c52eca5d1025 0x209e414882694fb 0x12142bd4a7f8fd6 0x22741c488a29503) (w 0x298c4a94a5794ae 0x2a0e37d871294c7 0x94c12d89e505a1 0x2a16243857c84a7))))) (q (q (q (q (w 0x1f8a543c3f30e45 0x19744e94a8990ca 0x2a3651287e29517 0x85c0f24a8f86d6) (w 0xc14180836a9523 0xc163e9836a8603 0x1c4a549c12712a5 0x49c4ab4a958dc2)) (q (w 0x1f0440f880c952f 0xb4254cc2c30992 0x121c00d4a9b8d76 0xb0c3ac87c2953b) (w 0x28fe2fe8a3e8f87 0x184e3098a5f142d 0x24f23bec8450ef9 0x248254fc91f070e))) (q (q (w 0x2a7e54f838d0702 0x1f32550c2e105a1 0x269c00d4aa390ba 0x2a96243857a934f) (w 0x218a553c41905a1 0x2a72431c4331512 0x21344254a898892 0x20b254ec7e71097)) (q (w 0x1f04161482d90ca 0x8842f8861c8f83 0x2aae28886c69553 0x15a2556c25b0579) (w 0x2084409c7631026 0x23ae475801a955f 0x2ac60ad815f02aa 0x2ac44c88a4511dd)))) (q (q (q (w 0x2ace5468430948b 0x158255ac59b0dd1 0x1bc44574ab788ce 0x2aee1f9836a9573) (w 0x2ace1f98ab306d5 0x2af63d8884d0fcd 0x143c55fc5a10c01 0x18d2560c1ed03ca)) (q (w 0x1c143744ac388ba 0x2b1e1008898958b 0x1f643af88190acd 0x1d7e1f985d106d6) (w 0x219c40ac84d1029 0x2b2e1fc84329593 0x21343ff4acd8402 0x129c567c8250fff))) (q (q (w 0x1b62569c61515a3 0x1bec3944ad5855a 0x219c42687d495af 0x2b66391836b0fab) (w 0x1d3a56dc07d10e5 0xf7c1684add908a 0x2b8642687b095bf 0x202a56fc3cf15bd)) (q (w 0x2b76264800d15ba 0x10ca571c5d10acd 0x297c3914ae587e6 0x79c1d2842695cf) (w 0x1d643ab4ae983da 0x1d661aa80fe8eaf 0x13243b58855100d 0x2bae1ab86e88ed7)))))) (q (q (q (q (q (w 0x1f6440cc8291031 0x2bbe37e86e895db 0x2bc62ec83ff15b1 0x2bce3088a7f0861) (w 0x184253eca7d0c21 0x1a5c3184af58e86 0x141c34f84da95ef 0x2be622486d90da6)) (q (w 0x2bee36c82e70da1 0x1a9a57eca5d0c21 0xa3257fc6d115f6 0xb42580c30d055a) (w 0x2bb41b74b038e06 0x2c1e28386d8960b 0x184250dc13f1435 0x20a44014b099042))) (q (q (w 0xa9425387b51007 0x1e2e3b0878a9617 0x4cc0c24b0d830e 0x2c4628e8616961f) (w 0x2c4e3a8874f0019 0x61a182c7630609 0x6940f44a15942a 0x2c5e03c8184962b)) (q (w 0x1ec258cc5511589 0x1d843db47b19422 0x1f6e3b087da8f6f 0x2b3c2514a1186d6) (w 0xa041684b1b8c2e 0x1d863b087d0963b 0x2c6a3e8cacf0c2d 0x1ef41614acf8a4e)))) (q (q (q (w 0x2c6e03f84a48f7b 0xb42405c80b0991 0xf3416843c98792 0x1a543194b1f87ba) (w 0x1f3442e87829643 0x217617482668f9b 0x1e1c400c8431001 0x2c9607d835a9647)) (q (w 0x2c9e03f807b10f5 0x61c594ca130c2d 0x2cb635086329657 0x231a597c13d06e1) (w 0x612598c213040e 0x1d240064b33944e 0xffc59747498e96 0x2cd6582856a8e97))) (q (q (w 0x1e1c3d9c8430f65 0x2ce651a856a966f 0x15b259dc2070c21 0x1a3c5814b3d8266) (w 0x1c042fb87309607 0x2d062e38610967f 0x6125a1c079110d 0x28bc0068b458282)) (q (w 0x286a3a7c7510e9e 0x21343c2475183fa 0xdc2426c7e70f0b 0x2bf45714a1b87e2) (w 0x1bec3954a2f8ba2 0x2d261f38370968f 0x61a5a5c13f11c9 0x21543ce4b4d80ea))))) (q (q (q (q (w 0x2d462338634969f 0x1fc21a884d0309 0x2d5603f818496a7 0xe8e17883a307c9) (w 0x61a5abc4210e61 0x19b4151410d821a 0x1f4c1b74b598496 0x2d6e09e87638ec6)) (q (w 0x18525aec0b501c5 0x6125afc56d14ba 0xd140714b239646 0x2d8e20681ec96c3) (w 0x2d625b2c3230da9 0x68c07f4b6780fe 0xd645b5c11d16d3 0x106c3984b6d8a9e))) (q (q (w 0x2c36586882a96df 0x10cc5b8ca7f0c2d 0x1f4c43287ac96e7 0x2dd604d80e48fa7) (w 0x79a525c3ff1495 0x152c2bc4b7781e6 0xeac1d486e896f3 0x2dbe3818b6e8757)) (q (w 0xf225bdc32d0869 0xd2c5ba43c987a2 0x2df62a5856096eb 0x2dfe1e082050869) (w 0x2e062ef83f90e45 0x13b636c84ed0da5 0x2cbe09e8b33165d 0xa925c1cb37030d)))) (q (q (q (w 0x177c2b64b8580fe 0x3540f54b8788e2 0x2e2e06680e49713 0x15da5c6c6c105a1) (w 0x16045be4b8f8bce 0x9445a787b89723 0x154c2bd4b4f8586 0x59c4d34b9382ce)) (q (w 0x1b5c32686da972b 0x1fc03c88848c9b 0xf544fe83c8910b 0x2e662f8872c972f) (w 0x2e6e35586ad1531 0x6ca5cec61f0ca5 0x210c4174b9f8b3a 0x2e86298861c905f))) (q (q (w 0x18725d1c5eb0c39 0x19625d2c5310bce 0x3341904ba788d6 0x2eae23586469753) (w 0x15a25d6c1a50759 0x16045bc4ac99592 0x19bc33289b6975f 0xde402f828c9763)) (q (w 0x1a543894bb3862a 0x2a861878aa0976b 0x1caa5dbc1270ac1 0x2eee32c8bb98dba) (w 0x1ca25dec6b30cb1 0x152c5db4bbf8d66 0x19ec2a186d89783 0x2f1627a80bc9787))))))) (q (q (q (q (q (q (w 0x27c23abc7570019 0x19c432a4bc784e6 0x1f42544bc98c3e 0x2f3606681ec9797) (w 0x2a9a5e7c0c701c9 0xb2c1f2441f883e 0x2f462f48578954f 0x191a3f6c7ef0fd9)) (q (w 0x2b245c04bd388e2 0x2f5639b8ac98bbe 0x18c25ebcb030e55 0xb425ecc69708b6) (w 0x19425edc3d90796 0x1fbc3cd4bdd8c3e 0x1cb435d8b028f37 0xfe44314bdf8e5e))) (q (q (w 0x29a45ef48639702 0x25ba534c6b316de 0x18da5f0c8fd0292 0x106c3964be38dba) (w 0x9a25f2cb0305a2 0x1c1a175c03905d6 0x1a2c36347078d1e 0x125e22484968d8f)) (q (w 0x188224ac4490929 0x11242494621889a 0x11a622384688927 0x1a9a526c5871499) (w 0x1a2c55546a78d12 0x2c961d48b249557 0x2f021d1c70d0745 0x1a14349470d8b0a)))) (q (q (q (w 0x9ee120827a8d27 0x115a13ec24104f9 0x111423e44578886 0x11ee222847a88fb) (w 0x1aba358c6870d61 0x8fc12746af8d0e 0x94611f8250849f 0x2e1a5e0c65f17a5)) (q (w 0x52450d4b87827e 0x2be61648af897cf 0x2e6a5f4c7371565 0x5c0654b9b8d0e) (w 0x1d563aa800c8197 0x323a6c74d0019 0x1d94028400d8ea6 0x1d4e3dc82c280a3))) (q (q (w 0xb0a3b2c7bb0585 0x1f1418542c38f7e 0x1ee640384c88617 0x13223ddc8090991) (w 0x203c26447bf901a 0x165e40e85968993 0x165a3cbc8650f2d 0x210c185459790ca)) (q (w 0x1e2641487888617 0x1423ccc8290f31 0x1fbc3ca40519052 0x1dd63f787748f2b) (w 0x20da3e2c8550fbd 0x21543a947df90aa 0x1ee642a87b88ea7 0x1d323cfc8570f3d))))) (q (q (q (q (w 0x215c3b2474d90ae 0x1eee42b87ba8ecb 0x1e9a3bbc8450eed 0x21143f947a7908a) (w 0x1fce42287f88fdf 0xb0a006c83d0019 0x207c3b742c3907a 0x1dce40f87728edf)) (q (w 0x1fd23bdc81f0ef5 0x207c3fd47f5903e 0x1d5640f87548ff3 0x1e8a3dfc81f0f7d) (w 0x1f843c647a38fc2 0x1eae3f087aa8f1b 0x6a268c4d10035 0x111c00d444b8896))) (q (q (w 0x1f86485801a888f 0x6a3fdc9a30035 0x112400d44418882 0x1136226801a8893) (w 0x6a266c4cd0035 0x249c00d44d789ae 0x20264cc801a900f 0x6a406c98d0035)) (q (w 0x26ac00d480f92ea 0x207e4d7801a903b 0x6a414c9910035 0x267400d483792ba) (w 0x210e453801a907b 0x6a422c9950035 0x232c00d48559286 0x6600c84da8037)))) (q (q (q (w 0x136a009c01309b5 0x1cdc5c04017802e 0x215e39b886289b7 0x26d2065c00f0195) (w 0x1312431c66f0cd6 0x150c432c67b08ba 0x5c00c89a6914f 0x28f2465c9f90026)) (q (w 0xa0c32a490b87e2 0x250e3ed836c924f 0x14f4368495d90d6 0x17b400b49758d2e) (w 0x2a74218498d8bc6 0x2514238894c9323 0x19e435986d2932b 0x1cb418e84249333))) (q (q (w 0x25c24cec6fb15ae 0x281a4d1c3f907e2 0x27a24d5c7410e76 0x2fae37589af8dda) (w 0x2fb637686ef1295 0x2fbe4a286691295 0x15825f8c6a90e41 0xebc21a4bf38b06)) (q (w 0x1f463e884a897eb 0xb425fbc6fb0e59 0x39a1a0c341066e 0x90c17582a700ce) (w 0x4dc5894bf9852a 0x2ff62e5872297f7 0x19125ffc109030d 0x17343084c0184e6)))))) (q (q (q (q (q (w 0x2eb61a98bac9807 0x30160c283690549 0x301e120823f0541 0x154c604c16501fd) (w 0x46c0d183551817 0x1edc3c58c04981b 0x23cc111888a980b 0x53c006877e981f)) (q (w 0x1d5a608c04d029f 0x1ac3ab4c138282 0x297c3084c1580e6 0x306609b836c982f) (w 0xa9412682710eae 0x93660c8c15054e 0x213a60ac37d12d9 0x172c3084c1b8f66))) (q (q (w 0x307e2fe8bf6983b 0x232a610c41511f5 0x2fdc28a8c238be6 0x90c1b24c25968e) (w 0xb0c3ee4c278202 0x10545fb42c3878e 0x1de23eec5fd078f 0x5ac2234779801a)) (q (w 0x9a2614c3550af2 0x30a41b28bf905c2 0x158422f86110b8e 0x214c3db854b052a) (w 0x2fe62c18851104e 0x3042614c13d0309 0x61415281030212 0x30463db878b030e)))) (q (q (q (w 0x30ae09b81030301 0x1102616c2730c8d 0x12f2617c11f025e 0x1edc1264c318906) (w 0x13bc4654c338fb6 0x2a0c2788c24986b 0x30de23f8a1e984b 0x13c461cc5ab1195)) (q (w 0x17d44654c3b9506 0x40c3aa4c3d8bf6 0x15dc23f8c38987f 0x152c2de8c3d1883) (w 0x5c00c880e9887 0x2bc0734c458026 0x4c00b881e988f 0x2540734c499402))) (q (q (w 0x22c5e74c4b815e 0x313620a843e979f 0x313e06380b501b9 0x25f4628c37d12c9) (w 0x1ac09d818498a7 0x2fee0a08bfa98ab 0xdb262bc16f103d 0x5ac5424c59827a)) (q (w 0x6140848c12950b 0x310a609c1871856 0x16f461e4c2b8b06 0x1fc0c281330afe) (w 0x310e2a58c2b137a 0x1c8a62dc79b03ad 0x5ac5524c5d9482 0x317e2fd857c954b))))) (q (q (q (q (w 0x31866258bcf134d 0x269a631c5ad1195 0x2e52632c16502d6 0xbf43904b9582de) (w 0x10245fb4c6785f6 0xe4a634ca830d3a 0xa8a635c36506a2 0x1e2c0358185009a)) (q (w 0x86c6264c6d8f6e 0x31c63a987c698df 0x2fc436b4c738662 0x20463dc881097e3) (w 0x15da63ac3fb06d5 0x160c2bc4c77890a 0x10745d44c798a96 0x31ee2108bf69753))) (q (q (w 0x1f6c0c2829706dd 0xac0c34c7d8f16 0xbec17c837098ff 0x31361118c4c9903) (w 0x31aa3bcc7790225 0x13c3234c838486 0xbf417c8644990b 0x31a61ea8c68990f)) (q (w 0x322627f85050c85 0x236a63fc07318fd 0x3212645c3d507a6 0x1e2c4294c85809a) (w 0x23f2647c185191b 0x1b62648ca070bfa 0x1fc1514c938d66 0x325e34e8410992b)))) (q (q (q (w 0x1be264cc6870e3d 0x1acc3974c9b991a 0x19dc2a386d4993b 0x10c41cd81d8993f) (w 0x315458987bd07d6 0x1fc25341d9829e 0x31561f684308737 0x111a650c0eb0ef1)) (q (w 0xfac2184ca3807e 0x149c2544ca5876a 0x31b46138186994f 0x2d12613c78b00d6) (w 0x31fc22b4b4580d6 0x11ac03f8523094a 0x152c63c857f136a 0x26d42c18a4e9953))) (q (q (w 0x59c0c2880900fe 0x32ae2a5813302de 0x3ac1288c6d0ead 0x1e8c0c2818718fe) (w 0x11ac3fb807f094a 0x31e42bf8ca9136a 0x265c489835d1956 0xa8a636c54b0f16)) (q (w 0x4cc6544c7f8052 0x278c3e187f718fa 0x234a655c78b1226 0xecc4f48cad8b82) (w 0x32ac1f48431076a 0xc941098c6d12ca 0x200c42987ed0652 0x171c3a286f910a2)))))))) (q (q (q (q (q (q (q (w 0x214441386110c2e 0x31b63a282130df2 0x20244f084910afd 0x234c1518c0d04e6) (w 0x1cc0c38c130052 0x265c4898757003a 0x23cc09b8133168a 0x1fdc6544cab827a)) (q (w 0x171c2a581331956 0x184430b8c7d1953 0x1e2c3db8803104e 0x314c37c885310a2) (w 0x5c4044c7d98da 0x1454655c0130032 0x16ac2048b4717ee 0xf54541869b0d3a))) (q (q (w 0x1cfc39c89e913d6 0x17045f54caf93ca 0x32bc63e820711a6 0x31b63768c6d12fa) (w 0x2fdc28a85f31955 0x1a6c34e8409168e 0x27a44f583d51506 0x31f64f2873f0e72)) (q (w 0x2a02657c6b30e61 0x3282658c54b0b06 0xa940c28187009a 0x4bc40e4cb3980e) (w 0x1ecc42786f8996b 0x32e64018850996f 0x320a65dc6b30cad 0x320e0c382a70202)))) (q (q (q (w 0x10d454eca9d0df1 0x5b41bd4cbd8e8a 0x4cc2e3857c997f 0x1e2c3db8c829983) (w 0x3112641c29502ee 0x1cfc4c34c459306 0x32445374cc38e8a 0x1c8a537ca0711fa)) (q (w 0x4f41b74cc58baa 0x33262e088bc998f 0x332e2b084ef0b89 0x2a0a666c6b915ad) (w 0x33461ef8ccf8d3a 0x38a669c4ef0081 0x17ec29a81e70392 0x33560b580c7002e))) (q (q (w 0x335e067853501c5 0x14d435a848b0a35 0x224a66cc5fb019e 0x112266dc8750b82) (w 0x2fdc4f44cdd8032 0x209c30885c70dd6 0x1fb421983e710a2 0x31b410986f910a6)) (q (w 0x337e376897d0e8a 0x9ac15082dd169d 0x5b4641837b00e6 0xfdc4b288f306a2) (w 0x337c4f583f307f2 0x1edc21983e70732 0x1be41d788530fda 0x25f43a28213197a))))) (q (q (q (q (w 0x244c4f18c6d06ba 0xd0c21f42dd8dda 0x2d3e20a821b17be 0x171c3758c6913d1) (w 0x214441389e50c22 0x1a4a634cc7d0df2 0x1aba66fc7bf106a 0x303c5fc4ce19082)) (q (w 0x1fc03c89b51116 0x32a40c081850202 0xdf44b288511006 0x147442987b70f16) (w 0x185c30885d911e6 0x27ac37589e907aa 0x1be4428882718d2 0x2f3c4044bf998fa))) (q (q (w 0x20225e7c5471896 0x16b42df8cd50026 0x9cc4f08cd913ca 0x2f3c4da807f054a) (w 0x222c6068c53069a 0x7f410888d311e6 0x1edc5fc81f1040e 0x10a463e86f910a6)) (q (w 0xb7663686ed05ba 0x6125d9cbb30afd 0x4cc3088bf99426 0x160c2bb857b0b8e) (w 0x151c4454c0f8a96 0x303c03380790986 0x25f43a28c0f8b06 0x19944f084850cb6)))) (q (q (q (w 0x312e16e88630cd6 0x314e21f8c970db5 0x196c6258c7d181d 0x19ac33289e1090a) (w 0x2f3a607c2dd10c6 0x23cc4458c0d069a 0x7f410888d312fa 0x303c0f882070426)) (q (w 0xb7616e88630cd6 0x3ac3ab8c1d0991 0x303e35d8ade979f 0x1f02625c3b518a9) (w 0x194a62ac3250652 0x2f7a634c6b70512 0x5c4144c6d8686 0x31f64e580190026))) (q (q (w 0xb7464bc6ed1389 0x317662e87e285bb 0xa92630c21918c1 0x32ca654c433157a) (w 0x11543c587b71822 0x1fc30b87d11056 0x32ce60b8a869823 0x236266cc6dd0e61)) (q (w 0x1bc44f34ce38782 0x15e2673c2dd19cb 0x171c1c98ce9972a 0x15ea675c54b149e) (w 0x30d2676c48702de 0x2e4c2b085a108fe 0x269c0b3811f01fe 0x293c1a88ce919da)))))) (q (q (q (q (q (w 0x107c3964b938a96 0x10c261ac6fb19a2 0x2fd46414ce98fda 0x152c2bf4bf58fda) (w 0x2b4656886169907 0x4243ab82750c8d 0x16ac465848b13e2 0x6140c380eb0b7a)) (q (w 0x1f8c3f3882d0f0a 0x170446c83b30862 0x148c2648a9907da 0x152c2bf846b15a2) (w 0x19b44d289f71232 0xc9439e807f13ce 0xef43e04ced8652 0x10cc21a83ed07ee))) (q (q (w 0xa940268bce99df 0x1e145708185030e 0x115446c8cef0fce 0x20ac3df84a50b82) (w 0x2fd42358523100a 0x152c676857f1822 0x172c2ec88fb02da 0x30d4502873d0baa)) (q (w 0x27dc48c835d0b8e 0x280c4c289a513f2 0x1fc4f3866d19ce 0xb744e6896d137a) (w 0x2d1c6078c24979f 0x280c4fc8cd1083e 0x304662e8430981f 0x9ac1514ced8766)))) (q (q (q (w 0x1dc428180c299df 0x1154027874d03b2 0x1fb433687d115a2 0x6140c380eb0f36) (w 0x1fc308882b0f16 0x2a641f6872283b3 0xa2432389f099e3 0x9ac613804f15be)) (q (w 0xf9c1fc837b029e 0x19b44d289f91232 0x3ac099896d06a2 0x1fc3c58185030e) (w 0x10c40dc8596984f 0x20b43f68109184e 0x283c03f878b030e 0x76428f852319e2))) (q (q (w 0x290419683250652 0x1844415882117ea 0x2f3c6078a050e7a 0x26944fb891912da) (w 0x339c5018985139a 0x26f403f89e70cda 0x13ac36b41b985ba 0x202c60c874e83b3)) (q (w 0x115422887db0f16 0x19b430b87d11056 0x2904543459780fe 0x6e41b383928e9f) (w 0xe4a0dcc29502ee 0x21340c34bcf981e 0x2e4e2c18b9297eb 0x25b2607ca410e49))))) (q (q (q (q (w 0xb744e68b939726 0x160c6754c278372 0x32ca675c29502ee 0x6e46138ceb0e7a) (w 0x27346738bcf140a 0xb744c28177052a 0x2f3e512836c8373 0x2f5a613c40917bd)) (q (w 0x2f5e1a183390812 0x3092675c4150e5d 0x280c1ea8cd10812 0x27344fc8a0519ca) (w 0x20aa612c1b905ba 0x19b430b8597180a 0x2d1423e4cf380fe 0x1e2c4168c010fe6))) (q (q (w 0x20ac410871d1016 0x1f4430b859708a2 0x175403f866d15a2 0x122c61c447d8b96) (w 0x13744168c0113e2 0x304c25384c90ffa 0x17042bf88d908d6 0x26944fb89190a96)) (q (w 0x26f403f89e70cda 0x11542288adc8b2f 0x165c3c388010952 0x246409981370282) (w 0x279c33689a513ee 0x61222ac9bd00fe 0x1c5c22a85979452 0x27dc48c847d0e36)))) (q (q (q (w 0x172c60a807f134a 0x280c2e38c250baa 0x27340dc89bd19ce 0x232a23ec2dd13ce) (w 0x1a0c35a871d8b7a 0x1c4c36d86d70dfa 0x88c21f84110d3a 0x1474293889115bb)) (q (w 0x27e414a832308fa 0x339c50183d5137a 0x30942ec88fb0372 0x1144264447d85ba) (w 0x1ecc400824d0952 0x6143c08787144a 0x33cc38d871708aa 0x19b44d289f71232))) (q (q (w 0x171c4de807f13ce 0x2fc2126c5cb0baa 0x1044619869d10d6 0xd34111843f07ce) (w 0x149c29188910992 0x11f4126851d0c12 0x172c2ec88fb182a 0x27e44fb89190baa)) (q (w 0x26f433689cd134a 0x280c1ea8c2513ce 0x93616e81b919ce 0x23ea228c2730545) (w 0x129c09e846b1886 0x20943c587ff030a 0x1fc336860f1056 0x11f641f86ae88ab))))))) (q (q (q (q (q (q (w 0x165e1ff813d0b2d 0xd342cb8add11f5 0x115428e85271122 0xf54126837d12da) (w 0x1fc6128ce71406 0x279c4fc8295137a 0x9360dc82dd139a 0x334422ac6f11405)) (q (w 0x165e4fc85c7184e 0x2812304cb3306e1 0x30ac47d45978b2e 0x88c21f47178bb2) (w 0x280a599c34d15bb 0x165c4e686f10e2e 0x151c1118c528b2f 0x165c4f34717869a))) (q (q (w 0x165e12681b905ba 0x31da5adcb5b0f01 0x15da5f8c5830a96 0x16f46204c1388fe) (w 0x152c2c186f11406 0x93416e89cd13ce 0x30ce39a86109857 0x30e60c28a270e95)) (q (w 0x30e2620c6b51195 0x1a7405e4c39827a 0x145428b86d701c2 0x170461e85ab0c0a) (w 0x293c3788a030b7a 0x2734303854b0b06 0x279c2a3834d0e2a 0x6e40338c251856)))) (q (q (q (w 0x93416e80791122 0x1e041ff8bce8373 0x4cc632818511f6 0x152c2c18a4f0af6) (w 0x14e44654c43890a 0x2c346194c538a5a 0x16f42b08a030202 0x30f42a5858308b2)) (q (w 0x27c41398c3911f6 0x30ac5c981b91886 0xb744e6824d0b2e 0x1f5451641b9984a) (w 0x16fc631424d8e96 0x134405780e28b2f 0x16b466a80cf0a6a 0x30344fc85970b7e))) (q (q (w 0x261447d8891069a 0x84c0fe821111b2 0x27340dc81f1040e 0x13bc23441b985ba) (w 0x4408f82dd8ac2 0x171410c80de8b2f 0x28b626980cf0a6a 0x1c8a586c6ff0e25)) (q (w 0xc745f24b93982e 0x305e6688bf715ae 0x281a612c8270c21 0xa8a615c8fd0bb2) (w 0x1a743894c33966e 0x5c2621c2d115be 0x318e2bc857700c2 0x328a63bc44f0949))))) (q (q (q (q (w 0x4c2344ce7802e 0xdb2679c56109de 0x17643914cf587e6 0x1b743284cf78e7a) (w 0x1f6c4184cf98e52 0x33f62118bde99f7 0x33fe2ea85cb0f7d 0x172e2ea85cb1015)) (q (w 0x10b2182c3050f59 0x3122680c2a5157a 0x195a624ca010032 0x2082681c6b50916) (w 0xfc45974c0f981e 0x341653f8610965f 0x341e4d685fd11d1 0xa9459bcb370309))) (q (q (w 0x342e28887309a13 0x34361a1833905a1 0x15fa687ccd10811 0x344e0998d1188d6) (w 0x34560c38a130c29 0x337268bc4910af5 0x74a66ec47f090e 0x1f8a68cc36505d6)) (q (w 0x47c2244d1b979e 0x347e2a58a4e9a3b 0x185a690c35306c9 0xfcc5e74d239056) (w 0x194418c828c9a4b 0x1a343104d278caa 0x130c01a84ba8c43 0x1ec63d882a4806b)))) (q (q (q (w 0x2a0a694c11f0ac1 0x15425e4d2b89e2 0x34be2a9844a9a5b 0x297e3088a5f0e3d) (w 0x38a698c6b915fd 0x1caa699c33b019a 0x30ca69ac6bb0846 0x157c1b24c3384d6)) (q (w 0x34e609e88ee9a6f 0x1852653c07b194d 0x13fe28f84a109fe 0x34ee09e83f106d9) (w 0xcba644cc890c29 0x9dc1b54c7198e2 0x13e43214d3d87de 0x13f664484f989fa))) (q (q (w 0x38a644c8390d61 0x10d269fc0e5005e 0x175c30a432b8656 0x35062f985768baf) (w 0x214250dc13d1435 0x20cc3494d43904e 0x351e29386149a8b 0xbc05e4d498422)) (q (w 0x1872017c0e301ca 0x125a6a5c5ef0a56 0x73c05e4d4d8a26 0x394172803709e6) (w 0x143c24b403781be 0x353e3598bd6839f 0x2b2557caaf0c21 0x234225476b8ed6)))))) (q (q (q (q (q (w 0x354e28784949aa3 0x355649486631261 0x247a6abc0b501cd 0x9843194d598dde) (w 0x187c3194d5b8d32 0x357e30f86309abb 0xa34066830d01b9 0x358e2a5857a9ac3)) (q (w 0x15b26b2c51d0dad 0x29cc3214d6788e2 0x28842b54d698ada 0x35b618682909ad7) (w 0x2aba6b7c16f1ac5 0x9041b54d718b92 0x35d60a2856a9ae7 0x185a6bbc61f0dd1))) (q (q (w 0x42c0c04d79840e 0x6026bec2071af7 0x3cc2204d7f8426 0x360e2228d749b03) (w 0x1cba6c2c9431035 0x4946c04d878d76 0x362637789a49b03 0x25026c5c6eb1351)) (q (w 0x35d44524d8d8dde 0x11142c18591131e 0x364637689969b1f 0x11145234d938d2a) (w 0xd941328996948f 0xe8437789410dda 0x365600881b30752 0x1bec4d08d871885)))) (q (q (q (w 0x366624086509b2f 0x365c4a04d9b8d7e 0x365422081a90dde 0xfcc4d68d8107ce) (w 0x360637589a90b82 0x36564d085bd0031 0x8346cec5c11191 0x36042e38a7d1b3f)) (q (w 0x1d1422286eb1352 0x2b408881bc9b03 0x3154196876f0ef6 0x2c002899f1212) (w 0xe344924005898e 0xecc4a080050223 0xb5c2e088c90772 0x1fb43ca84310866))) (q (q (w 0x1d140bb819910a6 0x19945df899a800b 0x1be44a081110df6 0x163a280050dde) (w 0x111457185d10eb5 0x142e38a7c8223 0x360408889ad088a 0x16744b98d9f0e8a)) (q (w 0x206a088cd8b12b6 0x291c2e9814918b6 0x44447483f10402 0x4464b9895b0332) (w 0x131e377838d1281 0x1be43b7cc2510a1 0x24941b582990ef7 0x1fb43ed8433098e))))) (q (q (q (q (w 0xa6610083f10e8a 0x1d1414c882b0c21 0x144d442998402 0x171c2ec89ad0dd6) (w 0x23a41f882010532 0x1ef2002c9731326 0x28fa14cc14d0efa 0xa62263c54b0b0a)) (q (w 0xdb469e82d70766 0x1fb43ed84310866 0x266c33186f910a6 0x642fd857d0916) (w 0x117446484411316 0x1c342e084ef08ce 0x26a44cb89410b0a 0x268437586ed0dde))) (q (q (w 0x2c004899f1212 0x56c0ea874502ee 0x16140cb4009931e 0x68c22081210122) (w 0x83410a88c91106 0x26a2005c15b03e2 0x26b468386eb17ee 0x2c00483e707e6)) (q (w 0x25cc4c9800503aa 0x256c4c98111131e 0x32e425240058b3a 0x2e2f6872e8013) (w 0x641d281118d72 0x16ec2db81af0362 0x640098440835f 0x1df62d98d8a8533)))) (q (q (q (w 0xf4c0d94005800a 0x96c4cb4a3f8742 0x111433784a4948f 0x187c6934c258886) (w 0x266c4cb8c5b890a 0x19bc332866b1316 0x99a683c9250cb6 0x1afc32c4d3d85da)) (q (w 0x367e2228c2c9b03 0x14377838b1281 0x309465c86f8800b 0x1be2612c07f0cde) (w 0x211c1b781850536 0x28840a287db0f16 0x160c6c7898f1036 0x30944c5845d0ac2))) (q (q (w 0x17044c988c9040e 0x265c37589a90efa 0x1a545414cb98dda 0x368e39c89ad1b43) (w 0x32e46d1877d1325 0x2494132844101fa 0x26a41ea8c2f0712 0x3f637689970dd6)) (q (w 0xd4c1aa85c10365 0xf5461780fd06ca 0x158207ec6eb1352 0x17c43974cb988ba) (w 0x22942ce80fc9b47 0x1cba07ec95b000a 0x1c4a6d2c6b90bfe 0x369e35086fb07b2))))))))) (q (q (q (q (q (q (q (q (w 0x364207ec0fd1b19 0x36a61b2839304b6 0x36ae07d80f307c2 0x17c462184231b2d) (w 0x264c37d81af0352 0x268439d8745135a 0x6c41d08da8835f 0x36a26d6c0fb01e6)) (q (w 0x36a64b98431075e 0x26b46ca85ff1b2d 0x36560d483e707e6 0x365e4c5845d0c71) (w 0x187c4c586631335 0x1a5431c863308ba 0x263c32d8d0704b6 0x28844258d750df2))) (q (q (w 0x36546d487e30fce 0x6bc6d686ed132e 0x11146d588c9040a 0x256c00288a50b3a) (w 0x3cc6c580fd12e6 0xe4a079cd8d01f6 0x3ee617836504b2 0x6cc1d483a11b1a)) (q (w 0x3cc220859d036e 0x362c6ce800501fa 0x3ce37d8d34800b 0x110c222807b159d) (w 0x6be299861c81fb 0x15ea1d4ca350301 0x15aa51ac5790a1e 0xfc45c94acf8752)))) (q (q (q (w 0xea42b74d958426 0x15be27785608753 0x10c26cec6b90e5d 0xcb42194da99a36) (w 0x36b63f18a0a9b57 0x26926d7c737150d 0x1842bc4005800a 0x12342be4db18aee)) (q (w 0x1f626dac16b1b67 0x34ec1f881d70f32 0x5ac2bf4db7827a 0x36ee35486569b73) (w 0x2b626dec07b0309 0x18c26dfc3f304e6 0x9cc3af4dc188ba 0x37161a586d89b87))) (q (q (w 0x147429386a91106 0x110c22284a10c86 0x371e2e88dae9107 0x2fce22e854b17e5) (w 0x6ca6e4c48d0afd 0x2e7a2d1c6ff0b46 0x168c34a87130742 0x1bb44d489970b82)) (q (w 0x269400280150dd6 0x168e42386f8800b 0x36da6e5c1fd0c21 0x17ac5424db783f6) (w 0x12441428bc89b9b 0x10c26e7c6631336 0x374e1f88dd183f6 0x3fa6eac3490db5))))) (q (q (q (q (w 0x55408b83550aa6 0xa6600b8298822f 0xa62586c6951619 0xc3c36b42999342) (w 0x36ce0af8db29baf 0x18d26ecc54f1971 0x142c3974ddb8c3e 0x120425d4ddd8a12)) (q (w 0x37862a88db09bbf 0x26926f1c1190881 0x20b4323477d8efa 0x379e2a98a809bcb) (w 0x1d6a530ca610e49 0x1d6e2e883f30e7a 0x39a6f4c5d11419 0x2ed26f5c541016e))) (q (q (w 0x36426f6c6fb07c2 0x37be4d286fb176a 0x262a6f8c52d0db1 0x19f433d8925184a) (w 0x37d628586d29be7 0xa646f98df78db6 0x2c3437e85bd1a1a 0x1bb44cb8695176a)) (q (w 0x26846f789ad0e72 0x37e64d2877d1326 0x26a46fc83d51b19 0x347a6fcc973134a) (w 0x37e26fdc95b1b1e 0x18e26fcc9a50dd6 0x1bac4d24dfd88ce 0x196c6fe89969bff)))) (q (q (q (w 0x212c6c986f90dda 0x26b41f984310fce 0x37fc4d48adf01e6 0x5dc4d080fb075e) (w 0x249412c82130852 0x256c6fc8745184a 0x264c5108dfb1316 0x1be207dc9a50efa)) (q (w 0x2d444cb4dff8cb6 0x1d1437c86ed0cb6 0x1df44c989a51bf2 0x267c4848c709c03) (w 0x170446483b318ce 0xfcc218843305ae 0x84c4d2874512b6 0x23263be89931bf2))) (q (q (w 0x171c4648c171359 0x84c4d0861101fa 0x264c6fc8745184a 0x209c6c589a50efa) (w 0x380442988510fda 0x96452080fb0dca 0x37ec4c58c25124a 0x264c6fc87451442)) (q (w 0x23a207dc9a50efa 0x256c51280fb1a76 0x364c6fe40fb9bf2 0x341c4d4899704b2) (w 0x1be437586ed0cb6 0x37e43a280fb108e 0x3ee3be8993134a 0x1bb46838a4706c9)))))) (q (q (q (q (q (w 0x211c6e986f9075e 0x26943a2895b0fc6 0x34ea07ec77d1326 0x302447480fd144a) (w 0x30bc07d844106aa 0x152c6fc895b000a 0x266c6c78a8081f7 0x2c4426140fd9316)) (q (w 0x363c2438681011e 0x9664ad877d1326 0x262c6c78b411509 0x26943a2895b184a) (w 0x1df44c98df90426 0x373c441899a9193 0x964319898b0c3e 0x37cc464892504b6))) (q (q (w 0x26a44cb88e90d2a 0x209c37586ed1a76 0x1d144ad88511006 0x264c6fc8213134a) (w 0x288451280fb0efa 0x373c6cb4259905a 0x3f2441c65b04b6 0x220c4928c250cca)) (q (w 0x265c474869502d6 0x1bac3768d3b1352 0x289451082590df2 0x26946fc874512b6) (w 0x3ec2a5877d1326 0x266c22e8d5e81fb 0x249461286651316 0x26a44cb86951106)))) (q (q (q (w 0x1be437586ed0cb6 0x1d1407d80fd108e 0x1df44c989a51bf2 0x249419a8aac81f7) (w 0x2ed4033829b15be 0x9ac6f981850df2 0x265c3c588470df6 0x28844d68b351352)) (q (w 0x1d6c37586ed1036 0x3ec4c78d83028a 0x1d144ad89a1088a 0x264c6fc8213134a) (w 0x3ee4d28d8d0efa 0x14b433d845d0975 0x1c346c640fd88fe 0x96607d88a5134a))) (q (q (w 0x15ea441c6bd0da5 0x250408b84d102be 0x22944d280050dde 0x20b46cf400581f6) (w 0x1be4492899b108e 0x256c32d867d0ce2 0x141c36848c9934a 0x232400289098a22)) (q (w 0x161434a825908ce 0xa642a580fb114a 0x1a0a002c5bd0b56 0x146c84259852a) (w 0x23246c84005934a 0x1ae43684683934a 0x2b8c25089ad0a3a 0x256e37689a49193))))) (q (q (q (q (w 0x214451088031191 0x110c22286f9108e 0x1a544d2877d1326 0x3632222c95b132e) (w 0x266c30f863304b6 0x11143378663124a 0x26944ad89970d2a 0x378c65c44458d06)) (q (w 0x131437184830066 0x117431886390976 0x364429686950b22 0x269434184451316) (w 0x10c207dc0fb114a 0x3ec4c74445841a 0x16f42d58299000a 0x3ee35c86d8800b))) (q (q (w 0x362a341c125156d 0x1842002c9a5000a 0x12542bb48c98ba6 0x265e6ee86d692b7) (w 0x1c445ed83390826 0xa646f786b91342 0x26b44d485ab0b7a 0x1d1439c873f12e6)) (q (w 0x26943be8993000a 0xa661468652800b 0x18c23bec5510af1 0x34f431849738dc6) (w 0x25024c9c6e30c6a 0x37624cdc3811b12 0x1a6431c499f8232 0x266e4cd8004948f)))) (q (q (q (w 0x1ca2540c0a10989 0x17b46664aad8bd2 0x302634c8632956f 0x2292617c42106f5) (w 0x34c2612c99b184a 0x2eb2638c4cb0a62 0x2c0c58f8bad8836 0x33361a2833b05a2)) (q (w 0x15f42bc84911a5d 0xfec1fe8a989a0f 0x34c601f82669a5f 0x231a69ec63105d2) (w 0xc0c13d4d5f87c2 0x249a13dc6430c8e 0x84c56349278c3e 0x5c00c8842958f))) (q (q (w 0x1d626c1c8b50026 0x2dda6c4c54f023e 0xe940d94b7781e2 0x14ac29b80169b17) (w 0x363e20f8b469b1b 0x28946c8c14506d9 0x365e3a286109b27 0x35026cfc1f31af5)) (q (w 0x362c0f34d418aa2 0x95419e82bc9b9f 0x1a8c31b4de38126 0x249e33a89268d47) (w 0x15a26f7c5d10ad1 0x5246f9c7d91032 0x15b251eca3d1bf3 0x29ce2388bc114e6))))))) (q (q (q (q (q (q (w 0x37ee03f84710ea1 0x2f4a6fec5d90c21 0x90464a4e018482 0x19f44804c95847e) (w 0x196c33d890d192a 0x2462701c8530f6e 0x160c68f4e058dd6 0x1ac43ef87669a3f)) (q (w 0x191c19685010106 0x1bb448940838c8a 0x382648c867d1c0f 0x1912705c3811135) (w 0x33446c789150d52 0x20b464a890d0cee 0x1be442988470f6e 0x9041be89070e8a))) (q (q (w 0x381448d865b122e 0x24647058e091202 0x1be47018e069c13 0x382c704891d0e72) (w 0x246a701c65b1232 0x380c4888e050b66 0x2b2639d8ac89c07 0x2b22703c6eb1235)) (q (w 0x16445274ac9827e 0xa8c70080829c13 0xa245ce4083980e 0x380608f87e0973b) (w 0x20ea705cda11239 0x32dc64a47f38fe6 0x244c34a8e069077 0x29dc48d4e078dda)))) (q (q (q (w 0x187c7018a778dd6 0x199448a866b1226 0xdfc480866f121a 0x151c36d4e0d9232) (w 0x243460383231c06 0x226c03c88791076 0x214c3db82a30702 0x383411f82410df2)) (q (w 0x380e48c837f1202 0x380a706c5d10e3d 0x61a701c9191c0e 0x4c3f04e0f80f2) (w 0x169c2f6898d0032 0x244448d8c350b6e 0x1cec3a28741123a 0x1f867018919122e))) (q (q (w 0x1f863f0837d120d 0x244a3e9c7d31575 0x19ac486891518b6 0x196c480866f0cca) (w 0x96c34a8d5c98b7 0x19a43318913122a 0x17a45fb4e038cb6 0x1f5c41786449c23)) (q (w 0x380c33789009c27 0x2c1658285689c07 0x382a70ac2611659 0x20ec1c9873907aa) (w 0x24443f082950372 0x20ee44d89190b66 0x237c1f38c1f1239 0x1f6c6638d731576))))) (q (q (q (q (w 0x241c3a286f910a6 0x243c41d89010712 0x226c3f089050482 0x20ee48c85b31222) (w 0x325448a86751201 0x2cd448987b308e2 0x5141b786ed0fae 0x1f8448282411076)) (q (w 0x20ee32d89191136 0x2434376867b1225 0x21e241dc9191076 0x301c03c832315ba) (w 0x1be442987b70546 0x2a9243cc23f0482 0x34343268631096e 0x2c345e4861f0dbe))) (q (q (w 0x243424389150e26 0x380c62d86650d2a 0xe2448081b910f2 0xf9c1f9890707aa) (w 0x226c3f08905122e 0x244439c890f1076 0x380225bc9190b66 0x160c68f8cb9150a)) (q (w 0x1c8c48985c70a96 0x1be470186ed121a 0x28943ed884710d6 0x1f8448284b71ae6) (w 0x16cc4888739121e 0x2bc446f44b79232 0x24141208739096e 0x24642d989110fc2)))) (q (q (q (w 0x24345f98912896f 0x193637c8e030dda 0xe245da81b91201 0x24443a2890707aa) (w 0x307a43cc9190b66 0x331c6b988df07ce 0x5c2264aa58482 0x347c2d5811f186e)) (q (w 0x2b0c2a585830b7a 0x1bb41b1890d1226 0x211c37c864d1c06 0x1bec43c8aa5144a) (w 0x245c48784b7123a 0x246444d87e1120a 0x2c4425f44b79076 0x22fc103818500ce))) (q (q (w 0x244c235845d0b82 0x380c376890d1aea 0x20ec2d989110df2 0x1f6441388190f12) (w 0x5141b78a25108e 0x241448c889b096e 0x2a0a326c2410fc2 0x1d1448383d51c0e)) (q (w 0x24642d989110c9a 0x19346f7891c8c9b 0x5141b787d91032 0x2444120889b096e) (w 0x12de3f089050b66 0x2454489861f14ed 0x380c332866b121a 0x211c326c6f90cb6)))))) (q (q (q (q (q (w 0x16cc4888745144a 0x21e63598b469077 0x21e448a86650105 0x214c42387b7105a) (w 0x237c60f890f0c9a 0x2aec1f383f1123a 0x241c3a2883b1ae6 0x5dc1c6838b1202)) (q (w 0x1c0018241096e 0x16cc48882c1047e 0xe3f089051232 0x1c82003c5c70e5d) (w 0x15fa041c3f30faa 0xa8a11fc7310dbe 0x149c30b42419836 0xc702891a8583))) (q (q (w 0x12de0fe88c88007 0x2f6a326c6b91be1 0xccc5c547d58d76 0x1cec1fc84308667) (w 0x17441098d968fc3 0x226e28e8a649077 0x379a45fc6ef1231 0x142c36348df82aa)) (q (w 0x1872480c6d30db6 0x1ba2482c2310a92 0xeac59281a70e0e 0xc45f89028e0f) (w 0x22964cd88a48007 0x267a45fc5871b99 0x162c46f49038b22 0x229e2c688a691bf)))) (q (q (q (w 0x3212483c65d0c8d 0xd34626490d8cba 0x3f62c180fc921f 0x31c2488c7371895) (w 0x1cd4706491389aa 0x245e2658a2c922b 0x2a248cc21919a9 0x3002053c0a7001e)) (q (w 0x153c2cb40a98cc2 0x199433589e08b2f 0x222c32e888c9237 0x24dc04789a69117) (w 0xc0848c3e911b 0x266e00c8ce6923b 0x22a24cfcbb11aa9 0xa82442c88515b6))) (q (q (w 0x19846438307060a 0xa8a182c0a904e6 0xdba516c27500d6 0x16ac6224a6584e6) (w 0x2a9609c856a94ef 0x28dc0c04adb88e2 0x2bc617e864495bb 0x2c9601f862d08d1)) (q (w 0x60a59ac4710c85 0x1bec6574c01828a 0x306e4f28caa980f 0x130260fc6fb0dd1) (w 0x55440f4c3f8cee 0x19ac49d4c4b82be 0x316e37689ea989b 0x3472638c4710ad5))))) (q (q (q (q (w 0x15442bf4c87825e 0x32ae0a3836e992b 0x2ea66ac2d504a1 0x2ee2ac804109e6) (w 0x27e2673cbeb1405 0x174c4e84d1d8dd6 0x174447f4d558bb2 0x281a6aacd5511de)) (q (w 0x16740d84d738e72 0x279437689f88363 0x132c26985c49b9b 0x297652e856c9bcf) (w 0x15a26f8c6ed13a5 0x37c44ed4e018bbe 0x381637589dc9c07 0x22f2703c6eb139d))) (q (q (w 0x21d2705c8770416 0x7fe70581f703fe 0x2e3632c868b1719 0x2e22195c20f0655) (w 0x1340a64b898846 0x15f20a6c36d06d6 0x15f2705c05f00c6 0xdc2706c05500b2)) (q (w 0x79a70bc3ff0292 0x4fc7004e19844a 0x4fc0fd81849c03 0x2e6e0018b9a9c37) (w 0x323a4c0030e91 0xc3a6400d8006 0x1d5e00187568e9b 0x1d52589c0031625)))) (q (q (q (w 0xc3e047558006 0x1f0e00187c28f83 0x1d4a3dec0030f79 0xc3b247538006) (w 0x53e001814e8ecb 0x2a62678c00319e1 0xc62a4a998006 0x31ce0018c7298ab)) (q (w 0x1de2161c0030585 0xc65047798006 0x2fee0018bfa9943 0x1b6a001c0031a5d) (w 0x3742697c3230a3a 0x16144e64dd187f2 0xfe467b4e1d916e 0x1d543d4827c99ef))) (q (q (w 0x259432e89669c3f 0x1b8c33d8ac29c43 0x3ac07681d69c47 0x26fc29388929c4b) (w 0x33a6674886a9c4f 0x1cf467bc3f919ee 0xb8436a4e298402 0x1d243b34e2b85da)) (q (w 0x1d543d04767810a 0x4c00b88449c5b 0x1322717c9d90032 0xfa462a4e318eae) (w 0x1842719c431086a 0x14546c14e35841a 0x13c46138b470b32 0x22d468783d51506)))))))) (q (q (q (q (q (q (q (w 0x8b421f4e3799a2 0x1f563ea8b469c73 0x38ee0fc82031179 0x10fa71ec16116f1) (w 0x159a173c2f105ce 0x195271fc5dd08da 0x202a142c2850922 0x282a720c5cf0b92)) (q (w 0x1b941d64a8d951a 0x9ac5d34e438dba 0x391e37789f89c8b 0x3926344868f0e25) (w 0x1a3434486731b81 0x393633886529c97 0x3924727c6eb13f9 0x194c03186509ca3))) (q (q (w 0x36e2729c68d0d16 0x28444294db98922 0x395637789509423 0x370272bc27306d5) (w 0x25426e0c68d0d12 0x1bac37789fd14a6 0x612529c6890d1e 0x294c4fc41f983f2)) (q (w 0x9cc1ff83709cb3 0x56c0b088f912d6 0x9cc1524e5b8266 0x27f45cb8e489cbb) (w 0x152c3744e5f859a 0x39861a8868d0d1e 0x1d8a731c10b06bd 0x1f0c6704e65828a)))) (q (q (q (w 0xdec2358b3c9ccf 0x170446b4b3d8cb2 0x1bb460d4e6993fa 0x136426a84cf1b82) (w 0x18cc6988630899f 0x1a3434482c91a63 0x51c2b44e6b93ca 0x39be2a486d09cdb)) (q (w 0x1a2c7374e7193b2 0xb241a78e6f8d12 0x22d2739ce59059a 0x1edc152807f0b0a) (w 0x26ec33786f910a6 0x18c44f24e75890a 0x135424984ad0dda 0xc8c73a868d0d12))) (q (q (w 0x39cc4ec8745126a 0x9ac72c898313f2 0x1a2c34686531ca6 0x10cc10088f8895b) (w 0x39de2a386d09ceb 0x7b40f782190365 0x1a3434586509cf3 0x17443ad856c9cf7)) (q (w 0x1d7c13586529cfb 0x39cc4ec868d0d16 0x280473d846b1306 0xa623afce5912d6) (w 0x1a2c3af89cb0922 0xa6673d868d059a 0xe044a8824b1cd5 0xa94150807f116a))))) (q (q (q (q (w 0x19bc37c88530f6e 0x24d419184851376 0x27e473989d90e8a 0x9ac73d8e591306) (w 0x1a2c34682990ca6 0x1d7e5208a668533 0x124a735c4330fc6 0x394c14c8e779cee)) (q (w 0xd3c34484d50d16 0x39ec72c82cd0592 0x13542b18e768533 0x39de3458e530d12) (w 0x65c09081150891 0xf044fe41158452 0x10cc21a83e710f2 0x58408a88d7041a))) (q (q (w 0xa94033807f116a 0x1be442987ed0f6e 0x272c24289bb0cde 0x394c135828d1cee) (w 0x39ec25682990ca6 0x27e473989d90e8a 0x260c191868d0d16 0x3964164834f126a)) (q (w 0x1bb44f24115859a 0x4543388dcc8243 0x8541a5888e822b 0x279412986328533) (w 0x1a3434482cf059a 0x1bbc376895104a7 0x28426e6c115095b 0x28846ba4e5387e6)))) (q (q (q (w 0x19e46e64e73908e 0x37a08ac9f9022a 0xacc1b24dcd817a 0xee41dd8e688567) (w 0x28042fe87309cd3 0x1a3c2f487309cef 0xa642194e7b8d16 0xfcc73b88f88533)) (q (w 0x1a2c34783e707e2 0x27946e089ba9cef 0x2ab26e0c65d0cc6 0x1f0a556c68b0d1e) (w 0x283273fc3b1076e 0x84c3084e819442 0x3a1625689f89d07 0x32a6109807f1951))) (q (q (w 0x1f6c743c2731575 0xefc54c4e8990a6 0x39c2746c3b51d17 0xb241a786890d16) (w 0x39c672c8e85059a 0x39e2747c4cf13f1 0xa40a74e7987ce 0x6140c3827501d6)) (q (w 0x1fc72e82a5054e 0x3952748c6650426 0xf9c1bd8e9386a2 0xe0473489509d2b) (w 0x22d472d8e95085e 0x1fb456685631d22 0x2684191878b0f6e 0x26ec37c88530fb6)))))) (q (q (q (q (q (w 0x24d43328e711d1e 0x260c4fc873b1d0a 0x268608a89ef1cb2 0x1f6c4d08e8712d5) (w 0x24d433286f910a6 0x1cec742811513de 0x268672c898313f2 0x28844d08de91395)) (q (w 0x3a3c4dd86f9108e 0x27e4332873b1ce2 0x4544f78e591306 0x39d24d0ce85126a) (w 0x260c19183e70842 0x396e3958de99cb2 0x1d1437c88530fda 0x39644c1868b0d1e))) (q (q (w 0x27bc74289350cca 0x39c64d08a01022a 0x3a1e4b583e706d5 0x272c2fe8e771ce9) (w 0x3a1c39885c7141a 0x9cc3f687db1442 0x1be44b58853108e 0xc8c345868f1ce2)) (q (w 0x4544f789350cca 0x280473789d90e8a 0xb24742834f1342 0x268672c8983059a) (w 0x11e623c814b0ad5 0x27e44d084cf1375 0x25ac1398e869343 0x1fb408a89ef1bd2)))) (q (q (q (w 0x1d1437c88530fb6 0x1caa6f4ce591306 0x10ca737c68b0d1e 0x37a47374e718426) (w 0x37a64d0865b13f2 0x1fb473783e70531 0xc8c3a286f910a6 0x24d432d8e591306)) (q (w 0xa664fc89a11bd2 0x27f25ccc4211731 0x1be43a089fd8b66 0x159c5108de9908e) (w 0x1a2c34787290b8e 0x272c2388e591306 0x26ec08a89ef155a 0x27644d0865b0cf6))) (q (q (w 0x286214cc1210532 0x27e2556c1fb027e 0x19f44f242998532 0x27e44d08e6f8dda) (w 0x3a1633d81209ceb 0x268432d8e530df1 0x27e414c8a010e76 0x24d41398e591306)) (q (w 0x394e08a89ef1cea 0x2542743c07f054d 0x25ac730c6ef1cc2 0x1be2729c9f91ca6) (w 0x3a144dd4e8f9096 0x3942742c13318e2 0xdec1f3842f075e 0x4544f783231d0a))))) (q (q (q (q (w 0x211c51088530fda 0x196c72989cb0df2 0x260c4fc873b1342 0x10be14c8a011cb2) (w 0x24d4728ce890df1 0x196c217896b1cea 0x1cec08a89ef1342 0x280472c898313f2)) (q (w 0x3a4c4b5442f8532 0x196c49a86f91d12 0x1cec08a89ef1342 0x280472c898313f2) (w 0x2684737842f0532 0xabc148429993f2 0x18c6b742af80ae 0xa4a217c291051e))) (q (q (w 0x16045e88e0b06f2 0x45416685e91cf6 0x10ba1bcc54b0532 0x45414c82cd055a) (w 0x1ba41a8896a855b 0x1fb44a884331cee 0x1be465e88531cd2 0xab42c288b50426)) (q (w 0x152c1bc89d90e8a 0x260c191868d0d1e 0x27bc4dd86631cb2 0x379442342ad822a) (w 0x39644c187450df2 0x11c4331829904d6 0x37921bcc11513de 0x11c4331829904d6)))) (q (q (q (w 0x27646f4811513de 0x260c15689cb06f2 0x27bc4dd86631cb2 0x9ac5e942ad822a) (w 0x1be4423882d0532 0x260c1568a010e76 0x27bc4dd86631cb2 0x2aec4b54379822a)) (q (w 0x39644c1829904d6 0x1be473088530fb6 0x198c72c89830e76 0x280408a89ef1376) (w 0xab61bc89cb055a 0x4821bcc583085d 0x151c15784bd08ba 0xa4403182c9069e))) (q (q (w 0x396414c82cd055a 0x39e4735442f822a 0x1744566821311f2 0x16444ec8601116a) (w 0xb3c38a842f0b1a 0xd3c19184d909aa 0x5472c89830592 0x272c148805b00be)) (q (w 0xb3414c82ad06f2 0x199437c88530fda 0xb2608a89ef126a 0xa6415788a70241) (w 0x48616682ad022a 0x28040908e5b13b1 0x1be442987ed0592 0x1994147868b0d1e))))))) (q (q (q (q (q (q (w 0x45414c89ef126a 0x4844ec4115859a 0x39644c181150e8a 0x4863e18840822b) (w 0x45415884cf0559 0x18c24a41158532 0x45608a89f88533 0x5141f9895d0e49)) (q (w 0x288463842ad8ba2 0x39f43208ad8855f 0x5141f982ad0ba2 0x219c40a8a0c855b) (w 0x10d2158c5d1122a 0x213470d42c99a0a 0x2fd421a42cd8866 0x5144ae8dae859f))) (q (q (w 0x2af4153437987e6 0x17424a442f886a 0x13565fd87bc899f 0x13664fc8a531305) (w 0x1c7a129c2531269 0x3282300c5d50d56 0x1fdc22b468d8056 0x11ac1cd468f8eae)) (q (w 0x20ce3a988328737 0x91e1238329054d 0x2daa294c8110a51 0x20462a7835902c6) (w 0x83c4ec8549111d 0x148c30b484d8426 0x245668e89fc91f3 0x1be442888270c2d)))) (q (q (q (w 0x24544ec874512d7 0x1b5c32d851d109a 0x454344868b0da6 0x13664fc88b509b2) (w 0x1d4036874d0f91 0x392c4f2484d865e 0x61c0398754916b 0x4e40a187569343)) (q (w 0x12b66ff84ac8eaf 0x272e0a2804706dd 0x10c23d2c7650f49 0x1e9413e49e587ce) (w 0xfdc1f687c08f4b 0x22d645a89ba93fb 0x94a48ac91513b1 0x196c4fc866f0cd2))) (q (q (w 0x393c3848e5e84a7 0x2806723895093b3 0xf8446b820d0c2d 0x1a2c36b8e490a3a) (w 0x209c4a881150d12 0x27e43a286f910a2 0x1a2c64f48d7922a 0x393a529c1150d12)) (q (w 0x27644c189f911ae 0x1a46bc9f912a2 0x1bbc46b400787ce 0x264437c48d793f2) (w 0x534006877e92a3 0x53628e84bc801b 0x79a3bfc2151b55 0x19bc45a499180ba))))) (q (q (q (q (w 0x27e46e089ef0cd6 0x185a45ac8d70cb6 0x147444789d9842a 0x1a2434586d514a6) (w 0x12b44288827022a 0x196c6e089ef0e8a 0x22d449a891511ae 0x94c500411593f2)) (q (w 0x45646b81151376 0x4544c1838b1ca9 0x31ea08ac9f909b2 0x30bc45e42538be2) (w 0x125a256c8c511ba 0x12fc0728513018e 0x17c4210872e89b3 0xf546af46898d66))) (q (q (w 0x223e399871e8d17 0xa9245ac415180d 0xdc246bc2a319aa 0xf5c5ef49158c82) (w 0x1fe423e4935969e 0x16ec45c447d88f6 0x12ea3fcc8ad112e 0x20724c1c6770a86)) (q (w 0x38dc45d49bb811a 0x19524f7c89f1172 0x8463f49f98516 0x294e1c0896e9403) (w 0xa46774abd9172 0x19dc65d4b4f8042 0x2f4e33d84ba96d7 0x301e39d8733130d)))) (q (q (q (w 0x2f72617c0c700c9 0x363a63fc6710d66 0x45420f4c9f822a 0x1a5433d8638883f) (w 0xfac1fa87bc99df 0x3476628894a9a0b 0x18da6afc3b30861 0xe740e04d8f8e22)) (q (w 0x37061be89709b5f 0x16c1484de592ae 0x2b5c1cf8a9a9bd3 0x2ed467782e917be) (w 0xd7a54dc1150df6 0x15aa1e1c2450786 0x1acc3954147828e 0x187c3598e4c9bff))) (q (q (w 0x5760ae881c9c17 0x238a71bcabd12a9 0x391e4ab893d18f6 0x27ca724c6710c61) (w 0x392e13582731c16 0x3922350c6a104cd 0x25345288e498c3e 0x4542044e4d9296)) (q (w 0xb4608a82d08813 0x1042065c1150195 0x45458f4411822a 0xf2608a83c8963f) (w 0x29a257fc11515fd 0x4545504a69822a 0x2f6e08a8bda9543 0x2f9256fc11515bd)))))) (q (q (q (q (q (w 0x4540094be5822a 0xd0608a83408027 0x6200bc115002d 0x4544c64019822a) (w 0x1c5e08a8716931b 0x305a61ac1151869 0x4545eb4c17822a 0x310e08a8c4297af)) (q (w 0x33ca48cc1151231 0x4546134cf3822a 0x343608a8d0c984f 0x353a687c1151a1d) (w 0x45466e4d4f822a 0x333608a8ccc99bb 0x266a6c6c1151b19 0x45458e499b822a))) (q (q (w 0x45608a87d4963b 0x24fc4ab88b51299 0xe2c45047d591c6 0x1b045cb48b586fa) (w 0x393e0a8881c972f 0x1f02729c01310a9 0x6441b4e5587de 0x1adc5d44e598026)) (q (w 0x397e00c881c9cb7 0x14dc2958d8d0026 0x6400b883c8a57 0x19e465d45378026) (w 0x6400b8e529b1b 0x19f412b8a469ca7 0x398620f8bde948f 0x39a60098019100d)))) (q (q (q (w 0x361a69acd3517c9 0x108c1684d878846 0x39d61a9899c9cdf 0x1026e7cdcf03d9) (w 0x1acc57f4e77815e 0x376e33a8dda95ff 0x397e00980171cbd 0xec61d883b70f81)) (q (w 0x21d273cc6bb15bd 0x1a5431c4e7b841e 0x108c3974e7d8cfa 0x85c10e88749d0b) (w 0x22f411488769d13 0x96c6ed4e899d12 0x1a603481849bb7 0x3a4619a833f05a1))) (q (q (w 0x367a749c681057a 0x6941684e95827e 0x107420b82d09d2f 0x3a6e49389f49d33) (w 0x53274ec9ef1145 0x5360c3861500ce 0x125c28785110e51 0x2d1c28a86029d3f)) (q (w 0x17fc6224ea197ee 0x5c00d4ea38bee 0x210a752c0130032 0x46e44b811b0252) (w 0x1b4a0aec15d12dd 0x3a9e33c86b3067e 0x3962734c0171cd1 0x10141684e59802e))))) (q (q (q (q (w 0x19f436944058816 0x3382205c94b14a2 0x21123d5c27d0f56 0x1aba670c16302d2) (w 0x2c541684ea9860e 0x147430a4b159d32 0x5a40b189a69d57 0x26564ca85669d5b)) (q (w 0x2cb25eac13f17a9 0x55c4d34b2d84ae 0x1adc3294eaf82a2 0x3ace03384a49d63) (w 0x2eb61688b031759 0xb0275acafb1605 0x1d746ba42c1842a 0x174c1008aae8ebb))) (q (q (w 0x17bc4654eb78292 0x3aee35e86d69d73 0x3af656f8711066a 0x15a275fc5f71195) (w 0x313a3adc5d10eb6 0x19f43194c4f8112 0xf9c1b64ec18d2a 0xcf619e8c4e9d87)) (q (w 0x1d6a627c1fd155d 0x174c6274ec5828a 0x230c1ed893e989f 0x264603089909d8f) (w 0x1cc2764c65713e1 0x20042534ecb8d8a 0x33f667e8be49d9b 0x18e2157c2af0f01)))) (q (q (q (w 0x232a767c69708b6 0x2242768c5e30bda 0x187c7604a3b9476 0x28c65148a309da7) (w 0x3a4275fc5ff1d7d 0x96c7604ed58836 0x393e0ab8e4e9daf 0x13042628507092d)) (q (w 0x97423086389db3 0x29fc21a4edb8cfe 0x9ac1b74edd8c2e 0x58c0b4881c9dbf) (w 0x174c1f88a3c9dc3 0x20ce41986929dc7 0x232a772c1fd11fd 0x2c4c6824ee78a62))) (q (q (w 0x3ba620e837a9a0b 0x6025facbf50861 0x11ac25f4eeb83f6 0x11ac6dd4eed80ce) (w 0x3bbe06780e49b77 0x3952778c4930cb1 0x108c5a34e5587d2 0x3ac41684ef38d82)) (q (w 0xdec37283571deb 0x31ec5024ef79d32 0x174c47d85c70ba2 0x3bee29384a69df3) (w 0x3baa26cc09f09b1 0x17fc72c4eeb827e 0x14645744efd8bee 0x2f2a361c6c30a2a)))))))))) (q (q (q (q (q (w 0x369c2044bcb8a4e 0x2fda77fc72d1b4f 0x3c0637d872b0a2a 0x383a58bc211162d) (w 0xebc1af4e0f8422 0x3c1635a86569e07 0xcca783c69d0811 0x89c4704333813e)) (q (w 0x21e47838a829e13 0x3c2e35a86d89e0f 0x232a786c0d305a1 0xc3432b4f0f8b32) (w 0x18c435086349e23 0x118413286348d43 0x3c4e02f865488c3 0x1b6a78ac6a90da5))) (q (q (w 0x343422d899b0a5a 0x3c5e31986310dfa 0x3c66496866b13a5 0x2ed458686dd1e2d) (w 0x31344f54f178d2a 0x3c6e3608b46989b 0x3b4a78ec66b115d 0x3c5c4574ed384b6)) (q (w 0x4fc47d4f1f9152 0xf642048f1a9e43 0x19ec78b4f1b97b6 0x384e709836e9e2f) (w 0x26cc791cf1713a5 0x4c00b880c9e4b 0x5145244f278032 0x27ac78b89c09e53)))) (q (q (q (w 0x1f363e6835e9e57 0x3112796cb0d1a19 0x2ed436986fd0d6a 0x18c417482e109de) (w 0x1a5430f86331a62 0x19ac332897d12fe 0x3c12174c65b052a 0x1a7475344ef8902)) (q (w 0x3c162968f0a9d4f 0x311435b852d0da1 0x2ed458686fd05a2 0x12ac7884f0b8d2a) (w 0x2b7c35b86d10da6 0x3854318845b1e16 0x19944bb897f0c3e 0x12ae34a865b0cde))) (q (q (w 0x3122785c6b705a1 0xb42788c6b30d6a 0x19dc4de4f2f8836 0x2e2e19d8b8a9e63) (w 0x1b4a6ccc6b51b31 0x14b47294f33861a 0x3cde35d8c9e9e6b 0x3cca79cc6bd0da1)) (q (w 0x37e470b4f338632 0x3c3c3964df98bbe 0x1a6c64f841f0d72 0x385e37d8a830d3a) (w 0x2342787cebf18f5 0xb843194f3b840a 0x9ac6dd4d319a62 0x39be20d8e6e9b77))))) (q (q (q (w 0x195a79ec4711b85 0x2aec3548f3f84d6 0x2904571872508d6 0x31a41684f419442) (w 0x7b27a1c6dd0dfe 0x19c46ae4f459d32 0x3d1e2fb8e689abb 0x14da035c06b0309)) (q (w 0x16dc7524f498bee 0xe7c1f14f4b8b4e 0x3ba61448ee887c7 0xb3e03f8205059d) (w 0xa927a6cd930f01 0x21c4d34f4f80de 0x34c18f8ef09ea3 0x17cc64a40d381aa))) (w 0x38f62c28e3c992b 0x13ba767c67b1d9d 0x17fc5c444ef8cee 0x1713))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2576128490155799620174094440783916),(2,1491011),(3,140203705229375),(4,13909313446075121041416),(5,1148548761964372158),(6,51509329287318229683830175380585627652),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(23,515044718053547161499015979150),(26,8560262142083443769477),(27,7674566192526900969608),(40,129659876868988179732037639),(52,10330320810210796642311),(53,10330361346455935041543),(65,11474451344426015399991),(83,900812294652559497),(84,13208364209366676987945),(93,537317966911333167452860252293),(101,4422080338314117699579800034803847),(105,571996610354761193243337285775),(121,140204712517791),(125,1148545462288638128),(126,125908511482057),(134,10330415389651463372805),(136,140202833731774),(138,1148557006153957565),(139,968373436022988947),(141,6678405983748827086872),(144,1652879341253935148),(163,1540278906014588947),(166,3925312307085574264795925594679528632835317780),(167,212945636025492529259076435972),(174,76167972019532010070442038),(215,8302034751047723122833),(216,102265185861787),(220,8412530502476195242009),(231,1035950524204638342),(236,130857723076784),(252,10330316306611169271816),(255,711654512695975969),(287,77077802650529023699435670),(288,13909313428480787251208),(291,89464348029149190027550728),(294,38388006895662306659917849),(295,10773348923201055662084),(296,10773348927599370608644),(297,1148557008301383839),(300,1049465172316979241),(310,1396185707164590121),(317,886453928013460628651850924038),(318,10847144907794660253702),(322,8560329705974398263431),(332,1035941177416278183),(342,316951037252296291031613628441),(343,1265568125979009046),(344,38388006954235494054682697),(345,6936791021115759992980),(352,12987084341975041187857),(353,307041168527758110209454997532),(356,38689205319392536371265568),(358,2596363850481581651626321066008584),(359,2596329188160407874007276720431124),(360,12483674284),(366,8412688190593211465860),(371,1067459227310989472),(372,76471642451064060195110953),(373,125355601207437),(384,170427993677839),(386,108202661339682297392472100),(389,128452426897000134244352014),(405,96718788228420167769726993),(409,62871558999301202585575569),(414,52292277418492987725455495),(416,106115355779217),(444,38388006882169101775986713),(461,99139259480959275338375193),(465,1130533811484336284),(468,28412966809682178847457300),(469,124258908332187),(472,14905446628856040955950),(481,11363433064927097757716),(483,1148557008100139167),(484,106115557138606),(497,7084410015749225414812),(514,106115691372716),(516,140200686117036),(517,71937727887663422805671988),(520,106115691282591),(527,140200551833772),(535,2596405940442843567584320935952392),(544,80273342496835),(546,96718788372538105765789725),(547,108311694327940),(548,109411205955716),(549,116008275722372),(550,124804368744580),(552,89464348038150891455676424),(554,16912416869),(555,1459221259950268420),(560,8560320698774204096645),(564,1026932878649892996),(572,1540287703248461831),(573,12027736546106405347334),(574,33551454981417354465230854),(585,963883583378350214),(586,1035941177416278150),(587,1035945575865442438),(597,626466877965940298983731101737),(598,440756830163169145189180882972),(603,12987084341975980433433),(611,140202162249881),(612,15053020595190753755202),(614,112709740839044),(615,1035941177416278159),(616,113809252466820),(618,2150098843603716468584700197396484),(619,120406322233476),(620,315820256148460409418912161107197832716433),(621,14093884498192089227295),(630,130857454641328),(631,127007486189734),(636,1612345848116158543),(638,886471458323293278057397870624),(639,7140220307840622786017830919241760),(660,262472305868950137102397882384),(661,9298172442926567202940),(667,1035947774888738918),(695,118761350340756),(715,1026939475719528595),(721,226507986247784),(741,119688342092277903713206338),(747,106390194929463386641268767),(768,14093889002892302229583),(772,18740379517029239962648584),(777,316951037030921847499254923295),(784,15436906723),(806,1148545462221480112),(833,1031443076017758341),(836,1148544913673478303),(837,1139514621720789020),(838,20856405592772658254225414),(839,30225949706249592599789572),(841,1639370194458083372),(848,626467786025566774630070681732),(849,8449626711987856973988),(851,1135037413527748780),(855,1648378493358686254),(856,1648386740299874350),(865,5152323844489406599036548953661590),(867,1144045712428351662),(899,5152356029419381379832756267360411),(902,118210654806169),(907,76473118285205137123434641),(910,139102852333688),(932,1751936540138848260),(933,11437553313091718209561),(934,1769950938648330244),(935,15237587135461690187831),(936,3579060201952221798408),(937,1751958533056086060),(938,1823994134176776196),(939,15089828501747556081668),(940,7748447747163028619411),(941,4685909891719199383574),(942,31435871731111196889497625),(943,15237582628563527934014),(944,3547445),(945,227052842434582),(946,1769972931565568044),(947,178283314408939000453610389508),(949,2150158270771006118234128973406212),(951,1697927434773184544),(953,3318031),(954,3547409),(955,3252501),(956,19949194611137382822494212),(957,4722911475605672017952),(958,999919528296767638),(959,96718788372538105765634065),(962,3449113),(964,3514649),(965,3547417),(966,3350811),(968,3416349),(970,3547421),(971,3383583),(972,3514655),(973,3547423),(975,3219749),(977,3350821),(978,262474118076930293647676858374),(979,3252519),(981,33551454981403058733637638),(984,13023869716791220813832),(985,3481897),(987,3547433),(988,14352044320389790793794),(989,14499618272979467206722),(990,1783483730447679532),(991,14942340130748496445506),(992,1819512527466643500),(993,1842030525603495980),(994,3187007),(998,1265544484197007380),(999,3449141),(1000,316944085707396009139298893832),(1001,1337638912679927846),(1002,626464761902786407186028724254),(1005,3547447),(1006,1148557007630377119),(1007,3187055),(1008,96718751587136349269131295),(1014,3547457),(1015,3252549),(1017,3006791),(1018,3318085),(1020,684615319523917848),(1021,80273342496875),(1023,3449161),(1024,3481929),(1025,3514697),(1027,756685010740740136),(1028,1026900988382969956),(1029,14610298737421724516418),(1030,900800198816596040),(1031,864771401797632064),(1032,100615985537171),(1033,227055460081686),(1034,3449175),(1036,3514711),(1038,1134987379439861884),(1039,1143994578694602878),(1043,3514721),(1044,963850593599782998),(1046,3383655),(1047,3481959),(1049,32947139744644019507281964),(1051,819735405523927094),(1053,106390158144070976665034777),(1054,1035908187637710950),(1057,684627416702812184),(1058,1008886589873487968),(1061,3449209),(1062,12130544221903226470881691335905116169),(1066,810728206269186100),(1067,38388006850631808615448607),(1069,3416445),(1070,851279296895164548),(1073,1026930674324283433),(1074,1031443075883933832),(1084,140204712976574),(1089,1062977069301235887),(1090,900803498021822473),(1093,8486529173794392449040),(1094,7416248718502241697832),(1095,14093884498194371297374),(1101,106393183410099065501261856),(1106,548888),(1107,125909182521480),(1114,106115019227160),(1119,1013428127148531847),(1124,12987084341975980441631),(1125,119860593524856),(1131,6004316231099598000573751083728900),(1135,1040449724912705683),(1141,711649014467035166),(1148,12987084341975309688864),(1152,9372008966515296960686),(1153,125907571515539),(1154,1013431976445812881),(1155,13208413748962578186278),(1156,129757943029959),(1157,1396163717603188767),(1158,13208413748962577801223),(1159,1148524020469325969),(1160,11806488233050628382752),(1161,9408974512256620175567),(1162,93695846661227923003334678),(1163,76170591709399203657646216),(1164,539806844418294389203784573063),(1165,1035953266741813289),(1166,14942159953224739758086),(1171,1040457421293019305),(1178,9408839382824771641501),(1185,238048428613654),(1192,38690090808144070837764128),(1197,569519521424225367597751271558),(1198,210560637919254),(1205,4722911475605671903264),(1209,1062977070777917636),(1210,1071984270032773325),(1217,8523409190730717511876),(1222,1148541615004549255),(1224,8191250673024489439367),(1225,70126147096801536703266948),(1226,103371643980143588660666420),(1227,9408911464059450671280),(1228,1148547662855143593),(1229,981897982156251301),(1230,77078356052838589796892830),(1231,1035937876733272169),(1232,8215069155849715135436939159814150),(1233,1144014365272825887),(1235,80273342496888),(1237,1144052852475240513),(1239,138553766936697),(1245,76169742915970285777748092),(1253,11437373169105750794247),(1260,12987084341975510949905),(1266,11806776465076047544352),(1271,7121127828872801714200),(1276,8560329705973257527431),(1278,14905541226988472623148),(1280,10920940888539839766533),(1284,96718788228420168440872991),(1285,96718788228420168440864797),(1286,1540287703718486089),(1287,16979525660),(1288,207262103035942),(1289,2892057),(1290,38689205319374392080367624),(1291,14093889002891697905695),(1292,28412966809682178847457288),(1293,11437274089914821238809),(1294,12618009843414641926169),(1295,9408812373322977894598),(1296,3383639),(1297,31133308234815862091358230),(1298,3383607),(1299,2547993),(1300,154485544902678),(1301,2287643980713353723924),(1302,89464348038143194538647559),(1303,4722938493354474258464),(1304,26296424220598897903583252),(1305,140203706269907),(1306,972895731106570390),(1307,154487692648470),(1308,3468379716618840883208),(1309,356563002557157697205488001046),(1310,423386197889835039),(1311,8043649714781443809426),(1312,3383679),(1313,56826191963905616159858828),(1314,689133764974657566),(1315,125907236135081),(1316,4722938491705206751254),(1317,576530577130709023),(1318,1013428127551529110),(1319,972892981723308165),(1320,1067452076055625780),(1321,1135006622168350774),(1322,9297884160865784561694),(1323,99510097608728),(1324,119305065267224),(1325,84120693112872),(1326,1589822351347335190),(1327,4722938500501971124256),(1328,316951037510550711912844738592),(1329,84120693014568),(1330,1396172513025007638),(1331,14093884495993535733822),(1332,1148544913472061599),(1333,119307280056392),(1334,64987179143083960426365063),(1335,76171550976138523995766814),(1336,1148555358362935455),(1337,31133566520765789206003734),(1338,1139538264443338948),(1339,1139523969114177600),(1340,977386682523910208),(1341,84116934934568),(1342,4722803383716385701920),(1343,2892097),(1344,70125667467947571225632921),(1345,140204713017532),(1346,8191327264457543114887),(1347,14093889002891697987639),(1348,968384434159108228),(1349,8412724170455587283040),(1350,93998705134287252797775901),(1351,176475777458214),(1352,57429843203460139597349006),(1353,84122639728692),(1354,139104060145843),(1355,1143998427991883828),(1356,262470492037476332793191841836),(1357,9408979014206577254596),(1358,176480207183976),(1359,84116263829544),(1360,105015844151461),(1361,3416373),(1362,1540278906014343187),(1363,9298023808193663434908),(1364,9408852906269245431961),(1365,1144045712428294318),(1366,28412966809700321191993352),(1367,4722803383716385390614),(1368,968358042658701342),(1369,38690311993429820635922464),(1370,124259512500402),(1371,140204712927439),(1372,125354527137816),(1373,1396185707835744294),(1374,1135006620221620248),(1375,9371954918370892693659),(1376,5152286701149998147341654684778638),(1377,1044961022799585444),(1378,1017933926403367090),(1379,711652310518341665),(1380,4686017978110256078873),(1381,96718788507646093647151135),(1382,96718788507663686974177311),(1383,3210048738393241862164),(1384,316944085707396009139433111560),(1385,2596405950115504647231149126713352),(1386,1071984268623028391),(1387,140204713033950),(1388,4722938491703528972326),(1389,12618036865012607426579),(1390,3468379716618840883220),(1391,139100905971886),(1392,3449129),(1393,1540300898059345990),(1394,96718788507646094117044256),(1395,1589841045729558590),(1396,5152281742740121736583994464714894),(1397,1126024165750956215),(1398,2810167),(1399,1139534965237235890),(1400,13208337187765423038502),(1401,38689205319392536505581600),(1402,12987070831177568362528),(1403,1044961022799618244),(1404,8781695134059420057773),(1405,130857454665901),(1406,1544805047442587680),(1407,77078319204407881947021516),(1408,100067437764742),(1409,140204578291884),(1410,423386197419933718),(1411,1071984268556165296),(1412,1855553421731151904),(1413,257515709381291302889053274120),(1414,139103590383803),(1415,1261090910939324424),(1416,1585381976390246432),(1417,1787965337157812228),(1418,549700692219197856098387468438),(1419,10330613552982870114321),(1420,1017933926738911410),(1421,99135754459968184181399577),(1422,1040433780048076967),(1423,103915996954781),(1424,1139538264443338916),(1425,1481701871268839432),(1426,1049450876786745509),(1427,756683907134595081),(1428,1265581870545502240),(1429,38689205256323997297180680),(1430,9335097462319832473769),(1431,19647073881740212246355976),(1432,864776896871931929),(1433,869299194304913553),(1434,13208364209916567281737),(1435,1337586683192983560),(1436,154487222747158),(1437,12987084341976450179097),(1438,56829324605287432133439569433671221335),(1439,1148548761561579679),(1440,1585389672971640864),(1441,7895855029175781105673),(1442,10330424401798990340103),(1443,140204713033918),(1444,1396220891536605206),(1445,6715326459403781218327),(1446,10330505461644010881029),(1447,10921224649951181709317),(1448,1044961022799282309),(1449,2596329188160407874007276921757718),(1450,10330505466592283009046),(1451,9408965508355497320607),(1452,89464237222577360865640456),(1453,1265541734411264025),(1454,62870636653085369849487502),(1455,316941969976562748141802356758),(1456,7674624745369370738828),(1457,67102504256071074493677710),(1458,1071986469257216049),(1459,89464237222577360865640473),(1460,63475173286816934754680979),(1461,1148544912062988454),(1462,824246153520529555),(1463,1148548761762881695),(1464,1445725855640322080),(1465,38689205256342141722296352),(1466,7674606730971398152334),(1467,8191075032088595030158),(1468,122060287959190),(1469,96718788228420167501348881),(1470,118761685811348),(1471,96718788498638894392385561),(1472,14093889002891228225567),(1473,1337586683192967176),(1474,89464347903039054343880729),(1475,103367843513964111937658905),(1476,9408771818932743168154),(1477,7674633752569565028488),(1478,77077544414117043620905126),(1479,8302007728900404797638),(1480,123709488136340),(1481,4722938493354943954976),(1482,968374535333118072),(1483,77077839584537472532914300),(1484,1148555359033942175),(1485,314470321470415540720478142508),(1486,8781695141208258961583),(1487,102265051635858),(1488,1013431976446255264),(1489,8302007728900270194847),(1490,1013428677844263072),(1491,1071983720075149383),(1492,71937838568131166416920721),(1493,1612398074985766950),(1494,77075957791451526288629917),(1495,123709958054038),(1496,1035937873579024425),(1497,67103316034428400521511079),(1498,139105000005820),(1499,972892981387763865),(1500,140203706310846),(1501,9408911461310067622054),(1502,1148544913740710054),(1503,140204511650014),(1504,13208332683068834390054),(1505,1071982620496699568),(1506,1067447680156934276),(1507,1035893888684204071),(1508,127008962560166),(1509,99135754568056224505733137),(1510,67102393539577835217404049),(1511,227053312335894),(1512,9408852906269715611798),(1513,8449581677641186459844),(1514,4686035992508765560857),(1515,140203706032305),(1516,1044961022799618249),(1517,139101174472878),(1518,1071984270167023814),(1519,140202632265900),(1520,9297978755151536250903),(1521,1130533264211607716),(1522,1148539962448511135),(1523,11437373174605322436639),(1524,38388006751549868504039456),(1525,16913301625),(1526,15302295673),(1527,8412616116501197168692),(1528,127008492937417),(1529,125908511432852),(1530,316932297389292586809755336712),(1531,140204712902846),(1532,1589788262325731336),(1533,14647012062339038109700),(1534,14093889002891899527230),(1535,10330320812410021150725),(1536,10330568524683177787400),(1537,12987084341976248877087),(1538,8782540868951955669640180626825224),(1539,1135012667871715449),(1540,1044961022799356068),(1541,7932901679850289528979),(1542,968373436358566035),(1543,13023977846617617973310),(1544,38690312124036959078678560),(1545,8191327264458147487945),(1546,106115019767862),(1547,1148557008100040863),(1548,1396149973036507155),(1549,1026940575633997924),(1550,12987084358469326430240),(1551,1148557008368713906),(1552,1148524020670332958),(1553,9408843898520101027960),(1554,576527277656399913),(1555,140202632290476),(1556,10330424396851120906248),(1557,9372080983420290474079),(1558,13208337187766832390185),(1559,59847953106111429574983815),(1560,65289669037080275546341511),(1561,10367822327739895283720),(1562,1148557008100057269),(1563,9408812373322977894601),(1564,38385424085766964454301704),(1565,1148557007026356344),(1566,1004420928095117432),(1567,8523368650087532626056),(1568,1076487319165960312),(1569,1139548157161939118),(1570,981897982156210240),(1571,62870636594536924620849285),(1572,1144034165945630846),(1573,9371914347487110922366),(1574,9371972902526926135401),(1575,4722803379864336539670),(1576,1026926830060077110),(1577,119860794826872),(1578,14905446628855839596585),(1579,76774722469722402436710526),(1580,1396149973036556313),(1581,139653278580857),(1582,1445725857653702718),(1583,7969961827575153287318),(1584,515043811359123902082040602744),(1585,549710667370013839713662861458),(1586,968361341193584760),(1587,1720445434922934319),(1588,1044962122311065775),(1589,58035376132517817715196052),(1590,1148539963723727025),(1591,9408708775685859303581),(1592,1540287703248609302),(1593,32038895664264827462058000),(1594,1396185707433091110),(1595,12101951378659562012680),(1596,122060220735638),(1597,1148557008100057247),(1598,981902380337037398),(1599,140203236565190),(1600,1396146124343336982),(1601,122060220711062),(1602,1612345848115683335),(1603,109413554888838),(1604,1765480330611507246),(1605,869298644079050780),(1606,3088665),(1607,1697874653382623240),(1608,9298163434072474353694),(1609,1148545463832150192),(1610,1148538315932745878),(1611,125358687854678),(1612,1720445434923409502),(1613,154489974628456),(1614,140203236507838),(1615,1148557009173799084),(1616,19949194611138482535448580),(1617,108312969494662),(1618,96718788498638895130607647),(1619,99135754568056224505602065),(1620,21269757543339866656112722941657268249),(1621,1396163716931960851),(1622,139103522553884),(1623,1148555359436914878),(1624,127008023060630),(1625,38690312137563701080678432),(1626,9297974246605583335548),(1627,163286067650664),(1628,1031443076018151572),(1629,1148545463832068262),(1630,36573843402994766131363872),(1631,7932955736241568268447),(1632,972895730300346391),(1633,1135012667871666273),(1634,14093889002891899428926),(1635,1396146123605008409),(1636,139098824359964),(1637,76170591758970140002320532),(1638,9408654726441876037777),(1639,140204712624301),(1640,140204712566957),(1641,7563903741933061734533),(1642,10773348927599706152964),(1643,7637744768021773295756),(1644,1148548762098712766),(1645,79173158928400),(1646,8043748802220925706372),(1647,269902968788186869195566759980),(1648,8264965591174996852832),(1649,702630269400129597),(1650,15301845112),(1651,16913301628),(1652,14130782456952109105184),(1653,1148548761762930847),(1654,316951036920110768772467654685),(1655,1139536613296603300),(1656,4259616578594857141790073091914923799635935276),(1657,68916815471342982381764756),(1658,1396185707835744278),(1659,38690312137547757826342943),(1660,9408911461862038290630),(1661,2941239),(1662,140202632118431),(1663,122408425186410819356295234),(1664,2109531549725444853037173026586632),(1665,1044962121573064870),(1666,2150098845719631791801134055735300),(1667,8523395679932774531204),(1668,257506036793998641153001570312),(1669,9408965499558397796542),(1670,12953534641),(1671,1148557006153965749),(1672,999917328870326343),(1673,999917328869679127),(1674,316941969976531196553111699464),(1675,8523368657784918950023),(1676,4624854909797813294788254985568404),(1677,176475777458198),(1678,1026926824623882292),(1679,118210990350469),(1680,846779546430898324),(1681,1945625414278447136),(1682,1860056469454905366),(1683,70126220951332925597876358),(1684,972892981387763859),(1685,140204712763580),(1686,65289669010057028514799751),(1687,129757941997617),(1688,71335183677961894102442152),(1689,7674633752569565028492),(1690,1148555358832525471),(1691,887312492833161380),(1692,7895918079571503816727),(1693,1396151622303997977),(1694,584377824689863841435209760933),(1695,7674638256168252850309),(1696,1148538315999994054),(1697,3088737),(1698,1747456585514975276),(1699,106390194929471082820010001),(1700,106390194929471082819952657),(1701,8302007724501753921695),(1702,1035945575395221638),(1703,140203236270257),(1704,7785431306752970793092),(1705,1035950523265114246),(1706,1144031963700273247),(1707,62870636653085369849487496),(1708,98967321780264),(1709,1044961022799421613),(1710,129757876101284),(1711,96718788228421268220936221),(1712,3691814546196360548097185681571974),(1713,118761685827734),(1714,130857722839121),(1715,12618036868861838041110),(1716,33249297426092078395867158),(1717,227054990180374),(1718,1035925232349929606),(1719,972895730301067399),(1720,4722803382067117948950),(1721,9372080967477372067937),(1722,1540278906014588953),(1723,1126026915805282482),(1724,12987084341975510655001),(1725,10330415389651731947542),(1726,10330613559580208341014),(1727,10330613566177009647636),(1728,9408879933364501004454),(1729,981897982155882520),(1730,188570405363734),(1731,140202632143007),(1732,99516138307731),(1733,981889732597473426),(1734,1148544911861424294),(1735,9335083949869669785764),(1736,1396163717401862169),(1737,1860034479021023257),(1738,316951037030921839252917706777),(1739,12987052816779058880544),(1740,1044962122311262409),(1741,9408884439714182586569),(1742,140202632405182),(1743,10330415389101976133654),(1744,140204712960188),(1745,1148548761964232863),(1746,140201625632927),(1747,1148557008569901247),(1748,38688024583653881769361430),(1749,96718788228421267012976657),(1750,124524082079556639459106845),(1751,85836057752640374190612492),(1752,999917878962176135),(1753,8191327264457945718919),(1754,8191327264457945768071),(1755,3468280650071825137689),(1756,8523395679382683246727),(1757,1044962114592628775),(1758,10330505461644010897425),(1759,38690312164585298844901417),(1760,1144020420371922998),(1761,314467903397401868480129982505),(1762,1071984268623028369),(1763,115457101809195093984813111),(1764,8191322758109539254407),(1765,12987084341976450195481),(1766,4219246329085289787507094672441476),(1767,549711269803552101045015560334),(1768,96718788507646094452449305),(1769,96718788228420168440864793),(1770,1062977069368484009),(1771,1071986467646464175),(1772,1031443075413737619),(1773,1040457421158785193),(1774,140201759989950),(1775,70126220906302428560302276),(1776,999919528296767623),(1777,8560068465856640852101),(1778,1144020416680345652),(1779,138553499181212),(1780,1035923583082487951),(1781,7563957791726800871560),(1782,1148557008569802909),(1783,1540300898059345942),(1784,125359358943328),(1785,170980367065110),(1786,1062977069435707568),(1787,129757943029936),(1788,572004985123160095),(1789,31133418915280303409061913),(1790,12987084358469325946911),(1791,140204511649982),(1792,1540300897387798553),(1793,15302656096),(1794,138553498476640),(1795,138552827387990),(1796,945866434814353541),(1797,140203236565158),(1798,999917878961578119),(1799,10330613552982870097937),(1800,1148557008301646014),(1801,4058752127205888016406),(1802,9335097462319832539309),(1803,1148557005818355832),(1804,68010268423848631332905102),(1805,10330568530181138620424),(1806,119305065381912),(1807,252559716987521837668862312452),(1808,8486529194685113376822),(1809,125908242997412),(1810,86441664369572614550757395),(1811,9298059812248247607377),(1812,572010483352567839),(1813,1071984268623061157),(1814,1319590975911280644),(1815,1008926177124515936),(1816,262470492037476332790507159556),(1817,8194885800189954724829349793832992),(1818,12987084341976450474013),(1819,1134975279442591768),(1820,7121298999746992775313),(1821,711654505246302225),(1822,122060220588185),(1823,1540300897388191817),(1824,119687567288493311217205314),(1825,1022421581635739802),(1826,1071983720074371111),(1827,76472749255711228124626974),(1828,129757876101316),(1829,77078319190838247581622311),(1830,7231934393003637768244),(1831,9297875169613139968124),(1832,316951037916410611678642102313),(1833,981897982156111924),(1834,14905446628856175190060),(1835,1396172513494884393),(1836,981897982156128310),(1837,69822218383805565361184913),(1838,89464348038150891925479432),(1839,1135026966690889852),(1840,140202632208556),(1841,11363464594522200317977),(1842,1860034478551121945),(1843,33551602663459632861003820),(1844,981897982156013608),(1845,316951037916365554791446085664),(1846,1540282755446136851),(1847,140200551743647),(1848,96718788372538105765691417),(1849,1697904892972556313),(1850,631425892784853725417055871134),(1851,59243416400319521383055493),(1852,1148557009240957109),(1853,5756032705080064180249),(1854,1139536612960837796),(1855,15089914069593136472110),(1856,1860043277261791305),(1857,12987084341976450474009),(1858,1148548761762783391),(1859,89464347903039054343864345),(1860,725163654659670032),(1861,20771337592410081520240230993746149422),(1862,2535563670948496279326200072478766),(1863,231455788572776),(1864,12483698857),(1865,7416428880081804624008),(1866,10330568523584068886553),(1867,783720903834050715),(1868,105015642783903),(1869,76775239046128054444212326),(1870,5608377720134768689176),(1871,9408965503956914069638),(1872,77078356061860084581908638),(1873,9408843892471847182400),(1874,981897982155915292),(1875,1148557008703955113),(1876,1648378493358686271),(1877,12987449150588899278880),(1878,824246153117728888),(1879,716156463525953656),(1880,1044962122311000230),(1881,12101681162681919782980),(1882,9408970011955795984558),(1883,4722803379866618486815),(1884,8302039255746660786296),(1885,1062963875161702575),(1886,9334989363831664713897),(1887,1148540514217484408),(1888,1139536614974103716),(1889,170437120548886),(1890,4685909891719199383577),(1891,9334903780586948034588),(1892,8781695123062088728678),(1893,9408965499558397722799),(1894,15680200880999730036744),(1895,125907840344228),(1896,1148541615004549240),(1897,1139537714687156393),(1898,1148522920219582623),(1899,1139536614974202025),(1900,574473699433001609407595872390),(1901,1062975419631083653),(1902,38689205256342141588078624),(1903,170435509936150),(1904,9297983259302731743356),(1905,436896996973273119),(1906,9371657627461319139353),(1907,1013429776953213048),(1908,8523220018653901873302),(1909,10330568530181138620436),(1910,8560226109437797523465),(1911,62871780364728738858016904),(1913,1148557008703971487),(1914,8560329705972452130982),(1915,70126220757663846895968406),(1916,9334876726006049923159),(1917,99135754568056224639754248),(1918,9408843892471176093750),(1919,9408979025751919280321),(1920,140204712779966),(1921,1387212592636002324),(1922,1044962121036144816),(1923,1148557008704118972),(1924,8301904120267162320926),(1925,131407143190700),(1926,837764099362381959),(1927,9408979000460064317560),(1928,1076487319165960318),(1929,8560329705973257265287),(1930,129757942775919),(1931,1139536613296578748),(1932,8412724196295184293984),(1933,1148557008704118973),(1934,8412399911282416099352),(1935,626467784697230040342517579800),(1936,711634717660880919),(1937,76472823137299957770125408),(1938,76472823101268406066479176),(1939,981897982156275784),(1940,38690312124049053706543129),(1941,76776124467328340259012680),(1942,1139536612759666865),(1943,1148522920018280607),(1944,128108607766600),(1945,129757942767783),(1946,8043721780623161327668),(1947,1148557005482746028),(1948,1062977069368598703),(1949,8264843959344669401113),(1950,314467903397401870129397424169),(1951,1071984270166769703),(1952,4605525872183853073753861288815289954961178679),(1953,9335183032362355581100),(1954,67102135271650004401569934),(1955,77077249176143169047486504),(1956,77077507507122496574054502),(1957,1139534414608564252),(1958,1265559328208117785),(1959,89464347903039054343880711),(1960,5645361291824506896504)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733475,get4 s2733475 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733475 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x305a6ccc6771b31 0x199472e4ef18bfa 0x38d63a18e349cbb 0x3932566c73d1599) (w 0x2c7c5d64e4d8e12 0x39d61a88e74975b 0x34a361c6bf0d85 0x156c05d40d3862e)) (q (w 0x2bc613b8af08177 0x24d2735c73b1cd5 0x12ac1744935882a 0x12ae32f8b3485d3) (w 0xab219ec2190679 0x4fc62742ad8e7a 0x2cd603f8c008cbf 0x3b0a600c7630f01))) (q (q (w 0x106c6214c4f944a 0x1bec47984231d87 0x3d561108d4a9ea7 0x14b47abc6bd0db1) (w 0x3d6e24184be9eb3 0x3d76107807b030d 0xdea7afc3e71cad 0x179475c4f618dc2)) (q (w 0x193476a872e8bcb 0x19ec53a4eb98d72 0x3d9604684c29ec7 0x2c5674c8bcd1629) (w 0x9cc1b58cfb0c8d 0x385c73c8c9e979b 0x3b0c43c4cfb99a2 0xeb273cc6fb1de6)))) (q (q (q (w 0x8140c04ef3835a 0x3da60d381e89ecf 0x13bc782830d0519 0x84c44b4f6b8cee) (w 0x3dac0094f6d841a 0x1af41684f6b801e 0x61403384be9edf 0x2eb475f8e849ee3)) (q (w 0x17fc2118eca9d0b 0x21e418a8e0a9d97 0x37e61398df89ee7 0x3dd67388d930fc5) (w 0x2922199c5470665 0x218c4944f7787e6 0x238433588f29ef3 0x24bc32e89309ef7))) (q (q (w 0x19944ea491b9236 0x3c7444e4f7d925a 0x3de4334892e9e3b 0x19944fa4f7990c6) (w 0x19bc4974f7f9276 0x36ec3924f818cd2 0x28842e88ae31422 0xfcc6ddc8471482)) (q (w 0x187c69e8d5c9f07 0x21e4753841e9a7b 0x252c32e894c9d4f 0x27527c3c6ef1f0b) (w 0xf9c3924a8b9516 0x195c37286a906f6 0x15a423581330caa 0x17445108a4115c6))))) (q (q (q (q (w 0x382c15489989f13 0x387a154c6951aba 0x32340c04e1f8606 0x39e673c88e4991b) (w 0x3e2e457865d1161 0x3e36334865d136d 0x3e344da866313c1 0x64009844c9f1b)) (q (w 0x1bd44f34f8f802e 0x18527c9c9531f23 0x17044684f95893a 0x3e6609c8adc9f2f) (w 0x21525b4c54f16d1 0x276a7cdc16902c6 0x16f47344f9d8b66 0x17045984f9f8b56))) (q (q (w 0x3e8e2078f009f43 0x171c2e885d30fa9 0x16ac2318c408fab 0x1a543188d310da6) (w 0x31067c8861f0ce2 0x326c0c34d3192a6 0x3e9603f866f1937 0x24fa7d3c6ef1279)) (q (w 0x11744a24fa98dde 0x1bb43778bed1c9a 0x3eb67d2863b1f57 0x34c27d7c0cd17b5) (w 0x3eb66988d591f5a 0x10fc5ed82891cb5 0x10343848cdb069a 0x7f40f88fa11992)))) (q (q (q (w 0x3eb41c882070422 0x1be43378faa9cb7 0x3eb62e088969f43 0x227a7d8c5bd1b05) (w 0x34c472d8fb38dde 0x34c63778d309cb7 0x25227d0cfa11ab1 0x396c6988fb58b66)) (q (w 0x396e06781ec9a63 0x19cc5614fb78bde 0x14240724fb98c3e 0x25227ddc0cf03da) (w 0x16ac38e4fbd8dde 0x4fc77b88fa9f7f 0x11ac56782830266 0x187c33a8927165a))) (q (q (w 0x1bd44c289e70426 0xc3c16849279a62 0x254c49389da959f 0x3b343c3492792da) (w 0x249e2d989269d9b 0x34c4493838312d9 0x16ac2de8ea4924f 0x23727e1c5c11f83)) (q (w 0x3f162e088d11076 0x255c41d8f891041 0x3a9c14186ef1292 0x9745a84ea79f52) (w 0x3a9c4934fc78c3e 0x372753c5b31a62 0xef43e041c7838e 0x19e47534fc98766)))))) (q (q (q (q (q (w 0x3e9c69883831a62 0x22dc7d98927924e 0x35fc7da4927924e 0x24fc1f98d930f02) (w 0x2fb2698c1450dde 0x1bbc4ab82a98552 0x15a2698c9271a62 0x16ac4cd4ea78faa)) (q (w 0x118c1a4840b0d6a 0x2fb4726861f1d82 0x102e31d87090dda 0x2152698cd310dde) (w 0x34c41c84e4d823a 0x204a698c92706ce 0x35fc7cb4ec1828a 0x10d27d3c1451ece))) (q (q (w 0x3f2e1db835f05aa 0x283a7e6c5d11d81 0x276c0a28181040e 0x3f343c04fcf8b66) (w 0x16cc4ed8fcf1fa3 0x81c1f38a309f9f 0x16cc7df89db1e02 0x3f3c50285c111b2)) (q (w 0x249e4938d31028a 0x3c1a518cf011f7d 0x17044664d319e36 0x3c6e5108dee9e0f) (w 0x19e47c14fcf8f02 0x227c37788b69f07 0x276a493c9271fa7 0xcb41534fd58dde)))) (q (q (q (w 0x5c00c84469faf 0x3e227ecc46708c6 0x17044624f898506 0x42c3778a0e9fb7) (w 0x25427efc9271fbb 0x19e47c44fe18426 0x1b42398a189f13 0x3e24410883a88e7)) (q (w 0x2144413883a9f13 0x18ec7c48fa11077 0x16cc4a48953127a 0x1aa7c4cfdf127e) (w 0x50c239406b8286 0x3aae4108eaa9fc7 0x18ec21487d51675 0x3f962e088c28fab))) (q (q (w 0x209c2d989490faa 0x3e241c18fa110a2 0x18ec7ef8953127a 0x3e260a28dee8fab) (w 0x3ed2138c2710ef1 0xdb43ec88191f12 0x211a7f3c3f3028a 0x3f9c49f4fe99a4a)) (q (w 0x249e3ea89271fba 0x288421481451d4d 0x102c7d088471f6a 0x1f544938fdf12a6) (w 0x1744584440b8c76 0x249e2a784488fab 0x36f2584c5c1118d 0x1e040c24ea7841e))))) (q (q (q (q (w 0x10c41f68c549f43 0x5145a54fdd886a 0x3f9e2e088dc9697 0x394a7f5c5ff15ad) (w 0x17dc2ff8fed8b7a 0x102c4ab86fb177e 0x197c4a4440b9fbe 0x3f7c20588e30b66)) (q (w 0x3fb62d58fec8817 0x3d027e9c40b1fa5 0x3d061f985d1144a 0x177c1fc81f51cd5) (w 0x3fc606380de9fdf 0x3ed67da85b31fa9 0x283a782cf051f7d 0xc143584ff38772))) (q (q (w 0x2f6c7ac8fbe860b 0x19ec78b83cb1a1a 0x369e6d38a309eb3 0x117433d89731971) (w 0x17fc7df49738d2a 0x3fde13987629feb 0x9cc7fccc010301 0xc140544ffb828a)) (q (w 0x15b44f384770496 0x1f6441788191b4e 0x24dc139836f0fae 0x27c438a8149071e) (w 0x3efa125c8fb0ba6 0xc1620a8ff51b3a 0x92e1c2896d0496 0x11de09f8a371d29)))) (q (q (q (w 0x367670b840f0229 0x93a23bc5d308ed 0xd7c0dd86f5004e 0x100c15f8399073a) (w 0x36441b782ff08ee 0x1e043c88aa3144a 0x5147fd81810f06 0x42c1038d9d12da)) (q (w 0x1f143ef824b116e 0x2364437886d0f3e 0x1c2421485c10e8e 0x9e69889f10e2a) (w 0x1ae43978ed50da5 0x3afc34a867d1f7e 0x3b8c47d8f910b7a 0x2242125c027130a))) (q (q (w 0xb8c19686d70a6a 0x1a743f18a83085a 0x106c72b82d1144a 0x1ae439783e70846) (w 0x83412589371f7e 0x3b8c47d8ebf1fe6 0x16f4013898513e2 0x142436b4027941e)) (q (w 0x93e2d58ea08497 0x2b5a15fc5bd1e1e 0xb8c7df86b90496 0x92e70b841f0d3a) (w 0x158c013896d057e 0xf9c51e40278c0e 0x3afc47d85c710f2 0xafe2de86fb177e))))))) (q (q (q (q (q (q (w 0x21e415f824b12d9 0x1ae43694027804e 0xafe34a867d1f82 0x3e7a17fc5ab1b05) (w 0x306a1cec4151b4a 0x1bec5da84038b56 0x359430744778b7a 0x265c301479f8e22)) (q (w 0x180e39785ab0e22 0x9a3e2c50f0925 0x37cc6c840278dde 0x3d644f347df8292) (w 0x288c436c6f5137a 0x37e449b486f926e 0xffc3ef88b7071e 0x27c450285d111f6))) (q (q (w 0x42c56e47df804e 0x7b251ec145040e 0x1af406a86d70a12 0x21bc0998fbf0e22) (w 0x28f445b821f071e 0x2f6c46c84111a1a 0x17441ed83d90796 0x28f446c486f940a)) (q (w 0x35f256ec5d10436 0x17046c988d90f02 0x51456e843f07ce 0x2b761c78349116e) (w 0xd9c6b2c35d0721 0x36467968f909afb 0x279c7ac8a0d1379 0x395c3ec86f51032)))) (q (q (q (w 0x87c6c8843f07ce 0x21bc56e89371afa 0x9c50285d10fbe 0x2e1c43647df93e2) (w 0x4fc6cf87811442 0x170446c8385116e 0x21be4f88a0511f6 0x1fc0c38e810f01)) (q (w 0x22dc43682070216 0xe0c49b83db11b2 0x149c4364add870a 0x383c3c5882b0c1e) (w 0x2364103810b126e 0xe0c59988910b82 0x10341c288b715ba 0x27c43ef896d10de))) (q (q (w 0x1f7e0138a050ba2 0x25b2436c38512d9 0xe3c1c188b7147a 0x1a543388d3c90df) (w 0x2b761ae8c40947b 0x236456e85d110dd 0x9c50287df0b82 0x19743318f2a8fbf)) (q (w 0x2b760a48ff690df 0x26123efc6ef0fbd 0x26225c3ca050e7a 0x2e1e5c387450e72) (w 0x7b2013c0270fbe 0x3347dd81e5157e 0xb4435d86028fbf 0xf641e584091a1a))))) (q (q (q (q (w 0x31063768964957f 0x1a742d584091d41 0x158c3038abf1506 0x35f637689e0957f) (w 0x174c6c8c6ed11e5 0x1bb45118f2a9b3b 0xe2449d4d9f8292 0x3c2a6cfc3d51b3e)) (q (w 0x3cb458686d31c2a 0x27ac34a861f0ce2 0xf546cf89f50dda 0x23fc6e08d9f92ae) (w 0x158c55f89571aaa 0x25da6d3c739004e 0x1b44491867b1446 0x158c3018ddd066a))) (q (q (w 0x1a5435d88e70292 0x180e2de85ab188a 0x19ec5108d6712ed 0xc3c3cf86d31042) (w 0x1bb44be86950c06 0x231c0fb85d30c0e 0x1aec47381490b82 0x25f2301c93f15be)) (q (w 0x25fc7b98df38dda 0x180e49f8adf0c06 0x195a70bcbb51be5 0x180c70b4ad595aa) (w 0x107c12746038df6 0x2e1c668860312b2 0x181c2b18da7127e 0x361a127c745004e)))) (q (q (q (w 0xf2c72982d10bee 0x10546d283d507b2 0x369c37684769b4f 0x11de20a85bd1b4a) (w 0x2c5a6d3c145162d 0x129c0a288050f16 0xe2c293807d1176 0x18da70bcb33112a)) (q (w 0x395e1308d379a6e 0x3b5c49d8e170822 0x2ed423886dd0dc2 0x1bb44f58f2b0d2a) (w 0x21be4ab83d510de 0x1b4c2d585bd1e21 0x27ac34a86711e5a 0xf5443789f50dda))) (q (q (w 0x3794437c47712ae 0x93c39c802708ee 0x106e20d8da49c2f 0x361c2d58c43188a) (w 0x1bec2de8e959d46 0x93c70b893f170e 0x30ea127c0270e8a 0x385e68783d51e02)) (q (w 0x12c061877318a9 0x76c2b6819d0a06 0x1e6440c832d03ae 0x2f9c3f187d9085a) (w 0xfc40a4827315ba 0x30e512890a8097 0x27c443c830f0f3d 0x2b7c17b86bb0096)))))) (q (q (q (q (q (w 0x7dc2e989f7075e 0x30c41085c111b2 0x33ec4b68985126e 0xef4090450391f6) (w 0x674184804b0d62 0x1e6405481d703b6 0x2f9c3eb87d9105e 0x12e1f8814904e6)) (q (w 0xd4c32c83150849 0x2c0465d41218dca 0x149c44880e10d9a 0x3c7b58033137a) (w 0x14741b282eb04d2 0x2a4c7d388b6833b 0x143c090819d0202 0x27c443c8bbf0a2e))) (q (q (w 0x1ae44f3860f0096 0x2a0c5da84d309ee 0x1e0441085031876 0x27dc30389370186) (w 0x236447d81f70ba6 0x16f437d87150b82 0x254c67d896d19a2 0x359c4de404b930a)) (q (w 0x3af4410852d1442 0x7dc2e98fbf0f3e 0xf3c74885c111b2 0x224403d89bc8243) (w 0x25b40a48120833b 0x23ec02586bb19f6 0x2662090c95315be 0x3a4409089f10e22)))) (q (q (q (w 0x4860258953079e 0x1ac20ebc29514c5 0x35a413b891d107e 0x26f42388a7308e6) (w 0xbae4d2865b0d02 0x1b6474883530565 0x183c080851d05d6 0x364c3c088211dd6)) (q (w 0x7dc2e981d7116e 0x52438a85c111b2 0x13dc67d896d07e2 0x279c4a98c3b0d72) (w 0x2b520ebc6fb176a 0x2efc33c850f0a12 0x30ec35c81d713e2 0x385c4c2804b0242))) (q (q (w 0x93c013895311f6 0x37e460a41218df6 0x3c120ebc93711f6 0x1fc1a689bd1e62) (w 0x1e0458b81851122 0x23640fb83ff1b26 0x27c460a813f0b82 0x24dc1c588b703ae)) (q (w 0x2e1c502838911f6 0x9c12789530242 0x3efc20d82d08243 0x16f46688ebf1b0e) (w 0x9c127895303af 0xd3477742b38242 0x61444880670446 0x26f43c08c53162e))))) (q (q (q (q (w 0x5141398a230ec6 0x20ac30742eb89a6 0x14d444281850f16 0xc260a2851d0a5a) (w 0x3cc42088b331475 0x81c36b86d90d3a 0x11ac79f876288e7 0x1c4c50c87810d9a)) (q (w 0x224437f8079162e 0xc24239834d1a1a 0x51417589f10d6a 0x22dc103837d12da) (w 0x3efc2e889370716 0x2e1c502838907aa 0x170446c81210566 0x9e013824f12a6))) (q (q (w 0x4561ec84090229 0x142434e82e30dad 0x3b46db412195ae 0xb14163842481db) (w 0xace35c8fea849f 0x61a175cecd030d 0x2c8c25343098f9a 0x11ce1f38d9287b3)) (q (w 0x2522281c5bd1891 0x1bbc4ab469d9faa 0x1dce28a86d68d9b 0xf2c5ed8d0d1d75) (w 0x1e660138fb48797 0x48635c8121193d 0x386a3cfc5e3177d 0x9cc5e047cd80fe)))) (q (q (q (w 0x22242088b329333 0x28ee0f9820311e2 0xf62531c0271c05 0x19c428e89d508e2) (w 0x258c36986d7028a 0x28ec168837d0d7a 0x22b403f8d3704c2 0x1bf42de8e2f0716)) (q (w 0x2c3433786dd0dc2 0xf547928bb51e5a 0x1a5431185c111a2 0x29ce2ff8d869477) (w 0xcb436b85351111 0x1f8c2168ad58646 0x7d41f88be7144a 0x258c1398a7311e2))) (q (q (w 0x1aec7b9812113aa 0x16ac1d78adf1c5e 0x1cec4ef85bd1506 0x298c34a8a3b12f6) (w 0x9c4ed892d11a2 0x24ba3ccc7990b82 0x16cc3cc4b238dda 0x305620a8da48f33)) (q (w 0x16ac61dc5bd1c5d 0x3a4444182d099f7 0x1a5436e86ff165a 0x220c5ed4b2d8cfa) (w 0xe7c74848838692 0x1ae436886d31bba 0x220c4bd873b13be 0x19f467d8b2d176a)))))))) (q (q (q (q (q (q (q (w 0x9c4ed8a630d2a 0x80c6de40278f32 0x298e37688ae8f33 0x9a596cb390309) (w 0x9cc3ae40278b66 0x9cc238875c9a1b 0x36de07881309ad3 0x1fc6c987811c35)) (q (w 0x385e2358d749bf3 0x3baa748c0170895 0x1872750c3f11e9a 0x385a751c5310bde) (w 0x9ac3c086571442 0x385e0a28609030a 0x35a2556c5df1559 0x11dc55f4d698cce))) (q (q (w 0x3afe3778e0308ef 0x3b366d28a731e5d 0x3b0a75fcebf1be5 0x3d2276ac72f1b0e) (w 0x106c29b4ee38bfe 0x3b8c6c385ab1886 0x106e2de86fb129a 0x23cc7a98da50805)) (q (w 0x3e0437c88470186 0x9c37689b51296 0x3bf476a44038b7a 0x361e66886fb193e) (w 0x257c1ab84191de5 0x12ac6218adf1e4e 0x361c35486bb0d72 0x3c0460d4d878df6)))) (q (q (q (w 0x252c668841f0b56 0x3afc20186ed12ca 0x3152201c5bd0dde 0x367c47f4ebf8f7e) (w 0x21be2b1886f1aaa 0x1fc0a282070309 0x3b5619d802e9b3f 0x81c4584ee3858a)) (q (w 0x7dc44b4eeb91aa 0x38ca779c611096e 0xc942194e339f92 0x38ce71983ef1dfb) (w 0x357a782c07d1fad 0x367c4574d5f87da 0x1be4429878b0716 0x34747c0892f004e))) (q (q (w 0x34764a585c111a6 0x34744be820d0ef5 0x3e042e085d111a6 0x1bb44e989b513d6) (w 0x100e01384030dde 0x248c49d839d157d 0x1bec74a8602873b 0x180e1ae84770b7a)) (q (w 0x11da55fc0cf005d 0x34764be89eb0dde 0x29261ff81491491 0x3e826cfc5d10edd) (w 0x1be45828fcd0536 0xe2c45781451b3e 0x31442e8892f004e 0x81c1c588ae8537))))) (q (q (q (q (w 0x252c2e088d30536 0x1bb44be8d1d0dde 0x29cc761429b9be2 0x3e7c628c6fb1b4a) (w 0x347649d891f11c2 0x232274ac5911ec9 0x140423e48c98402 0xdac57186410606)) (q (w 0x37bc1f9814b0e4a 0x834656447d8ba2 0x32b60618dac8a03 0x327c4798eb712c9) (w 0x16ac60d86b918a2 0x16f4377894b19a2 0x327e14d86ed004e 0x28945108a4108f9))) (q (q (w 0x13c3f9847a9b5b 0x28bc55783070d5e 0x1be43328a5f14ce 0x209427b8a411096) (w 0x16f43088c1b1042 0x327c4f585d10b56 0x9c376892f0a02 0xa6e14d84030932)) (q (w 0xc1e48e8f991341 0x37c2201c3f71df9 0x3cb478a429b8536 0x247c32d83d514be) (w 0x209442586ef0df2 0x356223dc6950c22 0x11ec103889d0716 0x1704460839d0ba2)))) (q (q (q (w 0xe7614d80271246 0x1bbc49f847712ad 0x3114090895888f7 0xd7423b86031506) (w 0x26244378dc08a03 0x11ec34a835d0a02 0xba23dc5ab0b7a 0x394a017c0e305de)) (q (w 0x1b5a280c3d50796 0x140438f86a91e5a 0x14062de85ab0d2a 0x1b743708e5705a1) (w 0x3b8c56f8bb5161a 0x7dc44088e7019e 0x24fc4638c450416 0x7c428e86ef0a02))) (q (q (w 0x16ac2de86110c1a 0x214452088270b82 0x1a5401386f9108e 0x253223dc47b0ba2) (w 0x140634a83d51a7a 0x267c79386b50da5 0x1bbc2808f171e5a 0x19bc17485ab0b7a)) (q (w 0xe7423d865b0cca 0x1b5a174c29b0d2a 0x214419188271136 0x20821cec6f9197a) (w 0x48446489210186 0x9c49d8d1d1f3e 0xc8c1f3899688f7 0x25343328cbd12a2)))))) (q (q (q (q (q (w 0x255c7298a3d0d72 0xe72280c3af0d2a 0x1aec32d8951000e 0x642268adf0c62) (w 0x3f6462480170026 0x1e1d78695004e 0x1b5a1cec6bd15bd 0x214419188271622)) (q (w 0x3dfa357c6f9197a 0xc342838ddd0cae 0x1b4c3688adf061e 0x1c1ce86af0cb6) (w 0x16ac34a80270a02 0x1bbc23d83af0b7a 0x3f0462888bc800f 0x80410688dd1186))) (q (q (w 0x19ec4e0439d8b82 0x147454c86d10a46 0x209c6cb86170b92 0x1abc42883bd0766) (w 0x11ee4d689ff0df2 0x3dfc79984ef1381 0x1af423d865b0cde 0x13dc13082d105ee)) (q (w 0x237462489571a6e 0x2a0c36e86e11276 0xe740038bb5161a 0x16ac2e08695004e) (w 0x1c7a003c6ef0b7a 0x212c37c865b1e2a 0x208441283231482 0x11ee2e88d970592)))) (q (q (q (w 0x35429a833b005d 0x3f0445e8cdb15be 0x80410682151186 0x1c241d7847b03e2) (w 0x11ee2de85c1004e 0x11ac22e8651133d 0x1be432d8a2f0c62 0x297c41286a91096)) (q (w 0xb42280c5d11b2e 0x14d406782611dc6 0x3f0445e8cdb1a6e 0x80410682151186) (w 0x1b74370850103e2 0x1c23d8bb5161a 0xba42e085bd0dde 0xa6c34a80270e12))) (q (q (w 0xa6c51d869c800f 0x23c2174c007125a 0xebc0138c51195a 0x23447de812112c6) (w 0x1a5454185c119f6 0x1c174897b0536 0x140619d82d088f7 0x19bc368852d1365)) (q (w 0x14d4771469d8cb6 0x10d40f882091112 0x1a7437c88530fda 0x2b547f788f101aa) (w 0x23447de8adf0d7a 0xebc2e085bd19f6 0x24b414d8695004e 0x11ec4ef82e912f6))))) (q (q (q (q (w 0x1ad434e46af800e 0xdea34ec92d1efa 0xf9c1f9896319c2 0x222429a8ed48fe7) (w 0x1fcc21981f10412 0xa84478826b01aa 0x1edc5208ad51702 0x214c42386bd0fda)) (q (w 0x99413086f905a2 0x1bbc4a48d370486 0x16f467d88d10d3a 0x2c3436e86e10b82) (w 0x11ec4ef86af176a 0x1c49682e912f6 0x1e013829b0d2a 0xa6e30881f711c1))) (q (q (w 0xba644b820b10e5 0x363a23dc68b1d8d 0x4c7ec8019089a 0x1a2e2de85ab002e) (w 0x131234ec0cf03d5 0x6ea357c591013a 0x1e2c0848187003e 0x1cc3ab401f8f2a)) (q (w 0x1fce0398bfe8377 0x27fa039c0730219 0x334771410d9932 0xef41948434904b) (w 0x226e2e88e809097 0x1aba4cbcea90e3d 0x1d243f846af88ba 0x28ee1218d5c9343)))) (q (q (q (w 0x251251ec5c91b2d 0x15947b84a678dde 0xcec3ef456588d6 0x2d261358b489703) (w 0x21ba5ffc607000d 0xe2c5f6447788ee 0x3266200872490df 0x3f9a64fc0270ef5)) (q (w 0x24fa656c989041a 0x21bc656839d0c06 0x1eaa1cec6ef193e 0x52c1818a0d1c7e) (w 0xfcc6928a110e4a 0x28845ff82951be6 0x21bc37c88471482 0x29da0a5c027073a))) (q (q (w 0x2dd426280cf08b2 0x231c10588810a8e 0x29e405086810b82 0x52c6d688e712ee) (w 0xe745248c9f03e2 0x9c37c884717fe 0x9c308414b90de 0x1eae14a8a7a873b)) (q (w 0x1eac10683871fb5 0x52e5ff814b193e 0x3ea4437c38f17fd 0x834524cbff071a) (w 0x1ae46e24a77993e 0x3f0466d88dd0a6a 0x29ee33e87090b82 0xfcc3778dbb1329))))))) (q (q (q (q (q (q (w 0xe34524821514f6 0x211c5108bff0cfa 0x12640a580270df2 0x2a7a4cacc9f14ee) (w 0x26545ff86ef052a 0x292674d8970932b 0x25dc53c845d1501 0x29ee33e86951baa)) (q (w 0x1644050867f0989 0xd2c15f4a8188ba 0x11f47f385c119b6 0x1c244378b09042a) (w 0x265453b839d17fe 0x290442888270296 0x214c3ed88471442 0x2a0215fc0270df2))) (q (q (w 0x170430688cd0a3a 0x16ac2978ea488fb 0x233443a8a810a76 0x1eac106847c8a5f) (w 0x52c4ca82bf193e 0x9c37c8851104e 0xe3c49f414b97fe 0x12ac4f642bf871a)) (q (w 0xc0c644447d8d0e 0x11f42558bc10f76 0xc0c1c6894a8607 0x2efc30b85230836) (w 0x5dc45280270df6 0x106e1c689568607 0x171c5ff8d9d0606 0x52c2e485cf0ba2)))) (q (q (q (w 0x21444138847105a 0xc0e37780270df2 0xebc30b8d2f1979 0x11f634a86fb176a) (w 0x129c250802308ad 0x14ee6a186f88957 0xafc4ab847d88fa 0xc0c377867d071a)) (q (w 0x52c2e88bff004e 0x11f633e847c8607 0x834306c5c111a9 0x51c3a647ab92fe) (w 0x1eaa040c0810ed2 0x2020a3c6fb177e 0x11e425084a70046 0x200c0a388a508e2))) (q (q (w 0x1be442388511442 0x1bbc1c782bf042a 0x5dc5ff8295004e 0x52c181860b0b8e) (w 0x8c1c78cac8047 0xc0c0a585d117fe 0x8c3778a9e8047 0x238a011cbff052a)) (q (w 0x305c4a24081871a 0xe3475c8e52828f 0x2040a385ab0d02 0x174c2e38bff0b7a) (w 0x8e37780230296 0x2ffc01186ef0835 0x3962011c14b0ba2 0x1a0463d8eb90b56))))) (q (q (q (q (w 0x81c66440818b7a 0x5146bd41479132 0x185424e856c8297 0x26041c4894e857f) (w 0x23e472082be8607 0x39042928616857f 0x1da415f80850c22 0x840818b130e9a)) (q (w 0x2c241c48fe4810b 0x6144e58303010a 0x1414a80270302 0x21d2181c14506ce) (w 0x10542e0843f068e 0x84423d81471612 0xc0c0f8820703fa 0x1f6c3c58a21104e))) (q (q (w 0x1be4429884710a2 0x9c38486ef1d3a 0x51e38a802317fe 0x227c2de8c5105fd) (w 0x1be442380c31132 0x1bbc0138023028e 0x11f437689e28607 0x28845ff8295010a)) (q (w 0x6144288827108e 0x9c37c88530f16 0x33246d28fc28837 0x106c3bc8c1907ce) (w 0x272c01080c3000a 0x35fc0c288470fb6 0x51437c88530f16 0x51c1b386ef0606)))) (q (q (q (w 0x8347d64303804e 0x8c0a383030426 0x1bbc1c4889e828f 0xc0e01188a317fe) (w 0x17444ff80851fcd 0x6040c289cb0ad2 0x1f6c3c58a21104e 0x1be4429884710a2)) (q (w 0xa540138303028a 0x51c1b3800517fe 0xccc5ed87168837 0x7c434085c105d2) (w 0x1be476088468c17 0x1eae01383030ed3 0x81c3d585d11fcd 0xc0e0a3841b0606))) (q (q (w 0x159c3208f831161 0x17441f98a110e4a 0x28840a38bff1176 0xc0c37c88471482) (w 0x3f1220dc0270046 0x6144ff89cb010a 0x84c0a28d7f1f12 0x1e2c51088270836)) (q (w 0x214c42388510fb6 0x140a383030df2 0xa54303802706ce 0x117425f408597fe) (w 0xdfc5ff41478cfe 0x1bbc44f80851142 0x1bbc4a640238046 0x106e0098e908607)))))) (q (q (q (q (q (w 0x391a2b3cd9f0df1 0x17442e380850dde 0x2562392cc9f0ba6 0x1eee1bf87ab8712) (w 0x25c24a5c813108d 0x361c4b2499586fe 0x171c2de847d0102 0x1eec37c8847105a)) (q (w 0x23940138bff0e4a 0x2b0a040c0850ba6 0x20464f447d8cfe 0x26545ff872506fe) (w 0x2145ff8c9f0ba2 0x4fc73c40818e4a 0x1be44238a210ad2 0x259c3928023004e))) (q (q (w 0x25c23ddc081010a 0x9c04287bb0ace 0x174c73c89708acf 0x2144b385670ba2) (w 0x2ffc1bf80810e4a 0x2147ed40818e4a 0x2160118081040e 0x84c5ff83831611)) (q (w 0x2140118081040e 0x220c29c82fe8047 0x22a478f86951baa 0x197431d886f1f16) (w 0x2ffc01186630cb6 0x2162d580168103 0x4942968539101e 0x25dc4b98a7b1206)))) (q (q (q (w 0x2044518a7912fa 0x8c331865d17fe 0x9c7e988b08103 0x2067d4808110de) (w 0x220c29c85ab1ca5 0x29444a28f171baa 0x197432d87091f0a 0x102c5ff86ef0cc6)) (q (w 0x2040118177004e 0x5dc013840b0606 0x10d2040cfa90102 0x2ed41d786171a5e) (w 0x214c3f686fb0d2a 0x2a0217fc851104e 0x3e144a285ab1e6a 0x198c31d8bff0dde))) (q (q (w 0x159e7d985bd0046 0x159c5ff82a90605 0x36b47558a808553 0x3e144ab89450ba2) (w 0x2ffc01386ef127a 0x8c331863b0102 0x2b8a2b3c2a91f66 0x219c30a88150936)) (q (w 0x3eac7a08a871042 0x24f44ab894d0ba2 0x8c32d80270dde 0xaa62b382a90102) (w 0x291c72983e31e01 0x2ed422e85c10b56 0x16f43778f85128a 0x2042148bff0df6))))) (q (q (q (q (w 0xaa40bb80270816 0x255a1f1c0230cc6 0xf8c377893d055a 0x102c18182a90102) (w 0x20601382a902ee 0xaa65ff86030f55 0x33ba1f1c29514ad 0xe3412d88a908ba)) (q (w 0x159e1c688ae8937 0x198c32e8bff0936 0xe244be449b8046 0x11741c489768c07) (w 0x2ffc301825b1cfa 0x8c331865d0e4b 0xc8c1f88f748f77 0x306c628864d11e6))) (q (q (w 0x196c0138f8d0b56 0x2b5a433c5bd0046 0x1a2c75e86b90a12 0x1a2e37d825b176a) (w 0x2ffc345886712c9 0x126c011865d0c76 0x1d6c4f548678f76 0x27023adc1450cba)) (q (w 0x96c73e845d055a 0x8c3318bff0eb6 0x204433849b0f76 0x96c22e8e7c8eb7) (w 0x198c3ad8e2112be 0x2040118bff0c76 0x2041f18bfe8eb7 0x21be1c4897e90cf)))) (q (q (q (w 0x1854376849f0e49 0x3f343c08821030a 0x51401180270ba2 0x1c9423b89888e4b) (w 0xaa443387ab06ba 0x211a154c08117fe 0x20846cb40c38186 0x1c961c688b088ef)) (q (w 0x2ffc2b3c6ed0acd 0x2045ff87251da6 0x1a2c6be47ab8eb6 0x17447bb486797fe) (w 0x9c43389f51107 0x364c23b4867828a 0x21e45df83e70b8e 0x51444144778df6))) (q (q (w 0x1bb476989ea90f3 0x9c433847710f2 0x3b4c4b2447797fe 0x1eac23b89670dda) (w 0x2045ff875b0552 0xaa67c380228103 0x11de011866314cd 0x16f42d5852d1889)) (q (w 0x7fa3adca81071e 0x182c6ea85c10a8e 0xc0c23b875b1146 0xaa434a80230cb6) (w 0x1704775447797fe 0x17042a388748c17 0x151c26c475b9baa 0x1d6c47388810696))))))))) (q (q (q (q (q (q (q (q (w 0x182c3318f0708ba 0x5dc10381fd0422 0x158c154869508ee 0x7c4011865b17fe) (w 0xaa43dd886e8553 0x3ea2154c08117fe 0x2ffc1f18fd3071e 0x180a1f1c2a9004e)) (q (w 0x5dc2058ed30dda 0x2ffc01382a907c6 0x130c02e8d4c8553 0x1644050854716ea) (w 0x196c7c68f8b1116 0x2ffc2e0852e87c7 0x83418186631f66 0x7c4109821507c6))) (q (q (w 0x158c5ff80230102 0x126c39243038552 0xaa41098bff0606 0x1bbc7f243038102) (w 0xf8e04082a9041a 0x159a205c66911a5 0x84c18183e31da6 0x2060408bff0552)) (q (w 0x141c24b85bd002d 0x28454085ab0982 0x25da050c45d0b22 0x18c2154c97f0cc6) (w 0x3f640098017089a 0x16ac275850b0032 0x1a541a48dd50da6 0xdfc1c18fa88607)))) (q (q (q (w 0x3f4a1f1c08117fe 0xdfc5f64477870e 0x270224dc08117fe 0x251226cc9f50cc6) (w 0x22a2297c94d0cc6 0x14ba2b3c8b10cc6 0x1132301c0230dde 0x16ac0908019002e)) (q (w 0x182e34a8a830b7a 0x3e6c37282ab06f5 0x227c56488e31d32 0x18c430586cd0dde) (w 0x28476d8a4719de 0x196c2b1860308ba 0x1a541f180810046 0x2ffc1bf8bff0936))) (q (q (w 0x9c23b40238102 0xdfc5ff80810046 0x1a011cbff0102 0x8c6f840818b66) (w 0x11c458d40a18b66 0xf8e0118fbc8557 0x248a23bc6ed1369 0x1d5c3fb449b9e12)) (q (w 0x1fcc0c284570c07 0x24747e44725840a 0x131402c84ba8eaf 0x1eae54b88ba8eb7) (w 0x210a3ddc16906f5 0x24543904867825e 0x1f6c0a283f31ce6 0x21be4238a4110a6))))) (q (q (q (q (w 0x21d629685390025 0x192243cc02b0949 0xda64168d6b06d2 0x1bbc456838d1291) (w 0x220e2d980230102 0xd246ea8df519f5 0x8c4bd867d0d2a 0x1bbc34589489117)) (q (w 0xdfc4b1468b8046 0x252434589df10de 0x9c44586f90dde 0x96c7de468b8046) (w 0x198c4d9845d1cfa 0x1be2345c0230d16 0x16cc345486f9ce6 0x20604080a11106))) (q (q (w 0x20401185b313a9 0x4fc0f981848047 0x1a2e1f98d928103 0x220e48e8b4d0ea9) (w 0x1eea445c6ed1011 0x3b4c1f149158516 0x1e01180a1000e 0x8e13284670c6d)) (q (w 0x3e4c003c5b3000d 0xcbc3a987c68143 0x26563fe84a487c7 0xd7400381d70095) (w 0x370c1c0896c8097 0xe2c4c2804b140a 0x24dc23889db116e 0x29f20ebc0070142)))) (q (q (q (w 0x3434103896d1df2 0x279c49b88d90cc2 0x11c4003802713b6 0x28ba0ebc1d70b82) (w 0x33c2330c21308e2 0x1c4f84a578a3e 0xfb454c41d783ae 0x75c00389bc94cf)) (q (w 0x29de14389a683af 0x28e20ebc5b303ad 0x25b403f8207028a 0x17441c5837d116e) (w 0x236449b8d31140a 0x32ca53cc0070b82 0x170446c820d004e 0x61253dc5d1000e))) (q (q (w 0x27f45794a819f9e 0x100c18382471f92 0x20ac3f6878b0f6e 0x1fc54081430c22) (w 0x29ec4b68381116e 0x12c1068a050ba2 0x26940138a79130a 0x24dc4f3866d13ee)) (q (w 0x28400385c111b2 0x276c00389bd03ae 0xb42025c5b3000e 0x1c0c634865115f2) (w 0x353c39586dd0e02 0x27ea050c40f0d66 0x1bbc4a741d78dd6 0x75e0eb89f6848f)))))) (q (q (q (q (q (w 0x182c2fc85f30025 0xd4460f85bd186a 0x1bb44a789e30a96 0x75c4b489f70dde) (w 0x15da183c9c913fe 0x91a305c54b0b02 0x29e64fb89690702 0x10340f68faf1665)) (q (w 0x27ec2d989d694f7 0x27dc39987391503 0x2a7e35a8bdc952f 0x1fea0ebc5b303ad) (w 0x27b2564c16702de 0x19bc33189331da6 0x2b2466e857a9613 0x347c2de85830b56))) (q (q (w 0x28ec4f64ac98a96 0x11ac13586430546 0x5b403f857f06f6 0xdfc34a88f71266) (w 0x1c842e385d907ce 0x1edc4168a41021a 0x2c2437c8853108e 0x278c2a58ac91372)) (q (w 0x27dc37586ed13f6 0xd4438a89c90d0e 0x91c4598a9713ae 0x25a41838a7903ae) (w 0x139c056410d93ee 0x27a445389be815b 0xd1416841d793ba 0xc1e10a8614848f)))) (q (q (q (w 0xb361f881fb0599 0x194c32880630519 0x23de003897889cf 0x6144b4cd13094d) (w 0x214c428878b1006 0x28ee0138fd293af 0x262447f8a0912e1 0x83c0fd88769413)) (q (w 0x29e6031837a90ef 0x304a54bc5110dad 0x7e22c3c5e70b0e 0x19ac4e241f980f2) (w 0x1962564c92b139a 0x5c24a4b1b8dc6 0x179c0d74b4d8a0e 0x2dd60078170835f))) (q (q (w 0x2f0601387351405 0x2ffe35f848b0ca1 0x304e0b78167088d 0x860c280210301) (w 0xca41df8743085d 0x1cdc6d4442f8426 0xd140734c1787e6 0x18c7054c1b8a8e)) (q (w 0xe841f24c1f98fe 0x191a63dc1cb18a3 0x24340c280470092 0xd640b380fe808f) (w 0xbe41b540498aa6 0x20f4769880681ff 0x2154331866f103a 0xd6637786f90dd6))))) (q (q (q (q (w 0x2b4a486c3b91c51 0x176c5064c898a4e 0x42c1578f66993f 0x17e42f98e52855f) (w 0x32ce0038946995b 0x3572664c6f51011 0x8044a84cdb8d2a 0x344e1f9872099e3)) (q (w 0x58471e8d530af5 0x128268ec5850a96 0x8fa237c4f908de 0x8fe0f685130a32) (w 0x269a105c20b1a8d 0x125430545198dde 0x34be28384949a4b 0x1c8269eccff13f9))) (q (q (w 0x323437c4d4387f6 0x351e2f48bae991b 0x349626985e11a49 0x1ba26a6c16d1629) (w 0x1a340c34d5386a2 0x1bac45c4d59830a 0x2c5a6bdc0071ad7 0x4942b04d7d827a)) (q (w 0x554341844c9b0f 0x1b8c2c285791b62 0x15bc59285608d07 0x2dee10a8b7a964b) (w 0x240254fc48b153d 0xb8616282e105da 0x37a480c45d1325 0x3726c7c0cf0a6a)))) (q (q (q (w 0x8b4286c0e70a1a 0x24064808cb89b3b 0x2dea6cfc5f50ef9 0x13125b8c52716e2) (w 0x16cc4ef4dad90ea 0x173c28f8b5e9b77 0x9e460081849b83 0x5ac40f4dc380da)) (q (w 0x161c6244dc582ca 0x37562a585b10b4a 0x37d637585b3140d 0x1b32710c6eb140d) (w 0x390649d8e3f84b6 0x3122723c9c10cde 0x281c2d585bd01fa 0x1be472386eb1caf))) (q (q (w 0x33040c04e59940a 0x1eaa0a6c207029a 0x1eae5f98a050dde 0x237440f84870299) (w 0x1bbc4ab812d023e 0x209c3d58dd513be 0x396442988510f16 0x40422e8583140a)) (q (w 0x395a3d5cbf3007a 0x37544ef87ab0e7e 0xd8c36647ab940a 0x16c45a64cc1940a) (w 0x28126eac61d0b4a 0xe2c3664df59bea 0x10cc5788a989caf 0xfc41d983bd0b9a))))))) (q (q (q (q (q (q (w 0x27d426c88ff11ba 0x87411489711412 0x171c44a8e3d1a0e 0x184427d85270a46) (w 0x1fb441688270c2e 0x3964429884710a2 0x26b44ff819703e2 0x16142b0803f1896)) (q (w 0x2e1c4c489c10a96 0x28143d58cc11cae 0x266a27dcdf513be 0x1b542be85150b32) (w 0x1294191851d08d6 0x1edc40182a70952 0x24ec72c885310a2 0x113c592856f0486))) (q (q (w 0x158401f8c4b0c5e 0x2e1c4e0854b0b0a 0x28143d58cc11cae 0x13ec0338df513be) (w 0x3f62254c4fb056e 0x341c2bd85990a1e 0x312c25484d909f7 0x28142c28561007e)) (q (w 0x12a666087ab0a96 0x1b4227dc54b09f5 0x1eac59285090a2a 0x152c66085610c5e) (w 0x28124cdc54b0aee 0x24244cd49ff8dd6 0x27fc50385ab1fb2 0x152c2b08b250c5e)))) (q (q (q (w 0x15f2484c7ab1982 0x11424cdc5110a2a 0x3a4589445180fe 0x12924ffc06d00ea) (w 0x398c46e4a099a22 0xebc1ea83db12ae 0x33062ac890887b7 0x341e50286951c41)) (q (w 0x3446036804d0309 0x15fc36a831d1555 0x184430b85c70a3a 0x2e1c72c8851104e) (w 0xc8c4b8837b080a 0xa8c743826b04e6 0x1fc372854b0486 0x39244fa8e3f1276))) (q (q (w 0x33047238d070c62 0x2814484858113be 0x12a445d87ab1382 0x281c1ed8bb49557) (w 0x213c72c8b870e7e 0x90c3d787b31546 0x277c50284a91176 0x2aaa1edc9090b02)) (q (w 0xdec1708e991dca 0xa8c135827312e2 0x38fc49d807f07b6 0x392436e86e513ea) (w 0x27041218d070c62 0x16044ef8cc11c8e 0x1eac25488bb1212 0x16f471042e1940a))))) (q (q (q (q (w 0x1034130870687b7 0x33c0f681e70822 0x16fc2d68c490bf6 0x23fc44a89890b82) (w 0x7f4108821311ba 0x22ec2a581f1040e 0x24242c089df0952 0x24ea312c2e10c4a)) (q (w 0x214c3db84510cfa 0x141c2bf47078cb6 0xb4435e86d70a12 0xf547968b0d1892) (w 0x255c50382610b56 0x39643778b870e7e 0x16044ef8a050a96 0x2256170862b1212))) (q (q (w 0x2aae5c386ef1bc9 0x61401580eb0d1d 0x1fc7d28a2d094a 0x19f42bf893b08d6) (w 0x185c30885230b8e 0x1edc40188271556 0x214c42887070f16 0x152c12189ad112a)) (q (w 0x22ec3d589c10c46 0x16044ef8a050952 0x1894170865b1212 0x1a3e03f89d68c4b) (w 0x19c44fa83db0c49 0x1b32170ca0505c2 0x2e1a1edcdc504ca 0x21442288e591bca)))) (q (q (q (w 0x1e1c3c486ef0f66 0x4cc121807f030a 0xf6c47f81fd0cc6 0x28143d589c105c2) (w 0x22ec484858113be 0x59c62b43db8952 0x28141ed8e408c4b 0x281c39f8e5887b7)) (q (w 0x1ba451286ff108e 0x9ac58e80f906de 0x29241428655103e 0x152c12e82570cea) (w 0x4cc2c089df140a 0x187c48482e10ae6 0x349a12bc3db13ea 0x187c33886cd9e26))) (q (q (w 0x61461986548dff 0x5b447f81fd0ce2 0x24ec337807f0dfe 0xf6c4fa861f04ae) (w 0x277c17081330ae6 0x12a445d89090b02 0x281412187ab1382 0x1fc59b8b5884af)) (q (w 0x16fc2d6801285c3 0x12a62458b8e87b7 0x95e502825718b5 0x1bfe07880f703a5) (w 0x34a20dac59d0369 0x22c25f47078a9e 0x38ca3d5c5470912 0x1a41974895923a)))))) (q (q (q (q (q (w 0x1d943aa87c90286 0x10d421882fb0f82 0xbee3378e8680d3 0x38823e4c91d18a9) (w 0x281412b89d1000e 0x137e26f845684af 0x24261e082090869 0x3f623bec5e10ef9)) (q (w 0x117c6c34a498bea 0x2c762338e769557 0x2b043ef830d185d 0x5542bd47df818e) (w 0x337423f80129583 0x14242758e52966f 0x14cc7294b598b32 0x16cc4aa453f8a7e))) (q (q (w 0x57c0aa8854971f 0x364c41084b69867 0x315e18e82d09893 0x31e42fa8b370af5) (w 0x15ee0b6854b0b7a 0x3d7263cccd70d8d 0x4c2594c5271652 0x36dc16e4cc1801e)) (q (w 0x341e1398ab299bb 0x30a2693c1f31871 0x7ec5654c2983e6 0x1b641788c569597) (w 0x2eba62bc39f0db6 0x1bac4aa4d2982da 0x24d26f2c5b31b6f 0x25743914df58bfa)))) (q (q (q (w 0x38fe0d38e5292bb 0x2c02720c5d11e51 0x2c06328865300c6 0x36da64ac46b1929) (w 0x2f6c7964e479966 0x16c47294bdb8672 0x15e42cf86e89caf 0x1ba207ac0f101ea)) (q (w 0x15842cd84fb01f2 0x3d630f854b01ea 0x3f6407cc6971c91 0x3d454f8e5309f7) (w 0x247c1428fc710aa 0x2514297866f0c3e 0x3fb46db42858cb6 0x2fb414280fd0b3f))) (q (q (w 0x396654f859e850b 0x160c5f7852f0cb6 0x4407a4285850a 0x39663388e589cc7) (w 0x37866a08de10929 0x4cc6098a651279 0x1dee0fe877a9cf3 0x12942358e790af9)) (q (w 0x214c42887db1006 0x113c14287390df2 0x28d42cf4e7980fe 0x152c2c28c331cfb) (w 0x29445b24e8788ce 0x2b1c1fc86eb1cd6 0x14244a4895711c6 0x179c65685fb0a2a))))) (q (q (q (q (w 0x5b42bf4cad8b8e 0x39ac689893c9cd7 0x144438f85d911c6 0xd2c29a86d50d52) (w 0x200c4ab8ca710fa 0x211c42882ff1482 0x252410987450df2 0x32b4227854b0b66)) (q (w 0x3a1c22e8945113e 0xa1431184630cfa 0x32b60368b1285ff 0x3a464eb8e8780ea) (w 0x1cfc4ab8ad712a9 0x16142bb4e9b8e72 0x2f745f74e9d8a96 0x361a297c65b0a5e))) (q (q (w 0x2fb45eec4670a96 0x32cc5ac857d1866 0x81c4b54bef8a0e 0x227c2c28bee9b0f) (w 0x230c4a48e9b1b0e 0x14b429785c10b66 0x2d6428e850b0a0e 0x124a297cfed1966)) (q (w 0x184a5accc7f183e 0x28cc50f46138bb2 0x14be2978db697df 0x142e285850717dd) (w 0x1c406d8025030d 0x36e2978952804b 0x394a297c6991c91 0x2152659c5f50bf6)))) (q (q (q (w 0x3340174e9b82ca 0x1852754c3370446 0x3542755c5d903fa 0xd3471c4d51812e) (w 0x3ae62fc8ad69c73 0x19c454f4ebd8d72 0x265e4cb8722953f 0x3532760c0871fe1)) (q (w 0x24c6234d4d8432 0x3b0e2b18e46988f 0x3b1e6138115199d 0x19f417f8303127d) (w 0x17646e542ff94a2 0x51a528c7390607 0x2e4a6e5c08f0906 0x3b4e2ec873907fe))) (q (q (w 0x2fb276ac5cd1531 0x16142a5856108ce 0x30ce4a98c33024a 0x30cc2c2854b1cf9) (w 0x39f6293896a9867 0x3932619cc3312a5 0x1dec4714e4d8256 0x152c39c856f1966)) (q (w 0x254c1428c33113e 0x179c72b477b8b8e 0x1dee2cc877b1292 0x247a72bc16b1d35) (w 0x25344a28e7905fe 0x396422e84671fda 0x1bac3768bed12aa 0x25244a98c33113e)))))))) (q (q (q (q (q (q (w 0x37942a585610ef6 0x16f46db42ff92a6 0x16b4729477b92a6 0x5ac2be848d17db) (w 0x393452888e31966 0x2144413877b05fe 0x30cc44f87390df2 0x33026f2c953050a)) (q (w 0x4cc5bc4cc1802a 0x227c4618207191a 0x254c39c8101050a 0x2d0461982ff1bca) (w 0x209c6f288c3040e 0x227c39c86f910a2 0x37964a982851866 0x39662f085e71ca5))) (q (q (w 0x323473cc133175d 0x254c142889f03e6 0xda74dcc330202 0x19c43e853f019e) (w 0x32340c181f10406 0x1e2c0808c33113e 0x14fe14286f910a6 0x1ec43e8225006d)) (q (w 0xde289850700ce 0x61c0f88b771b9d 0x29342898945006e 0x1e2c29f81330afa) (w 0x3a6c47186f910a6 0x254c1428c33113e 0x2e3a01bc1b70202 0x254c72980370e66)))) (q (q (q (w 0x37944a48e5905fe 0x37944a485a50ef6 0xdc2da88c2806f 0x3f8201bcde51292) (w 0x361a17fc73907e6 0x1ce4619889f050a 0xdc2c0894912a6 0x215412a80408a7f)) (q (w 0x2db419e80b51c9a 0x37a12acd4d02da 0x16b472980cf01b6 0x1ec43e821900ce) (w 0x3aac4718583128a 0xa1437c8851104e 0x254c39c8c33113e 0x230c01b85811292))) (q (q (w 0x7240f3433d8a7e 0x2bc72b8219019e 0x160c4a2807b10fa 0x2fb4619889f006e) (w 0x209c75588e3067a 0x227c14286f910a2 0x25244a987391866 0x14fc46180370b02)) (q (w 0x7244b481828393 0x1e2c2c189450a96 0x1be4428880310a6 0x1ce4619889f050a) (w 0xdc2c0894912a6 0x2bc03380de8393 0x8640998e570306 0x34fc6998246867b))))) (q (q (q (q (w 0x6942468855015e 0xcf40f3857f0346 0x30cc44f854b019e 0x1ce437c88530f16) (w 0x254c14285811292 0x14745f68219006e 0x25240e4852710fa 0xdc2c189450b02)) (q (w 0x19e46f18ef6848f 0x215424a82838506 0x6f219ec0c7019e 0x39ac19e80e10156) (w 0x2fec07480ef127a 0x19c03a834b1626 0x202c48f8133008a 0x30747d28c8d030e))) (q (q (w 0x250412388c3040e 0x30cc44f854b129e 0x209c42987950f16 0xa1439c86f910a2) (w 0x147c291851d12a6 0x25240e4852710fa 0xdc2c189450b02 0x2ac18188e28157)) (q (w 0x227c37c8851104e 0x252439c82851866 0x2ae01b89530b02 0x1be442888270605) (w 0x202a0e4c739037b 0x40c60e8185195a 0x147c62388c3040e 0x253c4a0851d0a46)))) (q (q (q (w 0x3a442e54247803a 0x81c08188f90c2a 0x394a19ec851104e 0x230c05785ad1b3a) (w 0xd1c1118247067a 0x1e2c2a5894f1282 0x1be4428882710a6 0x395c04981330e72)) (q (w 0xa1405581c911c6 0x160c4a285811292 0x30cc44f803712a6 0xcf616b8432848f) (w 0x1ce41a3cfe90df1 0x1dee1088dbc8a7f 0x9c61b88c1904e1 0x7ac0d2834119ad))) (q (q (w 0x394c067827107ce 0x81c46180af0b5a 0x91c111891f16aa 0x14fc49f877b10fa) (w 0x39ac72b893d003a 0x4cc2b981c911c6 0x30cc44f854b1282 0x1e2c3ed8583128a)) (q (w 0x1ce405586f910a6 0x254c14285811292 0x33c71f41c9806e 0x38a123c1ed03d2) (w 0xf5c0e981e101b6 0x101c2088341016a 0x24fc47188c3048e 0x7c410981fd040e)))))) (q (q (q (q (q (w 0x24f42ac825481b7 0x1f6c12383e71832 0x230c0338b55123e 0x61403689410ef2) (w 0x1dec43e80db0042 0x4040e48583128a 0x1ce437c88530f16 0x254c14285811292)) (q (w 0x2ac619889f006e 0x78452888e283c3 0x1ce437c8851104e 0x254c14285811292) (w 0x786619889f006e 0x24fc2ec83f91c49 0x78410c822d11c6 0x1e6c4a088c30ef2))) (q (q (w 0x36c0c2806d0042 0x4040e4877b10fa 0x2ac37c88530f16 0xa142c089490e72) (w 0xdc2c1894512a6 0x18420f0cc33113e 0x23e458982558b96 0x61403681e10206)) (q (w 0x1dec43e80db0042 0x30cc44f894f1282 0x1e2c0808583128a 0x1be4428882710a6) (w 0x16044a487390156 0x72401b8953050a 0x7860d58c0a81b7 0x241c4a6848b0b3d)))) (q (q (q (w 0x129c2528e6b09be 0x2fec688804f127a 0x172c47187ef1626 0x152c4a789410bb2) (w 0x211c41688530f16 0x5e40bd88f901d6 0x209c619889f01b6 0x2ac37c88511006)) (q (w 0xa142c089490e72 0xdc2c1894512a6 0x252439c861084e3 0x9c401b89530b02) (w 0x227c06d81790212 0x1be442888271866 0x16044a487390156 0x9c601b8953050a))) (q (q (w 0x329c253804f1ab1 0x2ff440543418a4e 0x864123851f07ce 0x44c47184a70eee) (w 0x2504000813b009e 0x230c075817b129e 0x44c6ac8a088227 0x23e4138834110fa)) (q (w 0x72406d817b02f2 0x1e2c5208803104e 0x1be4429884710a2 0x227c2a589410156) (w 0xa142c189451866 0x254c2c089490e72 0x16fc46140ab806e 0x115a089c0ab01b7))))) (q (q (q (w 0x61402784a50dda 0x9543f78b1300da 0x44c10381030212 0x21443c58803104e) (w 0x253c4a086f910a6 0x160c4a28c33113e 0x16044a48739050a 0x2ac26e803712a6)) (q (w 0x30cc64d889e8227 0x16044a48739050a 0x3a1c0bcc03712a6 0x227c4a789410b96) (w 0x25242c189451866 0x2ac26e80370b02 0x1ce4142853a8393 0xdc4a985811292))) (q (w 0x209c7438254848f 0x1be46468851026a 0x25144a7894111c6 0x254c39c82850b06) (w 0x81c0bc80ab09ba 0x227c01b85811292 0x138c1131866 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2576128490155799620174094440783916),(2,1491011),(3,16979533911),(4,13909313446075121041416),(5,1148548761964372158),(6,51509329287318229683830175380585627652),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(15,130868433726703586047631365),(16,1261025489527685125),(17,1062975421308903557),(18,693328631907169929454030012421),(19,16979599447),(23,515044718533180521813973803150),(26,8560262142083443769477),(27,972895729092649012),(35,7261795921103141254763212695609351),(36,968374535534575763),(37,1139536063473451095),(40,129659876868988179732037639),(52,1961803824876260653513014481622999430490919507541960572932),(53,10330568516987066195975),(57,10330415394599735599109),(64,10330568511489306730504),(65,11474451344426015399991),(66,139102047010951),(80,1148545463832027319),(83,900812294652559497),(84,13208364209366676987945),(85,8191322754809192243252),(86,9887945740058032709636),(93,65590572132731099274084485),(97,1697904892637011999),(101,4422080338314117699579800034803847),(105,69823804974946434722029711),(109,112712021868572),(118,28412155085388391460806675),(121,140204712517791),(122,69823915677937673893470340),(124,127008962617540),(125,1148545462288638128),(126,125908511482057),(127,1396149973036703791),(134,7181353014),(136,140202833731774),(137,8191322741611495325717),(138,140204712665277),(139,968373436022988947),(141,6678405983748827086872),(144,1148557007093473463),(163,8449545644995675234440),(165,84628017354219986402648089),(166,3925312307085858225958623925584360120349040660),(167,212945636025492529259076435972),(174,76167972019532010070442038),(188,64986404204138595705061384),(206,900799098364567561),(215,8302007728900203085969),(216,102265185861787),(218,102265185853586),(220,8412530502476195242009),(221,123615875086324775648419849),(222,38690312245655591842996249),(227,467994533489602041545992814728),(228,4503227300633911331158085546967058),(231,1035950524204638342),(235,9297771570875368996936),(236,130857723076784),(240,8080642276071874658451),(252,10330361345906179227665),(255,711654512695975969),(261,106390194929471082819985425),(287,631416523351564853400065794198),(288,13909313428480787251208),(291,1589888878042406964),(293,1148557006019682424),(294,38388006895662306659917849),(295,864796144030818462),(296,10773348927599370608644),(297,1148557008301383839),(298,8032705751524030573694388225458208),(299,17047003262),(300,1049465172316979241),(310,1396185707164590121),(312,67103315899298417171922973),(317,886453928013460628651850924038),(318,10847144907794660253702),(321,69822218352271570802712709),(322,968372884052189236),(332,1035941177416278183),(333,871560568371079169331465355293),(340,8486403099393105141824),(341,812120101642940573180854870041),(342,38387195238940657437827097),(343,255041944922882352690147565590),(344,38388006954235494054682697),(345,140204712779935),(351,4416026723708781294087657619572197503367561225),(352,12987084341975041187857),(353,307041168527758110209454997532),(356,38689205319392536371265568),(358,316938946591958422510832394248),(359,2596329188160407874007276720431124),(360,12483674284),(366,8412688190593211465860),(368,250085952787394322802864758806),(371,1067459227310989472),(372,5756068777312087449624),(373,257515709381291294091886362632),(381,89464975092337560468619289),(383,314473343821889584590508974105),(384,170427993677839),(385,12987084358469325938713),(386,1148557006153703544),(387,106390194929471083290042385),(388,18135842811238431282331656),(389,128452426897000134244352014),(405,96718788228420167769726993),(409,7416379340485500854417),(414,96718788228421268355260448),(419,38690312245655589695709206),(428,931000125932831728694008422473),(436,1022571721747150195295640870967),(444,38388006882169101775986713),(461,99139259480959275338375193),(462,12987647291929871966240),(465,1130533811484336284),(468,28412966809682178847457300),(469,124258908332187),(472,14905446628856040955950),(481,11363433064927097757716),(483,1148557008100139167),(484,106115557138606),(485,9335115465172194959549),(492,257515709381291294091886379016),(493,13825712261),(497,32038674262801896899411984),(513,96718788507646093580116000),(514,106115691372716),(516,140200686117036),(517,8412417925680925843484),(520,106115691282591),(525,981900731069595794),(527,140200551833772),(535,2535558721303479567159450793091080),(544,80273342496835),(546,96718788372538105765789725),(547,108311694327940),(548,109411205955716),(549,116008275722372),(550,124804368744580),(552,732891939128613175295111102489),(554,16912416869),(555,1459221259950268420),(560,8560320698774204096645),(564,1026932878649892996),(567,108210962388052655999623236),(569,1860091655303389209),(571,125357748330568),(572,1540287703248461831),(573,1139514613868953628),(574,1031448572972048548),(585,963883583378350214),(586,1035941177416278150),(587,1035945575865442438),(589,8301791526421677801502),(596,8523409190731657134287),(597,812186592599971416576866459718),(598,440756830163169145189180882972),(603,12987084341975980433433),(611,140202162249881),(612,15053020595190753755202),(614,112709740839044),(615,1035941177416278159),(616,113809252466820),(618,2150098843603716468584700197396484),(619,120406322233476),(620,9371981927318366920809),(621,14093884498192089227295),(623,1459221260285812740),(627,71939646596776408078729384),(630,130857454641328),(631,127007486189734),(636,1612345848116158543),(637,1040457422635385037),(638,886471458323293278057397870624),(639,7140220307840622786017830919241760),(640,102266461061265),(641,1144053408204439678),(645,9408839395470833492175),(646,7637744768020833730696),(652,80273342496821),(660,262472305868950137102397882384),(661,9298172442926567202940),(663,127008962543789),(667,1035947774888738918),(671,38387859353258005931417622),(690,46527685886543914835876999038440308761),(691,8486403077402872586264),(695,118761350340756),(701,9335025397027535511711),(707,1013428127752904905),(715,1026939475719528595),(721,226507986247784),(741,119688342092277903713206338),(747,106390194929463386641268767),(754,1013432525396369528),(768,14093889002892302229583),(769,11990775497364351410180),(772,18740379517029239962648584),(773,123709958054086),(774,139103656787996),(777,38690312137556003828006943),(784,15436906723),(786,9371914363979785339006),(806,1148545462221480112),(815,576514084456095769),(816,316951037252296291032150581273),(833,1031449124137525401),(836,1148544913673478303),(837,15237582609869884022809),(838,20856405592772658254225414),(839,62644372528673860516952405680494739481),(841,1639370194458083372),(846,67103020796430335752749201),(848,626467786025566774630070681732),(849,8449626711987856973988),(851,1135037413527748780),(855,8560320688878599217297),(856,1648386740299874350),(865,591805161882311353947127013526),(867,1144045712428351662),(870,70126220951332925597876375),(895,6936696433976968110220),(899,118760410620051),(902,118210654806169),(907,76473118285205137123434641),(910,139102852333688),(914,381132868066156213787463213923630068211720),(932,1751936540138848260),(933,11437553313091718209561),(934,1769950938648330244),(935,15237587135461690187831),(936,3579060201952221798408),(937,1751958533056086060),(938,1823994134176776196),(939,2150098845719558013830939430526982),(940,7748447747163028619411),(941,8560262142083443753095),(942,31435871731111196889497625),(943,15237582628563527934014),(944,3547445),(945,227052842434582),(946,1769972931565568044),(947,178283314408939000453610389508),(948,38690090808160015434047513),(949,2150158270771006118234128973406212),(951,1697927434773184544),(953,1062972121566273712),(954,3547409),(956,19949194611137382822494212),(957,10330613570575056158737),(958,1013430327178879126),(959,96718788372538105765634065),(962,3449113),(964,3514649),(965,3547417),(966,3350811),(968,3416349),(970,3547421),(971,3383583),(972,10330505459994743455761),(975,1148555359436939483),(977,3350821),(978,262474118076930293647676858374),(979,3252519),(981,8560329692229227651207),(984,13023869716791220813832),(985,3481897),(987,3547433),(988,14352044320389790793794),(989,7010587004609114660999),(990,1783483730447679532),(991,14942340130748496445506),(992,1819512527466643500),(993,1842030525603495980),(994,1004420378071195782),(996,17613609744133712665672854680073576454),(998,84628017435291377369079833),(999,3449141),(1000,316944085707396009139298893832),(1001,1337638912679927846),(1002,15200693647314472591392),(1005,3547447),(1006,1148557007630377119),(1007,345764107516461581816024105375965100703879),(1008,96718751587136349269131295),(1014,3547457),(1015,3252549),(1017,10330361346456203501573),(1018,3318085),(1020,684615319523917848),(1021,80273342496875),(1023,3449161),(1024,3481929),(1025,3514697),(1027,756685010740740136),(1028,1026900988382969956),(1029,14610298737421724516418),(1030,900800198816596040),(1031,864771401797632064),(1032,100615985537171),(1033,227055460081686),(1034,3449175),(1036,3514711),(1038,1134987379439861884),(1039,1143994578694602878),(1042,62871669679760696973426833),(1043,3514721),(1044,963850593599782998),(1046,3383655),(1047,3481959),(1049,32947139744644019507281964),(1051,819735405523927094),(1053,113945944516662409006948377),(1054,1035908187637710950),(1057,684627416702812184),(1058,1008886589873487968),(1061,96718788228411921164140573),(1062,12130544221903226470881691335905116169),(1066,810728206269186100),(1067,38388006850631808615448607),(1069,3416445),(1070,851279296895164548),(1073,1026930674324283433),(1074,1031443075883933832),(1075,6678405983749633261592),(1078,106113140719670),(1079,38690090808156166002499609),(1082,119860794826885),(1083,711647910324084761),(1084,99135754459968181027012613),(1089,8215069157966257656968425051930630),(1090,900803498021822473),(1093,1026900988382969977),(1094,7416248718502241697832),(1095,14093884498194371297374),(1098,3568293473950372967271813847542449038474518534),(1101,15237582618668124790857),(1106,548888),(1107,125909182521480),(1114,106115019227160),(1119,1013428127148531847),(1124,12987084341975980711967),(1125,119860593524856),(1131,6004316231099598000573751083728900),(1135,1040449724912705683),(1141,711649014467035166),(1147,1139528366354800704),(1148,12987084341975309688864),(1152,574473397201488147408395337860),(1153,125907571515539),(1154,1013431976445812881),(1155,13208413748962578186278),(1156,96718788498638894392385553),(1157,1396163717603188767),(1158,4685909879623765975069),(1159,1148524020469325969),(1160,11806488233050628382752),(1161,9408974512256620175567),(1162,8523251546600273862791),(1163,76170591709399203657646216),(1164,539806844418294389203784573063),(1165,1035953269896061033),(1166,14942159953224739758086),(1171,116011832492164),(1178,1148539963723473053),(1185,238048428613654),(1189,207264250781718),(1192,38690090808144070837764128),(1197,569519521424225367597751271558),(1198,4722938491703528972310),(1205,4722911475605671903264),(1209,1139536614303277204),(1210,1071984270032773325),(1217,8523409190730717511876),(1222,1148541615004549255),(1224,8191250673024489439367),(1225,70126147096801536703266948),(1226,15200585531234789654536),(1227,115465919366389619713884238),(1228,108202661339699891323461673),(1229,1076479072627450006),(1230,77078356052838589796892830),(1231,1035937876733272169),(1232,1463706163987136516),(1233,1144014365272825887),(1235,80273342496888),(1237,1144052852475240513),(1239,138553766936697),(1245,76169742915970285777748092),(1253,11437373169105750794247),(1259,62644372528673860516952405679890702344),(1260,12987084341975510949905),(1266,11806776465076047544352),(1271,7121127828872801714200),(1276,8560329705973257527431),(1278,14905541226988472623148),(1279,14647376863807211249673),(1280,10920940888539839766533),(1285,96718788228420168440864797),(1286,1540287703718486089),(1287,16979525660),(1288,207262103035942),(1289,2892057),(1290,38689205319374392080367624),(1291,14093889002891697905695),(1292,28412966809682178847457288),(1293,11437274089914821238809),(1294,12618009843414641926169),(1295,9408812373322977894598),(1296,3383639),(1297,31133308234815862091358230),(1298,3383607),(1299,2547993),(1300,154485544902678),(1301,2287643980713353723924),(1302,89464348038143194538647559),(1303,4722938493354474258464),(1304,140204712640632),(1305,140203706269907),(1306,972895731106570390),(1307,154487692648470),(1308,3468379716618840883208),(1309,1139537711398584407),(1310,106389936675052402558640160),(1311,8043649714781443809426),(1312,3383679),(1313,56826191963905616159858828),(1314,689133764974657566),(1315,125907236135081),(1316,8449613206687204286623),(1317,576530577130709023),(1318,1013428127551529110),(1319,972892981723308165),(1320,12987079851571163684889),(1321,1135006622168350774),(1322,9297884160865784561694),(1323,285858029665067579526360389445208648955320818343460908),(1324,119305065267224),(1325,84120693112872),(1326,1589822351347335190),(1327,4722938500501971124256),(1328,316951037510550711912844738592),(1329,125354527105048),(1330,1396172513025007638),(1331,21103644591356310488466182758950354988),(1332,1148544913472061599),(1333,119307280056392),(1334,64987179143083960426365063),(1335,76171550976138523995766814),(1336,1148555358362935455),(1337,140201625510047),(1338,1139538264443338948),(1339,6752296552731505623160),(1340,7342659925882862485639),(1341,626464762382658490173450535057),(1342,4722803383716385701920),(1343,2892097),(1344,8322375776),(1345,140204713017532),(1346,8191327264457543114887),(1347,14093889002891697987639),(1348,968384434159108228),(1349,8486529217774857560160),(1350,93998705134287252797775901),(1351,176475777458214),(1352,57429843203460139597349006),(1353,84122639728692),(1354,139104060145843),(1355,1062963875161890992),(1356,262470492037476332793191841836),(1357,9408979014206577254596),(1358,176480207183976),(1359,127008962699471),(1360,105015844151461),(1361,3416373),(1362,1540278906014343187),(1363,9298023808193663434908),(1364,9408852906269245431961),(1365,972892981723078789),(1366,38386604821521011883319304),(1367,4722803383716385390614),(1368,968358042658701342),(1369,38690311993429820635922464),(1370,124259512500402),(1371,140204712927439),(1372,125354527137816),(1373,1396185707835744294),(1374,1135006620221620248),(1375,4219253766397522424581977686638737),(1376,7969961829224420679827),(1377,1044961022799585444),(1378,1017933926403367090),(1379,711652310518341665),(1380,1026938374059794518),(1381,96718788507646093647142937),(1382,11806488217657465503775),(1383,105015844151468),(1384,316944085707396009139433111560),(1385,2596405950115504647231149126713352),(1386,589330793588271916898956222505),(1387,140204713033950),(1388,4722938491703528972326),(1389,12618036865012607426579),(1390,15237474523478155927583),(1391,139100905971886),(1392,3449129),(1393,1540300898059345990),(1394,96718788507646094117044256),(1395,1589841045729558590),(1396,5152281742740121736583994464714894),(1397,1126024165750956215),(1398,2810167),(1399,1139534965237235890),(1400,13208337187765825708079),(1401,38689205319392536505581600),(1402,12987070831177568362528),(1403,1044961022799618244),(1404,8781695134059420057773),(1405,130857454665901),(1406,1544805047442587680),(1407,77078319204407881947021516),(1408,8781695141208057626801),(1409,140204578291884),(1410,423386197419933718),(1411,1071984268556165296),(1412,76473007514629114463854665),(1413,257515709381291302889053274120),(1414,139103590383803),(1415,1261090910939324424),(1416,1585381976390246432),(1417,1787965337157812228),(1418,549700692145356836058130727057),(1419,10330613552982870114321),(1420,1017933926738911410),(1421,1071983719068778662),(1422,69217054412140212074381445),(1423,103915996954781),(1424,1139538264443338916),(1425,125355600846888),(1426,8597155631330307121300),(1427,756683907134595081),(1428,316941969201700391462899974161),(1429,38689205256323997297180680),(1430,3210048738393241862152),(1431,19647073881740212246355976),(1432,864776896871931929),(1433,869299194304913553),(1434,84628017435285879810891796),(1435,981902929958609095),(1436,154487222747158),(1437,12987084341976450179097),(1438,56829324605287432133439569433671221335),(1439,1148548761561579679),(1440,1585389672971640864),(1441,7895855029175781105673),(1442,10330424401798990340103),(1443,140204713033918),(1444,1396220899052937238),(1445,819741999438700567),(1446,8486484173537817460935),(1447,10921224649951181709317),(1448,1044961022799282309),(1449,2596329188160407874007276921757718),(1450,10330505466592283009046),(1451,9408965508355497320607),(1452,9408879935014238273736),(1453,1265541734411264025),(1454,62870636653085369849487502),(1455,316941969976562748141802356758),(1456,7674624745369370738828),(1457,67102504256071074493677710),(1458,1071986469257216049),(1459,89464237222577360865640473),(1460,6567757048903082606739),(1461,1148544912062988454),(1463,1148548761762881695),(1464,316941969201700406857136603153),(1465,38689205256342141722296352),(1466,6715326495144419672197),(1468,122060287959190),(1469,96718788372538105631416337),(1470,118761685811348),(1471,96718788498638894392385561),(1472,42207532655818064186526380050776989832),(1473,1337586683192967176),(1474,89464347903039054343880729),(1475,139650862686305),(1476,9408771818932743168154),(1477,7674633752569565028488),(1478,77077544414117043620905126),(1480,123709488136340),(1481,4722938493354943954976),(1482,968374535333118072),(1483,77077839584537472532914300),(1484,1148555359033942175),(1485,314470321470415540720478142508),(1486,8781695141208258961583),(1487,102265051635858),(1488,1013431976446255264),(1489,8302007728900270194847),(1490,1013428677844263072),(1491,1071983720075149383),(1492,71937838568131166416920721),(1493,1612398074985766950),(1494,9408654724793481027741),(1495,123709958054038),(1496,1035937873579024425),(1497,67103316034428400521511079),(1498,139105000005820),(1499,972892981387763865),(1500,140203706310846),(1501,9408911461310067622054),(1502,1148544913740710054),(1503,140204511650014),(1504,581034178973016151),(1505,1071982620496699568),(1506,1067447680156934276),(1507,1035893888684204071),(1508,127008962560166),(1509,99135754568056224505733137),(1510,3837386676580274069545),(1511,227053312335894),(1512,9408852906269715611798),(1513,8449581677641186459844),(1514,4686035992508765560857),(1515,140203706032305),(1516,1044961022799618249),(1517,139103590424753),(1518,1031443076353302661),(1519,140202632265900),(1520,9297978755151536250903),(1521,1130533264211607716),(1522,1148539962448511135),(1523,11437373174605322436639),(1524,38388006751549868504039456),(1525,16913301625),(1527,77077802650529574596239558),(1528,127008492937417),(1529,125908511432852),(1530,316932297389292586809755336712),(1531,140204712902846),(1532,1589788262325731336),(1533,14647012062339038109700),(1534,14093889002891899527230),(1535,9408884439714182652111),(1536,154485075001366),(1537,12987084341976248877087),(1538,8782540868951955669640180626825224),(1539,1135012667871715449),(1540,1044961022799356068),(1542,968373436358566035),(1543,13023977846617617973310),(1544,38690312124036959078678560),(1545,968382234062151812),(1546,140201625657503),(1547,38388006751549868503990294),(1548,1396149973036507155),(1549,7416370328337436999816),(1550,12987084358469326430240),(1551,140203236565127),(1552,1148524020670332958),(1553,9408843898520101027960),(1554,576527277656399913),(1555,140202632290476),(1556,10330424396301230874632),(1557,9372080983420290474079),(1558,13208337187766832390185),(1559,59847953106111429574983815),(1560,65289669037080275546341511),(1561,118209580834868),(1562,1148557008100057269),(1563,9408812373322977894601),(1564,38385424085766964454301704),(1565,1139533865658466400),(1566,1004420928095117432),(1567,8523368650087532626056),(1568,125356540370998),(1569,1139548157161939118),(1570,981897982156210240),(1572,38689205287865689376546841),(1573,9371914347487110922366),(1574,9371972902526926135401),(1575,227061969379350),(1576,9298023808193461977243),(1577,119860794826872),(1578,14905446628855839596585),(1579,1044949475578585264),(1580,1396149973036556313),(1581,139653278580857),(1582,1445725857653702718),(1583,7969961827575153287318),(1584,515043811359123902082040602744),(1585,549710667370013839713662861458),(1586,968361341193584760),(1587,1720445434922934319),(1588,1044962122311065775),(1589,58035376132517817715196052),(1590,1148539963723727025),(1591,9408708775685859303581),(1592,1540287703248609302),(1593,32038895664264827462058000),(1594,1396185707433091110),(1595,12101951378659562012680),(1596,5152323844186031364923433679986828),(1597,1135012671898615963),(1598,981902380337037398),(1599,140203236565190),(1600,1396146124343336982),(1601,122060220711062),(1602,1612345848115683335),(1603,109413554888838),(1604,2596405950115504615704299917418504),(1605,869298644079050780),(1606,38690090808125926412566548),(1607,1697874653382623240),(1608,9298163434072474353694),(1609,1148545463832150192),(1610,1148538315932352583),(1611,125358687854678),(1612,115457138711697587953852447),(1613,38690090808125926412550152),(1614,140203236507838),(1615,12618144960200965808201),(1616,19949194611138482535448580),(1617,108312969494662),(1618,96718788498638895130607647),(1619,99135754568056224505602065),(1620,21269757543339866656112722941657268249),(1621,1396163716931960851),(1623,1148555359436914878),(1624,127008023060630),(1625,8228216242956611608628),(1626,9297974246605583335548),(1627,163286067650664),(1628,1031443076018151572),(1629,1148545463832068262),(1630,36573843402994766131363872),(1631,7932955736241568268447),(1632,810733705035423879),(1633,1135012667871666273),(1634,14093889002891899428926),(1635,1396146123605008409),(1636,1026900988382969909),(1637,76170591758970140002320532),(1638,9408654726441876037777),(1639,140204712624301),(1640,140204712566957),(1641,7563903741933061734533),(1642,10773348927599706152964),(1643,7637744768021773295756),(1644,1148548762098712766),(1645,139103724937380),(1646,4624924243205537179069950243037316),(1647,269902968788186869195566759980),(1648,8264965591174996852832),(1649,702630269400129597),(1650,15301845112),(1651,16913301628),(1652,14130782456952109105184),(1653,1148548761762930847),(1654,316951036920110768772467654685),(1655,1139536613296603300),(1656,316949223900460345140441481247),(1657,68916815471342982381764756),(1658,1396185707835744278),(1659,38690312137547757826342943),(1660,9408911461862038290630),(1661,139103254986848),(1662,140202632118431),(1663,122408425186410819356295234),(1664,2109531549725444853037173026586632),(1665,1044962121573064870),(1666,2150098845719631791801134055735300),(1667,316951037252152160999459594272),(1668,257506036793998641153001570312),(1669,9408965499558397796542),(1670,31435871731111196889522201),(1671,1148557006153965749),(1672,10330505465492771381255),(1673,14093889002892771729463),(1674,316941969976531196553111699464),(1675,8523368657784918950023),(1676,4624854909797813294788254985568404),(1677,176475777458198),(1678,8486470657789723353222),(1679,118210990350469),(1680,846779546430898324),(1681,1945625414278447136),(1682,8486515704233505390726),(1683,38385424085766414564270088),(1684,1013431976378949791),(1685,140204712763580),(1686,65289669010057028514799751),(1687,1035942826683719814),(1688,140204712976577),(1690,1148555358832525471),(1691,71335072983965762309210276),(1692,7895918079571503816727),(1693,1396151622303997977),(1694,2576128492272046993798201755557932),(1695,7674638256168252850309),(1696,1148538315999994054),(1697,14093889002892771680311),(1698,1747456585514975276),(1699,140202833797270),(1700,106390194929471082819952657),(1701,8302007724501753921695),(1702,67103315912816914783772817),(1703,140203236270257),(1704,950370032562618505),(1705,1126024165750923445),(1706,1144031963700273247),(1707,62870636653085369849487496),(1709,1044961022799421613),(1710,129757876101284),(1711,96718788507646094385348637),(1712,3691814546196360548097185681571974),(1713,118761685827734),(1714,100066833662005),(1715,12618036868861838041110),(1716,3800421132487614603289),(1717,138548666638360),(1718,1035925232349929606),(1719,972895730301067399),(1720,4722803382067117948950),(1721,9372080967477372067937),(1722,1540278906014588953),(1723,1126026915805282482),(1724,12987084341975510655001),(1725,83571004596248),(1726,84628386289094863456772113),(1727,10330613566177009647636),(1728,9408879933364501004454),(1729,981897982155882520),(1730,188570405363734),(1732,99516138307731),(1733,981889732597473426),(1734,1148544911861424294),(1735,7637672709877039988872),(1736,125354929758238),(1737,1860034479021023257),(1738,316951037030921839252917706777),(1739,12987052816779058880544),(1740,127008761307337),(1741,9408884439714182586569),(1743,986407080079646870),(1744,140204712960188),(1745,1148548761964232863),(1746,140201625632927),(1747,84628386433217748785111057),(1748,38688024583653881769361430),(1749,96718788228421267012976657),(1750,70125741290952663082532997),(1751,85836057752640374190612492),(1752,999917878962176135),(1753,8191327264457945718919),(1754,8191327264457945768071),(1755,138550545686580),(1756,8523395679382683246727),(1757,139654956302432),(1759,38690312164585298844901417),(1760,316941969718272298464558972950),(1761,31132533327427036212543495),(1762,9371914350785645805694),(1763,115457101809195093984813111),(1764,8191322758109539254407),(1765,8449545648294411444359),(1766,4219246329085289787507094672441476),(1768,96718788507646094452449305),(1769,96718788228420168440864793),(1770,69521536662592224799285408),(1771,1071986467646464175),(1772,1031443075413737619),(1773,1040457421158785193),(1774,140201759989950),(1775,70126220906302428560302276),(1776,631418941461512557183219908808),(1779,138553499181212),(1780,1035923583082487951),(1781,7563957791726800871560),(1782,1148557008569802909),(1783,1540300898059345942),(1784,125359358943328),(1785,125357211459648),(1786,1148536115432775837),(1787,129757943029936),(1788,215423632130220117813346164761),(1789,31133418915280303409061913),(1790,12987084358469325946911),(1791,140204511649982),(1792,1540300897387798553),(1793,15302656096),(1794,138553498476640),(1795,138552827387990),(1796,945866434814353541),(1797,140203236565158),(1798,999917878961578119),(1799,10330613552982870097937),(1800,1148557008301646014),(1801,4058752127205888016406),(1802,9335097462319832539309),(1803,4827787959666002072814074915397640),(1804,68010268423848631332905102),(1805,10330568530181138620424),(1806,119305065381912),(1807,274853518764904977228000968708),(1808,139654889193593),(1809,125908242997412),(1811,9298059812248247607377),(1812,572010483352567839),(1813,1071984268623061157),(1814,1319590975911280644),(1815,1008926177124515936),(1816,262470492037476332790507159556),(1817,8194885800189954724826600075165725),(1818,12987070831177568362525),(1819,1134975279442591768),(1820,869299194304897169),(1821,711654505246302225),(1822,122060220588185),(1824,38690312137559852588654617),(1825,1022421581635739802),(1826,1071983720074371111),(1827,117659824758836),(1828,129757876101316),(1829,77078319190838247581622311),(1831,9297875169613139968124),(1832,316951037916410611678642102313),(1834,14905446628856175190060),(1837,67103020796430335752716433),(1838,89464975227449398050234376),(1839,1135026966690889852),(1840,140202632208556),(1841,8523427206779501207699),(1842,1860034478551121945),(1843,33551602663459632861003820),(1844,981897982156013608),(1845,8191322758108935544991),(1846,1540282755446136851),(1847,140200551743647),(1848,96718788372538105765691417),(1849,1697904892972556313),(1850,77078356052838589461323934),(1851,59243416400319521383055493),(1852,123709958053911),(1853,5756032705080064180249),(1854,38690090808161663761776657),(1855,15089914069593136472110),(1856,1860043277261791305),(1857,12987084341976450474009),(1858,631421358648897838809171075192),(1859,14647043593583743614985),(1860,725163654659670032),(1861,20771337592410081520240230993746149422),(1862,2535563670948496279326200072478766),(1863,231455788572776),(1865,7416428880081804624008),(1866,8560226109437932413063),(1867,783720903834050715),(1868,105015642783903),(1870,122060220711065),(1871,9408965503956914069638),(1872,3210026233039891406868),(1873,1013428677307007135),(1874,981897982155915292),(1875,10330505479785952755729),(1876,515044718680813029445344657553),(1877,106390195064580721378320409),(1878,824246153117728888),(1879,716156463525953656),(1880,1044962122311000230),(1881,12101681162681919782980),(1882,9408970011955795984558),(1883,4722803379866618486815),(1884,1148557009174061263),(1885,1062963875161702575),(1886,140204712845519),(1887,2150158270771006118245676664365097),(1888,62870046294220767264604295),(1889,98964167385140),(1890,4685909891719199383577),(1891,140204712902849),(1892,8781695123062088728678),(1893,1148555357825917087),(1894,140201625485471),(1895,125907840344228),(1896,1148541615004549240),(1897,4686017983607143137311),(1898,17614238573113873849913672600012554271),(1899,1139536614974202025),(1900,574473699433001609407595872390),(1902,38689205256342141588078624),(1903,170435509936150),(1904,9297983259302731743356),(1907,1013429776953213048),(1908,8523220018653901873302),(1910,8560226109437797523465),(1911,62871780364728738858016904),(1912,1148557007630278815),(1913,871556941372259396559427002399),(1914,8560329705972452130982),(1915,70126220757663846895968406),(1917,99135754568056224639754248),(1919,9408979025751919280321),(1920,140204712779966),(1921,1387212592636002324),(1922,89464347903048400192700433),(1923,139101643276316),(1926,837764099362381959),(1927,9408979000460064317560),(1928,1076487319165960318),(1932,8412724196295184293984),(1933,1860056471602651158),(1934,8412471985919958523928),(1936,711634717660880919),(1937,76472823137299957770125408),(1939,981897982156275784),(1944,128108607766600),(1947,1148557005482746028),(1948,1062977069368598703),(1949,8264843959344669401113),(1950,314467903397401870129397424169),(1953,9335183032362355581100),(1954,67102135271650004401569934),(1955,77077249176143169047486504),(1957,1139534414608564252),(1958,1265559328208117785),(1959,89464347903039054343880711),(1960,5645361291824506896504),(1962,8302007724501753913497),(1963,1044949476652220591),(1965,70125372315538792245166215),(1967,1396220894757969961),(1968,1130507972356915350),(1969,1139536614974365892),(1971,10330469431197724491796),(1972,67103463518288104782012566),(1974,702645111263600673),(1975,131405532577964),(1976,5679649156072255238051612384763926),(1977,1148557008704413871),(1980,1026930677478531177),(1981,8412471989218493407262),(1982,8486511172590022500448),(1983,9371981909726180876393),(1989,8486529178192438960152),(1990,1035953272043544681),(1991,124809201172684),(1992,15301804085),(1994,871548476862227110464139296777),(1995,139103254085660),(1996,3468379716618840866835),(1998,16979525728),(1999,139102046715944),(2001,1148557007093506231),(2002,38690090668519286236192788),(2008,1139530566317834264),(2011,68009715161141307633746065),(2012,127008962584740),(2015,16980230264),(2020,14905446628856040898589),(2021,792374717153412948367394471956),(2022,15237582615368918556697),(2024,10367642179909596930073),(2028,125908712800453),(2029,139100435169308),(2030,8194885800190729672730779431804960),(2031,626467481985997647987178119193),(2032,316949223900460345140441481241),(2033,3468379739159299039239),(2035,139654956302364),(2038,139102046814260),(2044,2029313002487754702868)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733475 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ce40e482470c21 0x16044a4820712a6 0x44c619889f006e 0x250412382548393) (w 0x13744a98739129e 0x16044a482070156 0xd06619889f006e 0x254c142827b1299)) (q (w 0xa0c42a43d788d6 0x24f473583d70922 0x211c0998137105a 0xd043d386f9191a) (w 0x1b413881c901d2 0x81c7d2891f02f2 0x2514619889f0a96 0x252439c82850b06))) (q (q (w 0x44c01b89530b02 0x39f2055c0ab01b6 0x227c055887d0422 0xa142c189451866) (w 0x254c2c089490e72 0x294444f40ab806e 0x16044a48953048e 0x230a06dcc33006e)) (q (w 0x1bac10389550b86 0x1ce4619889f0c22 0xdc4a985811292 0x238c65982470b8e) (w 0x214a01bc0ab01b6 0x36e37c80ab9286 0x39c421a83f51d15 0x44e3a18213194a)))) (q (q (q (w 0x1dfa0bcc51f0bad 0xe9456741c987e6 0x39411480bc848f 0xb8c567427181c2) (w 0x19bc37c4283873e 0x28944858e36850b 0x143c68542e38fc6 0x4ec68243418926)) (q (w 0x10d40c28329026a 0x254442987ed0f16 0x4d633781fb050a 0x2ad21ebc48913f1) (w 0x187c6ad44078aaa 0x155456244dd8ce6 0x36646348e5f05a2 0x15ce1bb87588a77))) (q (q (w 0x20741a886970a75 0x19cc30f83d708c2 0xc741bd44dd89ba 0x124a18ec289173a) (w 0x14440b3801917b2 0x5432a865306f6 0x153c37483a70e0a 0x15ca29dc61f06a2)) (q (w 0x153c1d5853b023e 0x356c168453b8c3e 0x15ce29d861f0512 0xc7416883631811) (w 0x187c29d835101e2 0x18cc1788364863b 0x15cc18e8ef504c2 0xc761a8861f0a76))))) (q (q (q (q (w 0x207429dc6eb134d 0x3f6457b80168ae7 0xdec1d386e90a9a 0xd44327849300c2) (w 0x187c6348d5b05a2 0x9942b943a78d6a 0x2d4422345738516 0x1a542b9459f8c6a)) (q (w 0xe9c32a828b0b3e 0x328c318861f063a 0xe9c32a828b0b3e 0x167a1d3c31d0c3e) (w 0x1944145844904ca 0x15ce18e861f0ca6 0x18c434a853b09b9 0xe9c1eb846108ba))) (q (q (w 0xe9e18e861f0ae6 0x31fc0b689830c09 0x160c5f884d709a2 0x1184242845d1962) (w 0xe9c18e861f07ae 0x19bc120835887af 0x9ac03f89a70e66 0x1944788881d1086)) (q (w 0x135c7a1870d1792 0x201c224880d099a 0x96c13282611946 0x1ba418e859f0486) (w 0x187c1a883a70a96 0x24142424187ae 0x27e2004c07f0cde 0x187c1d382410922)))) (q (q (q (w 0xc7613086368483 0x9021acc55115dd 0xf7c1b242418ce2 0x1c0c5c643a784c2) (w 0x137613086a287af 0x18c22b9c1fb1179 0x1bcc501459f9fb2 0xa2c2478d808baf)) (q (w 0x15842d68cc08517 0xd441ca46058a9a 0x494268439586f6 0x16c473441198232) (w 0x1bac49c41258b4a 0x195608f88668c9f 0x14ba351c32d1211 0x111c61f452f88ba))) (q (q (w 0x8cc0d747778892 0x1fcc0358b12835f 0x16942d888ca8f37 0x219e2d98cfa90ab) (w 0x34a2056c2df0159 0x49c32a42df8bd6 0x21f62c98f548cab 0x1eaa44fc2251f6d)) (q (w 0x154c56047ab8cee 0x142e2fc850a9187 0x8fa471c0271fbd 0x4ac58e423f8bfe) (w 0xaae33382aa8257 0x2fba484c28318ad 0x1b741eb490b8bf2 0x247e3438e6687af)))))) (q (q (q (q (q (w 0x370249ec2191629 0x199c228493f88da 0x25063a28fe088a3 0x3bca4a4c1451ff1) (w 0xff407f494d8ba6 0x253e3a28cf081ff 0x370a4b4c2111651 0x8545b849838282)) (q (w 0x4d603f813493f3 0x1c92023c65d008d 0x198c4f944438886 0x19744f44725937e) (w 0x150c6494a0993e6 0x257c331896694a3 0x1a2e3458a06956b 0x1e7a07cc45b01f1))) (q (q (w 0xefc195479f8e02 0x27a433589389583 0x2b3e4d58988958b 0x194a577cd4f1925) (w 0x2bde36e8b03061a 0x2c563978b490ca5 0x2c764df866f1271 0x25164af82411289)) (q (w 0x2aba553c2c5154d 0x292594c213028a 0x34825a4c011002a 0x28fe2d281b3147e) (w 0x36c21ccc39906d9 0x8246d54b6d8bd2 0x2dde2758ba296e3 0x12925c6c0071271)))) (q (q (q (w 0x397a253c4a709be 0x7a46d285b10b3a 0x397a26fc5f10442 0x397a5c7c70101f2) (w 0x13ac2d28b9d8a62 0x2f66285861c9747 0x397a5f6c3f11bf1 0x81446d4bef8b62)) (q (w 0x17b42f18bee9813 0x26864d084a69817 0x2e42619c0791125 0x280c5f58b9188ce) (w 0x311e5f98bea987f 0x207452782651c45 0x255262bc45d0e0e 0x16462b8ca38dde))) (q (q (w 0x2fac501858d114e 0x14ac5e94c579406 0x315c673845d0b4a 0x33ac6614bd38b1a) (w 0x211c50388fd0df2 0x28942e385d10ba6 0x384c1b78b050d52 0x32b61c48cc298af)) (q (w 0x171c2e8872d140d 0x28841b6856907ce 0x1be442988470fb6 0x96c23e86dd195a) (w 0x255462b82731272 0x11f64ee86ef17d6 0x3a4a2b4c2111125 0x27a44df893904b6))))) (q (q (q (q (w 0x28843768adb04e6 0x1f6c655826b108e 0x32ba62bc6f910a6 0x11ac62b89f307ae) (w 0xb2c2b5826b0b8e 0x1de45d68cab1cda 0xedc1de895511b6 0x261c0a289a905a6)) (q (w 0x211c51088530fb6 0x41416143b78df2 0xedc3e08755123a 0xfbc1f389a913f6) (w 0x261c1f888fd07d2 0x2b6c23e89be876f 0x1e9c655829704fa 0xfbc3e087bd0eaa))) (q (q (w 0x272c1db843507d2 0x19c4238a210fb6 0x281c3c58021030a 0x51406d8c8d0a7e) (w 0x1fb430389fb1352 0x330c10986f910a6 0x2b6c4df4297930e 0x2eb410c89f30666)) (q (w 0x236c4aa846b1b1a 0x40c082856b04d6 0x1d9a199c1451956 0x224c1998b13057e) (w 0xb4c194832b1272 0x272c1db8435052e 0x23f40c2802100ce 0x1f6c3c58a21104e)))) (q (q (q (w 0x211c42883f10fda 0x36c6468a0710a6 0x330c109853f0df2 0x5144d489fb130e) (w 0xa5e1328bea81b7 0x6942aa81510eb1 0x31c1688e5f103a 0x2d409180cd019e)) (q (w 0x14d472f42bf816e 0x74c1418a908657 0x374275832b034e 0xcae47e821d01be) (w 0x48e19581231945 0xb4472f825f19a5 0x74c40e81a5034e 0x8746518b1f1486))) (q (q (w 0x23f406380cf019a 0x74c58f8ca28657 0xcac048881d0346 0x23f406380cd043a) (w 0xcce05a8c1a8657 0x14742a38c331a29 0x25e04b89ba876f 0x155638085f70e59)) (q (w 0x26ba0a9c15302b9 0x13cc071415d983e 0x54e0a9896e8ecf 0x224c713821512d5) (w 0x21c40e47a7963a 0x13bc72f49bb8122 0x236c58285ad04d6 0x3f343c08185040e))))))) (q (q (q (q (q (q (w 0x31fc0a28a070ba2 0x12d44b789cf13ba 0x37641208bf30b1a 0x25440e8267023e) (w 0x3e42978fb900ce 0x2c74562845d0f56 0x25649c866513e6 0x20742cd83551aed)) (q (w 0x272e2a6861f08c2 0x23f45038e6f195d 0x35da582c5d30ba2 0x25bc47e8ef706e6) (w 0xea40998145027e 0x236c103810b160a 0x25542d6859b0b32 0x273c72f854d1396))) (q (q (w 0x12fc2c1846b0902 0x1eac04a84c503ae 0x196c22e852f01f2 0x27cc335866f158a) (w 0x24e458e85470cca 0x196c2a386af1172 0x32e204acb1d158a 0x397c40e854d007a)) (q (w 0x1314260852d0912 0x3ee42c88903012e 0xeda1b9c0f908ba 0x2c14503810b0e72) (w 0x166c2cc8c7f11b6 0x15844aa84b30b5a 0x11747dc803d04ca 0x15342a189dd0a5e)))) (q (q (q (w 0xede07c852d1cbe 0x3f345038b8f0e55 0x369c70b878107ce 0xedc133824112de) (w 0x14b436489dd0422 0x39242978fb90a86 0x254449807908ba 0x19944f983731172)) (q (w 0x196c5628b1d1272 0x2dbc5ab835a876f 0x35dc47e80110bee 0x272c2a6875104ce) (w 0x1acc5c78e5f08d6 0x187c6cd8c1f18fe 0x1e407c852f1f72 0xdcc45c80951126))) (q (q (w 0x2c7449c866513e6 0x369a1adc65b158a 0x15346bb44b39fa2 0xb4472f83570e0a) (w 0x14bc30f8c691b32 0x12cc503435781f2 0x22e404a889306b6 0x27cc1ab896f06e6)) (q (w 0x2b1458e89390cca 0x377c72f40958cb6 0x2544ee85a50b1a 0x196c22e80f9076e) (w 0x19944f98b1d158a 0xd5c36640959272 0xd6e242861f1962 0x2b1404a89cf0cb6))))) (q (q (q (q (w 0x2c7449c866513e6 0x1d8c3d682a2812b 0x14b413584bf00ce 0x3f342d143b789de) (w 0x397c2d289dd0e72 0x90c45c8145076e 0x3ee422e837301f2 0xd5c4b7835b139e)) (q (w 0x25449c8c7f140e 0x397c4e58ca286af 0xd5c240848901f2 0x57c0aa881c81f3) (w 0x25406186f886af 0x273c1c68a030187 0x54c72788fd06ae 0x281c35c86d482a7))) (q (q (w 0x18bc5258e5f0c5a 0x1c1c2d885a506ca 0x2744dd859706aa 0xc8c1188549032e) (w 0x2dc421983af1126 0xfc40fa82e31416 0x5dc55e835d1272 0x227a171c38b130e)) (q (w 0x397c0d48825084e 0x16942a787590b62 0xe042a489bb1552 0xd6e11081970716) (w 0xf9c1f984df140d 0x163c2da835a86e7 0x16d446d435b824e 0x224c74787e716e2)))) (q (q (q (w 0x5dc55e837306b6 0x25449c838b130e 0x368a1adca03071a 0xf9c1f98a070d66) (w 0x27cc2da88db16e2 0x2af403e832d1cba 0x24e41c5898702ee 0x1be442987b70fda)) (q (w 0xe345018095137e 0x2aa467a8a0686e7 0x1f6c1b988930a92 0xd6c09986f910a6) (w 0x5dc55e838b130e 0x280c2c7838d012a 0x16c443e8e5e86b7 0x2aa42d289ab06b6))) (q (q (w 0x163c1c589870a92 0x2a745b843739406 0x281c4d588db07e6 0x163c2a18aa90b6a) (w 0x16945ce8aa8876f 0xd6c6038acf0b62 0x2af41b98893076e 0x24e41c5898702ee)) (q (w 0x280c2c7838d012a 0x26ac0a982e286b7 0x281c4d58a4a82a7 0xc3c1a742e39406) (w 0x119c35386d706e7 0x1cbc519824f0ac2 0xb8c2f686b9120a 0x14c447e89870b1e)))))) (q (q (q (q (q (w 0x1b6431486a685c7 0x93c2b083730dae 0x1ae4482872f1466 0x54c298858f0bda) (w 0x397c2c7812705c6 0x2af41c085a50b62 0x23f4501838d02ee 0x236c1c5898706b6)) (q (w 0xd5a0a9c9dd0b6a 0x2f34235857d187e 0x152c25485e713e6 0x23f41f88153139e) (w 0xd6c4c38939012a 0x5dc55e838b071a 0x397c501858f024e 0x54e4ee85a50b62))) (q (q (w 0xe62171c3f1129d 0x173454c85790266 0x184427f85230b8e 0x1c342a5844f0c2e) (w 0x10cc4e78329064a 0xfc410082e30186 0x2af404a89a913f6 0x214c3ed87ed02ee)) (q (w 0xa1442888271006 0x261c3a2838d1272 0xd5e50181530716 0xdb41f383411779) (w 0x1b843728d6113e6 0x27a41b288931332 0x119c01f803b1796 0x2541c08127089e)))) (q (q (q (w 0x200c41688530fb6 0x393c0c6815710a2 0x56c4e78def140e 0x28840998177157a) (w 0x24e44df8285108e 0x54c1c589870e8a 0xa5c1b2435b9406 0x49c1ad85610dce)) (q (w 0x26fc1ab88fd1c9e 0x171214bca03071a 0x1042a681d10166 0x11ac6c041d18ac2) (w 0x1b8c2a6856b1cbe 0x2c7c0e58b8886b7 0x11120e5cccb19e6 0x16b465788db07ce))) (q (q (w 0xd6c0e5859b0b32 0x27a46b0899913e6 0x74423284670076 0xebc1b08b7b1126) (w 0x273c6f78a07052e 0x55c0c68e4f02b6 0xe0430381270266 0x214c3f68177157a)) (q (w 0xa14423882d1442 0x261c3a2838d1272 0x23f450181530716 0x332a0e5c9bf06ae) (w 0x153c3ac81ab0346 0x224c71389d88357 0x72c0cb81ab1376 0x2144413835711fa))))) (q (q (q (q (w 0x181c09389bf050a 0xe2c4c387451272 0x72e1c68a0302a6 0x49c0cb81ab012d) (w 0x25e0e581530c0e 0x15ac23588750979 0x1be42a688471442 0x56c22f8e09139e)) (q (w 0x25c099818d1c9e 0x54c1c589870e8a 0x72c501838d012a 0x30c62389ce812f) (w 0x1d140e5809711fa 0x2af41c589871406 0x54c0938177071a 0x273c0938c46812f))) (q (q (w 0xe2c4c38cc30186 0x5dc55e838d1406 0x171c2bc418d82a6 0x21442a588270c22) (w 0x1d140618285139e 0x54c1c589871406 0x6344df809703e2 0x280a0c6c93911fa)) (q (w 0x2af20d5c1531986 0x62c0bb838d031a 0x62c04b418d812e 0x72e51e8a988317) (w 0xfbc4b585250a42 0x21443f688270efe 0x1be41de83b310a6 0x27ec5018095197a)))) (q (q (q (w 0x236c0f881531352 0xe3449c832d0356 0x224c10f8987042e 0x294c04b818d043a) (w 0x152c6cf8cca8357 0x85c0c581ab139e 0x181c0938097031a 0x147c0e5409782a6)) (q (w 0x10cc1d9896b064a 0x834222884b11f2 0x214441388530fda 0xcac091418b850a) (w 0x1dc1948e5c8247 0x1ac441c874d0eca 0xda47408cab0a0a 0x1f6c238827308f2))) (q (q (w 0x211c51088530f6e 0xfbc1f98cc3050a 0x19c44d7418d87d2 0x27cc50386b309ce) (w 0x27cc65786dd1406 0x261c1f98a0707ce 0x27cc65786dd01a6 0xfcc0f68a07031a)) (q (w 0x2544d489fb07ce 0x273c4c380c311fa 0x280c49c89bf1986 0xc542838c2e81a7) (w 0xb4472f881d04e2 0xe940d381a3048e 0x2d415f81e703da 0x236c09180b7015e)))))))) (q (q (q (q (q (q (q (w 0x34c3bf818b1126 0xe0409389a913f6 0x2540c98195031e 0x2af44c380c311fa) (w 0x1fb42c289cf02ee 0xe2c661828510a6 0x24e42c889bf02a6 0x34e04b8a03071a)) (q (w 0x397c135850f185d 0x362440e85ad1422 0x17fc3ef418d83c6 0x69472f881d05a2) (w 0x63454885a10346 0x2dc05780b5057e 0x62c44988db0246 0x49c4d489fb0efe))) (q (q (w 0x64c0ca818f0c0e 0x261c06188fd012a 0x16144e78177157a 0x330c14288530fda) (w 0x16444df81530716 0x25c501838d1272 0x2dc091418b81a6 0x48e1068d96816f)) (q (w 0x48c46d80b70f4d 0x281c2ff85f71cbe 0x34c2e3818b07e6 0x30c42888fd104e) (w 0x261c6618939050a 0xe2c1c6818f032a 0x54c0938177157a 0x273c2c889bf1406)))) (q (q (q (w 0x2f4204bc0970b0a 0x2de2c481550aa6 0x285a061c7390df1 0x34e50388fd1856) (w 0x309c72f846309b9 0x324460a85550dba 0x48e50388fd14de 0x54e09e8b5b16a9)) (q (w 0x6e472589bf0246 0x62e50389390ac6 0x1d5448e81371919 0x1e2c3f987ed1c66) (w 0x63610286f910a6 0x1f1c64d8071065d 0x3f243a98755123a 0x1fb43ed8ae501fe))) (q (q (w 0xecc1de8141026e 0x1be417f853f10a6 0x5043a2818d0426 0x1c61b380050a7e) (w 0x271a0c6c6ed1399 0x199456489470482 0x69e03f8a14831f 0x6ae0c081bb030d)) (q (w 0x1a9a0ddc5431551 0xde20e5c2f309ea 0xed46d441d18ba2 0x91e1a2850083c7) (w 0x9c609f8b391c35 0x80414bc5d91725 0x1fb40e442bf87f2 0xcc56142ff90d6))))) (q (q (q (q (w 0x3b72195c6e31326 0xcbe3a1820d0782 0xbfe3a182ff1b8d 0xd5e2e98a5d1191) (w 0x2b4a1adc3f30889 0x29f21b4c51f08da 0x20fc4cb43738b92 0x2d45b043798f7e)) (q (w 0xe9671688d68733 0x254a1dacf610e61 0x19c405043b79c8e 0xb445818aea8143) (w 0x11e628f8614884f 0xeda128c2511459 0x3af47f64037806e 0xbe417e8648876f))) (q (q (w 0x1aa413583b485f3 0x254a1dac6430c8e 0x27c0a344899d86 0x4fc2b6409f8a8e) (w 0x12ce1f78752828f 0x251c01b83b712ad 0xde4a98db70912 0x2eca179c2f31789)) (q (w 0x19643978a330cea 0x187c35f848b162a 0x12267328846876f 0xeb2267c513099d) (w 0x1cec3b743ad8e0a 0x17b45d044df8402 0x105462c88ee89eb 0x1bbc01b44ff87ce)))) (q (q (q (w 0x1cbc14186d68a03 0x31f42f686b90a62 0x1a545da85a70b6e 0x1f12282cc970df6) (w 0x31fc60f8c9d1786 0x139a290c6b31a9e 0x139e359861f0ce2 0xc8c1a68b431cb9)) (q (w 0xf261e480368a4b 0x6e2282c5051c0d 0xe2c1ea88ab176a 0x1402297c6fb0a02) (w 0x14bc495453f86fa 0x154e1c485008a5f 0x1cfc4bc89cf0a5e 0x141628289c30e8a))) (q (q (w 0x14be4e185b3139d 0x14144e887390e66 0x150c33b8aee8a0b 0xe261c480368b13) (w 0x31f21eac3d5006d 0x2faa2d0c5e30bda 0x14ac25e45a3800e 0x32d2295c58d0b4a)) (q (w 0xdf44b745c9823e 0x277445f88fc8b9b 0x1fc10381f3137e 0x2eba0c1c1830302) (w 0x19cc07c46298bd6 0x281c648872e81f3 0xdac32286a90e32 0x20b442786f9198e)))))) (q (q (q (q (q (w 0x1eb43d989cf144a 0x18b613984511ad2 0x281c317ce4b06dd 0x1e0439c8a250c93) (w 0x60e1038183191a 0x11743c588270299 0x214c42884870b06 0x1ce47d286f9137e)) (q (w 0x81c0c1813d0246 0x6e4080812d11b6 0x25c45c856313ba 0x3e9439c8122829b) (w 0x60e4ee80971172 0x214441388f904a9 0x281a339c7390df2 0xdbc6f7826b1c16))) (q (q (w 0x1e045f58a251442 0x5146b48b5513e6 0x26fc0a2847c8d5f 0x11f64ee82070d5e) (w 0x1922358c0f917d5 0x28a45f58a2507fe 0x224c09e81f90f02 0x192610d822d11fa)) (q (w 0xdbc37c8e4b1ae5 0x1e043c48a2510a2 0x2d3c5e446cd962e 0x27cc40284910f6e) (w 0xac40e862d1796 0x60c650801d0052 0x23f46068bf3137e 0x5140a0813d139e)))) (q (q (q (w 0x236c09689a906ba 0x277404b88b90422 0x277404b88b90d9a 0x31ca014c89317d6) (w 0xd3421f418398ea 0x236c3248c8b0052 0x25c45c85cd012a 0x104406940299272)) (q (w 0x19c46ad40d38812 0x364c0dc44918c3e 0x3d7c4f980d30922 0x214c42387db1482) (w 0xf9c04b88b90df2 0x26fc199889281a7 0x6145aa8d7d00ce 0x23f409e81fd1452))) (q (q (w 0x1ce45038409082a 0x22e446d864901a6 0x277401483e7012e 0xa604a89390b9a) (w 0x224a069c4910821 0x16d40144333869a 0x9cc709402991b6 0x19266058c6c8c5b)) (q (w 0x1bb4033807f03ad 0x292c2ef87391472 0x397a0ebca07027a 0x16042d285b1174a) (w 0x158c5f981b88d9b 0x165c07a80188e0b 0x17240b8856f0022 0x25c5f88db10af2))))) (q (q (q (q (w 0x12a472f40f58a96 0x152c2c085a50b62 0x28a41ff818a8e33 0x6e407c89bf16aa) (w 0x4f42b1871913ba 0x25c45c88fd03e6 0x1c6649c85cd0052 0x1d3635786b1137d)) (q (w 0x2e5c39747539272 0x27743248c0b087e 0x1c644e781d70ea6 0x25c45c88fd03e6) (w 0x192649c85cd0052 0x35a44df8bd308f9 0x5342e4447d939e 0x54c38cc9bf0e0a))) (q (q (w 0x9cc23e86cd13ba 0x23f40f9864913e6 0x25401480971172 0x1c120a9c9390b9a) (w 0x2d540c089bf0202 0x192604b88b91452 0x4f432486cd13b9 0x1b3604b88b911fa)) (q (w 0x26fc2a2858d0c39 0x277403f88931816 0x28a43a9808103f2 0x273c23e81d713e6) (w 0x7cc0a983e70d9a 0x22e449c88fd027a 0xa42e68095012e 0x352c2d28bee82a7)))) (q (q (q (w 0x61403f89bf0b1a 0x7e60a283e71452 0xf5c7ec82e70639 0x1cbc39685550d7e) (w 0x9ac235871b140e 0xdbc6ba861f0df2 0x2fac5128a2110a2 0x171c3c087891452)) (q (w 0x26fc03f8a39030a 0x5140a981f90d62 0xa423e89f3139e 0x25c45c85cd012a) (w 0x13ec4d741f99272 0x22e423e89f31cbe 0x1546e642e7812e 0x28fc0ba826104ca))) (q (q (w 0x132c44f81eb01ee 0x34c06785330bde 0x14cc30e855b135e 0x54c0db83670bde) (w 0x173404a847d13e6 0x7e410188931272 0x34e04b88b90052 0x25406985a505cd)) (q (w 0x34e01489390b9a 0x34c4ee82070e99 0x24e44e7847d13e6 0x173404a80971172) (w 0x1ce45c940d38052 0x171c64883e702eb 0x160c2e48a85029a 0x22e44ee81d50e0a))))))) (q (q (q (q (q (q (w 0x2fec5aa414d812e 0x3e9442981090f16 0x81c39c8673050a 0x1e04512862e83f3) (w 0x327426742e796aa 0xb9c09981ed0afe 0x7e450384151922 0x81c0dc814d137e)) (q (w 0x22e44d489fb13ba 0x152c2b181d5012e 0x20742e48b90863b 0x2fac314816502d6) (w 0x24e40a980d3063a 0x34e01485cd012a 0x2cdc30c8e0d0a55 0x169422e85b10b92))) (q (q (w 0x3d20a9c58117e6 0x9cc2f489f3076e 0x28941ff8cc7140e 0x26fc3cc87811452) (w 0x16041138a5502a6 0x22e41b384290c0e 0x30c0c540f5812e 0x3d44ee8237029a)) (q (w 0x7c40db80971172 0xa40698beb0872 0x36449c85cd012a 0x25c45c8079191e) (w 0x30e49c80d303e2 0xffc50382e70e31 0x88c4ee88fd0c92 0x22e406188930466)))) (q (q (q (w 0x2fac21c81f1012e 0x24e42e6809501a6 0x26fc0fc81228187 0x23f452a8227029a) (w 0x27ec21480c3027a 0x7c404b88b91352 0xa40698beb0872 0x30e49c85cd012a)) (q (w 0x277452a852103ad 0x27cc07c89bf0d5e 0x2fac06189cf08fa 0xa406981f10872) (w 0x24e42e68429012a 0xa650180971172 0x308a061c7431651 0x57c68b40d38bf2))) (q (q (w 0xdbc5138da681b3 0x2fec2e540f5828a 0x48e2e88aae81f3 0xc2a0a6c0791935) (w 0xc04356827715e2 0x120c25d415387fa 0xffc2ec895c8317 0x160c2bd41d7827a)) (q (w 0xb9e2fd8e6a846f 0x7960f4851703c9 0x3982180c37d006d 0x13c4353430b8bd2) (w 0xdf62d98bea863b 0x14021dbc6eb1cbd 0xd9c37583d78b9a 0x112425d447d8b66))))) (q (q (q (q (w 0x120e0b781671826 0x26fa290c6a9111d 0x310c01b452b8dd6 0xa1c06483208a8b) (w 0xc8604b88b88193 0x1c822bdcb370afd 0x9c28245cd8e72 0x186600389c68bdf)) (q (w 0x2712314c0071385 0x2c0436c462f800e 0x100c1d88fdc8c93 0x19ce2fb8f688763) (w 0x242a2b6cafd0ad9 0x120a358c6bf0916 0x6e401b4483806a 0x23f40fe8b548d9b))) (q (q (w 0x6d40e94705937e 0x16e42d480128e33 0xd5408f83648b53 0x1d4e1ed82dc8e9b) (w 0x1fac38582db0869 0xefc3c1878910b6 0x78e1f481e28eb3 0x2a3b7ca411a25)) (q (w 0x15c58d400b8d7e 0x1e9e0ad8c5e8eff 0x17641ff81f71725 0x1eb610e8ec08f57) (w 0x22f20e0c1990381 0x1f162198acd041a 0x7aa3e3c5c1119d 0x2eb20f5c0cd0846)))) (q (q (q (w 0x108e0f581d3016a 0x1f523efc1451a71 0xf0446747d59f9a 0xb9405e483992f2) (w 0x2fa241fc0e501be 0xd92427c2050782 0x1ca451986e1164a 0x274c0dc892e90eb)) (q (w 0x3163b880c48373 0x3ae23b8c26b1975 0xeac1d6487d8d7e 0xeb609e87048757) (w 0x220a447c7351c81 0x279245fcfc90282 0x303c308490b8fda 0xffc5738eaa925f))) (q (q (w 0x105464e49478bb2 0x254e1028e7a929f 0x25560b2816b101d 0x34fa259c3e90965) (w 0x2c9c77d4957848e 0xf4c01b487b90f6 0x34ac2f98e689333 0x26ee75e81151d8e)) (q (w 0x16942d88ea31cd1 0x126e21488e10936 0x161a4c8c991092d 0x81c52f45878a96) (w 0x144456b49cb8ba2 0x152c7cf85f9143e 0x193c49b80071256 0x279649b893b13b3)))))) (q (q (q (q (q (w 0x24dc39f89bb1271 0x267c69889389377 0x160c4dd86f90dd6 0x1bac5c64a0b926e) (w 0x282c50ac92b1423 0x284449b4a0b926e 0x287e50a8936942f 0x202a51ec6eb126d)) (q (w 0x6140818e871806 0x238409e81790302 0x23e451e89390fba 0x26ec44e8929040e) (w 0x209c50f85850b06 0x282c42988510f16 0x24ec499892513ca 0x26ee2e0864e8fbb))) (q (q (w 0x1f763ee89371182 0x24dc3278fa31f3d 0x17fc7a349e59242 0x287e2ff8e5a9417) (w 0x279251ec6df0ac1 0xe423eec93b0fba 0x28521c8c43f07a6 0x1f7449689370b02)) (q (w 0xf4e49d893713b2 0x1ccc2c68a4b0935 0x24841e9892b171a 0xdf223ec93708fa) (w 0x11f4092893701fa 0x3f45f8891a824b 0x11f649b8a15126e 0x201c46f80fd1235)))) (q (q (q (w 0x162c01a84c3011a 0x143c32d852d126e 0x120c51a449b88fa 0x75c490854b0b06) (w 0x17ec470849b113a 0x24dc092892d0e72 0x143c32d852d07a6 0x11f649b8a1508fa)) (q (w 0x49449687390e45 0x211c52083d3126e 0x126e29f89208907 0x176449b848307fe) (w 0x1be41e98125125a 0x49449689370e72 0x1e9a23ec47d07a6 0x11f44708a1508fe))) (q (q (w 0x201a23ec9370b22 0x347c542857d02ca 0x24ac2fd847f0b06 0x24dc28088e1142e) (w 0x11fc0eb849a88ff 0x24b439c847d113a 0x4961e98937024a 0x49449b8f9f0c9d)) (q (w 0x11f60b2857c824b 0x11fe4cf8a9f1ef1 0x353440382c712ad 0x3f22241c8110432) (w 0xbe6222843305f2 0xb2c25389ff0365 0xa440cc801f120e 0xe540f78fc904d6))))) (q (q (q (q (w 0x1fc417c83e707ee 0x30743dc87bf1016 0x2494491821311f2 0x13dc26981771266) (w 0x211c41688530fda 0x1be442888271006 0x66646089310e72 0x120c0cc822316c5)) (q (w 0x1234283851310f6 0x5b4735846b0916 0x1ce437c88511006 0x2920ccc54b0bf6) (w 0x34ba17cc0e51a7e 0x2d45ae80dd00b2 0x176426f40dd899e 0x126e4138e828907))) (q (q (w 0x193a261c67714a1 0x4b401b44df8b66 0x14062db8e68825b 0xf4c2d987331271) (w 0x169c75e85008c9f 0x1d0439d89391276 0x3f647244501926e 0x28a43cc47dd8d2a)) (q (w 0x248a403c13d07fe 0x140649b85010c9e 0x1ccc327c3d31245 0x1404495487b8e82) (w 0x24dc43d8939004e 0x1d1439c864e8a03 0x1caa280c501125a 0x24da327c6bb1bae)))) (q (q (q (w 0x17f467e45018a02 0x237e2e7847890f7 0x3172483c8270581 0x246e6e883f90bb2) (w 0x249626985f31bc1 0x15521aac355006d 0x1c4fd49d98842 0x9cc24486f893cb)) (q (w 0x11c4331886e8913 0xe2e1c5803690df 0x27fe102810b1f95 0x323250ac3630579) (w 0xf7401b4a179662 0x97e12f803687bb 0xda1e8c3d1006d 0xd9401b4127824e))) (q (q (w 0x28fe521803686cb 0xda098c35d0261 0x47c01b41298252 0x4be0978036823f) (w 0xda1b1c363006d 0xdfc01b438d871a 0xe061c0803686ff 0xda1a8c351006d)) (q (w 0xf3401b435386a6 0xf3e1e78036879b 0xda12dc25b006d 0x99401b426184c2) (w 0x99e1ae826684cb 0xda1b0c361006d 0xf7c01b43e187c2 0x290e58f803687bf))))))))) (q (q (q (q (q (q (q (q (w 0xda528cbb7006d 0x2b7c01b470d8e1a 0x2976606803694a7 0xda52fcc35006d) (w 0x3bc401b4a9d99a2 0x2af66358036955f 0xda2cbc597006d 0x346401b4a4f949e)) (q (w 0x2b366878036958b 0xda08bc117006d 0x362401b4ad39bda 0x264e1ae899295af) (w 0xda56fcd1f006d 0x321c01b4ae7999a 0x22d645a803695d7 0xda577ce75006d))) (q (q (w 0x376c01b411b8236 0x2c065d6803695fb 0xda350c35d0d41 0x3a1401b4b059c2a) (w 0x118623080369627 0x238a58aced7006d 0x34dc01b48e386ba 0x8e01180369637)) (q (w 0x28ea584cb09006d 0x354c01b4a3b86ba 0x21761ae885c963b 0x3372383c707006d) (w 0x90401b4b1f86ba 0x137626e80368483 0x18121d3c3a7006d 0x195401b460586ba)))) (q (q (q (w 0x2c9e1ae8cc08cab 0xcaa04bc097006d 0xc8401b432b86ba 0x1d363a680368643) (w 0x24022e4c5c9006d 0xa401b435d86ba 0x124624880368053 0xda211c423006d)) (q (w 0x6e401b487590ea 0xde50a80368373 0x20a2273c4e7138d 0x1352480c16902c6) (w 0x18e2136c36f04da 0xdbe34b86db09d2 0x9141b583fb04d9 0xd4c37442458492))) (q (q (w 0xf341b2426d8e06 0x3aa41e443cd86a6 0x13564168c2c87f7 0x108e21181eb1485) (w 0x13a62cc84eb1195 0x30da50ac27317d1 0x3e62594c54b0b06 0xe745014b438206)) (q (w 0x1e6c3c5882b1c6a 0x1ef21cecb43134a 0xc943b680ad1b5e 0xe7442586a30fe6) (w 0xdfc49b82c915e6 0x1e2c3f6820513ee 0x216c385882b0f2a 0x38d41e087431046))))) (q (q (q (q (w 0x2b637980c312da 0x175a061cd2d1ac5 0xedc42a476d8dde 0x16cc2d285b10b0e) (w 0x1c042f98728876f 0x2d3e33186f88b0f 0x25ec4d98f2313b9 0x273c16f896e96af)) (q (w 0x258a5adc9dd11fa 0x16cc4bd8b5d8a7e 0x1bbc0144b6196b6 0x25bc4c3838316c7) (w 0x10041fe8b61000e 0x90436643fd87ee 0x2d862f48bd88803 0x116c34b867b0c61))) (q (q (w 0x162c0af819688b7 0x141437c458b811a 0x19fc12d863896e3 0x2e2633d8dac8cff) (w 0x299a5c6c54f05b9 0x1cf422284031096 0x139c5644a67841a 0x2da2273c92b0cca)) (q (w 0xebc6d04ac986aa 0x273241cc839139e 0x1bbc1c54b698dd6 0x2e464bc89cd171f) (w 0x31f40fe85f711dd 0x14742a08ddd0c2a 0x154c4bc4b978b8e 0x14145a0872e973b)))) (q (q (q (w 0x196c5b88851104e 0x81c1c888ce9743 0x1f6c27f8ba103e2 0x22ac4b08b7110a6) (w 0x2faa1c8c6d90cb6 0x1cbc2d086970d36 0x13fc1c889c30dae 0x25845b888530fb6)) (q (w 0xe4636c865b1156 0x23bc415878b1af9 0x31f410885f70c2a 0x14742a38539110e) (w 0x352444344ff8b8e 0xa144288827172e 0x377428284ff1362 0x14f42d044ff8b8e))) (q (q (w 0x13fe39784ff1386 0x1f7c27380ab16e1 0x13fc1f384150826 0x2ae49588ab12c2) (w 0x139c4e38cb70a49 0x258428283391a9e 0x2ac1c844139256 0xe92055c8ab0826)) (q (w 0x233c44387f300f2 0x10fc637890f03e2 0x105405486ef0792 0x4dc3c587b7105a) (w 0x214c42387df0282 0x139c1398b711c26 0x1aa435986bb138e 0x2e7449584130156)))))) (q (q (q (q (q (w 0x22ac4bc898f12c2 0x14fc4bc40a99722 0x2732054c9cd0152 0x19bc0fc40ab992e) (w 0x35442c8886483f3 0x13ac2e243919206 0x13ac296841a874b 0xe46481854d0722)) (q (w 0x131425d808d0891 0x2aac48189a68827 0x1d8a262c5910722 0x16ac2eb44e78292) (w 0x13ac52884c5002e 0x2aac33d84130a5a 0x117448185910722 0x7c44c881fe8827))) (q (q (w 0x29443778412898b 0xe4622e85910722 0x17147c786950b3d 0x104c2d5876c8827) (w 0x12ec27585430a5a 0x104a27fc67b08ba 0x19ec2de85258b56 0x16cc31440fd81fa)) (q (w 0x16866038ace8b3f 0x264018832b1971 0xad4133403188ba 0xedc07e85d68133) (w 0x26436a40fd8dde 0xf42888ed91c56 0x1a547df88e318a6 0x11743b685ab12e6)))) (q (q (q (w 0xe4445b84ff0cf6 0xf607e86ef139a 0x117401e8cef0bad 0x229c2e2403d8dde) (w 0xd74371808f08b6 0x2c9c3028cb912e6 0xe4422e803d001e 0x14b46e5403d8cf6)) (q (w 0x153c20d89930896 0x62a04cc67b08ba 0x28a07ec0170a5a 0x12ec5618547056e) (w 0x474224844d0982 0x3f41c880991972 0x19ec01e85bf0b5a 0xc45c4409988ba))) (q (q (w 0x117401e85ad0132 0x118426840318cf6 0x16b4371841b01fa 0x19ec09685bf1972) (w 0xf622e80310e0e 0x134425d85430825 0x1c1c33d8449099a 0x26601e845d0062)) (q (w 0x28e07e85390eb5 0x3f623086e3149d 0x3f422e80a30131 0x25204cc67b0062) (w 0x4764b580a38dd6 0x18e20c5c6eb12dd 0xc433d8cb906c6 0x99e04c854d08ba))))) (q (q (q (q (w 0x53215ac4c50239 0x22244968f7d0406 0x277a0a6c2b511a2 0x281a15ac9dd0e66) (w 0xad615a87390e7e 0x53628e8d6b029a 0x28141038735145d 0x236445b8a0313b6)) (q (w 0x1b24394814d139a 0x134c01e839104ce 0x32e408085ab0b4a 0x1d6c2a3859b0b3a) (w 0x3f426b8db10c3e 0xc42cc87070cf6 0x11ac04c854d08ba 0x2d2c3ef8960829b))) (q (q (w 0x19fc367803684cf 0x1d6c02c8063029a 0x32e438380fd09ae 0x19ec01880990a9a) (w 0x174468a403788ba 0x276c50282070e6a 0x273446c88b71406 0x7fc444414d8722)) (q (w 0x7fe0f881e71c76 0x326c3c58d231ef9 0xad40ff82b7830e 0xf41c8814d1ad6) (w 0x167408085ab0b4a 0x36c430f85470a3a 0x153465c875b0b32 0x14c02a808f00ce)))) (q (q (q (w 0x26426b80370982 0xc4383867b01fa 0x1d044bd414d88ba 0x9846138cc313ba) (w 0xadc39486c90c72 0xade28e8d6b03fe 0x174c3968c211309 0x20ac30b860f0e86)) (q (w 0x22440ff8e0f0f16 0x223445b8a0313b6 0x14c0a682b7139a 0x1304033808f00aa) (w 0xe4430f8db1006e 0x4042d585a5007a 0x166c2ce85991972 0x1d6c2a3851d0a9a))) (q (q (w 0x1c1c07e809909ae 0xde22e867b0062 0x32e401b83631585 0x19ec01880990a9a) (w 0x1cfc0148cc28063 0xba2014c11d0dde 0xde1c88d830b5a 0xdc10886eb1125)) (q (w 0x14e42a3851d0052 0x16ac63e40298a5a 0xc42c18029000e 0x22e2014c52d0a72) (w 0x170429240378ad2 0x22ac1088886807b 0x19fa01bc037000e 0xdc58840998dde))))))) (q (q (q (q (q (q (w 0xc42c185470dd6 0x51476f40378722 0x25bc4e788b9057a 0x19fc1bf8cef0d9e) (w 0x20ac3ed86ef04b6 0x19ec1c8845d006e 0xc42c180290972 0x154c4c340378dd6)) (q (w 0xdc2828745000e 0xc42c186eb0052 0x153c2a6841a8053 0x3f63148e04806f) (w 0x1634014811d8b06 0x163408e40298062 0x23c7ad411d8062 0xdea0ffc4d1029b))) (q (q (w 0xade25f805700aa 0x146c5b780d505a1 0x29e206ac6b90bfe 0x98431c42e980c2) (w 0x2543b4432b8d32 0x174434a87390dd6 0xe4434a811d1ad6 0x160c34a8e0686bb)) (q (w 0xd7470343638062 0xd7634a80310b06 0x27cc1568389130d 0x1bac45c86ef15fa) (w 0x117434a835d06c6 0x2641aec11d0722 0x3bb4323409988ba 0x211c3db882d0546)))) (q (q (q (w 0x199413986f910a6 0x12221b1c92b138e 0x1bac4f944138cca 0x122639c84130837) (w 0x49449882ad1245 0x1c6b580070912 0x18e4121809906c6 0x117439c835d1c92)) (q (w 0xc42c1867b0722 0x34d204cc11d0052 0x49649d88e11416 0x1bac04a8b6301b5) (w 0x1c08e83911ad6 0x1b4428a803c81b7 0x117434a85bd1536 0xd76018858d0cf6))) (q (q (w 0x2644e880291c0e 0x36c1b1c0310b06 0x122637588fc81b7 0x12fa260c6b91771) (w 0x160c0e7864d0572 0x19ec014814d0062 0x35a15cc45d01b6 0x53404f851b0636)) (q (w 0x12d415c845d0cf6 0x39bc35c80290062 0x27e22e80db148e 0x130404f8e9f097d) (w 0xa40188583029a 0x117430f86dd01b6 0x31246b5409f8cf6 0x10247378cc30912))))) (q (q (q (q (w 0x261a06bc00707ce 0x1bac2cc8eb7184e 0x117406d8a47000e 0xd8c767809f1f1e) (w 0x154c661414d823a 0x47406d8007029a 0x3e3c2aa848906c6 0x35c0038ecf013e)) (q (w 0x47406d8a4706c6 0x96a04fc45d0722 0x36c04f80d78dde 0xd8c00380991c42) (w 0x19ec06b8ac2813f 0x62a04fc09f01b6 0x27c2c18961000e 0x20ec37c40d78062))) (q (q (w 0x22e44e78095130e 0x36e5c38e210dd6 0x191415086a916c9 0x240474c839504d6) (w 0x120c3db882d11de 0x199437c8853108e 0x90c13282571256 0x33bc00388f70c32)) (q (w 0xdfc5c380db0d2a 0xe4406b82410a7e 0xc408e80290b06 0x117433d86ef0656) (w 0x354174881c81af 0x1bac47e8e5f1022 0x2c74230859b0b8a 0xd4401885570b1a)))) (q (q (q (w 0x117433d832b083e 0xa406b835d0dde 0x73421140db8d2e 0x15546cb85c50b8e) (w 0x22e447e88930426 0xebc63d870b16f6 0x1b743138125157a 0x1c542c688c901b6)) (q (w 0x216c42987ed1986 0x381c42888271092 0xdfc195841f0a7e 0x35c014835d0ab6) (w 0xc42c1811d0dde 0x1a4422e83910cf6 0x1bac4c340db8d2e 0xd7429f80db024b))) (q (q (w 0x3e3a06dc0d70052 0x2c042df85ad1d96 0x15941da414d8dba 0x23f46cb8ee10b8e) (w 0x261c4f984b70426 0x99437588b9012a 0x209c70380db0c72 0x211c428878b105a)) (q (w 0x19ec195841f10a6 0xdfc2c1824108ba 0x1bbc29f8cc30722 0xa406b835d023a) (w 0x28c37c40958062 0x14fc1bf8cc3012a 0x35c1ae86ef023a 0xd740c540958052)))))) (q (q (q (q (q (w 0x35c04f80950052 0x73c35c8cd88053 0x27e17482b6812b 0x1c8a04ac095092d) (w 0x107c74c82571aaa 0x2f5447d40a387ce 0x101474c8a05130a 0x126452c809f083e)) (q (w 0xa44e6845d0656 0x2b0c37280310b06 0x312447d40d78cf6 0x1d0c0e88a051cde) (w 0x2f044ae40db87ce 0x10242088a051aaa 0x276c1f380db130a 0x117433d832b0b1a))) (q (q (w 0x160c4e6896d028a 0x1264018802914b2 0x39411682f2839f 0x22c25f805d01c2) (w 0x9cc07a8891069a 0x126452c8389126e 0x160c4e6858d13b6 0x27c433d845d0c72)) (q (w 0xc44b6800f1f72 0xd5c47d42a18052 0x5c25f855508d6 0x28141c981ff011e) (w 0xa844c2874303a2 0x35c4b68145039e 0x29641c88015001e 0x27342c689db0932)))) (q (q (q (w 0x3b3c01885830052 0x232a047c67b08ba 0x23ec04a855501aa 0x74406d865f140a) (w 0x23ea04ac743139a 0x2b5c4138ead1192 0xebc3858c7b10be 0x1d0c38489a70e9a)) (q (w 0x28142aa85c481ab 0x22442e888fb18c2 0x184446483e70646 0x209c218843516f6) (w 0x1c2c430885f0fda 0x440978365075e 0x25b41bf893701aa 0x26143a18213012a))) (q (q (w 0x160c4e6849914b2 0x3b3c7dc87090656 0x23c31c86910dca 0xc42c6802913b6) (w 0x25633d8ac308ba 0x28143548bc11395 0x10dc2cc8bdf0db2 0x266419c88d90b8a)) (q (w 0x35e4ed874d0792 0x3d418f8d3f1121 0x10f421d82730db2 0xe241b289370792) (w 0x25b406b89a7025e 0x296404780950602 0xcac2c689db0932 0x27c4767845d0e12))))) (q (q (q (q (w 0x160c01489cd1f72 0x19ec56186e50062 0x2561ed80ba811f 0x1ca45028bc10245) (w 0x25b40a286dd09d2 0x18e43648583139a 0x126452c88910422 0x14b42c6802913b6)) (q (w 0x19ec561808f0a8e 0x236205dc03108ba 0xb443518101079a 0xc0414389851c1e) (w 0xf9c0c2813306f6 0x1fb43c58a410e46 0x174430a882b1042 0x35e52c80790422))) (q (q (w 0x24da06dc41f0e55 0x35e5e0837f01ae 0x35c18080d51309 0x25405d80db140a) (w 0x14b425c86c91122 0x1a44047851d0a8e 0x2b0c31c86dd0dca 0x27342c689db0932)) (q (w 0xcac01885830052 0xa7a047c45d0cf6 0x261419682a70c7e 0x1edc520871f0602) (w 0x174430a882b1042 0x9044f882431782 0x84428e8583139a 0x224403c858d13b6)))) (q (q (q (w 0x23c12d89370a8e 0x1264018802914b2 0x28142748e60812b 0x117433d832b012a) (w 0x2c7204ac0290a5a 0x197c47d40bb8b36 0x28c04f89a71022 0xd444e688211482)) (q (w 0x29dc1bd40a38e86 0x3a6475688111602 0x23242e888fb140a 0x1d0c10980a30c22) (w 0x2ec2e28301130a 0x276c24c8a590aae 0x1c242c189cd0b1a 0x99404a845b06a2))) (q (q (w 0xc4014832b011e 0x1b42051c45d0cf6 0x3dc72140bb8cf6 0xc4c6b682d1072a) (w 0x269c1b080bb0db6 0xcac0148391013e 0xd44120826508ba 0x25405186270602)) (q (w 0x27e33d808f04b6 0x23ec36d832310ad 0x27c20f8e99140a 0x189c18089850426) (w 0x126452c80950146 0x160c4e6858d13b6 0x23c22e867b0656 0x3ada04ac0290062)))))))) (q (q (q (q (q (q (w 0x261447d809f8e86 0x223c50284091cde 0x2c4a051ca5907ce 0x23ec58086bb08b6) (w 0x117433d832b013e 0x2544b681d1140a 0x126452c8583139a 0xa4018858d13b6)) (q (w 0x117433d832b029a 0x27c47d81d1140a 0x160c4e6809512da 0x126452c858d13b6) (w 0x185a05dc0290062 0x20ac54c870b09c2 0x1e2c3ac83ef10b6 0x1d0c0c286090f06))) (q (q (w 0x1fb45bf40d58426 0x3434325829d1062 0x35403384bf08d6 0x33644f886a904e6) (w 0x78c4fb89a50c3e 0x5143a182131ae2 0x3561e081d1140a 0x842b28aa50ea9)) (q (w 0x1e2c5108e33168a 0x1c2c43088590fda 0x173c06a86310d22 0x236405683c10b8e) (w 0x26943a182130176 0x28c52c814513ee 0x25b4047825b126e 0x117433d832b012a)))) (q (q (q (w 0x16344ed8583139a 0x2b624c80310052 0x171c2e88c271409 0x273422e867b0656) (w 0xa42c689db0b06 0x1e2c7b840bb8062 0x18442b6882b08d6 0x17417980e081ab)) (q (w 0x324c36d864d092e 0x2244033834d097e 0x27340a28da7030a 0x9cc70589f081af) (w 0x35c3c08e6504d6 0x81c06a8bc1140a 0x27340a2867b036e 0x399463f8bc681af))) (q (q (w 0x2c5c50c878108d6 0x2814448821100f2 0x1e60a28bc11c72 0x266403c814501a9) (w 0x2ec13280d711b2 0xcac05180ad130a 0x2544b6845d0cf6 0x2734047825b126e)) (q (w 0x29642c689db0b06 0x1e601880290932 0x35613582731d91 0x1e41088e391121) (w 0x2ec06b88d91332 0x296413280ad130a 0x23c12d89370146 0x19ec195809512da))))) (q (q (q (q (w 0x276c2c189cd08ba 0x126401880290b1a 0x2ec3a1898480f3 0x84428e860f0c2e) (w 0x224458b878b1056 0x96c49b80790a8e 0x2544b68145011e 0x16344ed8583139a)) (q (w 0xc424c802914b2 0x23e79c8a5280f3 0x1b747df852d176a 0x1e450186950c62) (w 0x1e6014867b08ba 0x20ac3b08f031769 0x42c50285d10c22 0x236436e835d040e))) (q (q (w 0x170431882430a5a 0x1a5467780271f7e 0x126452c867b08ba 0xa44e6858d13b6) (w 0x175c03c80310b06 0x1d9a018c0790052 0xf241fd8337019a 0x40c0d540958446)) (q (w 0x13ec73440a38f36 0x2b64cf8f7908fe 0xd9205dc25f06c9 0x149c18340d784c2) (w 0x2b9c0578cd681b7 0x2844056892a81eb 0x147475d82d0815b 0x3e7c056896b04c2)))) (q (q (q (w 0x1b7437086fd1636 0x1a545ed8bb5161a 0xf5426f892d0a02 0x2c8c37786eb1272) (w 0x24b44dd88c1040e 0x3af47cf412389be 0x24aa0d5c93b029b 0x1bac49c8a11029a)) (q (w 0x24e42d580ac829b 0x6647cf40ad8dd6 0x1c4241892111c2 0x53449d80ad0df2) (w 0x140449981231246 0x1bac49c8a111256 0x230426f892d1252 0x28d47cf41239376))) (q (q (w 0x161437589390a96 0x1be424188e102b6 0x227426f892d0a02 0x6ac508892b0246) (w 0x1bac49c8a111256 0x171c2fd829a829b 0x7dc6fe41998a02 0x65c2358eb28357)) (q (w 0x23840ad821f0f4e 0x4645be844f0356 0xf4c7cf81991b66 0x21444918803104e) (w 0x161405686f9029a 0x26ec4608123113a 0x137c49685011252 0x1bac49c8a111256)))))) (q (q (q (q (w 0x2b40188b22815b 0x136c1fc8ce8815b 0x2b605689368233 0xdb2091c33d12a1) (w 0x11120a6c36b009a 0x19bc7a7419993fa 0x460088b74839f 0x7fe4de8d671399)) (q (w 0x232a14dc38f0159 0x6cc70c429d8bc2 0x39417c8b4900aa 0xa863a787e2853f) (w 0x12e04d809d0095 0x7f409e83ff1455 0x1cc3aa83b08137 0x24c04489a680e7))) (q (q (w 0x1ea413d409d815a 0x14a43f784aa84f7 0x1e445442b79016 0x1e64588f8b0cc6) (w 0x1e4120837f1e39 0xae61208a6280f3 0x225c0cccfc90331 0x229407488110eaa)) (q (w 0x212c03780771166 0x225c7b682a305ee 0x32fc408826b0522 0xe9c1328e991086) (w 0x8dc45486ed115e 0x214c44c87ed0f6e 0x228c39d86f90906 0x22b445d82b900f2)))) (w 0x90c6bd88ab0b66 0xdfc056835106ca 0x6f8caa 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2576128490155799620174094440783916),(2,1491011),(3,16979533911),(4,38690090668535231570845721),(5,1148544913673674942),(6,51509329287318229683830175380585627652),(8,819742003801809029),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(15,130868433726703586047631365),(16,1261025489527685125),(17,1062975421308510260),(18,693328631907169929454030012421),(19,16979599447),(20,15369576569),(23,515044718533180521813973803150),(24,1876169),(26,8560262142083443769477),(27,14161658060),(30,9335097462319698526412),(35,886449697400281292996817920007),(36,968374535534575763),(37,9335079406134445023319),(40,129659876868988179732037639),(52,1961803824876260653513014481622999430490919507541960572932),(53,10330568516987066195975),(55,42208120791226604188613997747407061016),(56,2576165633193640785307732891901977),(57,29233155025191528159365936206876821515287971119110),(60,6752192944648556544024),(64,10330568511489306730504),(65,11474451344426015399991),(66,139102047010951),(71,76473265998777562860855348),(74,62871263914440920189247540),(75,138548733771828),(76,1031434824110252087),(77,4685909874124731392020),(78,657605269384003624),(79,4612122915424361177119),(80,1148544913941995703),(81,8296488536912743199085680914571289),(83,900812294652559497),(84,140202094542912),(85,15302574166),(86,1376296),(91,1148541614467260563),(93,6936777507566152359988),(97,65289927296000907242143879),(98,14462598659850004193286),(100,71938096854073946101915783),(101,4422080338314117699579800034803847),(105,1148540514956050552),(106,71939646448099337735315495),(107,8449455560357066211380),(108,8523368657784918974599),(109,106390194929471082820280337),(110,569512871704852527901645709457),(118,28412155085388391460806675),(121,140204712517791),(122,631411987850383259507547480116),(124,21103644608692608973194863281422131204),(125,1148545462288638128),(126,123159664599136),(127,1396185707164606511),(134,7181353014),(136,140202833731774),(137,3568289390562598732611920067987327424508715033),(138,140204712665277),(139,968358592548855860),(140,316951038063907982183596556319),(141,5608481308422950846488),(142,125907571253344),(143,10000425012),(144,1148557007093473463),(145,792320315233451520006277144608),(146,138551350992960),(147,10268876852),(148,86321663090740),(149,8449347462419258081413),(150,10537312308),(151,10000310324),(152,5756068780064155664437),(154,174244678587072917328312570154879308472324),(163,12617996332615759814681),(165,84628017354219986402648089),(166,170428463505415),(167,212945636025492529259076435972),(169,1052357243690982083009507156015),(174,9408974511700622409849),(186,4686017983609760628768),(188,106390194929462836482801695),(193,51510160965147787008143367013698682896),(197,138550679904310),(198,14362124374),(199,529893651369041128993021394985),(204,67132504475162457479154663042536800285),(206,900799098364567561),(211,316941969976499676303992234004),(213,12987084358469325938717),(215,8302007728900203356305),(216,102265185861787),(218,102265185853586),(220,68917036616038603588796441),(221,9408852906268775669913),(222,38690312245655591842996249),(224,10478448724796764299276),(227,467994533489602041545992814728),(228,792320315454780923692930375697),(229,138554371768461),(231,89464975092337560468635655),(232,38388006895679900658098201),(235,4722938493352326455321),(236,130857723076784),(240,8080642276071874658451),(241,38690238206452976041852950),(242,7637807818416556556438),(245,77077212143019243320066193),(252,21103948867120188807617410311779491865),(255,103371053684300245210218518),(261,106390194929471082819985425),(287,77076954032733892203765910),(288,127008962437172),(290,51510160965148391471071185977613787161),(291,12483698833),(293,1148557006019682424),(294,38388006895662306659917849),(295,864796144030818462),(296,402942841365862934822927186514377579749380),(297,1148557008301383839),(298,8032705751524030573694388225458208),(299,17047003262),(300,1049465172316979241),(301,125905424130100),(303,95118829854772),(304,125905692565556),(306,125905155432500),(307,963870386418819095),(310,1148542163887808564),(312,3210048756535586398216),(317,1000363754440829448009365651462),(318,10847144907794660253702),(321,12819341489),(322,1693423836756254761),(325,9408879933364500881543),(331,4722938493352796225567),(332,1035941177416278183),(333,12953264168),(334,8302039254097527931000),(335,168385269386802357258643570699815211529279375812993166),(336,11843386225899132690487),(340,8486403099393105141824),(341,99135717629532080812924953),(342,38387195238940657437827097),(343,255041944922882352690147565590),(344,38388006954235494054682697),(345,140204712779935),(346,1144052858850648185),(347,3657466509564589096996329034108500009781051408),(348,8523220004356625956888),(351,576530577801879583),(352,12987084341975041187857),(353,307041168527758110209454997532),(356,38689205319392536371265568),(358,316938946591958422510832394248),(359,2596329188160407874007276720431124),(360,12483674284),(366,8412688190593211465860),(367,123709488029855),(368,250085952787394322802864758806),(369,36573843402994766131421215),(371,7933045821429597528223),(372,896320791733747847),(373,257515709381291294091886362632),(381,89464975092337560468619289),(383,314474552489409746191140593681),(384,12953509940),(385,12987084358469325938713),(386,1148557006153703544),(388,18135842811238431282331656),(389,1148541614467506348),(398,138554371768492),(400,138546787024920),(405,1044961020786090036),(407,4612122911576070422557),(409,1135013220848730128),(416,77078245336349749439611014),(419,38690312245655589695709206),(424,12282388532),(425,12550823988),(426,12013690932),(427,38689205287870088094146582),(428,1139534965237276850),(429,792320315454780923693266034717),(434,846774597487591476),(436,2596405950115504678759645254516744),(439,1044961021390094500),(441,4722803382067118260256),(444,63473233261627810621236608759038050370),(446,15302664313),(447,12282306612),(448,12282175540),(452,12953395252),(453,12953264180),(454,11342651444),(456,15369576601),(460,7674624745370176069774),(461,99139259480959275338375193),(462,65965373420167668981453241495979270169),(465,1130533811484336284),(466,1135030266031120540),(467,9335083923479846879284),(468,28412966809682178847457300),(469,68312389427991221124948146),(470,46528091514915948631836379312331939865),(475,15101255881),(481,11363433064927097757716),(483,1148557008100139167),(484,106115557081140),(485,9335115465172194959549),(486,842263300809064500),(487,139100906020916),(488,106115557072948),(490,139101174472756),(491,1135013217291935798),(492,257515709381291294091886379016),(493,13825712261),(494,103915459944500),(495,139100905906228),(496,139100905775156),(497,32038674262801896899411984),(509,515044718680813020649050218548),(510,4686031507602916499503),(512,69822218027972258880102425),(513,96718788507646093580116000),(515,124259512238227),(516,140200686117036),(517,8412417925680925843484),(520,106115691282591),(521,38690090803652565368381465),(525,138553901129830),(527,140200551833772),(529,5172564142671518223299024740556852),(531,9408857406568660320428),(535,2535558721303479567159450793091080),(544,80273342496835),(545,46525008308856959690847926311339630600),(546,96718788372538105765789725),(547,108311694327940),(548,109411205955716),(549,116008275722372),(550,124804368744580),(552,89464311009554755215458329),(554,16912416869),(555,1459221259950268420),(560,8560320698774203703348),(564,1026932878649892996),(567,108210962388052655999623236),(569,1860091655303389209),(571,125357748330568),(572,106390194929471083222999072),(573,1139514613868953628),(574,8191327264457341788307),(577,13909417055256641544223),(580,138549069291550),(584,127008962355252),(585,963883583378350214),(586,1035941177416278150),(589,15827882929327721422873),(595,812186592599971412728172576772),(596,8523409190731657134287),(598,440756830163169145189180882972),(601,14352044306644888641580),(609,1148544913673625776),(611,140202162249881),(612,15053020595190753755202),(614,112709740839044),(615,126457260597391),(616,113809252466820),(618,15237479035874883067945),(619,120406322233476),(620,9371981927318366920809),(622,8449626711987856973876),(627,1860034478551121951),(628,122609573937272),(630,130857454641328),(631,127007486189734),(634,1148541614534811808),(636,1612345848116158543),(637,1040457422635385037),(638,886471458323293278057397870624),(641,1144053408204439678),(642,117656402206806),(645,1148536666665394383),(646,7637744768020833730696),(652,80273342496821),(656,14094388902452416946270),(660,262472305868950137102397882384),(661,138551887863880),(663,117656066457686),(667,1035947774888738918),(669,80273342496893),(671,12953510009),(674,1139548157161881652),(682,140202430939295),(691,8486403077402872586264),(695,118761350340756),(697,5829873724570430832665),(701,67103426737417438858125462),(707,140203706245335),(708,1148544913673625793),(709,7933005263191407755399),(715,1026939475719249972),(719,139102583201888),(720,1144052856703164537),(721,15301812311),(724,123708883837061),(740,1134989028707237940),(741,119688342092277903713206338),(742,14093884495994609737790),(747,16912416821),(754,1013432525396369528),(759,139102583267449),(768,14093889002892302229583),(769,11990775497364351410180),(772,18740379517029239962648584),(773,123709958054086),(774,139103656787996),(777,38690312137556003828006943),(780,1139537163924217958),(784,15436906723),(786,9371914363979785339006),(788,1139533865389334624),(790,4058752127205888040982),(791,1139536064412590180),(804,8781695141208057839798),(807,1148555359772344495),(810,81922609283096),(816,316951037252296291032150581273),(825,77077101530108795473338518),(833,1031449124137525401),(836,1148544913673478303),(837,1022615248536987143355796742169),(838,20856405592772658254225414),(839,62644372528673860516952405680494739481),(841,1639370194458083372),(846,67103020796430335752749201),(848,626467786025566774629265080373),(849,96718788498638893922623505),(851,1135037413527748780),(855,41873197185626511971852434978646523929),(856,1148544913069760719),(865,591805161882311353947127013526),(867,1144045712428351662),(870,8412152194057900466201),(895,6936696433976968110220),(898,5679698671254388260722213331869718),(899,118760410341428),(902,118210654576692),(907,76473118285205137123434641),(908,465521675725584822268471689356),(910,139102852333688),(914,9298194951023394496617),(932,1751936540138848260),(933,11437553313091718209561),(934,103365100068916),(936,3579060201952221798408),(937,68916741657342890353074324),(938,1823994134176776196),(939,2150098845719558013830939430526982),(940,10367646698900910612512),(942,31435871731111196889497625),(943,15237582628563527934014),(946,1769972931565568044),(949,2150158270771006118234128973406212),(951,15237587135462763929655),(952,1148545463832068135),(953,1062972121566273712),(954,3547409),(955,69823435981488475943780484),(956,19949194611137382822494212),(957,10330613570575056158737),(958,1013430327178879126),(959,8781690626611434561671),(962,3449113),(964,3514649),(965,3547417),(966,3350811),(968,3416349),(970,3547421),(971,3383583),(972,10330505459994743455761),(975,140203236532443),(977,3350821),(978,262474118076930293647676858374),(979,7969961827575153287321),(981,4722938493352326455325),(982,7674561691126296838279),(984,13023869716791220813832),(985,3481897),(987,3547433),(988,14352044320389790793794),(989,7010587004609114660999),(990,1783483730447679532),(991,14942340130748496445506),(992,1819512527466643500),(993,1842030525603495980),(994,6490762309373778619293879346118704),(995,139102582915100),(996,17613609744133712665672854680073576454),(998,84628017435291377369079833),(999,3449141),(1000,316944085707396009139298893832),(1001,1337638912679927846),(1002,38690312137559852118704153),(1005,3547447),(1006,1139537714687459534),(1008,96718751587136349269131295),(1014,3547457),(1017,10330361346456203501573),(1018,3318085),(1020,684615319523917848),(1021,80273342496875),(1023,3449161),(1024,3481929),(1025,3514697),(1027,38386088245114261773426705),(1028,1026900988382969956),(1029,14610298737421724516418),(1030,900800198816596040),(1031,864771401797632064),(1032,100615985537171),(1033,227055460081686),(1034,3449175),(1036,3514711),(1038,1134987379439861884),(1039,1143994578694602878),(1042,62871669679760696973426833),(1043,3514721),(1044,963850593599782998),(1046,3383655),(1047,3481959),(1049,32947139744644019507281964),(1051,819735405523927094),(1052,77077470573094252705398845),(1054,1035908187637710950),(1055,515044717463179285298995593348),(1057,684627416702812184),(1058,1008886589873487968),(1061,96718788228411921164140573),(1062,12130544221903226470881691335905116169),(1063,38388006751547118584045593),(1066,15101182072),(1069,3416445),(1070,851272699623800885),(1073,1026930674324283433),(1075,16980230240),(1078,106113140719670),(1079,38690090803652566576455705),(1082,5172603778817996118925760821100596),(1083,711647910324084761),(1084,99135754459968181027012613),(1085,140202162356383),(1086,1148557008704299215),(1089,8215069157966257656968425051930630),(1090,900803498021822473),(1093,1026900988382969977),(1098,3568293473950372967271813847542449038474518534),(1101,15237582618668124790857),(1103,8301967182756440096913),(1106,548888),(1114,106106496385048),(1119,25577460692159741781977912399438903222636397125650),(1121,972895730300821651),(1124,12987084341975980711967),(1125,119860593524856),(1131,6004316231099598000573751083728900),(1135,106390194929467234932301856),(1141,711649014467035166),(1147,1139528366354800704),(1148,12987084341975309688864),(1154,1013431976445812881),(1155,15827882929326312136721),(1156,127557309030589),(1157,15975740625734406209568),(1158,4685909879623765975069),(1159,1148524020469325969),(1160,11806488233050628382752),(1161,9408974512256620175567),(1162,8523251546600273862791),(1163,76170591709399203657646216),(1164,539806844418294389203784573063),(1165,38690312137547757826334745),(1166,14942159953224739758086),(1167,4095636594410358423596),(1170,9408875425917187055816),(1171,116011832492164),(1175,38690312196112147450150944),(1178,1148539963723473053),(1182,67102135271649454511538321),(1183,38689205287875036433350678),(1184,36573843402994766265679897),(1185,238048428613654),(1186,8523427196324475748404),(1187,38690312137556003827998745),(1188,3209981187697835974676),(1189,207264250781718),(1190,106391228194855883369013279),(1191,1148544913472233631),(1192,38690090808144070837764128),(1193,702640711069343769),(1194,7932964730244871258176),(1195,7674683292164526555269),(1197,569519521424225367597751271558),(1198,4722938491703528972310),(1204,38689205224816941847445521),(1205,4722911475605671903264),(1210,1071984270032773325),(1217,3800358072195683131399),(1222,1148541615004549255),(1226,15200585531234789654536),(1227,115465919366389619713884238),(1228,106115556941876),(1229,1076479072627450006),(1230,77078356052838589796892830),(1231,1035937876733272169),(1232,54500457445390403898905619738776354820),(1233,1144014365272825887),(1235,80273342496888),(1237,1144052852475240513),(1239,138553766936697),(1259,62644372528673860516952405679890702344),(1260,140202430881951),(1266,68177841971287),(1271,7121127828872801714200),(1276,38689205224816944196427793),(1278,14905541226988472623148),(1279,792374717153412948367394447385),(1280,10920940888539839766533),(1284,9298194966416557285481),(1286,1540287703718486089),(1287,16979525660),(1289,2892057),(1290,314474552710671593135073992736),(1291,3894608919883468568205301314142228),(1292,28412966809682178847457288),(1293,11437274089914821238809),(1294,12618009843414641926169),(1295,77076658808251026444042385),(1296,3383639),(1297,31133308234815862091358230),(1298,3383607),(1299,2547993),(1300,154485544902678),(1302,89464348038143194538647559),(1304,140204712640632),(1305,140203706269907),(1306,972895731106570390),(1307,154487692648470),(1308,3468379716618840883208),(1309,1139537709519003701),(1310,138003206406292),(1311,56825417196149820548546612),(1312,3383679),(1313,103915527053364),(1314,689133764974657566),(1316,8449613206687204286623),(1317,576530577130709023),(1318,1013428127551529110),(1319,972892981722914868),(1320,972892981387534388),(1321,139100905914420),(1322,9297884160865784561694),(1323,285858029665067579526360389445208648955320818343460908),(1324,119305065267224),(1325,84120693112872),(1326,968361341596360756),(1327,1148557008100057140),(1328,316951037510550711912844738592),(1329,125354527105048),(1330,1396172513025007638),(1331,3568292112821534100119627774984186879459794973),(1332,1148544913472061599),(1333,119307280056392),(1334,64987179143083960426365063),(1335,76171550976138523995766814),(1336,1148555358362935455),(1337,140201625510047),(1338,1139538264443338948),(1341,626464762382658490173450535057),(1342,4722803383716385701920),(1343,2892097),(1344,8322375776),(1345,140204713017532),(1346,8191327264457543114887),(1347,14093889002891697987639),(1348,968384434159108228),(1349,8486529217774857560160),(1350,93998705134287252797775901),(1351,176475777458214),(1352,57429843203460139597349006),(1353,84122639728692),(1354,139104060145843),(1355,1062963875161890992),(1356,262470492037476332793191841836),(1358,140204712501300),(1359,127008962699471),(1360,105015844151461),(1361,3416373),(1363,1135012671898640540),(1364,9408852906269245431961),(1366,38386604821521011883319304),(1367,1148557007630098484),(1368,968358042658701342),(1369,38690311993429820635922464),(1370,8486403093895547002934),(1371,140204712927439),(1372,125354527137816),(1373,1396185707835744294),(1374,58035376073968822730784820),(1375,4219253766397522424581977686638737),(1376,96718788498638894191026193),(1378,4624854908890749959165362425724980),(1379,711652310518341665),(1380,5866771763054439981108),(1381,96718788507646093647142937),(1382,1148557006153965620),(1384,316944085707396009139433111560),(1385,1148557008569606196),(1386,589330793588271916898956222505),(1387,84672462872628),(1388,4722938491703528972326),(1389,12618036865012607426579),(1390,15237474523478155927583),(1391,118210989957172),(1392,3449129),(1393,1540300898059345990),(1394,96718788507646094117044256),(1395,9408636702147627589684),(1396,5152281742740121736583994464714894),(1397,109411407282228),(1398,2810167),(1399,77078356052838589326934068),(1400,13208337187765825708079),(1401,38689205319392536505581600),(1402,12987070831177568362528),(1403,77078282337941882249027756),(1404,8781695134059420057773),(1405,130857454665901),(1407,77078319204407881947021516),(1408,9408623198495705374772),(1409,140204578291884),(1410,9335097462319832473652),(1411,1071984268556165296),(1412,76473007244405440105750580),(1413,257515709381291302889053274120),(1414,139103590383803),(1415,1261090910939324424),(1418,1139536614974103604),(1420,1017933926738911410),(1421,71335072983965762107768884),(1423,4624924243205537070981360095625269),(1424,1139538264443338916),(1426,8597155631330307121300),(1428,140202162643145),(1429,38689205256323997297180680),(1430,3210048738393241862152),(1431,19647073881740212246355976),(1432,864776896871931929),(1433,869299194304913553),(1434,84628017435285879810891796),(1435,981902929958609095),(1436,154487222747158),(1437,12987084341976450179097),(1438,56829324605287432133439569433671221335),(1439,1148548761561579679),(1440,1585389672971640864),(1441,3468379716619109343251),(1442,10330424401798990340103),(1443,140204713033918),(1444,900812294652584073),(1446,8486484173537817460935),(1447,1693423836756500553),(1448,1044961022799282309),(1449,2596329188160407874007276921757718),(1450,10330505466592283009046),(1451,67706782432692284393324608),(1452,9408879935014238273736),(1453,9297717512285737893918),(1454,1008912427524030518),(1455,316941969976562748141802356758),(1456,9408852906269715587232),(1459,89464237222577360865640473),(1460,14362320982),(1461,1148544912062988454),(1462,9408852906269715611783),(1463,1148548761762881695),(1465,38689205256342141722296352),(1467,8302007728900068868255),(1468,122060287959190),(1469,96718788372538105631416337),(1470,118761685811348),(1471,96718788498638894392385561),(1472,42207532655818064186526380050776989832),(1473,1337586683192967176),(1474,89464347903039054343880729),(1475,139650862686305),(1477,7674633752569565028488),(1478,8412688185092163657860),(1479,12953264249),(1481,4722938493354943954976),(1482,968374535333118072),(1484,1148555359033942175),(1485,314470321470415540720478142508),(1487,102265051635858),(1489,138553566306428),(1490,1013428677844263072),(1491,1071983720075149383),(1492,71937838568131166416920721),(1493,1612398074985766950),(1495,123709958054038),(1496,1035937873579024425),(1498,139105000005820),(1501,9408911461310067622054),(1503,140204511650014),(1504,581034178973016151),(1508,127008962560166),(1509,99135754568056224505733137),(1510,3837386676580274069545),(1511,227053312335894),(1515,140203706032305),(1517,139103590424753),(1518,1031443076353302661),(1520,9297978755151536250903),(1521,1130533264211607716),(1522,1148539962448511135),(1523,11437373174605322436639),(1525,16913301625),(1526,26296830094017161244958745),(1528,127008492937417),(1529,125908511432852),(1530,316932297389292586809755336712),(1531,140204712902846),(1532,1589788262325731336),(1533,14647012062339038109700),(1534,14093889002891899527230),(1535,9408884439714182652111),(1536,154485075001366),(1537,12987084341976248877087),(1538,8782540868951955669640180626825224),(1539,1135012667871715449),(1540,9297861642865567080473),(1544,38690312124036959078678560),(1545,968382234062151812),(1546,140201625657503),(1547,38388006751549868503990294),(1548,1396149973036507155),(1550,12987084358469326430240),(1551,140203236565127),(1554,576527277656399913),(1555,140202632290476),(1556,10330424396301230874632),(1560,65289669037080275546341511),(1564,38385424085766964454301704),(1565,1139533865658466400),(1566,1004420928095117432),(1568,125356540370998),(1570,981897982156210240),(1572,38689205287865689376546841),(1573,9371914347487110922366),(1574,9371972902526926135401),(1575,227061969379350),(1576,9298023808193461977243),(1578,14905446628855839596585),(1581,139653278580857),(1582,1445725857653702718),(1585,549710667370013839713662861458),(1586,968361341193584760),(1587,1720445434922934319),(1592,1540287703248609302),(1595,12101951378659562012680),(1596,5152323844186031364923433679986828),(1598,981902380337037398),(1599,140203236565190),(1600,1396146124343336982),(1601,122060220711062),(1602,1612345848115683335),(1604,2596405950115504615704299917418504),(1608,9298163434072474353694),(1609,1148545463832150192),(1610,1148538315932352583),(1612,115457138711697587953852447),(1613,38690090808125926412550152),(1614,140203236507838),(1615,12618144960200965808201),(1616,19949194611138482535448580),(1618,96718788498638895130607647),(1619,99135754568056224505602065),(1620,21269757543339866656112722941657268249),(1623,1148555359436914878),(1630,36573843402994766131363872),(1631,7932955736241568268447),(1633,1135012667871666273),(1634,14093889002891899428926),(1635,1396146123605008409),(1636,1026900988382969909),(1637,76170591758970140002320532),(1639,140204712624301),(1642,10773348927599706152964),(1643,7637744768021773295756),(1644,1148548762098712766),(1645,139103724937380),(1647,269902968788186869195566759980),(1648,8264965591174996852832),(1649,702630269400129597),(1650,15301845112),(1651,16913301628),(1654,316951036920110768772467654685),(1658,1396185707835744278),(1659,38690312137547757826342943),(1660,9408911461862038290630),(1663,122408425186410819356295234),(1664,2109531549725444853037173026586632),(1665,1044962121573064870),(1667,316951037252152160999459594272),(1668,257506036793998641153001570312),(1672,10330505465492771381255),(1673,14093889002892771729463),(1674,316941969976531196553111699464),(1677,176475777458198),(1678,8486470657789723353222),(1682,8486515704233505390726),(1683,38385424085766414564270088),(1685,140204712763580),(1687,1035942826683719814),(1688,140204712976577),(1693,1396151622303997977),(1694,2576128492272046993798201755557932),(1695,7674638256168252850309),(1696,1148538315999994054),(1697,14093889002892771680311),(1698,1747456585514975276),(1699,140202833797270),(1700,106390194929471082819952657),(1702,67103315912816914783772817),(1703,140203236270257),(1707,62870636653085369849487496),(1710,129757876101284),(1711,96718788507646094385348637),(1713,118761685827734),(1714,100066833662005),(1716,3800421132487614603289),(1719,972895730301067399),(1720,4722803382067117948950),(1722,1540278906014588953),(1724,12987084341975510655001),(1725,83571004596248),(1727,10330613566177009647636),(1729,981897982155882520),(1730,188570405363734),(1733,981889732597473426),(1735,7637672709877039988872),(1736,125354929758238),(1737,1860034479021023257),(1738,316951037030921839252917706777),(1740,127008761307337),(1744,140204712960188),(1745,1148548761964232863),(1746,140201625632927),(1747,84628386433217748785111057),(1748,38688024583653881769361430),(1752,999917878962176135),(1753,8191327264457945718919),(1754,8191327264457945768071),(1756,8523395679382683246727),(1757,139654956302432),(1759,38690312164585298844901417),(1762,9371914350785645805694),(1763,115457101809195093984813111),(1764,8191322758109539254407),(1769,96718788228420168440864793),(1770,69521536662592224799285408),(1779,138553499181212),(1780,1035923583082487951),(1781,7563957791726800871560),(1784,125359358943328),(1785,125357211459648),(1786,1148536115432775837),(1787,129757943029936),(1789,31133418915280303409061913),(1791,140204511649982),(1792,1540300897387798553),(1793,15302656096),(1794,138553498476640),(1797,140203236565158),(1800,1148557008301646014),(1803,4827787959666002072814074915397640),(1805,10330568530181138620424),(1806,119305065381912),(1807,274853518764904977228000968708),(1812,572010483352567839),(1815,1008926177124515936),(1816,262470492037476332790507159556),(1817,8194885800189954724826600075165725),(1818,12987070831177568362525),(1822,122060220588185),(1826,1071983720074371111),(1828,129757876101316),(1829,77078319190838247581622311),(1832,316951037916410611678642102313),(1834,14905446628856175190060),(1837,67103020796430335752716433),(1838,89464975227449398050234376),(1839,1135026966690889852),(1840,140202632208556),(1841,8523427206779501207699),(1842,1860034478551121945),(1845,8191322758108935544991),(1847,140200551743647),(1849,1697904892972556313),(1851,59243416400319521383055493),(1852,123709958053911),(1855,15089914069593136472110),(1856,1860043277261791305),(1859,14647043593583743614985),(1860,725163654659670032),(1861,20771337592410081520240230993746149422),(1862,2535563670948496279326200072478766),(1866,8560226109437932413063),(1867,783720903834050715),(1868,105015642783903),(1870,122060220711065),(1872,3210026233039891406868),(1874,981897982155915292),(1875,10330505479785952755729),(1878,824246153117728888),(1879,716156463525953656),(1880,1044962122311000230),(1882,9408970011955795984558),(1883,4722803379866618486815),(1886,140204712845519),(1887,2150158270771006118245676664365097),(1890,4685909891719199383577),(1893,1148555357825917087),(1894,140201625485471),(1896,1148541615004549240),(1897,4686017983607143137311),(1898,17614238573113873849913672600012554271),(1903,170435509936150),(1907,1013429776953213048),(1908,8523220018653901873302),(1911,62871780364728738858016904),(1919,9408979025751919280321),(1920,140204712779966),(1922,89464347903048400192700433),(1923,139101643276316),(1926,837764099362381959),(1927,9408979000460064317560),(1932,8412724196295184293984),(1933,1860056471602651158),(1936,711634717660880919),(1939,981897982156275784),(1944,128108607766600),(1947,1148557005482746028),(1949,8264843959344669401113),(1950,314467903397401870129397424169),(1954,67102135271650004401569934),(1957,1139534414608564252),(1958,1265559328208117785),(1960,5645361291824506896504),(1963,1044949476652220591),(1968,1130507972356915350),(1969,1139536614974365892),(1971,10330469431197724491796),(1974,702645111263600673),(1975,131405532577964),(1977,1148557008704413871),(1981,8412471989218493407262),(1982,8486511172590022500448),(1983,9371981909726180876393),(1990,1035953272043544681),(1992,15301804085),(1994,871548476862227110464139296777),(1995,139103254085660),(1998,16979525728),(2002,38690090668519286236192788),(2008,1139530566317834264),(2015,16980230264),(2020,14905446628856040898589),(2022,15237582615368918556697),(2028,125908712800453),(2029,139100435169308),(2033,3468379739159299039239),(2035,139654956302364)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2733475 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23e467f84790991 0x209c3e087c3183a 0x32f442883ed0652 0x22947b686f912a2) (w 0x1de451873b1166 0x28d431084671825 0x16ac3878d830dd2 0x8de2a58b7d0ade)) (q (w 0x22a41bf80770159 0x16cc45682370b06 0xebc1f08a5305ee 0x1e41a8865500de) (w 0x22ec6bd88ab0572 0x17ec2fa8fb080df 0x5bc2a582e90afe 0x3a641d38a6280ef))) (q (q (w 0x1be4241889900ee 0x1e41a888a30e76 0x1bc2d988ad1176 0x2e4a03bcd7b1156) (w 0xf9c2d988ad1eda 0x35bc6d882e90b8e 0x152c1a888a30e76 0x2e6c2e64237825a)) (q (w 0xf9c4a881230766 0x211c52088530fda 0x1be44288827183a 0x295c30a42f38e76) (w 0x15fc201884b0b8e 0xbcc1bf82e9015a 0x29044138c1d11f2 0x211c4288f6d0fda)))) (q (q (q (w 0x1be445488ad10a6 0x225c11b85830b02 0x1bc0b78077025a 0x229403c82b91162) (w 0x228c45d873b1166 0x35ec455854b06a2 0x1de37588b680df 0x1e630881791da9)) (q (w 0x8de09b81410e91 0x1ca027c04f029d 0x1fb43c587b7145a 0x1fc5c1845080e7) (w 0x1d45fd82548573 0x209c0c3818111f2 0x1cf41ad42f38f12 0xc1e1fc895085f3))) (q (q (w 0x2b2189c0a913a1 0x96c056431b8692 0xc7e20588cc84b7 0x5560aa815f134d) (w 0x2e2c5738d571601 0x23ec3d588d8866f 0x26ca19cc73512da 0x2664ef89630132)) (q (w 0x257a19ec2731615 0x1b5a1a4c9650722 0x16f4042435b8d32 0x2d646a78b06810b) (w 0xd763388c7f0d66 0x102471786a503b1 0x161c6a78b471d7a 0xd864ed8e050d66))))) (q (q (q (q (w 0xd841b1c0fd13b5 0xe3e37689da86c3 0xe560a28edf0ca5 0x39cc1b8846b0ee1) (w 0x5141ca8cd907ce 0xec642987db0d66 0xed62fd85f51c5d 0x1f0a1e9c69b1c5d)) (q (w 0x10c421a83ed0652 0xbd2202c4031cfe 0x102421f42f58686 0x16642788c7c8817) (w 0x2b40c789cc886f 0x10ee1098b52831f 0x19cc50f85bf1b05 0x1b141ed443f8842))) (q (q (w 0x17fc1ed445b9752 0xf6e07a83da88bb 0x10fc0b481631086 0xe0456388731eda) (w 0xc820b4c1f1042a 0x5a4456825300ee 0x7d42da889684a7 0x5a445682531132)) (q (w 0x2d437f871882d3 0x23ca129c2c707ba 0xe040b4443f8de2 0xdfc0668de882d3) (w 0x12b42f8842103da 0xd441b38953117a 0x8140fd871503e2 0x38ba23fc5b502d2)))) (q (q (q (w 0x10843398a1f0b7e 0x11fc468888911e2 0x7ec109820f03e2 0x116a23fc169040a) (w 0x290c05d445b95ce 0xd441bb845b1602 0x22244788ce10252 0x11fc2da837791a2)) (q (w 0x83c10981fb040a 0x17c45f2445b82d2 0x3a940d9869c892f 0x12ae16385b10b4a) (w 0x7ae1658b9f03d5 0x17c40f584ab092d 0x254c45e81630842 0x81423f837708b6))) (q (q (w 0x5a4107821303f6 0x5a6344816383e2 0x1b7439485b91319 0x5cc02f80610cb2) (w 0x5a40b186b30702 0x17b42dc801880c3 0x290c360872f0bc6 0x3dc1bf8375158a)) (q (w 0x7c41a8806101e2 0x2262030c1630482 0x225a078c20503ea 0xe0407bc0f10ae6) (w 0x1cc2030c16900c2 0x16a40da86bf0e06 0x1cba0b9c0af03a6 0x5ce0b98a430d82)))))) (q (q (q (q (q (w 0x7ec45b86eb0ff1 0x1840b080f10c0e 0x107c0b940f182d2 0x23ac43b812904a6) (w 0x5bc07b80f11132 0x1840b085e902ce 0x1860b181f102d2 0x2b1c47881fb1159)) (q (w 0x255c2a08e2e81e3 0x108c38181df01ea 0x4a42d6845d195e 0x83c109888919c2) (w 0x184078842103e2 0x298c45b416982c6 0x58c120816902e7 0x80445e41698702))) (q (q (w 0x3cec45641b5841a 0x5a41c081d39eda 0x1a240e9406180c2 0x16d40b4c16301ee) (w 0x28fc05d884283bf 0x46c10a8873016a 0x2c040f881b7115a 0x2ea08dca4301e2)) (q (w 0x2d451f88450252 0x46c10782131112 0x24547748b011486 0x5a40ef80f10842) (w 0x58c03081f106a2 0x35ec45540618702 0x21cc10988888177 0x23ec0fd88b68237)))) (q (q (q (w 0x236410288b68253 0x5a600388ce82c7 0x77e1c086eb02c5 0xb946c58b4901bd) (w 0x33c526829f03ce 0x3a9406fc5330bd6 0x3a6420b85b70b4e 0x3d2a0f5c16902da)) (q (w 0x5a40b681eb113e 0x8144a981df11b6 0x58c0e9837f03e2 0x169c6c141df8702) (w 0x2ec0b6889f0b6e 0x82443981d302c6 0x7ae0ef8381112e 0x16dc2d380df1b05))) (q (q (w 0x7c40f58e99082e 0x824439816d06fe 0x77c0e980bb112e 0xc8205dc38102c6) (w 0x77c05d80df8dd6 0x1da05dc38102c6 0x1bc19041df8702 0x22dc214806103be)) (q (w 0x16d405d406f8702 0x1bc109838f03bf 0x2ea429089dc83d7 0xf3452183e1048e) (w 0x2e14121826b06ca 0x211c3db8a4105f6 0x4744d9828510a6 0xdfc0568351025a))))) (q (q (q (q (w 0x7ac4e989db0e76 0xe04107811b0176 0x84c0ef806113be 0x1d7c423411d80de) (w 0x1cec08e842b0df2 0x77c4ed806113be 0x38ba030c06f0426 0x2d41a28cd70b86)) (q (w 0x276c31485af1a9a 0x7c403085c71c0a 0xe04107811b0176 0x1bc10981df13b6) (w 0x3c641208f7c80c3 0x84c0ef89db00c2 0x23d2030c37f00de 0x2b43328f7b0482))) (q (q (w 0x18437581288177 0x16ec47e411b8702 0x3dc03781fb0236 0x1861c0806101e2) (w 0x1be7d2802911d9 0x23b45aa8c85029d 0x22f43f981030062 0x211c3c5882d0b82)) (q (w 0x100437c88f510a6 0x16cc47886cd0e8a 0x1c474806106ce 0x2ee47d80bb015a) (w 0x1c366874500dd 0x1bc2d988f080df 0x23ec03080ad0176 0x222a037c37f11fa)))) (q (q (q (w 0x3c0421b40bb962a 0x3c620f8a5f1506 0x274428282bf0b3d 0x3dc54e80f081ef) (w 0xc1c4e840f1800e 0x1c0308505031e 0xebc1ef8a531e6e 0x1cec18340f181e2)) (q (w 0xa436689de81ef 0x4d2014c563076e 0x36ea08dcfa50212 0xa44e0811b0e8a) (w 0xd9c2b1810d00c2 0xf8446e89ad075e 0x3c4056806101ee 0x3dfa014c3af06fe))) (q (q (w 0x6e207bcc4d0482 0x19ac2b18031076e 0x904431411d815a 0xa4056811d133e) (w 0x294a014c37f01e2 0xa61ef80291e6e 0x38442f986cd07a5 0x107c5fb8da11506)) (q (w 0x4762b18a9d1d7a 0x140a09ac6ed0371 0x4744338745057e 0xdfc05680f10052) (w 0x19ec2308624831f 0x95c55e41b98af6 0x6e44e08fa50202 0x214441386110b8e))))))) (q (q (q (q (q (q (w 0x1d1415f80f70df2 0x2b40bb80610852 0x2b2c35e8ad481ef 0x214c1d387ed05a2) (w 0x1a547d282850202 0x2c147b741b98e76 0x26cc33d852d0da2 0x1b7c07b89df0372)) (q (w 0x1a545868bb50dba 0x3c408e806106a2 0x63c09a84cb015a 0x3c401485630b56) (w 0x30944c5402986fe 0x3de1fc829681e3 0x2582014c02900dd 0x19f453a411d800e))) (q (q (w 0x4546d0888a826b 0x20da0c7c81d134e 0x3d8c40681f90602 0x1fec1c480ad0d9a) (w 0x21142238441089a 0x6c377881d0b66 0x2074003818f103e 0x1344465881d0b82)) (q (w 0xe2a0c7c4cd09ae 0x13440c78d830a32 0x269a0c7c4cd09ae 0x1c3441481b9800e) (w 0x77e40e84470a32 0x2072098c5c10261 0x3d8c79341b98372 0x1d1410986cd1f4a)))) (q (q (q (w 0x209c5a0857c83d7 0x1be450b88510266 0x171c28e8d1483f7 0x1ddc5f884bb00ce) (w 0x197433485371e4e 0x2c5440481fb0cb6 0x2df408081eb015a 0x135c2688449089a)) (q (w 0x269c3a28213099a 0x16cc42281df1086 0x111c2e0818f101e 0x7ee0dc8829103a) (w 0x80622584490afd 0x11340f580bb0159 0x269c26684d709a2 0x16cc42281df1086))) (q (q (w 0x2074223818f101e 0x2abc4ce40bb8372 0x172c40f8a5f04da 0x80409981851d0e) (w 0x1e2c41386110b8e 0x25ac42988510a46 0x110422687fb0df2 0x21144d387450426)) (q (w 0x20340c7880f0b66 0x210c08181fb0b06 0x20a42e0801b03be 0x112c40e80bb0372) (w 0x19a401e88088037 0x160c406801b0cb6 0x269c26684d103f6 0x20740dc88290b66))))) (q (q (q (q (w 0x214c039881e8037 0xa1441e8da1020a 0x90c42e865b1f4a 0x18dc35080ad1c92) (w 0x11343fd81350d2a 0x84c66484470882 0x16cc42289a70e8a 0x210c00d818f101e)) (q (w 0x2df201ec81d03be 0xf479385830262 0x77c0dc88290036 0x135c268881d088e) (w 0x1a04056401b899a 0x1ce1c589ee807b 0x36d205dc7391781 0x142427441058bf6))) (q (q (w 0x4d62f583b48263 0x75a0c7c5930375 0x132c27d41b98e72 0x75e1db8d248377) (w 0x7220efc6fb1dfd 0x1a1441941c98e7a 0x7ee39e82be83d7 0xda2100c68519bd)) (q (w 0x1d0c15f420f8b9e 0x46639b811884a7 0xfea04ac9990129 0x1cec04142979332) (w 0xa7e39e87c48107 0x2b2047c711011d 0x19f405642bf867e 0xb9633a80ac8597)))) (q (q (q (w 0x2b217dc6790159 0xe2405643078706 0xd2e1a580ac867f 0x2b219ac3350159) (w 0x22405640938126 0xda61c380ac8113 0x2b21bbc37f0159 0x9fc05642bb8576)) (q (w 0xa0614080ac84ff 0x2b212ec25d0159 0xaf4056437f871a 0xa3e14a828e815b) (w 0xa42146c2950519 0xa541344291852a 0x29e14a80a684d3 0xe4a15ec295069d))) (q (q (w 0xa54052434f852a 0xa5614a8d64814b 0x320a1c1c2130739 0x14ec00d43878bfa) (w 0xe2612d86348037 0xe221c6c3150519 0x319c1f143898596 0x72e0e586d6871f)) (q (w 0x1ac7d2868d0309 0xe4e03f80610886 0x1ad43cc83330db1 0x16d472f88db0a62) (w 0x30244c385b10b4a 0xffc6c243338b6a 0x2faa1cec1451c02 0x335a1dac6f90bde)))))) (q (q (q (q (q (w 0x224c35a834d0396 0xccc3cc8e5f0ce2 0x16d446d85b10b4a 0x261c4ee8ba303e2) (w 0x2faa0e5c9f311fa 0xf4e4df83338062 0x1be21efc031135d 0x1e2451488510e36)) (q (w 0x51451c818507c7 0x177c1f181ca87f7 0xf8e4e781451406 0xe744d587390395) (w 0x273c6b487150df2 0x72e4e78a371296 0xd1e4c38c07068d 0xd1c1cec6ef067d))) (q (q (w 0xc44df41cb8396 0x105e4ec85a0868f 0x3652211c2cb0da9 0xcd4168442b8bb2) (w 0x11c40a34437857e 0xa72220c9bd139a 0x118c31c429d8bce 0xb44d044438d2e)) (q (w 0x2b6c5c282a704ea 0x1fc238881515c2 0x2862016c7ff0556 0x111e2e385f11e42) (w 0x25b42e381331279 0x11c46ba8a0d18e2 0x39c02980e28893 0x38e00388b880a7)))) (q (q (q (w 0x2112225cd411c5d 0x38ba226cadf0e0e 0x25ea22dc5bf0b5a 0x54400d436186c2) (w 0x9745a8415182ae 0x12f20abc2e50c3e 0x38bc2de8459074a 0x101a172cb291a82)) (q (w 0xd5466584850c42 0x2a24575803110ce 0x152c52782e5090e 0x12c422542e59652) (w 0x358a225cb2908b2 0x112c226848700aa 0x119c5be42e585ca 0x1136233870c8897))) (q (q (w 0x269a22ec0311365 0x7b40d181a51e1a 0x14d432441a383d2 0x3f2230c61f0ce2) (w 0x1caa07ec9db0ac6 0x33645d3447f8d96 0x1ab4390448587ce 0x198c22e448787ee)) (q (w 0x1b4222ec9d51516 0x17cc717869b09d6 0x21f437d8bbf0d66 0x4545da8df0892f) (w 0x1fc12d44ab8df6 0x1b840f98b1b030a 0x1a545da88d10dba 0x1bb44e98b570b82))))) (q (q (q (q (w 0xffc09e8a290e12 0x2a5a0f9c3d50852 0x59400d44ad8a0e 0x15fc011816b02cb) (w 0x2ed443384ad0dba 0x1bb44e9869517b6 0x152c0f988f107aa 0x16f409a44b18c52)) (q (w 0x7cc47886290962 0x4d625589df0dde 0x2d720f9c7730afd 0x2e3c4564135826a) (w 0x30ea09ace05026a 0x258a255c6291d7a 0x161c73086a90c5a 0x2a7431484ab0be6))) (q (q (w 0x1acc2c384aa8963 0x12ae31484b113aa 0x12ac09e802912c5 0x27743148aaf11e2) (w 0x294c275864e8053 0x12ae37d869b1a56 0x2fdc1cf8b0d0c41 0x2efc577899d06b2)) (q (w 0xe042558e2f0be6 0x25ec5578029115a 0x27743148ebd0df6 0xbec24b40298dde) (w 0xe7c6d08620892f 0x297c577899d0dd2 0x38bc2a885f317ee 0x125c3778aaf0956)))) (q (q (q (w 0x18a437d8ebd0052 0x1d0439d89dd13be 0xa637b813512f6 0x294c62286bb0b0d) (w 0x1bbc08a8ebd0956 0xe7e6f981359b42 0xe7c08ac1151a55 0x2fdc3778acc892f)) (q (w 0x125c00c84b18be6 0x125e75e801b073e 0x2bba25ac4951905 0x4c2f98359184e) (w 0x1bbc5578a9d0956 0x125c09a8ebd0c42 0xa43a280270a0a 0x37cc6a781d8896f))) (q (q (w 0x1acc2c380130d36 0x4d475e8497096e 0xa43a280270a0a 0x4542588016826b) (w 0x9c28281351d7a 0x1d140138505073e 0x1bbc03941158052 0xe7e1ce8cc2826b)) (q (w 0x320c0d9805d03dd 0x37d42aa816b0e06 0x23f45378c91082a 0x35a409a4015802a) (w 0xc44df853f12de 0x5405486ed13d2 0x1cfc66187450e72 0x3004382405d873e)))))))) (q (q (q (q (q (q (q (w 0xc044b78273027a 0xc409a81d50dde 0x1bb40ae89f313d2 0xe7c0ae89f300ba) (w 0x454661873f0e72 0x2d9c180405d8052 0x332a0aecb3d04d6 0x1c140808c150ea6)) (q (w 0x5744b78145166a 0x1b7c37087010b8e 0x12643958c9d0dba 0x1c120aec9e90d66) (w 0x574207841517c2 0x211c3c587b71442 0x19bc1ae83b510a6 0x5760bb84990b2a))) (q (q (w 0x5744f98d6907ad 0x330c3a280a9026a 0xa439f81150e72 0xa439f811507a6) (w 0x5760ea83ac8153 0x98437083d106c9 0x6ce0ea887b14de 0x23f46638a2702b9)) (q (w 0x1bbc5f585c90366 0x4d44f9849904e6 0x1a7c0ec41b387ae 0x353c7b082891606) (w 0x766359840f0e56 0x10040fe826b05c1 0x5842ba88b91776 0x324472f81d90266)))) (q (q (q (w 0x28464e89e90bf2 0x1acc2c38563081e 0x2fac7258cc68143 0x7660ae8781144a) (w 0xb8647e8c91129d 0xb8409a849903b1 0xf4c0d980a112de 0x1cfc39c80a90143)) (q (w 0x17401481151986 0x1ae428586d880bb 0x282401887248153 0x330c02e839c826b) (w 0x262202ec029022a 0x1ce43a2805d171e 0x81c7f341158052 0x1b743708b1a8367))) (q (q (w 0x1b345da869503b3 0x1d144c486ef07aa 0x45445d82b5004e 0xa439c805d04ae) (w 0x7ce25681f2822b 0x1d144c481150739 0xa6014873900ba 0x17617d82811d61)) (q (w 0xa208ac3d50e25 0xafc36d42b58b66 0x18e215fc2cb0d32 0x256a170c2cb04b6) (w 0x25a1cfc5e916da 0x12b21d6c7410dde 0x2df41878467063a 0x62400d824f084a))))) (q (q (q (q (w 0x152c5b680b71c7a 0x2d846a3811103ba 0x144439487030b02 0x21d205bc5e90c16) (w 0x1b642568aeb0746 0x2dc11a82470dde 0x1ca40ee85b50e06 0x2d8428385110222)) (q (w 0x351c3058b6d073e 0x17a42a58581076e 0x62615a85a10052 0xad409282b50759) (w 0x2f8c6d28fd8861f 0xa420b84211732 0x224a1d1c2b50b42 0x1fc03d82bf0a92))) (q (q (w 0x1a641d188fd04e2 0x16840148e6104c2 0x27cc0c4850508e2 0xe8e37782b50e82) (w 0x44440d83e71285 0x16942d88e5f0ad6 0x11c42d08029028a 0x1d044f981890a0a)) (q (w 0xe8c5f543ad856a 0x1d0415a83ad12de 0xed637783768747 0x17c447e827100fe) (w 0x11c41d6896f0746 0x1d044f989bf01c6 0xc3c15a85a10052 0xb820c4c1890a0a)))) (q (q (q (w 0x492138cfd90d2e 0xaf20c4c2b50312 0xccc0c442bd8622 0x25d472f4189856a) (w 0x3ad2187c671153e 0xc3c2498507062a 0x19c460f8c7f1c16 0x1acc3978bbf0f3e)) (q (w 0xc462c086b0861f 0x6243a0830f17d5 0xc3e15a80290b42 0x17a42f68b5917d5) (w 0xa42d08189061e 0xad43a083df056a 0xc3e33889748313 0x1acc6498afb15ed))) (q (q (w 0xad40c48124862b 0x27cc6b4896e824b 0x1cbc288839e8313 0x17a42a585810c16) (w 0x1b641ad82588747 0x37521d6c5310d72 0x160430583a30872 0xf4e09280290bd2)) (q (w 0x62a1cec39d0249 0x35a4295418b856a 0x62c6bd841b056a 0x1bbc1c5839d056a) (w 0x62e1e98505024a 0x6400b80130035 0x1b5a00bc5310027 0x4a00cc53d0d3e)))))) (q (q (q (q (q (w 0x1e7c00583d38b62 0x10e42ad861c87af 0x2efc17686e106ca 0x14c42f683d10dae) (w 0xd0c00c80130dde 0x1e7c35983d70812 0x14fc09280290316 0x1ccc4df418b824a)) (q (w 0xd0e0c582b51382 0xad445c87331175 0x16945d2801287a3 0x89e2c0822716ee) (w 0xad44b7873312e1 0x105e19f812487bf 0x89c46d8d2711f9 0x62413985050b6a))) (q (q (w 0xad40148a0713e6 0xf441a1807f07be 0x62c09286ef0716 0x105e37784170dd6) (w 0x16045d285a507a5 0x1bbc18084168837 0xf8c0e54417824a 0x181c282814507f6)) (q (w 0xa420b863b0852 0xd0c1ce807f0cde 0x494377838b07a2 0x106c0c582b5140e) (w 0x1bbc014830107be 0x4920e5c18b024a 0x201c1ef439d8a7e 0x295446d8893073a)))) (q (q (q (w 0x281c0e5822f0466 0xf4421482b50c0e 0x62c09286ef0716 0xa637583430052) (w 0x169430e85ed0025 0x4962c685b10a86 0xa615a83330051 0x4a0c5c0dd1cdd)) (q (w 0x12ac00941cb9bd6 0xb2c195887a845f 0x4442aa80128467 0xcae0678012856b) (w 0xdbc009853101f5 0x232207dc2cb04b6 0x17cc0094343904e 0x2ffc29e801286df))) (q (q (w 0x17a45df86dd062a 0x161c009439d8f3e 0x8ba1e8cebd0956 0x10dc57c422f956e) (w 0x17c45b78a6919f2 0xf7e3cf82fb0d66 0xa420e7c275039d 0x9b41684275862e)) (q (w 0x35e1ee80d684db 0x1e21f1c3531631 0x1e7446b407991f2 0x8de500823702f6) (w 0x228202dc05b04e9 0xdba13ac9590716 0xdbe5fb8ebd0956 0xe367058c1f0719))))) (q (q (q (q (w 0x44439687010025 0xe2c45743fb8bd2 0xf4435d8a52882f 0x105c4be44259b42) (w 0x125e37784aa882f 0x3d607a80910395 0x1acc3cf830f0025 0xc3e0b58dc88397)) (q (w 0x11ac24e8b0f1905 0x12ae03d884c893b 0x4a258caf11f91 0x16f475e84b78b56) (w 0x12ee37780df0973 0x249225ec4670465 0x29741f244bf8ab2 0x108c00d86990e9a))) (q (q (w 0x1ae4187853516de 0x224c1a584bf0026 0x119c221844f194e 0x2fac12d82cb0466) (w 0x1f6c4018d3b11fa 0x26fc37c885310a2 0x152c014813512de 0x12fe25d84b90dde)) (q (w 0xa6614c805f0afd 0x2b612d82cb0159 0x12342bf805f00aa 0x328424e887880ab) (w 0xa40c28c9b13ae 0x200c429878b0a96 0x1bac25f405f90a2 0x12fe25c8e04891b)))) (q (q (q (w 0x974095448d891a 0x16b42df8b368257 0x261c199848c84bb 0x332a199c6eb0972) (w 0x2bac12e8355080e 0x36c42bb86211512 0x152c2c1803115be 0xcfc199425d8972)) (q (w 0xa0413643338dde 0xa06705861f0922 0x152c19986ef17d6 0x2c7a199c3b50972) (w 0xc74127829b0022 0x10dc05484ad0596 0x77439485b50e06 0x152c1cf83a30d72))) (q (q (w 0x16046a383b70972 0xe72008c41b0c16 0x24c070429b85f6 0xafc11a8b1f0162) (w 0x10842078e3d086e 0x351c0088419083e 0x34bc26783a30836 0xa6c2da860b16da)) (q (w 0x462c083b70a96 0xaec234803b01c1 0x2df411a80fb0152 0x1c0c57580b7086e) (w 0x16d4008833f03ba 0x34bc26586b90e52 0xe7c0eb83a3099e 0x2db4305841b0536))))))) (q (q (q (q (q (q (w 0xccc1db8d470b02 0x39aa008c54b0972 0x1bb4469403b81ba 0x2d1444a805e8153) (w 0x1fb433782131f4a 0xa414288530f16 0x261c4b7801100fe 0x1bbc25c832113f6)) (q (w 0x12e44df405f800a 0x3354516405f80be 0x1fdc3a487a3039e 0x2401584570fe2) (w 0x1edc0c2849d01d6 0x1a3c42985230f16 0xa1431189f31f4a 0x1b3403f840100c2))) (q (q (w 0x12e419089a9130e 0x152c2b180290cde 0x297c4df40b78022 0x17e377805f016e) (w 0x1e2c0ae80150141 0x77c4df828510a6 0x1cc01485630d9a 0x1bbc02f80110e2a)) (q (w 0x286180896e802b 0x1cc36681df002a 0x4438a856300be 0x2fc412e40158dde) (w 0x9b200ac6ef002a 0x3f64009861f09ba 0x7b411f84cf019a 0xf6a02fc54b0afe)))) (q (q (q (w 0x62c02f40b78432 0x6c6dc816b0afe 0x152c5738219016e 0x5202fc5ad14ba) (w 0x37a00ac4bf0dd6 0x16cc5be844f0012 0x4401486ef15d6 0x11ac2c0854b16da)) (q (w 0xedc29580150c16 0x4a008c0150b66 0x442fc85f3092e 0x541388bea802b) (w 0x442fc85f30026 0x8a46f540158dde 0x1614093856e816f 0x1bbc06f40cd8a96))) (q (q (w 0x7f42df88bc81bb 0x209c3088013040e 0xa425d86f910a2 0x17f42f985f90b8e) (w 0x5433780df8022 0x4c2de8e0481f7 0x17a407d85f90be6 0x6ec43140fb8022)) (q (w 0x7dc473415d9762 0x37a0b5c1b5118e 0x17cc009801502ba 0x6a00ac0110bf2) (w 0x4b41d28a890186 0x16f422c856f0e0e 0x1bbc00a858315be 0x17cc00985e90a96))))) (q (q (q (q (w 0xb9200ac0110bf2 0x26cc2c186ef08b6 0x17a42fc80fb002a 0xcac07240118022) (w 0x4a00ac2191bd6 0x37ac00a80c38a6a 0x344c08640df8696 0x17ec7a240e58d0e)) (q (w 0x5b429a80cf0732 0x326454c40fb8432 0x6940f2415d9736 0x37e10c80de8317) (w 0x175428f86ab14c1 0x20ac41884fc836b 0x75e17e891e839f 0x18020efc0311f21))) (q (q (w 0x175430a88211482 0xbcc3f541f78a3e 0x108a114c20d05f2 0xa8417c423f8d2a) (w 0x6ec465425d8772 0x17d400941bb953e 0x9c62fd8a4884db 0x353214dc30d051d)) (q (w 0x8642a885f50076 0xa864a388fa8077 0xaee7438bfb0309 0x26f4448819d1911) (w 0xb962d985d6857f 0x3efa17ec1551469 0xb2c34a831d9bee 0x175c7c8831b8636)))) (q (q (q (w 0x16fc2d680128657 0x6742938b2a8667 0x4a1cec9bd1122 0x12e42eb43a38b7e) (w 0x8a41daca05074b 0x26141dc89a513ee 0xf6e45b88d90216 0x280c200cebd1f7d)) (q (w 0xf6c203c743170e 0x23e469e43db930a 0x20ac4ff84450c22 0x1e243c58aa30fd6) (w 0x103e1dc82130f06 0x111421a83ed071d 0x29043e787e513fe 0x6fc3c787930f22))) (q (q (w 0x11403a814f01de 0x24342078f67030e 0x42c4b483b90426 0x26944fb8563076a) (w 0x23641ed8985080e 0x26f44ed88b70656 0x172c41388f8808b 0x10c45798bfb0fd6)) (q (w 0x3be1f982131b52 0x1bcc195c5c11405 0x1160ef8045071f 0x88c14a816d14f5) (w 0xc0c20788fb130a 0x1bcc4158a051406 0x61c2e3878b074a 0x26f41ce807f034e)))))) (q (q (q (q (q (w 0x81c02289a513ee 0x77c45b810b13b6 0xc0a111c38f11b2 0xae214ac1fd17f2) (w 0x39ac4b68273048a 0x6ec61e84ad13e2 0x2f6c2d585bd1f7e 0x28944d289f70d2a)) (q (w 0x152c03f81870f02 0x9167c88401140a 0x70c124819f0ed5 0xf0c3c88309037e) (w 0x42c0c387831546 0x98c05882f48493 0x7cc35e8b9505a2 0x1a5436b8b0d1f7e))) (q (q (w 0xebc7c8834d0a96 0x147c29388910492 0x183c4b6851d0a46 0x91447d85d90136) (w 0x26944fb8401140a 0x1fc0c3878b1056 0x26f42eb810b040e 0x11446c898503be)) (q (w 0x101a022c8b713b6 0x276c11180450852 0x2152022c5d70b82 0xdea04dc581035e) (w 0x133c73586e700b6 0x2c61f38a2880b7 0x1162eb85b30089 0x7b20d7ce63134d)))) (q (q (q (w 0x4c436b422380b6 0x554256899b0afa 0x279c5ee8bdb0d2a 0x16ac2de88cb0dea) (w 0x1140bb8e1d130a 0x6ba122c5d70ac6 0x387406c81bb17ba 0x6be2a5856302ee)) (q (w 0x171c12186831641 0x1f94551825d06be 0x32124c3b905f2 0x922006c107021e) (w 0x3437a89e70596 0x2acc3f18279144a 0x2e1c48683f305f2 0x26942b18401140a))) (q (q (w 0xee4214804502ee 0x341a006c8d9041a 0x10040068a05170e 0xee421486f31406) (w 0x3612288d9041a 0x34083c2e513b5 0x2142eb400d93e2 0x158c0bb8e1d146a)) (q (w 0x11468e81610a96 0x3efa006c00d12da 0x2e1c559826b1a06 0xee42008429140a) (w 0x23644ed820d001a 0x3e42042c5d7048a 0x3600680850ce2 0x38f46b1850f1f7d))))) (q (q (q (q (w 0x344b681610b0a 0x77c17285d7008a 0x1d0c501400d871e 0x2160b68222808b) (w 0x43e1378c670549 0x24f20b0c5e707a5 0xee2fa803b068a 0x88e00683a91399)) (q (w 0x17445028c150e39 0x16ac08582070446 0x16cc2e089db11b2 0x261445b800d139a) (w 0x7940648e968447 0xe6469f8ead134e 0x175a0f2c535019e 0x27344f884710446))) (q (q (w 0x3522111c9bd001a 0x175a122c77b1426 0x344e682499476 0x25b2111c22304c7) (w 0x22dc1118145060e 0x9be00689cd130a 0x224459983cb1f7d 0x279c28e85270d2a)) (q (w 0x42c10386f505d6 0x25b420685c111b2 0x11c44c28223028a 0x22dc03f800d139a) (w 0x26f44f8826f0cce 0x77c08382630bae 0x1efc24f827a8447 0x23e449f8b5f1ae2)))) (q (q (q (w 0x11c44fb89a5004e 0x138c28f8e3084c7 0x70c307819f0336 0x98c50183c5037e) (w 0x52c0bf806d00ea 0x4fc4fb89a50216 0x23ec2e988b703fa 0x42e00689cd0446)) (q (w 0x42c0a5c38f11b1 0x1e5441788211bf6 0x206c40b8a210f16 0x174c45b89f10882) (w 0x26f44e6822311f6 0x344e68249001a 0x3c3a085c10703be 0x9c3308a050b7a))) (q (q (w 0x42c157814512da 0x344e688b7137a 0x37c0ce417f8bae 0x5fc0a5419b80ce) (w 0x27406f417f93b6 0x37e0bf89f0813b 0x2bd4501802706ad 0x174c50e8a211042)) (q (w 0x11c406f88fb027e 0x344de89cd13e2 0x22dc08589db0426 0x37e00689cd0492) (w 0x280a085c4671479 0x1bcc06f817f8b66 0xf1c47d40df83be 0x344e685c70ba6))))))))) (q (q (q (q (q (q (q (q (w 0x6fe067883e833f 0xc720e1ca5b01bd 0x88e5ed86950ce2 0x288c124c9f11f22) (w 0x21b44de800d139a 0x344e685d101be 0x67c0ff426383be 0x1bd440c89e70062)) (q (w 0xe144b68a650fb2 0x98c5028d3113e2 0x37c0068a030386 0x28120cfc6f3130a) (w 0x70e2e385d1129e 0x280c4108e810491 0x7fe4de800d139a 0xd347df85351ddd))) (q (q (w 0x3a0422789948493 0x27c42b0865b08e2 0x1a54111854f063a 0x6540c8804b0036) (w 0x924043809100ce 0x7fc1058891069a 0x37c10f8a050ba2 0x23644e689bd004e)) (q (w 0xc140068a030b82 0xe144b6814911f6 0x280c0cf80df130a 0x1bcc0ef800d139a) (w 0x64620881a28097 0x171c2e9893511f5 0x68e60a8332833f 0x23620ffc5d104b9)))) (q (q (q (w 0x344e681ff0656 0x28140258429170e 0xda44b641ff8de6 0x26f2105c0df03fe) (w 0x281400689cd1136 0x307446f84c8843f 0x1f8c410840511f2 0x29fc5bd4223841a)) (q (w 0x237c1bc40db81b6 0x8342e888f9183a 0x2b8a124c2231482 0x21042e8899708da) (w 0x1fb45108a41080a 0x88c10f82491056 0x26f410589a513ee 0x12c1068429170e))) (q (q (w 0x87e00689cd140a 0xcca111c0911ea1 0x10745c04249922e 0x926303824884bb) (w 0xb4406381a51521 0x2bc05a89a71d32 0x88c12e85c10492 0x224474481591022)) (q (w 0x37c71480db11f6 0x28142e88429170e 0x27344de81ff12da 0x12c1058607001a) (w 0xcaa057c21f11b2 0x236402580af0776 0x20aa057c1df043e 0x3efc1608da51216))))) (q (q (q (q (w 0x116013804481b7 0x333a05cc0b901cd 0x14d455f4159805e 0x33c1a28158834b) (w 0x3efc10e8ecd0a6a 0x175c2de80db1122 0x8340db80af01be 0x27344de80450772)) (q (w 0x29f206dc04b001a 0xf9c57940df841a 0x174c3798a031462 0x8341dc80db11f6) (w 0x27340258045015e 0x360ef814b001a 0x41a025c24b1461 0x1694773400d801a))) (q (q (w 0x2be2c78aa90b62 0x36e33384710679 0x2b42083c1f50231 0xb43f341198a46) (w 0x270401889ea805b 0x2d463c86d28297 0x56616283450d32 0x77e09f8b390f99)) (q (w 0x44435c8afb083d 0x23f4525896e83ff 0x87e5c6801a8417 0x16f42d582b30025) (w 0x22a401888ae8447 0x92e10382f28493 0x92a006c6ef0019 0x1e92125c367000a)))) (q (q (q (w 0x171c4eb414d829a 0x18644f9425d9a92 0x5a60b488da84c7 0x368a137c603094d) (w 0x5ec1374279882a 0x844293825c82f7 0x1ec108818684bb 0x2584008897084df)) (q (w 0x61402784a484f7 0x281c00889ce809f 0x9ac2358bc8855f 0x90c22782a30012) (w 0x19bc34a8cdb1c92 0xa1442987b700fe 0x4447f42b38052 0x444bc42e591de))) (q (q (w 0x1ec12e42f39312 0x277a03dc851104e 0x61212ec9c30022 0x28742e981fd1f2a) (w 0x23e40ae42f5827e 0x18040fe85d91806 0x5e29e801682bb 0x3a1c23a8047094d)) (q (w 0x1f043de87f50eaa 0x20b4429878b0cc6 0x2d3c4288803108e 0x1c4ee40478052) (w 0x47608e896e8607 0x1efa182c8f7130d 0x23e460e8cff08f2 0x1c2a184c20d060f)))))) (q (q (q (q (q (w 0xcf629184a109ca 0x12da1abca9f0fb9 0x7fc1c6435f8b7a 0x2d6433885310016) (w 0x98c5f989e08017 0x444e241ff936e 0x3a6465f436993d6 0xe162fd8e5a86f3)) (q (w 0xe3e4bb853f12bd 0x2722086c9e50219 0xff4390439d93ca 0x26c21d2c0290d5a) (w 0x31c00d43a9800e 0x9b62fd826c818f 0xed64d880111381 0xee646e8011119d))) (q (q (w 0x10842d881110025 0x11f400d43bb93b2 0x117c59b85fb020a 0x160c2b085ab06be) (w 0x16fc11a43c38a96 0x244c00981250696 0x1e7c1ef85890986 0x2efa01ec031007a)) (q (w 0x72c29885ed062a 0xc562c28b788397 0x16942d884f50025 0xf1e2c78221078b) (w 0xf0a1e5c63f1a25 0x122c3d343c38b7a 0x23b41c888f287a7 0x3a640c582d087b7)))) (q (q (q (w 0x62e06785350732 0x2d41a2850d0665 0x27ac6ae89f4816b 0x163c11883c487fb) (w 0x1016006837e8463 0xa44628e5111a9 0x176456c44079762 0x2f3423587a707b6)) (q (w 0xd240ff83f304e6 0x25c1af8585024e 0x299a0ffc00d0052 0x30741a4c3091f92) (w 0x2904413840301ca 0x211c42885230fda 0x7fc37c896b10a6 0x5dc4528407041a))) (q (q (w 0xd7c27b85c10ac6 0x345d88029012e 0x7fc6258a3483ff 0x25c1af854b0b0a) (w 0x2ba21edc00d0022 0x8740678407904a 0x2ac4473853504e2 0x209c5e581ab1102)) (q (w 0x231c37c88511006 0x2ec41ed89771312 0xe2c3118357080a 0x170422680cd0722) (w 0x113c04b835f0b56 0x3400880290e1a 0x277c72889d487b7 0xf6c5d8897b12c6))))) (q (q (q (q (w 0x16ac2d9839106ae 0x25c20280110052 0x6a1edc00d0716 0x103606c848b1186) (w 0xbf4006838107b5 0x16142a5844d06be 0x394217ec00d012e 0x6921edc0290cde)) (q (w 0xa9c2e0835f0646 0x874093819700ce 0x118c5228559001a 0x336c72480230486) (w 0xf6c131861f0922 0x120c0e488ef110e 0x1fb434a852f023a 0xe0437c88530f6e))) (q (q (w 0xea4337838b11ee 0x25c003837f0722 0x65e006802905fa 0x294c1af8a7311dd) (w 0x2b4c41c8da105c6 0x23dc297819713a2 0xe441d4866f0716 0x1c1c0811d06fe)) (q (w 0x65e00682fd012e 0x20ac48f87ed0805 0x184427b83bd0766 0x8341af8af3125e) (w 0xfcc2e885c111b2 0xe444de8f3d004e 0x341c041a5880a 0xa9e1c0896c8393)))) (q (q (q (w 0x23ea0d2c00d034a 0x294c1af8eb714e6 0x28141c08da112da 0x273400681a5004e) (w 0x6942d98362834b 0x25c17e8197130a 0x31da04bc00d0716 0xe242558d430c82)) (q (w 0x1b9463382c31576 0xd9457281231832 0x1fb43ed8a411006 0x214c4238851075e) (w 0x198c5a7807112a2 0x84c4fd89a90052 0xc44df80971172 0x3412d82af07e6))) (q (q (w 0xb4400683e2832f 0x2a7c02e83891fb2 0x176006861f0922 0x1c40cb812d11b5) (w 0x22e402e872513e6 0xabc4e789fb012e 0xd9c1a7800d0062 0xe8a0cbc0970852)) (q (w 0x5b412080fb0076 0x1e84128403b801a 0x1fcc4258309029e 0x614075803b11b6) (w 0x1edc413806f1126 0x120c03d87ed0f16 0x1fc7d2885310a2 0x1c944f983770df2))))))) (q (q (q (q (q (q (w 0x188c0cb896f0482 0x84c4fd89a90052 0x152c15780971172 0x3401889bf139e) (w 0x2d3c44d884681f7 0x158c1318029137e 0x3b1408e82410062 0x3ec2b180971172)) (q (w 0xa44374197801a 0x55c4938280834b 0x55e0068c1f18fe 0x55c33883b10509) (w 0x98c5ac8c7f0a1e 0x25c45c8029034a 0x65c50380fb0ac6 0xe4a0cbc031137e))) (q (q (w 0x209c1bb800911f2 0x2d3c42988510f16 0x474120826308e2 0x188c01889bf032e) (w 0x22e410989a90052 0x3407d8563012e 0xdb460c88be8013 0x1f6c3c58ae501fe)) (q (w 0x1be44a888530fda 0x3ee1f982050052 0x26fc09a866f00b9 0x3e940818046832f) (w 0xddc63383b30fe6 0x2b2c3f0812313e6 0x1e2c520824107f2 0x211c4b78b5b0fda)))) (q (q (q (w 0x65c37c80fb10a6 0xedc46d89bf040a 0xa44e782af0b6a 0x25c4fd89a91172) (w 0x48e006800913ba 0x1aa46ba846b0ca1 0xdb43ec80831032 0x26fc43782630c3e)) (q (w 0xfcc2b180310596 0x25c45c8123028a 0x21bc13141a58052 0xc416589bf0396) (w 0x158c00489dd0052 0x281c04b88b90246 0x1a2c42341a5834a 0x26fc0c482850016))) (q (q (w 0x244ee80290062 0x25c45c81230ac6 0x472004c1a506ce 0x158c00481a586ee) (w 0x5ea128c00d0246 0x3e9423881850056 0x214c3c5807f0556 0xa437c88511006)) (q (w 0x98c09a8251068e 0x2408e824100c2 0x22e431181230ac6 0x2600689a9012e) (w 0x261c091c00d067d 0x1ec0c141358012 0x9cc3ed854b13f6 0xb544238a41021e))))) (q (q (q (q (w 0x1edc03f8e5d08a2 0x5ee014828510a6 0x23f40bd822713b9 0x1f6c4c382730e96) (w 0x5ee014828510a6 0x26a40fc833311b5 0x30a452a418393f6 0x27742da841b11b6)) (q (w 0x5ec4f98a9f0306 0x1fc14288530f16 0xa401889bf032e 0xabc4e780091172) (w 0x261c0508135012e 0x2cca050c00d0012 0x1e644498549012a 0x10444ee85b502d2))) (q (q (w 0x281c3c5820b1f9a 0x12441ae8853108e 0xc44df8189050a 0x25bc0a2833f0052) (w 0x244c385630602 0x3404b88b90142 0xbe425884328013 0x2561f981d30612)) (q (w 0x209c04a833f1145 0x214444b87ed105a 0x1be42e08853108e 0x17445685671162) (w 0x22cc45280290b66 0xc445480111176 0x2400680071156 0xddc45040a1812e)))) (q (q (q (w 0x28600680970142 0x4d6006855f06c9 0x289452083cb06d5 0x4d41d782f90fc6) (w 0x5a601483f300e2 0x23340b4833f12ed 0xb844db86e50b82 0xb2c02e8b210132)) (q (w 0x28412d85b30d2a 0x1c1da83670022 0x3401889b90012 0x1ea4688827c82d3) (w 0x1e14413830706d6 0x11743318b09144a 0x25443f187e70fd6 0xa41f981d30862))) (q (q (w 0x5ee0068367000a 0x11ac3f88e87094d 0x40c2bf87b91016 0x11bc60e88f90212) (w 0x209c125827112aa 0x2144473882d1006 0x81c37c81b9108e 0x2604154897f12f6)) (q (w 0xa4311817b08f6 0xd9c00280310a96 0x119c227805d0b66 0x294c17b83af0b82) (w 0x2c84372813507aa 0x96c34a82e10596 0x1aa411f417b801a 0x11ac25086430a3a)))))) (q (q (q (q (q (w 0x371441688030afe 0xb94423885104e2 0xff426c82e3169e 0xf540bd82f304ba) (w 0x4d41d78a53066a 0xb84372844f08ce 0x1a54165805d1642 0x1c01486230b66)) (q (w 0xc4008854b04b6 0x2404b8169001a 0x341bb41698142 0x9fc04480ac82f7) (w 0x13a044c00d066a 0x1e3474381a1003e 0x23e460e84c91016 0x74c241894107da))) (q (q (w 0x200c429878b0052 0x3a44ac8851104e 0x200c23780890036 0x211c428887f105a) (w 0x258c55a8b4f00f6 0x257c4b3827b118a 0xf54529817b000a 0x119c2e08135075e)) (q (w 0x2c8417086e5089e 0x16cc34a82cb00ba 0x152c12d80070052 0x5a4086800d0062) (w 0x7e0508009012e 0x2400f80310751 0x23bc07989d0809f 0x209c47b8d3b012a)))) (q (q (q (w 0x294c3f687db105a 0x214c423885107aa 0x198c5a78135119e 0xb8413186e50b82) (w 0xb2c66d8b211386 0xa404b85b30d2a 0x7c4c7839d04b6 0x2840278009000e)) (q (w 0x3400f81a5001a 0x13e3118248803f 0x16ac1ab4095812e 0x26e40388f068143) (w 0xc3c0b2857e81e7 0xd7c01184ad0bf6 0x25dc5ed81150dba 0x23b40508bb101e6))) (q (q (w 0xc40a580990372 0x152c31185b30d2a 0x25400683670022 0xb9a04ac01f0012) (w 0xde4135835f1756 0x20b41a8854b074e 0xa45d886f9108e 0x9c46d84099801a)) (q (w 0x4bc00d854b0aba 0x412079c00d023e 0x4bc00d835f0ab6 0x1bc04c800d023e) (w 0x1c1da838f0906 0x1be44af89b71366 0xc44a28bb10b66 0x7c04a8097009e))))) (q (q (q (q (w 0x13e00680290012 0xa8c2088b331109 0x2c6c44c824304c2 0x2a5444b86dd0356) (w 0x228c1ea85c1176a 0x284458827307b6 0x4445d84990d2a 0x214441388530f6e)) (q (w 0x34014866f0df2 0x41600688b4812b 0x225c184884b0331 0x100c44c8099025a) (w 0x41445180610906 0x22ec45988a50932 0x209c42987ed0022 0xa433786f910a2))) (q (q (w 0x25445082411162 0x7c0278009001a 0x16cc4564095812e 0x2560048097012a) (w 0x170411b827311a9 0x3947d28b5503f2 0x126407880070426 0x290442987b70f16)) (q (w 0xa433786f9108e 0x7e44634105801a 0x23520a5c9810b82 0x90c22889ed03f2) (w 0x2ed454a86dd1636 0x4140a583d50b82 0x1edc24c80f10c46 0xa433786f910a6)))) (q (q (q (w 0x2d52082c00d0d2a 0x12640788fa5046e 0x1be442987b70f16 0x6cc00680290cde) (w 0x188c08289f504e6 0x126404c806e820b 0x3e9408080090566 0x7c02780950426)) (q (w 0x2502037c00d0052 0xc244258fc913fa 0x2144413849901e2 0x214c3f682130806) (w 0x52e014866f0df2 0x52c7ed806f0c19 0xa433786f90906 0x2541598105021a))) (q (q (w 0x2400f8011009e 0xa433781bc82cb 0x3e94080809882d3 0x5a4473803b1662) (w 0x25644bf807b1102 0x19bc37c84990a96 0x4415981050052 0x1b5c29a887e8133)) (q (w 0x98416886bd0602 0x1b741af807b1636 0xf545868bb5152a 0x3434a854b17b6) (w 0x1ec0b2809880f7 0x1be400882b3020a 0x13c00f866f012a 0xee204cc0290012)))))))) (q (q (q (q (q (w 0xd941d783e10236 0x1840378fa50202 0x25c44fa82f306a2 0x43403d809904ae) (w 0x2400382b3020a 0x1be424c80f10022 0x7c027866f012a 0x3e5a037c00d0052)) (q (w 0xa4078866f01f6 0x7645da407b8932 0x90c03d897b07aa 0x1be442987b708a2) (w 0x3434a80290cde 0x212c6af804680f7 0x3ac2e088d10fe6 0x1fc0308fa5030a))) (q (q (w 0x1e2c3f6849901e2 0xa433786f910a6 0xacc4ea801113be 0x25ea023c00d0b66) (w 0x1ec4b180470602 0xacc4ef89d5074a 0x29040378a810b66 0x19bc04a86f9108e)) (q (w 0x24008801f009e 0x1f1a023c00d0052 0x1c4c788ab03f2 0x1c0a587c6809f) (w 0x1bc18088f680df 0x22ac00f804f023a 0x241d4839d000e 0x3404b80470062)))) (q (q (q (w 0x4847668266809f 0x2a74109835f16aa 0x13c4e883131b42 0xea414288530f16) (w 0x22ac00f80290062 0x25c0048007008e 0x16cc4e1401f801a 0x240038047003e)) (q (w 0x22da00fca030013 0x202a023c009012e 0x209c5fe88f90576 0x40c0848a410f0a) (w 0x8a43f187e70fd6 0x4d446c83af088a 0x27c437281b50b82 0xb2c02e82e11642))) (q (q (w 0x261410983f30d2a 0x5ec002825b13ee 0x2e1c0068031137a 0x5ec4b68425140a) (w 0x4bc225404f801a 0x7c027804680df 0x247ce81230012 0xd9c1a7404f803e)) (q (w 0x7a03dc04f012e 0x4ec3ab40958b82 0x2bcc14a81a70d5a 0x23ec2ec83f9125e) (w 0x13c03f89a513ee 0x26f402389850426 0x10945c38a050062 0x25446c80a113e2))))) (q (q (q (q (w 0x266006801f0012 0xa4411e833b01c1 0x21402d8d2f014a 0x30f405e82e7061e) (w 0xde474c85bd06be 0xe9c1328b950132 0x13c2a5809706ca 0x7c05086070062)) (q (w 0x2403d896d06a2 0xd2202dc00d012a 0x73c0878c1d11f2 0x29043d987eb1056) (w 0x1e043c387890f16 0x12b417340858cce 0x23ec1bc830d06be 0x16c1d78a531236))) (q (q (w 0x2140c38101074e 0x25b41a8809511b2 0x28145c389f100f6 0x152c34a84250142) (w 0x1fc4d289f7003e 0x11c4c28213009e 0x340048031137a 0x11e00f80091f3a)) (q (w 0x30e42bf8c6511f5 0x25b436b82730262 0x98416883010d7a 0x12b410380231636) (w 0x27c41af88d90dba 0x17045868115152a 0x10940508bdb140a 0x1fc1ea854b0d2a)))) (q (q (w 0xc42d989db137a 0x2404b88b7001a 0x7e023804f003e 0xab4011c37712d9) (w 0x336c4f84047801a 0x3e74006825b008e 0x7c4e68097116e 0x10da023c0091406)) (q (w 0xb2c6d0831d079e 0x2814501800d0d2a 0x11e0048985008e 0x220c3ab89fd1821) (w 0x1e2c4258403030e 0x2d0c308882b0fda 0x26944fb85d11fc6 0x27c21300fe)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,2576128490155799620174094440783916),(2,1491011),(3,16979533911),(4,15368945785),(5,77077544427642687789269033),(6,53),(8,17114521721),(9,14631420108),(10,65894131807252909323853960),(11,15101280465),(12,1071980420131061933),(13,9798992004),(15,15369691260),(16,1261025489527685125),(17,65974321971240),(18,693328631907169929454030012421),(19,16979599447),(20,1056889),(22,53337382956514403622330319051835121689),(23,515044718533180521813973803150),(24,1876169),(26,8560262142083443769477),(27,14161658060),(29,69218936173709756818759825),(30,77078319199900981972369448),(34,581030329138733121),(35,125906967298088),(36,968374535534575763),(37,140204712583288),(39,21270224095713246818283942333814906905),(40,129659876868988179732037639),(41,7674638256168252833927),(42,4645221509601186605065140856848424),(46,127008962699304),(47,5172581492572484651643414366003252),(48,100609676443681),(52,1961803824876260653513014481622999430490919507541960572932),(53,10330568516987066195975),(55,1031443076353138740),(56,2576165633193640785307732891901977),(57,869264005636980760),(59,10201571352),(60,479138842422789515630427776307415400841247),(64,10330568511489306730504),(65,11474446837527853146167),(66,25669049926197745216942534344334334427857990950920),(68,1031420531667165224),(71,9335097450773685444660),(73,79723788017704),(75,15369183356),(77,1013428126611546232),(78,65892323940758145236664360),(79,4612122915424361177119),(81,8296488536912743199085680914571289),(82,7379382251952721133609),(83,900803498022608937),(84,125354795540508),(85,15302574166),(86,8449401510561984184360),(87,1148541610709164152),(88,154494201946134),(90,779210707002597512),(91,7563957790077264994440),(92,62871706577759590912499848),(93,70927023611991),(97,119860794851473),(98,14462598659850004193286),(99,716152614832693380),(100,71938096854073946101915783),(101,4422080338314117699579800034803847),(102,118211258556468),(105,1148540514956050552),(106,71939646448099337735315495),(107,8449410521610939695156),(108,8523368657784918974599),(109,255041945181172799619887079432),(110,16912424984),(111,38689205319404631670399005),(113,684615321202122776),(114,14093889002892570574913),(118,28412155085388391460806675),(119,174245675508129179252760046605563259461636),(121,1031442525389578389),(122,42373564366741046240971477182202290228),(123,4722938493352997552159),(124,21103644608692608973194863281422131204),(126,15033172055),(127,1396185707164606511),(131,38388006850631809420746781),(133,1130529415048102021),(135,7748613367788507216164435339321352),(136,140202833731774),(137,3568289390562598732611920067987327424508715033),(138,1139548160517480500),(139,968358592548855860),(140,316944085707382498340551000072),(142,963870384137904182),(143,10000425012),(145,1581096),(146,140202833682592),(147,10268876852),(148,711652312061845537),(149,8449315930624192716840),(150,10537312308),(151,10000310324),(163,12617996332615759814681),(166,51509735024641985656579100647662878759),(167,212945636025492529259076435972),(168,87421443301508),(169,1052357243690982083009507156015),(170,968358042658701432),(171,140203236565032),(172,5152306513027436719967798677446801),(174,34897276696675924069929927454561890982078850523161),(176,123710025187543),(177,702645112807104545),(181,864778000343506977),(185,15302066200),(186,4686017983609760628768),(188,106390194929462836482801695),(189,1499176),(191,15100510328),(197,512562491040582404105995206801),(198,14362124374),(199,1148541613527785625),(200,4503172828855548908593704898429048),(205,539802309286178277869270278153),(206,900799098364567561),(207,77076142150776180479615063),(209,140200685854877),(211,316941969976499676303992234004),(215,1040457422433624184),(216,102265185861787),(220,4686017983607143129113),(221,1040457422635458680),(223,4219253766396932070222623862227076),(224,10478448724796764299276),(225,69822587242095604686118999),(227,467994533489602041545992814728),(228,1499289),(229,1148545463832322273),(232,38388006895679900658098201),(235,4095636594410358448172),(239,26296830116540656939950105),(240,8080642276071874658451),(241,38690238206452976041852950),(242,323983210937235315862179579319251872391288),(245,4021840609816753848364),(249,71334556403085101264928918),(251,38690312164586949052014624),(253,69825498456095),(255,2564878373900965340373987521565937212993314857),(256,32946918338680239438708780),(263,316944085707427537635560914952),(271,8412688185092163551364),(273,17114833055),(275,123709488111775),(276,1427420573762594236438610301792774221778329620),(279,1148557008301670452),(280,140202833289361),(281,77077470577600051557072936),(283,402911604426740729721984663035303086448661),(288,127008962437172),(290,38689205319396932068753425),(291,12483698833),(293,71282447736864191189984439664172539924),(294,38388006895662306659917849),(295,864796144030818462),(297,572025878662881311),(298,8032705751524030573694388225458208),(300,1049465172316979241),(301,125905154768936),(302,1008875593884500054),(303,95118829854772),(304,125905692565556),(306,125905155432500),(307,963870386418819095),(308,1026915284114505769),(310,122609976574111),(311,10330613570575056142353),(314,819690320177823768),(316,1148548761964257439),(321,12819341489),(322,1693423836756254761),(325,9408879933364500881543),(326,819750800901324841),(327,1035927981531652137),(328,1035923583015108649),(331,62871669760841433184608308),(332,569519521387309359252769136775),(333,1035927981732978729),(334,1013432526134935672),(335,792329383468474315268573085744),(336,391227742726421315010907529241),(339,84120693030964),(341,99135717629532080812924953),(344,38388006954235494054682697),(346,1148541613729366175),(347,3657466509564589096996329034108500009781051408),(348,255037713018322819097787834388),(349,8052809881137044397161287738605572),(350,7084346956006177234985),(351,33233620878554744332141682337796849689),(352,12987084341975041187857),(356,38689205319392536371265568),(357,15638241320),(358,316938946591958422510832394248),(359,2596329188160407874007276720431124),(360,12483674284),(366,8412688190593211465860),(367,123709488029855),(372,896320791733747847),(373,257515709381291294091886362632),(378,7140255016101789365741372838240281),(381,15638257704),(383,314474552489409746191140593681),(384,12953509940),(385,1008874494372872279),(386,963875881696043072),(387,8215247437956895607509913285705760),(388,67299307011742888816721209636501856285),(389,1148541614467506348),(392,1148544913673740495),(393,117656200593472),(394,122060220342422),(397,1139536612759109672),(398,1139540463667511416),(399,8412616103307057635356),(400,138546787024920),(405,10537107576),(407,4612122911576070422557),(409,1687709),(411,631412290081838163164841181236),(412,55011954666224288915193953),(414,63144982747083934537109856429162414140),(415,12952436776),(416,77078245336349749439611014),(417,15827882929327251660831),(421,11879456808),(423,105565331324969),(424,12282388532),(425,12550823988),(426,12013690932),(428,1139534965237276850),(429,1071982619355644077),(430,9408879935014238224577),(431,2072782),(432,1148544913605656640),(433,15034138720),(434,846774597487591476),(436,1026889992394014806),(439,1148557007630352436),(441,4722803382067118260256),(444,7932924208294994952351),(446,15302664313),(449,8052413747579061154962553893527577),(450,64987400612104734696980625),(451,1148536115768320150),(453,12953264180),(454,9408879935012694573097),(456,15369576601),(458,767594764003532546839159431193),(460,7674624745370176069774),(461,99139259480959275338375193),(463,631418941572179510276503748808),(468,1139528366891671624),(469,68312389427991221124948146),(470,631418941572138969631238234153),(475,15101255881),(477,140202833535135),(481,1139528916714905748),(482,140202833805472),(483,140202833338521),(484,106115557081140),(486,842263300809064500),(488,1148557009174061108),(489,8523368657784717697177),(490,139101174472756),(491,140203236532414),(492,257515709381291294091886379016),(494,103915459944500),(495,1148544913673281576),(509,1148541614467678398),(512,140204712845432),(513,96718788507646093580116000),(514,1253416),(515,2832496845519280909721536447595963016478335118),(516,140200686117036),(517,9408708775685859410080),(518,69823436044574059863941252),(520,106115691282591),(521,38690090803652565368381465),(523,1026875694917255192),(525,15101255840),(527,140200551833772),(531,9408857406568660320428),(533,38690312137547757490790425),(535,2535558721303479567159450793091080),(539,12483698728),(541,2596388611700329732977511947771926),(543,125354929791006),(545,127558718431396),(546,96718788372538105765789725),(547,5172571589350896433175173101985800),(548,56827985787969369835217742328976973849),(550,1031442522436575284),(552,89464311009554755215458329),(554,16912416869),(560,8781690636507643560081),(569,1860091655303389209),(571,125357748330568),(575,1148555359570870449),(578,77077802691065266488008767),(579,14093889002892301967407),(580,138549069291550),(584,127008962355252),(585,963883583378350214),(586,1035941177416278150),(589,15827882929327721422873),(596,8523409190731657134287),(597,1480779323962796200058800211902473),(601,14352044306644888641580),(602,69521425950597087591841926),(604,17114833111),(606,77077470577579708847128616),(611,140202162249881),(612,15053020595190753755202),(615,126457260597391),(618,15237479035874883067945),(622,8449626711987856973876),(627,1860034478551121951),(630,130857454641328),(631,127007486189734),(634,1148541614534811808),(636,1612345848116158543),(660,262472305868950137102397882384),(661,138551887863880),(663,117656066457686),(674,1139548157161881652),(682,140202430939295),(709,7933005263191407755399),(715,1026939475719249972),(721,15301812311),(741,119688342092277903713206338),(754,1013432525396369528),(772,18740379517029239962648584),(773,123709958054086),(777,38690312137556003828006943),(784,15436906723),(791,1139536064412590180),(836,1148544913673478303),(841,1639370194458083372),(849,96718788498638893922623505),(851,1135037413527748780),(855,41873197185626511971852434978646523929),(865,591805161882311353947127013526),(867,1144045712428351662),(870,8412152194057900466201),(902,118210654576692),(907,76473118285205137123434641),(932,1751936540138848260),(933,11437553313091718209561),(934,103365100068916),(936,3579060201952221798408),(938,1823994134176776196),(940,10367646698900910612512),(942,31435871731111196889497625),(946,1769972931565568044),(951,15237587135462763929655),(954,3547409),(956,19949194611137382822494212),(957,10330613570575056158737),(958,1013430327178879126),(959,8781690626611434561671),(962,3449113),(964,3514649),(965,3547417),(970,3547421),(971,3383583),(972,10330505459994743455761),(975,140203236532443),(982,7674561691126296838279),(984,13023869716791220813832),(985,3481897),(989,7010587004609114660999),(990,1783483730447679532),(996,17613609744133712665672854680073576454),(998,84628017435291377369079833),(1000,316944085707396009139298893832),(1001,1337638912679927846),(1002,38690312137559852118704153),(1005,3547447),(1014,3547457),(1017,10330361346456203501573),(1024,3481929),(1025,3514697),(1029,14610298737421724516418),(1032,100615985537171),(1033,227055460081686),(1042,62871669679760696973426833),(1043,3514721),(1046,3383655),(1061,96718788228411921164140573),(1063,38388006751547118584045593),(1066,15101182072),(1069,3416445),(1073,1026930674324283433),(1085,140202162356383),(1089,8215069157966257656968425051930630),(1103,8301967182756440096913),(1106,548888),(1125,119860593524856),(1131,6004316231099598000573751083728900),(1148,12987084341975309688864),(1154,1013431976445812881),(1155,15827882929326312136721),(1156,127557309030589),(1159,1148524020469325969),(1160,11806488233050628382752),(1161,9408974512256620175567),(1164,539806844418294389203784573063),(1166,14942159953224739758086),(1183,38689205287875036433350678),(1188,3209981187697835974676),(1190,106391228194855883369013279),(1195,7674683292164526555269),(1198,4722938491703528972310),(1217,3800358072195683131399),(1228,106115556941876),(1233,1144014365272825887),(1235,80273342496888),(1239,138553766936697),(1276,38689205224816944196427793),(1287,16979525660),(1290,314474552710671593135073992736),(1292,28412966809682178847457288),(1293,11437274089914821238809),(1296,3383639),(1298,3383607),(1305,140203706269907),(1306,972895731106570390),(1312,3383679),(1317,576530577130709023),(1320,972892981387534388),(1321,139100905914420),(1324,119305065267224),(1326,968361341596360756),(1329,125354527105048),(1333,119307280056392),(1334,64987179143083960426365063),(1336,1148555358362935455),(1346,8191327264457543114887),(1347,14093889002891697987639),(1350,93998705134287252797775901),(1351,176475777458214),(1353,84122639728692),(1354,139104060145843),(1356,262470492037476332793191841836),(1359,127008962699471),(1360,105015844151461),(1363,1135012671898640540),(1366,38386604821521011883319304),(1367,1148557007630098484),(1372,125354527137816),(1376,96718788498638894191026193),(1380,5866771763054439981108),(1384,316944085707396009139433111560),(1387,84672462872628),(1390,15237474523478155927583),(1391,118210989957172),(1394,96718788507646094117044256),(1395,9408636702147627589684),(1397,109411407282228),(1398,2810167),(1399,77078356052838589326934068),(1401,38689205319392536505581600),(1407,77078319204407881947021516),(1408,9408623198495705374772),(1409,140204578291884),(1421,71335072983965762107768884),(1426,8597155631330307121300),(1430,3210048738393241862152),(1431,19647073881740212246355976),(1433,869299194304913553),(1437,12987084341976450179097),(1438,56829324605287432133439569433671221335),(1439,1148548761561579679),(1446,8486484173537817460935),(1448,1044961022799282309),(1450,10330505466592283009046),(1452,9408879935014238273736),(1460,14362320982),(1461,1148544912062988454),(1462,9408852906269715611783),(1463,1148548761762881695),(1465,38689205256342141722296352),(1471,96718788498638894392385561),(1475,139650862686305),(1477,7674633752569565028488),(1481,4722938493354943954976),(1482,968374535333118072),(1484,1148555359033942175),(1495,123709958054038),(1501,9408911461310067622054),(1503,140204511650014),(1509,99135754568056224505733137),(1511,227053312335894),(1515,140203706032305),(1517,139103590424753),(1521,1130533264211607716),(1523,11437373174605322436639),(1525,16913301625),(1526,26296830094017161244958745),(1530,316932297389292586809755336712),(1533,14647012062339038109700),(1534,14093889002891899527230),(1536,154485075001366),(1537,12987084341976248877087),(1538,8782540868951955669640180626825224),(1546,140201625657503),(1547,38388006751549868503990294),(1548,1396149973036507155),(1550,12987084358469326430240),(1551,140203236565127),(1556,10330424396301230874632),(1560,65289669037080275546341511),(1566,1004420928095117432),(1568,125356540370998),(1572,38689205287865689376546841),(1575,227061969379350),(1576,9298023808193461977243),(1578,14905446628855839596585),(1581,139653278580857),(1582,1445725857653702718),(1585,549710667370013839713662861458),(1586,968361341193584760),(1587,1720445434922934319),(1599,140203236565190),(1600,1396146124343336982),(1601,122060220711062),(1610,1148538315932352583),(1615,12618144960200965808201),(1616,19949194611138482535448580),(1618,96718788498638895130607647),(1620,21269757543339866656112722941657268249),(1634,14093889002891899428926),(1637,76170591758970140002320532),(1649,702630269400129597),(1650,15301845112),(1651,16913301628),(1654,316951036920110768772467654685),(1658,1396185707835744278),(1659,38690312137547757826342943),(1664,2109531549725444853037173026586632),(1668,257506036793998641153001570312),(1673,14093889002892771729463),(1677,176475777458198),(1687,1035942826683719814),(1688,140204712976577),(1695,7674638256168252850309),(1698,1747456585514975276),(1699,140202833797270),(1716,3800421132487614603289),(1720,4722803382067117948950),(1724,12987084341975510655001),(1725,83571004596248),(1727,10330613566177009647636),(1735,7637672709877039988872),(1736,125354929758238),(1737,1860034479021023257),(1740,127008761307337),(1744,140204712960188),(1745,1148548761964232863),(1747,84628386433217748785111057),(1748,38688024583653881769361430),(1753,8191327264457945718919),(1756,8523395679382683246727),(1759,38690312164585298844901417),(1763,115457101809195093984813111),(1769,96718788228420168440864793),(1779,138553499181212),(1784,125359358943328),(1786,1148536115432775837),(1791,140204511649982),(1793,15302656096),(1803,4827787959666002072814074915397640),(1805,10330568530181138620424),(1806,119305065381912),(1807,274853518764904977228000968708),(1817,8194885800189954724826600075165725),(1818,12987070831177568362525),(1826,1071983720074371111),(1834,14905446628856175190060),(1840,140202632208556),(1841,8523427206779501207699),(1842,1860034478551121945),(1847,140200551743647),(1851,59243416400319521383055493),(1852,123709958053911),(1861,20771337592410081520240230993746149422),(1862,2535563670948496279326200072478766),(1866,8560226109437932413063),(1868,105015642783903),(1870,122060220711065),(1872,3210026233039891406868),(1875,10330505479785952755729),(1879,716156463525953656),(1883,4722803379866618486815),(1886,140204712845519),(1887,2150158270771006118245676664365097),(1890,4685909891719199383577),(1893,1148555357825917087),(1896,1148541615004549240),(1897,4686017983607143137311),(1922,89464347903048400192700433),(1933,1860056471602651158),(1944,128108607766600),(1950,314467903397401870129397424169),(1958,1265559328208117785),(1963,1044949476652220591),(1977,1148557008704413871),(1990,1035953272043544681),(1998,16979525728),(2020,14905446628856040898589),(2028,125908712800453),(2033,3468379739159299039239)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2733475 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x294c6b48f7313e1 0x28140258da112da 0x26f42e088d9009e 0x22dc00680270062) (w 0x280c00f89cd012e 0x3e740238009130a 0x2c92023c0091406 0x81c58d81a70202)) (q (w 0x236436e86df0ba2 0x45454a831d140a 0x1a545ed8da10b82 0xf540138031137a) (w 0xc6c00685b313b6 0x273402385b30b2a 0x25c45b8a030062 0x1bac004c01f0012))) (q (q (w 0x242028076803f 0x16e00f88b6808f 0x152c2c28a350665 0xf041068a1480ef) (w 0x1ec03b88d880f7 0x11340aa81af13e2 0x24375800d0012 0x1de004804716d2)) (q (w 0x1dc04ac6eb1309 0x10347ec40778012 0x152c06c801b1cc6 0x34226870d0b0a) (w 0x224420388fa812f 0x28540f8820903ea 0x23645a684cf0782 0x27c42da85a50afa)))) (q (q (q (w 0x1bac4ed829d02aa 0x1614066844d012e 0x241c8871506ce 0x11c0048b69001a) (w 0x1de004809500ee 0x118204bc00d1591 0xd9c10e83330d86 0x3cf471a89f111b2)) (q (w 0x23ec4488133104e 0xbfc4ae8869137a 0x17441f98dc70dd6 0x2439a83911496) (w 0x187204ac009012a 0x41c47d82210bca 0x242da88d90782 0x16940098531003e))) (q (q (w 0x25407e858f0b62 0x25400f8984812b 0x11e02d804700ee 0x16a03bc35503c1) (w 0x11e00680470716 0x21c19b80b70185 0x3d40a880970036 0x16b410b812715ce)) (q (w 0x5542bc4087801a 0x152c066844d01a6 0x25600689cd1c3a 0x2662b1809f06c5) (w 0xcb413986671a01 0x7c44f883c100fa 0x13d400588d91122 0x232c76885b5120a))))) (q (q (q (q (w 0x2642c785a50b62 0xe444de800907e2 0x158c502838b130a 0xcb406d400b801a) (w 0x111204cc52700fa 0x135204fc273151e 0x2a62050c4710cce 0x21643fe884b067a)) (q (w 0xfbc1f480a10fc6 0x37c1b985cf013e 0x21c46c83c1041a 0x199c23880991122) (w 0x28144fb8367000a 0x341c589850e86 0x341328b50813f 0x25c0c98cca8143))) (q (q (w 0x28475789a703da 0x144c1a084d30dbe 0xe345ac86710a1e 0x27c430f8c7f183e) (w 0xd9c0048709013e 0x23ec50289bd024e 0xe442b183630016 0x2c47d80af001a)) (q (w 0x101400f8a05012a 0x39da005c05b008e 0x22400d84670126 0xf3410c815905a2) (w 0xb2c12d812d14ba 0x340374047801a 0x328401587d080b7 0x22440ce852704de)))) (q (q (q (w 0x1409e88fb008e 0x2439a871506ce 0x26f4109898311b2 0x7c018805d13e2) (w 0x23ea037c00d0016 0x11c413886b02ba 0x6743ec87db077e 0x6140f18cf51b52)) (q (w 0x27dc1b3800500de 0x1744f88031137a 0x84c00487350e2a 0x7c46c83f30016) (w 0x10c447c8e8c80df 0x20ac0a9808997fa 0x28944168a410fd6 0x1e043c387890f16))) (q (q (w 0x27dc1b3800500de 0x27c410981f707e6 0x2439a89bd00ba 0x1be00f80310016) (w 0x9419387650189 0x1dd457289111582 0x18f468940258fda 0x94402886b0946)) (q (w 0x149c1378ca10056 0x23ec0238891033a 0xd9c002813d0282 0x84c0fb871513ee) (w 0x1cd44de805d13e2 0x2364018800b0012 0x96006806f003e 0x67424f80470541)))))) (q (q (q (q (q (w 0x7c018800b137a 0x2439a871500ba 0x84c0128184808f 0x236403780470016) (w 0x121c0444025803e 0x1e2c52087eb1056 0x1cd40fb87810f12 0x8a408480ee808f)) (q (w 0xfcc02380250782 0x27dc1b380050426 0x27c4018800b137a 0x276c004873500ba) (w 0xcfc4c24025803e 0x3400f802500df 0x23ec2ac8232804b 0x2c099813d0af2))) (q (q (w 0xb2c22180d30a96 0xa62044c00d04b6 0x2b407489a700aa 0x1b40ce87790256) (w 0x6140c0802100ce 0x26f40058367000a 0x10dc02e854b0062 0x7c46c812d079a)) (q (w 0x3a2a036c00d04b6 0x374c601817904ee 0x23e41b380051436 0x232a049c2130e86) (w 0x12f42d689a700aa 0x20ac04988fb14ba 0x1e243c58a250fd6 0x2240f1806d0f02)))) (q (q (q (w 0x236409683cd086e 0xc42a589bd13ee 0x110c069805d13e2 0x1d0c00f825b0596) (w 0x3400582130012 0x7bc16c81c080ab 0x11145bf83e71caa 0x84c3a187ed0f2a)) (q (w 0x31440f7406d8782 0xb4c3728e6f06ca 0x1c2c34886930c66 0x1b4415886111f2) (w 0x133c119883501e6 0x5042bf88fb1106 0x188c0998137027a 0x27dc1b380050e12))) (q (q (w 0x174018854b137a 0x96c165844301a6 0x2c10987430852 0x7c02a83c1036e) (w 0x286a036c00d0012 0x2a9c3a64089951a 0x15fc03189a70526 0x22447d84bd18ca)) (q (w 0x2c1b3870904d6 0x110c069805d0a96 0x10a400f825b0596 0x3400483c1036e) (w 0x6741a580ac80c7 0x612044c00d00ce 0x18c044821300da 0xc4004874300aa))))) (q (q (q (q (w 0x7aa031c00b003e 0x111447c83e907de 0x216c3f5882b0e16 0x1e0c3c4878b0eb2) (w 0x84c02a83c100c6 0x26f400486230e86 0x1bc00f80310016 0x7c4ed8025140a)) (q (w 0x39e460b4025801a 0x96c1658443053a 0xf04005817702c6 0x23640048123130a) (w 0x7c4e680250b6a 0x24243a64055801a 0x2db430589a71a5e 0xa7402a8a0507f6))) (q (q (w 0x96c165844300ba 0x160402d854b0062 0x3400f89cd004a 0x3f8c03a8778804b) (w 0x174c3a88ea101da 0x341098367000a 0x23ec0cd8b2c80ab 0x84c46c85ad00aa)) (q (w 0x1564ed89bd028a 0x61408c87591531 0x1d7413582770112 0x78c4fb8367000a) (w 0x84c3a1893f1ae2 0x1764de8471028a 0x216c03482db0e15 0xcbc41588230fda)))) (q (q (q (w 0x35fc24f81031af2 0xd9c00281850042 0x5143a1821303c6 0x23e410040218782) (w 0x1d6442d882b0e16 0x17401087830f16 0x27c423880550782 0xd9c002862302ae)) (q (w 0x35c40e88a0513ee 0x84c0048743127e 0x26f40058025028a 0x8600f89db0062) (w 0x8402ac1231309 0xad447d4021803e 0xf9c1f983f1140a 0x16d46718da880bb))) (q (q (w 0x16b404e4063828a 0x1122034c00d0e9a 0x1a41ee836d15da 0x5dc031812902c6) (w 0x2f3c3c08ea71122 0x1a60068145137a 0x1b6450286b910a9 0xd2c2a480690e6e)) (q (w 0x2f3c3c08ea71122 0x940a289bd0012 0x110c02e800b0062 0x7c01082cb04b6) (w 0x16d40b14069801a 0x72c502873700c6 0x110c02e806913e2 0x96c0bb80090596))))))) (q (q (q (q (q (q (w 0x84005801f004a 0x8600f8055001a 0x582012ca9f0665 0x1762c08baf0efa) (w 0x18240c387d3046d 0x141398667008e 0xfcc109807f06ce 0x944f84047801a)) (q (w 0x243118047004b 0x16d44ed89bd13ee 0x2c010801f0062 0x20141cd857e808f) (w 0x34246548c050266 0x17c4488527065a 0x199c59788fb0bfa 0x844de807f04e6))) (q (q (w 0x243a180310a96 0x2c2da89db0426 0x3400f8047140a 0x2462023c01f004a) (w 0x2f2c448834d0b7e 0x7401588030036 0x1411b8ca10f6a 0x9cc2da89db06ce)) (q (w 0x23642d68a5d0cce 0xa00ec00d0282 0x23e41b582d5183a 0x28943d9882b054a) (w 0x61c3c087870f16 0xd9c00281f70572 0x1cd4333827300fe 0xe141cc84108007)))) (q (q (q (w 0x224419980cf0a6a 0x4cc00e80030422 0x93447d821b13ee 0x23642da89db04e6) (w 0x761398c008007 0xe6469f8c650321 0xccc61e80cf0a6a 0x1dec448834d0b7e)) (q (w 0x23ec10d8003003a 0x23642da89db049a 0x740c2400384e6 0x37d447d813d03fa) (w 0x276c03f8003140a 0x261401288d90b6a 0x840048623008e 0xc400588d9137a))) (q (q (w 0x220c7194003803e 0xd9c00287e30f02 0x11ac26a8141026e 0x199c1038133070e) (w 0x1c2c47c8d44803b 0x1d6442d882b0966 0x61430487830f16 0x2cbc50288fb003a)) (q (w 0x27dc3a183c100f6 0x9cc10389bd00fe 0x23e42e58b3a803b 0x8dc5fd87b5104e) (w 0xd9c00281870fe6 0x199c139820700fe 0xcc2012c00d0e6a 0xc1c16a85270f96))))) (q (q (q (q (w 0x43c22882a50c2e 0x1e2c52087b31056 0xd9c00287810f0e 0x199c139820700fe) (w 0xac01281848057 0x96103807f0e6a 0x4c7ec86dd09b9 0x3054538887b0aaa)) (q (w 0x30a2015c00d082a 0xac47d813d1802 0x744c28025140a 0x1fc4fb80090c46) (w 0x26f4139800b0006 0x76010801f0062 0xe3438085f30e61 0x6a012c1bb0d66))) (q (q (w 0x36e42bf8aeb00ee 0x6ec05085f518ca 0x3430f854b0ce2 0x240db83670672) (w 0x273400e89f10006 0x94502402b803e 0xd9c00e89f10056 0x7600f89cd0042)) (q (w 0x142012c273109d 0x1e743a480c108ea 0x5f4081810911ae 0x1f5c3ec87b30f12) (w 0x22440f8813d0e96 0x89c04d841b11f6 0x9cc03f8367000a 0x944c2800d0cce)))) (q (q (q (w 0x10f41a74025937a 0x1ecc22882430e9a 0x4441f383710fae 0x9cc0bb8367078a) (w 0x4cc6328171001a 0x28146a38b6d073e 0x24311863b004a 0x84005817706ce)) (q (w 0xc2a58031137a 0x744ed858100b6 0x2152001c01f139a 0x160400189f10952) (w 0x27342a5801d13b6 0x123c32b4003803e 0x5200ec0a500ae 0x914448834d0a6a))) (q (q (w 0x292c2e8898511f6 0x560a281d10e6a 0x96502835d069d 0x1ad4050801d002a) (w 0x187c1b380090ce2 0x26f40108d6913e2 0x158c2df85ad0026 0xc400581770006)) (q (w 0x1aa43b74015803e 0x5140c28e170f02 0x16d44ed401d87e6 0x5600f80150057) (w 0x7610287370039 0x11e10387350fa9 0x28941ca86b510a9 0x11c4ed861f0f02)))))) (q (q (q (q (q (w 0x27c400a88d90ce2 0xc44de80211ad2 0x7c004800b0006 0x152414b8b3280a3) (w 0x1443cc80579122 0x104402389db028a 0x26142488a4b11f6 0x5446c8671003a)) (q (w 0x1fc0018d6913e2 0x2c0108031137a 0x16c4006801f0012 0x5446c804713b6) (w 0x7c004800b0006 0xffc7a68c2880a3 0x399423580d480bf 0x51470b871b1432))) (q (q (w 0x232c1a983aa80c7 0x1ad41e482d1006e 0x1244208861f0d6e 0x18c3c04037801a) (w 0x51403f82030f32 0xdc02b8d6913e2 0x1044028804713b6 0x2614248805f11f6)) (q (w 0x5446c8671003a 0x1fc0018d6913e2 0x2c0108031137a 0x16c4006801f0012) (w 0x2364004804713b6 0x7c0058003002a 0x158c0bb8367004a 0x2c0018d6913e2)))) (q (q (q (w 0x7c01889bd0042 0x59c0b7801a8007 0x2e2c0805d00b6 0x341a882870f75) (w 0x22dc00182a6802b 0x8a00ec00d003e 0x86006801f0006 0x23ec01d89f91121)) (q (w 0x26f41b283af19ee 0x1d0c03080310042 0xd44004800b13b6 0x4b4001801f12da) (w 0x241c3da4023801a 0x23ec01d88911e0a 0x2364011824303f6 0x9044f880210cce))) (q (q (w 0x276c0048743137a 0xc4001896d0016 0x1b1a011c00d003e 0x1a641a2835b03e6) (w 0xd44120829106f2 0x18ac36b4025801a 0xde41b283190db2 0x941628aa70676)) (q (w 0x10c23a8ad10a3a 0x404081814f0266 0x1fcc5aa88fb1122 0x21467b89f9030e) (w 0x1c5401181b70782 0xd444d289f70e12 0x26f4010866700fe 0x742a5824113e2))))) (q (q (q (q (w 0x1d0c03084290062 0x25b44e6800b13b6 0x34004801f0006 0x963a189f88047) (w 0x73429a80d112ad 0x7140e340378666 0x2941bd8049062e 0x32401b8b95134e)) (q (w 0x1aec0128891048e 0xf341b282d1075e 0x840bb89bd0012 0xc400e800b13b6) (w 0x4b41a880d7083e 0x34001801f12da 0x329475f8112804b 0x1fa447c8c0302f2))) (q (q (w 0xa8c3da87b3104e 0x9945ca837b04d6 0x26944fb80250486 0x26f4010866700fe) (w 0xc400e824113e2 0x2c4ed874300c2 0xd4406b841f0012 0xc00f896d025a)) (q (w 0x149c5684025801a 0xec1c3889108d6 0x1fc01288fb02da 0x27c44de80210cce) (w 0x184018801d0482 0x25b400589db0e86 0x34004801f0006 0x69c3e482c8804b)))) (q (q (q (w 0xba41cb8c830b8e 0x10a41a8841f07ca 0x340b7804300c2 0x2b4464a88ca806f) (w 0x14c28e85350a82 0x5bc01b834505de 0x18403f89a513ee 0x344fc889111b2)) (q (w 0xee4158078806f 0x10ec3c58759064a 0xdec1cb813316aa 0xd44384841f07ca) (w 0x343a180610852 0x34bc265802e8087 0x171c2bf84b5099e 0xd441bd83e715e6))) (q (q (w 0x1cb2023c00d00c2 0x16c233857117c6 0xd140238b9506ea 0xdc14880430d32) (w 0x26944fb8709154e 0x152c12089f10cce 0x23641e089f91122 0x844de80090e86)) (q (w 0x75411c803113b6 0x7c4b6800b004a 0x10a400e81770006 0xfac01d4037801a) (w 0x2fd43c5875907ea 0xee1e08743030e 0x4041a8803706c9 0x18401288d90076)))))))) (q (q (q (q (q (q (q (w 0xc4b6800b13b6 0x26f400e802100fe 0x7c4fb89a50062 0x80201bc00d0012) (w 0x1c2c47c8c0302f2 0x1ebc3da885b104e 0x2e541bd826b0546 0x984132842f083e)) (q (w 0x269431180370486 0x84333807f06a2 0x7412089f1137a 0xf043a180610062) (w 0x276c004802511b2 0x7c001896d0016 0x379c24a4037801a 0x5b4210838705d2))) (q (q (w 0x90401880090e12 0x7c4b6800b06a2 0x23ea005c00d0006 0x2814012800b006e) (w 0x2e00f89cd0046 0x2c011c3011309 0x34001801f12da 0x62c19d81e48017)) (q (w 0x35c04b83331d32 0x23640998219025a 0x13c50c82bf0d52 0x199c1a885d10562) (w 0x23ec004874300c2 0x9044f884710ea2 0x1fc005800312da 0x7401889bd0042)))) (q (q (q (w 0x269a012c00d003e 0x232c00a8ecb0216 0x16fc2d688111602 0x10841a8812d01ae) (w 0x34001801f12da 0x216c100870a802b 0xf0405187830eb2 0x94502801511b2)) (q (w 0x158c30385950c46 0x202c3a888fb02ee 0x11c408c83730992 0x1d0c10789f7134a) (w 0x9044f886670012 0x2c00e802100fe 0x25b40308031137a 0x560068003003e))) (q (q (w 0x232a012c01f0056 0xb4351402b835a 0xaa016c667065a 0x179411281e9113e) (w 0x216c270870a8057 0x1e0c2ee85db0a52 0xde0c28a1907b2 0xae74c802b05a1)) (q (w 0xd9401780cf10a9 0x20940158261068a 0x7c4b683510b62 0x3411285490006) (w 0xadc22982aa8057 0x20043aa8c9f09f2 0xfb462a8a21105a 0xb3c17587810f0e))))) (q (q (q (q (w 0xac080818717ea 0xdc09981390286 0x23641e0802d1122 0x1cdc55688fb004a) (w 0x26944fb80090c46 0x74010866700fe 0xc44de800b08e2 0x25b4030824113e2)) (q (w 0x7c00a89db0006 0x11c40ef4009801a 0x2f8c23182b4804b 0x9447d8b990842) (w 0x111c73082610d32 0x8403f8009140a 0x26f40058471003a 0x18412089f10062))) (q (q (w 0x544ed800312da 0x25b4011800d003e 0xe006801f0006 0x2082004cd6913a9) (w 0x38ca005c94d09ce 0x1fb4413820d0612 0xcb43d882c0802b 0x243c47d401d80fa)) (q (w 0x7e10881fd1122 0xc02010c00d04bd 0x341b24023801a 0xae006811e804b) (w 0xd42016c00d025d 0x341a9402f801a 0xde00683d48063 0x294201dc00d1525)))) (q (q (q (w 0x343864043801a 0x1260068aae808f 0x165a027c00d0a89 0x343664051801a) (w 0x15e006811680a7 0x2b7a02dc00d15ad 0x34039405d801a 0x18e0068aee80bf)) (q (w 0x1d32034c00d0641 0x34093406d801a 0x1ce006899880df 0xe2a03ac00d011d) (w 0x340304077801a 0x1e6006822e80c3 0x105a03dc00d06dd 0x341e84085801a))) (q (q (w 0x23e00682748113 0x26f2006c00d0199 0x276a049c9cd1ad2 0x32a04ac0fd04ba) (w 0x8ec147829b058a 0x2362c5808d14da 0xb1c1d0826900d9 0x15e00180570362)) (q (w 0x57c6d985170119 0x17429680570036 0x25b202bc00d00de 0x147430989650dda) (w 0x3d5c027406d8006 0xc8c62e829e809f 0x943708031009e 0x268c2ec806d00ea)))))) (q (q (q (q (q (w 0xc31d82590e2a 0x23cc37688fa8063 0x15c16e803f0062 0x11c20285ab06be) (w 0x5ac38a8b8700de 0xc6001863b0a96 0x261201fc003087d 0xc023c97d0dda)) (q (w 0x13c129803e809f 0x15e2e0803f80d2 0xc62c28031009d 0x1c545c380f711e9) (w 0xfcc0ba404f82d6 0x171c07b88e511f6 0x2e1c027848b1d3a 0x13e1af816b0e2a))) (q (q (w 0x23c4c28ed311cd 0xfc0b58031009e 0x2ac001817300ae 0xc60018e030006) (w 0xc01fc6eb19c9 0xc0dc8c40809f 0x23ea02bc0031b22 0x15e02b896d0856)) (q (w 0x25644c281b911cd 0xc438a8b8700ae 0x6a018c0031c06 0x15e02e8583150a) (w 0x7fa02ec00317d5 0xf0c1af83d30dda 0x1c240378585080a 0x1b6001805d14c6)))) (q (q (q (w 0x340ad8c3d0629 0x2aa006c06d116e 0xc023800d0006 0xac1368056801b) (w 0x17402bc3c30b7a 0x39403880a880db 0xc37c88471482 0x3fc0a6836a80e3)) (q (w 0x33140eb408d87e6 0x2343ed808310d6 0x2b9421882d70766 0x1bb44f183f30426) (w 0x13470f40838006 0xdac1b68d130212 0x2894520824b1832 0x26d404187e30fd6))) (q (q (w 0xc7c31d86ed13c6 0x1742e080711f1a 0xc02983f300da 0x13600180051882) (w 0xc4f3805708a9 0x1760018ce480af 0x220c0c2800117f5 0x319c7e484ab0f7a)) (q (w 0xb5c3ed878b1832 0xfcc21883b315ca 0xc246338fc88003 0x10c457280011056) (w 0x3202000c3f30426 0x4247e4861101f2 0x209c125830911f2 0x443588690fb6))))) (q (q (q (q (w 0x26f44fb832b11b2 0x10c4572805d00ae 0x952000c3f30426 0x92c47c81090576) (w 0x1e1460c8a0f104e 0x1f8c3f387eb144a 0x26f402e8a030002 0x25b44fb83f300ae)) (q (w 0x1c545c38005009a 0xc4006821300a6 0x11c00180ab0006 0x60018e030006) (w 0x3600181c914c5 0x34018c05302f5 0xb400d40478006 0xc445b402b8056))) (q (q (w 0xc00080470392 0x212000c0031c06 0x48c000402d8dda 0x10a4029802c8063) (w 0x37c400180310002 0x14c01840478006 0x1dc02389db116e 0x372000c0030002)) (q (w 0x35ec45b4031800e 0xc12023c001080a 0x2e4a026c5631d8a 0x17444c283f30426) (w 0x1bac02640578176 0x11e000804700ae 0x168a026c1c912d9 0xc4d740578006)))) (q (q (q (w 0x5ec4b6406d800e 0x11e000804700da 0xc0238ce50dd6 0x941628268808f) (w 0xd474a8075051a 0x12046cc852d0dca 0xd6001835f09de 0x16446df89f11e62)) (q (w 0x21a2036c3670932 0x2364543886b002a 0x174403689bd0b82 0x1c01d89f70176) (w 0x261445b804d0002 0x11c4528069000e 0xc67340158002 0xca41de82c88077))) (q (q (w 0x1ef2026c2130ba2 0x1faa036c3f707da 0x33b43de84030936 0x1b402682130ba2) (w 0x2ec2e88383009a 0xec0038a0f13ee 0x1c4c3404d8002 0x54026806d930a)) (q (w 0x5602780470002 0x27ca023c0e3116d 0x2cea026ca030826 0x170446c8f1b1042) (w 0x2ec2e8804d000e 0x13603b8047028a 0x1c47d87171121 0x1e046d3803b006e))))))) (q (q (q (q (q (q (w 0x292c02686771026 0x11c05d85d1028a 0x4744b6404d80ee 0x13403ac02300e3) (w 0x400a85630246 0x1e042398b32809b 0x81c1228b551122 0x170446c89bd11f6)) (q (w 0x174401d8037000e 0x1dc0238a4b028a 0x13409180750176 0xfc00080150ac6) (w 0x1bc403440158006 0x279c31789e8806f 0xc0c4ed403b8006 0x274c37880150002))) (q (q (w 0x16cc000c003002a 0x279a00ac00313d2 0x5600180150dd6 0x144631403f8dda) (w 0x5fa026c0030a96 0x543788001007e 0x261403b88b68003 0xfe20288b6802b)) (q (w 0xc4f385a306d1 0x4445d40518002 0x100450240759156 0x1bb4041c001139a) (w 0x1014023408580a2 0x1d2042c069010a 0x18c1ac40758002 0x3af42de87270026)))) (q (q (q (w 0x1884214808900f6 0x142031ca050c76 0x18c501407b8dda 0x1240018001139a) (w 0x1ec4e68a03140a 0xfc462440498002 0x88c47d8f9d00c7 0x2140008027140a)) (q (w 0x1ec501804912da 0x1260bd80510de2 0xc00086ed06d1 0x2162358b6a80a3) (w 0x1e7c00b84ed15fd 0x23600182fb0d66 0x279c359808908a9 0x2734502804913e2))) (q (q (w 0x226001800100f6 0xfa047c0451d6d 0x88c22a403f80f6 0x279c031c06311f6) (w 0x1ec4b68045140a 0xc0008089007e 0xd2c0ce82cc812f 0x23ec36c803d0646)) (q (w 0xf7c3cf801700f2 0x27c44b682fb0d66 0x276c0448a050092 0xfc0bb807b012e) (w 0xfc470b40798002 0xd2c47d8129033a 0x23417d86b307be 0x5dc03c8027007a))))) (q (q (q (q (w 0x27c44b68a05007e 0x25c4ed80890092 0xf60bd800100f6 0xc0008c5b1409) (w 0x442d18312807f 0xc000803f007a 0x215201ec03d00aa 0x1262c6861b1862)) (q (w 0xc4f380110075 0x2f9c1a187d88077 0x1b4013822311f6 0x17c139818d000e) (w 0xf403484b9012a 0x19dc01a40558002 0x26c40378591006b 0x17e01e88ab138e))) (q (q (w 0x26f44f8806f0069 0x17c003804714b2 0xec03484b900aa 0x12e4038803d007e) (w 0x22da01ac069007e 0x13c01a403b80ea 0xee0e4803a806b 0x22da023c1c90069)) (q (w 0xd401d80470b46 0x1bac29740358006 0xee00880350c0e 0x12bc36b82bd0a35) (w 0x28cc12780430d4e 0x63c08886b91226 0x17b42a180770462 0xf42d285b10026)))) (q (q (q (w 0xec00380438006 0xfc01a860714d6 0xee0e4800308ee 0x26f40e485b30085) (w 0xd43038a6b0076 0xd60018173007e 0xd401dc5a300a5 0xc6f88003007a)) (q (w 0xf400180528087 0x279c0228062808f 0xc01a803f008e 0xd3405a840a808b) (w 0x6144488067045a 0x1cc00f81451b4e 0x2144f8401f807a 0x399456e814704d6))) (q (q (w 0x23ec00f87811442 0x7e01e81a3033e 0x27c447d82730015 0x280c3a38d310446) (w 0x174000803d130a 0x1ac0c0891d10e2 0x2364103814502ee 0xd401f8985003e)) (q (w 0x253447d400b807a 0x20ac22a80270446 0x261400f800b0f16 0x11c0028177008a) (w 0xc01f89e7006a 0x10c4ed804312da 0x33940258a02800b 0x10c001803f0017)))))) (q (q (q (q (q (w 0x8c4c24005800a 0x1402189bc803f 0xd40bb834e800b 0x442013c03d0852) (w 0x261409288550872 0xfc013831300ae 0x9e0008005076e 0x10e001837d0009)) (q (w 0x1b5c17682f10049 0x398442a83450d72 0x150c01785b11da2 0x22c2af8048808b) (w 0x8d402180450056 0x5dc09285b50776 0x1401f8027006a 0xdf400f40358852))) (q (q (w 0xc0028027006a 0x441d4852a800b 0x16002803f137a 0x87c16e80590efd) (w 0x6a402d40278006 0x1eb4073801b048e 0x2cfc009854109e6 0x2e200dc1510d66)) (q (w 0x79a01ac3450a82 0x17dc2ce805b018e 0x6c73780350026 0x14d40df401b82a2) (w 0x9a00dc01b0996 0x1acc037801b032a 0x119405980408037 0x17dc3808bbe804f)))) (q (q (q (w 0x2dbc4ab40358026 0xd429a85ff019e 0x1bc00d8091004e 0x11fc32b40278d66) (w 0x2e2c073828d1606 0x1acc24980350a82 0x363c01e8e6f001e 0x6c01980390042)) (q (w 0x20c01b400f804e 0x279c4b688fb011e 0x6e0008003012a 0x2b445b9826b0909) (w 0xcb4293807d003a 0xccc2ff803d042a 0x19b404c89f10d66 0x279c4b689cd0e86))) (q (q (w 0x21c2638891012a 0xc01e822300d2 0x3a00ec8b70002 0x27e44f88891043a) (w 0x27343a183c1013e 0x131c04a896d11b2 0xf411180690932 0x1a400e8ab90002)) (q (w 0x1403d801b0446 0x22da007c003007e 0x36007800d0392 0x10a4007c34f0079) (w 0x23c200dc00d02ee 0x214c3c5825d0f9a 0x401e8029050a 0xc00680050076))))) (q (q (q (q (w 0x88c5f5400d807a 0x36001803f001a 0x6c00680030015 0xc016400b807e) (w 0x56005800d802a 0x1aba007c1a3001d 0xf44b788db040e 0xbd4244800f0dd6)) (q (w 0x214c3c5800702ee 0x214441388471442 0x126443180290df2 0x22003c003007a) (w 0xf4003896306c2 0x1e00080110626 0x364c13583e71775 0x614235878109ce))) (q (q (w 0x27c40fe87510d66 0x99c4b6809311f6 0x1fc24c803d0ac6 0x39144a44009807a) (w 0x332c10381011432 0x155446c86dd0dbe 0x68c35981c31bfe 0x16540a289f1082a)) (q (w 0x5dc4b68093130a 0xf411180470ac6 0x1fc24c80470012 0x1c4ed803d000e) (w 0x2c01f8005002a 0x8c375806c800f 0x7c00080110626 0x1e01f800b000e)))) (q (q (q (w 0x4c18882591225 0x27342d985b10b4a 0x26001803d00a2 0x10b2005c4990062) (w 0xfc446c83c11a36 0x7c4115832d0292 0x25b4501889111f6 0x8c41e385b3078a)) (q (w 0x2c45b803d0b1e 0x1424c803f0012 0x72455c4009800e 0x1c00485b300d2) (w 0x313c39740098006 0x24006400b8d66 0x16c40ee83fa8013 0x16042f4841b009a))) (q (q (w 0x5dc4e6800d9a8e 0x2fb447d400f8932 0x2c46d14011807a 0x27c40b186b3030a) (w 0x442da814502ee 0x25b401e807f1ad2 0x24002807b001e 0x62007c007007e)) (q (w 0xc441d640118646 0x106c11a8855068a 0xf42da830b05be 0x9644898854802b) (w 0xc01e85b30932 0x342400884268037 0x1b7c59e826b0512 0x37fc00985c70dba))))))))) (q (q (q (q (w 0x1acc01781110e5e 0x92008c03d0f3e 0xbb4178828b0056 0xc8c00c86d70026) (w 0x16d446c83c1085a 0x1840178bbf0dba 0x5c35985b31406 0x19401540138f3e)) (q (w 0x29c012826b06ea 0x91c55082831a12 0x6423580bf0646 0x171c768844703b6) (w 0xf9c20c841f0026 0x1e5c51087eb0022 0x4fc70d87810f12 0x6c359868911f6))) (q (q (w 0x279c3368015139a 0x1fc0bb849900f6 0xfc21480050012 0x3c030802f000e) (w 0x27c2007c003007a 0xf424c896d0126 0x3b4400587808023 0x2364204869f0102)) (q (w 0x16d41eb88fb0dae 0x9e45eb8017028a 0x1acc3cf896d130a 0x3418980570022) (w 0xf403f81770932 0x1c002803f0002 0xdf2000c00f0012 0x3c000801f0006)))) (w 0xe 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h81 h92 h106 h110 h120 h123 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2733475 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3656,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z787,Z4161,Z787,Z787⟩,Z1573,Z2429⟩,⟨⟨Z162,Z3903,Z162,Z162⟩,Z969,Z1797,(R u120 Z2692 120)⟩,⟨⟨Z459,Z3981,Z459,Z459⟩,(R u21 Z1141 21),(R u37 Z1970 37),(R u121 Z3143 121)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4073,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u92 Z1423 92),(R u106 Z2250 106),Z3432⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3758,(R u1 Z37 1),(R u1 Z37 1)⟩,Z810,Z1598,(R Z2537 u81 81)⟩,⟨⟨Z187,Z3924,Z187,Z187⟩,(R Z1011 u28 28),(R Z1839 u44 44),Z2797⟩,⟨⟨Z496,Z4018,Z496,Z496⟩,Z1180,Z2020,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨(R Z644 u5 5),Z4092,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u85 Z1481 85),(R u101 Z2317 101),Z3495⟩⟩,⟨⟨⟨Z87,Z3825,Z87,Z87⟩,(R u21 (R u1 Z842 1) 21),Z1659,Z2613⟩,⟨⟨Z305,Z3943,Z305,Z305⟩,(R u21 Z1049 21),Z1868,Z2850⟩,⟨⟨Z520,Z4036,Z520,Z520⟩,Z1222,(R u120 Z2053 120),Z3277⟩,⟨⟨(R Z695 u46 46),Z4113,(R Z695 u46 46),(R Z695 u46 46)⟩,Z1516,(R u110 (R u106 Z2374 106) 110),Z3524⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3879,(R u65 Z129 65),(R u65 Z129 65)⟩,Z927,Z1754,Z2651⟩,⟨⟨Z402,Z3963,Z402,Z402⟩,(R u85 Z1103 85),(R u37 Z1908 37),(R u121 Z2941 121)⟩,⟨⟨Z548,Z4055,Z548,Z548⟩,(R u92 Z1325 92),(R (R u106 Z2167 106) u122 122),Z3339⟩,⟨⟨Z764,Z4141,Z764,Z764⟩,Z1545,Z2409,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3663,(R u1 Z11 1),(R u1 Z11 1)⟩,Z791,Z1583,Z2443⟩,⟨⟨Z173,Z3909,Z173,Z173⟩,Z980,Z1801,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z470,Z3989,Z470,Z470⟩,(R u21 Z1145 21),(R u101 Z1986 101),Z3158⟩,⟨⟨Z592,Z4078,Z592,Z592⟩,(R u92 Z1431 92),Z2256,Z3437⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R u1 Z43 1),(R u1 Z43 1)⟩,Z814,Z1606,Z2579⟩,⟨⟨Z193,Z3928,Z193,Z193⟩,Z1016,(R Z1844 u44 44),Z2806⟩,⟨⟨Z502,Z4022,Z502,Z502⟩,Z1193,(R Z2035 u56 56),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z656,Z4099,Z656,Z656⟩,(R u85 Z1490 85),(R u110 Z2359 110),Z3505⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3859,(R u1 Z92 1),(R u1 Z92 1)⟩,Z897,(R u101 (R u65 Z1698 65) 101),(R Z2619 u59 59)⟩,⟨⟨Z332,Z3947,Z332,Z332⟩,(R u85 Z1064 85),(R u37 (R Z1888 u5 5) 37),(R u120 Z2888 120)⟩,⟨⟨Z531,Z4041,Z531,Z531⟩,(R u120 Z1226 120),(R u120 Z2057 120),Z3317⟩,⟨⟨(R u110 Z706 110),Z4127,(R u110 Z706 110),(R u110 Z706 110)⟩,Z1527,Z2383,Z3546⟩⟩,⟨⟨⟨Z146,Z3885,Z146,Z146⟩,(R Z932 u81 81),Z1761,Z2661⟩,⟨⟨Z406,Z3967,Z406,Z406⟩,(R u85 Z1107 85),(R u101 Z1932 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z555,Z4059,Z555,Z555⟩,Z1358,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3352⟩,⟨⟨Z773,Z4146,Z773,Z773⟩,Z1554,Z2414,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,(R u65 Z21 65),(R u65 Z21 65)⟩,Z795,Z1587,(R (R Z2458 u44 44) u46 46)⟩,⟨⟨Z178,(R Z3915 u124 124),Z178,Z178⟩,(R Z985 u81 81),Z1811,Z2753⟩,⟨⟨(R Z483 u42 42),Z3999,(R Z483 u42 42),(R Z483 u42 42)⟩,(R u85 Z1158 85),(R u101 Z1996 101),(R u110 Z3204 110)⟩,⟨⟨(R u92 Z605 92),Z4084,(R u92 Z605 92),(R u92 Z605 92)⟩,(R (R u92 Z1444 92) u124 124),(R u106 Z2264 106),Z3452⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3792,(R u65 Z63 65),(R u65 Z63 65)⟩,Z821,(R Z1629 u28 28),(R Z2588 u122 122)⟩,⟨⟨Z285,Z3933,Z285,Z285⟩,Z1022,Z1848,(R Z2830 u56 56)⟩,⟨⟨Z506,Z4027,Z506,Z506⟩,(R Z1206 u56 56),(R u120 Z2045 120),(R Z3263 u123 123)⟩,⟨⟨(R Z668 u69 69),Z4104,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1501,(R u110 (R u106 Z2366 106) 110),Z3510⟩⟩,⟨⟨⟨Z113,Z3863,Z113,Z113⟩,Z908,Z1724,(R Z2641 u123 123)⟩,⟨⟨Z336,Z3952,Z336,Z336⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1894 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z539,Z4045,Z539,Z539⟩,(R u121 Z1265 121),(R u121 Z2102 121),Z3322⟩,⟨⟨(R u110 Z717 110),Z4132,(R u110 Z717 110),(R u110 Z717 110)⟩,Z1537,Z2388,Z3570⟩⟩,⟨⟨⟨Z152,Z3891,Z152,Z152⟩,Z944,Z1773,(R u120 Z2674 120)⟩,⟨⟨(R u65 Z434 65),Z3972,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1111 85),(R u110 (R u101 Z1939 101) 110),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z559,Z4064,Z559,Z559⟩,(R (R Z1366 u28 28) u59 59),Z2203,Z3384⟩,⟨⟨Z777,(R Z4151 u124 124),Z777,Z777⟩,Z1559,Z2418,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3722,(R u65 Z32 65),(R u65 Z32 65)⟩,Z805,Z1592,(R u110 Z2465 110)⟩,⟨⟨Z183,Z3919,Z183,Z183⟩,Z996,Z1818,(R u120 Z2792 120)⟩,⟨⟨(R u106 Z489 106),(R Z4011 u124 124),(R u106 Z489 106),(R u106 Z489 106)⟩,(R u85 Z1168 85),(R u101 Z2000 101),Z3220⟩,⟨⟨Z618,Z4088,Z618,Z618⟩,(R u21 Z1449 21),(R u110 (R u101 Z2304 101) 110),Z3465⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3820,(R u65 Z67 65),(R u65 Z67 65)⟩,Z826,(R u92 Z1638 92),(R Z2593 u122 122)⟩,⟨⟨Z289,Z3938,Z289,Z289⟩,(R u92 Z1032 92),Z1862,(R u120 Z2840 120)⟩,⟨⟨Z516,Z4032,Z516,Z516⟩,(R u120 Z1217 120),(R u120 Z2049 120),Z3270⟩,⟨⟨Z677,Z4108,Z677,Z677⟩,Z1512,(R u110 Z2370 110),Z3517⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3873,(R u65 Z118 65),(R u65 Z118 65)⟩,Z923,(R u106 Z1749 106),(R Z2646 u123 123)⟩,⟨⟨Z353,(R Z3958 u124 124),Z353,Z353⟩,(R u21 Z1079 21),(R u101 Z1901 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z544,Z4050,Z544,Z544⟩,(R u121 Z1277 121),(R u110 (R u106 Z2154 106) 110),Z3328⟩,⟨⟨Z748,Z4136,Z748,Z748⟩,Z1541,Z2392,Z3578⟩⟩,⟨⟨⟨Z158,Z3898,Z158,Z158⟩,Z956,Z1785,(R u120 Z2680 120)⟩,⟨⟨(R u65 Z446 65),Z3976,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1130 21),(R u37 Z1959 37),(R (R (R Z3077 u28 28) u44 44) u59 59)⟩,⟨⟨Z566,Z4069,Z566,Z566⟩,Z1384,(R Z2219 u123 123),Z3417⟩,⟨⟨Z782,(R Z4157 u124 124),Z782,Z782⟩,Z1563,Z2425,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3658,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z788,(R Z4165 u124 124),Z788,Z788⟩,Z1577,Z2430⟩,⟨⟨Z163,Z3904,Z163,Z163⟩,Z971,Z1798,(R Z2697 u124 124)⟩,⟨⟨Z460,Z3983,Z460,Z460⟩,(R u21 Z1142 21),(R u37 Z1971 37),(R u121 Z3144 121)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4074,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u92 Z1425 92),(R u106 Z2251 106),Z3433⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R u1 Z39 1),(R u1 Z39 1)⟩,Z811,Z1599,Z2541⟩,⟨⟨Z188,Z3925,Z188,Z188⟩,(R Z1013 u28 28),(R Z1840 u44 44),Z2798⟩,⟨⟨Z497,Z4019,Z497,Z497⟩,Z1182,Z2022,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z645,Z4093,Z645,Z645⟩,(R u85 Z1482 85),(R u101 Z2322 101),Z3496⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,Z883,(R u37 (R u1 Z1666 1) 37),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R Z323 u5 5),Z3944,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 (R Z1059 u5 5) 21),Z1869,Z2851⟩,⟨⟨Z521,Z4037,Z521,Z521⟩,(R u120 Z1223 120),(R u120 Z2054 120),Z3280⟩,⟨⟨(R Z697 u46 46),Z4124,(R Z697 u46 46),(R Z697 u46 46)⟩,Z1517,(R u110 Z2375 110),Z3525⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,(R u65 Z130 65),(R u65 Z130 65)⟩,Z928,(R u106 Z1755 106),Z2655⟩,⟨⟨Z403,Z3964,Z403,Z403⟩,(R u85 Z1104 85),(R u37 Z1909 37),(R u121 Z2942 121)⟩,⟨⟨Z550,Z4056,Z550,Z550⟩,(R u92 Z1328 92),Z2170,Z3341⟩,⟨⟨Z766,Z4142,Z766,Z766⟩,Z1547,Z2411,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3665,(R u1 Z16 1),(R u1 Z16 1)⟩,Z792,Z1584,Z2444⟩,⟨⟨Z174,Z3910,Z174,Z174⟩,Z982,Z1808,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z471,Z3990,Z471,Z471⟩,Z1154,(R u101 Z1987 101),(R (R Z3182 u46 46) u61 61)⟩,⟨⟨(R u92 Z597 92),Z4079,(R u92 Z597 92),(R u92 Z597 92)⟩,(R u92 Z1432 92),Z2258,Z3439⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,(R u1 Z44 1),(R u1 Z44 1)⟩,Z816,Z1614,Z2580⟩,⟨⟨Z247,Z3930,Z247,Z247⟩,(R u92 Z1017 92),Z1845,Z2823⟩,⟨⟨(R u106 Z503 106),Z4024,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1196,Z2042,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z657,Z4100,Z657,Z657⟩,(R u85 Z1493 85),(R u110 (R u106 Z2361 106) 110),Z3506⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3860,(R u1 Z101 1),(R u1 Z101 1)⟩,Z898,(R u101 (R u65 Z1703 65) 101),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z333,Z3948,Z333,Z333⟩,(R u85 Z1066 85),(R u101 Z1889 101),(R u120 Z2892 120)⟩,⟨⟨Z532,Z4042,Z532,Z532⟩,(R u120 Z1227 120),(R u121 (R u106 Z2093 106) 121),Z3318⟩,⟨⟨(R u110 Z707 110),Z4128,(R u110 Z707 110),(R u110 Z707 110)⟩,Z1530,Z2385,Z3550⟩⟩,⟨⟨⟨Z149,Z3886,Z149,Z149⟩,Z936,Z1765,Z2662⟩,⟨⟨(R u1 Z408 1),Z3968,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1108 85),(R u110 (R u101 Z1933 101) 110),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z556,Z4060,Z556,Z556⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3372⟩,⟨⟨Z774,Z4147,Z774,Z774⟩,Z1556,Z2415,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3716,(R u65 Z23 65),(R u65 Z23 65)⟩,Z796,Z1588,(R Z2459 u46 46)⟩,⟨⟨Z179,Z3916,Z179,Z179⟩,(R Z988 u81 81),Z1813,(R Z2776 u56 56)⟩,⟨⟨(R Z484 u42 42),Z4001,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u85 Z1159 85),(R u101 Z1997 101),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u92 Z610 92),Z4085,(R u92 Z610 92),(R u92 Z610 92)⟩,(R (R u92 Z1445 92) u124 124),Z2267,Z3454⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3810,(R u65 Z64 65),(R u65 Z64 65)⟩,Z823,(R Z1631 u28 28),(R Z2589 u122 122)⟩,⟨⟨Z286,Z3934,Z286,Z286⟩,(R u92 Z1026 92),Z1849,(R u120 Z2837 120)⟩,⟨⟨Z512,Z4028,Z512,Z512⟩,Z1214,Z2046,Z3265⟩,⟨⟨(R Z669 u69 69),Z4105,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1503,(R u110 (R u106 Z2367 106) 110),Z3512⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3864,(R u65 Z115 65),(R u65 Z115 65)⟩,Z920,Z1725,(R Z2642 u123 123)⟩,⟨⟨Z343,Z3953,Z343,Z343⟩,Z1076,(R u101 Z1895 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z541,(R Z4047 u124 124),Z541,Z541⟩,(R u121 Z1268 121),(R u121 Z2106 121),Z3323⟩,⟨⟨Z718,Z4133,Z718,Z718⟩,Z1538,Z2389,Z3572⟩⟩,⟨⟨⟨Z155,Z3895,Z155,Z155⟩,Z945,Z1774,Z2676⟩,⟨⟨(R u65 Z437 65),Z3973,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1112 85),(R u110 (R u101 Z1940 101) 110),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z560,Z4065,Z560,Z560⟩,(R u92 Z1369 92),Z2205,Z3388⟩,⟨⟨Z778,Z4152,Z778,Z778⟩,Z1560,Z2420,Z3635⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3724,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z806,Z1595,(R u110 Z2476 110)⟩,⟨⟨Z184,Z3920,Z184,Z184⟩,Z999,Z1824,(R u120 Z2793 120)⟩,⟨⟨Z491,Z4013,Z491,Z491⟩,(R u85 Z1169 85),Z2009,Z3221⟩,⟨⟨Z619,Z4089,Z619,Z619⟩,(R u21 Z1455 21),(R u110 (R u101 Z2310 101) 110),Z3467⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3821,(R u65 Z68 65),(R u65 Z68 65)⟩,Z827,(R u92 Z1643 92),Z2594⟩,⟨⟨(R Z297 u69 69),Z3939,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u92 Z1035 92),Z1865,(R u120 Z2841 120)⟩,⟨⟨Z517,Z4033,Z517,Z517⟩,(R u120 Z1218 120),Z2050,Z3271⟩,⟨⟨Z692,Z4109,Z692,Z692⟩,Z1513,(R u110 Z2371 110),Z3519⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3874,(R u65 Z126 65),(R u65 Z126 65)⟩,Z924,Z1750,Z2647⟩,⟨⟨Z375,Z3959,Z375,Z375⟩,(R u21 Z1080 21),(R u101 (R Z1904 u69 69) 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z545,Z4051,Z545,Z545⟩,(R Z1282 u81 81),(R u110 (R u106 Z2156 106) 110),Z3333⟩,⟨⟨Z749,(R Z4138 u124 124),Z749,Z749⟩,Z1542,Z2394,Z3579⟩⟩,⟨⟨⟨Z159,Z3900,Z159,Z159⟩,Z957,Z1788,(R u120 Z2685 120)⟩,⟨⟨(R u65 Z449 65),(R Z3978 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u21 Z1131 21),(R u37 Z1960 37),(R u121 Z3132 121)⟩,⟨⟨Z567,Z4070,Z567,Z567⟩,(R Z1393 u123 123),(R Z2220 u123 123),Z3418⟩,⟨⟨Z783,Z4158,Z783,Z783⟩,Z1566,Z2426,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3660,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z789,(R Z4166 u124 124),Z789,Z789⟩,Z1580,Z2432⟩,⟨⟨Z164,Z3906,Z164,Z164⟩,Z972,Z1799,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z462,Z3985,Z462,Z462⟩,(R u21 Z1143 21),(R u37 Z1972 37),(R u121 Z3150 121)⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4076 u124 124),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u92 Z1426 92),(R u106 Z2253 106),Z3434⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,(R u1 Z40 1),(R u1 Z40 1)⟩,Z812,Z1600,Z2571⟩,⟨⟨Z191,Z3926,Z191,Z191⟩,(R Z1014 u28 28),(R Z1842 u44 44),Z2799⟩,⟨⟨(R u106 Z500 106),Z4020,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1187,Z2026,(R Z3236 u59 59)⟩,⟨⟨Z647,(R Z4097 u124 124),Z647,Z647⟩,(R u85 Z1487 85),(R u110 (R u106 Z2356 106) 110),Z3500⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3854,(R u1 Z90 1),(R u1 Z90 1)⟩,Z894,(R u37 (R u1 Z1672 1) 37),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R Z326 u5 5),Z3945,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1060 85),Z1870,Z2852⟩,⟨⟨Z522,Z4038,Z522,Z522⟩,(R u120 Z1224 120),Z2055,Z3283⟩,⟨⟨Z700,Z4125,Z700,Z700⟩,Z1519,(R u110 Z2379 110),Z3540⟩⟩,⟨⟨⟨Z139,Z3881,Z139,Z139⟩,Z929,(R u106 Z1756 106),Z2656⟩,⟨⟨Z404,Z3965,Z404,Z404⟩,(R u85 Z1105 85),(R u37 Z1911 37),(R u121 Z2943 121)⟩,⟨⟨Z551,Z4057,Z551,Z551⟩,(R Z1339 u122 122),Z2188,Z3347⟩,⟨⟨Z771,Z4143,Z771,Z771⟩,Z1550,Z2412,Z3615⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3668,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z793,Z1585,(R (R Z2456 u44 44) u46 46)⟩,⟨⟨Z176,Z3911,Z176,Z176⟩,(R Z983 u81 81),Z1809,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z473,Z3993,Z473,Z473⟩,(R u85 Z1156 85),(R u101 Z1988 101),Z3193⟩,⟨⟨(R u92 Z599 92),Z4080,(R u92 Z599 92),(R u92 Z599 92)⟩,(R u92 Z1434 92),(R u106 Z2260 106),Z3449⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3784,(R u1 Z45 1),(R u1 Z45 1)⟩,Z817,(R Z1627 u28 28),Z2583⟩,⟨⟨(R Z270 u5 5),Z3931,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u92 Z1020 92),Z1846,Z2824⟩,⟨⟨(R u106 Z504 106),Z4025,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1199,(R u120 Z2043 120),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z660,Z4101,Z660,Z660⟩,Z1496,(R u110 (R u106 Z2362 106) 110),Z3508⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3861,(R u1 Z102 1),(R u1 Z102 1)⟩,Z899,(R u101 (R u65 Z1704 65) 101),Z2627⟩,⟨⟨Z334,Z3949,Z334,Z334⟩,(R u85 Z1068 85),(R u101 Z1890 101),(R u120 Z2898 120)⟩,⟨⟨Z534,Z4043,Z534,Z534⟩,(R u120 Z1228 120),(R u121 (R u106 Z2096 106) 121),Z3319⟩,⟨⟨(R u110 Z713 110),(R Z4130 u124 124),(R u110 Z713 110),(R u110 Z713 110)⟩,Z1532,Z2386,Z3564⟩⟩,⟨⟨⟨Z150,Z3887,Z150,Z150⟩,Z941,Z1770,Z2663⟩,⟨⟨(R u1 Z411 1),Z3969,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1109 85),(R u101 Z1934 101),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z557,(R Z4062 u124 124),Z557,Z557⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R Z2195 u44 44) u59 59),Z3375⟩,⟨⟨Z775,Z4148,Z775,Z775⟩,Z1557,Z2416,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R u65 Z25 65),(R u65 Z25 65)⟩,Z797,Z1589,(R Z2460 u44 44)⟩,⟨⟨Z180,Z3917,Z180,Z180⟩,Z989,Z1814,(R u120 Z2790 120)⟩,⟨⟨Z486,Z4003,Z486,Z486⟩,(R u85 Z1166 85),(R u101 Z1998 101),Z3211⟩,⟨⟨(R u92 Z611 92),Z4086,(R u92 Z611 92),(R u92 Z611 92)⟩,(R (R u92 Z1446 92) u124 124),(R Z2274 u124 124),Z3458⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3816,(R u65 Z65 65),(R u65 Z65 65)⟩,Z824,(R Z1632 u28 28),(R Z2591 u122 122)⟩,⟨⟨Z287,Z3935,Z287,Z287⟩,Z1027,Z1853,(R u120 Z2838 120)⟩,⟨⟨Z513,Z4029,Z513,Z513⟩,(R u120 Z1215 120),(R u120 Z2047 120),Z3267⟩,⟨⟨(R Z670 u69 69),Z4106,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1504,(R u110 (R u106 Z2368 106) 110),Z3514⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,(R u65 Z116 65),(R u65 Z116 65)⟩,Z921,Z1728,(R Z2644 u123 123)⟩,⟨⟨Z346,Z3954,Z346,Z346⟩,(R u21 Z1077 21),(R u101 Z1896 101),(R u120 Z2908 120)⟩,⟨⟨Z542,Z4048,Z542,Z542⟩,(R u121 Z1271 121),(R u121 Z2109 121),Z3325⟩,⟨⟨Z724,Z4134,Z724,Z724⟩,Z1539,Z2390,Z3575⟩⟩,⟨⟨⟨Z156,Z3896,Z156,Z156⟩,Z946,Z1775,Z2677⟩,⟨⟨(R u65 Z440 65),Z3974,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1128,(R u101 Z1941 101),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z562,Z4066,Z562,Z562⟩,(R u92 Z1373 92),Z2214,Z3399⟩,⟨⟨Z780,Z4153,Z780,Z780⟩,Z1561,Z2421,Z3639⟩⟩⟩,⟨⟨⟨⟨Z35,Z3733,Z35,Z35⟩,Z808,Z1596,(R Z2486 u128 128)⟩,⟨⟨Z185,Z3922,Z185,Z185⟩,Z1008,Z1825,(R u120 Z2794 120)⟩,⟨⟨(R u106 Z492 106),Z4015,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u85 Z1170 85),Z2011,Z3231⟩,⟨⟨Z621,Z4090,Z621,Z621⟩,(R u21 Z1461 21),(R u110 (R u101 Z2311 101) 110),Z3488⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R u65 Z69 65),(R u65 Z69 65)⟩,Z829,(R u92 Z1644 92),Z2600⟩,⟨⟨(R Z298 u69 69),Z3940,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1038,Z1866,(R u120 Z2842 120)⟩,⟨⟨Z518,Z4034,Z518,Z518⟩,Z1220,(R u120 Z2051 120),Z3274⟩,⟨⟨(R Z693 u46 46),(R Z4111 u124 124),(R Z693 u46 46),(R Z693 u46 46)⟩,Z1514,(R u110 (R u106 Z2372 106) 110),Z3521⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R u65 Z127 65),(R u65 Z127 65)⟩,Z925,(R u106 Z1752 106),Z2649⟩,⟨⟨Z400,Z3960,Z400,Z400⟩,(R u21 Z1081 21),Z1905,(R u121 Z2939 121)⟩,⟨⟨Z546,Z4052,Z546,Z546⟩,Z1288,(R u106 Z2158 106),Z3335⟩,⟨⟨Z756,Z4139,Z756,Z756⟩,Z1543,Z2399,Z3602⟩⟩,⟨⟨⟨Z160,Z3901,Z160,Z160⟩,Z959,Z1791,(R u120 Z2686 120)⟩,⟨⟨(R u65 Z450 65),Z3979,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1133 21),(R u37 Z1961 37),(R u121 Z3137 121)⟩,⟨⟨(R Z586 u28 28),Z4071,(R Z586 u28 28),(R Z586 u28 28)⟩,(R u92 Z1421 92),(R Z2221 u123 123),Z3425⟩,⟨⟨Z784,Z4159,Z784,Z784⟩,Z1571,Z2427,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3661,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z790,Z4167,Z790,Z790⟩,Z1582,Z2435⟩,⟨⟨Z172,Z3908,Z172,Z172⟩,Z979,Z1800,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z465,Z3987,Z465,Z465⟩,(R u21 Z1144 21),(R u101 Z1985 101),Z3155⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4077,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u92 Z1428 92),Z2254,Z3436⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,(R u1 Z41 1),(R u1 Z41 1)⟩,Z813,Z1601,Z2574⟩,⟨⟨Z192,Z3927,Z192,Z192⟩,(R Z1015 u28 28),(R Z1843 u44 44),Z2804⟩,⟨⟨(R u106 Z501 106),Z4021,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1190,Z2029,Z3257⟩,⟨⟨Z648,(R Z4098 u124 124),Z648,Z648⟩,(R u85 Z1488 85),(R u110 Z2358 110),Z3501⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3858,(R u1 Z91 1),(R u1 Z91 1)⟩,Z896,(R u101 (R u65 Z1692 65) 101),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z331,Z3946,Z331,Z331⟩,(R u85 Z1062 85),(R u37 Z1874 37),Z2858⟩,⟨⟨Z528,Z4040,Z528,Z528⟩,Z1225,(R u120 Z2056 120),(R Z3286 u56 56)⟩,⟨⟨Z705,Z4126,Z705,Z705⟩,Z1525,Z2382,Z3545⟩⟩,⟨⟨⟨Z141,Z3883,Z141,Z141⟩,(R Z930 u81 81),(R u106 Z1758 106),Z2657⟩,⟨⟨Z405,Z3966,Z405,Z405⟩,(R u85 Z1106 85),(R u37 Z1915 37),(R u121 Z2944 121)⟩,⟨⟨Z554,Z4058,Z554,Z554⟩,Z1341,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3351⟩,⟨⟨Z772,(R Z4145 u124 124),Z772,Z772⟩,Z1553,Z2413,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3670,(R u65 Z19 65),(R u65 Z19 65)⟩,Z794,Z1586,(R (R Z2457 u44 44) u46 46)⟩,⟨⟨Z177,Z3913,Z177,Z177⟩,(R Z984 u81 81),Z1810,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z476,Z3997,Z476,Z476⟩,(R u85 Z1157 85),(R u101 Z1995 101),(R u110 Z3194 110)⟩,⟨⟨(R u92 Z601 92),Z4083,(R u92 Z601 92),(R u92 Z601 92)⟩,(R u92 Z1437 92),(R u106 Z2262 106),Z3451⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3789,(R u65 Z62 65),(R u65 Z62 65)⟩,Z819,(R Z1628 u28 28),Z2586⟩,⟨⟨Z284,Z3932,Z284,Z284⟩,Z1021,Z1847,(R Z2829 u56 56)⟩,⟨⟨(R u106 Z505 106),Z4026,(R u106 Z505 106),(R u106 Z505 106)⟩,(R Z1205 u56 56),Z2044,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R Z666 u69 69),Z4102,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1500,(R u110 Z2365 110),Z3509⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3862,(R u1 Z103 1),(R u1 Z103 1)⟩,Z906,Z1712,Z2639⟩,⟨⟨Z335,Z3951,Z335,Z335⟩,(R u85 Z1073 85),(R u101 Z1892 101),(R u120 Z2901 120)⟩,⟨⟨Z538,Z4044,Z538,Z538⟩,Z1229,(R u121 (R u106 Z2100 106) 121),Z3321⟩,⟨⟨(R u110 Z715 110),Z4131,(R u110 Z715 110),(R u110 Z715 110)⟩,Z1533,Z2387,Z3566⟩⟩,⟨⟨⟨Z151,Z3888,Z151,Z151⟩,Z943,Z1771,Z2667⟩,⟨⟨(R u1 Z417 1),Z3971,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1110 85),(R u110 (R u101 Z1936 101) 110),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z558,Z4063,Z558,Z558⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R Z2196 u41 41) u59 59),Z3378⟩,⟨⟨Z776,Z4149,Z776,Z776⟩,Z1558,Z2417,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3721,(R u65 Z27 65),(R u65 Z27 65)⟩,Z804,Z1591,(R (R Z2461 u44 44) u46 46)⟩,⟨⟨Z182,Z3918,Z182,Z182⟩,Z995,Z1817,(R u120 Z2791 120)⟩,⟨⟨Z488,Z4006,Z488,Z488⟩,(R u85 Z1167 85),(R u101 Z1999 101),Z3219⟩,⟨⟨Z613,Z4087,Z613,Z613⟩,Z1447,(R (R (R Z2299 u41 41) u46 46) u61 61),Z3460⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3818,(R u65 Z66 65),(R u65 Z66 65)⟩,Z825,(R u92 Z1633 92),(R Z2592 u122 122)⟩,⟨⟨Z288,(R Z3937 u124 124),Z288,Z288⟩,(R u92 Z1029 92),Z1855,(R u120 Z2839 120)⟩,⟨⟨Z515,(R Z4031 u124 124),Z515,Z515⟩,Z1216,Z2048,Z3268⟩,⟨⟨Z671,Z4107,Z671,Z671⟩,Z1511,(R u110 Z2369 110),Z3515⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,(R u65 Z117 65),(R u65 Z117 65)⟩,Z922,(R Z1737 u42 42),(R Z2645 u123 123)⟩,⟨⟨(R Z347 u69 69),Z3956,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u21 Z1078 21),(R u101 Z1898 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z543,Z4049,Z543,Z543⟩,(R u121 Z1274 121),(R u110 (R u106 Z2144 106) 110),Z3327⟩,⟨⟨Z747,Z4135,Z747,Z747⟩,Z1540,Z2391,Z3577⟩⟩,⟨⟨⟨Z157,Z3897,Z157,Z157⟩,Z954,Z1782,(R u120 Z2679 120)⟩,⟨⟨(R u65 Z443 65),Z3975,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1129,Z1958,(R u58 Z3063 58)⟩,⟨⟨Z565,Z4067,Z565,Z565⟩,(R u92 Z1375 92),(R Z2217 u123 123),Z3415⟩,⟨⟨Z781,(R Z4156 u124 124),Z781,Z781⟩,Z1562,Z2424,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3756,(R u1 Z36 1),(R u1 Z36 1)⟩,Z809,Z1597,(R u121 Z2516 121)⟩,⟨⟨Z186,Z3923,Z186,Z186⟩,(R Z1010 u28 28),Z1837,(R u120 Z2795 120)⟩,⟨⟨(R u106 Z495 106),Z4017,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u85 Z1171 85),Z2016,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z622,Z4091,Z622,Z622⟩,(R u85 Z1475 85),(R u101 Z2316 101),Z3489⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3824,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 (R u1 Z836 1) 21),(R Z1656 u128 128),Z2601⟩,⟨⟨Z300,Z3941,Z300,Z300⟩,(R u21 Z1046 21),Z1867,Z2849⟩,⟨⟨Z519,Z4035,Z519,Z519⟩,(R u120 Z1221 120),Z2052,Z3276⟩,⟨⟨(R Z694 u46 46),Z4112,(R Z694 u46 46),(R Z694 u46 46)⟩,Z1515,(R u110 (R u106 Z2373 106) 110),Z3522⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3878,(R u65 Z128 65),(R u65 Z128 65)⟩,Z926,(R u106 Z1753 106),Z2650⟩,⟨⟨Z401,Z3961,Z401,Z401⟩,(R u21 Z1086 21),(R u37 Z1906 37),(R u121 Z2940 121)⟩,⟨⟨Z547,Z4053,Z547,Z547⟩,(R (R Z1309 u25 25) u28 28),(R u110 (R u106 Z2161 106) 110),Z3337⟩,⟨⟨Z761,Z4140,Z761,Z761⟩,Z1544,Z2401,Z3606⟩⟩,⟨⟨⟨Z161,Z3902,Z161,Z161⟩,Z968,Z1796,Z2689⟩,⟨⟨Z455,Z3980,Z455,Z455⟩,(R u21 Z1140 21),(R u37 Z1969 37),(R u121 Z3138 121)⟩,⟨⟨(R Z587 u44 44),Z4072,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u92 Z1422 92),(R Z2222 u123 123),Z3427⟩,⟨⟨Z786,Z4160,Z786,Z786⟩,Z1572,Z2428,Z3654⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
