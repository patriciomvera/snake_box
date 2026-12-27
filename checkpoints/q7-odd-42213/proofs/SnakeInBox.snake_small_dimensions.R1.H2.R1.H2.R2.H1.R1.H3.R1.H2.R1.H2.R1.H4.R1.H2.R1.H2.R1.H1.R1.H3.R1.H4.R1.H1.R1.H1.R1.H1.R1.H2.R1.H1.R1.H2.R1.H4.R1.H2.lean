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
private def s2733470 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12953460911) (lf 14564270233) (lf 3424599)) (node (lf 12013723795) (lf 35738221912093) (lf 15504023779) (lf 86871887822876)) (node (lf 10478020867438799962124) (lf 1613893) (lf 16040911055) (lf 125356405981236)) (node (lf 30239724216359) (lf 5302181903) (lf 3482023) (lf 139653010145376))) (node (node (lf 10000375941) (lf 12685058227) (lf 16980385949) (lf 3539303)) (node (lf 12147957909) (lf 139100905906333) (lf 131407277777095) (lf 139648446742556)) (node (lf 35736342749213) (lf 56630687883271) (lf 2056419) (lf 138550679928886)) (node (lf 10920940892388331929636) (lf 14027448521) (lf 3359007) (lf 10920940892388331929636))) (node (node (lf 22541666164743) (lf 12819292311) (lf 69825364418591) (lf 3506559)) (node (lf 118207768879251) (lf 106115691372703) (lf 15638257865) (lf 11274616867)) (node (lf 123705863954589) (lf 12101532530700077023300) (lf 16846119099) (lf 14362894422)) (node (lf 128655344124076) (lf 1777875) (lf 3375413) (lf 128655344124076))) (node (node (lf 918828892453707908) (lf 4228341787) (lf 140202699514015) (lf 10200834072)) (node (lf 10805780631) (lf 11806492703664705601584) (lf 13429788191944845393964) (lf 109962437656616)) (node (lf 24741763391493) (lf 1925327) (lf 140203706269886) (lf 13422649416)) (node (lf 7449485359) (lf 999917878962176150) (lf 3522881) (lf 7449485359)))) (node (node (node (lf 1204359) (lf 11879686289) (lf 1794203) (lf 3318163)) (node (lf 15944596496403) (lf 68723570810909) (lf 128108474425541) (lf 100066027552796)) (node (lf 6936696433977169445004) (lf 13758963909) (lf 16040714415) (lf 138550545711156)) (node (lf 56627600613383) (lf 16040730831) (lf 3211535) (lf 138553766936676))) (node (node (lf 13221798021) (lf 12148056213) (lf 16980222109) (lf 3309935)) (node (lf 12147925125) (lf 35738356244535) (lf 1071984270166999238) (lf 105563719991326)) (node (lf 53330676293663) (lf 127007486189767) (lf 1728691) (lf 109964048269376)) (node (lf 11342766245) (lf 123709085556937) (lf 3211559) (lf 11342766245))) (node (node (lf 22541666230281) (lf 1499317) (lf 123710025162959) (lf 98965710602256)) (node (lf 118209782161559) (lf 140200686117023) (lf 15638241449) (lf 13422362659)) (node (lf 123705863954577) (lf 12101532530700077006856) (lf 16980484285) (lf 15302418532)) (node (lf 7315267629) (lf 118761350267028) (lf 3522869) (lf 7315267629))) (node (node (lf 113810124972175) (lf 12819325083) (lf 1843297) (lf 105563317338136)) (node (lf 32437673631771) (lf 12953575613) (lf 16980484301) (lf 126455112319016)) (node (lf 55528088969221) (lf 5436448837) (lf 70927023611969) (lf 123159664394326)) (node (lf 11879702695) (lf 15101272279) (lf 3211591) (lf 11879702695)))) (node (node (node (lf 1409359877) (lf 7084346957107568115856) (lf 1843419) (lf 3490145)) (node (lf 29138736029701) (lf 139100906021045) (lf 1044961022799544484) (lf 109961632350236)) (node (lf 105014032031895) (lf 15369609413) (lf 9372022478413690945710) (lf 13087719478)) (node (lf 127005338443943) (lf 13893165199) (lf 3408153) (lf 138553901154406))) (node (node (lf 2617434119) (lf 1396149973036613654) (lf 69825498701915) (lf 3449251)) (node (lf 47830433718291) (lf 69823350956087) (lf 1908841) (lf 117658348077086)) (node (lf 53330676293661) (lf 127007486173319) (lf 827445) (lf 126456722931776)) (node (lf 8560081976655523119240) (lf 14027399313) (lf 3457321) (lf 8560081976655523119240))) (node (node (lf 84122371432583) (lf 1581237) (lf 123710025097375) (lf 109960827043856)) (node (lf 118209782145159) (lf 140200551833759) (lf 1908905) (lf 15435874339)) (node (lf 106113677893777) (lf 7969930299079227113608) (lf 1720445434923434078) (lf 16912449603)) (node (lf 11879686285) (lf 188022327394326) (lf 3473719) (lf 11879686285))) (node (node (lf 7674638256168252850316) (lf 9224227824150620029082) (lf 1585337444088922144) (lf 117657945423896)) (node (lf 981871590655615122) (lf 869299194305052832) (lf 139104127590573) (lf 139649252048936)) (node (lf 125906229469349) (lf 1679557) (lf 3195139) (lf 15772336214)) (node (lf 16040583343) (lf 15101272279) (lf 3457353) (lf 16040583343)))) (node (node (node (lf 9463472261) (lf 12550856883) (lf 1843405) (lf 3359079)) (node (lf 12147925139) (lf 139101174472877) (lf 1612349146718330950) (lf 126454307012636)) (node (lf 8191210140627843072142) (lf 47834058006599) (lf 130857723297968) (lf 125356540198966)) (node (lf 1035927981128999046) (lf 53331750412361) (lf 3522841) (lf 17046683755))) (node (node (lf 11208417415) (lf 1396149973036613654) (lf 69825498701903) (lf 3416479)) (node (lf 47830433718279) (lf 69823216672815) (lf 57731139051561) (lf 10604077086)) (node (lf 53330676293649) (lf 1646665) (lf 16980599003) (lf 139650862661696)) (node (lf 1925293) (lf 1728659) (lf 3244331) (lf 1925293))) (node (node (lf 86321394720901) (lf 1581209) (lf 140202699612319) (lf 138548129792016)) (node (lf 1261025489527685140) (lf 9371810785588751548574) (lf 1941739) (lf 100066832859176)) (node (lf 303139) (lf 1695949) (lf 140203773386943) (lf 117661166649416)) (node (lf 15906218149) (lf 119311441649815) (lf 3408193) (lf 15906218149))) (node (node (lf 1812111379) (lf 68723839311931) (lf 15101321425) (lf 10201423896)) (node (lf 1286173) (lf 1614019) (lf 69826438291503) (lf 13087703092)) (node (lf 1026919682631073957) (lf 5436465223) (lf 3293443) (lf 126458870415456)) (node (lf 35737416605737) (lf 1777865) (lf 3244363) (lf 35737416605737))))) (node (node (node (node (lf 1106053) (lf 11879702673) (lf 1794139) (lf 3473751)) (node (lf 12013756563) (lf 68723839311917) (lf 1053968771944571074) (lf 10469269532)) (node (lf 10478020867438799912972) (lf 55530505183301) (lf 16040911023) (lf 126455917625396)) (node (lf 56628003282983) (lf 7449862223) (lf 3514795) (lf 126459138850916))) (node (node (lf 11074117765) (lf 12148170901) (lf 2072781) (lf 3309933)) (node (lf 99516339626117) (lf 7084401006900703232156) (lf 128108608413863) (lf 92369580261406)) (node (lf 53328528793629) (lf 98530627489893313900199942) (lf 2056403) (lf 139650191573046)) (node (lf 10920940888539839889416) (lf 15101206735) (lf 3490079) (lf 10920940888539839889416))) (node (node (lf 40133852209159) (lf 12282290327) (lf 123710025195735) (lf 3539327)) (node (lf 87421443301511) (lf 140200686117047) (lf 15638257865) (lf 12080021539)) (node (lf 88521357598865) (lf 12101424440460528091144) (lf 2072701) (lf 15033172035)) (node (lf 1417261) (lf 1777861) (lf 3391797) (lf 1417261))) (node (node (lf 9961593105863934074886) (lf 12819341499) (lf 9371954918371161194702) (lf 92369177608216)) (node (lf 10805780629) (lf 11806492703664705601568) (lf 16980484325) (lf 117659019165736)) (node (lf 55528357437477) (lf 1794243) (lf 1148555359906676926) (lf 15772221512)) (node (lf 4228243495) (lf 972895731106496662) (lf 3547567) (lf 4228243495)))) (node (node (node (lf 1597575) (lf 12953460905) (lf 14967070931) (lf 3375457)) (node (lf 29138736029715) (lf 106115557187741) (lf 128108474179749) (lf 105563585773596)) (node (lf 86441664369572614550798358) (lf 125907840344261) (lf 140203773452495) (lf 139650057355316)) (node (lf 56628540203047) (lf 14027448463) (lf 3293455) (lf 139653278580836))) (node (node (lf 7231862348606289805445) (lf 846776247694688404) (lf 1135030266031079580) (lf 3342703)) (node (lf 6641530511650192507012) (lf 69823350956091) (lf 1071984270166999206) (lf 10603749406)) (node (lf 35736342732825) (lf 118210990497927) (lf 137454121795762) (lf 117660629778496)) (node (lf 11879653543) (lf 14027432137) (lf 3309863) (lf 11879653543))) (node (node (lf 40133852274697) (lf 1581239) (lf 140202833862871) (lf 100065222246416)) (node (lf 118208171532435) (lf 140200551866551) (lf 15638241481) (lf 14362001443)) (node (lf 123708011454623) (lf 128106595147973) (lf 139105000063164) (lf 15435874371)) (node (lf 7315365933) (lf 1761367) (lf 3359031) (lf 7315365933))) (node (node (lf 113810124955783) (lf 16845889723) (lf 70925010329681) (lf 10201096216)) (node (lf 87421711769747) (lf 12953575601) (lf 16980484269) (lf 11275165736)) (node (lf 88255274378863047984037892) (lf 5436448781) (lf 70926889394241) (lf 125358687682646)) (node (lf 12819243183) (lf 14564384969) (lf 3227975) (lf 12819243183)))) (node (node (node (lf 2483200005) (lf 12282405043) (lf 16980386011) (lf 3514795)) (node (lf 10182836931262867980292) (lf 139100906021021) (lf 1062977070777794724) (lf 117658213859356)) (node (lf 122608365592731) (lf 15369543813) (lf 16040960233) (lf 109963377180726)) (node (lf 127005875364007) (lf 16040845519) (lf 3424537) (lf 139653412798566))) (node (node (lf 10134560903) (lf 170428463505446) (lf 53332690001999) (lf 3187075)) (node (lf 30238650343447) (lf 69823350956079) (lf 57731273498697) (lf 123155906297886)) (node (lf 35736342700049) (lf 127008023044231) (lf 1908953) (lf 12885778496)) (node (lf 10994736881380318609442) (lf 15101206673) (lf 3506473) (lf 10994736881380318609442))) (node (node (lf 84122371432581) (lf 1482921) (lf 140202833862815) (lf 117657408552976)) (node (lf 6715326495144419672198) (lf 140200551768223) (lf 15638012073) (lf 16912449571)) (node (lf 123708011454621) (lf 8560262142083443769480) (lf 1720445434923434046) (lf 16913031292)) (node (lf 15906250925) (lf 1540282755446259734) (lf 3506487) (lf 15906250925))) (node (node (lf 7674638256168252850312) (lf 1548349) (lf 12987084341976450596896) (lf 123155503644696)) (node (lf 981886983952629915) (lf 1597507) (lf 9298226494919463764140) (lf 100067638165556)) (node (lf 125906229502117) (lf 1941709) (lf 3227907) (lf 138552827412566)) (node (lf 8781505959783715618958) (lf 14564384969) (lf 3490121) (lf 8781505959783715618958)))) (node (node (node (lf 10000343173) (lf 837769598330101906) (lf 2072801) (lf 3424615)) (node (lf 86321931657349) (lf 139101174472861) (lf 1612349146718330918) (lf 10469859356)) (node (lf 8191210140077751713934) (lf 56630687899719) (lf 130857723101360) (lf 126456051843126)) (node (lf 1384489) (lf 53331750395977) (lf 3375389) (lf 17047576702))) (node (node (lf 13355901063) (lf 1396149973036613654) (lf 69825498701855) (lf 3359103)) (node (lf 47832447000599) (lf 69823216672799) (lf 15638257893) (lf 15771877406)) (node (lf 88521357631641) (lf 57729796874311) (lf 16980598971) (lf 13422362691)) (node (lf 1532079) (lf 14698602707) (lf 3309867) (lf 1532079))) (node (node (lf 95118293082253) (lf 1384601) (lf 140202699579599) (lf 139647641436176)) (node (lf 1261021641035644936) (lf 1581121) (lf 1958123) (lf 105564391079976)) (node (lf 319523) (lf 1679555) (lf 140204511707358) (lf 123158724870216)) (node (lf 15906218125) (lf 118211661586583) (lf 3440961) (lf 15906218125))) (node (node (lf 10134659219) (lf 35738221977645) (lf 15101321377) (lf 15771828248)) (node (lf 33537051025429) (lf 1630403) (lf 13503516619794991923246) (lf 109963242962996)) (node (lf 1026915284316102788) (lf 7449747535) (lf 3326211) (lf 15033262176)) (node (lf 35737416572945) (lf 1777817) (lf 3293515) (lf 35737416572945))))) (node (node (node (node (lf 1204357) (lf 11879686313) (lf 1827035) (lf 3490135)) (node (lf 14161240211) (lf 68723839311901) (lf 1876069) (lf 92369446043676)) (node (lf 12684861595) (lf 55530236715013) (lf 17114718415) (lf 12080472116)) (node (lf 30239321546759) (lf 14027448519) (lf 3547567) (lf 15301697636))) (node (node (lf 13221601413) (lf 12685058213) (lf 1679517) (lf 3244399)) (node (lf 10537312389) (lf 9298023808194401632412) (lf 127008828350631) (lf 98966650126366)) (node (lf 35736342749209) (lf 98531217821735768159698950) (lf 2056371) (lf 12885450816)) (node (lf 10920940892388331929608) (lf 123709085573265) (lf 3522847) (lf 10920940892388331929608))) (node (node (lf 22541666164741) (lf 855784546461073558) (lf 140202833862875) (lf 83572547584016)) (node (lf 118208171548823) (lf 106115691307167) (lf 15638257833) (lf 12214255651)) (node (lf 123705863954585) (lf 12101532526851584983048) (lf 1711438235534458940) (lf 15033983072)) (node (lf 3288703013) (lf 1777813) (lf 3473717) (lf 3288703013))) (node (node (lf 87420906365063) (lf 12685107355) (lf 8265145767599913156766) (lf 98966247473176)) (node (lf 7969714099905612644488) (lf 11806492703664705503264) (lf 15906676941) (lf 123156577386536)) (node (lf 29139809902597) (lf 1053962173398220994) (lf 70927023841377) (lf 138551887888456)) (node (lf 7449600047) (lf 999917878962077846) (lf 3178821) (lf 7449600047)))) (node (node (node (lf 1597587) (lf 11879653521) (lf 16846151899) (lf 3408225)) (node (lf 15944596496389) (lf 139101174472891) (lf 1062977070778040516) (lf 10469531676)) (node (lf 86441664369572614550765582) (lf 15369576645) (lf 140203773452463) (lf 105565330604086)) (node (lf 56628540137479) (lf 14966972615) (lf 3277077) (lf 15435915366))) (node (node (lf 4764803079) (lf 1499191) (lf 1826911) (lf 3482023)) (node (lf 1237015) (lf 35738356211759) (lf 1044962122311188646) (lf 13087522846)) (node (lf 53328528777241) (lf 127008023109831) (lf 1024101) (lf 123158187999296)) (node (lf 11879653541) (lf 14027432081) (lf 3375401) (lf 11879653541))) (node (node (lf 40134926016521) (lf 1499305) (lf 123710025162911) (lf 105562780467216)) (node (lf 118208171532423) (lf 140200551866527) (lf 15638241449) (lf 15033172003)) (node (lf 88521223381137) (lf 119311039013063) (lf 2089087) (lf 15436636262)) (node (lf 11879686309) (lf 188022797295686) (lf 3408183) (lf 11879686309))) (node (node (lf 7674566190327676371080) (lf 12550824091) (lf 53332689952801) (lf 13087473688)) (node (lf 102815008792731) (lf 12953575585) (lf 15906480301) (lf 15771959336)) (node (lf 88255274414894044026257412) (lf 1712333) (lf 3162371) (lf 126458199326806)) (node (lf 12819226791) (lf 1777879) (lf 3375433) (lf 12819226791)))) (node (node (node (lf 4630683653) (lf 12550840499) (lf 2072795) (lf 3539297)) (node (lf 10268876947) (lf 139101174472885) (lf 1892455) (lf 123155772080156)) (node (lf 7010483411371519295630) (lf 8412634141899923931268) (lf 15906709681) (lf 117659958689846)) (node (lf 819750800968704134) (lf 14966972559) (lf 3473689) (lf 16912449643))) (node (node (lf 13355786375) (lf 170428463505430) (lf 69825498701911) (lf 3219847)) (node (lf 47830836387863) (lf 69823350956063) (lf 57731273498665) (lf 125354929586206)) (node (lf 53328528744465) (lf 7896134315035445444742) (lf 1900760) (lf 15772155968)) (node (lf 1433773) (lf 1761491) (lf 3522857) (lf 1433773))) (node (node (lf 7379454313395251101828) (lf 1482905) (lf 140202699612375) (lf 123154966773776)) (node (lf 1253401) (lf 7084410014100092207262) (lf 893035) (lf 17046683683)) (node (lf 123705863905425) (lf 8560262142083443753096) (lf 1720445434923302974) (lf 17046683715)) (node (lf 12684992677) (lf 1540282755446259734) (lf 3522871) (lf 12684992677))) (node (node (lf 7674638256168252833928) (lf 35738222026805) (lf 12987084341976450596896) (lf 125354526933016)) (node (lf 981886983818403986) (lf 565315) (lf 1957999) (lf 105565196386356)) (node (lf 125906229436549) (lf 1679501) (lf 3252619) (lf 139652339056726)) (node (lf 1450033) (lf 14564384921) (lf 3539273) (lf 1450033)))) (node (node (node (lf 11074084997) (lf 1482805) (lf 1843357) (lf 3457383)) (node (lf 10537345173) (lf 103915996946589) (lf 1612345848116068390) (lf 15771861020)) (node (lf 1318945) (lf 47833655336967) (lf 130857454665904) (lf 12214689846)) (node (lf 57727649128487) (lf 53331750363153) (lf 3391773) (lf 139654889193596))) (node (node (lf 13356032135) (lf 12819292339) (lf 69825364451415) (lf 3383707)) (node (lf 47832446984211) (lf 106115691405471) (lf 15638257893) (lf 138549069316126)) (node (lf 88521357631633) (lf 57729259986953) (lf 17114816731) (lf 13423370312)) (node (lf 1925295) (lf 14430134419) (lf 3326251) (lf 1925295))) (node (node (lf 112710479126669) (lf 864791196094234776) (lf 122609976598687) (lf 85772107743256)) (node (lf 1261025489527685128) (lf 70922862583857) (lf 1925347) (lf 11274838056)) (node (lf 1351717) (lf 1695939) (lf 140204511707326) (lf 125357748158536)) (node (lf 1433647) (lf 122609976533143) (lf 3473729) (lf 1433647))) (node (node (lf 10403094675) (lf 35738221977629) (lf 123710025179345) (lf 138548666662936)) (node (lf 33537319477269) (lf 1728707) (lf 13503584176538449985582) (lf 117659824472116)) (node (lf 1026919682362613892) (lf 6375989319) (lf 3350935) (lf 15772418144)) (node (lf 11215908654132681342992) (lf 15101272265) (lf 3342667) (lf 11215908654132681342992))))) (node (node (node (node (lf 1597573) (lf 12953460909) (lf 2056411) (lf 3539287)) (node (lf 1220629) (lf 33538661785629) (lf 13134568226422339960868) (lf 98966515908636)) (node (lf 10537312397) (lf 11953940561512599404548) (lf 17114718383) (lf 15772057652)) (node (lf 56628540153895) (lf 14966989007) (lf 3383707) (lf 15772450916))) (node (node (lf 11074183301) (lf 12685058197) (lf 2072733) (lf 3285391)) (node (lf 12147990677) (lf 1564735) (lf 131407143297191) (lf 100066161770526)) (node (lf 53328528793625) (lf 118211393167559) (lf 1859763) (lf 13087801408)) (node (lf 10920940892388331913224) (lf 14027448465) (lf 3178789) (lf 10920940892388331913224))) (node (node (lf 40133852209157) (lf 12282405017) (lf 123710025195679) (lf 92368640737296)) (node (lf 118207768879239) (lf 140200686117039) (lf 1908965) (lf 12885426211)) (node (lf 106113677910161) (lf 12101532530700077023240) (lf 16980599021) (lf 15301640259)) (node (lf 4094042157) (lf 1613973) (lf 3506485) (lf 4094042157))) (node (node (lf 96217938927759) (lf 12819325107) (lf 9371954918371161129118) (lf 100065759117336)) (node (lf 1269787) (lf 11806492703664571285536) (lf 15906676909) (lf 125355600674856)) (node (lf 55528894308389) (lf 1679437) (lf 70927023841345) (lf 139651399532616)) (node (lf 7449468943) (lf 999917328870719638) (lf 3342661) (lf 7449468943)))) (node (node (node (lf 106662426886276) (lf 12953460881) (lf 14967070875) (lf 3440993)) (node (lf 29139004497941) (lf 103916399665309) (lf 1062977070778040484) (lf 13087506460)) (node (lf 105014166282391) (lf 13490495621) (lf 131407143362735) (lf 12214362166)) (node (lf 88859811084653856798556166) (lf 16040714439) (lf 3375385) (lf 15772467302))) (node (node (lf 4764852231) (lf 34638307581975) (lf 53332690034775) (lf 3252619)) (node (lf 30238247673875) (lf 35738356211743) (lf 1071984270166769830) (lf 109961766567966)) (node (lf 35736342732817) (lf 118211393151111) (lf 1024053) (lf 125357211287616)) (node (lf 15637749925) (lf 15101206729) (lf 3424553) (lf 15637749925))) (node (node (lf 40134926082057) (lf 1499289) (lf 140202833862863) (lf 9664225296)) (node (lf 118209782210711) (lf 140200551833775) (lf 1908937) (lf 15301640227)) (node (lf 123705863938201) (lf 8560262142083443769540) (lf 69826438225983) (lf 1925187)) (node (lf 12685025453) (lf 188022797295638) (lf 3424567) (lf 12685025453))) (node (node (lf 7674638247921714299016) (lf 16845856923) (lf 1585320401457250336) (lf 109961363914776)) (node (lf 120407194837147) (lf 12953559217) (lf 139104127590605) (lf 138549740404776)) (node (lf 125905692598437) (lf 15906513101) (lf 3187075) (lf 14362173526)) (node (lf 16040452263) (lf 14564384921) (lf 3424585) (lf 16040452263)))) (node (node (node (lf 4630814725) (lf 12148170899) (lf 1794205) (lf 3539301)) (node (lf 10537312403) (lf 106115557073053) (lf 61029808136231) (lf 125354795368476)) (node (lf 8191075032088930599054) (lf 1630279) (lf 130857723298000) (lf 123157516910646)) (node (lf 1035923583082487942) (lf 1712209) (lf 3490073) (lf 16913358972))) (node (node (lf 13355835527) (lf 170427993604118) (lf 53332690001951) (lf 3391869)) (node (lf 30238247673863) (lf 69823216705591) (lf 57731273269289) (lf 126454441230366)) (node (lf 53330676293657) (lf 8486430125394151096454) (lf 17114833147) (lf 138551351017536)) (node (lf 1532077) (lf 1794259) (lf 3162411) (lf 1532077))) (node (node (lf 1155085) (lf 1581225) (lf 122610245099679) (lf 15771762704)) (node (lf 13745439023113) (lf 9371810785588751548590) (lf 909419) (lf 98967321215016)) (node (lf 8265006124671624773784) (lf 12175328519692063703106) (lf 14093889002892771967038) (lf 17047249022)) (node (lf 11611185293) (lf 122610110881991) (lf 3375425) (lf 11611185293))) (node (node (lf 1543675923) (lf 35738222026781) (lf 1585337444088807456) (lf 126454038577176)) (node (lf 981886983952621714) (lf 581699) (lf 69826438291535) (lf 12080144436)) (node (lf 810742502202318980) (lf 1695823) (lf 3260675) (lf 125359358771296)) (node (lf 35737416622121) (lf 1843417) (lf 3195211) (lf 35737416622121)))) (node (node (node (lf 13221568645) (lf 1387141674136010772) (lf 15101173917) (lf 3506535)) (node (lf 10268876933) (lf 139100905971885) (lf 128108608643271) (lf 138548935098396)) (node (lf 18144022470681) (lf 56630687948871) (lf 129757943038128) (lf 15772074038)) (node (lf 26940786647049) (lf 123709085573321) (lf 3522845) (lf 26940786647049))) (node (node (lf 1122313) (lf 12819292327) (lf 69825364418639) (lf 3441023)) (node (lf 47832447049751) (lf 140200686117051) (lf 1908967) (lf 139648580960286)) (node (lf 106113677910173) (lf 57729796874249) (lf 17114816699) (lf 14362001475)) (node (lf 1925307) (lf 14698569875) (lf 3178801) (lf 1925307))) (node (node (lf 95118293049477) (lf 1531963) (lf 140202699579551) (lf 86871619387416)) (node (lf 1261025489527668744) (lf 11806208975238779502624) (lf 2056427) (lf 13087604776)) (node (lf 29140078370853) (lf 1794255) (lf 140204511576254) (lf 126457259802696)) (node (lf 4228259887) (lf 999917878962176198) (lf 3506497) (lf 4228259887))) (node (node (lf 10403111059) (lf 68723839311925) (lf 1013431976446263456) (lf 139648178307096)) (node (lf 10478020867438799962132) (lf 1859779) (lf 17114718439) (lf 123157382692916)) (node (lf 1368103) (lf 7449731143) (lf 3449251) (lf 138553498501216)) (node (lf 11879702697) (lf 15101272217) (lf 3359063) (lf 11879702697))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x183a3cfc31b0799 0x11c43d0c5930c62 0x1e9615d85548f47 0x1e9e0ea81d70211) (w 0xafe15f82c70381 0x163c2c385ff07a5 0x1ea621b82c781ba 0xf7a3d5c43707a5)) (q (w 0x18f42ff47ad88b6 0x12723d8c5ed0f5f 0x160630185810c3a 0xc6c25b818707a6) (w 0x1ed631e85ca8f67 0x1ee611a87b78b1e 0x1eee21d85650f49 0x231bc6390c6d))) (q (q (w 0x8ca3dec041008a 0x5ac0d982b90302 0x15bc2ba85a70b72 0x5ae000856d0ae6) (w 0x156a15cc0bb01b1 0x1ebc2c747bf8a46 0x3743e1c3cf0f83 0x15fc31f85548f8b)) (q (w 0x2fc11a457f8c02 0x1f2606283e08f8f 0xf423e5c63d0c75 0x15fc1e747cd817e) (w 0x1f4605f84410f9f 0x1f4e054830f0791 0x1b6a3d5c0b50f55 0x52c35e47d584b6)))) (q (q (q (w 0x7023ebc77f0e6e 0x1bea15ec2bd058a 0xfe439447d987f2 0xfec1fc866e8fb7) (w 0x167631c859c8fbb 0x9643ea460d8c1a 0x1f7e26787668fab 0xd5c2c486350bed)) (q (w 0x17de31e860a8b13 0xb4c0e047e18c76 0xed422f83e08fc7 0x1f9637e86a50e16) (w 0x180a3f3c2c90abd 0x12323f4c61d0c5a 0x17dc2ff47eb89c6 0x18423f6c3cd0bef))) (q (q (w 0x1fbe2ef86118c26 0x1f5433182570cd1 0x1fc622683e08fab 0x1b5a3f9c5830c81) (w 0x152a3fac25504b6 0xac42aa47f78a6e 0x1fee31e85d68ff3 0x8cc3fec7b50bad)) (q (w 0x200620086fa8fff 0x17ea401c0a10dad 0x6cc1ab85bb0c12 0x201e04c800e900b) (w 0x202627185070a31 0x16f60d9857d0b79 0x1e923e4c45f0f91 0xd92239c4730fc2))))) (q (q (q (q (w 0xb923d2c417084a 0x170a405c4750fde 0xcac1f1480d8c72 0xb2e16581c0901f) (w 0xf9231dc7fb0c75 0x18f430c47fb889a 0x16ee2dd81b29023 0x204e0a2845308fd)) (q (w 0x20562c385ff079d 0x1ab400748178c16 0x20663fe82e28d5b 0x1d7240dc52d0eb9) (w 0x2a4403481d8a62 0xd5400e822a900f 0xc24211836d054a 0xedc1dc8365001e))) (q (q (w 0x101c29545298a52 0xc240078365042e 0x201c29483c9061e 0x101e111852a842f) (w 0x19d2118c7fd0461 0x92433345298a5a 0x1bca40fc665100f 0x208640f824f04aa)) (q (w 0x8ca411c52f0cf9 0x206411948258562 0x18c42ed48278562 0x103c23148298b5e) (w 0x46408a838d08c7 0xf542c286069057 0x1504295482d8baa 0x6ec3d28216905f)))) (q (q (q (w 0x94c1248195036a 0x14d210bc3f904a2 0x14c433a47a587f2 0x20ce25187a49063) (w 0xf3241ac1290cbd 0x20de2e985830c0a 0x20e615884350466 0x14d2300c6310c01)) (q (w 0x9f4173483b8946 0x46409e811d0cba 0x4a415a82e4907b 0xf3241ec83d0cbe) (w 0x20f42eb85870bfe 0x145c0fa81d30422 0x20f621a82db0a3a 0x183c2f7c6310bdd))) (q (q (w 0x11d4420c347107f 0x64c11f883c9087 0x20843338243049a 0x147241ec17f1072) (w 0x8fc0f681950356 0x20f641e867f0ac2 0x19f4422c5370ab5 0x20f42b4856b0cfe)) (q (w 0x18fc31885ce907b 0x14722e7c5550466 0x92c0ca884783d2 0x20f43ea86690336) (w 0x21260268644907b 0x16ba425c29f0381 0xa4442545af8c62 0xe141c6883c9097)))))) (q (q (q (q (q (w 0xfb433883350722 0xc5c17d88331076 0x20ce25384a3007a 0xb9241dc4350799) (w 0xa840e0483d8562 0x1f842aa484d8526 0x15ee2be857a909f 0x18122bec2190a55)) (q (w 0x214e2e988518c26 0x147242ac5390a55 0x216619a8857869a 0x18142c185d30465) (w 0x11c43f782e28b07 0x1fb63f684708c0b 0x123242dc56b08e1 0x13b41b2485d89ca))) (q (q (w 0xbec28e8519070a 0x145a430c1ab10bf 0x11c2431c51d03a6 0x95c16a48658bee) (w 0x15841eb853490cf 0x21ae1f6853490d3 0xb54436c2670a55 0x13ca437c1ed04ae)) (q (w 0x21ba438c51710c6 0x156c1c684650816 0x102e01e81ed032a 0x654205853f10cd) (w 0x702205c03d03da 0x65426f853d10c2 0x215c29a4861807a 0xe3419a81ab10cf)))) (q (q (q (w 0x102c16688610ab6 0x11a417d81ed032a 0x652205c3cb007a 0x215c430c1e90356) (w 0x15841c683350a6a 0xf2c01e82fb0816 0x74c1a685168817 0xcd40e0853510ce)) (q (w 0x15741c684df0a7e 0x8fc17d81d38ac2 0xf41e5840b0326 0xd3625284a70946) (w 0x7a4205c53f0381 0xe3428e88630ab6 0x1dc41fc8335070a 0xbec1a6853510d6))) (q (q (w 0xd3625384a3007a 0x654124852f0df9 0xe14423851d0356 0xf417d83f9066a) (w 0x211e2518535094e 0xf4c433c853046d 0xe1428e486f8176 0x215c43ac33510e7)) (q (w 0x92c0ca81e910af 0x215a43bc03d05f6 0x6540f4885785f6 0x20ac3544879807a) (w 0x21ee234811d024e 0x166a3d4c0b50f51 0xa2407f83cd0f5e 0x39c076868b011e))))) (q (q (q (q (w 0x21ec3d486a90236 0xe141c688630382 0xfe402783350722 0x1cd43ed86db0dea) (w 0x166e29a831705f6 0x21ee327813d0d19 0x1fb243ec60b08e1 0x9242cd8137062e)) (q (w 0x21e40c9823f0486 0x21dc01e8565086a 0x128c2538535108e 0x924297870a8b37) (w 0x211e28e81e9032a 0x211a2f9c6130be5 0x166c1fc8335070a 0x14d4253803d05f6))) (q (q (w 0x6ac42b459b8946 0x14d4253803d0b36 0x16142cc459b8946 0x166a423c0df0b33) (w 0xd3441984a310d6 0x15d42b98000869b 0x1e8e3d180de8b37 0x146428e836f09e5)) (q (w 0x21de25c834490af 0x20ba43cc04901b9 0x13c43b487f8776 0x220e2de862a9103) (w 0x2216342804f0d21 0x17522dac5850b69 0x221e11985d58b0a 0x11da2c2c5850b91)))) (q (q (q (w 0x16e40d945c9907e 0x222602783448b73 0x7022fcc5f906ad 0x15f2147c29d051e) (w 0x6ac0e081950a76 0x15f628e886303d2 0x170e2e186390b21 0x16542f8c62d0be1)) (q (w 0x2092445c0df0c73 0xb92446c5870b96 0x12c323488f8bb6 0x1e8423b4891809e) (w 0x1ef244ac0df1127 0x123a44bc5750ae6 0x2cc11c489989e2 0x4dc096868a9137))) (q (q (w 0x227e3db80dc913b 0x15b62b7856d0001 0xf422b7c2bb1135 0x228e05d88a190ce) (w 0x18b42d848a58e42 0xf42453c5950b63 0x4b423848a98f82 0x102e26f840a9157)) (q (w 0x372456c42d08e1 0x1ef400088af816e 0x1ea22b9c5750ae6 0x18c42c94575824e) (w 0x8e23dec5db0b27 0x219441d48b1855e 0x14dc2ae4865886a 0x1cac12587149167))))))) (q (q (q (q (q (q (w 0x22de05a86a6916b 0xbec45cc3f90669 0x13ec15588829177 0x220e2a8855503ca) (w 0x15f245ec04701bd 0xd842bec3850782 0xf41e582fb066a 0x128c29a84a507f2)) (q (w 0x1dc42be48bf894e 0xf445f83ed1176 0x128c29a84a5094e 0x17fe2ff883a8afb) (w 0xf417d8329042d 0xd9210bc4a50946 0xed41e48371082a 0x129617d833507da))) (q (q (w 0x21aa2ffc63d0bfd 0x128c43948bb8946 0xf417d8335094e 0x6f410b88bb03d2) (w 0xb9c3de80dc842f 0x22ee02780dc90e7 0x94c10b82490329 0x24406f4217807a)) (q (w 0x59c25c81a2917f 0x161c2e582369183 0x11d2461c0b30b0f 0x231e1e988c58bee) (w 0x1aba31cc63901b9 0x17fc2c748c9816a 0x233629887889197 0x233e357804f0d45)))) (q (q (q (w 0x234637184350de1 0x22963b9817f1149 0x1a7c04788cb01bd 0x84435e8119027a) (w 0x1e7428e88630f52 0x1cdc2b0804f026e 0x92c11f82430dde 0x1d94452824d0326)) (q (w 0xca41a687090ee6 0xe341c28391065a 0x20cc25384a3062e 0x22e210bc2170afa) (w 0x90e17d853510d6 0x11c404388470c29 0xf410b8242869b 0x1fbc23b42178946))) (q (q (w 0x1ea6029806c8afb 0x172c419c63d0b59 0x1f4615d87d08b97 0xd1a423c1fb0cb1) (w 0xabc1194863807e 0x22e62008334914b 0x14aa465c3b507c1 0x1ea2469c26f04da)) (q (w 0x7ec17347a980b2 0x8ec42983d091ab 0x235e12d819490a7 0x85a46cc217007a) (w 0xfec29a48db849e 0xe3445c853491bb 0x22e617d88690ac2 0xbec1fa840110e9))))) (q (q (q (q (w 0x23640f4803d0a6a 0x128c253821711b6 0x1e041ff853483d3 0x7b412788d6842f) (w 0x85e01e82171172 0x15841c688590a69 0xbec0ca81ed10d2 0x102a200c03d10c2)) (q (w 0x216626f853d10be 0x14d2118c23105c9 0xe3419a885f87fa 0x10040c888590ab6) (w 0xbec25384a310c2 0x21bc3b44875807a 0x10b443a86730e2e 0xc5c0bf88590ab6))) (q (q (w 0x10040c8803d10c2 0x64625184a703d2 0x642200c3f10a69 0x74a0c8c4a310d6) (w 0x6440c9823f10d2 0x129c251803d05f6 0x74e1fb85348323 0x85c0c8823f8f02)) (q (w 0x6460f484a70946 0x155210bc3b50791 0x1462251c441056a 0x226a1b7c51d06de) (w 0x37a253c0b3113e 0x21a60d28859914e 0x18fa437c04f0349 0x1fcc2aa46318c62)))) (q (q (q (w 0x120425647f38b2e 0x11241ef4875897a 0x22e61de83e2914f 0x194602780490ca1) (w 0xa2e14582970381 0x1d8a46bc4530abd 0x18c430d48d9899e 0x18c626387188c37)) (q (w 0x11fa30ec62d0c39 0x113423f462d8746 0xe8c224847e91b7 0x1866419861891bf) (w 0x9c2419c3170939 0xfa446548e181da 0x2396271854a91c7 0x1572050c0a10791))) (q (q (w 0x13fc2ad48e78a42 0x15ee2bd800091d3 0xb2a475c44b07c9 0x112c1f042cb859e) (w 0x17862f185e0859f 0x127223ec47d0ab5 0x102c2ae48ed8636 0xa6414681c091df)) (q (w 0x23ce24084a891e3 0x1a222d2c5e30b49 0x102a47ac721050a 0x23de2b0855f0a0e) (w 0x23e63c882850d31 0x23ee3b282850d21 0x23da47ec2a70abd 0xb342af47e38fc6)))))) (q (q (q (q (q (w 0x5ea47fc40b0382 0x1442011c02303ae 0xbec19b41d789b6 0x120e17f8482866f) (w 0xc5219ac2fb0669 0x1364279431585f2 0x135626a84e089e7 0xc1a0c7c15b031d)) (q (w 0xbdc191430785ea 0xc9617b83248647 0x13ea270c4d709f9 0x5640b644fb89ae) (w 0x5360a687a882db 0x22c227ec4b311d9 0x159c4134511817e 0x5ae0ac816a8f53))) (q (q (w 0x22bcc5790001 0x15dc00045718ae2 0x6ce2db81b28003 0xd5a2bbc5fb06ad) (w 0x18f42d043578bfa 0x165e30985968b43 0x167a2d1c6130b45 0x18cc0d9459f8bc6)) (q (w 0x15c631a85708367 0x22dbc62f0bd5 0x18242c540018c4e 0x15e630485788b17) (w 0x3a2bbc6090aed 0xbf4007435d86ba 0xbe617c800e85fb 0x3a179c2f3001d)))) (q (q (q (w 0xbfc00742fb85f6 0xd6e1ad800e85ff 0x3a1b1c363001d 0x1d2400745e38dbe) (w 0x17ee39e800e8bd7 0x3a2fec727001d 0x1d5c00746098ea6 0x189e3a0800e8c27)) (q (w 0x3a317c711001d 0x19b400746338e9a 0x18f63a2800e8c6b 0x3a336c6f9001d) (w 0x341b2400f8d1e 0x1e0038364801b 0x128a005c00b06c9 0x1ff416f43658ace))) (q (q (w 0x1f1a251c2af0f8e 0x175411a468f855e 0x1f1a37cc6430dbf 0xc6c38147118576) (w 0x7c416a47278df6 0x1cf629b88450abe 0x1d0615a82af0e45 0x1d1613f82850d0d)) (q (w 0x1d2635782af0e25 0xf22251c27d0945 0x2b41f1474d87d6 0x17262e483488ea7) (w 0x166a3abc5370abd 0x10c42aa48ed815e 0x240e04680de9203 0x2382482c1870935))))) (q (q (q (q (w 0x8bc0d248e1842a 0x5640d0490781ba 0x1664483490982b6 0x1042bd49078b6a) (w 0x1f84238490b808a 0x243e0578234921b 0x6940b481850af6 0x242e487890b034e)) (q (w 0x1a9a488c43108e1 0x1afa489c7230592 0xb0648982c10586 0x17f2000c0010b19) (w 0x22406c42c38152 0x225c2dc458d815e 0xb9415482ad120e 0x24242f082e70502))) (q (q (w 0x225e2cc858d0b6a 0xbca489c1870939 0x242a48ac0990152 0x1552485c5d50b6a) (w 0x1eb248bc3df085a 0x2242bc4919864e 0x2c00685fc9237 0x2c309491d800e)) (q (w 0x23b248fc79b000e 0x1d4c06e48ed816e 0x248e05982349243 0x1552492c5a50215) (w 0x33440749278f96 0x24a622e83e4901f 0x24ae0ef81e10aa5 0x6ce0fe81b30b7d)))) (q (q (q (w 0x22020fec2d10ead 0x68a2dfc2f705ea 0x24a496c15b02b2 0x117c39c40018002) (w 0xe0c24c40938d52 0x1dc2bd437d86fa 0x67c0b480df01ba 0x1e7422f86bc833f)) (q (w 0x24c602781a2925f 0x1af2499c4d70aa1 0x13c1a3493585a2 0x11d41bd8550926f) (w 0x1dc00049398872 0x24ee01482f880ef 0x22ba49ec39d0691 0x4c0d148af8082))) (q (q (w 0x24fe21386968027 0x1c006800b0bd5 0x37c01880769283 0xc648481a501ba) (w 0x12ba484c5b10349 0x1cd448e494389fe 0x25160598236923b 0x251e1e483710855)) (q (w 0x1fda4a4c5051089 0x1c214fc29f09d6 0xbea4a5c069074e 0x81c178494d801a) (w 0x253e164813f11ee 0x3724a8c62b09f5 0x255623889538f42 0x255e0fb81f90b75)))))))) (q (q (q (q (q (q (q (w 0x64e28181930955 0x34003800b0c4d 0x20fc1a449598ee2 0x249c2eb483f88ea) (w 0xb9441481a492b7 0x16d444b803092bb 0x172430a83050b32 0x2572018c04f08ee)) (q (w 0x1fe244bc181055a 0x1784171495f921a 0x2106420847692c3 0x15524b1c95b05c5) (w 0xb8a4b2c8050556 0x222a4b3c5930bb6 0x243c2b9488b810e 0xc0c2ea85990bf2))) (q (q (w 0x11dc2e48615060a 0x1fe22b9c04f0972 0x1ef406f49698f96 0x25b63e5855692d7) (w 0x6924b7c7b50469 0x17c41a449718c32 0x25ce06e839d0b2a 0x81c10082bf11dd)) (q (w 0x16dc457832491df 0x17e42cc8811120a 0xc0c30a860b0a9e 0x21042e484770ae6) (w 0x10c421c804f0972 0x15ce30c81a28a9f 0x68a30cc7b901b9 0x2cc30c4975830e)))) (q (q (q (w 0x227c11c46198576 0x25de4438620913f 0x25e6107814705e1 0x12d4482837f0939) (w 0x17544a2497b830e 0x230c2c749458c42 0x1edc2b748c3830e 0xc522b7c0b301ba)) (q (w 0x25fe1e4897d86e2 0x1b24c0c0050132 0x1a41d3842b027a 0x14ec2a5498386be) (w 0x14540e0884b130b 0xe9c03782090406 0x1d94252886b00d2 0x2a41e480250a5a))) (q (q (w 0xec4c080d30bf6 0xed41f683e107be 0x1552252c7630eba 0x7c447f4987921a) (w 0x262614f8757108a 0x1292487c7b7121d 0x13c328803f01aa 0x262e3088470894b)) (q (w 0x1d7c0c382390ba6 0x15ac43580b3097e 0x16342b8498d809e 0x174c19185970bd2) (w 0x251411c849d12f6 0x12c425f875f030e 0x1d94213886b110a 0x104022819b131a))))) (q (q (q (q (w 0x2cc027873b0d92 0x1c4c0cd88cf0e92 0x245a191c42d009e 0x182c40887cb1066) (w 0x12fc3af818708e2 0xed41f6886b0962 0x1d9c02785690562 0x1294216832308be)) (q (w 0x1ca43ae82490e26 0x9243894323809e 0x212c275854a894b 0xec069458d8382) (w 0x26042f4c3e107be 0x354419c3b507da 0xc041a248858492 0x165405485f10792))) (q (q (w 0x33418b80dd05f6 0x26041f083df015a 0x2214467c3b507da 0x129412487190972) (w 0x216c39048858646 0x14ac2c985370c1e 0xf24043822301be 0x245e003831490b7)) (q (w 0x120c42d894586e2 0x115422d886b097e 0xed41f6871f085a 0x1c64296872090b7) (w 0xe342cc892092f7 0x10342aa84670c86 0x6640f9440d885a 0xc5448b8003072a)))) (q (q (q (w 0x13a428a8513080a 0x884111854b0792 0x14ac10a82d90b1a 0x21ac25f8483081a) (w 0x1c8c3a0856912f6 0x1c3423486a710b6 0x88e1f683b50e3e 0x2a16cc9450791)) (q (w 0xb64054862f0846 0x88c22b845d12f6 0x1c7c1da83ed1302 0xc8c0cd88850492) (w 0x61c467875e8447 0x14142b082a70472 0x21ac25884bf066e 0x8b441980cd07be))) (q (q (w 0x3742c787b501aa 0xed41f683e1015a 0x1d9c25c88ce881b 0x2216158823490b7) (w 0x354116883310b6 0x2b406e858f0f6a 0x24861da83ed07c2 0xac411c819d05c9)) (q (w 0x24843ae878b119e 0x1ed406a822d1066 0x3742c985db0b1e 0xed41f683e1015a) (w 0x15a442d878a833b 0x354419840d033a 0x1484255419d845a 0x103625f84ff0ab6)))))) (q (q (q (q (q (w 0x216e2b4843b0aa9 0x7a42ad85210951 0x103625f840d09fe 0x126a490c5d50c41) (w 0x25162ad84f512ee 0x25ee21c84310aed 0x242c457819f0345 0x225a0cfc5990b6a)) (q (w 0x1edc11c45b583ee 0x10e421885f8912f 0xc0c47685cf1217 0xac444f8569060a) (w 0xd2444385f4931b 0x263415884b90736 0x13540e588268693 0x67c0b48617090e))) (q (q (w 0x242c1ab862311da 0x10e4218834912f6 0xac444f85690972 0x15a415885cf131a) (w 0x166c48780dc833f 0xe6442141cb91da 0x24042ab85f906fe 0xc0c0e5890b121a)) (q (w 0xac42b484b9060a 0x17b43e585528397 0x16dc27d83251102 0x15a44bd890b0c52) (w 0x153a181c4390562 0x15a42da83030736 0x6140e581870972 0x24444024303833e)))) (q (q (q (w 0x704320825f0c22 0x13ac27a85030aae 0x71c0fa851f0a3a 0x71e2b482e305ca) (w 0x1ca425c88cf1065 0xc8c06a819d0e5e 0x247a0cec223045a 0x182a12fc79b001a)) (q (w 0xd341e4430592da 0x21a21a4c3b507da 0xf241a4808705ba 0xd3621683b507da) (w 0x247c00584d90fed 0x89c25f8423066e 0x15a41c6886b125e 0x26041f184050ad6))) (q (q (w 0xed41f683c90692 0xd3444f80ad0166 0x21aa113c301085a 0x1d9a113c2270962) (w 0xb621a6c74908be 0x115422d86bb078e 0xd241f683b508be 0xc5c43b43c7885a)) (q (w 0x3342ca83e30be2 0x2a41ad848781be 0x117416c8917010e 0xf1c3cd86bf08ae) (w 0xfb41a48981069a 0x8b415882af076a 0x222c16c44d5885a 0xc5c1c684571102))))) (q (q (q (q (w 0xf8c3b3879b0d7e 0x153e1da83ed078e 0x21f230bc52d033d 0x2b4059854f111a) (w 0x89c21684d5113e 0x37418b875289ab 0x16cc2fa85971102 0xed41f681a5120e)) (q (w 0x8b416e834d0972 0x1d9c22f86ae869b 0x37c043897e8a9f 0x153c44085f50b32) (w 0xc5c1c683370006 0xfb443583e3097e 0x227c05680b3076a 0x89c26a8569069a))) (q (q (w 0x1e2c22f86b4844f 0x163a1a6c2b1055e 0xb6404380df111a 0xe3422f84570f16) (w 0x2b405983e30d6a 0xed41f6834d113e 0x1ada113c2270f0e 0x21ac25f879308be)) (q (w 0x21aa1a6c2b1055e 0x153e3af84d5897e 0x10b41e380b312a9 0xf1c26a8792878f) (w 0x188e2968764878f 0x155a314c9270bd9 0x3742cc84fb0c86 0xf8c2db80ad0c4a)))) (q (q (q (w 0x2202192c317064a 0x20fc1cc83250c52 0xd242a783010972 0xf1c21683b507da) (w 0x61c1a68181030a 0x1fcc06f4325844e 0xed41f682d9010e 0x1ad43c3845708ba)) (q (w 0x10b41e38619064a 0xc961138187069a 0x120c29b840705b1 0x1e3c3c8845508b6) (w 0xfb443584bf0f26 0xc942b58569076a 0x1cc2113c227030e 0x21ac06e84bf1186))) (q (q (w 0xb0a049c0930166 0x117416c8087090e 0xc0430c86a908ae 0x1cbc39a842d0692) (w 0xed41f689810e52 0x1174211891c8587 0x61c2b786a908ae 0x21ac39b84bf0e62)) (q (w 0x89c04982c30aca 0x24e0ce82230646 0x11c20cec2af094d 0x117448e42238fde) (w 0x25c424e422788ae 0x702161c4b5030e 0x1e6a103c2070402 0xc8e26d84df0ab6))))))) (q (q (q (q (q (q (w 0x11d2049c2510125 0x1b2192c0df0f42 0x16400f8069070a 0x89c18a891d07be) (w 0x29c1e48371082e 0x3a02cc3b507da 0x1932113c0a70152 0x94444e86a900b2)) (q (w 0x4d40938137023a 0xcac4a640598126 0x8c0844093864e 0x25bc2eb43498456) (w 0xf1e32187f8869b 0x1f4a203c09905f5 0x2641134487876a 0x129e158896e844f))) (q (q (w 0x12b425481ef0329 0x153e296879683df 0x14aa2b7c593111d 0x137424145b78906) (w 0x18a60c382308c33 0x2572320c0990791 0x190417d4753830e 0x121c1da832b0696)) (q (w 0x1e861b987f68697 0xfcc3e9c4cf0a69 0x154202cc05907e7 0x18a3f0c4710fc2) (w 0xe641cd84030b12 0xe341a38465073a 0x10b4257810d062e 0x17c43b6840d09fe)))) (q (q (q (w 0x61c0c081850b42 0x227c2c7859502fe 0x1ac405982af01ba 0x4dc3b7873f08d2) (w 0xb342ae4181809e 0x824101840b0382 0x4dc2b580308807 0xb4c10840318972)) (q (w 0xc43b9829f1166 0x7d42018653073a 0x118422c895906de 0x66c10e840d09fe) (w 0x6043b7873f0ee2 0x1cac25c82490e2a 0x162647e89448063 0x1643b5852d0ee5))) (q (q (w 0x162629b85888b43 0x118422c842312b1 0x1db40c385a10b12 0x92438a81810062) (w 0x1dac3ac84b90e56 0xb4c2ae403180b2 0x144c2ae41818a0e 0x163442582cd0fee)) (q (w 0x61c0ce86b10302 0x168429b82490e2a 0x4dc3b884bf0eda 0x1cac3ac8031009e) (w 0x14b43b5403180b2 0x88c0e3458980b2 0x20fc1cb83990736 0x61c0c2876d0396))))) (q (q (q (q (w 0x1b2c3b88303033e 0x16d43b9876f0e7e 0x1dac25c8569009e 0x92438a82b1026e) (w 0xc43ba87590b12 0x1c520c2c0590e56 0x185a0cfc0590492 0x12fc3b6819f030e)) (q (w 0x1dbc39f86cb030a 0x1dac3ac804f026e 0x16439580310eea 0x616201851c8063) (w 0xc426787a50061 0x67e05986b08063 0x24f20e3c2510061 0xd2c1ef41cb8096))) (q (q (w 0x8d2181c3b507d6 0x11d21a5c0b3055e 0xde424c437d86fa 0x1c21bcc37d06f6) (w 0xf7a00cc0730032 0x2cc458407188aa 0x6460c884aa86f7 0xcda1bec54d0952)) (q (w 0x182201c4a1071e 0x7440108375020e 0x23ba010c06d00e6 0x100c2ad406189fe) (w 0xd601a8336820f 0x210a1bac39d0c8d 0x205c23845898636 0x185e06483e08b6b)))) (q (q (q (w 0x1fce1f183171085 0xf8c1f0838d066d 0x5ea1dec3bd102f 0x123a419c0290916) (w 0x12aa41fc4e702e6 0x21920f4c4a903d2 0x120424648698ad2 0xed41f14877897a)) (q (w 0x2a404c85e2910f 0x12f424081e89117 0x2c405c857a911b 0x1262447c357079e) (w 0xf42458c3d30fd2 0x186c2a948c38f5e 0x23b621785b4919f 0xf42477c3af08fd))) (q (q (w 0x12c32748fd8176 0x1204295490781ba 0x243629887469217 0x42a487c3ed07c1) (w 0x10ec32185a50576 0x3bc35547bb8f76 0x3be047868f0d1a 0x36248bc08f01b1)) (q (w 0x13c36e491f826e 0x1d1a493c25301ba 0x24f6189892f8a5a 0x2516220857f07a9) (w 0x13443a589130db9 0x187417b84b1097e 0x255629786f6929b 0xbdc47e496d84aa)))))) (q (q (q (q (q (w 0x263636f860692e3 0x1f324c7c5070ac1 0xca425447cd85ee 0x264e211800c9323) (w 0x15fa4cac4270d19 0xbdc4cbc83b086a 0x249649286069333 0x266e3e68437017e)) (q (w 0x1f261da83ef0f91 0x26760a7814501e1 0x251605f82f71289 0x249617b892507a9) (w 0x267e282844f0ac1 0x2686006800705e5 0x268e23f838b0231 0x1a324d2c1d902ed))) (q (q (w 0xbdc48949a781d6 0x26a627187f69227 0x15824d5c42701e9 0x11842b049ad88a6) (w 0xa642a549af8a0a 0xbca4d8c4f10a6e 0x1aaa4d9c07d014a 0x118400349a7934e)) (q (w 0x6ec13288ff0f42 0x1d3c07a80f1036e 0x26de1798427136b 0x21c4dcc7b9123d) (w 0xcb424183130792 0x11741f083df015a 0x3d4078800711a6 0xfb41da84270846)))) (q (q (q (w 0xbcc3a789990e7e 0x26dc3aa85690562 0x8ac29886f69333 0x27c189893b0e8e) (w 0x219439f493b85e6 0x15a449d83c9076a 0x26d409882650eaa 0xfec213868d01ea)) (q (w 0x1d0c4cc866b013e 0x24ee17982f70836 0x1d544ccc5370301 0x1c3a4dbc569136b) (w 0x24ee39284091276 0x102449d826d1355 0x2436472890c84db 0x1bda49dc7c101b1))) (q (q (w 0x9941378251121a 0x1024136842701ea 0xf841c683e284db 0x26ae39f83ed121b) (w 0xbdc096893b07a1 0x26f620d87429377 0x26ee05d808f1376 0x94437b89ab132a)) (q (w 0xdcc00682590cd6 0x1fc042874f0a96 0x4dc157898686e7 0x1d0c35587550ad2) (w 0x10b4224845d08b6 0x3403f8085121e 0x24324d5c7250e9e 0x344d5866b07ea))))) (q (q (q (q (w 0x108c03f80850e9e 0x1aac230855e9357 0xa9c15882af0eaa 0x14d425f85b6937f) (w 0x16de3a7854b09c6 0x269e0948131134d 0x16de04180850b6d 0x2ec4e0c3fb0cd5)) (q (w 0x270236fc6070dbe 0x26fc17b86df11fa 0x1d3c211800d0b6e 0xdcc39289ab0e7e) (w 0xf8c1c6846686e7 0x2cc33583f507c2 0x1cfc32185a50216 0x1aac21d89450aaa))) (q (q (w 0x147a2d2c7430eaa 0x193c27784c7075a 0x1b7433581fb00b2 0x7d437b825304aa) (w 0x178417182e504fa 0x11742aa800d0c86 0x1cfc2b4874f085a 0x265c158873f121e)) (q (w 0x15a42d280eb0d1a 0xac420d8743134e 0x1fc04280e705ee 0x24ec1ea40598eaa) (w 0x2ec096808f0b4b 0x964128866b0dee 0x26f421a85b785ee 0x1fc236fc5370eaa)))) (q (q (q (w 0x11744c947f187e2 0xfb43a783e11277 0x1a3407986df0e7e 0x164392807f010a) (w 0xdcc213853b0a6e 0x269c17b886880b3 0x18621b9c41b0e86 0xf2424483150986)) (q (w 0x14ac1fd88dd0846 0x141b987550a6e 0x1c94041808500fa 0xf8c1c6899280fb) (w 0x1cfc1fa808387c2 0x2143a7825900fa 0x1d3c041407d80fe 0x20e1f6807f010a))) (q (q (w 0x26dc17182b11369 0xdcc42586f686e7 0x17842cc891f011e 0x4ac05d82730e9e) (w 0x106c3a188fd0c0e 0x99417b868d01e6 0x20e041873f020a 0x26ec39f893b121d)) (q (w 0xa5434680f30dee 0x19ac04187250536 0x1fc02c826500fa 0x1c3c3a7826d010a) (w 0xdc41e440598812 0xed41f6894680fb 0xac0ba892e8107 0x251c04282fd061e))))))))) (q (q (q (q (q (q (q (q (w 0xfc493873b07f2 0x15c05d859901ba 0x23f4303859f0202 0x2454041873f05ee) (w 0x1d44073852f0dee 0xae3468743025a 0xac14282510e49 0x1a343a8852f0dee)) (q (w 0xac4b6866a8057 0x25b43a8402b8ea2 0x24f41e4405780b2 0xac3a882f31366) (w 0x20e387840900b2 0x1664079c92712a9 0x4dc17b88fd0c0e 0x244c36e41018176))) (q (q (w 0xca425884d30e96 0x1c1cb835106aa 0x1cec187842508ee 0x182c06e803f0202) (w 0x180c3d785990c3a 0x1cfc05d88fd0c0e 0x15ac09b8083076a 0xbcc3a8874f05ee)) (q (w 0x16401580570cd6 0x20e3a1870f0812 0x1c94080c25112a9 0x1643a88083020b) (w 0x1c9409b80f28107 0x23f430385990202 0xfe439f873b0176 0x15c335808307da)))) (q (q (q (w 0x1643a1875105ee 0xabc08240838e1e 0x2ec21b8127124a 0xfb41fd873f0cd6) (w 0x116c48740f38e86 0x266c3aa873f0203 0x2cc09382af0f76 0x954128866b0e4a)) (q (w 0x1f4006852f0dee 0x1fc07586ab01e6 0xac4d98083010a 0x1024073870f0e9e) (w 0xae3a180590ea2 0x1c9203fc4b71225 0x14142b04083826e 0x3ae1a682e2810b))) (q (q (w 0x157a079c74f0fc5 0x2292082c26f04d2 0x5d6157827f1032 0x99603f825b0db9) (w 0x1f1a136c5670ff1 0x2552137c2af106e 0x12fc29a429584a6 0xbce25e85348537)) (q (w 0x248a194c0bb07a9 0x134436e43558576 0x1644aa875086e7 0x133c440873a80b3) (w 0x1d2c489861f0be6 0xbdc12986dd097e 0x23f2244c4b105ea 0x16fa269c61f10a2))))) (q (q (q (q (w 0x1cfc39d88fd0f62 0x94c1f883fd0dba 0x122617b84890a6a 0x1b743a584d31225) (w 0x74c25884cd097a 0x131c29a44cd85ee 0x1cfc36fc3f10b3f 0x1642448747099a)) (q (w 0x1c3c01580570cd6 0x1aac0a4847e8057 0x1754327837b0766 0x61c161862103f6) (w 0x1d1c25882f71226 0x16625f874a80af 0x12261ef803b07c1 0x203c24188d301ed))) (q (q (w 0x103c00484cb0986 0x244c02c40f78912 0x1661a285ed1022 0xed407b873b009e) (w 0xbd43a782f707da 0xdcc258802b0e1e 0x234c263861881ef 0x2c03e809d01ea)) (q (w 0xf8c2078333065e 0x31c1fa83b50912 0x243a780f70cd6 0xfb424440f78056) (w 0x168c2e9432f876a 0x2cc1a582af0216 0x3de07b886a8667 0x20e49382510105)))) (q (q (q (w 0xac439285b71329 0x1bdc29782350ea2 0x181c2ea85990106 0x19ac21a883b0176) (w 0x1cec1fb83fb0e86 0xfe41b9c73f05ee 0x120e27f837c881f 0xdf2266c4ff1119)) (q (w 0x253427f855d0a42 0x180c2ea8235054e 0x19ac05d88fd0c0e 0xbdc207875507f6) (w 0x1c3c07b829b0e7e 0x16de1fb8742881f 0x1eee2a58225091d 0x244ce80c30231))) (q (q (w 0x4740a489068fc7 0x23f430385990c5a 0x19ac05d845105ee 0x114403582690fc6) (w 0x107400580f101ea 0x243a784090832 0x3c639f87430b6e 0x16dc07887d30e75)) (q (w 0x3c638780f70056 0x19ac36e81871145 0x16de17b825904ae 0x22823f1c1871071) (w 0xfe43e947f9830e 0x4140e880f2906f 0x1940a1806d00e6 0x1aac33587550c9e)))))) (q (q (q (q (q (w 0xe5c1ce803f085a 0x1e7c3e689711076 0x17cc4288341068a 0xbdc25b807f0c3e) (w 0x96c335406585ea 0x83428e406d92e2 0xe5c1ce84f50c9e 0xbd417b83410932)) (q (w 0x4dc05d80dc81e7 0x16dc12d87250cd6 0x3cc3038599067e 0x180c2f8861d129a) (w 0xa543a8410580da 0x19aa0e8c51f09c6 0x834327804b04ca 0x3bc04186f6852b))) (q (q (w 0x2c12b8725123e 0x12c32783ad074e 0x744132866b0176 0x1d1c0828343052a) (w 0x18744a680f30966 0x180c2ea85990be2 0x19436e806d0c0e 0x1d3c17b88370e76)) (q (w 0x3dc39f802b05ea 0x3c4207874b0e1e 0x19621a826c8057 0x1b618683b50e99) (w 0x1222041c12708e1 0x49419940ef8a46 0x3ce09582e281e3 0x268207bc12505c5)))) (q (q (q (w 0x138c4c241058016 0x4163a7810483a3 0x412132c1eb0a35 0x158214ac4430892) (w 0x1c42199c3870712 0x1d421a0c0bf105a 0x2ec44243438a5e 0x95c3358725081f)) (q (w 0xd0435545b784b6 0x111422383418eaa 0xd02388c42d05ee 0x1c440828451089e) (w 0xa5439f842d05ee 0x15c027873a852b 0x1c9429a84cf098e 0x95412886dd0cd6))) (q (q (w 0x106c1a1405784a6 0xa5402b86f70683 0x1c3c20c829b0e96 0xa561dd848880af) (w 0x15fa02bc3f700ad 0xd0e21a82b10ad2 0x1d1c29882550ded 0x1c461fd8535098e)) (q (w 0x1761d6805d00e9 0x23dc2308459020a 0x21ec10681b10f4e 0xfc025868d0c9e) (w 0x374043808f0d56 0x1d5409b891f0696 0xa9c12b85b70e4a 0x1bdc451823502fe))))) (q (q (q (q (w 0x2ec01582f704a6 0x253430385990baa 0x1c4433589710c06 0x15c3a188370e76) (w 0xdcc3aa402b8e1e 0x1d1c446853509fe 0x1b7403f85bf0e96 0x17c430e894d0056)) (q (w 0x1c3c1e589710c06 0x20dc39d87110cd6 0x1cfa015c0570e86 0x162015c02b10d6) (w 0xbdc027802b0962 0x1c44335870f05ea 0xaa02bc8370e76 0xae02b86dd09a2))) (q (q (w 0x146202bc3a10a39 0xd3a02cc51f0712 0x142428c4075861a 0x41609882e280ff) (w 0x11c21a7c5050a39 0xcdc1ef4373886e 0xcce199851a8743 0x1232284c3bb07c1)) (q (w 0x124a2dbc491134a 0x112c2ad45bf89ce 0x193e16882448c07 0xa3c346c2cd11c1) (w 0x82410181c10816 0x1d3601481768e1f 0x18d23a7c1371069 0x19ec003800b001a)))) (q (q (q (w 0x3d613480f48f4f 0x9a61cf83a90015 0x8d23e6c2cb1165 0x20d63da882d8176) (w 0x1c2434c11f122d 0x3d408b40718776 0x220621a83ce90f7 0xf3a41cc31b1071)) (q (w 0x228e05f85d310a2 0x14bc36147c78f8e 0x13f43f483d2914b 0x259c06c47e98636) (w 0x241e29686ce91c3 0x244e027831b0ae9 0x11c248ac4cf0d91 0xfec05049238876))) (q (q (w 0x1b4c26389068143 0x5640ad8930920f 0x121e1f58486924b 0x1542493c12105c5) (w 0x12406f492f886a 0x172e2e588249263 0x8da49dc42d079d 0x219c1e7493d8176)) (q (w 0x25160b9889890cf 0x1b224a6c86b0d95 0x165c06e804f07f2 0x253405d82370ba6) (w 0x198436381370a6a 0x1b140ad825504a2 0x1b0420d86cd0492 0x13c48a494d84a6))))))) (q (q (q (q (q (q (w 0x16c44aac1a3122b 0x56c05d82370ba2 0x12c412986c102b2 0x259e12486c5129a) (w 0x259e4b382550cc1 0x94433084c70061 0x1b044a6896704aa 0xc620d86cd04a6)) (q (w 0x10024a6c4ff1165 0xc5c4754967897e 0x209424e80ad0daa 0x56c3da8811046e) (w 0x25b42d6895492db 0x259c36885350962 0x1b140ac815b07e2 0x1b1c12986c10492))) (q (q (w 0x56612a866104a2 0xf2c018859f0b41 0x95433081590d9a 0x5661f682530d82) (w 0x74c25889151259 0x2ec11b85d10b62 0x94c12a86c10cc2 0x1b2c12486c502b6)) (q (w 0xc448345a182b2 0x241e0ad893c8063 0x1b02018c0310f49 0x165c06e804f04a6) (w 0x2ec48381370ba6 0x94436382550cc2 0x168436680310d92 0x92436281590d96)))) (q (q (q (w 0x5661ce84768063 0xcd22d0c4c70d9d 0x24b62558915871e 0x15a49ec12706e5) (w 0x133436840578a0a 0x2292266c4b70d9e 0x109c34148a58062 0x13c06d8683811e)) (q (w 0x165c29a83f90d92 0x1b0448380bb0ba6 0x96412b86c50cc2 0x1b4c01886c30496) (w 0x1a0c48f4955914a 0x241c05d85d30b2e 0x229436980310d86 0x165c34180de920f))) (q (q (w 0x1b4c02780310d86 0x23042664683914a 0x56c34185b3124a 0x133602780310d86) (w 0x138c341c3c310ed 0x12dc36786d112cf 0x1b0c0ad89251182 0x1b24360804f0062)) (q (w 0x14c4367415b87f2 0x56c4c585b28d9f 0x133436a8569086a 0x241c362824d0d82) (w 0x19841fc81370d92 0x229436988dd0a6a 0x255436381d30d9a 0x133618b883a82b7))))) (q (q (q (q (w 0x168401885310d85 0x141c478415b82b6 0x120e25f84828b43 0x1b0c43584c70d9d) (w 0xc60ad86cb0062 0x146428f838903ad 0x75e388866a82b7 0x402330c3b5121d)) (q (w 0x4842514101876a 0xef600483bc8947 0x260a335c565125d 0x12d448246c186b2) (w 0x1b161dc89808d87 0x246a363c07b1171 0x19ba364c031011a 0x1aa2328c6511092))) (q (q (w 0x10d421b87391312 0x123a365c735085a 0x14aa366c8e50a42 0x106c39646cf8c32) (w 0x1b4612a8669038e 0xb1c05d82490e19 0x106c396889d0d96 0x131c368831b084e)) (q (w 0x1ca402784bf0e62 0x19a426886db099e 0x105448e46d184aa 0x5fc25785010846) (w 0xc5c2c787b5046e 0x1ecc16380dd0e62 0x1b2c213889d009e 0x1cac05d81d30e5a)))) (q (q (q (w 0x1b44124870d10d6 0x1b2c3d287288d97 0x94c36886690db6 0x1b463e088fc8d97) (w 0xf42365c2550d95 0x362369c31b0162 0x122c18a46d58f86 0xc6c24c43158052)) (q (w 0x1c4605d80da8917 0xf3a3e0c7871281 0xc6c1e848498162 0x101e0548406914b) (w 0x1e0a0b6c1c502d9 0x101423248b98a5a 0xd641af842a9183 0x241e2fb83d2920b))) (q (q (w 0x243e158834d05c1 0x246e15d80bf0471 0x372492c43d0aa1 0x220a497c0b5024a) (w 0xc42b648838062 0x15c601885708adb 0x166a2bdc0310af5 0xc42bc459b8062)) (q (w 0x16ee01885ba8af3 0x16e22dec0310b79 0xc44b245b98062 0x201601888049283) (w 0x6ca4aac03112ad 0xc400041b38062 0x1de01880768003 0x147a018c031111d)))))) (q (q (q (q (q (w 0xad407b488f872e 0x25e04b85e281ef 0x255e1f683fb0ce1 0x119a42dc2b510b5) (w 0x166c3124965880a 0x20ec1bf831d09f6 0x59c371437f8f3e 0x2584321496d8ed6)) (q (w 0x15a415a885b12c3 0x2c31e485b8252 0x25c63be800d000e 0x25524c0c57b06ad) (w 0x260e17182e70552 0x22ca4c2c13108e1 0xdb41a845a18b42 0xc2403e801b06a3))) (q (q (w 0x232e06488ca9317 0xa8a4c9c0b50da9 0x17e20ddc1b50376 0x152a4cac433085e) (w 0x12aa4cbc4d909be 0xf4254499b8976 0x61c119499d8956 0x226e0c3889a9343)) (q (w 0x123424782510e99 0x137426c81b9098e 0xcbc1da83a0934b 0x26964d28786934f) (w 0x9444d5c5310e0d 0x21a24d2c9a51367 0x82c4d248698b2e 0x26d605d8586934b)))) (q (q (q (w 0x1a724a8c5bd12a1 0x123234ec797084e 0x13640dc848f0e9a 0x2f41e7448f89ba) (w 0x26de1d98516817b 0x136426d81e90efa 0x136c4db49bb89ba 0xd0c1e949b789b2)) (q (w 0x26ec10849bd886a 0x12fc0de89a50372 0x13140d584aa9377 0x13764dd84dd09b6) (w 0x1a7613e827f0d39 0x180e26d84df0c05 0x94c4ddc4270545 0x13640df81b90fee))) (q (q (w 0x20b438f49bf934a 0x237412687710cf6 0xb842eb87b510d6 0x157438382a704fe) (w 0x7d426d84df04a6 0x1e5c4d287350ad6 0x74c3be49bf937e 0x9ec2de49bf937e)) (q (w 0x1ebc3cf49c184ea 0x265c21082a29387 0x159c3be879704a6 0x1cd40df81b90ad2) (w 0x1df409b8470938b 0xed433087f1085a 0x2cc30887710d76 0x243c2ef80ad0176))))) (q (q (q (q (w 0x7d4383869d05c2 0x269439a871f0562 0x1e6c4e2824d04a6 0x19ea487c9a5137e) (w 0x1e1a487c90f04b6 0x1c1c24789bf8a62 0x13c4ae448f8492 0x20e43b849c5826e)) (q (w 0xac44e2867b07ea 0x12dc247871f030e 0xec43be87630ad2 0x136426d85170766) (w 0x13743c7873503ea 0x26940dc82110dda 0x10d42c4448f837a 0x243c24785348b13))) (q (q (w 0x9e41418804891f 0x16e627c85b88ec7 0xb5422f879f0ee1 0x10b44d281bf037a) (w 0x20e63d784dd0f1e 0x9cc16f87ef08dd 0x1cd40fa84d90fee 0x10b42ae82a7134a)) (q (w 0x1fbe26d84df0ab6 0x1fbc3cb856b1015 0xe5c46e867b026e 0x156c28b82a7085a) (w 0x1e6c4db877d0aba 0x6e44878211091e 0x13640de84db09be 0x8464d2873503ea)))) (q (q (q (w 0x6840b382550e0d 0x1c7c41c81870b5a 0x13743c781f5049e 0x131c3c3855d0962) (w 0x136c26f855b0422 0x59c12487068343 0x176c41c85af034e 0x13c3c381f50bae)) (q (w 0x15ac3fb8796891f 0x123c16f82e504e6 0x1cd40fa84d9026e 0x19ea247c2a7134a) (w 0x15742ad848f0342 0x12c426d84df098e 0x68610888d90422 0x8440d084d10dd9))) (q (q (w 0x123e05f87b28343 0xb1a3f7c41b0f2d 0x13c405c125016a 0x236418d824f0cf6) (w 0x1aec16a84d10dda 0x15742ad842d08a6 0x6843be86030ee2 0x6fc0de84db09be)) (q (w 0x13743c789a50e6a 0x9244d541a18422 0x6f610884c70f0e 0x13c41cc2550cf5) (w 0x7d429882c30e0e 0x1c7a487c4dd0f1e 0x1e1c376890f037a 0x84446c831b098e)))))))) (q (q (q (q (q (q (q (w 0x1c1a487c4dd0f1e 0xac429889c51072 0x7d40de871f030e 0x1bb425884dd0f1e) (w 0x844263878711b2 0x1e6c4d287350ad2 0x9544d541bd8342 0x84426387871073)) (q (w 0x26de26389be9357 0x2b43fd49bf8422 0x1ed444d82390d76 0xb0c0d283170b5a) (w 0x92438f81870562 0x19ec02789bf0e0e 0x6f43be83f11356 0x23643c3890f0ee2))) (q (q (w 0x1cd40fa86ed098e 0x12c426e878f134a 0x13440d0879b0422 0xd407241a18422) (w 0x16f4315403587c6 0x84601e8336837b 0x156a26ec8191059 0x1fee26d84df08a6)) (q (w 0x68426c84db0a31 0xac437c85569033 0x2292487c4350176 0x125c2e749a58f5e) (w 0xac44878435137a 0x18043cf490f8176 0x19ae21a866b0c7e 0x20644d984c70f0d)))) (q (q (q (w 0x61c4bb84fc9357 0x26fe11182e692ef 0x9b24e2c96b05cd 0x9b615880bb0df2) (w 0x19ea4e3c1370c09 0x1df44e388399072 0x9cc17484790e6a 0xa9c191842d0fee)) (q (w 0x146c26f879b0aba 0x1e1c0d084d909b6 0x1e1c2a78819098e 0x265a174c819098e) (w 0x71c0df81b91376 0xed421687f28373 0x216c35d80cf134e 0x71c383825d0d3a))) (q (q (w 0xd8409b85890ee2 0xe5c26785330962 0x68426c84db0a36 0x19ec02789b30e6a) (w 0x12fc3c784c70f0e 0x206446c84d10dda 0xac43a941bf85d2 0xb9c41481a686c3)) (q (w 0x1c1c34e816709bf 0x4cc1b0871f0492 0x1df41d9865703f6 0x13c4d98735037e) (w 0x146c376878f0f0e 0x236426884bf098e 0x12c40d084d909b6 0x6fe33d82e91032))))) (q (q (q (q (w 0x2062174c037066d 0x6fc12a8707136e 0x183c2f78936837f 0x4dc0dc846f0636) (w 0x131c25884790efa 0x146c1cb84bf0f1e 0x1cd40d084d909b6 0x134437688d91356)) (q (w 0x202a0d0c42d1032 0x1fec3b886bb0636 0x1e5c2b5877d0c06 0x1e6c191842d0342) (w 0x1cd425f878f037e 0x1bb446c804f1356 0x1df20d0c81909a2 0x6842b485670fde))) (q (q (w 0x20e40df89ab0e6a 0x68640c84c70f0e 0x15420dcc4350651 0x25520dfc43909ee) (w 0x7e40d343238af2 0xe6c23b416382c6 0xd8615585528653 0x15ea1d9c0450af1)) (q (w 0x16ea26cc0b10172 0x7f226dc2b30556 0x3f417044f788a6 0x15ec19083d081fb) (w 0x13fc42242e189b2 0x68c0b681a48a9f 0x68e13e821e82db 0x16264a7829711ed)))) (q (q (q (w 0x4a301c94d0e15 0x9ec10f40138022 0x57c0b5460f82be 0x13fc479416b82ce) (w 0x6843e646578976 0xb2e0d082ca8cf7 0xb7a34ec2a71299 0xa1c10f40fb81f6)) (q (w 0x13fc4cd415f82be 0x148424642878902 0x13c627881768d77 0x70215fc1a1057d) (w 0x68415e41c18342 0x1bb60d08856857b 0xa3a383c1a11099 0x684145428f8342))) (q (q (w 0x1c7e0d088708517 0x212a39ac1a111e1 0x68447f47538342 0x1e0d080068ee3) (w 0x32005c1a10015 0x6844c4400d8342 0x16360d0858c8efb 0x81a16cc1a105b1)) (q (w 0x6840c242078342 0x1860d08060830b 0x1c3a049c1a10125 0x684134470f8342) (w 0x6860d085a084d3 0x16ea2d0c0070cd9 0x34317466d855a 0x343044787800e)))))) (q (q (q (q (q (w 0xe7c13480070f1f 0x2c31942698752 0x16821cfc007001a 0x16fa1d4c00d0016) (w 0x178a2d0c4c902de 0x1dc22dfc007001a 0xb4c4c747978302 0x1f3616981c08f37)) (q (w 0x4623f7c2150e79 0x1ae061806b10f6 0x30e003800b0f1d 0x9d613a827b0b75) (w 0x124a3c7c2850d09 0x218a3f9c4c909c6 0x8140e047fb872e 0xe4c232420583fe))) (q (q (w 0x247240cc7571166 0x3a414c45908c2 0x3e003800d0016 0x20e622c846112e1) (w 0x1e1a2dfc00b0b7d 0x78c0c747878016 0x78e0f284fa831f 0x12b20f2c4e30d75)) (q (w 0x42227dc4c5125a 0x70c402405f80be 0x5be0b788988213 0x1a360e0840b0d19) (w 0x23f20acc13902b1 0xd0c1e745818b02 0xa9c11a46bb886a 0x16d2425c5370aba)))) (q (q (q (w 0x1f9c352484d824e 0x213621b884c8fcf 0x1bea2b7c56f01b9 0x934391485790be) (w 0x21c64d2858e90c7 0x1f9a43dc7b90571 0x126a3f3c42d086e 0xabc3e3449b919e)) (q (w 0xeae1d5851e8f8f 0x23ba44cc96b05c5 0x120c39c43fd87fa 0xc8418f8980919f) (w 0x23664c683ce863f 0x22ca336c2a90cd9 0x1fa169c50d05a6 0xa4e1498707040a))) (q (q (w 0xa4c0e8820500b1 0xd1a02cc4c909c6 0xffc23f4293873a 0x153e2a7872291df) (w 0x23c622c84610f0d 0x22820b5c16502d5 0x12ac254817f062e 0x70428787a69143)) (q (w 0x12fc26387828a1f 0x24b64d882be91ff 0x1d5a4a7c53111fd 0x25ae29b855d0726) (w 0x7ba4c0c6cb0de9 0x4d443c41ef922a 0x21d248ac64910f3 0x217a4c4c31702fe))))) (q (q (q (q (w 0xaec46c44c38986 0x92c37948d98882 0x131c249498d84a2 0x217e265885e931f) (w 0x265e3fb84eb057d 0x2fc46c499b929a 0x1234278849091b3 0x143628688b289e3)) (q (w 0x202637388090de1 0x1cd414c82bf0a19 0x9e013817c8a1b 0x34003800b0bf5) (w 0x26ae05d87ce934b 0x268a2e1c5c3043d 0x74410349a388a2 0x13fc280825e9363))) (q (q (w 0x26de16681c09367 0x271e27581cf0a31 0x19ea4c8c5011321 0xa8638382a10a0e) (w 0x133c29a880104b9 0x228c48d47078df6 0x4ac34a48018882 0x1f3616687cc9147)) (q (w 0x12ba48dc31b0fc5 0xc5c41284f502fe 0x1ebc3e5883b0aae 0x68e2c281a2904b) (w 0x26920fec83903f9 0x3722c2c45908c2 0x13c19249c98082 0x11641cf4325826e)))) (q (q (q (w 0x272e13182a2873f 0x2716027812b1389 0x26421f7c3ef1195 0x117c3be48cb8982) (w 0x26461f689a68efb 0x1a324d3c56b1309 0x13dc0fe468d851e 0x84e10987ee83fb)) (q (w 0xc7a035c00900d5 0xb242c4431f85ee 0x1626499888289ef 0x1aa3f7c4b30915) (w 0x15a4487406b86be 0x213605a884c9107 0x163a388c04f0e21 0x23c43cb490f8b0e))) (q (q (w 0x273e166858c939b 0x1dda3ddc4e30f75 0x131429a49d19236 0x4cc02580de93a7) (w 0x275e12c86da93ab 0x21ea4ecc5250489 0x248424e487b8176 0x276e0c382331243)) (q (w 0x14dc16989cf1299 0x273e09580d885a7 0x277609881370cb9 0x15be02481330add) (w 0x1ab207ec0fd05c9 0x1c006800b0ee2 0x277e42285050a0e 0x1e5c3a987a10b09))))))) (q (q (q (q (q (q (w 0xa7c29b86af1332 0x14e02980e49333 0x120425e850b06f9 0x142e13182d486fb) (w 0x168c2eb80fb0215 0x3ee09085d30f6a 0x1f3a400c1871001 0x271c2a547cf8562)) (q (w 0x253427f82cb09d6 0xa9c2ab49e18a6e 0x12bc29384f5048a 0xf3c18b80ad095a) (w 0x10d43d787cb1076 0xb4e16986a6895b 0x2c006800705fd 0x130626087a48aaf))) (q (q (w 0x278e3c585310e15 0x1c024f2c81d0df5 0x20ea4f3c6d70972 0x10d419e833f118a) (w 0x20ec19d8474867b 0x163c2cc87af0c2a 0x4dc21a833d01be 0xcf63e585888677)) (q (w 0xe644e2858f03f2 0x13c192827d01be 0x4dc29886e70d2e 0x16c40b18588918b) (w 0xe642c785950f96 0x1c04027832501be 0x125421388c50dae 0x279419d8435026e)))) (q (q (q (w 0x1d6a19dc9e113c6 0x14c43bb458983a6 0x1bfa4f0c41b118b 0x1a524f0c9e103a6) (w 0x27a620d89e3884e 0x130425f833b13c1 0xcec41886648677 0x1b5219dc2db04ba)) (q (w 0x74c3bb49e18162 0x27b64b3829a93d7 0x108c2df433b8676 0x14c439749ef882a) (w 0x27ce298871893e3 0x27de4f889f58496 0x1bd24fcc4271139 0x27dc4fdc6f30496))) (q (q (w 0x264a19dc9ed0676 0x109c3424993886e 0x27f6213865c93ef 0x1b924ffc41b0dfd) (w 0x106c38b4a018836 0x4641c380729407 0x93419d4a0580d2 0x28260f581c0940f)) (q (w 0x1bcc1e187f313e5 0x6a626285350352 0x1c8c2a7842311e1 0x5740d1868893e7) (w 0xfc10681b1084e 0x16644ea80df0c96 0x1c4c09b84710c2a 0x27cc21a84c50f4a))))) (q (q (q (q (w 0x1bcc05a86a70352 0x22b42a741a38e1a 0x16643d786151102 0x4dc0d180d90b1e) (w 0xcec50387170e1a 0x68e19d82570836 0x3e20a8423001d 0xa042dd41a9884e)) (q (w 0x93433341b184ee 0x22820d1c33b0346 0x154c4f584f50902 0x175432184c50a62) (w 0x2ec442891f0562 0x153e05d88148677 0x13ec01d80371055 0x5fc2408875054e))) (q (q (w 0xf3c433872f0afe 0x10d409386a90a62 0x15341e5833b0e5a 0xce405d80d9023a) (w 0x2214440872c806f 0xdc2c787b50f5e 0xde0d180bb0836 0x2ec4e7891f13c5)) (q (w 0x13ee49d87568677 0xca4402457f8f02 0xb9a2ddc42f0866 0x71613d821f038a) (w 0x8b401585bb079d 0x25343cc427b8176 0xa9c09b81c504f6 0x15fc41682ad0552)))) (q (q (q (w 0x185441682a70176 0x20343da87af0bbe 0x16442c785970b32 0x68c01b841b0676) (w 0x1ed434e882c84f7 0x1ce44fc80d90b1e 0xdc20d827b0e5a 0xcea01bc1a30176)) (q (w 0x1d9a13dc1a30836 0x13ec05d88850f4a 0x1ebc41682a7098a 0x2ec13d858f0f6a) (w 0x153a13dc0370346 0x1f6c4e9433b886a 0x163a01bc03704f6 0x95c01b427b8676))) (q (q (w 0xabc09284dc806f 0x1a7405d89b88a9f 0x247c2c7833b0e16 0x95c0e986f50dfe) (w 0x68c05d8037098a 0x2214153857e806f 0x163c3da87af105a 0x8b412e44c58176)) (q (w 0x16ee01b81a30aff 0x2ec06c812d13ed 0x14344cd427b84f6 0x9ee372827b0de2) (w 0x1e2a286c9ed0eed 0x143444084fb13da 0x1ebc298882d054e 0x9ec388858f0f6a)))))) (q (q (q (q (q (w 0x16ec0d180370176 0x13043ad427b8836 0x1436213869089f7 0x16ee06c812d0982) (w 0x1ebc440469d8176 0x2ec34e88158b1e 0x105421189a48d3b 0xa9c260876712d6)) (q (w 0x16ec2c787b5105a 0x2ec13d84fb0d3a 0x180a13dc41b0346 0x1bfc41a82a70676) (w 0x1bec388858f0836 0xdc13d86d70982 0xd9c40240378346 0x9ee26688748347))) (q (q (w 0x199429889ed0ce9 0xbe201bc037099b 0xc4c188800b001a 0x16ee21386888623) (w 0xf32301c5310d2d 0xc7416343cd85ee 0xacc1bf431d8086 0xe6401889251202)) (q (w 0x2e44e4437f886a 0xc7605c831c8d3b 0x11d2415c0bb1101 0x24cc308832906fe) (w 0xbdc41d437f886a 0x20ee213868a85ef 0x23c4f684270c05 0xfdc14d4867806e)))) (q (q (q (w 0xb8c155895490eb 0x177c2d9886f1103 0x1f2c256837f02fe 0x220417344ad8f5e) (w 0x12b625685d71103 0x255430a85e101f9 0xa0413b847109b6 0x1f1405c86c9095a)) (q (w 0x1b5c4f6804f13ce 0x1bcc4c6824d0dea 0x12fc21a86f70e0a 0x234044829b0fb2) (w 0x1bfc2138687025a 0xde433803710ea 0x4b401b833b10f9 0x1bfc21a84270d0e))) (q (q (w 0x22da01bc86710ea 0x14c43c5408d8176 0x12b621386a081fb 0xea23e2c4611089) (w 0x1164230887d8846 0xdc385853711d2 0x213437f403790ce 0x219c01b86a50836)) (q (w 0x221620a887c806f 0xac421a87b51049 0xde01b84cc904b 0x8aa450c3fb0535) (w 0x95437a417b82f6 0x15a438548ad84b2 0x24960c38586916f 0x1e9a49dc4151031))))) (q (q (w 0x26e6282899b882a 0x11924e4c08f0d11 0x158420a85490666 0x274e04786d48667) (w 0x17b24f3c0bb025a 0x1341ce83471386 0x182a4f5c31b096e 0xe7423749f39386)) (q (w 0x249605f892493f3 0x281e16089790cb5 0x2fc41688690ba5 0x454231811890d3) (w 0xcca033c067140a 0xafc10381c10a0e 0x8ac299051a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,19949194611137382822494212),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,139102046617628),(9,10920940888539839766533),(12,7674638256168252850309),(16,7674566192526900969608),(17,125355601207437),(19,1026919682362613909),(21,1491011),(24,56826646987983072070380302455355416580),(26,38219686411668413205998678092641648788),(27,9335092931777203798103),(41,65287897906426778783719557),(43,1148545462221480112),(44,1139536613699035293),(46,7563957791726800871560),(47,56825896815999337094086789),(48,140203236270257),(50,115457101809195093984813111),(51,345764107516461582118808967110381446242440),(53,67103020661321796974485639),(54,125908511432852),(56,1148538315999994054),(58,8560320693277115883718),(59,19949194611138482535448580),(62,118761350340756),(63,1062977069301235887),(65,12987084341976450195481),(66,140202632405182),(70,819741999438700567),(73,8043748802220925706372),(75,6198813155830516449320),(80,115461875736729),(94,1540282755446136851),(97,1135026966690889852),(117,38688024583653881769361430),(119,1130525566757953671),(120,3468280650071825137689),(121,96718788228421268288020505),(122,981889732597473426),(123,96718788507646094452449305),(125,6308062139110387334531966749032469),(126,139653278580789),(128,140202162643094),(130,96718788372538105765789725),(131,77078245421930237054738566),(132,428359293447726618612752400430),(138,77078356061857884149358750),(166,7674552683927042113669),(172,12987084341975041187857),(173,9372008966515296960686),(175,11363433064927097757716),(177,89464348029149190027550728),(181,421971238626495623837783361260723659489286),(182,6004316231099598000573751083728900),(183,9335097462319832473769),(186,316950431387244764237240991775),(189,564557484106178382911016960132),(192,140204511191199),(194,9408911461860494270609),(199,10847144917140509089798),(200,8781695141208057766014),(201,1044962122311065775),(206,19647073881740212246355976),(207,7895918079571503816727),(208,1148557006153957565),(209,507587455961990950708201242668),(212,16980230172),(216,14905446628856040898589),(217,32038895664264827462058000),(220,103367843486942513972305945),(221,864795044384989340),(222,1652879341253935148),(223,14093889002892302229583),(224,12483674284),(226,792374717153412948367394471956),(227,8412530502476195242009),(229,99135754568056224505602065),(232,139103590383803),(233,1900769),(235,548888),(241,1648378493358686271),(242,1139548710005153988),(244,1071984270166999137),(247,4848070369274782622717381442863238),(254,9408979000460064317536),(258,12483698857),(259,12953534641),(264,1035941177416278183),(265,77078356052838589461323934),(267,118761685811348),(273,1445725855640436768),(275,99515802632220),(280,316932297389270077608584019990),(287,139653547016288),(289,127557174878342),(303,1144034165945630846),(306,1071986467646464175),(308,9298172442926567202940),(310,38388006882169101775986713),(311,3468379737512246435871),(314,14905446628856040955950),(317,103371681004228430906794071),(323,140203236565158),(325,106115557081245),(327,103915996954781),(329,99135754568056224639754248),(330,999919528296767623),(333,1892568),(335,140204712566957),(336,1148557005885464733),(348,10330568524683647590420),(350,106115691282591),(351,140200686117036),(352,869299739899117598),(353,31133566412661804285370376),(355,28412966809682178847457288),(357,140200551833772),(359,9408852906269715611798),(361,77078356093365488548495390),(364,68916815471342982381764756),(368,1012738319093439244299231444996),(372,1035941177416278159),(377,15504023768),(379,1540300898059345987),(380,108311694327940),(381,109411205955716),(382,116008275722372),(383,124804368744580),(385,1049460773398061237),(386,13023977846617617973310),(387,1459221259950268420),(392,125908712800453),(394,1049450876786745509),(398,3468379739159299039239),(399,262474421489161483201370275844),(401,2150098845719447346883892655210500),(402,2596388618047743746832667406180372),(404,12987084341975309688864),(407,14899929223),(410,963883583378350214),(411,1035941177416278150),(413,15237582615368918556697),(414,1022577162761884188766766637100),(416,15100043317),(417,12655038445049581412407),(420,4624854909797813294788254985568404),(421,1396151622303997977),(422,176475777458198),(423,1148545462288638128),(424,7969916788280345002120),(426,1396185707164459033),(427,15053020595190753755202),(429,112709740839044),(430,113809252466820),(432,14093889002892771729467),(433,120406322233476),(434,14093884498192089227295),(439,130857454641328),(441,12987084341975980441631),(442,6198754580444501057576),(444,886471458323293278057397870624),(445,11437274089914821238809),(446,140203236565199),(447,321050808801651114108837199048474167886519518950998020),(463,77077507507122496574054502),(464,569519521424225367597751271558),(468,981897982156111924),(469,1062977069167222960),(473,122406174390860263425384454),(478,8486475169636828758163),(483,15938563410262653149239),(486,188022797295683),(503,122060220588185),(505,1761481),(510,123709957939360),(512,15571099863),(513,1076488417469587590),(515,109413554888838),(517,140204578291884),(518,140203236507745),(519,11437553330685716389913),(569,316951037030921847499254923295),(574,9408965508355698925777),(577,17114652898),(579,118210990350469),(580,999917878962176135),(581,13208364209916567281737),(583,31133308234815862091358239),(589,38690312196115996344827942),(593,26296534901074886576562205),(594,109963310071862),(595,1860056469454905366),(598,139654956302364),(608,1892553),(609,15503990985),(610,695798774901048078207833006105),(614,1139537711398584344),(617,1616840099679887385),(618,1892567),(620,15089828501747556081668),(621,14905541226988472623148),(622,316938946591989954306904424473),(623,2596405940442843567584320935952392),(624,1648386740299874350),(632,626467786025566774630070681732),(633,1135037413527748780),(635,1148539963723473053),(637,127008626180168),(638,13208332683068834390054),(644,999919528296767638),(645,7084410015749359648926),(646,139101643276316),(647,591805162288193768964094099480),(648,11437373174605322436639),(660,125354527137816),(679,38688836253903923871735833),(683,124809201172684),(694,1751936540138848260),(695,316932297389238548562029232145),(696,1769950938648330244),(697,13245230641827243393032),(698,3579060201952221798408),(699,14942340130748496445506),(700,1823994134176776196),(701,1842008532686258180),(702,1445725855640322080),(703,864790095777169463),(704,31435871731111196889497625),(705,188570405363750),(706,9408843892472384053320),(707,227052842434582),(708,127556771381320),(709,3318031),(710,1139548157161939118),(713,3449113),(715,3514649),(716,3547417),(717,1787965337157812228),(718,3416349),(719,1876184),(720,125907236135081),(721,3514655),(722,28412966809682178847457300),(727,3449129),(728,3481897),(730,4722803383716385390614),(731,70126147164355531113824388),(732,119688342114800850189107244),(733,139100435169308),(734,1842030525603495980),(735,981897982156013608),(737,1265544484197007380),(740,316944085707396009139298893832),(741,1337638912679927846),(743,4722938491703528972326),(746,3547447),(752,3547457),(753,756685010740740136),(756,549710667370013839713662861458),(757,1026900988382969956),(759,3449161),(760,3481929),(761,3514697),(763,2892119),(764,14610298737421724516418),(765,900800198816596040),(766,864771401797632064),(767,1860056471602651206),(768,3449175),(769,125354794983452),(770,38689205319392536505581600),(772,1134987379439861884),(774,2892061),(775,11363487112520941248532),(776,3514721),(777,1143994578694602878),(779,8191327264458147291289),(780,15436906723),(781,3137895),(782,3481959),(785,138551887700040),(787,963850593599782998),(788,2596403464562838815329111993745430),(790,1013431976446255264),(791,819735405523927094),(792,128105319268406),(793,1035908187637710950),(794,684627416702812184),(795,3416445),(796,1481701871268839432),(797,3137857),(798,1008886589873487968),(800,972892981387763859),(807,9408663734191356371094),(808,900803498021822473),(811,140203236565190),(816,14899929238),(821,38388006954235494054682697),(822,14905446628856175190060),(829,1148557009173799084),(833,129757876101337),(838,9408654724793481027741),(839,1396163717603188767),(846,10330568516987066195975),(854,711649014467035166),(861,4685909891719199383574),(864,76170591709399203657646216),(865,13208364209366676987945),(866,1026939475719528595),(867,972895730300788883),(868,14942159953224739758086),(869,139101107298368),(870,9335115478367810846884),(871,1126026365982359730),(872,1265559328744988697),(873,12618036865012607426579),(874,3468379716618840883220),(879,15369773271),(886,9298230997419579277484),(892,210560637919254),(899,7084369478403970629684),(903,9408654726441876037777),(904,84628017435285879810891796),(911,9298230997419579539660),(915,8486403092793753395252),(922,139101174472878),(926,77078356052838589796892830),(928,1144014365272825887),(930,810733703222796349),(932,7379517371482253041727),(934,887308094182588581),(935,711652310518341665),(937,139100905971886),(939,140204712902846),(945,2535563670948496279326200072478766),(952,1148539962448511135),(958,1148557007630278815),(963,981897982156128310),(967,6198808639032118452264),(971,1148555358832525471),(973,140202632143007),(975,1540287703718486089),(976,140204712763580),(977,38689205319374392080367624),(978,1900745),(979,981897982155882520),(980,38388006751549868504039456),(981,12618009843414641926169),(982,9408812373322977894598),(983,3383639),(984,2810185),(985,31133308234815862091358230),(986,3383607),(987,2547993),(988,154485544902678),(989,9335178528762594345141),(990,2629913),(991,140203706269907),(992,1026940575633997924),(993,154487692648470),(994,1148557009173995679),(995,423386198091161631),(996,140202162249881),(997,3383679),(998,140200551743647),(999,38690312124049053907869718),(1000,576530577130709023),(1001,1769673),(1002,4295295000),(1003,9297884160865784561694),(1004,119309091799092),(1005,119309897105472),(1006,14563213336),(1007,139653614125128),(1008,4722938500501971124256),(1009,314467903397401868480129982505),(1010,65288635762665729982627870),(1011,631424985020523768239476105268),(1012,31133566520765789206003734),(1013,1139538264443338948),(1014,4722803383716385701920),(1015,13208364209366677250121),(1016,1013428127752511638),(1017,1139536612960837796),(1018,10268082216),(1019,140204713017532),(1020,3800421130838347161622),(1021,12102005439999112716358),(1022,2629943),(1023,176475777458214),(1024,4685936913316292403231),(1025,756688860037414952),(1026,262470492037476332793191841836),(1027,99516003303448),(1028,626467784069982203839075090472),(1029,28412966809700321191993352),(1030,3416373),(1031,7969961829224622055559),(1032,3383655),(1033,9408852906269245431961),(1034,1265581320789745686),(1035,69521204589670402100478086),(1036,77078356061860084581908638),(1037,125357748363336),(1038,125357747929141),(1039,83566508015640),(1040,3624304664),(1041,138548666081304),(1042,8377209640306557322775957288263735),(1043,38690311993429820635922464),(1044,9408843892471847182400),(1045,12618144956902162227225),(1046,1396163717401862169),(1047,1017933926403367090),(1048,125354526547992),(1049,1049447026616762533),(1050,1860034479021023257),(1051,201),(1052,9408848406517640323168),(1053,139101106339868),(1054,96718788507646094117044256),(1055,1044961022799421613),(1056,316944085707396009139433111560),(1057,2596405950115504647231149126713352),(1058,140204713033950),(1059,9297807599670038765609),(1060,1540282755445891091),(1061,11438129882709094752278),(1062,576514084456095769),(1063,1589841045729558590),(1064,3514711),(1065,3210048754887929675798),(1066,1139534965237235890),(1067,1044958820688265268),(1068,1337586683192967176),(1069,572010483352567839),(1070,1044961022799618244),(1071,15369773257),(1072,100067437764742),(1073,139649319157814),(1074,4722938493354474258464),(1075,626467481985997647987178119193),(1076,26296424220610443178385433),(1077,1900759),(1078,1126024165750988987),(1079,89464347903039054343880729),(1080,1265568125979009046),(1081,316932297315451567319388700680),(1082,1892577),(1083,129757876101316),(1084,10330613552982870114321),(1085,3210012722241076404244),(1086,1139530566318063668),(1087,1017933926738911410),(1088,8194885800190729672730779431804960),(1089,38387195238940657437827097),(1090,139102046814260),(1091,118761685827734),(1092,99135754459968184181399577),(1093,815243901531111464),(1094,130857387728993),(1095,129757942775889),(1096,756683907134595081),(1097,1265581870545502240),(1098,38689205256323997297180680),(1099,1265545583842869270),(1100,316932297389292586809755336712),(1101,93695551328666361425813529),(1102,864776896871931929),(1103,18740379517029239962648584),(1104,1892505),(1105,8264843959344669401113),(1106,1540287703248609302),(1107,8302007728900404797638),(1108,154487222747158),(1109,12987084341976450179097),(1110,10268180532),(1111,10330424401798990340103),(1112,33249297426092078395867158),(1113,140204713033918),(1114,117653516058678),(1115,9371756708302388994100),(1116,126459139039334),(1117,10330505466592283009046),(1118,10330505461644010881029),(1119,10330415389651463372805),(1120,1008928926440472734),(1121,227054990180374),(1122,125359358738485),(1123,316941969976562748141802356758),(1124,7379409246058533036055),(1125,127008761307337),(1126,138553766936629),(1127,1040455771622457408),(1128,9371909852130196578344),(1129,124258908332187),(1130,96718788228420167501348881),(1131,1148555359033999519),(1132,69824827285535),(1133,8302007728900270194847),(1134,1900697),(1135,1013428677844263072),(1136,316932297389292586809755353108),(1137,123709958054038),(1138,139105000005820),(1139,140203706310846),(1140,140204511650014),(1141,9408852906269715513494),(1142,4722803382067117948950),(1143,1013431975908999321),(1144,9408843892471176093750),(1145,1071984270167023814),(1146,9297978754048064987190),(1147,140202632265900),(1148,9298194926832661831741),(1149,9298059818841827450941),(1150,1540278906014588953),(1151,15637200996),(1152,14093889002891899527230),(1153,10330320812410021150725),(1154,138553499181212),(1155,1589822351347335190),(1156,15680200863405396246536),(1157,1126026915805282482),(1158,972895731106570390),(1159,154485075001366),(1160,12987084358469326430240),(1161,31133418915280303409061913),(1162,693300828974794783238631137302),(1163,10330415389651731947542),(1164,9408812373322977894601),(1165,314467903397401870129397424169),(1166,981897982156210240),(1167,10330613566177009647636),(1168,1400676665629655078),(1169,12987084358469325946911),(1170,15237474523478155927583),(1171,96718788228421268288036893),(1172,7969961827575153287318),(1173,1720445434922934319),(1174,1148557008569901247),(1175,10330568530181138620424),(1176,10330361346455935025169),(1177,1720445434923409502),(1178,9408974489713611079710),(1179,99135754491495030974652441),(1180,115465402857555555510771744),(1181,9408979011457261224094),(1182,12987084341975980433433),(1183,139103522553884),(1184,4259616578594857141790073091914923799635935276),(1185,1148545463832068262),(1186,9335097462319832539309),(1187,76170591758970140002320532),(1188,140204712902863),(1189,7637744768021773295756),(1190,140204712976574),(1191,15637200949),(1192,33551602663459632861003820),(1193,1589788262325731336),(1194,14905446628855839596585),(1195,14563328024),(1196,981902380337037398),(1197,1445725857653702718),(1198,2596405940442917354560615908376584),(1199,38690312137563701080678432),(1200,14130782456952109105184),(1201,38690312124036959078678560),(1202,1144037465621381278),(1203,139103724937433),(1204,15237587135461690187831),(1205,140204712779966),(1206,8412679160296561352741),(1207,227053312335894),(1208,1008926177124515936),(1209,2109610781212800197153784948989960),(1210,89464348038150891455676424),(1211,31133566489232894494957609),(1212,869299194304913553),(1213,122408425186410819356295234),(1214,125357748953220),(1215,8412688190593211465860),(1216,139101106339892),(1217,8194885800189954724829349793832992),(1218,12987084341976450474013),(1219,4722938493354943954976),(1220,127008961519655),(1221,7969939308477706453125),(1222,12952453172),(1223,129757741613220),(1224,1035949974515990728),(1225,3579060181061500870676),(1226,119687567288493311217205314),(1227,1148557006153965756),(1228,9408978998260906131486),(1229,1139523969113849880),(1230,1071984270166999175),(1231,140202833731774),(1232,1396172513494884393),(1233,68010047279112320812572822),(1234,981897982156275784),(1235,12987070831177568362525),(1236,140204712960188),(1237,38690312124049053706543129),(1238,1148548761964232863),(1239,140201625632927),(1240,1139536612759666865),(1241,1076487319165960318),(1242,1860034478551121945),(1243,1148522920018280607),(1244,9408979019702927032344),(1245,9334917296341820801196),(1246,38386973832966430800666646),(1247,38689205319392536371265568),(1248,15089914069593136472110),(1249,1860043277261791305),(1250,2596329188160407874007276720431124),(1251,1139541563179245741),(1252,6715317434062517510165),(1253,7084410015749225414812),(1254,77078245291303855749062710),(1255,10330469431197724491796),(1256,37887541454089223860015799973932621865),(1257,28412966733120985450618902),(1258,10330505479785952739345),(1259,92369244913704),(1260,1130507972356915350),(1261,3837386676580274069545),(1262,702645111263600673),(1263,77078356052852884655931422),(1264,3468379716618840866835),(1265,139103254085660),(1266,125357748813896),(1267,29319919505384022590332953),(1268,16979329052),(1269,31133418946813199529615377),(1270,16980435173),(1271,139102046715944),(1272,125357210992693),(1273,1589827299619561545),(1274,125357278019637),(1275,139099495530524),(1276,12986944728737324990481),(1277,98960341909556),(1278,139098421690392),(1279,139100301295668),(1280,139099495989288),(1281,139100435513398),(1283,628931877564461498834834669584),(1284,105015844151468)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733470,get4 s2733470 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733470 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13ac20a82bf1031 0xf2c23481150fee 0x18c2c58954822b 0xf4c0748381005e) (w 0x21440fd810b021a 0x175c2e982df0b46 0x2fc0c389250a22 0x1ed4347402f855e)) (q (w 0x138414081bc80c7 0x43407481e7005e 0x18742d186c30216 0x61c28885d10ba6) (w 0x682017c2af017e 0x23da086c299057e 0x13ac20a82bf08ca 0x265a08cc10d0fee))) (q (q (w 0xbf443641a1821a 0x34003800b0e7a 0x6f640c853708ca 0x1a8c370831b04dd) (w 0x48c01741e793ae 0x1abc3ae87610d22 0x174c428879f0e52 0x13444a781e71342)) (q (w 0x18c2017c4c7099e 0x1bca017c02f0a62 0x1a9438186d7091e 0x10b4213802f0e0e) (w 0x6f41bb8505108a 0x105430c8819054e 0xa6c12784d1098e 0x11a41e583fb11ba)))) (q (q (q (w 0x264a017c4230a9a 0x1e9c09886ad011e 0x247400680070016 0x9741508415001e) (w 0x24ea091c423005e 0x93421381bb0a16 0x48e23483cb0246 0xb2c4ef88690c5d)) (q (w 0x1c00587a7054e 0x3c40c8465001a 0x1fdc2758427082a 0x108c23483cb0246) (w 0x73c28d4123805e 0x98c4dd81bd89d6 0x1414422838712d6 0x9f434441e78246))) (q (q (w 0xbc12e428d8e1a 0x48c4b582cb022a 0x4540f387f709d6 0x250c13386ce8543) (w 0xf040ff81ab05aa 0x134412685350a3a 0xe1c0f388e50542 0x14144b58845071a)) (q (w 0x6ae08a85370246 0x6f642283870379 0xa8c20a83a90a0a 0x109c3fb82630846) (w 0x3c20f3c2cb09d6 0xe5c1a7407980f2 0x83420a846f0752 0x24bc3ec804b0c92))))) (q (q (q (q (w 0x13442c7860b0a6a 0x79c379825d00c6 0x1bd421b81291276 0xbc0d586a50cca) (w 0x11a41e58423022a 0x2fc05d865e81e3 0x6ae2fb87aa822b 0x6de0da81b705a9)) (q (w 0x14c43e084c709e1 0x1c00582f905fe 0x105421189af001a 0x7fe28287c483cf) (w 0x86e16682d10435 0x23743c389e70f4d 0x3c0f384d1049a 0x86c3ab842d084e))) (q (q (w 0x2c17f82fd0a56 0x7fc0068537000e 0xea4007c423082a 0x3c4211841503fe) (w 0x79e12586d881e3 0x86e35389130e25 0x362133c5310f05 0x1a5c047812d102a)) (q (w 0x20c405d85310f16 0x1a150c9f5084e 0x5dc28f85190712 0x1484472829905de) (w 0x14d41e1848d0926 0x138c26384150846 0xa6412c82a08533 0x37402786fa8543)))) (q (q (q (w 0x20d4381858f0982 0x263405a82bb1002 0xa8e078870b024e 0x1ecc15fc8370df5) (w 0x1cd44bc42cb8176 0x27e425786490a06 0x161c30a82a702fe 0xc5c2c78599106a)) (q (w 0x13c09682c701ba 0x130421386fb0d0e 0x2ec1658703097e 0x199415186a5131a) (w 0x1b5c385843504b2 0x1b6a151c0f10542 0x1cba165c6f10ad2 0x1e4a16ac78b0ad2))) (q (q (w 0x1c8a177c7310ad2 0xb52199c70d0ad2 0xa8c1fd85310b3e 0xa8c2bf434f81e2) (w 0x170c06e4381869e 0x1a8409b804f011e 0xf0639c867f0ece 0x19a4345889d13a5)) (q (w 0x2b41e08569086a 0x5dc0018197048a 0x9cc0dd81d51396 0x1484293815d11ca) (w 0x14d41e1848d0926 0xb5427184c7084e 0x20dc16584950a62 0xd3c07883810666)))))) (q (q (q (q (q (w 0x170c06f41978546 0x75613e808f0377 0xbbc4f6853105a9 0x3c41518197048b) (w 0xb2e45b86f4832f 0x65e07882a3032e 0x247a151c639068d 0x12b405d808f0da2)) (q (w 0x1ce433f87670636 0x1a2c44e891685ab 0x6e43038599084e 0x19a439480bb0636) (w 0xccc41b82d50ad2 0x96c078824d04ae 0x65c12b8245032e 0x65c12b82cb01e2))) (q (q (w 0x205438840f181e2 0xc6c3fc41978176 0xb2e3fa8662848b 0x108c32f81ff1335) (w 0xf14001817a85ab 0x5ee0f68753032a 0x5ec4a1838d1335 0xa6c4a689ed0a4e)) (q (w 0x19dc20684bf0906 0x108c11680bf0f66 0x19bc10e82cb053e 0x95416a8437106e) (w 0x95433f8255100e 0x13d42ea884a832b 0x2ec1e988b10c0e 0x7b637384b30636)))) (q (q (q (w 0x10b421b87970d45 0x25ac0f5880885ab 0x131c47289ef0ea6 0x91416a81ed090a) (w 0x65405d829f0a6e 0x42c074895483d7 0x247c2d186c901f6 0x227c2c785d30082)) (q (w 0x10dc157806306f6 0x1d8434881871332 0x227441b81eb0dc2 0xac05d86cb084e) (w 0x3a6116819504a2 0x5ec4a1838d13dd 0x120c14d894d0a4e 0xa7c374840d097e))) (q (q (w 0xe7c35b40fb845a 0x42e3ab894d12d6 0x18c08582a71069 0x3ec02780dd0b1e) (w 0x1b2c213889d0846 0x124a07dc2510176 0x14d4112810b8786 0x14dc27184c711ca)) (q (w 0xe3420a89a483d7 0x13fc293817b095e 0x12fc241829b129a 0x108c07d875f081a) (w 0x3ee1168837053e 0x3a60f5819501d2 0x92436c89cd0435 0x250a0f6c29f0a6e))))) (q (q (q (q (w 0x15d4293831702f6 0x120c14d894d05a6 0x1c6c389804f097e 0x3a40f682490db2) (w 0x108c14f883703d6 0x11ac15140e9832a 0xc6c02787b302f7 0xb7448441eb8176)) (q (w 0x7b606e889f0b2a 0xec41a983170b01 0x7b401f80490cb6 0xfe426782510e72) (w 0x61c05d81eb0ece 0x7ae41b87668093 0x1a840968049096e 0x97a024c0f1084e))) (q (q (w 0x12bc28084150846 0xc5c0bd83d28437 0x163c0bf87af0436 0x13c25c80dd03da) (w 0x9443b3878b0e72 0x1e4c25f84c113da 0x1a8409680bb0092 0x3c2024c0f1084e)) (q (w 0x1bc402487230492 0x126078819501d2 0x15a40bdc2510d95 0x3c2024c0f10092) (w 0x19ea024c04904a6 0x13f2078c505037a 0x11843cd41bd830e 0x89616489ae8437)))) (q (q (q (w 0x97e20a842312e1 0x5bc102807f0381 0x132427185210a76 0x82c03f873482df) (w 0x82e45480dc80ff 0x61c2c0429f8176 0x61c18d858085a7 0xb76269849885ab)) (q (w 0x1bfa177c07b0155 0x12412a83338a62 0xd4e0c38778869f 0x82a1c0c0490665) (w 0x131406c420b8636 0xf0605d812b011e 0x1243bb817b0665 0xf1618b88fc8667))) (q (q (w 0x1ebc25f8501095e 0x5fc0c3858f0ef2 0x2ec02781ed01ba 0x118e024834f0ce6) (w 0xd3c33983c10dfd 0x118c37282530092 0x97c1a786730256 0xd3e02484270d2a)) (q (w 0x118e095816703a9 0x13c23182490dfd 0x93412786e50ce6 0x1ddc199834f0e2e) (w 0x1d6c02484270d2a 0x5ec14c43338092 0x5bc03f88e48533 0x138c396825f0532))))))) (q (q (q (q (q (q (w 0x5740ea407f898e 0xf0c095804f0926 0x1bfc46e85350ce6 0x1b9403f84c709c6) (w 0xa6a0b7c4270d2a 0x7b40c387790d06 0x1c5c095804f0176 0x5bc12a82490ce6)) (q (w 0x1d6c37284270d2a 0x124199807f09c6 0x7b6253858e82df 0x1a541e082530dfd) (w 0x1c5c02c86730533 0x5bc126825f04b6 0x20dc199804900fe 0x1b94129838082df))) (q (q (w 0xcce0b780490972 0x1b9425b89ed0ef1 0x1fe03f8776869f 0xa641a7805904bd) (w 0x1c5c12d867300fe 0xccc3bb834f049a 0x1d6a02cc16f0092 0x5bc25880590f4a)) (q (w 0x74a024c41b0092 0x2c17e4059898e 0x12bc3d783c480ff 0x227c06e817f0b1e) (w 0x1104405416f8176 0xcce25b82d48533 0x86e4d7821b136d 0x13ac213867b0519)))) (q (q (q (w 0xe7a146c2730fee 0x4b433b434f88c2 0x6c44c143818d32 0xf060fb82e4873f) (w 0xe7e1cf83c5855a 0x10cc21783290aee 0x1e643508131130a 0x4a41b944658092)) (q (w 0xf0615983c086e7 0xae2235c2030381 0x11448142b9825a 0x123e02288be88df) (w 0xb9a253c7cb1271 0x1542262c28103f2 0x15b42f241e383c6 0x13ae0fa851e89a7))) (q (q (w 0x245a278c4270d31 0x22c2bd450b8176 0x1c03f45518122 0x15d620a800a80ff) (w 0x1f3a2bdc4150751 0xe022c5c0bb086a 0xc6c4444381884e 0x170e36481b08b47)) (q (w 0x272a2f2c27d124d 0x122a2fbc505138e 0x1b2445e461b8c36 0x15c62d485ab0ae2) (w 0x15e22d4c41b0ef1 0x27422d5c6c9117a 0x18e607e82670a62 0x19ee12c89f11159))))) (q (q (q (q (w 0x1bd2341c2a113e1 0x7fc01746ad84b2 0x2314007802e8d9f 0x1bfc36783a8805f) (w 0xb6c20a8423005e 0x14c4373402f8cf6 0x1c2a31cc6390d9f 0x1bfc36b87270fc6)) (q (w 0xbc33d86390e06 0x14c4379402f93ca 0x2374127802f0c62 0x684216855e805f) (w 0x1a14096808f0b4a 0x2ec36d8537084e 0x198c36d831b0542 0xbc37286e90dc2))) (q (q (w 0x12dc16a88308543 0xbc15089e504ce 0x1bec19986d68543 0xbc15087030cca) (w 0x79e0f386da8543 0x108c4dc81a11165 0x46412588f08c63 0x244c160855f12d6)) (q (w 0x14dc2a683cb0c62 0x244c35441198846 0xbc08c8669001e 0x1c5a08cc2a103ce) (w 0x18c639681e78496 0x18e6398824b0e35 0x1a0c15086310232 0x92c3894119918a)))) (q (q (q (w 0x27ec15081190e52 0xb6c2bf41198542 0x1812150c119005e 0xa9c422842d051a) (w 0x48c3a7896b0a0a 0x46416d8049001e 0x278a007c2a1005e 0x1b94339804f08c6)) (q (w 0x464017800f0eee 0xc1c2f68344801f 0x59426c85e71386 0x48e02784b70636) (w 0xe6c09181d5127d 0x1e2c21a8843058e 0x4dc02785310e8e 0x12418d84b71062))) (q (q (w 0x3c46286cf04ce 0x3e40e802f0232 0x48e21181ff0af5 0x12409188650e15) (w 0x1b5c48986a5026e 0x1bfc39386650df6 0xbc08c800f0e06 0x954331400f8836)) (q (w 0x6543f18820805f 0xbc12a817b0ce6 0x466007831b043a 0x26f2091c0e90de1) (w 0x92436c428d8176 0x1b94091828d0543 0x1c8a2bdc17b0636 0xb4c074857f8492)))))) (q (q (q (q (q (w 0x2192318c31b096e 0x18c433dc1370636 0x1c5a318c00f0092 0x12dc16986310492) (w 0x5ec08c857b0636 0x1aec3c94119801e 0x95433b80bb01f6 0x15ee1cc894081f7)) (q (w 0x5ec07d82490e35 0x3ee08c800f0ef2 0x2012074c54d01d1 0x220c25241198556) (w 0x19bc0bd80e90ece 0x1d7c007875b04aa 0x372007c41b01f6 0xc6419e40fb902a))) (q (q (w 0x12e423a88430c16 0xcf430544a5886a 0xf040d882e2867b 0x24440fb857a8c63) (w 0x69c0b1832908ea 0x177c3e585af0c22 0x4c425c85d70bb6 0x15dc26d863083ef)) (q (w 0xe641cd833d1222 0x13140988435094a 0x15e41a180bc867b 0xd0e09884350c62) (w 0x1ebc3e5816906fd 0x10d42eb85df03ee 0x5a619e804f0262 0x1974410813112bd)))) (q (q (q (w 0x7de21a821d0092 0x7dc027813701f5 0x1c740b4868881f7 0x4dc05880bb0e32) (w 0x182a0b4c02b009e 0x20840988471104a 0x125407d81690cba 0x12401b8249043a)) (q (w 0x1b6207dc435097e 0xd0a0b4c02f0b16 0x163c06e802d08de 0xcec05d828d0bae) (w 0x19bc38981310562 0x5a407d87610d22 0xdc124802b084e 0x3c25f804911ba))) (q (q (w 0x5bc280825e805b 0x1c5c027812b0562 0x13ec37286730d2a 0xdc1248427005a) (w 0x3c25f804911ba 0x4ac153816e805b 0x1c5c27f894d009e 0x1b9411f86730d2a)) (q (w 0x12401b824909f6 0x185423240fb897e 0x3742cb85990bbe 0x1c8c02781370176) (w 0x3a40ca81230ece 0x924015802d01f6 0x12fc46e8037084e 0x1b62016c00f0092))))) (q (q (q (q (w 0xda074c6f10562 0x1240bd84bf11ba 0x3a016c00f005a 0x1cca007c02d10ea) (w 0x140447940fb8496 0x1ae406786608247 0x1f820b4c42d0876 0x3ea0b4c16909ae)) (q (w 0xda07dc169026e 0x7c416b40378092 0x5ee298876a82d3 0x14ac0cac49f0c31) (w 0x2c19b41f187be 0xc06941f7870a 0xca40278952847f 0x4406c425f825a))) (q (q (w 0xc842c0401181ba 0x15ac26f428d831a 0xb5e09b81f90506 0xc8624084bd0951) (w 0xa1e32b803d050d 0x3d6204841d01e9 0xcf617d82fd07bd 0x12421a1c27d10b5)) (q (w 0x9fc42d437f897a 0x127e21e879e8813 0x12960478871139d 0xea226fc1c70dc5) (w 0x16da27dc45b08aa 0x14c42f5457b898e 0x16de15885528b17 0x148c282833707cd)))) (q (q (q (w 0xcda318c55f0ac2 0x25ec26d4683870a 0x1b3e18c83d28d73 0x236a383c44b11c5) (w 0x4cc498414b8296 0x1cce1f883de8e23 0xf2239ec27f01d5 0x112c399474787da)) (q (w 0x1e5e12d80368f0f 0x1ae228814500d5 0xb923cfc4490911 0x9e414189550cda) (w 0x3742cb85df1306 0x1ce4391804f0176 0x94412487670de2 0xf22172c7a504a6))) (q (q (w 0xc541e447ab813e 0x4e446a431580fa 0x1f0625f851c8f67 0x1e723e2c2550e15) (w 0x94c38547cf8a5a 0xc6c169857e8fc7 0x1d9c1f68775096e 0x15da169c6f107f2)) (q (w 0x260c12f88ed0866 0x1e74142856b134e 0x16642ef861508ca 0x1c8c05d80dd0b2e) (w 0x1e6412882490e72 0x1e0407c804f0eaa 0x1d9c1f6877507ee 0x97e33f86f107f2)))))))) (q (q (q (q (q (q (q (w 0x11962198319058d 0x185423283290aed 0x15ac172859911da 0x109c05d879d01ba) (w 0x94412487390e46 0xfe43b387550f32 0xfb43ba83f70f02 0x13c12f86a1097e)) (q (w 0x1e4c37883f90ece 0x1ce212fc67f05a6 0x1e0412f813704a2 0x48a12fc67f07ee) (w 0x20cc29a42d3865a 0x71c1da81730792 0x2232172c6f10eea 0xb543b3457f9366))) (q (q (w 0x12c414d88370f26 0x1c8c37882d58a6a 0xb9611482e50492 0x6d40e681d902b5) (w 0x1fe619987668f33 0x1f1412f82e50cfd 0x1dd2172c7e30e16 0xce418a83b505aa)) (q (w 0x92411487230fbe 0x1c8a16ac1d30de2 0xb543c048018666 0x19fc3f1825f05ca) (w 0x1e7212fc70b0f8a 0xb9620d82d58a5e 0xb520eac12b03a9 0x92c39c47c5884e)))) (q (q (q (w 0x1f163e286a08fc7 0x5743f181d583aa 0x20dc3b386f1009e 0xa6c3c947e38cfe) (w 0x1bc43b38333100f 0x131c01348098cfe 0x1dd41da8535062a 0x20dc3f187231012)) (q (w 0x13c0ea4027843a 0x57439c867f0ece 0x14620eac6f107f2 0x7640e687991366) (w 0x73620b84250a66 0x23c09682890375 0x5e43ce81cd0d42 0x1e0410e815d005a))) (q (q (w 0x13c1f6877505ca 0x1bc433f83f90ece 0x1afc1998a06805b 0x11dc49e8793073a) (w 0xa243ce8049006e 0x203430a821f04e6 0x4b406f85910b32 0x19fc027821d011e)) (q (w 0xccc125872282f3 0x105c212857f0f26 0x57401681790d42 0xfb43ba82e50f02) (w 0x1bc433f83f90ece 0x131c42e402d83aa 0x9e016802682f3 0x5f4016c3fb0b3d))))) (q (q (q (q (w 0x15f43d9417d843a 0x196c13e81cd873a 0x47409d81430d42 0x1242b5879c8277) (w 0x2b412288068287 0x23743ef813b01ca 0x50c12787230de2 0xfec1e483b50eea)) (q (w 0x1a8209dc739013e 0x1e742eb84270bca 0x1d04347852f0f6a 0x1dd40a1813b0d7e) (w 0x7401483c9076a 0x93c391817d013e 0x7612c873907f6 0xb5400e841b0f01))) (q (q (w 0x9e12d801d804e 0x231a014c03705a9 0xb5209dc4330732 0x5f627a851909c6) (w 0x10c0c6890f01b9 0x11dc461860a831b 0x5f416e829f067e 0x2ec18d85310f16)) (q (w 0x62c156885282fb 0xa43c941d58176 0x1d9c0d6877502fa 0x74c3d2886b0f02) (w 0x19fc10e886309a2 0x5f612b87388053 0x4ac0be4289826e 0xa243c0841d0d42)))) (q (q (q (w 0x1c8c28587748513 0x165c0d7824d10d6 0x1ce413e821f0b8e 0xa240ae808f04ae) (w 0x10743c0429f8cfe 0x6bc43587750286 0xa414f86a102fa 0x1d1a014c67f0512)) (q (w 0x9c014417d876a 0x7da00ec25f003a 0x9e23f84110832 0xa61c383930a2d) (w 0x1a0d7c04f12e9 0x229a12fc425082e 0xee43204289865a 0xb561b48306853f))) (q (q (w 0x4be142812f05cd 0x97416ec4d110d5 0xc1e221850885cb 0xc82196c48106fd) (w 0xf520c8c4810322 0x110437781870b06 0x23aa190c31b017e 0x157c2ad82410942)) (q (w 0x9042b0433f8896 0xb3c3c3840306ff 0x130c19f852301de 0xeaa19fc44b07e2) (w 0x132c03a43ab89da 0x24c193800680eb 0xe1c1b683a88127 0xffc2cf43d5880a)))))) (q (q (q (q (q (w 0x128629687008883 0x106c38444418882 0x20dc00744418882 0xdc1fd82f28987) (w 0x13b6263886a8997 0x1054422845b0751 0x272c3d087f70a26 0x93c3e48427036e)) (q (w 0x972289c70910d6 0x144c172451789a2 0x14ac0ca83e285cb 0xb920cac23d0482) (w 0x21ac29b81950342 0x13b41da83ed0e12 0x25ac22a887c832b 0x65638481950eae))) (q (q (w 0x118423881ab0d49 0x1a1c0968949085a 0xdc3938427110a 0xfe41fd86ff0cca) (w 0x65437e804907ee 0x182c49e41ab8e12 0x1344007423d906a 0x1c240d585350fa6)) (q (w 0x23920cac1950dfa 0x25ac49684c70bee 0x1c2429b8427110a 0xdbc27d4195832a) (w 0xb9606286a48357 0x95c33288830de9 0x1fb2230c19b0fea 0x199434384fb825a)))) (q (q (q (w 0xc6c2cf83fb084e 0x65438584350092 0xafc19c8709001e 0x144c26587028a27) (w 0x1c2415f8339001e 0x1bcc23087028997 0x1c24265824d0f2e 0x1982230c1950e16)) (q (w 0xb96216843b05ca 0xb7623082dd0df9 0x132e1ce889313a9 0xcdc16c80030155) (w 0xfb41f1890d077a 0x55c0104513876a 0x2634177801b019e 0xe44324817d0de6))) (q (q (w 0xcdc1ce8301030e 0x1a0c49b8345093a 0x13c23483170076 0x204438185350962) (w 0x22ec2ca85f10b1e 0x167c20a8513015a 0x4b419c80d50536 0x1b5c1f682bf0d0e)) (q (w 0x1c2423086fd05ba 0x11c42b486f48043 0x1400180d30496 0x25fa0abc1950e16) (w 0x117444242ef85de 0xf7c21682ef02ae 0x22ec2cc86150042 0x167c20a8513015a))))) (q (q (q (q (w 0x4b41f683b50536 0xafc19c870901aa 0xb7436b84610dfa 0x1d044c340218d0e) (w 0x15a406280c90d4a 0x1a1c12c86f50262 0x1bf4010866505ca 0x55e0ca870b08c2)) (q (w 0xed40ab890d1109 0x1c24010866507ea 0x1bf2010c4610dfa 0x109c010415787da) (w 0x8638489ff0e12 0x11fa0cac4d103a5 0x11243cf87330d06 0x107c1d442bf87e2))) (q (q (w 0x14d4263870085bb 0x1e1a172c0210a5a 0xbbe29180ef0806 0x11fa20fc44b07e2) (w 0xfc417242ed85da 0xb2444d86a48893 0xccc4c64461854e 0x134426786d70df6)) (q (w 0x1bf438184410cca 0xccc42b45138892 0x144c12b86d7131a 0x110433284490dfa) (w 0x239c0f444418e06 0x15f614582f08a27 0xff4227844505b9 0x148423e87c085bb)))) (q (q (q (w 0x120c27f80610536 0xb7437d83330e06 0x1b5c4c686fd02a6 0x54e12c866504ae) (w 0x103403083d50f81 0x21e216ec6ff09fe 0x2ec1d88649121e 0x83c283857c8763)) (q (w 0x21e423086490aba 0x161c303858f0baa 0x1bfc05d87e7079e 0x54c16e8703030e) (w 0x964332898d0dfa 0x102a1eac2570dae 0x14741d485070756 0x14fc29e820700ae))) (q (q (w 0x5442c7891480af 0xec402b83d50b0e 0xccc0c386fb099e 0x54c37f82dd0e06) (w 0x263436b86650176 0x15e37e825704b2 0x6aa0a8c45f09ed 0x13fc2068061097e)) (q (w 0x22ea030c4490dfe 0xfcc0a9c6fb121e 0x18438180b3030e 0x1bfc0a886a5024e) (w 0x15e4c680570892 0x15e02b82570dad 0xb6c02b88ad0cc9 0x2b405987e480af))))))) (q (q (q (q (q (q (w 0xf2c2a6883702a6 0x199402b8687025a 0x61c22486ff04b2 0x18438182570dae) (w 0x144a030c3ed131a 0x1c0c27f816f054e 0x14cc36b804f0666 0x18437e8257131a)) (q (w 0xfdc37f812d0fb2 0x1ab433280570d0e 0x128202bc2e505b6 0x140c3764061898e) (w 0x15520a8c28b052e 0x140c44641538df2 0xa9c178828b02a2 0x1924343820f02a6))) (q (q (w 0x22ec43c811d025a 0xccc381833b0b1e 0x10d44c685330176 0xfb41fd86fd0cca) (w 0x15c38585650a86 0x95c36b82e50042 0x26aa02bc2e50fb2 0xf44304151886a)) (q (w 0x110201ec4a90956 0x15e02b86ff10ea 0x6ae10087351361 0x21da040c0810a55) (w 0x81e188820189ca 0xa560388295066d 0x166a0fbc1f707c9 0x1eaa14bc0470086)))) (q (q (q (w 0xcd216ec313076a 0x11ca143c657050e 0x1efc3d642f18876 0x1a9416886f2866b) (w 0xcd21d5c0b50176 0x142219ac389070a 0xf7a1d8c3f5018a 0x21da1eac3ed076a)) (q (w 0xce43ec43e589ce 0x11061c283d48817 0x110e1af84431321 0x1126282845b1089) (w 0x1552169c4bb05a5 0x10ec04141e383c6 0xb0e0fd82c28107 0x820edc1db09e5))) (q (q (w 0x1ec17d44618942 0xbee1ea832f0cc2 0x11ce377825b0cf9 0x73e13181cf1411) (w 0x98e338808f0d25 0x20ba23ec56901ed 0xeec42a43bf877e 0x128609286808777)) (q (w 0x1dca255c3110919 0x14bc3b244f38a5e 0x25404f835c89ef 0x104420c85be812b) (w 0x4be0fd812e813f 0x166a1f2c30d07c9 0x642237c46f0d3a 0x63c11b4191897a))))) (q (q (q (q (w 0x114c41c418f846a 0x50e2b481428a57 0x48a1d8c4570761 0xfe403a41238976) (w 0xcd622d833480eb 0x168a2bec04910cd 0xe1c220457f896e 0x160e26b89508883)) (q (w 0x6ba09dc3190275 0x159417841af896e 0x15be0fd856e85e3 0xd2265c1350995) (w 0x2dc0c64035921a 0x73609c81cc831b 0x78a100c30b0401 0x78e3158357087a))) (q (q (w 0x159c1b2863b01ed 0x4dc05d85b48617 0x304063863c86cb 0x2c19881228b0f) (w 0x1222091c48102f2 0x25842db43318896 0x236a2cdc12b0562 0xb541a245a386da)) (q (w 0x95401042d5868e 0x3d40028054868b 0x1ac04a811701ca 0x30c1c583a51346) (w 0x1044134847906da 0x15612d83ff028a 0xdb420883a30185 0x256267840080d7)))) (q (q (q (w 0x87411685170801 0x23ba07ac2db01aa 0x1984070811780d6 0x1e22134c67d0896) (w 0xbb20b3c1670dbe 0x100c0618561066a 0x74c20c84110126 0x3d439b83d5065e)) (q (w 0xa9207ac44b07e2 0x11fc115810f036e 0xc5419a85250a7e 0x101c061855b0ac2) (w 0x107420c84110806 0xf54330832f0606 0x94422583f1076a 0x6de11684010042))) (q (q (w 0x100a152c44b07a9 0x112c2ad8401065e 0xbb61f887d3054a 0x1c8413480f5036d) (w 0x25419b833f01eb 0xa9417680ef0802 0x3be22583f106b2 0x14f420f80930e65)) (q (w 0x9042af85610a46 0x198407a844b0802 0x2482049c0ef0896 0x1fc435e40ef830e) (w 0x6de0ca86ee81eb 0x1a7c0aa88470945 0x10b43e386bc82ab 0xa9614d879084d3)))))) (q (q (q (q (q (w 0xbb615881b712ee 0x1144181c4190185 0x9a61348315888e 0x45a19ac3330549) (w 0x1e4419086bd028a 0x66c176878905e6 0x45e1588269036e 0x6dc08b83350cf9)) (q (w 0xdf4143411787ee 0x204c20e805484d3 0x1114181405587fe 0x384143c8ef089e) (w 0x1ac14342ed80d6 0xa1c0a78154850f 0x1c8412c86bd0e6e 0xd140db824f00aa))) (q (q (w 0x15617680930ee6 0x514035831511dd 0x1af446c872080d7 0x1543ce8773049e) (w 0x384486405580d6 0x10640618289057e 0xffc1da80950822 0x2cc07a405580aa)) (q (w 0x1ae02a867d015a 0x237c04a84430185 0x3d61fb829b0832 0x30c42f83930e3d) (w 0x133c1d783fd0822 0x3d43b981170eca 0xccc3b240f58832 0x1dcc14d87d30f22)))) (q (q (q (w 0x3d4049c79d0126 0xfdc02a867d036e 0xc5c23d83d481eb 0x8e42e8861d093a) (w 0x12c414d8791030e 0x1dcc1da806b10d6 0x3d41fb82b1022e 0x19f40db8093036e)) (q (w 0x1d92035c3f700aa 0x7da035c06b106e 0x1f5c226814b0b46 0x2b405983070d7a) (w 0x6ba049c73708d2 0x8dc2e885b102ce 0xfc412887090126 0x19f419c83330ee6))) (q (q (w 0x1254035873700aa 0x1c2202ac1b7030e 0x9440104093919a 0x217c3c480f58a62) (w 0x1543b2806b0e6e 0x8202ac3f7054a 0x15439085310492 0x134c16a40558f12)) (q (w 0xfdc2cf805480d7 0x45e09386bc80ab 0x163c2cc8615094d 0x52e290883e828b) (w 0x144a0a7c1fb12b9 0x11642af415589fe 0xedc48541678a7a 0x70406182190a82))))) (q (q (q (q (w 0xf9424081931196 0x1543bf41938402 0x7de02787a2836f 0x3aa100c43504d9) (w 0x1204230421984f2 0xa1e104846a84db 0x186010806103a5 0x261a144c00501a5)) (q (w 0xa9615a81290876 0xafe1da82fb12fd 0x13ec058846f1329 0x1a7406f88bb00ee) (w 0x842b586f70e0a 0x1bd403086ff026e 0xb5a03bc04f00ae 0x241c1b9416182c2))) (q (q (w 0xac408242d7886e 0xc0e1fd82e485db 0x12fc0f484f50fc1 0x1bf4241870b086a) (w 0x199409b80210ad6 0x15c37a80610dfe 0xc1c1f682e4860f 0xe6418c8842860f)) (q (w 0xc0c1368306862b 0xc1e21787ec84db 0x842b580b505ad 0x15c37a80610dfe) (w 0x1b5c45488ba8633 0x18437f8137049a 0x231a190c0570dea 0x124c21681ad111e)))) (q (q (q (w 0xea42d084e511ee 0x15ac4d781670622 0x1bd401080610dfe 0xc420d6c4c700ae) (w 0xb8c2828745082e 0x139c2d085d70a32 0xb343e6896f040a 0x1bcc12e81ad054e)) (q (w 0x4dc010856b0642 0x15c37a80610dfe 0x199418c86a5098e 0x5fc2b9848a835b) (w 0x5742ae864f09ea 0x12dc24985210a4e 0x1b5c2728179009e 0x59c12683110752))) (q (q (w 0x2ec1d586f3135e 0xc6435281ad015a 0x15fa0d6c665098e 0x17b403b80df002a) (w 0x18437f81370b1e 0x270c02780570dea 0x13c25b88430736 0x4dc010856b0dae)) (q (w 0x10d402b86f50cca 0x1bcc12680610dfe 0x1c9c0d6870b1106 0x1bfc18186650df6) (w 0x1c0c02b86f500c2 0xb940ab846104da 0x158a00ac2e50816 0xe6423a402193b2))))))))) (q (q (q (q (q (q (q (q (w 0x14e04d805280af 0x127427a817f0041 0x4418f40218932 0xe44174406187a6) (w 0x26e2a0827080ef 0x126a0abc41b0ee5 0x20fa0d6c2b1030e 0x1e22102c4810976)) (q (w 0x14c400a426d8a5e 0xb3612a801484e3 0x12437742e58a62 0xb14273815a85d3) (w 0x6420adc2eb057a 0xe244d2419189fe 0x105421185190a3e 0x3c26381ab09c6))) (q (q (w 0xb144358758858b 0xbae263881c858b 0x2072181c86b0dc5 0xc663ad83f70b3e) (w 0xb12190c59f0eed 0x95c297876505d6 0x14bc46642c5906e 0xcd6128801485d7)) (q (w 0x115428442c5858a 0xcfe2978014866f 0x1c821a2c2550cf9 0xfdc38b4347867e) (w 0xf428e437385e6 0xd1e4f68346807b 0x1f821bec3ed05e5 0x4dc2418723086a)))) (q (q (q (w 0xbcc38683fb0cce 0x12041b981e909ea 0x9441be8715097a 0x944386437d868e) (w 0xdcc1a3837d0ad6 0x233a1a3c9ed0e42 0xfb445a43738aca 0x12041b98737006e)) (q (w 0xd1c125824f0492 0x120c3ce437385e6 0xdcc2b5856913da 0xf042de43738902) (w 0x177c0f1860f06c2 0x5141cd880d0f96 0xc942c8858f0b2e 0x10d4027813701be))) (q (q (w 0xf0413a8880828b 0x22c2bc822303c7 0x10d418e81450122 0x1e543a883ed0ee6) (w 0x64c3b24145826e 0x1bbc127867d028a 0x5424a824d05e6 0x12f40f484f50492)) (q (w 0x51624084830f3a 0x320c9c249067d 0x64c0a241e9877e 0x5161b9834713da) (w 0x27b4111c52f0e6d 0x92c0a28249002a 0x14bc0db4145868e 0x92400a89ed05e7))))) (q (q (q (q (w 0x16f20a2c145068e 0x71c00a43258506 0xd861a18690868f 0x1d9435e81271175) (w 0xdf6124801486e7 0xe2e24184ff11cd 0x1c621d2c03702f5 0xeae0a283a98a5a)) (q (w 0x3c1fd8253006d 0x1c8414d83f9028a 0xfb438a43ab8756 0xe921d5c29b0756) (w 0x93c1248015028a 0x80c37643a58756 0x5140494203836a 0xeac26a8249074a))) (q (q (w 0xeac12480150a5e 0x51629686e68127 0x521d2c52d0e5d 0x14417e43ab84a6) (w 0xf3a028c0e500a6 0x22343764053885e 0x39625f81b50a06 0x1f3a0dac3c30535)) (q (w 0xebe3c5819b001e 0x1e2c378825304e1 0xebc00e81b5065a 0x130425f886b0eea) (w 0x7600e81b5065a 0xc20dac0bb139d 0x97c4bf40318d9e 0x130413488cc84bf)))) (q (q (q (w 0x15f400e83cb0a5e 0xb9a138c0d5043a 0x18dc2ef85450392 0x72614185910b2e) (w 0xeaa10cc2a90431 0x94c19f427184e2 0xa0c26684728507 0xa0e12d82530336)) (q (w 0x19ca196c251067d 0xdb447743af90ea 0xebe45083ae877f 0xda1e7c0c51251) (w 0xcb433e403784a2 0xde4508669006e 0x19c21e9c0ad1219 0x228425f803710d6))) (q (q (w 0x173c0bf827a806f 0x19421a863f0c02 0x1204241801d0562 0x24c338852d0cea) (w 0x19601b83af0ad6 0x19413dc52f0599 0xf960aa801c80cb 0x1e9a1fec09d0d09)) (q (w 0x70410a887f040e 0xb4c00a883f0a06 0x19d42978481111a 0x12fc03283af04f6) (w 0x1eec33e40658a5a 0x97425e848100ca 0xb6c1418093045a 0x14ec2874207806e)))))) (q (q (q (q (q (w 0xebc44682070a72 0x24c116825d128a 0x19f401b82db0506 0xde24084bd00ca) (w 0xdc277837110ed 0x228433a80650cfa 0x81e2138692806f 0xa6a1d7c2e5006d)) (q (w 0xdc242800f12ae 0xebc032867d0506 0x2ec0cf40378982 0x67e142859a80cb) (w 0x1bba141c52d0eed 0x8043b243af8f1e 0xcec2c788bb0e52 0xc4409143ff8176))) (q (q (w 0x67c39541238a02 0x112c15f419f8d26 0xebe1d786da880f 0x102e39582850d25) (w 0x1ea220fc4df0ed1 0x1bba222c12b050a 0x1b9a223c6e70a5a 0x23f2230c777038e)) (q (w 0x175430082391312 0xac42db86430c7e 0x11ae04980370176 0xa9c158838b0039) (w 0xeb40c244738126 0x4cc35986550a56 0x14840b788e9024a 0x120c27f84bf08e6)))) (q (q (q (w 0x1b942b3804f003a 0x540248253036e 0xfb43b483f90eb6 0x24c14d83f70e5a) (w 0x44c1a44185806e 0x1a5435980a7051e 0x23a408e812b024a 0x1484293816f0406)) (q (w 0x64424184ff0716 0x13c25f80150a9a 0x15bc32a83f90eb6 0x2ec0c286e508e6) (w 0x24c39683ed0ed2 0x44e14d83f7006e 0x3b44b882871295 0x8ac1a484250046))) (q (q (w 0x120420b8203051e 0x90a011c0a70a4e 0xf44ce84a9074e 0x47409586950046) (w 0x13c25f822d02de 0x195400a83f90eb6 0x2ec37284730ade 0x44c00e87d10d66)) (q (w 0x1cb40c283ed0ed2 0xa6c1fb8093006e 0x13d423582828047 0x1cb4089801d0046) (w 0x150c0c283ed0ed2 0x8e1d5829b07ee 0x6dc1298967001d 0x1da41fc80150046))))) (q (q (q (q (w 0x94414d83f707da 0x8041f24023802a 0x163c45d86db0dde 0xdc05d83350046) (w 0xcec00e403d8126 0x14cc01e80ed82aa 0xa6c01b8093084e 0x105c091403d8046)) (q (w 0x1cbc240888d03de 0x24c11684bf0a5a 0xce41e584270e6e 0xdc011803d026e) (w 0x26a01ec3ab066a 0x7041db821511a6 0x7bc2818123051e 0x137c2408205111a))) (q (q (w 0xdc049822d07da 0x12fc011829b002a 0xf61d5803d0672 0x26e05d87b91175) (w 0x42e988510179 0x163c02380d9105a 0x2ec41a816f063a 0x8c2000c22d0056)) (q (w 0x2cc37781f50ad6 0x1a8c0bf842906de 0x116c22f89430b7e 0x420f83d708aa) (w 0xa6c00a86db026e 0xf415380f908d2 0x24c19a80370756 0x13fc2a68191097e)))) (q (q (q (w 0x6011840d085a 0x20a4326870f06dd 0x4dc09381350d52 0x13fc00081c70136) (w 0x542a6840d0322 0xdc01e82a70046 0x625f8093066a 0x5e2023c56502a1)) (q (w 0x21fc48e80bd86e2 0x22341698169042a 0x11c0e3872b0902 0x4dc36d86cb0e6e) (w 0xdc1538023002a 0x3e600e8093045a 0xedc05e81e900fd 0x5410a84811216))) (q (q (w 0x118203fc03d04d6 0x5a403f80bd8a5a 0xdc23480150a02 0xf41d58093045a) (w 0x1fe0008023066a 0x5403f888d0179 0x8c1d5803708d2 0xa6c1f6877280ff)) (q (w 0x1bba03fc42700fe 0x20d4213858f1176 0x3e403f80bb008e 0xa9c1d58001003a) (w 0x8c01b8093007a 0x20d40494001866a 0xa9c076403d806e 0x22ec2c784bf007a))))))) (q (q (q (q (q (q (w 0x8c19a8001113a 0x1fe04980370176 0xcd436d84730079 0x3740448296807b) (w 0x17e401e858f036a 0x8c44e822d0056 0x1b6c04980370176 0x434286eb066a)) (q (w 0x2f62b582e8807b 0x2240218571031d 0x17542cc81b501ba 0x23b401e83290c2a) (w 0x1b6c34280bd0276 0xac24a80bb00fe 0x444e8093045a 0xf60118037066a))) (q (q (w 0x743b98569033d 0x223427a826913da 0x24c01e84df0e56 0xce40118015006e) (w 0xa6c1f68001066a 0x27b400740018756 0x74134881a807b 0x1d6401e83ff0eca)) (q (w 0x24c1fc83ed0dc2 0xeac01b8023026e 0xa6c00082c50fb6 0x1d9402487588003) (w 0x1d62011c3f907da 0x11c201ec3f907da 0xfe43b24043860a 0x8742be817a80ff)))) (q (q (q (w 0x27b4000803701aa 0x165c06d40bd87da 0x2f414d40db8ba6 0x3b62978000817b) (w 0x1dca07cc2c50e51 0x3b626a80bd01da 0xb2437781170135 0x554138825d054e)) (q (w 0x87406a822d0a9a 0x6dc07680930002 0x12fc2608765006e 0x1edc1aa409b817a) (w 0x30a089c6bd06e6 0xd9c25784170a02 0x6e40bf8031062e 0xac3d789b500a6))) (q (q (w 0x10d43ca80bb045a 0x16c4a580c28063 0x25e420b82bd084a 0x196410780e50516) (w 0x4fc018858f10f2 0x244047869f0226 0x1cdc12b86ef032e 0x12fc04d801d0d76)) (q (w 0x2f400081b70eca 0xdc07680bb0982 0x6000852f0126 0xfc42af82ef0ac1) (w 0x159c39e401d8896 0x14bc40140318562 0x10ec2b48470806f 0x14dc1f9810680a7))))) (q (q (q (q (w 0xefc1c285be80b7 0x3841ee841308fe 0x4a4029409387b2 0x174c30880930dca) (w 0x1b6435182af046a 0x198c3ea824f018a 0x14d402d86f1015a 0x14e1ee803b07b2)) (q (w 0x7cc323810f0031 0x16342a5851502b2 0x131c0f882150442 0x6629a84cf0dc2) (w 0x24e32388910525 0x24c14385470a35 0x1dc20180190a76 0xc5c26786e10d06))) (q (q (w 0x14c25883db0002 0x14d402d86f10ad2 0x18542fa83dd07b2 0x6601d80cb0bc6) (w 0xee323889112e5 0x27ba02dc52f0ddd 0x6ac28f85190712 0x3d437384c709c6)) (q (w 0x662049c32d0dde 0x9c1ea409b8072 0x2112013c3f10002 0x2f622d87ad071e) (w 0x21c40182b90cc5 0x39629183c88187 0x3b623f844f013d 0x27e07683a3013d)))) (q (q (q (w 0x25a076c327079d 0x131c0ed4097814a 0xa1c28e851b00de 0x262c36385e281eb) (w 0xd42083c3b500fa 0x221c18481070066 0xed41f589190b7e 0x2382019c3eb00e2)) (q (w 0xc400a80a7075e 0xaec04385430166 0x198a038c56705b6 0x1c60388107806e) (w 0x49409083fd0cc5 0x24c36d407180e2 0x1a3c371407180e2 0x2a42638837080e))) (q (q (w 0x1ed41fb853504ba 0x2cc09280d90b1e 0x21c11680370cc6 0x1c404986db0de2) (w 0x44e053801480e3 0x1b6c2a183af04fe 0x21c05988e0822f 0x1b94094856b055e)) (q (w 0x24c08b86db00e2 0x24342df4071820e 0x43c14440b3866e 0xcc4203801d0482) (w 0x1b7c41b809f0e0e 0x24c36d85670de2 0xed41e5830307e2 0x41e20d86ee813f)))))) (q (q (q (q (q (w 0x131c223409f813e 0x1b8c02481d30247 0x4d413d809e826b 0x9942ae409f820e) (w 0x11544c841078a0e 0x1bc422480010b7e 0x24c36d83f30ad2 0x124371809f0dca)) (q (w 0x15ac37741358846 0x1b9404986db026a 0x64c36c409f813e 0x117c3518071026b) (w 0xed441b899100fa 0x4ee1ac800107da 0x10b44c3824901d1 0x41ac809f1322))) (q (q (w 0x198c09b813b0de2 0x24c36d801504aa 0x203c14f85e281d3 0x3a41da8309090e) (w 0x10941d740e9802a 0x155432185e108fa 0x27c35182b50876 0x954331813b0de2)) (q (w 0x1b6c377805b002a 0xfb4074413b8126 0x3a6377805b0276 0x176c2c982b90541) (w 0x10cc455413b8dc6 0x16640e488050c2a 0x2ec15480c311da 0xb9c0ef82490db2)))) (q (q (q (w 0x1a144ee813b05c6 0x45c40180a70cc6 0x27c37586dd010e 0x5437180930db6) (w 0x22ac21286848187 0x2ec150413b813e 0x1ebc4248060827f 0x4ec30a860b0b32)) (q (w 0xd9c09f88ed0dd6 0x4dc00086e9002a 0x27c37180930db6 0x19b40e188f680c3) (w 0x1a141d780f3054e 0x15dc12486d9084a 0x18421688d10866 0x1b7409b813f11da))) (q (q (w 0x24c36d809f0dd6 0xd9c07480150dc6 0xf42030c015005e 0x1bac3428089063e) (w 0x437488ed06ce 0x1b8c04986db026e 0x44212809f01d2 0xb2c09b813f01b2)) (q (w 0x175c2ed87af0b26 0x24c36d801500c2 0x15a008c0e90dc6 0x14bc00840618866) (w 0xdc37740118dde 0xec407685be806f 0xad44ad40e987ea 0x16fc22b86a301ee))))) (q (q (q (q (w 0x27c330890d085a 0x3b61da80930db6 0x3dc15a843b12b5 0x1b64018801481ef) (w 0x1a8c06680cf1116 0x27c07680ad01ee 0x24c08b86db026e 0xcbc445833e819b)) (q (w 0x1f4c4c840ed88be 0x294215890508aa 0x403d80d10bc6 0x1a8c03886d908d2) (w 0x198c06686f101da 0x2cc37780370022 0x1bbc1da80cd0de2 0x1c601b86630022))) (q (q (w 0x40c23b836b0185 0x1b6c09b809f0a5e 0x16740498087022e 0x1a142cc86150b22) (w 0x1ee2978015014e 0x1ec06c80bb0269 0x1b6c09b80870dc6 0xfb4038407b8126)) (q (w 0x1bbc01b866300f6 0x1c60fa883c806f 0xfd41de80510069 0x191c33180c501d2) (w 0x4e409b86a30d0a 0x408e81290262 0x178a01ac0930db6 0xcac29e83370102)))) (q (q (q (w 0xc3c01986190b7e 0xce1da806d1232 0x1461af84550529 0x1ee1f6859f057d) (w 0xec07a853f0ab5 0xe3c0568441006a 0x1b9c259801f0722 0xed43d6807b0626)) (q (w 0x1442df810108b6 0xcc37086e90602 0x4401b83ed02fa 0x9ec33140338002) (w 0x1fd2019c6ef0066 0x185c05686d90062 0xfb404986db0cc2 0xdd41784031876a))) (q (q (w 0x1a8c2f186d9029a 0xe5406080c70192 0x251c486844108ba 0x1bbc01884050b7e) (w 0xfb4008803508d2 0xcc3788037076a 0x11742df40318dc2 0x12cc01d407b880a)) (q (w 0x7c01286c10dce 0x2b406585e30626 0x1ec330832f1322 0xc433182a50d46) (w 0x4374809f0dc2 0xd423480930db6 0xdc0be83010022 0x512018c0330de2)))))))) (q (q (q (q (q (q (w 0xdc377803100da 0x1bbc03a81448063 0x10142df8387071a 0x27c3f640338022) (w 0x437486e10636 0xd409b82ca806b 0x1b6c37780330a5e 0x10b401886e30126)) (q (w 0x1fd442686628067 0xd6351852f013e 0x4dc331805b0fe9 0x16fa01bc0930db6) (w 0x14bc3fa406d882e 0x156c0a587cc80eb 0x23442638505135e 0x27c29685b50dce))) (q (q (w 0x5409f807b8dc6 0x1b403a866300b6 0x1b8c01980350022 0x16e01b86ef0062) (w 0x1b64153834d0209 0x27c29e82490abe 0x16d2036c0930db6 0x1ec2df806d11a2)) (q (w 0x1b8c01a809f027e 0x1a142978015005e 0xcc01b805b075e 0x24c37780110062) (w 0xbe16881668023 0x712019c0bf0489 0x5201ac12b011e 0x8ac00a4037853a)))) (q (q (q (w 0x1b610e80aa80b7 0x5203ac0a30029 0x2a400a407b8132 0x26611480148103) (w 0x52051c2470029 0x5c400a40a78522 0x2ae0b980148153 0x5da059c21d04b9)) (q (w 0x1d4c00a40c1843a 0x3363be80148187 0x52068c6c50029 0x89c00a40d99116) (w 0x3b610e874c81d3 0x5207ac2130029 0x8742bd40f78d1a 0x28605080148207))) (q (q (w 0x5208bc83f0029 0x6400a4135868a 0x14c44c7876a802b 0x9cc10f815d0a92) (w 0x72c13081b28033 0x17c407f8233034a 0x16542ce87b50b62 0x13c06f85910b1e)) (q (w 0xc041868759096e 0x106c3b4812d0032 0x1dbc139873503ba 0x57c000876d030e) (w 0x98c298876b0d26 0xcd416d88b501aa 0x14d200cc2570dc6 0x1dac263813b8786))))) (q (q (q (q (w 0xb1209fc3350a62 0x26a43ba4145835e 0x131c0f288e48297 0x1dac00c813f029b) (w 0x98a00cc3350a62 0x203400c413f884e 0x620a8c5cd084e 0x16c40a24019884e)) (q (w 0x52a00cc0190b8a 0x1dd4298876b021a 0x5ac00c410d866a 0x8dc15b80af016e) (w 0x1dbc08681510466 0x22d40c383350e7e 0x1db412b86e305b6 0x6619a84f30002))) (q (q (w 0xc9206dc0db046d 0x61c3d4410d84f2 0x22604489e0828b 0x52e29e84550ab5) (w 0x2fe05f84370fd1 0x54620c84111239 0x1dca0aac27d01d5 0x56613f827d040e)) (q (w 0x6600c82590ce1 0x14620afc3b912fd 0x14d20b4c8b3039e 0x1dac0b5c4c712ae) (w 0x4620b7c0d50a62 0x15a408283c1098a 0x5bc16641198262 0x6600c872a82df)))) (q (q (q (w 0x10ac2ab84e30955 0x1c520b9c41502e3 0x5ca032c08d00ca 0x2ac2494173884e) (w 0x183407f417789ce 0x2ac02d40ff88e2 0x1bc422489ee80b7 0x5fe22e89ee8157)) (q (w 0x1c4037418587aa 0x7c00a803b0bc2 0x2040be8301004a 0x1b944ee84b10de2) (w 0x2f42f186d90166 0x26c20d84270a6a 0x31402980cb019e 0xf844c88683015a))) (q (q (w 0x61403b817f0912 0x404f88370dc2 0xfb41da80930db6 0xdf416680d2802b) (w 0x1a1448680050686 0x1b6c21382d912fe 0x5435183b50126 0xfb420a8535098e)) (q (w 0x3641a186848077 0xec04986db012e 0x1b9405580150d46 0x20a01dc8370836) (w 0x24340638663109e 0x10b404f846908ce 0x15341da803b0912 0x1b6c00a86a3056a)))))) (q (q (q (q (q (w 0x28041f684150126 0x100409180158156 0x5600a80310dca 0xfdc20d859f088d) (w 0x211428289ee8063 0xee01886e50022 0x191c15380690235 0x132c30280ad01ce)) (q (w 0x1b544f786a301fe 0xdf41a1808f04fa 0x198c37088830db2 0x1ba404f83fb07f2) (w 0x4c400886e30002 0x234437880930db6 0xc437280150076 0x14d4263800e8077))) (q (q (w 0x1b8c01d8053906e 0xc43728011002a 0xc4372801113ee 0x138c01489ee8063) (w 0x1b8c2618031098e 0xa62238015802a 0x5400880590dc9 0x422140118052)) (q (w 0x16002823e802b 0x175a014c22f1149 0x15e40f1403192d2 0x6c10b403b891e) (w 0x1be026814e8037 0x1c605780b70ad9 0x1de27184c70d99 0xd1a049c1950021)))) (q (q (q (w 0x106c3b484c702f6 0x3b204bc16f0ce2 0x26a403b814d0f32 0x25c139817b0002) (w 0x1140dd40778336 0x5bc09f40458122 0x6ec027803c8137 0x19c420d8769026e)) (q (w 0x1dc0b780970a6a 0x138c08540778136 0x14d403b815d12da 0x124a03bc0970336) (w 0x19c41a384e30276 0x1dc20d876902de 0x21640d7409b812e 0x15a43ba409f809e))) (q (q (w 0x5cc36481ff073e 0x1ac421384230d26 0x165c2ee837b115e 0x16b42d985b10f6a) (w 0x20dc3ac81af013e 0x1c540c3809b02ba 0x25c03b834706fa 0x43b6873f0ede)) (q (w 0x1da40b78671026e 0xeac00840778836 0x56404dc077012f 0x2ae2b482ec813f) (w 0xd2c35881ff0eea 0x170440687b50bb2 0x98c3498959043e 0x27c2138423082a))))) (q (q (w 0x106c3b4815d0136 0x1dc008824d0e2a 0x1fca04dc16f0ce2 0x26c0bd84d10276) (w 0x441d580770022 0x4203bc01900ee 0x3bc11d409b8152 0x4204fc0ad062e)) (w 0x96c00840a989a2 0x2de2118574815f 0xb9c15581f90b79 0x2f61e089c105c6))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,231),(2,819742003801809029),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,1139536063473451095),(8,1376296),(9,10920940888539839766533),(10,123709756727496),(12,14362001472),(13,972895730166472837),(14,9408888940014536818878),(16,7261734054629727131314445500604486),(17,119305669673032),(19,1013431976379089056),(20,103366957998183282588966951),(21,1491011),(22,1876121),(23,140202430881951),(24,11843386225899132690487),(25,3800421132487614603295),(26,792374717153412948367394447385),(27,103915459944500),(29,29233155025191528159365936206876821515287971119110),(30,14563328072),(33,38690312196112147450150944),(34,18135842833758628912242693),(35,38388006895679900456771609),(36,16979599447),(40,9408875425917187055816),(41,139102717804631),(42,16913277052),(43,106390194929471083222999072),(44,1876193),(45,8449455560357066211380),(46,7563957791726800871560),(47,56825896815999337094086789),(48,106390194929467234932301856),(49,1860034479222349855),(50,963870386418819095),(51,345764107516461582118808967110381446242440),(53,54500457445390403898905619738776354820),(54,5756068780064155664437),(55,2596405942860879737304711298285585),(56,14351864157159685283844),(58,86321663090740),(59,16980295766),(60,28412155085388391460806675),(61,10000425012),(62,118761350340756),(63,138553028739144),(64,10000310324),(65,12987084358469325938713),(66,140202632405182),(68,3468379716619109343251),(70,819741999438700567),(73,1843240),(74,15101255881),(75,426024),(76,11074183220),(77,125905154768936),(79,492745776422658473842954280998),(80,115461875507252),(81,12282175540),(83,139100906020916),(84,1908776),(85,96718751479049958212427805),(87,1253416),(89,864791195288797237),(91,16980230279),(94,8296297848208988024850515218472992),(95,255046177048793809618980880415),(96,774711505958502453),(97,139100905914420),(102,1148557007630098484),(104,1026939475719249972),(109,2029312998639262662664),(114,138003206406292),(116,81922609283100),(117,38688024583653881769361430),(120,1148557007093473463),(121,96718788228421268288020505),(122,77078356052838589326934068),(123,9408623198495705374772),(124,13422362688),(125,64986514889147874309578777),(126,139653278580789),(128,140202162643094),(129,8449626707038175264821),(130,96718788372538105765789725),(131,1148555359772344495),(132,428359293447726618612752400430),(134,15089999660526313381934),(137,10537312308),(138,711652309847171095),(139,1044961022799355956),(140,3568292112821534100119627774984186879459794973),(151,96718788498638893922623505),(154,138546787024920),(161,1143985230362370113),(162,314474552710671593135073992736),(165,140203706245335),(166,139103590449340),(168,123708884123712),(169,4722938491703528972310),(170,316932297389270080356960411670),(171,123709420437590),(173,76775349870732975155962015),(175,8412688185092163657860),(176,2535558721303479567159450054754309),(177,89464348029149190027550728),(179,140202430939295),(180,9408979019155319357629),(181,15368634392),(182,6004316231099598000573751083728900),(183,14362550358),(184,70126147155360428232114332),(185,9335097462319698526412),(186,316950431387244764237240991775),(187,1044961020786090036),(188,125909249663172),(190,14430011540),(192,140204511191199),(198,3800358072195683131399),(206,19647073881740212246355976),(208,140204712665279),(209,507587455961990950708201242668),(212,16980230172),(214,316951037510582242057031966761),(216,14905446628856040898589),(218,84628017399257081986621460),(219,16912449632),(222,108202661339699891323461673),(223,14093889002892302229583),(230,38689205224816944196427793),(232,139103590383803),(233,1900769),(234,31133049903833238445875225),(235,548888),(241,8194885800190729672730778962042912),(243,123158255108150),(245,17046683720),(246,1265581318641999894),(251,316941969976499676303992234004),(254,9408979000460064317536),(255,140204712779935),(256,38388006895679900658098201),(261,31133049917325893372657672),(264,1035941177416278183),(267,118761685811348),(268,38690238206452976041852950),(269,140201625485471),(273,138551350526005),(274,140201625657503),(286,38689205287865689376546841),(290,3800421132487614603286),(303,68916741657342890353074324),(307,126459138850869),(310,138553766740021),(311,3468379737512246435871),(314,14905446628856040955950),(323,12483698833),(326,3837386685925652897799),(332,38386604821521011883319304),(337,257515709381291294091886379016),(352,869299739899117598),(353,255046176052570540550318596104),(354,1581128),(355,28412966809682178847457288),(358,1253428),(359,9408852906269715611798),(362,812186592599971412728172576772),(363,38689205287870088094146582),(364,68916815471342982381764756),(366,1031443076353302661),(368,1012738319093439244299231444996),(370,1253477),(373,16913301557),(377,16912220213),(379,1540300898059345987),(380,108311694327940),(381,122060220309636),(382,116008275722372),(383,124804368744580),(387,4722803382067118260256),(389,38388006850631809420746777),(392,125908712800453),(394,2596405950115504678759645254516744),(396,109957605818421),(398,3468379739159299039239),(400,123159798644832),(401,2150098845719447346883892655210500),(404,12987084341975309688864),(408,9408852906269715611783),(409,3800421132487614603289),(410,1581108),(414,8191327264453851922564),(416,15100043317),(417,4685909879623765975069),(419,8412152194057900466201),(423,9408875428115404546150),(425,8486511133003174191143),(427,15053020595190753755202),(429,112709740839044),(430,113809252466820),(432,495223168507026963970325389343),(433,120406322233476),(434,38689205319404631334772761),(444,886471458323293278057397870624),(446,1499188),(447,1148548761762848919),(448,9335088412781057941537),(463,8194885800189954724826600075165725),(464,569519521424225367597751271558),(466,125357211492416),(468,125356540403766),(469,1384500),(472,120410952949913),(473,122406174390860263425384454),(477,1139534965237276850),(482,96718788228417419125006368),(483,15938563410262653149239),(486,188022797295683),(489,972895731106570263),(490,14899929286),(503,122060220588185),(505,1761481),(512,15571099863),(516,4686035998006323879967),(517,7896071240446439505981),(519,11437553330685716389913),(546,38388006751547118584045593),(548,140204712845519),(561,30527775260712291088408584),(562,240186664672854735527751106568),(567,8052809885368284702762095335383058),(580,999917878962176135),(591,12618144960200965808201),(592,5829873724570430832665),(594,255041944922882352690147565590),(598,139654956302364),(609,139103523110999),(620,15089828501747556081668),(621,14905541226988472623148),(622,316938946591989954306904424473),(624,1648386740299874350),(629,129757943038001),(630,1876183),(632,139103656787996),(635,138551887462453),(638,13208332683068834390054),(645,84628017354219986402648089),(646,139101643276316),(648,11437373174605322436639),(660,125354527137816),(679,38688836253903923871735833),(680,15089733919008555704326),(699,14942340130748496445506),(700,1823994134176776196),(703,99135717629532080812924953),(704,31435871731111196889497625),(705,4095636594410358423596),(706,9408843892472384053320),(707,8265109703064537825376),(708,127556771381320),(709,1026900988382969909),(715,3514649),(716,3547417),(717,316951037510406578031393218585),(719,1876184),(722,28412966809682178847457300),(724,139103656788064),(725,8215069157966257656968425051930630),(727,3449129),(728,3481897),(732,119688342114800850189107244),(733,139100435169308),(737,2150098845719558013830939430526982),(740,316944085707396009139298893832),(741,1337638912679927846),(746,3547447),(752,3547457),(756,549710667370013839713662861458),(757,1026900988382969956),(759,3449161),(760,3481929),(761,3514697),(765,900800198816596040),(766,864771401797632064),(767,1860056471602651206),(768,3449175),(769,125354794983452),(770,38689205319392536505581600),(772,1134987379439861884),(776,3514721),(777,1143994578694602878),(780,15436906723),(781,14130701413602044862537),(785,138551887700040),(787,963850593599782998),(788,2596403464562838815329111993745430),(790,1013431976446255264),(791,819735405523927094),(792,631418941461494533986939224198),(793,1035908187637710950),(794,684627416702812184),(796,126450682822710),(798,1008886589873487968),(808,900803498021822473),(816,14899929238),(821,38388006954235494054682697),(829,316951037252296291032150581273),(860,2576128492272046993798201755557932),(864,76170591709399203657646216),(865,13208364209366676987945),(872,1265559328744988697),(873,12618036865012607426579),(879,15369773271),(899,140202833797270),(904,10330469437794794242065),(922,139101174472878),(932,7379517371482253041727),(935,711652310518341665),(939,140204712902846),(945,2535563670948496279326200072478766),(952,1148539962448511135),(973,140202632143007),(976,140204712763580),(980,38388006751549868504039456),(983,3383639),(984,2810185),(986,3383607),(990,2629913),(991,140203706269907),(993,154487692648470),(994,139646432878620),(997,3383679),(998,140200551743647),(999,139654889193573),(1000,576530577130709023),(1001,1769673),(1002,4295295000),(1006,14563213336),(1013,1139538264443338948),(1014,4722803383716385701920),(1015,13208364209366677250121),(1020,628933990896997336276363714585),(1021,12102005439999112716358),(1022,2629943),(1023,176475777458214),(1024,628928550730809070446285496345),(1026,262470492037476332793191841836),(1030,3416373),(1032,3383655),(1035,69521204589670402100478086),(1037,125357748363336),(1038,125357747929141),(1039,83566508015640),(1040,3624304664),(1041,138548666081304),(1043,38690311993429820635922464),(1045,12618144956902162227225),(1048,125354526547992),(1051,201),(1053,139101106339868),(1056,316944085707396009139433111560),(1057,2596405950115504647231149126713352),(1058,140204713033950),(1064,3514711),(1077,1900759),(1079,89464347903039054343880729),(1081,316932297315451567319388700680),(1085,3210012722241076404244),(1089,38387195238940657437827097),(1098,38689205256323997297180680),(1099,1265545583842869270),(1100,316932297389292586809755336712),(1102,864776896871931929),(1103,18740379517029239962648584),(1105,8264843959344669401113),(1116,126459139039334),(1117,10330505466592283009046),(1120,1008928926440472734),(1122,125359358738485),(1124,7379409246058533036055),(1126,138553766936629),(1131,1148555359033999519),(1134,1900697),(1135,1013428677844263072),(1142,4722803382067117948950),(1144,9408843892471176093750),(1146,9297978754048064987190),(1147,140202632265900),(1148,9298194926832661831741),(1149,9298059818841827450941),(1151,15637200996),(1152,14093889002891899527230),(1154,138553499181212),(1158,972895731106570390),(1160,12987084358469326430240),(1161,31133418915280303409061913),(1165,314467903397401870129397424169),(1167,10330613566177009647636),(1169,12987084358469325946911),(1173,1720445434922934319),(1177,1720445434923409502),(1178,9408974489713611079710),(1191,15637200949),(1193,1589788262325731336),(1194,14905446628855839596585),(1195,14563328024),(1196,981902380337037398),(1201,38690312124036959078678560),(1202,1144037465621381278),(1205,140204712779966),(1207,227053312335894),(1208,1008926177124515936),(1212,869299194304913553),(1213,122408425186410819356295234),(1214,125357748953220),(1215,8412688190593211465860),(1216,139101106339892),(1224,1035949974515990728),(1231,140202833731774),(1232,1396172513494884393),(1236,140204712960188),(1238,1148548761964232863),(1239,140201625632927),(1247,38689205319392536371265568),(1249,1860043277261791305),(1250,2596329188160407874007276720431124),(1252,6715317434062517510165),(1257,28412966733120985450618902),(1260,1130507972356915350),(1261,3837386676580274069545),(1262,702645111263600673),(1265,139103254085660),(1268,16979329052),(1269,31133418946813199529615377),(1272,125357210992693),(1273,1589827299619561545),(1274,125357278019637),(1278,139098421690392),(1281,139100435513398)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733470 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x25c2063c0010ed9 0x48432f40d9884a 0x128432e40e78256 0x49433940e781ce) (w 0x1a02076c74f0d66 0x19ca077c1310252 0x195207fc9dd1146 0x19ca085c645026e)) (q (w 0x1faa08dc1330272 0xd1c00841218992 0xbfc09081028247 0x284304858b05f2) (w 0x5c2050c2fd05f2 0xfe41d5800f098e 0xd741b1842707ee 0x14a007c60906b6))) (q (q (w 0x3e304800f0756 0x1b2029c1030985 0x162a036c3c9084e 0xbfc00780530242) (w 0x48a007c60905f2 0xfb426384d100da 0x189c20d863d10d6 0xbf40508635001e)) (q (w 0xcf2007c2f90c12 0x95c008405388be 0x40e02480768143 0x2642085c11b0215) (w 0x254013411b8002 0x4862198314804f 0x42091c41b02e5 0x8340084133849a)))) (q (q (q (w 0x3060cd80c08023 0x1242059c19b0165 0x14bc007409b8136 0xbe417f809b0273) (w 0x2640be409b898e 0x12440ec809b0182 0x131c17c82ff091a 0x12440ec80c08133)) (q (w 0x264313409b891a 0x306296800e8133 0xbe4166809b0b15 0x17aa04dc0af05fe) (w 0x26e04d84c70182 0x17ea060c139012d 0x18d40608333106e 0x4ee00086330136))) (q (q (w 0x18bc09fc13906f9 0x26604c813b8276 0x74013810f01a5 0x1ea4309844b059e) (w 0x5f407482850256 0x61c17c800f076a 0xfc404a80010c66 0x18f419a85fd0802)) (q (w 0x30409f862f068e 0x189c04d86350132 0x17a007c1390276 0x43c3e68111006e) (w 0x43c6401d80ea 0x19dc12c8730804f 0x5c035405f8002 0x1b4c43781a70312))))) (q (q (q (q (w 0x13c18d86010b5e 0x19ba00bc5ef0afe 0x125c010406b9192 0x14408080d88043) (w 0x116c06c40758002 0x26605282fa812b 0x12144bf837f0009 0xed408d838f0642)) (q (w 0xc4c462409b87aa 0x85c04d80cb00a6 0x14404a84890132 0x14e03a83b50002) (w 0x25fc002801d135d 0x25c40898075090a 0x1441da8053084a 0x14c1be83210002))) (q (q (w 0x14d405980a8803b 0xc4be806c80a7 0x14d426383b50012 0x261da88168007) (w 0x1dda00dc01f0035 0x154a00fc2e5005a 0x41a036c2b309f2 0x13a43d080c306da)) (q (w 0xcc41d040758a6e 0xccc39040958896 0x1c00740998f22 0x1064003c00d0016) (w 0x361f488df0822 0x26e2088451000d 0x1a052c137103d 0x1a400340c182ce)))) (q (q (q (w 0x30e22a800680d3 0x1a065c01f0ce5 0x34e22480750296 0x5b201bc03700b5) (w 0x4c03880d70b4e 0x16e22c80068027 0x1d5c22480750185 0x1d649a872080e3)) (q (w 0x267c2af853d000d 0xa9c4d640c38896 0x105400340d789ea 0x84401c83e681b3) (w 0x3a629e82d88073 0x1ca083c423000d 0x1a609e805d00d2 0x17403483a7000d))) (q (q (w 0x2f41ab40118022 0x176218839b08da 0xde2008c13d0021 0x247a034c6150c42) (w 0x7842c14073912e 0x182c3e581be8223 0x4e61cc843908ea 0x2aa09dc0a910d5)) (q (w 0x2762018c27d0062 0x157c31885230072 0x416880cf135e 0x17842cc803a8073) (w 0xe622f80388077 0x27c2055c41b0eed 0xfd429a813d898e 0x105c003413f84b2)))))) (q (q (q (q (q (w 0xca435c414b884a 0x185401a810508e2 0x165c2cc880d0bbe 0xd613e81370b22) (w 0x20e09389530105 0x248a042c45b0109 0xaec4d085d30c22 0x53e0c38174824f)) (q (w 0x5660c1892b0349 0x1aba02ec7bd00b9 0x4a40a7415d86c2 0x5b62978790829f) (w 0x23c00383d301b5 0x109c20a86970846 0xb1433a8789009e 0x14c41f683b50276))) (q (q (w 0x253c297813b030e 0x131c4fa40db898e 0x167c4f8886b01b6 0x112408340db87da) (w 0x167c02882eb020f 0x214120810082e3 0x7dc02e80de810b 0x22541cc804f026e)) (q (w 0x1762b4804f026e 0x20c34086ab0069 0x15a409b804f1176 0x2405680cf02ba) (w 0x14c00180fb084e 0xfb409d82db0002 0x13b417580db0ad2 0x27a2001c4ed01fa)))) (q (q (q (w 0x13c17980ab08c6 0x36c09d84ed103a 0x243416c40038006 0x13b40018830806b) (w 0x7dc2b588cc8007 0x3b404388c5103a 0x46c04a82d9085a 0x2cc0838039010a)) (q (w 0x21ac2cf80510152 0xb6c00083b507da 0x208a01cc0db0006 0x41f68051020e) (w 0xe1f980030072 0xed41f7890d12c9 0xc201cc0c907ea 0x1e74390869f0ad2))) (q (q (w 0x27405b824f0a5e 0x2434216800b00fa 0x41da86610012 0xec4062813f07ea) (w 0xf8c18b89da8017 0x1adc1a1869880a3 0x209c13e860280a7 0xd0c344407d830e)) (q (w 0x15a4029807d0d4e 0x93c26380fd01de 0xfd400084270a6a 0x1af4094812680a7) (w 0x1c8203ec5690a5e 0x5b403e86a70812 0x1afc2b5814e80fb 0x1f43c9879d0e46))))) (q (q (q (q (w 0x11a400080530072 0x2e00580af027e 0x2448680b705e5 0x3141fa8001076a) (w 0x38c01a40098016 0x5436f800d01c2 0x14200ac3b507ea 0x14c43bb82dd0b0e)) (q (w 0xe425b82b50e2e 0x1d6c3bc86b30e5a 0x41da80150f02 0x2c004825907ea) (w 0x41fa8171015e 0x274a001c00307e6 0x27cc2384009826e 0xd5c2a881f68017))) (q (q (w 0xec30340158736 0x210c0588015093e 0xc6c21a831d058e 0x4dc02784b70242) (w 0xd61558322802b 0x83c4bc80670e69 0xc6c25b88428073 0xc621a80308077)) (q (w 0x136026839d0075 0xca4488806106ad 0x4c42eb860b017a 0x14e09887ec80a3) (w 0x402f80bb0e35 0x19e33d871a80c3 0x11203ec6d10a15 0x96433f404582ca)))) (q (q (q (w 0x96439b40838e72 0x96439740858cfa 0x2e401a40958cea 0x19c204ec605137e) (w 0x1dc3b940ab82de 0x2de1cd884080ef 0x2f600080af0ced 0x18e2062c7f90f25)) (q (w 0x96435440c98002 0x33e1228033022a 0x36e35482590cbd 0x1da00bc0170bb5) (w 0x1cda070c0030a5e 0x227403e40e39076 0x1c3418d84270d16 0x28439687370e62))) (q (q (w 0x1f600080e10266 0x3be16288370e51 0x14bc05481d300fa 0x1a5421381b680fb) (w 0x2ec252852f01f7 0x214441580010ef2 0x1f4070840f0ba6 0x40641b875a81fb)) (q (w 0x174c428882b01fa 0x3f6070807d081e 0xabc3ab834f0d6d 0x5542784107854e) (w 0x4dc0818423020e 0xc3bc87910f26 0x41e07080bb0002 0x1ebc014c029046d))))))) (q (q (q (q (q (q (w 0x247c43d858f0f6a 0x2ec0838781026e 0x1a090c07d01c2 0x70c3ca853d0346) (w 0x23dc3ab855f0a0a 0x10b421784330ac2 0x169415382a9055a 0x2ec015813710f6)) (q (w 0xc6c09080fb01c2 0x38405d8107094a 0x12b43ce40fb80fa 0x1f407080bb094a) (w 0xa9c0ff80c08243 0x9d42a784dd0d02 0xc08180e10d36 0x7540c68579084e))) (q (q (w 0x2ec252831b026e 0x278c211807d01c2 0x1f407080bb094a 0x12c00886588183) (w 0xa44b74011807e 0x3742c787b50f5e 0x4605d84170022 0x4435e843704dd)) (q (w 0x3040db869f026e 0x3ec048808b0242 0x41c252831b0056 0x1f407080bb01fa) (w 0x1d242c287568023 0x5542864029854e 0x1d6c21181370052 0x14d441b807f0046)))) (q (q (q (w 0x2ec03e80a903d6 0x4607e801101c2 0x10b4219810911ed 0x4629780108047) (w 0x40c03e800100cd 0xa607087170006 0xa601488370e25 0x108c422850501b1)) (q (w 0x23400485ba807f 0x108c01f842d11e2 0x1c5c39080290e46 0x14bc03e80e10022) (w 0x22ea008c1330126 0x10d400880610f86 0x40c0fb402981c2 0x2722025c0110006))) (q (q (w 0xa4199804b084e 0x10d400880010132 0x16ea014c52f01c2 0x4b406a83810666) (w 0x18629780988097 0x4400080290096 0x16a2014c0ef01c2 0xccc501404b8002)) (q (w 0x12e00880e10096 0x104404d862d000d 0x1a22033c3f70832 0x19c353811f083a) (w 0x12c030407d823a 0x407080110097 0xb1405940298052 0x4406a802900ff))))) (q (q (q (q (w 0x22e16d80b28053 0xa606a80110052 0xfc4b5834f1181 0x18400081a10846) (w 0x400187310f26 0x11a407080290022 0x4211809880c3 0x1c18881788123)) (q (w 0x1c29780908127 0x1a9c11282c102ce 0xa419987231226 0xccc38680e10022) (w 0x12c00880e100c2 0x22c00880e10002 0x4403f80d50022 0x12e125802981aa))) (q (q (w 0x172030c0010e62 0x1e3403084f1011e 0x5b400080110e96 0x504033405d8002) (w 0xc2c045c6b700ff 0x118c3c8869904fe 0x1de40e988ff0b52 0x4027806100ba)) (q (w 0x1d7a02ec01101c2 0x402e8091906e 0x227404781f680bb 0x40c00884270d16) (w 0x38421a804b0006 0x26c02582228137 0x1cb409e81d28137 0x5204dc09b0096)))) (q (q (q (w 0x1ec42bf40158ad2 0x24ca054c2f505ee 0x54060c4d70c36 0x12dc21a85690152) (w 0x78c1b48576802b 0x165c2f885df0afe 0x13c15180dd0b2a 0x10fc21e831b096e)) (q (w 0x11401a88988153 0x13c047827d138a 0x109c0e98694806b 0x108434b40fb898e) (w 0x2e401a80fb0eee 0x26c00a80a90162 0x40c070801100ba 0x1fc34b40a98006))) (q (q (w 0xd407d87770d6a 0x2a418e82c70162 0x54027831b0532 0x384008805d0136) (w 0xd629880030206 0x14c43bb80670d69 0xd408e812b01f6 0x54027831b0532)) (q (w 0x384008805d0136 0x17404d801505e6 0x1d0a01ac0e10022 0x1643c240a98682) (w 0x2a401a877b0a62 0x384008809b002a 0xd6077801580ba 0x2404480450139)))))) (q (q (q (q (q (w 0x15a421a813704fa 0x5441b850c80bb 0x384008803500ba 0xd441b84f6806b) (w 0x20dc39d4035802a 0xd441b876080bb 0xc6201ac01500ba 0xd400a805d906e)) (q (w 0x20dc2638588802b 0xb5417085e6806b 0x16543d785f10da6 0x14c402280df0b1e) (w 0x12dc027808f025a 0x92c07140458636 0x18401480450137 0x1cda04ec0e10022))) (q (q (w 0x1cba054c24b029a 0x15fc18080a90496 0x14c406f85950be2 0x44027802901c2) (w 0x2e6096809a8153 0x2e4054808f0135 0x184014809d04e6 0x92c39240618a5e)) (q (w 0x26bc0a8408f8052 0x5439c802905a2 0x107408f868a8137 0x26c35480b50416) (w 0x184064804b0e5a 0x44070804f011e 0x12e0778029045a 0xbc003842302d9)))) (q (q (q (w 0x1e4c01482d1135e 0x5b2030c001002a 0x10dc0048699084e 0x38403086b7016a) (w 0x112030c0010096 0x543e2804584fa 0x38403080110096 0x184022804a811f)) (q (w 0x6a2022c0e10022 0x26e340869f03fe 0x1af403a89af0295 0xa4116809b084e) (w 0x1842978913008a 0x11604780e10022 0x1274056842d0041 0x204445d83cd0932))) (q (q (w 0x17d42f685990f5e 0x1d54355857f05a2 0xc6c489804505ea 0x38409b8061096e) (w 0x12c00a80290022 0x1de402c82668043 0x1e02022c0210002 0x1ad2030c78b00b2)) (q (w 0xb1c05a86b300b2 0xfc0fe842d01ce 0xbcc06a84270846 0xc6c008804f0096) (w 0x8403080e1008a 0x462988029002a 0x7aa010c0010121 0x13da00ac0150022))))) (q (q (q (q (w 0xb444d780070846 0xa400a8837005e 0x109c27b40158022 0x1ac21b80090d22) (w 0x35441b80150d5e 0x2602580e10022 0x26004801100b9 0x1f52008c52f0109)) (q (w 0x2bc4fe40158012 0x199c01888230012 0x50c057867f0266 0xc00480ab002a) (w 0x2bc0998666802b 0x147c3fd80388053 0x131c00084e302b6 0x17b40088147041e))) (q (q (w 0x27ac4e180ad0c8a 0x2541258667048a 0x12dc23486690a62 0x20c21a805f0636) (w 0xbe00180090156 0xb6298802d0129 0x199a017c009005e 0x2401cc6690496)) (q (w 0x964127870c808b 0x2ac02f8033008a 0xbc06d80030012 0x142017c0150012) (w 0x17fc02840459386 0x2ac18d867903ae 0x2400086770006 0xc055814313fa)))) (q (q (q (w 0xbc00a88230012 0xc4278404b8012 0xbc0a1824f0e36 0x12c00180090156) (w 0xc6000816d0002 0x1a22028c4270e41 0x246c0eb8051008a 0x2ac21a84b70182)) (q (w 0x14bc12780030012 0xbc0a180150062 0x12c00180090156 0x14c42cf878a802b) (w 0x54004867f07f6 0x197c0ff805a802b 0x108c01f842d04de 0x208c00180090156))) (q (q (w 0x2ac05e831b0052 0x543ea80af0006 0x108c00840298012 0x8941648167000e) (w 0xc055805f019e 0x2401c80090cd2 0xa400a8009005a 0x19dc4a788dc8023)) (q (w 0x3a016c0010012 0x8b4059402f82be 0x3c4091403185b6 0x131c41184231352) (w 0xc600480310cce 0xb5a01cc1ff000d 0xc441840458636 0x105401c40318012)))))))) (q (q (q (q (q (q (q (w 0x1ad413680398846 0x2405587190066 0xfec2cf824f0006 0xa4008802d0062) (w 0x19ba001c531002a 0x1f4c40e4011906e 0x2400187dd0b3e 0x5620d81b68007)) (q (w 0xc29780090196 0x25ec02b85768007 0x2609883291222 0x13f2014c42301b1) (w 0x6c408c402d8306 0xc16640318012 0x12e00180a28067 0xc2028c003012d))) (q (q (w 0x1a40ac89110652 0x1f2c2d885df0c2a 0x163c2ca85970b32 0xdf404c4031896e) (w 0x1dc00088370eca 0x144019867d09da 0x246c33440578006 0x1640658821066a)) (q (w 0x14400086770022 0x13b401980770006 0x5a41c9802880b7 0x138c26389a9007e) (w 0xcc02d867f007f 0x220c389405b80ae 0x74202ec75f0eb6 0x147a02fc003014e)))) (q (q (q (w 0xec3258397050e 0xee0278333009a 0x2ec026c1ed1175 0xee21a803b0e36) (w 0xec3bc83330e2d 0x260407f805d00be 0x131c213837d066a 0x16400084e3106e)) (q (w 0x40c01980510006 0x15c276807700b6 0xdf440087928077 0x20dc028803f0ece) (w 0x16c01d80030002 0xee276807700ae 0xfe14281310289 0x15e0c387ff0209))) (q (q (w 0x1d8a02dc527022d 0x1b448082e30652 0x16643e585df0c2a 0x159409c858f0b2e) (w 0x37c2e5801280bf 0x61c25b805f113e 0x4dc027822d0056 0x1112009c0030562)) (q (w 0x5c097405f830e 0xda00bc4b703f6 0x6b201bc0030226 0x159c25b801309ae) (w 0x131c02d80368027 0x148404940378006 0xdc07b821b0302 0x172201bc003082e))))) (q (q (q (q (w 0x824180851f072e 0x16e00184e702ee 0xeb427284eb137d 0x23dc0b38959085a) (w 0x194c02d87cd0436 0x131c01b840b039a 0x12dc01d856b05b6 0x1dd435880010eda)) (q (w 0x61c0278013033a 0xfdc3b4813700a2 0x1c543b6859f007a 0x401d848509da) (w 0xcd4395401382d6 0x4e001801309da 0xf600183350e59 0xc48d82cd0cdd))) (q (q (w 0x184166867680c3 0x32a030c0030002 0x22a030c06103a6 0xd419987790fa2) (w 0x18402385670002 0xec0288837098e 0x3ca023c2b10026 0x1a4447d82390ffa)) (q (w 0x1a605d8333030e 0x8641c181f90221 0x4ac2cd887302a6 0x1d7c34c88f9009e) (w 0x18405d804700d2 0x14400080130a86 0x20dc158803b0ace 0xc440bb4047898e)))) (q (q (q (w 0xa9c47b89af02ce 0xa140298057085a 0xc6c26380370cba 0x32c2b580470cfe) (w 0x91408a803b07ee 0x402886770fba 0xc009859f07f6 0x1e402083b280af)) (q (w 0x1cc44f843712aa 0xac3a486af0c52 0xccc3b081870176 0x8c1b24041826e) (w 0x26bc0b3800706ce 0xdc03482a7055a 0x4dc47682190082 0xccc01a87610ad6))) (q (q (w 0x2ec015803b0a86 0x11c02b8837018a 0x8e000801300a2 0xdc2bb839f0d31) (w 0x177c30a86b70652 0x163c2cb859900c6 0x4dc23280dd11da 0x843bc804f0ad6)) (q (w 0x31402c8023004e 0x4015803b106e 0x15c05d804700a2 0xb3433340218026) (w 0x136a011c0210006 0x1364086896302c2 0xb1c27c857706ae 0x19ac09c8307016e)))))) (q (q (q (q (q (w 0xc6c0278137086a 0x192a01ac567096e 0x19c3448149002e 0x1a9c01a871700fe) (w 0x1c7401585670532 0x438d831b009e 0x1e6c02d87708083 0x14c00b842d0c96)) (q (w 0x244c35380370d12 0x16438b856b026e 0xc6c25b80410e46 0x20dc2638713009e) (w 0x4c015803b090a 0x4010871b00a2 0xfec33440178046 0xc00b859f066a))) (q (q (w 0xccc19a87308043 0x441b805101f2 0xc0098021002e 0x4c19a870c8027) (w 0xc1be8003002e 0x4c4004839e8027 0x5e00183348013 0x1ea010c0030225)) (q (w 0xc04040238006 0xee001837c806f 0x332020c0031041 0xc06840478006) (w 0x15e001834680a7 0x3d202cc0031301 0xc09a405b8006 0x18e00180a480c3)))) (q (q (q (w 0x34a034c00300e1 0x3b40ce40038006 0x19ba035c0d50d66 0xdc007406d8066) (w 0x241408d400f8046 0xfb4010897e8047 0x199a01bc013076a 0x18433b865d007e)) (q (w 0x401980570cd2 0x15c036403f8026 0x1c60098051106e 0x61c085806f0c89) (w 0x1b042b484b50562 0x19a433a86770cce 0x40198057000a 0x94486801300a2))) (q (q (w 0x5f412f803b0036 0xed40108427006e 0x4c038833907da 0x14401d803e8037) (w 0x18442eb80088043 0x2b411c85d30f6a 0x61c2b48029121a 0x19e433b865d0562)) (q (w 0x15c01580410cd2 0xfb41da80010076 0x6c01080130066 0x2600b807100a2) (w 0x61c1f0809f07bd 0x175421683c68037 0xac40c382390036 0x8601d87168037))))) (q (q (q (q (w 0x24342b380ad0036 0xfb4213814b036e 0x1de43bb84b5076a 0x4c02880010012) (w 0xa200dc0090e5a 0x2b41da83ed121a 0xfcc3ad804f113e 0xac40c3852d0efe)) (q (w 0x3fc00087790eee 0x1cb401986730036 0x8400980510012 0x19c2004c0170012) (w 0x1da4028816f00ae 0x26fa004c0130012 0x4dc21a81f90502 0x10c13b85b88037))) (q (q (w 0x6c09b84350c0a 0x460198010804b 0x18c00540298672 0x1b401986771236) (w 0x14400484350052 0x172005c5690002 0x2411680bb009a 0xec3904029826e)) (q (w 0x11bc26d8024806f 0x22400d80310b56 0x1c6c344804f063a 0x10d401587130e3a) (w 0x109c01d81370ad2 0x20dc01480370002 0x402880090016 0x6c02c87368037)))) (q (q (q (w 0x1c7401a871a8037 0xec100802b0e26 0x144004800b106e 0xe92005c01b0002) (w 0x2e00d800b0026 0x2a00dc52d00c1 0x170c0da400b802e 0x3ac146858f0316)) (q (w 0xc6c259896f0b02 0x1ddc15881010176 0x40c3bd87430196 0x1a5400087790796) (w 0x24213801f01fe 0x84009800b0efe 0xccc0f3401f8016 0x7c39682c50142))) (q (q (w 0x2400087790196 0x2c3bb852d0016 0x1e2420d80098026 0xcc33a400b8026) (w 0x107434b401f8026 0x1e0c028872f00be 0x2400f8001002e 0x1c62005c0130016)) (q (w 0x2e009800b0076 0x4c1da80530bd1 0x242348014803f 0xeea004c00b0a5a) (w 0x108c2ac800700b6 0x11c00180690892 0x1e157823c8007 0x2e00480330cfd))))))) (q (q (q (q (q (w 0x15a00ac00903d5 0x1aba010c0510026 0x15c0248039000e 0x1c4c311801300a2) (w 0x1d6c00880f90eba 0xec0098837002a 0x154009881a8023 0x4641b80110836)) (q (w 0x31200ac3c500a1 0xce400580570002 0x14400487230f02 0x96008803b0026) (w 0x2fc05580030035 0x430c8677030e 0x19d433986670cbe 0x4c02882db0066))) (q (q (w 0x6e22f80228007 0xe403080330a51 0x4c01280110006 0xccc35b40038076) (w 0x4c0288057000e 0x1c105871a800f 0x23400080990ad6 0x4c008804f00ae)) (q (w 0x41a9402380a2 0x8c014c71700d6 0x4402780d501da 0x54402402380a2) (w 0x177c30a81630652 0x165c2cc84b90b62 0x23b401387830b2a 0xccc45d84650432)))) (q (q (q (w 0x4dc02b804f0176 0xea400980510ad6 0xac02b80010132 0x4c0288427002b) (w 0x1da41f6801c804f 0x1c5c00087790666 0xc06a8339004e 0x760288011004a)) (q (w 0x1c35380450e35 0x15c024808d0002 0xa402880130022 0xc008804f0046) (w 0x4c00a400780a2 0xccc3b4401580a2 0x1c5c000801b0ef2 0x740038039002a))) (q (q (w 0xc01280110672 0x19a2001c03b00a2 0xc003c033002e 0x1c341998730802b) (w 0x5e000801700a2 0x4400a803d0042 0x12001c03b0006 0xbc061810f0066)) (q (w 0x341988419001e 0x2ac4ab83b50e0e 0x194416140058026 0x197c03381490c8a) (w 0xc6c31085d50a22 0x433b8187037a 0x1401986750cce 0xc00883390016))))) (q (q (q (q (w 0x14a2002c01300a2 0x1420d80610096 0x1600380130006 0xfdc06a847b0bd1) (w 0xc5c1614007876a 0x11340a483d50cb6 0x14c3ba800d000e 0x41fb8793018a)) (q (w 0x1e2c02783390e46 0xec009800900a2 0x1e00280030022 0x7c20c810f0185) (w 0x1c1c1f4844b001a 0x13c092819c8017 0xb7a006c051030e 0x1774361800f81ae))) (q (q (w 0x21bc2d685b11022 0x4740a4865303f6 0x1ac420e80670816 0x55c2598187001a) (w 0xb6c38a80c70ed6 0x14419c80d50016 0x445c400d8026 0x6dc00980510666)) (q (w 0x3a200ac4690836 0x13842ad87bf06ee 0xce43f7802d09ea 0x6e02880090026) (w 0xa9c18080e511ad 0x17842f982df0afe 0x189400d86210c3e 0x114c388846f010e)))) (q (q (q (w 0x1fba00dc05103f6 0x165c40885df001e 0x192c0fd801b0b1e 0x19c47a86890292) (w 0x82c03280b1083a 0x106c1fb807d0e36 0x3400a87190002 0x13c06a83390016)) (q (w 0x4400980510056 0xec0018007000a 0x1e2c20d87ce8003 0x1e00180130012) (w 0xce400580170031 0xc008800701aa 0x1d8001000a 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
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
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have good : Claims4 f s2733470 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z1217 120),(R u124 Z2269 124),Z3719⟩,⟨(R u65 Z446 65),Z1514,(R u121 Z2516 121),Z3940⟩,⟨(R Z695 u46 46),Z1712,(R u120 Z2838 120),Z4042⟩,⟨Z941,(R u37 Z1971 37),Z3335,Z4140⟩⟩,⟨⟨(R u65 Z66 65),(R u92 Z1315 92),(R u110 Z2371 110),Z3792⟩,⟨(R u106 Z501 106),Z1546,Z2626,Z3960⟩,⟨Z780,Z1785,(R u121 Z2939 121),Z4063⟩,⟨(R Z1011 u28 28),(R u120 Z2043 120),Z3460,(R Z1011 u28 28)⟩⟩,⟨⟨Z149,(R u92 Z1373 92),Z2401,Z3885⟩,⟨Z542,Z1585,(R u120 Z2679 120),Z3981⟩,⟨Z807,(R Z1839 u44 44),(R u121 Z3150 121),Z4084⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u110 (R u106 Z2144 106) 110),Z3563,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨(R Z298 u69 69),(R u21 Z1461 21),Z2428,Z3920⟩,⟨(R u92 Z597 92),(R Z1628 u28 28),(R Z2777 u56 56),Z4022⟩,⟨Z895,(R u101 Z1896 101),(R (R Z3262 u123 123) u128 128),Z4108⟩,⟨(R u21 Z1133 21),(R Z2219 u123 123),Z3619,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u120 Z1224 120),(R u110 (R u101 Z2311 101) 110),Z3756⟩,⟨Z460,Z1519,Z2570,Z3945⟩,⟨Z718,(R u106 Z1749 106),(R u120 Z2842 120),Z4048⟩,⟨Z946,(R u101 Z1987 101),Z3384,Z4146⟩⟩,⟨⟨(R u65 Z71 65),(R u92 Z1328 92),(R u110 Z2375 110),Z3824⟩,⟨(R u106 Z505 106),Z1554,(R Z2641 u123 123),Z3966⟩,⟨Z787,Z1797,(R u121 Z2944 121),Z4067⟩,⟨(R u92 Z1017 92),Z2048,Z3500,(R u92 Z1017 92)⟩⟩,⟨⟨Z158,(R u124 (R u92 Z1424 92) 124),Z2413,Z3901⟩,⟨Z548,Z1589,(R u120 Z2686 120),Z3993⟩,⟨Z812,(R Z1844 u44 44),(R u110 Z3204 110),Z4088⟩,⟨(R u21 Z1080 21),(R (R u106 Z2167 106) u122 122),Z3570,(R u21 Z1080 21)⟩⟩,⟨⟨Z335,(R u85 Z1487 85),Z2435,Z3925⟩,⟨Z621,(R u92 Z1633 92),(R u120 Z2793 120),Z4027⟩,⟨Z899,(R u37 Z1906 37),Z3274,Z4124⟩,⟨(R u85 Z1156 85),(R u106 Z2250 106),Z3644,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1229,(R u110 (R u106 Z2356 106) 110),Z3762⟩,⟨Z473,Z1533,(R Z2591 u122 122),Z3949⟩,⟨Z762,(R u106 Z1755 106),Z2858,Z4052⟩,⟨Z969,(R u101 Z1997 101),Z3433,Z4152⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1362 u25 25) u28 28),Z2385,Z3861⟩,⟨Z516,Z1560,Z2647,Z3971⟩,⟨Z793,Z1810,(R u58 (R u57 Z2955 57) 58),Z4072⟩,⟨Z1038,(R u120 Z2056 120),Z3512,Z1038⟩⟩,⟨⟨Z172,(R u124 (R u92 Z1433 92) 124),Z2417,Z3906⟩,⟨Z558,Z1598,(R u124 (R u120 Z2691 120) 124),Z4003⟩,⟨Z817,Z1866,(R (R Z3232 u59 59) u61 61),Z4099⟩,⟨(R u85 Z1105 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3577,(R u85 Z1105 85)⟩⟩,⟨⟨Z403,Z1496,(R (R Z2458 u44 44) u46 46),Z3930⟩,⟨(R Z666 u69 69),(R Z1656 u128 128),Z2797,Z4033⟩,⟨Z924,(R u110 (R u101 Z1936 101) 110),Z3319,Z4128⟩,⟨(R u85 Z1170 85),(R u124 Z2255 124),Z3656,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u121 Z1274 121),(R u110 (R u106 Z2366 106) 110),Z3784⟩,⟨(R u106 Z495 106),Z1541,(R (R Z2615 u49 49) u59 59),Z3954⟩,⟨Z775,Z1770,(R (R u120 Z2907 120) u128 128),Z4057⟩,⟨(R Z986 u81 81),Z2016,Z3439,Z4160⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1366 u28 28) u59 59),Z2390,Z3875⟩,⟨Z521,Z1571,Z2663,Z3975⟩,⟨Z797,Z1818,(R u121 Z3137 121),Z4078⟩,⟨(R u85 Z1064 85),(R u121 (R u106 Z2100 106) 121),Z3521,(R u85 Z1064 85)⟩⟩,⟨⟨Z284,(R u124 (R u92 Z1439 92) 124),Z2424,Z3916⟩,⟨(R (R Z588 u28 28) u44 44),Z1602,(R u101 (R u85 Z2736 85) 101),Z4018⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1889 101),Z3257,Z4104⟩,⟨(R u85 Z1109 85),Z2205,Z3615,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z411 1),Z1504,(R u110 Z2463 110),Z3934⟩,⟨Z671,(R u101 (R u65 Z1692 65) 101),Z2824,Z4037⟩,⟨(R Z931 u81 81),(R u37 Z1959 37),Z3325,Z4134⟩,⟨Z1193,(R u124 (R u106 Z2263 106) 124),Z3665,Z1193⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u120 Z1218 120),Z2276,Z3721⟩,⟨(R u65 Z449 65),Z1515,(R Z2537 u81 81),Z3941⟩,⟨(R Z697 u46 46),Z1724,(R u120 Z2839 120),Z4043⟩,⟨Z943,(R u37 Z1972 37),Z3337,Z4141⟩⟩,⟨⟨(R u65 Z67 65),(R u92 Z1317 92),(R u110 (R u106 Z2372 106) 110),Z3816⟩,⟨Z502,Z1547,Z2630,Z3963⟩,⟨Z781,Z1787,(R u121 Z2940 121),Z4064⟩,⟨(R Z1013 u28 28),(R u120 Z2045 120),Z3465,(R Z1013 u28 28)⟩⟩,⟨⟨Z150,(R u92 Z1375 92),Z2409,Z3886⟩,⟨Z543,Z1586,(R u124 Z2681 124),Z3983⟩,⟨Z808,(R Z1840 u44 44),Z3158,Z4085⟩,⟨Z1076,(R u110 (R u106 Z2154 106) 110),Z3564,Z1076⟩⟩,⟨⟨(R Z323 u5 5),(R u85 Z1475 85),Z2429,Z3922⟩,⟨(R u92 Z603 92),(R Z1629 u28 28),(R u120 Z2790 120),Z4024⟩,⟨Z896,(R u101 Z1898 101),(R Z3263 u123 123),Z4109⟩,⟨(R u21 Z1140 21),(R Z2220 u123 123),Z3620,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u120 Z1226 120),(R u101 Z2313 101),Z3758⟩,⟨Z462,Z1529,Z2583,Z3946⟩,⟨Z747,Z1750,Z2849,Z4049⟩,⟨Z954,(R u101 Z1988 101),Z3388,Z4147⟩⟩,⟨⟨Z87,(R Z1339 u122 122),(R u110 Z2379 110),Z3825⟩,⟨Z506,Z1557,(R Z2642 u123 123),Z3967⟩,⟨Z789,Z1800,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4069⟩,⟨(R u92 Z1020 92),(R u120 Z2049 120),Z3505,(R u92 Z1020 92)⟩⟩,⟨⟨Z159,(R u124 (R u92 Z1427 92) 124),Z2414,Z3902⟩,⟨Z551,Z1592,(R u124 Z2687 124),Z3997⟩,⟨Z813,Z1847,(R (R Z3206 u122 122) u128 128),Z4089⟩,⟨(R u21 Z1085 21),Z2170,Z3572,(R u21 Z1085 21)⟩⟩,⟨⟨Z344,(R u85 Z1488 85),Z2443,Z3926⟩,⟨Z645,(R u92 Z1637 92),(R u120 Z2794 120),Z4028⟩,⟨Z906,(R u37 Z1909 37),Z3280,Z4125⟩,⟨(R u85 Z1157 85),(R u106 Z2251 106),Z3645,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z1265 121),(R u110 Z2358 110),Z3763⟩,⟨(R Z484 u42 42),Z1536,(R Z2593 u122 122),Z3951⟩,⟨Z766,(R u106 Z1758 106),(R u120 Z2886 120),Z4053⟩,⟨Z980,(R u101 Z1998 101),Z3434,Z4153⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R Z1363 u25 25) u28 28) u59 59),Z2387,Z3866⟩,⟨Z518,Z1562,Z2650,Z3972⟩,⟨Z794,Z1811,(R u124 (R u92 Z3098 92) 124),Z4073⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u120 Z2057 120),Z3514,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z178,(R u124 (R u92 Z1435 92) 124),Z2418,Z3908⟩,⟨Z559,Z1599,(R u124 Z2693 124),Z4013⟩,⟨Z819,Z1869,(R (R Z3233 u59 59) u61 61),Z4100⟩,⟨(R u85 Z1106 85),(R (R Z2195 u44 44) u59 59),Z3578,(R u85 Z1106 85)⟩⟩,⟨⟨Z404,Z1500,(R Z2459 u46 46),Z3931⟩,⟨(R Z668 u69 69),Z1659,Z2804,Z4034⟩,⟨Z927,(R u110 (R u101 Z1939 101) 110),Z3321,Z4131⟩,⟨Z1180,(R u124 Z2257 124),Z3658,Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1282 u81 81),(R u110 (R u106 Z2367 106) 110),Z3787⟩,⟨Z496,Z1542,(R (R Z2616 u49 49) u59 59),Z3955⟩,⟨Z776,Z1773,(R (R u120 Z2909 120) u128 128),Z4058⟩,⟨Z989,Z2022,Z3451,Z4161⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1367 u25 25) u59 59),Z2392,Z3880⟩,⟨Z522,Z1572,(R u120 Z2674 120),Z3976⟩,⟨Z804,Z1824,(R u121 Z3138 121),Z4079⟩,⟨(R u85 Z1066 85),(R u121 Z2102 121),Z3524,(R u85 Z1066 85)⟩⟩,⟨⟨Z287,(R u124 (R u92 Z1440 92) 124),Z2425,Z3917⟩,⟨(R (R Z589 u28 28) u44 44),Z1606,(R u101 (R u85 Z2742 85) 101),Z4019⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1890 101),(R (R Z3258 u123 123) u128 128),Z4105⟩,⟨(R u85 Z1112 85),Z2211,Z3616,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z434 65),Z1511,(R u110 Z2465 110),Z3935⟩,⟨Z677,(R u101 (R u65 Z1698 65) 101),(R Z2829 u56 56),Z4038⟩,⟨(R Z932 u81 81),(R u37 Z1961 37),Z3327,Z4135⟩,⟨Z1199,(R u124 (R u106 Z2265 106) 124),Z3668,Z1199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z1221 120),(R u110 (R u101 Z2304 101) 110),Z3722⟩,⟨(R u65 Z450 65),Z1516,Z2541,Z3943⟩,⟨(R u110 Z707 110),Z1728,(R u120 Z2840 120),Z4044⟩,⟨Z944,(R u101 Z1985 101),Z3339,Z4142⟩⟩,⟨⟨(R u65 Z68 65),(R u92 Z1325 92),(R u110 (R u106 Z2373 106) 110),Z3821⟩,⟨(R u106 Z503 106),Z1550,Z2636,Z3964⟩,⟨Z783,Z1791,(R u121 Z2941 121),Z4065⟩,⟨(R Z1014 u28 28),Z2046,Z3467,(R Z1014 u28 28)⟩⟩,⟨⟨Z155,(R Z1393 u123 123),Z2411,Z3895⟩,⟨Z545,Z1587,(R u124 Z2682 124),Z3985⟩,⟨Z810,(R Z1842 u44 44),(R (R Z3182 u46 46) u61 61),Z4086⟩,⟨(R u21 Z1077 21),(R u110 (R u106 Z2156 106) 110),Z3568,(R u21 Z1077 21)⟩⟩,⟨⟨Z331,(R u85 Z1481 85),Z2430,Z3923⟩,⟨Z613,(R Z1631 u28 28),(R u120 Z2791 120),Z4025⟩,⟨Z897,(R u101 (R Z1904 u69 69) 101),Z3267,Z4112⟩,⟨(R u21 Z1144 21),(R Z2221 u123 123),Z3632,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u120 Z1227 120),(R u101 Z2316 101),Z3759⟩,⟨Z470,Z1530,(R Z2588 u122 122),Z3947⟩,⟨Z749,(R u106 Z1752 106),Z2850,Z4050⟩,⟨Z956,(R u101 Z1995 101),Z3417,Z4148⟩⟩,⟨⟨(R u1 Z92 1),Z1341,Z2382,Z3830⟩,⟨Z512,Z1558,(R Z2644 u123 123),Z3968⟩,⟨Z790,Z1808,(R u58 (R u57 Z2951 57) 58),Z4070⟩,⟨(R u92 Z1026 92),(R u120 Z2053 120),Z3508,(R u92 Z1026 92)⟩⟩,⟨⟨Z160,(R u124 (R u92 Z1429 92) 124),Z2415,Z3903⟩,⟨Z556,Z1595,(R u124 Z2688 124),Z3999⟩,⟨Z814,Z1849,Z3211,Z4090⟩,⟨(R u85 Z1103 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3574,(R u85 Z1103 85)⟩⟩,⟨⟨Z401,(R u85 Z1490 85),Z2444,Z3927⟩,⟨Z647,(R u92 Z1638 92),(R u120 Z2795 120),Z4029⟩,⟨Z908,(R u110 (R u101 Z1933 101) 110),Z3317,Z4126⟩,⟨(R u85 Z1166 85),(R u124 (R u106 Z2252 106) 124),Z3652,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u121 Z1268 121),(R u110 (R u106 Z2361 106) 110),Z3764⟩,⟨(R u106 Z489 106),Z1539,Z2594,Z3952⟩,⟨Z771,Z1761,(R u120 Z2898 120),Z4055⟩,⟨(R Z983 u81 81),(R u101 Z1999 101),Z3436,Z4158⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1364 u25 25) u28 28) u59 59),Z2388,Z3868⟩,⟨Z519,Z1563,Z2651,Z3973⟩,⟨Z795,Z1813,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z4074⟩,⟨(R u85 Z1060 85),(R u121 (R u106 Z2093 106) 121),Z3515,(R u85 Z1060 85)⟩⟩,⟨⟨Z190,(R u124 (R u92 Z1436 92) 124),Z2420,Z3909⟩,⟨Z565,Z1600,(R u37 (R u21 Z2710 21) 37),Z4015⟩,⟨Z821,Z1870,(R (R Z3234 u59 59) u61 61),Z4101⟩,⟨(R u85 Z1107 85),(R (R Z2196 u41 41) u59 59),Z3579,(R u85 Z1107 85)⟩⟩,⟨⟨Z405,Z1501,(R Z2460 u44 44),Z3932⟩,⟨(R Z669 u69 69),(R u37 (R u1 Z1666 1) 37),Z2806,Z4035⟩,⟨Z929,(R u110 (R u101 Z1940 101) 110),Z3322,Z4132⟩,⟨Z1182,(R u124 Z2259 124),Z3660,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1288,(R u110 (R u106 Z2368 106) 110),Z3789⟩,⟨(R u106 Z498 106),Z1543,(R (R Z2618 u49 49) u59 59),Z3956⟩,⟨Z777,Z1774,(R (R u120 Z2910 120) u128 128),Z4059⟩,⟨Z996,Z2029,Z3452,Z4167⟩⟩,⟨⟨(R u65 Z130 65),(R u92 Z1368 92),Z2394,Z3881⟩,⟨Z528,Z1582,(R u124 Z2675 124),Z3979⟩,⟨Z805,Z1828,(R u121 Z3143 121),Z4080⟩,⟨(R u85 Z1068 85),(R u121 Z2106 121),Z3525,(R u85 Z1068 85)⟩⟩,⟨⟨Z288,(R u92 Z1441 92),Z2426,Z3918⟩,⟨(R (R Z590 u28 28) u44 44),Z1615,(R u101 (R u85 Z2745 85) 101),Z4020⟩,⟨Z883,(R u101 Z1894 101),(R (R Z3259 u123 123) u128 128),Z4106⟩,⟨Z1129,Z2214,Z3617,Z1129⟩⟩,⟨⟨(R u65 Z437 65),Z1512,Z2466,Z3938⟩,⟨Z683,(R u101 (R u65 Z1703 65) 101),(R Z2830 u56 56),Z4040⟩,⟨(R Z933 u81 81),(R u37 Z1969 37),Z3328,Z4136⟩,⟨(R Z1206 u56 56),(R u124 Z2266 124),Z3670,(R Z1206 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z1223 120),(R u110 (R u101 Z2310 101) 110),Z3724⟩,⟨Z459,Z1517,(R Z2564 u49 49),Z3944⟩,⟨(R u110 Z715 110),(R Z1737 u42 42),(R u120 Z2841 120),Z4045⟩,⟨Z945,(R u101 Z1986 101),Z3341,Z4143⟩⟩,⟨⟨(R u65 Z69 65),(R u92 Z1326 92),(R u110 (R u106 Z2374 106) 110),Z3823⟩,⟨(R u106 Z504 106),Z1553,Z2639,Z3965⟩,⟨Z784,Z1796,(R u121 Z2943 121),Z4066⟩,⟨(R Z1015 u28 28),(R u120 Z2047 120),Z3488,(R Z1015 u28 28)⟩⟩,⟨⟨Z156,(R u92 Z1423 92),Z2412,Z3900⟩,⟨Z547,Z1588,(R u124 (R u120 Z2684 120) 124),Z3987⟩,⟨Z811,(R Z1843 u44 44),(R u110 Z3192 110),Z4087⟩,⟨(R u21 Z1078 21),(R u110 (R u106 Z2161 106) 110),Z3569,(R u21 Z1078 21)⟩⟩,⟨⟨Z334,(R u85 Z1484 85),Z2432,Z3924⟩,⟨Z618,(R Z1632 u28 28),(R u120 Z2792 120),Z4026⟩,⟨Z898,Z1905,Z3268,Z4113⟩,⟨(R u21 Z1145 21),(R Z2222 u123 123),Z3641,(R u21 Z1145 21)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u120 Z1228 120),(R u101 Z2317 101),Z3760⟩,⟨Z471,Z1532,(R Z2589 u122 122),Z3948⟩,⟨Z756,(R u106 Z1753 106),Z2851,Z4051⟩,⟨Z959,(R u101 Z1996 101),Z3432,Z4149⟩⟩,⟨⟨(R u1 Z101 1),Z1358,Z2383,Z3854⟩,⟨Z515,Z1559,(R Z2645 u123 123),Z3969⟩,⟨Z791,Z1809,(R u58 (R u57 Z2953 57) 58),Z4071⟩,⟨(R u92 Z1030 92),(R u120 Z2054 120),Z3510,(R u92 Z1030 92)⟩⟩,⟨⟨Z161,(R u124 (R u92 Z1430 92) 124),Z2416,Z3904⟩,⟨Z557,Z1597,(R u124 (R u120 Z2690 120) 124),Z4001⟩,⟨Z816,Z1865,Z3231,Z4092⟩,⟨(R u85 Z1104 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3575,(R u85 Z1104 85)⟩⟩,⟨⟨Z402,(R u85 Z1493 85),(R (R Z2457 u44 44) u46 46),Z3928⟩,⟨Z648,(R u92 Z1643 92),Z2796,Z4032⟩,⟨Z922,(R u101 Z1934 101),Z3318,Z4127⟩,⟨(R u85 Z1168 85),(R u106 Z2253 106),Z3654,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u121 Z1271 121),(R u110 (R u106 Z2362 106) 110),Z3783⟩,⟨(R u106 Z492 106),Z1540,Z2613,Z3953⟩,⟨Z772,Z1765,(R (R u120 Z2906 120) u128 128),Z4056⟩,⟨(R Z985 u81 81),Z2011,Z3437,Z4159⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1365 u25 25) u28 28) u59 59),Z2389,Z3874⟩,⟨Z520,Z1566,Z2657,Z3974⟩,⟨Z796,Z1814,(R u121 Z3132 121),Z4077⟩,⟨(R u85 Z1062 85),(R u121 (R u106 Z2096 106) 121),Z3517,(R u85 Z1062 85)⟩⟩,⟨⟨Z247,(R u124 (R u92 Z1438 92) 124),Z2421,Z3913⟩,⟨Z567,Z1601,(R u37 (R u21 Z2716 21) 37),Z4017⟩,⟨Z826,(R u37 (R Z1888 u5 5) 37),(R Z3236 u59 59),Z4102⟩,⟨(R u85 Z1108 85),Z2201,Z3614,(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z408 1),Z1503,(R (R Z2461 u44 44) u46 46),Z3933⟩,⟨(R Z670 u69 69),(R u37 (R u1 Z1672 1) 37),Z2823,Z4036⟩,⟨(R Z930 u81 81),Z1958,Z3323,Z4133⟩,⟨Z1187,(R u124 (R u106 Z2261 106) 124),Z3663,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1309 u25 25) u28 28),(R u110 Z2370 110),Z3791⟩,⟨(R u106 Z500 106),Z1544,Z2623,Z3959⟩,⟨Z778,Z1782,(R (R u120 Z2911 120) u128 128),Z4060⟩,⟨Z1001,Z2042,Z3458,Z1001⟩⟩,⟨⟨Z141,(R u92 Z1372 92),Z2399,Z3883⟩,⟨Z531,Z1583,(R u124 (R u120 Z2678 120) 124),Z3980⟩,⟨Z806,Z1837,(R u121 Z3144 121),Z4083⟩,⟨(R u85 Z1073 85),(R u121 Z2109 121),Z3545,(R u85 Z1073 85)⟩⟩,⟨⟨Z290,Z1447,Z2427,Z3919⟩,⟨(R (R Z591 u28 28) u44 44),(R Z1627 u28 28),(R u101 (R u85 Z2746 85) 101),Z4021⟩,⟨Z894,(R u101 Z1895 101),(R (R Z3260 u123 123) u128 128),Z4107⟩,⟨(R u21 Z1131 21),(R Z2217 u123 123),Z3618,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z443 65),Z1513,(R Z2486 u128 128),Z3939⟩,⟨(R Z694 u46 46),(R u101 (R u65 Z1704 65) 101),(R u120 Z2837 120),Z4041⟩,⟨Z936,(R u37 Z1970 37),Z3333,Z4139⟩,⟨(R u120 Z1215 120),(R u124 Z2268 124),Z3716,(R u120 Z1215 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
