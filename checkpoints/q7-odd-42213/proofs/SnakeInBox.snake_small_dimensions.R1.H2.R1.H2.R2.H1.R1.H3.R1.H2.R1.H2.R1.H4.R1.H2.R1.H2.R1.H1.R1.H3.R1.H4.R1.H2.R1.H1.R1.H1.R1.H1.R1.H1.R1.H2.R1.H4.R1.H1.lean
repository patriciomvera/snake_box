import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2652809 : Store4 := (node (node (node (node (node (lf 57349) (lf 16174686383) (lf 14698569875) (lf 14020088513050138345532)) (node (lf 11745222791) (lf 16711622837) (lf 68725718556749) (lf 3162407)) (node (lf 761883) (lf 11953940565911115702276) (lf 132506789388457) (lf 3391829)) (node (lf 128104984289447) (lf 14631420108) (lf 141303419347121) (lf 3539325))) (node (node (lf 10000343173) (lf 12282405043) (lf 990910679573217476) (lf 8255168575)) (node (lf 14161240211) (lf 1548349) (lf 6913040483) (lf 3309867)) (node (lf 55528894341157) (lf 56630687899719) (lf 68727060930637) (lf 3514795)) (node (lf 12483674284) (lf 15906611405) (lf 2023651) (lf 1490998))) (node (node (lf 10134560903) (lf 101716973625493) (lf 8191327264458147414166) (lf 3260675)) (node (lf 46732801122309) (lf 4228341815) (lf 1062977070778040516) (lf 3506487)) (node (lf 30239724216359) (lf 127008023044231) (lf 139104127393965) (lf 3309933)) (node (lf 12684992653) (lf 14966972615) (lf 2039929) (lf 126458199326806))) (node (node (lf 9740205152082650513412) (lf 105015777091735) (lf 6376087635) (lf 3391763)) (node (lf 118209782145171) (lf 104466222612656) (lf 8781695141208057757862) (lf 3408201)) (node (lf 100617059360903) (lf 128107668906181) (lf 131957436235982) (lf 3252619)) (node (lf 16040468655) (lf 16174948557) (lf 1024123) (lf 16040468655)))) (node (node (node (lf 1106053) (lf 16174686381) (lf 51132995510293) (lf 139105067180253)) (node (lf 114361021612172) (lf 4228358203) (lf 139103053766869) (lf 3309863)) (node (lf 761917) (lf 117111478853765) (lf 136905372803273) (lf 3539285)) (node (lf 8560118009301034123428) (lf 7315529805) (lf 8892402629997261095088) (lf 3441023))) (node (node (lf 13221601413) (lf 12282388627) (lf 990910679573102740) (lf 210014908956734)) (node (lf 3556941843) (lf 4094074925) (lf 1876069) (lf 3211569)) (node (lf 99517413531813) (lf 56630687883271) (lf 68726792429613) (lf 3391845)) (node (lf 7315267629) (lf 5436465223) (lf 2056403) (lf 138550679928886))) (node (node (lf 13355835527) (lf 846776247694688404) (lf 9076798001593970114710) (lf 3350935)) (node (lf 116558232961156) (lf 1564859) (lf 1062977070777794724) (lf 3277119)) (node (lf 56627600613383) (lf 1646665) (lf 7584211047) (lf 3342703)) (node (lf 1433647) (lf 16040714383) (lf 3080313) (lf 1966192))) (node (node (lf 11342520453) (lf 9076653869361651925158) (lf 14967087323) (lf 3375385)) (node (lf 118209782145159) (lf 140750240546992) (lf 132506789404901) (lf 3162443)) (node (lf 819750800968704134) (lf 7969930299079227113608) (lf 62129856946257) (lf 3449251)) (node (lf 16040583343) (lf 5839167571) (lf 1007675) (lf 16040583343)))) (node (node (node (lf 1089541) (lf 1974449) (lf 1531274456545656852) (lf 141304224522429)) (node (lf 1543675923) (lf 94905178124558541550665754) (lf 1826911) (lf 3424553)) (node (lf 122058542629006) (lf 125907840311429) (lf 9150666052579048063176) (lf 3473751)) (node (lf 8560118009301034107016) (lf 7315496973) (lf 1007715) (lf 1376296))) (node (node (lf 1105927) (lf 33538661834789) (lf 1540282755446358086) (lf 17249050865)) (node (lf 172037) (lf 12685107381) (lf 1603340847750594628) (lf 3424565)) (node (lf 125906229469349) (lf 127007486189767) (lf 139104396091621) (lf 3539301)) (node (lf 7315234829) (lf 7449731143) (lf 1728691) (lf 138551887888456))) (node (node (lf 7305658333200028598407) (lf 34638307581975) (lf 136903762026697) (lf 3547567)) (node (lf 3691175943) (lf 12819325111) (lf 1612349146651181126) (lf 3227973)) (node (lf 10847144907794660253702) (lf 1477220814650114056) (lf 7584210991) (lf 3457393)) (node (lf 4228243495) (lf 62127843418185) (lf 141303956185305) (lf 138553766936676))) (node (node (lf 900812293645844612) (lf 9076653868811560468630) (lf 14967070875) (lf 3522841)) (node (lf 188425) (lf 55530505183301) (lf 136905372803303) (lf 3342667)) (node (lf 26940786663461) (lf 8560262142083443753096) (lf 1657386792662171728) (lf 3187075)) (node (lf 62125695688745) (lf 5839151123) (lf 16846119099) (lf 62125695688745)))) (node (node (node (lf 2483200005) (lf 3557187603) (lf 121510599237829) (lf 1153060609606779068)) (node (lf 12013707411) (lf 16845889723) (lf 14967070935) (lf 3162411)) (node (lf 55528357437477) (lf 1026937276964839556) (lf 1941613) (lf 3211615)) (node (lf 163831125229612) (lf 15906513101) (lf 811059) (lf 136351522422836))) (node (node (lf 4764917767) (lf 1387137825643986964) (lf 119311441748167) (lf 3187075)) (node (lf 5704425477) (lf 16980091061) (lf 130307766132933) (lf 3359031)) (node (lf 810742502202318980) (lf 127007083520135) (lf 139104396091565) (lf 3457383)) (node (lf 15906250925) (lf 100949364644900102929432590) (lf 16712130743) (lf 136353669906516))) (node (node (lf 40134925950983) (lf 1396149973036613654) (lf 136354006204616) (lf 3326217)) (node (lf 47832446984199) (lf 17248542897) (lf 128108608413863) (lf 3227975)) (node (lf 127005338443943) (lf 119310502125765) (lf 132507192058063) (lf 3359091)) (node (lf 7449600047) (lf 14027448521) (lf 1153058410315055288) (lf 7449600047))) (node (node (lf 1171591) (lf 12416639145) (lf 1810525) (lf 3178789)) (node (lf 14698111123) (lf 55531042086981) (lf 136904835915945) (lf 3342673)) (node (lf 1333088032240467976) (lf 181425459019852) (lf 132507192107185) (lf 3416479)) (node (lf 11879702697) (lf 14698586323) (lf 68726792364093) (lf 11879702697))))) (node (node (node (node (lf 155653) (lf 11879686313) (lf 981902380739747986) (lf 14020088513050138345532)) (node (lf 13892968591) (lf 136901614280873) (lf 6241820749) (lf 3211559)) (node (lf 172045) (lf 117111747322053) (lf 136904835899593) (lf 3424597)) (node (lf 97318121808009) (lf 1679437) (lf 141303419314385) (lf 3359103))) (node (node (lf 11074084997) (lf 12550840499) (lf 990910679573217428) (lf 7449862207)) (node (lf 7748434236364146507923) (lf 4094124085) (lf 194620404039779) (lf 3326251)) (node (lf 55528894275589) (lf 47833655336967) (lf 68727060930605) (lf 3195235)) (node (lf 1417261) (lf 15906480269) (lf 2023635) (lf 125356540198966))) (node (node (lf 11208302727) (lf 846777897163571364) (lf 9076798002144061571222) (lf 3293443)) (node (lf 117110136283283) (lf 4228309039) (lf 1062977070778040484) (lf 3522871)) (node (lf 56628003282983) (lf 963883583378350214) (lf 1080994217999302828) (lf 3342701)) (node (lf 15906349229) (lf 16040714439) (lf 3080313) (lf 138552827412566))) (node (node (lf 11342520455) (lf 101717107859607) (lf 8255168603) (lf 3277079)) (node (lf 12282159239) (lf 1153025970829459632) (lf 9076843046387410583718) (lf 3424585)) (node (lf 127005875364007) (lf 119310502109321) (lf 131957436039342) (lf 3375481)) (node (lf 12819226791) (lf 16174948553) (lf 8389615707) (lf 12819226791)))) (node (node (node (lf 1204357) (lf 16174686381) (lf 1531274456545771588) (lf 139105067180221)) (node (lf 114361021612168) (lf 4094124083) (lf 139103053717709) (lf 3326247)) (node (lf 10478164998019837231116) (lf 125907571875973) (lf 136905372803241) (lf 3359063)) (node (lf 8560081976655523119240) (lf 6241755205) (lf 9445818464107209818288) (lf 3506559))) (node (node (lf 11074183301) (lf 12550824083) (lf 1761367) (lf 210014103650366)) (node (lf 5704425491) (lf 68723570810925) (lf 59930162520101) (lf 3309875)) (node (lf 95119098552453) (lf 12027664488512367419398) (lf 13429734148748914294828) (lf 3424613)) (node (lf 4094009381) (lf 6376005711) (lf 2056371) (lf 117661166649416))) (node (node (lf 11208417415) (lf 846777897163456660) (lf 119311441764553) (lf 3416479)) (node (lf 1237015) (lf 12819292335) (lf 1892455) (lf 3350935)) (node (lf 56628540203047) (lf 44535120453701) (lf 62129856897103) (lf 3375473)) (node (lf 3288719399) (lf 8781650092566125265038) (lf 3080313) (lf 2031736))) (node (node (lf 13490004101) (lf 9076653869361651925142) (lf 14832853203) (lf 3408153)) (node (lf 963870385950048390) (lf 140750106329264) (lf 136904835916005) (lf 3195211)) (node (lf 1035923583082487942) (lf 8560226109437932765320) (lf 62129856946225) (lf 3473785)) (node (lf 16040452239) (lf 6107603027) (lf 8255135803) (lf 16040452239)))) (node (node (node (lf 1409359877) (lf 1466419) (lf 121510599237843) (lf 139104127525053)) (node (lf 82814444134824463330082835) (lf 12819341499) (lf 6376087639) (lf 3457321)) (node (lf 122058542596238) (lf 125908377182341) (lf 8855486620552901755048) (lf 3490135)) (node (lf 385069) (lf 100344827939109294114897932) (lf 1007699) (lf 125355600674856))) (node (node (lf 2617319431) (lf 29140480991253) (lf 1540282755446358038) (lf 17249018097)) (node (lf 434197) (lf 16980091067) (lf 1603340847750594596) (lf 3473717)) (node (lf 125905424130181) (lf 113812943986823) (lf 132507057823949) (lf 3359079)) (node (lf 11879686309) (lf 5302181903) (lf 1126035161941164210) (lf 1736788))) (node (node (lf 1122313) (lf 1396149973036711974) (lf 119311374647496) (lf 3383707)) (node (lf 5838659591) (lf 12819292335) (lf 1612349146651181094) (lf 3293509)) (node (lf 10847144912193109417990) (lf 1477224663142154248) (lf 7449927759) (lf 3482023)) (node (lf 3154436111) (lf 1513254010252525640) (lf 141303956185273) (lf 138553901154406))) (node (node (lf 1207006484530044932) (lf 12416639157) (lf 14698569883) (lf 3244315)) (node (lf 153933104447496) (lf 55531042054213) (lf 132506789404873) (lf 3490125)) (node (lf 22542605918217) (lf 647245) (lf 1657386792662171696) (lf 3219847)) (node (lf 62125695672361) (lf 6107586579) (lf 138555311210682) (lf 62125695672361)))) (node (node (node (lf 4630683653) (lf 3959873587) (lf 121510599237781) (lf 1139548160517701820)) (node (lf 14161191059) (lf 12550824091) (lf 14967038159) (lf 3195179)) (node (lf 29139809902597) (lf 1630279) (lf 68727060930661) (lf 3293535)) (node (lf 1433773) (lf 14832738501) (lf 679987) (lf 109963377180726))) (node (node (lf 4765048839) (lf 1387141674136010772) (lf 119311441649815) (lf 3195139)) (node (lf 5704687637) (lf 16980091053) (lf 130307766132901) (lf 3408183)) (node (lf 1026915284316102788) (lf 127008023109831) (lf 132507057627309) (lf 3506535)) (node (lf 12684992677) (lf 14027448519) (lf 16577781975) (lf 138552693194836))) (node (node (lf 2751537157) (lf 11437260579116744491030) (lf 1794139) (lf 3244301)) (node (lf 10256777044238822162438) (lf 12685090993) (lf 131407143297191) (lf 3293511)) (node (lf 100616656707719) (lf 114912455614601) (lf 132507192058031) (lf 3391859)) (node (lf 91277957943850287122137102) (lf 16174948559) (lf 1121531562716496056) (lf 91277957943850287122137102))) (node (node (lf 1433743) (lf 16711622839) (lf 68725718605909) (lf 3195173)) (node (lf 119859250946194) (lf 55531042021381) (lf 128108608430249) (lf 3277139)) (node (lf 1333091880732508168) (lf 1695949) (lf 141303419363537) (lf 3441021)) (node (lf 11879702697) (lf 14295916691) (lf 1711436586065690716) (lf 11879702697))))) (node (node (node (node (lf 155655) (lf 132503030833321) (lf 1744981) (lf 141304224768237)) (node (lf 96766553849992) (lf 16711622825) (lf 8389369941) (lf 3227943)) (node (lf 499733) (lf 125907840344261) (lf 136904835899561) (lf 3473749)) (node (lf 101716168319113) (lf 5436448837) (lf 9445818464107210014928) (lf 3383707))) (node (node (lf 13221568645) (lf 12148170899) (lf 972894631594852500) (lf 210014909087838)) (node (lf 1220629) (lf 68723570860085) (lf 15504023779) (lf 3457327)) (node (lf 10773348923201055662084) (lf 56629748359175) (lf 62129722466349) (lf 3342691)) (node (lf 3288703013) (lf 8707854109071898083468) (lf 2023603) (lf 126456051843126))) (node (node (lf 13355786375) (lf 846777897163571348) (lf 9076770979996205891734) (lf 3318163)) (node (lf 117110136283269) (lf 1432179320012849198) (lf 1044961022799544484) (lf 3391803)) (node (lf 30239321546759) (lf 1035941177416278150) (lf 1135039063399170220) (lf 3211631)) (node (lf 15906218125) (lf 13893165199) (lf 3080313) (lf 1867876))) (node (node (lf 13490004103) (lf 100617327796375) (lf 6376087579) (lf 3293463)) (node (lf 14429642887) (lf 140750240579768) (lf 9076870068535266164902) (lf 3457353)) (node (lf 127005338427527) (lf 119311039013001) (lf 131407076245678) (lf 3408249)) (node (lf 11745419407) (lf 1080978823360118984) (lf 8389615675) (lf 11745419407)))) (node (node (node (lf 1204359) (lf 1450153) (lf 1531274456545771540) (lf 141304224653533)) (node (lf 114361021595784) (lf 4228341811) (lf 121510666338508) (lf 3375401)) (node (lf 104463940632718) (lf 125908377247941) (lf 132506789159081) (lf 3408215)) (node (lf 8560118005452542083208) (lf 7315497029) (lf 9445818464106941382832) (lf 3539327))) (node (node (lf 13221666949) (lf 837769598330101906) (lf 52232641470535) (lf 141304224751857)) (node (lf 3556941843) (lf 8389107765) (lf 55531981545509) (lf 3375413)) (node (lf 125905692598437) (lf 12027736546106405347334) (lf 13429788193594314162220) (lf 3457381)) (node (lf 7315234853) (lf 7449747535) (lf 1859795) (lf 1638472))) (node (node (lf 13355901063) (lf 1499191) (lf 136903762043093) (lf 3449251)) (node (lf 3691175955) (lf 1564855) (lf 56631493189671) (lf 3547567)) (node (lf 56628540137479) (lf 40136939708425) (lf 62129856897071) (lf 3408241)) (node (lf 4228259887) (lf 1712209) (lf 3080313) (lf 2064508))) (node (node (lf 110512261111941) (lf 9076626847213796245654) (lf 14832853147) (lf 3473689)) (node (lf 188437) (lf 1613893) (lf 128108608659657) (lf 3244363)) (node (lf 1035927981531652230) (lf 8560262138234951729288) (lf 62129856716849) (lf 3506553)) (node (lf 8781505959783715618958) (lf 5704933395) (lf 16980599003) (lf 8781505959783715618958)))) (node (node (node (lf 2483101701) (lf 3691421747) (lf 121510330785989) (lf 1153060609606910172)) (node (lf 10134659219) (lf 12685107355) (lf 6376054863) (lf 3506473)) (node (lf 1351717) (lf 954875284611965060) (lf 9150666052579047833768) (lf 3539287)) (node (lf 483373) (lf 14027432133) (lf 1007667) (lf 117659824472116))) (node (node (lf 4764803079) (lf 1387141674136125476) (lf 1540278906820018198) (lf 141304157634800)) (node (lf 696341) (lf 139100906021045) (lf 1603336999258325028) (lf 3506485)) (node (lf 125906229502117) (lf 127008023060679) (lf 132507057823917) (lf 3408231)) (node (lf 12685025453) (lf 7449862223) (lf 16712130791) (lf 125358553464916))) (node (node (lf 2751537159) (lf 1396149973036711958) (lf 136354006221012) (lf 3408135)) (node (lf 5838921751) (lf 17248542909) (lf 1612345298024710182) (lf 3342661)) (node (lf 100617059377319) (lf 1477224663142137864) (lf 7449927727) (lf 3506545)) (node (lf 7449468967) (lf 1513271052884099148) (lf 1153058410315186392) (lf 7449468967))) (node (node (lf 112161729912964) (lf 101717107974313) (lf 16846119067) (lf 3490077)) (node (lf 1270064576834265106) (lf 46734143692805) (lf 132506789404841) (lf 3359055)) (node (lf 26940786663433) (lf 745549) (lf 1657386792661942320) (lf 3375485)) (node (lf 1369121227842879528) (lf 12470404365078758055954) (lf 2072701) (lf 1369121227842879528)))) (node (node (node (lf 4630814725) (lf 3691405331) (lf 119311307415701) (lf 1153060608667254972)) (node (lf 10403111059) (lf 16845856923) (lf 122610177982670) (lf 3244331)) (node (lf 55528894308389) (lf 47834058006599) (lf 62129722662989) (lf 3318163)) (node (lf 1532077) (lf 15906480325) (lf 1666398938913718322) (lf 116560447045686))) (node (node (lf 79187223900077411688054791) (lf 99517816152213) (lf 135804653068487) (lf 3227907)) (node (lf 3556941829) (lf 139100905971885) (lf 128108474179749) (lf 3424567)) (node (lf 1026919682631049348) (lf 118211393151111) (lf 139104127590605) (lf 3539303)) (node (lf 11611185293) (lf 14966989007) (lf 16577781943) (lf 1753174))) (node (node (lf 4899020805) (lf 101717107957911) (lf 6376104027) (lf 3293453)) (node (lf 12282159251) (lf 17248526513) (lf 9076870068535266394310) (lf 3342663)) (node (lf 127005875314855) (lf 119310502125705) (lf 132507191861423) (lf 3506547)) (node (lf 11879702695) (lf 132505178579145) (lf 1153058409375531192) (lf 11879702695))) (node (node (lf 1695887) (lf 136901614297257) (lf 6241869909) (lf 3227941)) (node (lf 221205) (lf 11953868503918762827780) (lf 136905372803301) (lf 3342675)) (node (lf 1333091880732491784) (lf 1794253) (lf 141303419363505) (lf 3473789)) (node (lf 132503030849705) (lf 14698602707) (lf 1711436586065690684) (lf 132503030849705))))) (node (node (node (node (lf 141838207991812) (lf 1450157) (lf 51132995625029) (lf 141304224768221)) (node (lf 114358739894408) (lf 1116994424628740264) (lf 8389369933) (lf 3260711)) (node (lf 761877) (lf 125908377215173) (lf 128108474212521) (lf 3490133)) (node (lf 6789194545579406164104) (lf 6241787981) (lf 9445818464107210014896) (lf 3408255))) (node (node (lf 11074117765) (lf 12550856883) (lf 990909030104334484) (lf 210014909087806)) (node (lf 172051) (lf 8389107771) (lf 15436906723) (lf 3178801)) (node (lf 10773348927599370608644) (lf 56630687948871) (lf 68726792429645) (lf 3375461)) (node (lf 4094042157) (lf 1695823) (lf 2056419) (lf 136351656640566))) (node (node (lf 11208351879) (lf 828761849185206420) (lf 9076798002144061472918) (lf 3326211)) (node (lf 98966046916740) (lf 12819325111) (lf 1062975421309026468) (lf 3211583)) (node (lf 56628540153895) (lf 1035945575865442438) (lf 1957999) (lf 3285391)) (node (lf 8707709976289488437388) (lf 16040845519) (lf 3080313) (lf 1884262))) (node (node (lf 110512261111943) (lf 7010591510958326464662) (lf 104576584825608357357961242) (lf 3326231)) (node (lf 14429905047) (lf 140750240579760) (lf 9076870067985174806694) (lf 3490121)) (node (lf 127005875298439) (lf 8560262142083443769540) (lf 1974385) (lf 3424633)) (node (lf 16040452263) (lf 1728595) (lf 1007707) (lf 16040452263)))) (node (node (node (lf 9798992004) (lf 16174686377) (lf 1531270608053633044) (lf 141304224653501)) (node (lf 1204243) (lf 4228341787) (lf 138553297944780) (lf 3408169)) (node (lf 122058542629014) (lf 117111747289221) (lf 136904835670185) (lf 3424599)) (node (lf 8560118009301034123400) (lf 7315628109) (lf 9445818463007429755056) (lf 117659019165736))) (node (node (lf 13221798021) (lf 1482805) (lf 52232641372183) (lf 17249050873)) (node (lf 46732801122323) (lf 8389107757) (lf 59930162274341) (lf 3391797)) (node (lf 99517145063557) (lf 118211393167559) (lf 13429788191944442740780) (lf 3506533)) (node (lf 7315365933) (lf 6375989319) (lf 1859763) (lf 125357748158536))) (node (node (lf 13356032135) (lf 34638307680295) (lf 136903762043081) (lf 3514795)) (node (lf 5838659603) (lf 1564847) (lf 61029808136231) (lf 3178821)) (node (lf 10846928735012546469894) (lf 1477224663142154308) (lf 7584211023) (lf 3441009)) (node (lf 7449485359) (lf 62127843434569) (lf 136905775325369) (lf 126459138850916))) (node (node (lf 13490266249) (lf 9076653869361651826838) (lf 16846151899) (lf 3490073)) (node (lf 1543675913) (lf 46734412161093) (lf 128108608659625) (lf 3293515)) (node (lf 1384489) (lf 8560262142083443769480) (lf 62129722499121) (lf 3539321)) (node (lf 1450033) (lf 6107619411) (lf 16980598971) (lf 1450033)))) (node (node (node (lf 4630585349) (lf 3959857203) (lf 121510330785941) (lf 1153060609606910140)) (node (lf 10403094675) (lf 16845873339) (lf 1576312102422495310) (lf 3522857)) (node (lf 29140078370853) (lf 1026932878649892996) (lf 9150666052578913616040) (lf 3440987)) (node (lf 483375) (lf 14832771277) (lf 811091) (lf 1474612))) (node (node (lf 2617434119) (lf 1387141674136125460) (lf 1540282755446259734) (lf 3162371)) (node (lf 3556941829) (lf 12685058221) (lf 1603340847750348836) (lf 3522869)) (node (lf 125906229436549) (lf 118210990497927) (lf 139104396091597) (lf 3424615)) (node (lf 11879686285) (lf 7449731087) (lf 16712130775) (lf 126458065109076))) (node (node (lf 4899020807) (lf 1396146124410372118) (lf 136354006221000) (lf 3227913)) (node (lf 47832446984211) (lf 12819308721) (lf 1612349146650951718) (lf 3211591)) (node (lf 96218610196615) (lf 114912455614661) (lf 13503521126143398363182) (lf 3539313)) (node (lf 4228243471) (lf 132505178595529) (lf 1153058410315186360) (lf 4228243471))) (node (node (lf 148439304617999) (lf 136901614297269) (lf 9224371956933029675162) (lf 3522845)) (node (lf 12550627475) (lf 55530236715013) (lf 136904835915977) (lf 3178833)) (node (lf 1333091880732508196) (lf 745551) (lf 1657386792527724592) (lf 3391869)) (node (lf 1369155862660497452) (lf 14430150867) (lf 68727732019293) (lf 1369155862660497452)))) (node (node (node (lf 9463472261) (lf 11289668611578937106450) (lf 121510330671253) (lf 8255299647)) (node (lf 14161207443) (lf 9224227824150620029082) (lf 1859683) (lf 3260715)) (node (lf 55528088969221) (lf 56630151028807) (lf 62129722662957) (lf 3342687)) (node (lf 1532079) (lf 13758931085) (lf 2056439) (lf 117659958689846))) (node (node (lf 9597689991) (lf 103916265447589) (lf 9076798002144061571270) (lf 3252619)) (node (lf 5704687637) (lf 1564735) (lf 130307497435301) (lf 3473719)) (node (lf 1368103) (lf 127007486173319) (lf 139104127590573) (lf 3178861)) (node (lf 15906218149) (lf 16040730831) (lf 16577650871) (lf 125358687682646))) (node (node (lf 4899282953) (lf 105015777091751) (lf 8255152219) (lf 3211535)) (node (lf 14429642899) (lf 17248493745) (lf 9076870068535266394278) (lf 3375433)) (node (lf 127004935774343) (lf 119311039013061) (lf 131407143362735) (lf 3539315)) (node (lf 12819243183) (lf 14027432137) (lf 2056315) (lf 12819243183))) (node (node (lf 13892968591) (lf 12416622761) (lf 8389369947) (lf 3309861)) (node (lf 499739) (lf 11953940561512800755716) (lf 132506789388489) (lf 3375445)) (node (lf 101716168335525) (lf 1794255) (lf 141303419347153) (lf 3506557)) (node (lf 1450159) (lf 14430134419) (lf 1711436586065559612) (lf 1450159))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9ba3eac3210861 0x9aa133c2670b4a 0x1784314426f8442 0x1f661f484328faf) (w 0x1f6e2fd85930815 0x1ca23eec5930c51 0x1f863a687df8ef2 0x1f8e10a80bb046d)) (q (w 0x1ae23f2c7850e15 0x1de43bb47e78f0a 0xb0c0a082528fd3 0x19e434e81250332) (w 0x18dc31e86390c7e 0x16bc26f47eb800e 0x152431347ed8b4a 0x1fc63f286688fdf))) (q (q (w 0x9523f9c59b0865 0xfa420647f5842a 0x1fe63c287828fef 0x110622085a3088d) (w 0x111e06283090849 0x15c42fd87e90e99 0x1fee05982368e9b 0x1ff6114822701f5)) (q (w 0x1f32343c7470d0d 0x167c30a47ff8c5e 0xb2416781a09003 0x201625084d09007) (w 0x171c3c187850ec5 0x1c2c3c286fe900f 0x202e3b986ea9013 0x1672406c809081d)))) (q (q (q (w 0x1ac23acc6530eb2 0x1d4c388480f8ed2 0x1f9c35648118e72 0x205628785dc9027) (w 0x1c0240bc5970969 0xc1c1b648198ef2 0x207619a84e29037 0x111240fc5bf04d5)) (q (w 0x17843124821866a 0x209600982389047 0x8e2413c7690e05 0x20a6383864f0d6a) (w 0x10c4415c5930c49 0x20be1818420905b 0x192c418c7650b91 0xfa420787011067))) (q (q (w 0x20de19b8440906b 0x177241cc5ef053d 0x1694122483b8a12 0x20fe10181a0907b) (w 0x8e4419c8330d5d 0x74c1294841842a 0x1ae412941d383ae 0x1ae610a823883af)) (q (w 0x1872421c7850e95 0x191433248458a62 0x19962d586168c8b 0x1bba33ac64f0ce9) (w 0x6641bc86a10e3a 0x30c1128244908f 0xecc1db882c9093 0xede10782e28767))))) (q (q (q (q (w 0x1a8a416c2b90c31 0x1d92351c1990c92 0x99a425c6af0ef2 0x9aa426c2cd02b6) (w 0x166425a484f8452 0x214e2f781a090a3 0x199a42ac5490c55 0x6cc0d046678c92)) (q (w 0x21663bc86ae90af 0x1ad242dc5370c39 0x103a42ec7070e42 0x1d4c38248299052) (w 0x12d4207885f8e5a 0x218e19b844490c3 0x21960ae85bd09c9 0x1c1a433c15504cd))) (q (q (w 0xa0c2eb48698e42 0x21b6107819090d7 0x1d9a437c5190c39 0x20643b248718ed2) (w 0x21d63c2873290e7 0x103a43bc5950c51 0x1a840cc48798b36 0x1e0e42187828d43)) (q (w 0x13ec421c15f031d 0x1434107818e90f7 0x203e407877a90fb 0x17fa43fc7690ef5) (w 0x17842fe4881901e 0x221623c85fe9107 0x1272443c39d0a89 0x44c08683c108e2)))) (q (q (q (w 0x222618384c488e3 0x8da445c5f10b65 0x202c3a2488d8b36 0x1c3a3a2c55706f2) (w 0x1c3e21887890ed2 0x1af63c487690d79 0x1a74447c7610c79 0x6fc2a24891800e)) (q (w 0x642449c4c1098a 0x22562a281b9037e 0x1a4244bc2bd0341 0x225a348c74f0ed2) (w 0x223c3764897856a 0x224a447c379000e 0x85411a48998626 0x22763b086ec9137))) (q (q (w 0x1b8244fc5910965 0x75a450c7010ef2 0x14f426041d78ca6 0x228e29e84c28ca7) (w 0x94a452c59904a5 0x47425a48a7842a 0x191e32486469153 0x221a324c2250145)) (q (w 0x64426281b90b02 0x160614181310986 0x1ca420585970961 0x16ca394c64b0e02) (w 0x1c843894887844e 0x5da455c6c10e27 0x89c0d048ad823a 0x22c62f085fa915f)))))) (q (q (q (q (q (w 0x16ca459c597081d 0x2fc20648b58bda 0x22e608e84b6916f 0x95a45dc44d0ba9) (w 0x1c8437348ab9156 0x19c63288670917b 0x102a45fc05f06a5 0x209c3bd48c185e6)) (q (w 0xbb42fd84111187 0x231626184c50a32 0x1c1c2ff85930819 0x1ad4326864f0ef6) (w 0x18f4003464f8d62 0xa843f1463d8c7e 0x1934381840c8c7f 0x17fc11b877b0b36))) (q (q (w 0x774171464d8c9e 0x166c20646b183c6 0x222a383c2390e07 0x17c1a8488b87fa) (w 0x1e8c179879a918f 0x232e1c685fa9193 0x58c457c8af04d5 0x233e05a8410919b)) (q (w 0x90a468c0a50821 0x194434b48d38442 0x1b0e32886c28d2f 0x1ae246ac1590341) (w 0x194435b48d78176 0xbec17a87ae8ca3 0x2246448819891b3 0x8da46dc5190bf5)))) (q (q (q (w 0x1a740cc464f8c9e 0x17ec461840c8d3b 0x10342c985fa91bb 0x23862c884b091bf) (w 0x682376c6ed06f1 0x164c2ff48e38562 0x192c38087770816 0x1c063a987508c97)) (q (w 0x1abe35787790cd5 0x9123a8c02b0489 0x2ec11c47778376 0x1b963a986e491cb) (w 0x9ba473c27711a5 0x14fc26148e984ee 0x18e431b800691d7 0x18e63f286ac8c6f))) (q (q (w 0x10d2349c7530d25 0xa8417047f18fe2 0x23be455843491db 0xa7a478c65111c9) (w 0x85412b48f3844e 0x23de22885da91eb 0x23e621a859b04ad 0x5e247dc3130989)) (q (w 0x124422148fd823a 0x24062ca85fe91ff 0x23f2481c0cb0225 0x8a42d9490580be) (w 0x1784300490787f6 0x24263c2868c8c03 0x193e15680bf0c9d 0x242e259885f0819))))) (q (q (q (q (w 0xa6e14e829b0b65 0xa7629182ab0bf9 0x202e1bc880b0e31 0x238a486c29b01f5) (w 0x1e0c2b948e3856e 0x204c11b47838c4a 0x243e1ce84c29027 0x5ea488c2ed0851)) (q (w 0x146426146918d22 0x245601183709227 0x193a48bc3f70849 0x1e14393464f890a) (w 0xab4242864c9233 0x246e2cc84b28c9b 0x1adc395891d8472 0x1e043bd86cd0ed2))) (q (q (w 0x247e46185fe8d6f 0xab405f84850fee 0x248e22685da9243 0x249619d833108a5) (w 0x1342493c05f02f5 0x238a494c4350b2e 0x24ae17482e503fe 0x2d4496c4850fed)) (q (w 0x185c25d8242925f 0x17742ec859f0b4a 0x16ac0d982429263 0x1032499c1b90c2e) (w 0x247e2f08485123e 0x189249ac07b0115 0x121420649378a92 0x24ee3b487889273)))) (q (q (q (w 0x16d427584a509c5 0x22864508354927b 0x1d46110875111cd 0x205e1798817081d) (w 0x17ea49fc0e1001d 0x250e25889418b22 0x10324a2c0b5123d 0x131a4a3c7d91012)) (q (w 0x140c2ed494985da 0x88c09d82429297 0x13c136494d833a 0xf0c2b1494f809a) (w 0x154c2aa884692a3 0x255625284de92a7 0x1d3a4abc4f70bb5 0x202421a474f8ed2))) (q (q (w 0x1fde1f483210fee 0x15ca4acc54909a1 0x1644268495b8a92 0x1cae3b4872a92bb) (w 0x1cda42fc85f0961 0x824401493b9276 0x1ce24afc2e505d6 0x242439947398ea6)) (q (w 0x242628d85fc8e67 0x1cb24b0c0cb04d9 0x11e4214472d8ea6 0x16d427585da92c7) (w 0x1b8e3a786e292cb 0x238c40181dd05d1 0x81c401474f856e 0x7b24b3c2e505d6))))))) (q (q (q (q (q (q (w 0x1d3c40181ff00f6 0x1d3e4b382b711c6 0xb1c16582090341 0x138a4b4c2e505d6) (w 0x9a24b5c13f0636 0x21fc3b3496d82c6 0x17843b3c5c30bfe 0x25be3f2876290ff)) (q (w 0x10ca4b8c48510fd 0x25be1f485c312de 0x1f5a4b9c2c70341 0xbb425a4975900e) (w 0x170c439840c92ef 0x14c430b487387d2 0x12d448c870a92f3 0x128419082f3086a))) (q (q (w 0x215e0ef88568e17 0x215a48cc04509c5 0xbac122824b0446 0x1c84373835290af) (w 0x24d616e89348dcf 0x91a4bdc5af0485 0xe8c03a497d8b5e 0x191e323800692ff)) (q (w 0x129427485bb09c5 0x260e10088e29303 0x238a4c2c16704d9 0x261e17582e90596) (w 0x22a4c4c32109ad 0x12142ff498b80f2 0x263e09b8246931b 0x9b24c8c1e704d1)))) (q (q (q (w 0x264e110826f03c6 0x134a371c6e306a5 0x16f44b649958942 0x9be2de826e932f) (w 0x91a4ccc7630b85 0xafc13347778eee 0xafc134499b827e 0x267e25084d4933b)) (q (w 0x1f41e549a18642 0x2696183813a9347 0x247a4d3c247084a 0xba248fc0b507d2) (w 0x12c13449a99006 0x1cde3b487369357 0x1da629983050981 0x26b615d82b30341))) (q (q (w 0x13724d7c0bf1271 0xfa44a349b1894a 0x26ce1668266928f 0x1852490c5e11241) (w 0x227436844b98972 0x25a244ec2ff06f2 0xbaa4c3c9871306 0x131a4dac2b70412)) (q (w 0x215c17249b78b4e 0x6f409d48578572 0x16e447449b9804e 0x22ee2db88ba91d3) (w 0x2132491c5b71245 0x19c43d484d81c6 0x1d4613b875090f7 0x233215ec2bd1265))))) (q (q (q (q (w 0x2fc32648cd8b7a 0xece24a83b28c9b 0x1a321c643000d 0x1904003463b8c76) (w 0xf632a803c800f 0x662049c6610125 0x1a6c0cc46418d32 0x66634f81988cab)) (q (w 0x87a0edc6a503b5 0x1b14148421f8d56 0x198637483788523 0xde234cc6eb06f1) (w 0x1bc41bc469b8dde 0xe4e379839286f3 0xfd21dcc6f50771 0x1bf41fa469f8df6))) (q (q (w 0x119e38b846687eb 0x128a352c7250945 0x1d6c2ce44a38e46 0x1b163af859c8d57) (w 0xee22cec75d0b39 0x1de404943b98f0a 0xa463bc82908127 0x76a355c7790d55)) (q (w 0x1c8433741db8ea6 0xe4e39083928cdf 0x1a0233bc6cd0ced 0x1dc432046818ee2) (w 0x19863b886608c83 0x18ea33dc7730cf5 0x1dcc32a463b8ee6 0x1a663b986988cab)))) (q (q (q (w 0x195a251c7730945 0x1d8433e46578ec2 0x1a163b086848cfb 0x1b62366c7610da1) (w 0x1d1c00346d18ec2 0x6663a38198800f 0x1b4a32ec71d0cb9 0x1c7436d46d38e3a)) (q (w 0x1b6e38e871a8db3 0x1a6a321c71d0c85 0x1b2c345469b8e3a 0x196636586588d17) (w 0x99a365c2791099 0x14142c046e9919a 0x1bae08e891c8b03 0x1bbe08e88510469))) (q (q (w 0x1bc610c82171121 0x1bce11d82370236 0x1bbe42c87df0ddd 0x1cac37ac91b0469) (w 0x17f43c0877b0ca2 0x138a37dc11d0a36 0x1c5e0ae86fd8b7a 0x1c6e2e2884b046d)) (q (w 0xe34423471d842a 0x1c8625984b50352 0x10dc1f883230c79 0x4bc12347238866) (w 0x1acc39684b28e4b 0x47437d82350b22 0x81c4b947478a36 0x1d4e17582e503fe)))))) (q (q (q (q (q (w 0x109a3adc2cb05d1 0x16543a3475d85da 0x84c12a46fb8df6 0x1d7e1e6808c8e8f) (w 0x88c3b0c02b0485 0x77c0d08771929a 0x215c17582e5057a 0x1de636782fc8ee7)) (q (w 0x1f7c3f489410965 0xfb41f5888e8f0b 0x92c08a84b49097 0x104420580a50b2e) (w 0x215e0df8542909b 0x213640c87df1099 0x186412183a110ad 0x23362cf85a50c2e))) (q (q (w 0x216440c8879046d 0x18640dc88529237 0x11342ec48538c3a 0x524448491d8b6e) (w 0xae43b949338286 0xac0df813a8ee7 0x18642d58243048a 0x1dc412249418c3a)) (q (w 0x7fc0d047718446 0x33431e494d840e 0x26ee15f82e092e7 0x12842a4814709a5) (w 0x26fe0a38994937b 0x28e1ff80df0145 0x1e06d80070cc5 0x29407687470491)))) (q (q (q (w 0x1a6c3a0852e8cc7 0x270610e82548e8f 0xb3413549c3819a 0x88413980e7138b) (w 0x1a4c3b549c78b7e 0x234a2e6c5cd1393 0xe842a149cb84e6 0x166c12a49cd8c2e)) (q (w 0x27462f78618939f 0xda24e9c39f00e9 0x122c41749d58666 0x275e0628422905f) (w 0x25624ecc0a70c85 0x165412949598942 0x27760a2825693b7 0xb124c5c0651315))) (q (q (w 0x9cc17049df8bd2 0x278e139826a93c3 0x25ca4f0c2cd13c1 0x39441b497381a2) (w 0x27962f08908906f 0x108a4f3c2bf05cd 0x39443149e98896 0xa9c2f285fe90c7)) (q (w 0x27b629188b093d7 0x22c24f7c7e91161 0x3a449f49f18a36 0x7340e78626927f) (w 0x7340e7862a93e7 0x198439f852c93eb 0x72c4ed89f293ef 0x190435349db839a))))) (q (q (q (q (w 0x1bda0fbc1f713f3 0xb0412946f78cc2 0x16ec19a843e93f7 0x27fe0d4852c93fb) (w 0x9124fdc21b13f5 0x110a500c22104e6 0x95a501c3f70896 0x734129417582ea)) (q (w 0x149c17c8728940b 0x149c1c289428e53 0x281e01c84d49287 0x28260e781cb1329) (w 0x12cc505c72d0ed5 0x212a506c4a10b92 0x283e206841105f2 0x2802508c3b509a1))) (q (q (w 0xdc5034a138572 0x285625084b0940f 0x234e13982b911a5 0x285e1c5838f096d) (w 0x200a4f4c3f713d1 0x16ac30c4a198a72 0x287615c8a1b8492 0x12c250fc5e90c51)) (q (w 0xcd426e4a21871e 0x28961fb84269447 0x12ca513c3e306d5 0x69c2fe4a29893e) (w 0x23842fe4a2b8a52 0x278e11089e2945b 0x28aa517c02f001d 0x4ea515c529113e)))) (q (q (q (w 0x640bc4a318a72 0x47c02d817c9467 0xfdc2258820946b 0x28de0b982569043) (w 0x3a51cc5bf13c5 0x17340bd4a3b818a 0x172c4e4817c8b9b 0x28fe45e876c947b)) (q (w 0x12da520c5cb06aa 0x17a43134a43822a 0x10941cd848e948b 0x172439c876a948f) (w 0x156419d83ca9493 0xf2e24d807d07b6 0x14aa525c13f04e1 0x155a526c69b0e82))) (q (q (w 0x58c26f45578e92 0xb3417147498ab6 0x1ddc4d34a4f84e6 0x269e22382250186) (w 0xd42528c3eb0815 0x51c0bc4a5385ee 0x295e10882e694ab 0x12844df83b109a9)) (q (w 0xfdc4fe4a59828e 0xe6c18b49fd8896 0x30c52dc423084a 0xdfc2474a5d8016) (w 0x29862f7861694bf 0x68444b85390c2d 0x75e0eb868c94c7 0x29961fb844d0845)))))))) (q (q (q (q (q (q (q (w 0x238a533c3bb07c9 0x259c3a7892b03d2 0x82410081a08e9f 0x29a618d84489257) (w 0x192e42682a10c95 0x12c2426c32f0701 0x30c0074a6b870a 0x29be1fb844694db)) (q (w 0x138c26e81e702d1 0xdbc012836694e3 0xc6618c836694e7 0x91253ac0c30849) (w 0x5c42b947618ec2 0x1c0453bc4b3132a 0x29ee1ff800e94f3 0x25b253ec07b0111))) (q (q (w 0x107c12442d385a6 0x1d84518824292db 0x28c62cf85a50c2e 0x29de250854914ed) (w 0x24e253fc3bf0ac5 0xe7418b4a81816a 0x2a1601d832a9507 0x1cbe39788690815)) (q (w 0x25cc543c14d04ad 0x2a26350869d0c86 0x2a2e1d683a909a1 0x2a36045801f0111) (w 0x1042547c15504d1 0x1772548c2fb0172 0x114441d4a938c66 0x22c00f80749077)))) (q (q (q (w 0x32c133401f8112 0x15242f0874c952b 0x15242f087828e9b 0x2a5e29886148f07) (w 0xacc4d6892b0eb5 0x192c4184a9992d2 0x16f44c2464b85e6 0xa5614a80fa9063)) (q (w 0x1322442c2a11109 0x10c48c49858a32 0x2a663188a989233 0xd1254dc62f0bb1) (w 0x134254ec4430782 0x20da54fc54b063e 0x28c44664aa18922 0x269618489a49463))) (q (q (w 0x2a8e31b86cf05fd 0x2a9612387770275 0x130a553c53f0c35 0x175a554c535026a) (w 0x13c42eb4aab8b6a 0x12942614aad8b6a 0x2ac627e85d6955f 0x2ace27584a50981)) (q (w 0x11124c8c1e91321 0x59c49e4ab587ee 0x16e44d588e8956f 0x18b455849ab8442) (w 0x2aee1e6858a9573 0x5aa467c2f3119d 0x13ac2eb4abd8096 0x18bc48e4abf8b6a))))) (q (q (q (q (w 0x2b0e2a786249583 0x2b1606780d30c8d 0x2b1e37683790e46 0xc741d9c3b30771) (w 0xee63fc87e50a9e 0x10dc564c81109a1 0x14c44008ab89597 0x2b3640884d49003)) (q (w 0x176a567c3f70841 0x255a568c503089e 0xbcc4304957889e 0x25341704ad38942) (w 0x1f9443a892895ab 0x2b5e36f83529253 0x2b6613380470225 0x104256dc93b0c4d))) (q (q (w 0x12842594add85e6 0x2b86403862695bf 0x11842064ae38bc2 0x35421a4ae588ba) (w 0x282e50585c295cf 0x171c574c7e70ec5 0x16ca576c25515d7 0x85411b4aef894a)) (q (w 0x1aec2f086aa95e3 0x1084016842295e7 0x1afc39c84d495eb 0x9141128a2e95ef) (w 0x20b257cc4270496 0x217411b4afb8c5e 0x20d605f883490bb 0x288a57ec33109b9)))) (q (q (q (w 0x28fc1a84aff8b76 0x16ec2224a3f8b8e 0x2c0e0df81389603 0x2c16098827f0495) (w 0x1092583c4bf084d 0x29cc18c4b09860e 0x29ce059871a8633 0x1cc2585c3070991)) (q (w 0xf042224b0d8ca2 0x113422143c18886 0xa041224b0f8b6e 0x2c4e2da85d49623) (w 0xe6c2124b1589ee 0x291c2114b178846 0x2c6649d84d0948f 0x24da58dc2bf05d1))) (q (q (w 0x20644974b1d9632 0x16d427885d4963f 0x2c4e2758b129643 0x2c8e21f804d0885) (w 0x2c96072833d0881 0x16dc1fb844d1645 0x2ca60728448964f 0x15c2595c5310985)) (q (w 0x130a3f0c4b10fc2 0x340634b2d847e 0x112c4174b2f8012 0x1654576482f87ee) (w 0xcf619e844895db 0x11d62f7847501f5 0x163a598c54915c5 0x14c45304b33841e)))))) (q (q (q (q (q (w 0x2cd625284c494c3 0x176a59bc1c30a89 0x17843264b3989f2 0x16dc22785d88c9b) (w 0x183c016824a9677 0x131426188a3062a 0x228e14181311246 0x173e2d285cf0489)) (q (w 0x161a59ec2810bad 0x8545394b3f877e 0x13fc183836694e7 0x2b3a5a0c32f07ae) (w 0xafc1384acf860e 0x2d161fe84429687 0x13025a3c2ad10fd 0x2c0c2604b498b5a))) (q (q (w 0x2d2e2d68b03898a 0x1aaa5a6c5bf04e1 0x18b42eb42338466 0x2d460ae826c969f) (w 0x13125a9c0f7053d 0x1fcc12b4b55883a 0x110c1a08a7a96af 0x158a53dc5bb0882)) (q (w 0x88c1214b5983c2 0x7e441f4b5b8262 0x2d762de8268907f 0x2684190817306a1) (w 0x20862dd882096bf 0x211a443c5bd110d 0x4e25b0c2c10586 0x13040dd8b63805e)))) (q (q (q (w 0x18542d384c316cb 0x2d9e3168531108a 0x268a5b4c4a50e2d 0x1fcc12a49a387b2) (w 0x1bc6378823696d7 0x1c2a5b4c4ef16d1 0xb2c547470b87d2 0x109c23c887e96db)) (q (w 0x1c96062872496df 0x109a537c44b14dd 0x58c4aa497792ee 0x20ae415843292ab) (w 0x95a5b8c5b1048d 0x10ca574c5c915d2 0x112c58448ab9156 0x12945114b7387ee))) (q (q (w 0x2dd61c6834e9447 0xc5235ec6bd0c4d 0x16a42244b77873a 0x2dee43a84d296f3) (w 0x24da5bec0a51189 0xd642624b7f8922 0x171c4e481789703 0x269e1fd89a69393)) (q (w 0x2d6e13f82b116b5 0x2e0e26f83c30685 0x1c5a5c2c307084d 0xe642604b879706) (w 0x2e2e11382689713 0x2e362dc827d0bb5 0x150a437c2a110dd 0x24421d1c3a3038a))))) (q (q (q (q (w 0x194439e4911814a 0x25562de8954971f 0x161c2c783bf0ac9 0x2bae57588a69723) (w 0x24da5c9c02f0629 0x9dc4d54b959276 0x2c3e1fb8b0e9357 0xb4a567c44b159d)) (q (w 0x16d44ab42d38b7a 0x2bbe2da8aee92af 0x2d02400c62d1001 0x12043944b418896) (w 0x261e13989868e53 0x297a515c1a51455 0x12541dc4a5f86f6 0x228e28288a28773))) (q (q (w 0x138627085a109c9 0x2d9a272c3fb14b9 0xe1c4a14a5d89fa 0xee61e783b89287) (w 0x234a5b3c11d1081 0x12844544b978252 0x276605889d89153 0x187450d85a9160d)) (q (w 0x282c4544b078c32 0x172448d87649417 0x24450388909733 0x8e411a81cd0512) (w 0x1944453825702ee 0x51c10a86c30d2e 0x5dc0d382349737 0x85434b86511736)))) (q (q (q (w 0x75c0bb4b9b828e 0x26fc0a38a0903b2 0x281c048864283af 0x8e425a82570036) (w 0x1a3442c87df0fce 0x47425082150d1e 0x20945cd4a09828e 0x1b12412c2150ca2)) (q (w 0x190c17e85e307da 0xd341c6856b13fe 0x12d42598721002e 0x5dc01a88250e62) (w 0x1b4c39f8a0902f2 0x135452c86a10c82 0x8540eb84a1028e 0x1b120ebc9bf023a))) (q (q (w 0x1b12390c5eb07e6 0x1b342f282fd1096 0x27fe1c686ed13ee 0x1b1431b83eb0ef1) (w 0x75c4ff85eb0e42 0xd341c6856b0352 0x209439884b50966 0xd40bb89bf14b2)) (q (w 0x12840a384d502f2 0x1b1635287588bd7 0x175a390c1230471 0x163a412c5b904fa) (w 0x2d3a105c5390416 0x1f945ab49ff8a16 0xe6c5c94a098fce 0xfc4067843494b3))))))) (q (q (q (q (q (q (w 0x12d25cdc3211727 0x1fda586c239161a 0xa2c12947f781aa 0x229426942538512) (w 0x2e760e781cd114b 0x12f601784bd062d 0x12845cfc32109a1 0x2e8e06a80f29743)) (q (w 0x10c40678327111d 0xc8421a4ba58fb2 0xbc428e84b0974f 0x3145364ba98b2e) (w 0x35c10e82569757 0x2ebe0d28126975b 0x3542e28a090ec5 0x227e44f89089763))) (q (q (w 0x103420882f51095 0x99a5d9c5f90a42 0x15d25dac2cd04f2 0x2b0a5dbc1cb03aa) (w 0x1f7c3754ac38b26 0x1dbc3b286511773 0x2ef605d8bbb8b92 0x211a34fc4610d3d)) (q (w 0x12d4259838d0a3e 0x179c2498624977f 0x2f0e57686269783 0x211a36ec6dd0659) (w 0x17525e2c493092a 0x2e325e3c5b70c5a 0x1a240a84bc98a0a 0x13b45114bcb8c86)))) (q (q (q (w 0x135619284d49447 0x137a5e6c7ed04d9 0x2f3e252815d09de 0x2f460df81b30b11) (w 0x2f4e09286430cfd 0x2f5634e8685029d 0x2f5e287844f1719 0x21d412b859909a5)) (q (w 0x1dbc3b186c317b3 0xb0c35e88a697b7 0x110a35ec14b0aaa 0x2f761ff85bf01c2) (w 0x185c30e85ed0919 0x2f8608e823897bf 0x2f8e0c780230311 0x2f96050847301f5))) (q (q (w 0x8d411b801917a5 0x70c0dc82e697a7 0x18941d5857097cf 0x1c043b187f90a9e) (w 0xbbc4474be98ed6 0x2d462de8b5097d7 0x109a392c2750e49 0x35412a4bed818a)) (q (w 0x20643834bef842a 0x1c1e3b787650ca2 0x16f45e74bf18b86 0x2fd6022834297e7) (w 0x5f25fbc2ad0e39 0x1b441964bf9823a 0xd045944bfb8dda 0x2ff62d287609653))))) (q (q (q (q (w 0x189a5ffc147114d 0x17843f74c0192a6 0x300e05d80f28fdf 0x2b42602c6f707a5) (w 0x148c4234ad18b6e 0x30260a3817a980f 0x8d416081af03ad 0x1f9c42c821517fe)) (q (w 0x1f7c259868d10ea 0x75e250811d0d1e 0x2af61348abd04d5 0x5da5ffc62304b1) (w 0xc841a74c0b83ae 0x303e059823a981b 0xc6c2704c11823a 0x305606a8a089827))) (q (q (w 0x1b7260bc05f0b99 0xb418a46dd8c8e 0x130c5b184c09833 0x306e1f886aa96c7) (w 0x3a60ec6210d55 0x2b9a60fc02d012e 0x1dbc36180d5139e 0x12ca4e7c7630fca)) (q (w 0x302a610c1ab035e 0x24ca605c147023a 0x1a72611c2170432 0x11ec2fd4c258cfa) (w 0x16941214c278bc6 0x30ae02f817c9853 0xd1254ac2bf1529 0x15344234c2d809e)))) (q (q (q (w 0x30c615686fa985f 0x2b7c619c17109a5 0x29e261ac7df0e6e 0x1dec3be88750e56) (w 0x25623bec4a10eea 0x14744234a798642 0x1c3c49b4c378a3e 0x165c39b8b9e8e1f)) (q (w 0x152449b870f0f12 0x47411a470f8642 0x1260248344846b 0x1a7261cc2f3081d) (w 0xac09c4c3b92e6 0x27ee4fd81f6987b 0x30fe05d82f31235 0x10c2528c47b14a1))) (q (q (w 0x310619083ef0926 0xf52621c6410e7d 0x2ac07943d58dee 0x47c17d84b48def) (w 0x524194899e988b 0x311e24a8378933f 0x10c25ccc0bb1731 0x17f2624c3a91586)) (q (w 0x153c2ba4c4b8212 0x17c1aa4c4d8756 0x31461538846989f 0x18f2629c1d102f5) (w 0x17ea62ac69d028a 0x18f262bc5e308ba 0xa942fe4c5980b6 0x154434e4c5b8bca)))))) (q (q (q (q (q (w 0x317e0d3884698bb 0x15c2630c5e1126d 0x31962ba8c638352 0x195e376865700c1) (w 0x35401a803311f1 0x172c58f876491f3 0x319e32a8682963f 0x14842fd83870ae1)) (q (w 0x1dac38087650fd2 0x319e633815098d3 0x31ae11d81170de5 0x962636c13f09ad) (w 0x16442694c6f827e 0x31ce2a4893718e3 0x22a63ac1070e39 0x76426945838b06))) (q (q (w 0x4f40c54c7783a2 0x31ee1d8857498f3 0x31f602a80d301e5 0xcb401a803b02f5) (w 0x1b5c23e869898ff 0x31fe1f4843118fe 0x10c463f83a918f5 0x28842054c7b87d2)) (q (w 0xc9c5084a2185f2 0xec44114a11974a 0x31fe24a84310763 0xfa431e8a110dd9) (w 0xec2508c8750fca 0x178c3b34c81875e 0x51c5d6888e9907 0xbcc17d88f917f6)))) (q (q (q (w 0x103c5d18ae50716 0x1dbc33886c3081a 0x2b9c1d787651032 0x1f9406a87d907d2) (w 0x21da642c5c90ec6 0x117c3ac821f051a 0x33c3fc822f081a 0x2064250876312de)) (q (w 0x2d41f485c90eca 0x311451086431422 0x20643b183e90942 0x33c2e487650fbe) (w 0x278a146c96f01a6 0x1e842de8c87859a 0xa344b780cb0f8e 0x5f40e58152851b))) (q (q (w 0xac0644c8982f2 0x10143d08a1311a6 0x322c49c87cc9917 0xa345728a11011e) (w 0x31143b18875133e 0x20643ef84a11442 0x322e1f485c90eca 0x322c05584931421)) (q (w 0x12844cf8c451442 0x1d943ef881907d2 0xa342e4876310ea 0x322e02a80f29443) (w 0xcb2646cac50c8e 0x323436b8435000a 0x12541bc8699158a 0x1d8c3f2876f0ce2))))) (q (q (q (q (w 0xbcc206838b15ca 0x20641f4840f05f6 0x5e234cc5c90eca 0x34c02a84350076) (w 0x288405a8698991f 0x2d4642428d851a 0x195a146c791051a 0xe2c17982fb11f2)) (q (w 0x10342078ba315ca 0x1f641f48ae7075e 0x65410f465781aa 0x117c6448759024e) (w 0xc7456386830cfe 0x18ec32186a500be 0x33c06a8ac51546 0xe2c3f2843101a6))) (q (q (w 0x87e2f285fc832b 0x1e8422fc2b913c1 0x740be81ef0d33 0xc8455189e1802e) (w 0x33c06a876f0d2e 0x1f94218896f01a6 0x1034207838b0ec6 0x17243b2881907d2)) (q (w 0x28844f081949443 0x3543b78697045e 0x1034207876312de 0x17243b2881907d2) (w 0x6541908aa293c3 0x1f9421880d3019e 0x9cc4d941958716 0x4fc4968a218f52)))) (q (q (q (w 0x65400b801d02f2 0x8bc206840f13c2 0x1d9440c876f0d2e 0xfa44b780d50196) (w 0xa3405a85c90ec6 0x22fc1d58378832b 0x10bc0678ac51546 0x24e434c8a20925b)) (q (w 0x5e40be813f03de 0x3544968017003a 0x22f434b828d0196 0x31f40ca8ae50eda) (w 0x103c1c5876f0ce2 0x1d9440c83e9081a 0x16c44e46998b92 0x10d407983af00be))) (q (q (w 0x103c572838b0d32 0x19c414683e9081a 0x1f943b288190ede 0x2d40ca85c90ec6) (w 0x5e45d7817a832b 0x5c1a6889c851b 0xd3621a80f3075e 0x103c1c587d915ca)) (q (w 0x1e4234cc3e9081a 0xec41bc4195832a 0x2276084823a8763 0x11f40f88ba518f5) (w 0x6bc10b852d0d42 0x2ef408e88e50476 0x194434b82f30f2e 0x1d0c3b587010ede))))))))) (q (q (q (q (q (q (q (q (w 0x1f940678643158a 0xe2c4b780d30ec6 0x20641f4840d081e 0x2b1a296c5c90eca) (w 0x14b4551831d08fa 0x1d8c3f28431019e 0x103c1c5896f01a6 0x1d9440c83e9081a)) (q (w 0xe2c1d840cf8b92 0x103420780cf08f6 0x2b143fc87651032 0x1f941f4843112de) (w 0x33e05a85c90ec6 0x103c00e889d0f2d 0xfa406780b9081a 0x1d9440c876f0ca2))) (q (q (w 0x311a067c1950b92 0x4744728219191a 0x1f94496834c8763 0x103c1c58ae518fa) (w 0x1e5a1a6c3e9081a 0xe2c57286510762 0xd341f4840d081e 0x1d9440c876d117a)) (q (w 0x17243b1876f0ce2 0xd3605a80cf032a 0x32220cac1950f2d 0x19541da868309a2) (w 0x5e40be81cb108e 0x8ec2cc8217034e 0x10bc0be819511ca 0x2e8c079838b003a)))) (q (q (q (w 0x16c206840f15ca 0x33c1a680010172 0x194434b867107d2 0x21d43b288190ede) (w 0x1e44067c5c90ec6 0x3cc01a8060832b 0xde432c8ac5086a 0x1f943b78671092a)) (q (w 0x2b94206838b0ec6 0x2ec20782f305f6 0x17243b2881907d2 0x2b1400e889c80c3) (w 0x31cc4cd8854869b 0x14b60b384e28763 0x196616382cb0341 0x1464521489d84d6))) (q (q (w 0x28ca496c61d1436 0x1a0c644499b8026 0x286e1608a1e93c3 0x287e10a81170fd5) (w 0x287a510c53f098d 0x1e40284a1f823a 0x7cc0f8869c80a3 0x290e1c7852e9467)) (q (w 0x2a8e240847b0dd9 0x2b1608b82a90475 0x1b12563c2190c8d 0x95c12a81470c42) (w 0x2e960a384d68d8b 0x1e845d7c8d30f2d 0x169c2604bbd8f9a 0x31ee27484c0988f))))) (q (q (q (q (w 0x4e206bc0d71381 0x51c19649c18a7e 0x31ee2528c7a990b 0x1d62646c21b0eb1) (w 0x6b4093424f849e 0x17962f28c8c824f 0x99a3acc1ef05c1 0x7445714c8d81c6)) (q (w 0x5bc0674c9183aa 0x20264048ba6819f 0x140409685350985 0x325638085729927) (w 0x20fa64bc38d0ae1 0x326617582e5058e 0xacc4d6883f0eb5 0x13bc59a4c999932))) (q (q (w 0x326e05d8796966b 0x10d264ec2130d55 0x128425a4c9f8646 0x327e06c8c9e9943) (w 0x2cd2651c51b096d 0x8140d04ca58262 0x35434c4ca783fa 0xe2c20746578cae)) (q (w 0x25be06a896e9953 0x12ca655c1bb0c39 0x2da43e24cad822a 0x15342ba4caf8f8e) (w 0x2d442d787169963 0x7440a84cb389f6 0x1e8450987cc996b 0x20643f28656996f)))) (q (q (q (w 0x1d943b186c30ce2 0x32dc32bc5c90ede 0x25c41c4cb9819e 0xae4097800f107e) (w 0x1b2c166822108be 0x32e43d087cd177a 0x195c0ca8b1f016a 0x195e3cb80b5019e)) (q (w 0x1b2e23c85191215 0x61a41ccca7031d 0x20fc0c8490b80a6 0x329e0988b5b0a0e) (w 0x26a265cc2031005 0x32ee15d82b3107e 0x54265ec15b10f9 0xbd45f54cbf83aa))) (q (q (w 0x374071800e97d7 0x33062a8862681c7 0x16f45b48951179d 0x20d641a8656979f) (w 0x2d441ae82271071 0x20e6286815d1966 0x1a62661c5510ae5 0x195c0678061069a)) (q (w 0x124c1c583790812 0x1dbc3288671092a 0x1d8c3f287651032 0x21ca030c8350b92) (w 0x311a067c061016a 0xd3654b85010a62 0x102632a86c70589 0x32ba439c1250471)))))) (q (q (q (q (q (w 0xfa4218831b0642 0x18c41714c4785e6 0xec44d687c9041e 0x32cc16687c710ce) (w 0x32c3e687ad04f2 0x10c418d8835188e 0x1fe43f287d907d2 0x2c7c2e1876310ea)) (q (w 0x33e0ca87a1019e 0x1d620cac1ab0249 0xe1c1a74835857e 0x33c030896e963f) (w 0x1d9440c83e9116e 0xb9a030c6570b86 0x37400740cf9256 0x13e45c184e28caf))) (q (q (w 0x25be4a884de916f 0x1f2a5b6cb6d11c5 0x19645474b8380c2 0x884588877711c6) (w 0x8845b64a8f8b72 0x2db43a880c896db 0x16e42028a8f012a 0x4a44734a8f9706)) (q (w 0x16e45478b6d113a 0x63a547c2211706 0x684102883917ea 0x176c0f489510786) (w 0x99c27c87ed0e2e 0x16e413682270b5e 0x2a3e54787969073 0x23aa555c4f91555)))) (q (q (q (w 0x9d43cc4bf5825a 0x2a3e0308a8f04fa 0x311e24280b511b9 0x156c26f4cb38a36) (w 0x2b365668ae6998b 0x20261f488091181 0x206433787130d31 0x2b5a460c6bb0d82)) (q (w 0x257256bc3b9063a 0x2ddc261495d8a92 0x1cbe39784b4998f 0x622664c48511b9) (w 0x2e820fdc15903f6 0x3542a48ba71022 0x1eb41f487c90f8e 0x142c27c87a10f8a))) (q (q (w 0x101422988118bb6 0x332e5c18a8f0856 0x1fda666c32115cd 0x1e8c3e887cf090a) (w 0x1f1a3e7c0a50f5e 0x1bfc3f287a1199a 0x16d41f482f3081e 0x91c05287cf0f5a)) (q (w 0x2a3c66585a50b6a 0x27cc66147cf9706 0x1fde64f863c8fa3 0x1c9c240847b1421) (w 0x1cbc06980910172 0x12843858ad3096a 0x24617983e90f4a 0x1a2c3138cbf04b5))))) (q (q (q (q (w 0x14a4293837916c2 0x1f6425b831d0926 0x1fe43968c9f15ce 0x1c142cc86c30fca) (w 0x103c43087090dfe 0x35438585e1016a 0x16d408a83e90122 0x354385409185e6)) (q (w 0x45404887a90fa6 0x2a3c0b788110b6a 0x10ac22987cf1706 0x2463e287ad080a) (w 0x96e285862d0bb9 0x1f22345c5b51671 0x12c41a78ba10ad2 0x1c443ef86e50e72))) (q (q (w 0x12841908ae70e1a 0x114c12d868b0f8e 0x10ac20282f30f42 0x2445c18a8f07d2) (w 0x96e0d285728123 0x2463e280910f59 0x1314261802d16ed 0x16842d282470ad3)) (q (w 0x1c2c22985da8e17 0x101404885050262 0x3322048cb830856 0x4a40d0470b8a36) (w 0x1cbe122824b0446 0x1fe42f28b611801 0x125424985290a4e 0x24e44a388dd0dfe)))) (q (q (q (w 0x2aac3e384a1090a 0x17962f083e90c66 0x2d42f2870b0f91 0xfa43e687c50bc2) (w 0x2e0c54787a101aa 0x45405286ca8bcb 0x20f4250861715f6 0xae43e3859f1852)) (q (w 0x1f143178aab0bae 0x2bec2cf85d68d97 0x1b2c2f2470b8c5e 0x2e0c048850f07d2) (w 0x1b2e1b185808bcb 0x1f3e2a6814b09a5 0x329a408c521180d 0x2462f2809100de))) (q (q (w 0x102a2f2c5291789 0x2443cb440b90be 0x20f60ea86268123 0x217e2bb83ad0ae5) (w 0x224a49cc27f0121 0x133c36e4a11862a 0x1fe457386270076 0xa143cc4a8f8fca)) (q (w 0x24603080911272 0x1e6629983050991 0x3312205c2f30815 0x169c2f781a111aa) (w 0xb9429f88029273 0x24840484ad38c2e 0x125401a8bfa9243 0x1c3407987d9086a))))))) (q (q (q (q (q (q (w 0x3ca57dc3e90cd6 0x2dde0698b3980ae 0xdb41b883bb068d 0x301e2a384e09803) (w 0x2b2e24a83271595 0x141c099830b0991 0x193e10a864e993f 0x1f9433788690d31)) (q (w 0x1f8c34cc6ad0d6a 0x33260ae88b6997f 0x32fa665c01d1235 0x16842624cbf81aa) (w 0x32b63958cac999b 0x5b256dcadb1329 0x4fc12b4ccf83ba 0x120423d884699a3))) (q (q (w 0x334e28285da88f7 0x14aa66ac4ad081d 0x1644564452b9886 0x2b2638783210faa) (w 0xb6641f82d91715 0x2e2e35a8869135d 0x3322621c3dd0b1d 0x14144124cc98b72)) (q (w 0x32fe05d8cbe99af 0x175a66cc27d1555 0x114c2ee4cdb8a0a 0x22de2da88b699bb) (w 0x57438b835d031d 0x248649087cc86bb 0xec2603c31b180d 0x139a66fc8750ff2)))) (q (q (q (w 0x19641714ce18686 0x9e4107853919c7 0x24843178b8299cb 0x2b262a48ac89243) (w 0x18fa65cccb905c9 0x11e438a86190ca2 0x2ec1f489470866 0x339e15089668c7f)) (q (w 0x248465d8cb905d5 0x21d42f54cb9850a 0x2c3435682fb1977 0x47425081d70472) (w 0x46c50f4ce9842a 0x33ae0ef8852943f 0x33b608e82f31051 0x33be3e38abf0f89))) (q (q (w 0x137409f831b11dd 0x32c1d84cf189be 0x1f9443a87f90866 0x1c9c34b8cba8763) (w 0x128408e84b30e62 0xaf44014cbb842a 0x17bc4e6885299e7 0xb9c4a681ff040e)) (q (w 0x5cc2568792840f 0x206407988d7081e 0x1c4c2ce86710ca2 0x22ac2ef87150e1a) (w 0x35410a863f0fb2 0x1e84256c0bb07d2 0x33b42cc88608b3b 0x1e8c464879b023a))))) (q (q (q (q (w 0x2ec1f484ad0c7f 0x2bec17c840e895b 0x235c35a885910d2 0x216408e88d685f3) (w 0x3545f786bb1182 0x33b417c47938176 0x35405d83e9023a 0x1a8c36242f9842a)) (q (w 0x235c07981170cd2 0x1ebc460869900be 0x1e4c16082c305f2 0x2ec1f480d5042a) (w 0x2ec1f4863f0926 0xb9c0f088528c7f 0x33c415f82a108f2 0x8543c98cbf128e))) (q (q (w 0x2ec1f487a101aa 0x19c40b980f283c3 0x1a64455871511ae 0xfa406a82150fb2) (w 0x1a1451948c98176 0x7824a3cc8902fa 0x18bc2ce84a9094a 0x1e8417c87c483c3)) (q (w 0x2e0449e42f98926 0x95c46b813f022a 0x35410a88c10d32 0x129425480bb0f42) (w 0x3cc36286688b3b 0x235c08b81730d46 0x1a6416082c304ae 0x35410a87931182)))) (q (q (q (w 0x114a34cc0bb07d2 0x17540f082f90b3a 0x132c317842b080a 0x13ac31f84ac83c3) (w 0x132c31781e109ee 0x13dc22941e18f22 0x78413d85d90bae 0x786317842b080a)) (q (w 0x1f1c67486991191 0x78417cc0bb0f42 0xacc4a641e18f22 0x12b6166875305d2) (w 0x18fe317859d84f6 0x2cf43cb41e183c2 0x2cf428187728d33 0x78431787970502))) (q (q (w 0x114c1408a9a8d8b 0xa043b947938f2e 0x101436287928ee7 0x78665c81e10856) (w 0x7842dc85b505f1 0x28c217cccb90f22 0x1b1631782810572 0xae456947938f2e)) (q (w 0x1e4c31787970502 0xbe40f08cb90b3e 0x9a43588abc83c3 0x8ec43786ea85f3) (w 0x1bae1ec836a8d63 0xb8a357c6af01e5 0x13123c9c6171432 0x1312437c4c11382)))))) (q (q (q (q (q (w 0x163a464c30b026e 0x24ac182838107ae 0x29842d384c10bda 0x6224e0c53112f2) (w 0x4c45fa883f11aa 0x2cd246ac4a516b6 0x31ca4e6c30b0266 0xb9a50cc8750ff2)) (q (w 0x25bc2714a31859a 0x7860f08b8292df 0x2d7215ec2bd149d 0x8840ae8b970cb2) (w 0x25341744a4f84fe 0x270627f89c0957b 0x1f8a569cb970cb1 0x24aa0cac8d7032a))) (q (q (w 0xc143294a6194c2 0x2bee29b858e8ca7 0x2f325c0c5390341 0x156457e4b838b7a) (w 0x79c0ee858695fb 0x2e5e09f8c068b0f 0x2d8a557c4e9155d 0x32525e6c6150b4e)) (q (w 0x14646614c078a92 0x32e618a886e992b 0x32ac4754cbf8012 0x2f0442348eb8a7e) (w 0x33b6176886e9957 0x100a2a5c54b185d 0x221c14f80a108e6 0x1640bd40a1844e)))) (q (q (q (w 0x2040f58ce080b3 0xa44e941eb8106 0x100e1108724853f 0x1e62239c5bb1445) (w 0xa04385472589fe 0x1d262de87488e17 0x2db23ccc4f315f9 0x9fc65349d384fe)) (q (w 0x2bf613c8c989447 0xd7216cc2df05b1 0x18c4672435d89f6 0x235627788d496db) (w 0x2e720f5c1e503d5 0xf3c56b4b9d8296 0x17ae08e85ea95af 0x2352617c3ab1891))) (q (q (w 0x17c5d148d584fe 0x2d3e2848b4e9893 0x2e0264cc1090821 0x2e0630c861d0bde) (w 0x329e43a86930bd5 0x8e2670c1af0ae5 0x16644774ce58236 0x24f2566c0d5159a)) (q (w 0x1dc2678c33902ca 0xe5418a4cf5856a 0x16bc135435786ae 0x2d945574cf78b42) (w 0x27440d04b65894a 0x169c30c49d1912e 0x33ee24a86dc99f3 0x17525e7c1e9179d))))) (q (q (q (q (w 0x1f7c3584cfd88a2 0x2ee2358c11d10b2 0x9ec54d4bb990b2 0x13dc67e87b299ff) (w 0x16743d04cfd8b6a 0x34062fa87ff0b3b 0x23ec681c02b0851 0x7fc4294d058626)) (q (w 0x34043e5485385ce 0x221c20983669a03 0x129418384ed0bde 0x104e1738207129a) (w 0x104c15d82db003d 0x104e245833107b2 0x8e2443c20105cd 0x9c24a3c947042e))) (q (q (w 0x8dc32c81630426 0x16f415082bb135a 0x34260b181a09a0f 0x251a685c11b1911) (w 0x10d24a3c6510d2e 0x166c10c87f319f6 0x33ee03e81128fe7 0x104a686c1e10f65)) (q (w 0x1224245838100fa 0x1d4c17388530422 0x292c4934413859a 0x7bc4a687ad044e) (w 0xb342de82e70826 0x129427688888827 0x16cc3fe810c8ea7 0x131c1c0841500fa)))) (q (q (q (w 0x181c30684890916 0x44c1de808a882b 0xc34263460780fa 0x71414f48538a7a) (w 0xfe4046861b0842 0x181c1c083e50bda 0x2a340b380708c0f 0x44c1e383bd09ce)) (q (w 0x292e2de807d08e2 0x241c57a80c70845 0x181a546c5ed07f2 0x1ff413582df1496) (w 0x2a341c0807d021a 0x1d4c22b841510a6 0x45408e87c5094a 0x104c31887c9128e))) (q (q (w 0x1e442de86970996 0x17043cb86511a0e 0x10ac06580f1059a 0x19c43c88c7d1a1a) (w 0x9ae68085c70ede 0x45408e87530f89 0x16c3f987ad0472 0x31f426580f300be)) (q (w 0x19c43c8879704d6 0x1d8c3f2876f0ca2 0x9ae6808d0d0b8e 0x104e1728ceb05d5) (w 0x20e2135c26b0f41 0x1c5a20ac15d04fa 0x181e27c8cc9009a 0x1fce244848b0701)))))))) (q (q (q (q (q (q (q (w 0x6820c5cb590315 0x16f45c341df83be 0x18bc66c47fd82ba 0x83c5b6858e9073) (w 0x20e641c87ca928f 0x292e142862f1555 0x1e9e13588390f4e 0x1c5c08a83c30315)) (q (w 0x84c2d787ed0472 0xe345e2418b82ba 0x21dc66084b50966 0x1fb62ca85990462) (w 0x24643fe806d001d 0x16f42d782290316 0x1ff65e78bf28317 0x1fb20ddc1bb0341))) (q (q (w 0x1fb611d8239042e 0x147417883d10725 0xfbc2f384668727 0xaa435044678926) (w 0xbdc42848398546 0x1bb2428c1230e42 0x10cc39183ef1752 0xe561ca83168e47)) (q (w 0x68c65787ed0f91 0x10d415f86590636 0x8e4150859b05c2 0xb640c381150476) (w 0x9e4079805315fa 0x1f7c3b786510ce2 0x1d8c3fc87e50eca 0x32c5da4a8d8b86)))) (q (q (q (w 0x5742de84cb151a 0x3ca546c4f50f2e 0x1944029818b12c2 0xb643b7818f0ce2) (w 0x16f457e85c70c62 0x10ac3cb827902ba 0x1e843d3826b151a 0x9ae10b82368317)) (q (w 0x171c2a38c13139d 0x31bc06a87f91786 0x26643d3c0d50fce 0x6ac1448c6692c3) (w 0x2e8c57881d111f2 0x19443f28bef04ae 0x1dbc3b186c30ce2 0x35410a88410b8e))) (q (q (w 0x26665cb882a91f3 0x8544208a3711f1 0x19c45d1879701aa 0x171c265876f0d86) (w 0xa145554a378316 0x28dc52587ca951b 0x23de27b88f69557 0x33b251bca370f95)) (q (w 0xf0c1a183510012 0x13ac49e84df0636 0xd242da87c5094a 0x1b945f08257027e) (w 0x19a433688590fce 0x1e44624805f0cd6 0x85455580d50856 0x1eb20c5ca370316))))) (q (q (q (q (w 0x714042466d99fa 0x19b2555c80300f2 0x28dc31781e10316 0x47437a418b8f2e) (w 0x1bd618683808cdb 0x15ca51bc04d04cd 0x18ec4f04b6d8712 0x1e5c059818a93c3)) (q (w 0x124c1f784328317 0x15d42928c5c970f 0x1bb451983d10aee 0x229a5cbc2c10a4b) (w 0x27725d4c2c30282 0x146433640d981b2 0x277654b86150f8a 0x1bbc5e7c0a50eb9))) (q (q (w 0x244411d4c138d62 0x1a8c2ab49118dde 0x2b405e86428aaf 0x252262ec0d91072) (w 0x85411a49498a32 0x13fc5a48b0898df 0x1c825a4c531060e 0xfe42104caf817a)) (q (w 0x2f42f54cc98912 0x2164349873917c2 0x2ba266cc6bb0d7e 0x2832574c215028e) (w 0x13a45b24ceb823a 0x165c2184b658a62 0x33b606a8ae88863 0x25da5e7cbcf1171)))) (q (q (q (w 0x16324bbc3e70b2e 0x9fc171435f86be 0x1f945b54cfd841e 0x17243b787630d86) (w 0x2f6e5ed85c896d7 0x340613f81290485 0x34024b6c96d098d 0x33f43c988030b56)) (q (w 0x1e4e15c820f04fe 0x108c22b850d06bd 0xa1466d435f884e 0x2a0e541842099b7) (w 0x1a5c328899b17c1 0x47465d8adf0e62 0x7da65dc147042a 0x1ccc47e4d078396))) (q (q (w 0x106426047339342 0x1bd220cc5311002 0xd3654b834d0bda 0x23bc12b859715ed) (w 0x334666884e295ef 0x2b36566859b15ed 0xa042ec89310d89 0x215c30b46c58572)) (q (w 0x2ae42d0841890af 0xa04362877309fa 0x92c2d588568833 0x2504245841b1622) (w 0x1b1636282b90502 0x1e443e28ceb0f8d 0x27723b9c7970f96 0x1dbc3288c130b52)))))) (q (q (q (q (q (w 0x22e242bc7650fbe 0x146421388b985da 0xa8430c861d0b52 0x1f7c35880a510ae) (w 0x3fc23348578eca 0x1dcc505838d13ee 0x303c15488710f8e 0x4742e4876f0ca2)) (q (w 0x1e5c3e587910f8a 0x2ea462e86b881ff 0x2ddc37849dd842a 0x157455d834e8de3) (w 0x214c263838105da 0x194445e8c0f022a 0xc842e4876f0eda 0x169c2f684ff0f5a))) (q (q (w 0x1e5c2988a97179a 0x26b416d82bb0542 0x162a55ccb650f8e 0x122c1c0855d07b6) (w 0xb6c4d68ab90912 0x28c414342db8a62 0xa1e3e582db14c2 0xacc49582bb1351)) (q (w 0xb345f787a085b7 0x172415f876f0d86 0xa1c16d8a6105c6 0x109a143c7970f96) (w 0x268216dc4c7187a 0x1d8409d49a9828e 0xae411088d304e6 0x2ae64018a5691a7)))) (q (q (q (w 0x2ae2256c2730959 0x169c2d5896d026a 0x14c415c8979108a 0xae43ae892c9577) (w 0x12d23aec82d0b52 0x2e02496c11f05ee 0xc2463c4af7935a 0x115c1b1836103ce)) (q (w 0x66c211842706be 0x1c6c10a87a086bf 0x200c04181ed02aa 0x14dc05983810aba) (w 0xfe430c86150542 0x83c215835f0b52 0x1f2c3cb8af70336 0x1c741508ab886bf))) (q (q (w 0x1e821b1caf70336 0x1e5c1b1855d95fa 0x1e4c3e5835f014a 0x1b0c4f38bee86bf) (w 0xd321b1c5c90ede 0x2cc578434d8fe6 0x48442886f096cb 0x19445b246f18476)) (q (w 0x2b3606a8acc96ef 0xc845664b81828e 0x139a61ec1471827 0x31762af8165067e) (w 0x2fba63cc095018d 0x9ec54c48139026 0x29742d38b2c99d7 0x14c454b8801108a))))) (q (q (q (q (w 0x9ec2ec480189fa 0x15942c54a5d8b72 0x17b425c8cc8965b 0xbc461089f68973) (w 0x4744548235141a 0x14e42c548a98942 0x28362cd8ba693ef 0x2d3e2dc827b169d)) (q (w 0x1f1a687c22f0315 0x154c4544d118316 0x1f545d0859b07de 0xde456388a887df) (w 0xfbc1c682f70926 0x1f1c3b98a0b133e 0x215c3f9818b074e 0x17042fa87910f5a))) (q (q (w 0x1dbc328822f0ace 0x21d43f287650fbe 0xfbe3e285c70ec6 0x18742d480c51505) (w 0x1dce15c882d0eba 0x15641ed821113ed 0x115c3b987f31572 0x170421589a90f8e)) (q (w 0x1e5c15c87ad0f22 0x21d43b287df07de 0x1e823b9c5c30ec6 0xfbc3cb8773130e) (w 0xe9c07f43ef8f8a 0x215c0c584790fe6 0x159c2e085f5045e 0x3fe3e285c30f22)))) (q (q (q (w 0x162c15f85471785 0x82429c83e314ae 0x12b43d080d51572 0xfbc07f87970572) (w 0x3fe2e187630ff2 0x7a104c30917d9 0xa1a0e0c0890382 0x3fe07f85c11576)) (q (w 0x29da143c321118d 0x1d8c43a87650fbe 0x1ac21f7c76b0e02 0x150a3b9c7df179e) (w 0x2945c247d597ce 0x21544ef893690af 0x24dc2c983b09153 0x1c3c2c98ac88763))) (q (q (w 0x231e0b38b5c8e1f 0x28624c3c1ef13cd 0x51c5ed49a9828e 0x279e1e6801e93bf) (w 0x16a428a830705b5 0x146430a8bcd0b4e 0xb6e2e084cb12b6 0x8dc3d68be510ad)) (q (w 0x12442cc83210222 0x5c450c84d309ae 0xb6c401807b181e 0xacc0c587c70a92) (w 0x1f143b5870110ea 0x1dbc32887631822 0x26b415c87970b8a 0x3fc3e482a10576))))))) (q (q (q (q (q (q (w 0x52432348578f22 0x2b140bb80ad017a 0xe241bc8747022e 0x15244ad8bc10aea) (w 0x1fe43b786510d2e 0x17143b587010ec6 0x5c44c487ac815b 0x1fc0e08c0f07b2)) (q (w 0x1f1c2a480ad03de 0x122c3f983a70316 0x194443a8c1110ae 0x1e5c2e2876f0ec6) (w 0x1e442fa82b9135a 0x1fe15080ff0f92 0x14c103894d1555 0x9cc00787a11746))) (q (q (w 0x250405280c3018a 0x17bc3b987970eba 0x187430c85190b52 0x1dbc338807f0f22) (w 0x1f142e287650fbe 0x24cc68840bd81fe 0x147c10b82190036 0x19b411a86ef0476)) (q (w 0x8bc3b287df0ca2 0x17143b78697115a 0x2f045df4171823a 0x34442a484a10286) (w 0x1a5c45681710546 0x1fe43b287df0ede 0x8bc1d385c50ec6 0x85c6554171823a)))) (q (q (q (w 0x19b411a851d0ad6 0x1fb2103c1f303e2 0x195436380b3058a 0x7cc10389dd0546) (w 0x1b0c08e817103e2 0x1d943ef876f0ca2 0xe9c2e287630ff2 0x145c1a48a8e82e3)) (q (w 0x1e9c12c8aed0b36 0x1f5415f80d704aa 0x6fc3e38bbd01aa 0x170428c854307de) (w 0x1b0c3b187c90f22 0x35e3e285c50ede 0x139c26f83310a2d 0x2ec2103c5a70b3e))) (q (q (w 0x151c103813f17fe 0x2d82103c0d50b82 0x15cc313851d0a3e 0x26f43e382071782) (w 0x1dbc36187c90f22 0x1c043b187f910ea 0xe9c3e285c50ed6 0x9cc15e42078bbe)) (q (w 0x185a15ec7a111a6 0x17d451a820701ae 0x17143b786970f22 0x268a06bc3a70f8a) (w 0x124418d85170a8e 0x2dac4e787a71786 0x35c0f782e7057e 0xaf44de80d50f8e))))) (q (q (q (q (w 0x122c3f981710f2e 0x1d8c43a87f9017a 0x1e442e087c50b8a 0x2f603f80ff0f92) (w 0x152416d89870c4d 0x14fc2ef818b0f8e 0x3fc3e4861d0c32 0x28c43d040d780fe)) (q (w 0x1f1c05681ef19da 0x35c3f983a70316 0x1d8c3b587f90e02 0x1e442fa822f0b8a) (w 0x12a403f80ff0f92 0x1f1c603876a815b 0xe040078c5d0b96 0x17b406180c513a2))) (q (q (w 0x146429f853d0b3e 0x187430c8cf9160e 0x5c62a489de81af 0x1eb412480a51891) (w 0x169427684bb040f 0x4fc18d84e709c2 0x129406a8b57086e 0x12ec1098206857b)) (q (w 0x188c3d3825509da 0x14642b98547057a 0x1f943b786710d86 0x172c3b587010ec6) (w 0x81e06a81710f8e 0x200c0d081ff05cd 0x16ac2f7896d026a 0x1f1c25282070c2e)))) (q (q (q (w 0x35e06b80d502e2 0x1e5c06b84ad0f41 0x84c4b6861c81af 0x200c12a853f026a) (w 0x1f1c25282e7057e 0x1dbc36180d502e2 0x4d467142bd8b96 0xaf43d08bbd04e6)) (q (w 0x2b43cb80d703de 0x1f243c885f5017a 0x1b2203fc07f01fe 0x354454814f0d0e) (w 0x2154415832903a2 0x2b62a48959132a 0x2f608481070475 0x35e2d9823d1709))) (q (q (w 0x2f0207fc10918e9 0xc74391423d8a92 0xb6e3188b32857b 0xd4c1a780170601) (w 0xc6c2178cd0869f 0x2dc054864687df 0x12ee3188792895b 0xdaa270c6d90d11)) (q (w 0x1342336c507060e 0xec236cc597085a 0xc6c26b43b18ff2 0x2b4c3188cfc8ddf) (w 0x141c444475d8572 0x33dc0bf82708ee7 0x62a0bfc5af0b42 0x1fa3c9c7530262)))))) (q (q (q (q (q (w 0x183468247d58c62 0xa1c17684c110de 0x2e7c3e2849f08ae 0x1db443a88bd14f2) (w 0x170421585c90ec6 0x1fc3d685490f22 0x215e5248ba48fdb 0x30c0718ad9001d)) (q (w 0x32dc1668273018a 0x12443f688570f42 0x1e442fa870f0a92 0x1f1c3e487ad0642) (w 0x1fb62e087d50a2a 0x3012454c0d502e1 0x256c2ba8389185e 0x2f043b587010fca))) (q (q (w 0x172c3b187f90a92 0x1644619823891a7 0x1b1c16286270b2a 0x31f463582a30caa) (w 0x19443388ced0166 0x1d8c3fc88750ede 0x22a43d049878b96 0x7c44c3879708be)) (q (w 0x152446981ef03e6 0x1f543f687c90692 0x1141b3445f8f22 0x117c3e347d586e2) (w 0xa841b1855c88bf 0x194433880b30de2 0x170c3b287df0ede 0x12845cf89a103aa)))) (q (q (q (w 0x1bc62e1876310ea 0x184c1b189470f41 0x1eb428683d70b1e 0x1fcc25d87970de2) (w 0x17043e2820f06be 0x93a1afc63108be 0x265421683638c42 0x152405689591786)) (q (w 0x1f94250816f01aa 0x170c3b187f910ea 0x1f143e4845f0aba 0xd8c5e144bb86be) (w 0x86431d43638ff2 0x18840a786ab0d06 0x7bc64a414f98ee 0x3084170861b17aa))) (q (q (w 0x5bc059871b0542 0x1dac38087650fbe 0x1e8416682790b86 0x184e10682e08abb) (w 0x16542ef855d0c22 0x1e5c0a78a450c4e 0x2ed407180110806 0xd8c3d08279059a)) (q (w 0x10bc2168329027e 0x15240568959132a 0x1f9443a87f90976 0x12842e187650ec6) (w 0x117c0b787c50f92 0x6944ad40ad86be 0xd7e02e8a52829f 0xd8e06983291251))))) (q (q (q (q (w 0x21d4494825109ad 0xb6c59f834c8807 0x14042988631041e 0x13342168c1c85b7) (w 0x95c2a484031056 0x1d9406a8bef042a 0x1fe43f2876f0d86 0x2ed21a6c5c90ec6)) (q (w 0x2e9c26b80cb027e 0x31b45da44bb8642 0x5fa2aec0cb085e 0x327c26084c901c6) (w 0x1bc336417f8a0e 0x5fc28c8571079a 0xc1c2ae89290636 0x1b6416684bb0f5a))) (q (q (w 0x1e8413c85490762 0x1f9443a8701069a 0x1f242e487630ed6 0x4fc485417f85b6) (w 0xc843388acd1746 0x1dcc2e587ad0ede 0x20fc582897b014a 0x2d6c15c827f177a)) (q (w 0x17d40bf87970262 0x24a4311843682ff 0x172c3b189cf0fca 0x5fc05642db81aa) (w 0x6141b840ad88be 0x2b605687c682ff 0x124c29283e70fed 0x29c39182c10846)))) (q (q (q (w 0x3543d380a50162 0x1f7c3b786711892 0x1dac38087e50eca 0xd362e187630772) (w 0x9cc01588c7001d 0x2ef465b8221059a 0x3aa1d8c22f0f42 0x1f431e81130062)) (q (w 0x1fcc24884930a4a 0x29c39182bf0582 0x3543d3834d0162 0xee41d8824d1892) (w 0x145c3d6845709ca 0x1f242e0842b0bea 0x18c4056818b0f22 0x1d943ef876f0ce2))) (q (q (w 0x1dac38087630fca 0xd363e2807f0b86 0x150c647838317f5 0x6fc08a84950926) (w 0x186c1248433086a 0x117e2d485b107ce 0x68c219851d1789 0x4544d28977096e)) (q (w 0x16bc66844bb85da 0xd6412485a50426 0x1e9c16182c10976 0x132c22f842706c2) (w 0x2b40c587910f92 0x1f7c3b786970d86 0x170c3b187e50eca 0xd8606a83490f8a)))))))))) (q (q (q (q (w 0x150c0e281b90109 0xf7c1c085ed0c36 0x33d44a6408587b2 0x1e4042808b05be) (w 0x314079800f00a6 0x18c415c80a50186 0x117c1b08422810b 0xae426580d5010a)) (q (w 0x1f943b786970ce2 0x18c41a485c30ec6 0x1e44056818b00fe 0x32dc06183b0810b) (w 0x1f41ec808886c3 0x92412289b905be 0xf241e381108763 0x3ec09f82bf09ce))) (q (q (w 0x894111825704aa 0x3ee2d282130b5e 0x3cc02983d906d1 0xec4052841f0836) (w 0x12243f9833101f6 0xd341b080d5010a 0xae43b786c30ce2 0x17d403f818b0b86)) (q (w 0xb1c4794085815a 0x9541098d00869b 0x35430982bf1006 0x9fc3b787a10d86) (w 0x62c2e18a4f0572 0x2b2042c0ad010a 0xaf421b43b18316 0x186c25f8248857b)))) (q (q (q (w 0x108c21485a90b62 0x198a22fc2b908ae 0x51408a863d172e 0x12ee02f892702fa) (w 0xbb409a89e7189d 0x168c2d284250492 0x27402580ea897f 0xefc088811309ce)) (q (w 0x200c00f83bd14ce 0xcfc007409d80fa 0x131c014822501f6 0x27409a81c712da) (w 0x1f603e84a5097e 0x3f40f784670975 0x10ac03e80b1014e 0x312406a84790f92))) (q (q (w 0x1fcc30684570f5a 0x1c0422f84890916 0x19c434b83b9117a 0x1db43b588710d86) (w 0x284c2e1876f0ec6 0x170421585f5196e 0xae43c88085015a 0x18c43e487ad0762)) (w 0x7d80fe 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,3173083187703512612868),(15,936860884491665550),(30,125730867955240634914242567),(36,1035941177416278159),(40,891803995751907463),(44,10920801280799883444231),(48,8120885333),(62,76472417304412989953089623),(63,9445872493554278801495),(66,1139536064345481303),(72,92914571714612),(73,126033542186047456325828627),(80,5071174397523272421231499501068471),(81,968371786755506323),(86,1139537163857109079),(94,169331032236068),(103,1153054008510218426),(107,41543364908085969758207428724790829221),(108,11437373169107428777991),(113,12282159236),(125,6288118971324262689966701104521238),(127,66526695055413),(147,10773389486384832880644),(167,13577312604388663336997),(184,4464621029224144510998),(186,93693780387188791245455369),(191,574469467897426503481458761893),(197,139103724535895),(202,762659319474357768217977749508),(204,220455974060076),(221,103916332499109),(224,936860885364113550),(233,1396146124410445839),(235,10957829906074121445417),(237,128452426897000134244352014),(239,105015844151468),(240,16979255381),(245,74357461319992925010387087),(251,504435047391412268),(253,8560329682881969725604),(259,39383024512447532096563933841627414569),(260,8117526774615043907717),(261,9445872508951737270445),(271,1711436585125773371),(281,126035018141776923609833493),(282,11363649245956354228265),(286,1720437186975457367),(295,124826092322162295106363431),(297,1396149423549374502),(301,13577312605488510509093),(307,855785096552431766),(309,1387141674538803220),(311,8523251547150365401238),(323,12101528030948740333609),(326,732948758531360015135107252228),(328,126035017979635242799349786),(330,119859452272786),(333,1108009767241474203),(334,14020088513050473570349),(335,13221855373),(350,7221384604042746940835614601428996),(361,1040432681274720431),(364,9482734440012236267686),(365,544992185599705143),(380,5192905994554401272992831171346600),(396,574473094970082798742581878982),(414,74357129229057803783684231),(422,1126003273486491802),(423,812186592452325406393152118854),(427,954878033323925636),(430,571996610465446166234165280937),(431,1477236208014245893),(432,1040448624058662966),(433,1860047126156468231),(444,224306412503116),(457,129661463572743782413180940),(458,1026935627428962436),(465,131957302001805),(472,1139527815793680471),(473,8377581055865370199753447348756550),(475,9445818437715709329577),(476,1860048774350102601),(480,9076770979996205965462),(485,132506655056079),(490,504452641725202508),(503,51512574883901990418802218112551149618),(506,15052948535398095282194),(513,124825649622825273462874167),(516,283758665985802284),(517,32644723813301223768604745),(521,1153060607593251000),(522,9187518997881305768086),(524,77380587629366376876384424),(536,1540285504695230534),(544,999917878962077846),(547,7969952822025367494789),(568,963879734416162958),(569,1071983720276877513),(570,139105066508434),(573,37782363340203724858834988),(593,216060880781411),(598,224853684822022),(604,633901773269419509667948331221),(606,1049450876786745509),(618,13208332681418627137543),(624,2679079),(626,8412688192242479177875),(658,980559736458795251114854268969),(661,33853944789819433645621292),(662,74357498236005667501957255),(677,34156250045217882449068076),(683,33854018585804027250196524),(692,70126147164364328548991125),(704,636377351706831180215142916232),(705,9482711949501822779528),(707,9445818463007429484711),(718,140754468937782),(742,544961945942671368),(743,9187591057124946780308),(754,309517956776599760057577979950),(757,7261835529744121302002566739337220),(768,1711436585126035516),(771,616563963369094323335022846103),(777,104466222612649),(795,213856219611140),(796,2810165),(797,216055242866692),(798,218254266122244),(799,16980582583),(800,213858904293420),(801,222652312633348),(802,3318039),(803,224851335888900),(804,7748447747163028619411),(805,455616642962588512646844817481),(806,8389304373),(807,68725181440053),(808,3547445),(809,9335097462319832735945),(810,216057927548972),(811,100615448477828),(812,12819292332),(814,3318029),(816,213861052039244),(818,1153060608666992819),(819,3350807),(822,69218862422772157221511304),(823,3514649),(824,3547417),(826,3514653),(827,3547421),(829,3219749),(830,3252517),(832,3186983),(834,3252519),(835,3285287),(837,1121523315305283753),(840,1661854653530554376),(841,3481897),(843,3547433),(844,1153058410315186228),(845,222657145061452),(846,217707194990636),(847,14757823148216879308818),(848,222105241501740),(849,224854020571180),(850,224307217989731),(853,1878068121400131634),(855,169876023050248),(856,1032519373351505834276999733268),(859,14056905428455328612372),(860,1387138925356941332),(862,549495783079452719),(865,3547447),(866,633901773859764864020198629544),(869,42706561148373901544179663888843186345),(870,3252549),(872,3252551),(873,3318085),(877,3318111),(878,30830486416546749686530052),(881,1661872247864344584),(882,3481929),(883,1932088225506574344),(884,8523251547150365327510),(885,8560221605838305394824),(886,217709342736460),(887,1612398075388420134),(889,762589200042650530363560067078),(890,1031444175731146949),(891,1261054626384470024),(893,4612194980714644938793),(894,8560329705973257527462),(896,3481969),(897,1531274456545517588),(899,13909259409475521249300),(901,1139547610493452469),(903,508963389050642505),(905,3514711),(907,8560329705973257527465),(909,544968543817842708),(910,544968543952085012),(912,11363649242107861958661),(914,1085493418036633764),(916,1878069770868924493),(917,3449189),(918,3481957),(919,6936804533563708219540),(921,255046176679795866753950859272),(923,3449191),(924,3481959),(930,33854018585810625662386222),(931,37480722248671019093557292),(932,8892375605650314944687),(934,4612194984565821636688),(935,17181376693),(936,1121499673590669445),(937,1040457422299799716),(940,104466222612529),(941,1153022671958966447),(942,1139543209158287529),(943,96766419599441),(944,846777897163571333),(947,563017031751532604),(948,8892375604550803497161),(952,8412562077158187901096),(953,8449626716386238996644),(955,828761849185280148),(956,14315051745353585434628),(958,115154353777909426801123369),(961,4612194984565821653040),(962,15385147566807594008612),(969,76473081517828775259480151),(972,9076883578784056991945),(979,124830151204858703735406647),(999,13208377720165357772847),(1000,14094969864054763257903),(1002,8560262142083443753095),(1003,210015110283326),(1004,1540282755446382614),(1005,114860497212369227316109380),(1006,210013029818430),(1007,3416421),(1008,34156213174253781957345348),(1009,1387155418501275701),(1010,3383639),(1011,3383607),(1012,3416445),(1013,51509613221243524374061317447175159812),(1015,1720443784716410942),(1016,1265559329550417942),(1017,139103053717710),(1018,1396149973036736534),(1019,983027757560271793195113922564),(1020,3383679),(1021,169328817643570),(1022,8855477612801408032937),(1023,17249017980),(1024,77380587629366377950445736),(1025,1564844),(1026,1612349146651205702),(1027,3137657),(1028,31133566511758590756855830),(1029,192970331111500),(1030,1544781406935744532),(1031,3121461),(1032,37783101318059662709833774),(1033,26296424243129542303432724),(1034,9445854480807251869865),(1035,107606942186582415551791124),(1036,3416405),(1037,70126147119328882098487432),(1038,74357498236005668642955430),(1039,7932955736791659724950),(1040,1040449725718405270),(1041,210015110414430),(1042,1153058409375260841),(1043,3449173),(1044,25692699239112873404039188),(1045,14094852763866106617878),(1046,1153060609606779061),(1047,1139528917520589001),(1048,8523224525002509566087),(1049,2531449),(1050,103366441558065),(1051,999917878962102407),(1052,222105442885678),(1053,9445854494551952662712),(1054,1720442132025958439),(1056,544965795038658580),(1057,70126220762169645747732615),(1058,9445872508951536042172),(1059,3320765255823988736044),(1060,959370087072440467),(1061,3136320334185749331972),(1062,981902929958609095),(1063,9076653869361651695763),(1064,107605761594955099728412677),(1065,9335083949870810767524),(1066,1720437186975481918),(1067,4464607518426269147177),(1068,3416373),(1069,9445872508950931939516),(1070,1535760461839351828),(1071,1657386792527716400),(1072,30528992889958886600376340),(1073,9076770979996205916295),(1074,8781695141206178586793),(1075,7010591510958125162646),(1076,3514709),(1077,9445854497302006636713),(1078,8892375579807966331016),(1079,626467786025566774630070681732),(1081,6247705145132758223098010373619716),(1082,3383655),(1083,210013029646387),(1084,1531270607113969684),(1085,8523301086745796616327),(1086,8892235968219517862024),(1087,68727597662268),(1088,1391681012522254396),(1089,208915598770236),(1090,1711489367120257146),(1091,1153054008510218415),(1092,8560320698775009566884),(1093,9076816018191838306482),(1094,1387154318989631508),(1095,3320765255821304053764),(1096,2140029502323630850052),(1097,76171182117838041390874820),(1098,623994324093810174514053849224),(1099,139100905971886),(1100,623994323909329235074650570885),(1101,1387141674270367780),(1102,9076626847213796294806),(1103,940942028867029695485570416676),(1104,1535771458297954312),(1105,5213205741062439599101694346436777),(1106,108210298332287599078989862),(1107,1396149973036736550),(1109,28412966863738020437475350),(1110,10920927384338698674214),(1111,74355948497810652302508182),(1112,208915598770268),(1113,1531278304836354068),(1114,9335160511064878760114),(1115,616563963369094323334083297414),(1116,13134969048988199067689),(1117,1153058409375523029),(1118,3514697),(1119,1477224663142154281),(1120,11474325221644538396692),(1121,3121493),(1122,4706086072895540145821421006397460),(1123,8523251547150365376647),(1124,8560320698774204096645),(1125,14020088513049064480837),(1126,633901773785977887723682726069),(1127,1531279404817883209),(1128,1531305793096949828),(1130,1139537714687156393),(1131,1387155418165714980),(1132,1026930671908069381),(1133,1711498158918287452),(1134,37783433354950489835978772),(1135,114860497212369227316109332),(1136,1603349094557589572),(1137,12685058222),(1138,1387155418031472676),(1139,1121499673590669476),(1140,1121500773102297238),(1141,77380587552798587014054061),(1142,104465954111549),(1143,26297162157928486757777430),(1144,1950105371452784676),(1146,1396146124611698710),(1147,9187586561223578689720),(1148,36573769570976976991485972),(1149,8560320698775009263749),(1150,10920927384338228887560),(1151,9076770979996205498463),(1152,1711436584052031539),(1153,122058542530583),(1154,10920927395334150496294),(1155,9224480046622218576019),(1156,14020088513050473963580),(1158,9076816017641746686098),(1159,8560320698774472663204),(1160,69292256807205571728195901653097193508),(1161,1044961022799282285),(1162,70125667467947571225600133),(1163,972895731307806868),(1164,9076843046387410083975),(1165,15384967400829514850324),(1166,1153058408234655928),(1167,68725315903548),(1168,141298586280021),(1169,1121523864994226360),(1170,1040450825162973383),(1171,1333105625097642022),(1172,15237506057473788264470),(1173,16174760113),(1174,13134536697924534214661),(1175,186925366042709),(1176,633901773859715317825550090421),(1177,31131979875570177766735876),(1178,1157539466128515208),(1179,1720442135448969310),(1180,626473529050466816413817733289),(1181,3137895),(1182,1121523316177813670),(1183,118209782145156),(1184,633901773084911518939671339176),(1185,14021128846212858519629),(1186,68725181661244),(1188,1031448570488528965),(1189,9187586560124268388536),(1190,1523889),(1191,9076694401758298259591),(1192,131957435981998),(1193,4095641104608263618604),(1194,8781695141208258961583),(1195,1121523315238314168),(1196,1612350795918647366),(1197,1657386792527913008),(1198,1612356294147891270),(1199,140753663131832),(1200,8560329648241446993975),(1201,972894630654935133),(1202,1121523316177961144),(1203,17181409464),(1204,1153054008375967927),(1205,9076843046387409543207),(1206,4787215711312250152694669966196900),(1207,74357793388417197140197542),(1208,68727597604924),(1209,218256749289476),(1210,68727597678654),(1212,9445872513900143747260),(1213,1022420481855627428),(1214,1022418282630906004),(1215,130303671771268),(1216,8892371100950437871782),(1217,132503836205233),(1218,1044961020786016365),(1220,13208364209365737611302),(1221,114362699612295),(1222,1711436586065502268),(1223,8449437547608159715461),(1224,9076874545743393079471),(1225,9076626847213997645974),(1226,1612349146651205670),(1227,8523251547150365376687),(1228,7748727289708029658852625431715862),(1229,1333088032240345093),(1230,9076626847213796245567),(1231,13208332683068834127879),(1235,65289853477490068022427795),(1236,15237519568273140015145),(1237,1121500773102297223),(1238,16980091054),(1239,1531292598487629877),(1240,9076870068535266418886),(1241,101167352037526),(1242,1153054008107507885),(1243,1130533264211607716),(1245,103366442483775),(1246,13208377720165559099433),(1247,13208364209366676987945),(1248,9445872508951535886524),(1249,170428463505427),(1250,1107986675685277846),(1251,14429905077),(1252,544958097450631176),(1253,103366375415972),(1254,1040457421494231173),(1257,1107989424464371881),(1258,65289669037080275546341511),(1259,8117540287063797440645),(1260,27179261958),(1261,1720545485649223727),(1264,6003845798770920023015486570676228),(1265,1107989974220185750),(1266,1711436585461653564),(1268,990910129817329812),(1269,208915598639163),(1270,1711436585461579821),(1271,229256563884124),(1272,1711436585461653596),(1273,210014908588079),(1274,210013029539887),(1276,167679415926828),(1277,93695883338531192606916646),(1278,1040453574143418569),(1279,9335174032860353331369),(1280,103366375415956),(1281,9076798001594171465878),(1282,11437229051170506792998),(1283,1612345298024325127),(1284,15237433991081509568534),(1286,12618036865012607639574),(1287,841829755485587614731245502468),(1288,5111761501465225093730987721425028),(1290,1603340847884836932),(1291,1603336998922854436),(1292,1860048775423967270),(1293,210013029621815),(1294,9445872497403442266260),(1295,767540355810700743991263117318),(1296,9335083949869669654692),(1297,1031434827734524040),(1298,990910129817288852),(1299,8892375589155761586312),(1300,1603406269162233892),(1301,14021128846212858257453),(1302,114861087508179586625601596),(1303,108312969494662),(1305,1783487578738401321),(1306,1333121018260430853),(1307,7342659926432953974919),(1308,968378385771700374),(1309,959366236432646278),(1310,544961945942654984),(1311,544975691784421384),(1312,544979540276445192),(1313,13429788191944442880044),(1314,210014103388219),(1315,9298140916629932490900),(1317,139104932913321),(1318,33853944789827131569438764),(1320,1531292598890307652),(1322,10920936392636995239944),(1323,140753663148220),(1324,995412079304810661),(1325,68916741670855888258367620),(1326,140754200232119),(1327,16913244367),(1328,9445872508951535780017),(1329,77380587633869974691815598),(1330,1121517267924459668),(1331,1080978823225868487),(1332,9076798001593969721415),(1333,13134568224772871299149),(1334,959366236432547972),(1335,968391031363379333),(1336,609136625549358428175966994566),(1337,66524480462901),(1338,7969952822025031950483),(1341,8523395679932774531204),(1342,114361021882508),(1343,131957436063918),(1344,186925366026322),(1346,12027664488512367419431),(1347,11437445226701466550279),(1348,6287802010311564371225781291073540),(1349,1612345298024800335),(1350,140754200354985),(1352,1531279404817883141),(1353,1121528813937426616),(1354,828762947890700311),(1355,9445872513900143747292),(1356,139104395657399),(1357,1139547611432943800),(1358,4990042280206309504225034221305990),(1359,13208377720165357969481),(1360,972895730502000735),(1361,1783494178157273166),(1362,68915560935102388437680260),(1363,9335178527112722612397),(1364,8892375604550803300525),(1366,1153058409979633848),(1367,1085497268072390820),(1368,9445854497302611009720),(1369,1121526065091354820),(1370,9076770979996407218326),(1371,9187519006128649724039),(1374,140750240563384),(1375,1153058409308528824),(1376,1139547609352544440),(1377,1720437186371412047),(1378,1387137825308483604),(1381,4058747620859629395990),(1383,1031445275377049801),(1384,1121522215726686392),(1386,104466222629048),(1387,508954591950872584),(1389,4501501006575768682534),(1390,12544240884268099248148),(1391,1603340847884836900),(1392,67078330368062),(1393,68727597809726),(1394,1531276106215890964),(1395,1540278906820018231),(1396,4464575966839457521686),(1397,544969643463712806),(1399,9224493560170953719986),(1400,1387141674270367764),(1401,1400688210166300722),(1402,990910679573217413),(1403,1153060609002799278),(1404,544758000333941088814342766726),(1405,77380587593332631719747760),(1406,140754468397225),(1407,8781695141208057897161),(1408,8523368657784919343254),(1409,70126147164355531113824388),(1412,8449581680390569533588),(1413,8707908163812835532964),(1414,30528992813381748808515604),(1415,1121518367436087446),(1416,1121499673456427156),(1417,1153058409308528856),(1418,1153058409308422345),(1419,972894631594926228),(1420,1724939137335443526),(1421,140749837828159),(1422,36876406957859438624227398),(1423,12101482989454908506180),(1424,1153058409979633880),(1425,9076798002144061571207),(1426,999917878962151559),(1427,1121518367436087431),(1428,9076838537839242788999),(1429,9335137996365948010660),(1430,633898146602645627224366383278),(1431,12080816263),(1432,563016481458937918),(1434,1040457421158686884),(1435,1135039063399170237),(1436,1261048029314711559),(1437,1153058408234557624),(1438,1153058410315186357),(1440,8892362086054467592393),(1441,9076622340864584368191),(1442,9076798003793396162710),(1443,68727597662261),(1444,76473450452711899523522708),(1445,70126147096801536703266948),(1446,7932955736241568268438),(1447,1139547611097276599),(1448,8523224525002509721750),(1449,9224227824150620029075),(1450,70126147164367078200475797),(1452,131957436039345),(1454,8523251547150365376678),(1455,7261914757906635710466344683380773),(1456,3320765255824324354092),(1457,71335183677961894102401192),(1458,169328817659957),(1459,4464566959640202780692),(1460,1040457421293019305),(1462,13577312605486698831920),(1463,64383048409776860779454524),(1464,950360688592978068),(1465,1031442526463664276),(1466,12101555048698482335814),(1467,238048294395957),(1468,9261373532570748764310),(1469,1860047126156558374),(1470,4706086072895540253909463344054357),(1471,1720497661390233703),(1472,463918595073040425),(1473,71939646596753318401589398),(1474,8449599694789079015572),(1475,188022595969046),(1476,8560320698774741164228),(1477,1391681010039144501),(1478,1121523865061089449),(1479,2941237),(1480,77380144848956866029813934),(1481,188022327394323),(1482,1616859344019447902),(1484,544982288719904821),(1485,1540287703248609299),(1486,13209264929289064030255),(1487,13208364209366475923529),(1489,1261055728110698504),(1490,13208364209364596613161),(1491,12618036865013211799574),(1492,1396146124611772457),(1493,117110136283270),(1494,1396163716931960851),(1495,139100503179316),(1497,56494725401866776300593047678365106182),(1499,1657386790648406055),(1500,15385071001762416369684),(1501,4464598510126361813012),(1505,14093857468346309992470),(1506,3505273228957730586668),(1507,9335174030110970544343),(1508,1121522215793647785),(1509,30829305680793252013326340),(1512,8892402627796626940069),(1513,6247229764068414440926157362839558),(1514,17531416839961858464342022),(1515,1121514518205620393),(1516,124833028351988749761298454),(1517,4464607518425262374934),(1518,999917878961954963),(1519,9445872506201615990972),(1520,11363649242107862130708),(1521,8560118009301034123397),(1524,1697924137312157775),(1525,27203967239142594794635270),(1526,8117526774614708363397),(1527,1396163717401862197),(1528,4464526443736230821908),(1529,1071983720276615337),(1530,9335097462319832473769),(1531,563016477566214164),(1532,10920927384338698674184),(1533,30830929165428868883472390),(1534,1112492474403037317),(1535,11437481277489053745174),(1536,574473699433001609407595872390),(1537,1261054628464869384),(1538,405368501919383624),(1540,10920936392637465042952),(1541,3800484172986658979881),(1542,12101528030949210136644),(1544,1387164214594281513),(1545,463918595274367014),(1546,1860038328989442086),(1547,544975690307805222),(1548,954875284611965077),(1549,15385134050510213890067),(1551,108312298430598),(1552,1603336999258267693),(1553,31131795439656287464644612),(1554,161082346160172),(1555,1711436585126027349),(1556,1112492474403037348),(1557,1333105625097642020),(1558,1035941177416278183),(1560,563012082606710825),(1562,8539926918379562255679575762018345),(1563,34156176249234388490338350),(1564,12544240880419607224340),(1565,2140070035821533782020),(1566,463918595274367017),(1567,15385039467770274086965),(1568,1540287703517159497),(1569,77380144848956864352297136),(1570,13134536697925339521029),(1571,563017030879060050),(1572,10330568534580795875348),(1573,1711436586065690717),(1574,1657386791655301168),(1575,1477224663142137897),(1576,37782252628212985899630636),(1577,10920756244804012417032),(1578,143617668984422448746939432964),(1579,1711436585126060123),(1580,1787951593262489606),(1581,1711436585125765173),(1583,27203708975711765798461486),(1584,1720443784716410974),(1585,13577312605486631493677),(1586,1657386792661942317),(1587,30829748429675369062522886),(1588,13909408048608216727629),(1589,93089501958331363368271878),(1591,11363649245956488470569),(1592,1612356293946564646),(1593,14094924823110016024614),(1595,1612345298024652847),(1596,98966181159044),(1597,1085497268072390852),(1598,1261055727171174407),(1599,14094852772111974023247),(1600,210015110160455),(1601,563016480049553468),(1602,807160482324201356930176049158),(1603,135252212621462),(1604,732949363068065805943653335046),(1605,1261030437128667143),(1606,855785096552431751),(1608,68727597293607),(1609,1085493419445690537),(1611,13577312605486631723077),(1612,1531270607114051604),(1613,12080291861),(1614,1878099459092267090),(1616,1603338098971279396),(1617,13134644792563807584292),(1618,1040457421158785193),(1619,8621046651157975999391358970568708),(1620,12544204851622588293140),(1622,1896106160080855138),(1623,1387164214124494853),(1624,13577312601638340788271),(1625,4612235519711112765522),(1626,10847144917140509089798),(1627,99515735441462),(1628,42041541452770861791971978035911262340),(1629,3984960646211910934569),(1630,72845197051661987108421767),(1631,42041541452770861791971978035911262343),(1632,1720442135448633391),(1633,1657386792527462447),(1634,74357830281905344559308966),(1635,574473397570472579475550011524),(1636,1139531116745236676),(1637,126033652911562739270451205),(1638,1112516666678870180),(1639,1035927981732978822),(1641,9187586560124268249257),(1642,102762421355449467036540948),(1643,1153058409173934249),(1644,93997782959210404992401449),(1645,1153058410315161769),(1646,77380439978837750060744888),(1647,124828380101270790168436830),(1648,13577312605485356417069),(1650,11363433067675876753413),(1651,17181376573),(1652,31133566480215799031472148),(1653,139104932995255),(1655,1153058406153371748),(1656,9187519006128850985095),(1657,9445872481460725129393),(1660,1153060608063275196),(1661,122059683774614),(1663,1139547611432943799),(1664,846776247694762153),(1665,8117540287062857785477),(1666,70126147164368727669645445),(1667,504435047391395879),(1668,1040433780786299047),(1669,6004321182253595136336352428212229),(1670,16980279383),(1671,139103723774005)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2652809,get4 s2652809 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2652809 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dbc3388c4906c1 0x17d403e80a50b86 0x1eb41d88791015a 0x2b446a818a80fb) (w 0x312203ec07d010a 0xce4375409d8ce2 0xfe400789190702 0x1e9a088c5a307f6)) (q (w 0x14c43e48207106a 0x1e842e587630c1e 0x2e1406b82410b7a 0x1e4430686050222) (w 0x1304329879300fe 0x4dc25284ed060e 0x2b403e87530762 0x18bc3e5407d810a))) (q (q (w 0x21661e87c680ff 0x144a056c7910f5a 0x9ec2dc85d719d6 0x1f403f87cb0f42) (w 0x1f43e5407f815a 0x18b420c818a815b 0x18bc362818a8223 0x1fe03f80ad0222)) (q (w 0xbcc586859b10c1 0x30b413340ad823a 0x71e062898e8223 0x208a103c5591361) (w 0xfdc22c433f900e 0xec613d89c486c3 0x13721dec88d0819 0x9ec549441989ee)))) (q (q (q (w 0x119e05b863c88bf 0xdec1ee856517a1 0x50462a44bb8336 0xe461c88072897f) (w 0x10c654583ab0861 0x110c222849b0689 0x10ec4a783428a87 0x137c271826d0ab2)) (q (w 0x12fc4b982568abb 0x159610a80a9016e 0x1816161814b15b5 0x137c26e804f02d1) (w 0x8dc40786028c1b 0x180e15680bf090a 0x2fe05f885d135d 0x1872307c27910cd))) (q (q (w 0x5f2308c5390576 0x47402f88fd0396 0x198e1798a148c43 0x1b162528d0909cd) (w 0x2d9236cc2a30fd5 0x30d43c446eb855a 0x31842a487830f0e 0x123a378c51b0942)) (q (w 0x11ae214842508d6 0x2d4a391c2cd103d 0x24e23c1c5ef0566 0x25f447d479389ea) (w 0x1d0c29747eb826e 0x13ac26247438d46 0x1ba40f48b828fdb 0x24aa403c19b02c6))))) (q (q (q (q (w 0x18cc52e481f844e 0x20fe0128894906b 0x1eca409c2151025 0x21b242ec1e100fa) (w 0x238c39748618a16 0x165c61c486784fe 0x13f4581486d815a 0x22362988aae90e3)) (q (w 0x125a44ac38b163d 0x1fa4441480b9016 0x211a454c5c30eca 0xc9426b48d3875e) (w 0xfb4206414d829a 0x24a2057c0af11ab 0x1fe42a487ef152a 0x23f64fc81f491e7))) (q (q (w 0x21b2485c2c11489 0x14843ed486d8176 0x2a1426847db85de 0x1b5417e492989a6) (w 0x172c4f787649273 0x20643f488de928f 0x175246fc5c70eca 0x329c359494f8b6e)) (q (w 0x2b9a4bbc2150d5a 0x146445846398c72 0x268601980f2930f 0x17143b786510dd5) (w 0x269623c87669347 0x1f6a4d7c34b0961 0x2e432147db8902 0x79c2b140ab8156)))) (q (q (q (w 0x31624d8c4e309ba 0x86410b8a3300aa 0x4745f088ad02f2 0x8844718b109373) (w 0x273e3688928938b 0x29c24e8c05f1805 0x146c5dd49dd89ee 0x31e11780c693bf)) (q (w 0x2e7a4eec5b513b9 0x1f4442349e78a92 0x121c23f82a7055e 0x2e2444947d19212) (w 0x27de011836a93df 0x27e6626854f1045 0x1a8c40882af0bf9 0x164c2c8840a9417))) (q (q (w 0x22c45f487d08817 0x1d943f4851b0bc2 0x1dac38087630ff2 0x102e20585fa8fa3) (w 0x18ea325c4850c95 0x18e43f14a138152 0xcc418c463987d2 0x12f4212431989ee)) (q (w 0x8d2198c24b162e 0x8d642c87e91202 0x210a05fc2ad017d 0x16d447b44bd80c6) (w 0x81e19d82069087 0x340a47bc14711e9 0x18cc5584901805e 0x28c62dc827b142b)))))) (q (q (q (q (q (w 0x2d12524c5330981 0x17c52a4a4f8932 0x119e054846694a7 0x8ea52ac4a50df9) (w 0x29d253bc0b3055a 0xebc5fd4a7587f6 0xa7e0de829e94f3 0x1bd23f6c4a50fd9)) (q (w 0x30c2114a838932 0xae459b4a8587f6 0x113c2848bc6951f 0x69c0d2823a9527) (w 0x2aae29d8c42952b 0x26c41bd83bf0631 0x25ac21b43198832 0x106606a87e5182a))) (q (q (w 0x6824b5c54f08f5 0x273c34e4ab183d2 0x12644268444939f 0x39c1fb882f1406) (w 0xf861f08afa9573 0x10ec40389511705 0x2aee06f800e900f 0x2292563ca7b01ca)) (q (w 0x2ac239bc6c30e6e 0xa4c2c7858d0386 0x256c0d28ade8b1b 0x26bc4024ab18a3e) (w 0x1dd43bd88750e56 0xe7441f472b8942 0x20fe09984c3098a 0x12fa4d7c05d06a9)))) (q (q (q (w 0x207c1714ac98436 0x18cc27e85d4903f 0x1e3439b8788959b 0x151c41147378c4e) (w 0x8044d68a608f13 0x110c23785b28f1b 0x81a04cc0950132 0x14cc63d42078b76)) (q (w 0x39c2df844888df 0x17402b863c94c3 0x1dce099877280bb 0x16dc22683f7087d) (w 0xd3e366834e95a7 0x1e32543ca07150d 0x1ec0e0478d8c62 0x99422441c183fe))) (q (q (w 0xc6c26841ff8b62 0x9961f38597087e 0x129427681e709c5 0x15842b185bb066a) (w 0x238647086288ac3 0x2c02103c4e9040d 0x3841364ad98682 0x19b256dc5bf0452)) (q (w 0x3a199c0670666 0x19b65938b0f012a 0x11da07bc0f70145 0x171223bc421183e) (w 0x19b45324aed8fa2 0x2bee1fb844d15ea 0x2082580c1e90ac5 0x2fd2581c309127e))))) (q (q (q (q (w 0x284a582c4a509de 0xea42184a13816e 0xa4c0da81de8753 0x77e0598794836b) (w 0xce62de83390a59 0x91412f8b0109bd 0x10c611085bd0142 0x88412282630c91)) (q (w 0x25540f4827084c7 0x10c2324c5bd02c6 0xa4c1c083430ed2 0x16f437e82710786) (w 0x16a40068221094a 0x27c04d83ff07f6 0x97c12244318802 0xe0212fc2210526))) (q (q (w 0xc543cac5450f32 0x8fc26284c3073a 0x16f4050826f056a 0x16a40ce800b094a) (w 0x100404f83ff07f6 0x97c21884de8143 0x12942de809b0142 0xe043b483428143)) (q (w 0x9c41e1895101c2 0x17c400686fd09be 0x88405085b30532 0x360cf85bd094a) (w 0x1314261839d0f29 0x25413782410ad2 0xa6400682630186 0xa6c2f782970be2)))) (q (q (q (w 0x16f40ce80a10b66 0x272a006c221094a 0x68409a84c30386 0x28600684a502c6) (w 0x90426185351601 0x1924138826d0342 0xf0c0068221012a 0x129405084df0dfa)) (q (w 0x70c124423f8b7a 0x26420e1c1350986 0x8fc0e181a104e6 0x16f400680a109be) (w 0x263a006c221094a 0x3c09b88c90ad2 0x12941668273118e 0x1eca050c00d0442))) (q (q (w 0xce4007423f80c2 0x70c262802d0ad2 0x3411084a5026a 0x1bd452483808387) (w 0x9c414c85b307f2 0x88426d8343009a 0x12943a48aa90342 0x9062ac85bd0142)) (q (w 0x59c12fc137001d 0x9b647d800e84c7 0x138c131c16704c6 0x284252800d0482) (w 0x4dc13642418b7a 0x98c26f426d801e 0x16f4050800d094a 0x134324895084c7))))))) (q (q (q (q (q (q (w 0x129413681670dfa 0x98c050800d0442 0xce4464800e8143 0x129413180a10482) (w 0x3413640a1801a 0x17c51f4241894a 0x16f41a0852c84c7 0xad42ac854484e3)) (q (w 0xc4412484c30702 0x1294007802d145e 0xb412f84c4805b 0x58c0e181a11116) (w 0x8842de84e309ba 0x2841388241001a 0x182c2a2402d894a 0x6842d98163198a))) (q (q (w 0x9241c0888b07fa 0x131426185690622 0x16f40e1800f026e 0x9c4120800d0442) (w 0xb419d8335094a 0xff445a400d8142 0x2861398268805b 0x88413982cd16b9)) (q (w 0x1b12006c00d09b2 0xac447181c39322 0x16f41398a010eee 0x158a120c00d0442) (w 0x186a12fc5f306fe 0x4d44e542978916 0x7a414cc65911c6 0x12942de816709ce)))) (q (q (q (w 0x59c11080a1001a 0x264c14c40a18b7a 0x9be13985bd04de 0xac447182b70385) (w 0x9bc04a800f0ec2 0x16f413982410142 0x20c2006c00d0442 0x4d451040a181d2)) (q (w 0x90637a84c08387 0x1092137c3e9017d 0x17ca18ac3f9165e 0xdc21fec951033e) (w 0x32d2200c30307ba 0x2232196c32d09c2 0x10c62988c7b14b2 0x122e12a8cb504ad))) (q (q (w 0x2254458838916e9 0x1db445e87650fd2 0x76441144d98b86 0x16e467f44db8fae) (w 0x6c60d8839089c3 0x183a07bc22b01ed 0xadc68043918596 0x14b606287ea89cf)) (q (w 0xec22acc28510c1 0x39c39143b18b72 0x183e16487828c17 0x270214cc2cb0531) (w 0x18c457b46498c62 0x12e624484b88d8b 0x163237ec59f0f25 0xec19641b5836a))))) (q (q (q (q (w 0x163610a85ea865b 0x15722f5c5531595 0x16d418c455d8b7a 0x3ee1bf80fa8633) (w 0x1c8e11489cd001d 0x1da610a88c104ad 0x1832237c30508dd 0x7762c484df03ba)) (q (w 0x12946528131198d 0x220c0d6889a8eef 0x1fa43b786510556 0x178450547838eca) (w 0x18cc59e479386f2 0x178c22e85fe8f2b 0x9cc32c82688bc7 0x20c650281768fd7))) (q (q (w 0x1312430c2ad0ff5 0x95244ac4ed0616 0x2072145c28b0512 0x20762dd84a509da) (w 0x18c429889b712f1 0x5c0098b0c916b 0x75c44d817912ee 0x4742508215028e)) (q (w 0x4c41ab81dc8027 0x12942dd84dd026e 0x7762748c7b155e 0x3545738a790865) (w 0x2556141868a86af 0x2e602d80b901e5 0x25de0f0807d0f6d 0x21fa4c7c7430ae1)))) (q (q (q (w 0x208a4c8c105020e 0x171a1d6c3ad0756 0x324c0d047838f06 0x135a4dbc5af044e) (w 0x2e9a4e0c1d103b2 0x1632406c3e9101a 0x5e435f805b0e72 0x163608e81d704ae)) (q (w 0x1e5c4e5c2810bb1 0x1c242cc88f0939b 0x2ec08e886d015a 0x20643ef8816815b) (w 0x21b61a189b0902f 0xd760ae835d0ab9 0x157606a81470ed1 0x7a41a1804d08e1))) (q (q (w 0x7ae4a883c303d6 0x29c41bd80091421 0x235a238c4a51362 0x19c432880f302e6) (w 0x2ec3ec88ab0e2a 0x1da610a83e901aa 0x2faa07cc0f9148d 0x104420683eb07da)) (q (w 0x30e41c7884a8fb3 0x1de2478c2f30822 0x50c26947798cc2 0x250c520454d8a9a) (w 0x8c44442f185e2 0x261a500c5ad1696 0x18c4067498788f2 0x8441f1898a819f)))))) (q (q (q (q (q (w 0x5c00e8a3c9317 0x7160e2897e940b 0x2ce20b6c04302d9 0x2d84660497f81a2) (w 0x6a447e4a0b908e 0x312247ec5710aea 0x2ffc60a4a219322 0x3543b786c30ec6)) (q (w 0x1261e28048947f 0xb9249ac93511c5 0xba2520c2b90c5e 0x260e31982e51306) (w 0xae43c687711255 0x21144a04771841e 0x1b0c34b88309283 0x238c3cb41418282))) (q (q (w 0x291e15c87969063 0xb6a465c38b1195 0x212451d42db8642 0x56413f88e310ce) (w 0x28ee51f8bda90cf 0x2fec5c94a3f8b92 0x13a45544005800a 0xb0414844e9894a)) (q (w 0x92a10dc5e90436 0x1f8a148c97b16aa 0x33045264a499066 0x1f5c31383b5108e) (w 0x1f745618b6094b3 0x2aa6109886094f3 0x1ff60ae87fd16b9 0x24da565cb0306d9)))) (q (q (q (w 0x874564495d92ba 0x18bc49888cc9593 0x260a498ca9b0572 0xa0431989b51006) (w 0xae43b882ea9307 0x1e5c4c187c88ee3 0x26d628185d49307 0x21f42ac81e30375)) (q (w 0xbac14981b506ca 0xa14107881505d2 0x16320dac5090c66 0xac43841bb828e) (w 0x14241838b091112 0x94c0fb436588a2 0x336400981a91752 0x51c10a8cbb1816))) (q (q (w 0x6a635b85fa8027 0x200c16785351721 0x2ec2ae425385ae 0xfa45c58a7685af) (w 0x1ecc3c8811d0f7a 0x20ec3e687c5089e 0x9ec5a78a3108be 0x1e840da85090c66)) (q (w 0x253a22fc9830f92 0x1eca284c5090c66 0x16842d1836505ae 0x95c66c87c5159a) (w 0x1e4410a822f028e 0x2c843e342d781aa 0x18cc28487bd05ae 0xfa405f87cc85af))))) (q (q (q (q (w 0x11443de87b303c2 0x117c10a82d7089e 0x6d64c187c9036a 0x95c35d885910c1) (w 0xd9608e8a7685af 0x6ea22fc1b50f59 0x3bc0bc41bb842a 0x194450f86b90a13)) (q (w 0x33406886c30d2e 0x2bac574876f0582 0x76a2acc1470b92 0x74c2aa814b173a) (w 0x276c0ed455d8586 0x74c2aa814b03b7 0x22e4214414b8586 0x3a2c6c4790bf2))) (q (q (w 0x112c55c45f98452 0x20ee1398796902b 0x29da438c2191835 0x207c17c48339066) (w 0x207e15688a885f3 0x45441948b98a32 0x253e05d87069067 0xb2c495853b1659)) (q (w 0x14ee1bd82c70cb2 0x2eea4c1ca630f2d 0xae44a04a1f8a32 0x1d7631882730eba) (w 0x8ea1dbc279076d 0x25061558883035a 0x258a531c0671979 0x1ecc3b38309018a)))) (q (q (q (w 0x1d842f082a1123e 0x1eca4b1c22104e6 0xa844e9891f134e 0x258c0078095048a) (w 0x2e124b1c22104e6 0xa844e9813b134a 0x27c04a8849048e 0x1fac0258273001e)) (q (w 0x1de425a409f8442 0x11fc25087df0bd6 0x4543e38765090e 0x1f144cb85c510fe) (w 0x71c15088e3048e 0x27c0088761018a 0x10ac4b18455080a 0x196406585e104e6))) (q (q (w 0x12e11087eb0096 0x12e02589c70f79 0x12c15b876101c5 0x38a025c22104e6) (w 0x2e1204fc27317fa 0x1156552887f08f2 0x38c18480c516dd 0x27c150891f0f66)) (q (w 0x12c2d185bf0f7a 0x29b422a404b8f2e 0x1d9c3d984790412 0x99c3de816100c2) (w 0x19641c885a30b7e 0xa8415b88e3113a 0x27e2f0822104e6 0x99c09f875902ed)))))))) (q (q (q (q (q (q (q (w 0x170c3b78697059a 0x21240078a630f22 0x8fc1398c29022a 0x27c64385bf0f7a) (w 0x1f34025809f0ec2 0x9cc3d687c908be 0x14ea025c7970442 0x27e1ee8aab09e6)) (q (w 0x9cc02586310ee1 0x1112025c7c90f2e 0x9843de884d0896 0x24ac04f807d1532) (w 0x17b42d4859f058e 0x18c432c85390c2e 0x162c2a38ae082c3 0x27c0b08bde8413))) (q (q (w 0x196429c82c71256 0x326c5f8409f8c62 0x27c3d64161845e 0x27e16589ad0f92) (w 0x17bc304892b0b15 0x97421f85b3078e 0x1fcc1eb83c1065e 0x18c41fb844b0d8a)) (q (w 0x11e4358425d8b7e 0x326c2e481610eca 0x1f1408e825d0f66 0xbe4318822f0f22) (w 0xedc32484a70b7e 0x1eb40258631013e 0x25dc3e041618f92 0x98642e87bc84bb)))) (q (q (q (w 0x36c079416182c2 0xb1e2df881484e7 0x13cc2bc8aff04c1 0x18c430e8cf905ce) (w 0x14dc236848c85cf 0xbe631882c70c2e 0x1efc30b81df143d 0xd3417382f90f1e)) (q (w 0x62c31883b70c92 0x33a0efc0cf045e 0x12c0b081df0bde 0x5863e487ad013e) (w 0x27c0b0819f019d 0x1944608409f8f92 0x1f143c885c90ede 0x33e025809f0542))) (q (q (w 0x13fc29883e30b1d 0x80431887ad019e 0x2bf43e4809f135a 0x158a04fc7c90c62) (w 0xc342a240cf8c66 0x13ac25287ed0986 0x158c30641618272 0x2cf2100c19b03bf)) (q (w 0x8b401642e78c5e 0x1bf42188a96805b 0x10c4400422d960a 0xcbe026811285f3) (w 0x129465286cb0eed 0x26dc1ae434d89d6 0x1d2413e8cd70afa 0x2ada1aec4a509d6))))) (q (q (q (q (w 0x2aca1c8c167146e 0x341444c83130742 0x2f4a1dbc4eb094a 0x1052218c2370152) (w 0x97c483443f8c0e 0x6740cd84a50b6a 0x2d8a0b0c00d02c2 0x201c21f425f8a8a)) (q (w 0x9f40ae8bc916d2 0x2f2222ac4eb094a 0x584007435d86ba 0x25441bd8ab71132) (w 0x18bc27584a5019e 0xd0a067c27b157e 0x157c0f4893d0722 0x113442180cf02c6))) (q (q (w 0x21b2067c27b12ca 0x6fc09c837b0012 0x16d455987ed1126 0x1eca0b0c4eb094a) (w 0x1e5c3ff81638c9a 0xe4613d8abf001a 0xdfc0ce85f3120d 0x59c1a1825f001e)) (q (w 0x137c26e830d0626 0xe4442180cf02c2 0x3427584a50b6a 0x9ec55f862f1462) (w 0x33c4918162819f 0x343cb87ff09d6 0xe02067c27b157e 0x7843de41618622)))) (q (q (q (w 0x33e06787a0833b 0x11543fe83390e45 0x33c13e8bf306ba 0x33e25284eb0f42) (w 0x195a188c15d05b1 0x5741888be310f6 0x2f5c20a88250b6a 0x10fa188c27d09f2)) (q (w 0x99c2d787170876 0x57413e85b504d2 0xb621aec4f9171a 0x13e4412815d0b6a) (w 0xe460de808885b3 0x68409e82930e5d 0x10400780950722 0xb645f18189031e))) (q (q (w 0x2c041e48a7f02ba 0x254438b85af16a2 0x33c188835d03d2 0x7a0f4c27d09f2) (w 0x9f416c81890722 0xf141dd837b02ba 0x13e45c6843b0686 0x21945c1804d0622)) (q (w 0x13e413e815d03d2 0x7a6461840a803f 0x163200fc01f0f41 0x1f7c3c28bb9014a) (w 0x39456c4293823a 0x12140f488ce85b3 0x216448841e98a36 0x11e411a4311823a)))))) (q (q (q (q (q (w 0x210c03f42358622 0x113c19a83188623 0x126c224431989ee 0xb4c471435d8676) (w 0x32321c8c2210ea2 0x1fa444f43bb859a 0x23721e2c51b0fbe 0x30c3d9848507d2)) (q (w 0x2943e2851b001e 0x102c0b383ba8817 0xb4c4e283910bc2 0x1eca0b3c7bd0442) (w 0x59c3e681e10622 0x18f20b3c9c70f7a 0x31f463f8aa3000a 0x101c24f83190f7a))) (q (q (w 0x132c65184b305f6 0x19ac05687ad080a 0x309c5dc87870e1a 0x47435b89f10902) (w 0x25aa002c7c50a36 0x9a415f86271982 0x23944dc8213027e 0x27c400287310ca2)) (q (w 0x1bec62d82ab0bc2 0x2ee435b868f0f0e 0x4742da851b1936 0x1e443e281670f2e) (w 0x255c05687ac800b 0x143e681e10f7a 0x59c3cb87910f8a 0x1e5c6188790800b)))) (q (q (q (w 0x1f2400f87a102ce 0x2472188c0cf0f8a 0x1f340c587bd0ffe 0x59c00287b30622) (w 0x7c06787c90f42 0x1eca002c7a104f6 0x18cc556401f815a 0x163d0800504f6)) (q (w 0x33e3d8818b0f55 0xebc1f7821d0db9 0x106463e80b915ce 0x1c2437f86710fca) (w 0xfa426588c1081e 0x15ec53f40b981aa 0x27740f3804306de 0x1294002824d127a))) (q (q (w 0x16d4278879482cf 0xb6005802c83cf 0x158c538837b197d 0x1602188c4a512a2) (w 0x1ddc65288a3004a 0x13ac25285b510d6 0x89406182488633 0xe463198b2086df)) (q (w 0x10821f7c2850d15 0xa42203c3f7089a 0x130c3f6830d166e 0xd41ab440b894a) (w 0x10ee098840a882b 0x13e4252883f0699 0x6760ce87b2869b 0x16d4306895102cd))))) (q (q (q (q (w 0x13ac2528005049a 0x2b2412c41679626 0x1fc686443f84aa 0x18bc59e818a80ff) (w 0x126c56944558b6a 0x32c1e0446d8676 0x16d42af831089f3 0xc462758005049a)) (q (w 0x6a608e851b0351 0x2c5229bc90f0fd9 0xa042ed453b8c5e 0x1e5c2da84f70af3) (w 0x24041408b708af7 0x2a1400789d7018a 0x16062da89ca8afb 0x2a922c5c3f705b1))) (q (q (w 0x282a2c6ca5b0b62 0x11fc24382a7055e 0x1fa43fc85fb1212 0x1784079866b0cd2) (w 0x3543e6851b15ae 0x1f143e4805f00fe 0x143c887ad0f7a 0x174c2c680a509e2)) (q (w 0x25542be800909d6 0x1fe2be85810b16 0x1e5c03f85b50af1 0x6dc03a407f8af6) (w 0x43a03ac08b010e 0x2416a829501d6 0x105c5528245093a 0x9342d883f907ee)))) (q (q (q (w 0x704471408794be 0x29458b833107ca 0x27c43c086711892 0x1e443d687c90f8a) (w 0x24c44aa87cd000a 0xa042ed81e712ca 0x9449a408b8b6a 0x2c5c235833107ca)) (q (w 0x1ef416c800f018a 0x176427280870116 0x142da85db14be 0x11e40f3893112aa) (w 0x15ec03f828112ca 0x67c306407f8f2e 0xdf457783fd0be6 0x12940078a11044a))) (q (q (w 0x16d4002824d08e2 0x1ecc0f487c8810f 0x24c43d687cd0f8a 0x15ec3cb828112ca) (w 0x1fe3cb81e700fe 0x22e27584a50a6d 0x16d4141834d10d5 0x3ae275807f0f2e)) (q (w 0x95421f85991259 0x30ac1e2868e836f 0xa042e8874e8383 0x2f1214ac07f0f2e) (w 0xaf416182c1090e 0x1f9c3f281b70bf6 0x19ac33487df0fd2 0x2d8215ec51b0bc2))))))) (q (q (q (q (q (q (w 0x10641c982550926 0x1e043ba877f0d86 0x25f412389e50426 0x2940818105020e) (w 0x47c08c82bd1892 0xa0408a840b0f8a 0x1ffc22a800501aa 0xa5459e805f15ae)) (q (w 0x1e5c0f387c90b6a 0x40e03f84510f5a 0x12fc1e283230079 0x2c4053810513b2) (w 0x12da01ec05f01aa 0x19ac15e87df05ee 0x197c03b803d1892 0x17c56b86550d42))) (q (q (w 0xb04161851b01aa 0x7cc15781c0807b 0x1cc4058809c80ef 0x27606a81b7087e) (w 0x1aec1e281090f09 0x146c03b803d013a 0x138c0f584de807b 0x2c43fb852480ef)) (q (w 0x124c62482c10b36 0x1d5c12c8257175a 0x1f9c3f284190cde 0x5e434686950d2e) (w 0x3542158077027e 0x1f1204ec05f15ae 0x40c04e84a5007a 0x11443d681e70f92)))) (q (q (q (w 0xa542da8b3d0ffe 0xf603f80050f2e 0x27940fd8cad0ef5 0x146c30982a111c6) (w 0x16bc24f84e71006 0x12f443388b6813b 0x1f24140809d041a 0x1fc228842b03ce)) (q (w 0xa542da8b3d0ffe 0x27601e87910f2e 0x1e4404e843b0f89 0x79c140807f007a) (w 0xf614a84550f2e 0xfa40f38cb30f91 0x6743d987cd0bc2 0x2763cb842b007a))) (q (q (w 0xd645598519188d 0x12940758cf113ba 0x79c126809d0f8a 0x114c2f083e9000a) (w 0x1ecc3e6879700fe 0x276215803d033a 0xdac17680b50171 0x5a44a88a7f1232)) (q (w 0x3ac4b787910c1a 0x79c12687c5094a 0x140ce87b30692 0x1fc01e845309ee) (w 0x2743cb85b50856 0x1f341f485e11966 0x10ac01e87b3033a 0xf63cb81e70f92))))) (q (q (q (q (w 0x1eb204ec1e90ffd 0x11343d9844f03d2 0x1f2403f803d0f7a 0xbaa05cc79703ce) (w 0x1f3415c8a4119e6 0x1f24140809d0172 0x11343d9879703ce 0xf43de844f0f5a)) (q (w 0x2cdc125409d80fe 0x4dc2b4808b0986 0x11c421c8341010e 0x129427583190c5e) (w 0x113c04e87c519de 0x132c01e87bd089a 0x1fc002824d0b6a 0xf63cb81e70502))) (q (q (w 0x1ef203fc54f1021 0xf4043c22f0316 0xb60168cb8813b 0x2e604e844f0f59) (w 0xd24316822d05f1 0x3ae04e844d0172 0x2d8a016c02d0701 0x292c016853d0402)) (q (w 0x8bc002824d0b6a 0x113405c8349007a 0x3ac27584a5013a 0x9342da81de805b) (w 0x67c27584a5000a 0xb6075802d1496 0x249426e8a4b0621 0xd2427584a50b6a)))) (q (q (q (w 0x8bc22680eb0172 0xb604e802d007a 0x27604e844d0f65 0x3ca075c0ad0f21) (w 0x1e42081c6c10cde 0x2743e280ad1496 0xb601680b9007a 0xc5c038839f0119)) (q (w 0x1fcc2038af5072a 0x2fe40f7846d05b2 0x2cc5f086b30d26 0x1eb43c883f700be) (w 0xfbc3178b150f7a 0x8bc0c58005042a 0x1ecc254802d007a 0x18bc58987c4813b))) (q (q (w 0x1eb204ec09d005a 0x2c4c05cc7c501d6 0xb401e83ef0c5e 0xb429d409d813a) (w 0x245409c402d813a 0x2d8c182808b0732 0xfbc0b3819b04be 0x13dc016803d045e)) (q (w 0x1f12045c391094a 0x1f343c8809d9862 0xfbc3e4802d007a 0x319a045c08b0722) (w 0x3cc5f081d10066 0x1b0c33886510fea 0x23bc15582a50e2a 0x2ec1f48639086a)))))) (q (q (q (q (q (w 0x1ef43e287b301aa 0xb43e640eb842a 0x10341c58356820f 0xfa406c8ae51052) (w 0x1f9c05d82150ed2 0x1ad443486ad0fca 0x132c3de80d991ae 0xd24045844f000a)) (q (w 0x11443d9803d023a 0x2bcc12a411f8116 0xebc271832d093e 0x132c21a84330636) (w 0x1f3427b82150b6a 0x4fc01e8349005a 0x319a0b3c00501aa 0x8e45788121054a))) (q (q (w 0x122c0e886831426 0x1c54361865117de 0x1f3410a84cb02ce 0x35408f803d005a) (w 0x132c075411f800a 0x22c3e6844f08a2 0x14254803d005a 0x3ac01d811e81d7)) (q (w 0x22c22787bc823f 0x3cc240841482cf 0x35405d840d15ca 0x19bc38987b31032) (w 0x95c45586bb0d82 0x59c06a80eb023e 0x1401e82150996 0xb404587cd08a2)))) (q (q (q (w 0xfa43d940eb8692 0x22c22880eb02ce 0x22c22887b281d7 0x1f144908cda823f) (w 0x3ac2da811f0f22 0x1ecc0b980d881d7 0x354075825701e6 0x1f9c05984510996)) (q (w 0x218435a866f0d5a 0xb404587cd042a 0x1ef4002803d0692 0x2e2045c08b089e) (w 0xa3c453815102de 0x6c408580f5032e 0x18ec32d86730d06 0x146455988d912e6))) (q (q (w 0x164c1f582ed0c06 0x1ecc24280bf0822 0x132c07980cd01a2 0x1f9c15680b30116) (w 0x21a433a866f0d5a 0xb43e688610d6a 0x2e6002803d042a 0x17c3d7851b08bd)) (q (w 0x1fd401981d11796 0x146455980f104ae 0xfb417680170c06 0x121405f84110b26) (w 0x1f9c059808b0996 0x218435a88690d5a 0x1ecc002803d042a 0x2e601687cd0172))))) (q (q (q (q (w 0x28b41768479080d 0x1cb4156851b0c02 0x218432887810d66 0xf410a802d0f9a) (w 0x126412040bf800a 0x13ac1db8519158e 0x2fc3e285fd094a 0x19443c082ad0ace)) (q (w 0x1f34430846d0bc2 0xf40028215005a 0x2fc1c887c8817f 0x1ef205fc0b90f7a) (w 0x2e605c80bf089a 0x2fe2fe880f15e1 0x17c05986af10c1 0x3ae05980be81b3))) (q (q (w 0x16d403b813f05ad 0x10ac045803d042a 0x129400280b901aa 0x1de2b387c509d6) (w 0x178403b851b01d5 0xf41568005007a 0x2cc15680be80ef 0xb403b87cc8117)) (q (w 0x1de3198a8c805b 0x85403b80d90f21 0x41c00280d5007a 0x117c01687c90172) (w 0xa0c3cb4005805a 0xc140bf8724805b 0x11dc211403d87ba 0x1e5a03bc5ed0912)))) (q (q (q (w 0xfcc31e40b98502 0xadc12140bf8d56 0x48c58640d9826a 0x1bd420340eb85f6) (w 0xd8422040f18fe6 0x41e3b0879681eb 0x239208fc0df0881 0x19442cc859719aa)) (q (w 0x2ec3b288190ede 0x147c12d84b282cf 0x15444fa857482ff 0x65e47487968317) (w 0x1e5a0cfc2250f2d 0x27cc2ba41b18ea2 0x279421841b78aa2 0x178414e82a5042e))) (q (q (w 0x77e31886108383 0x256a0f3c147147d 0xf441aa41eb835a 0x4a43cb41fb9196) (w 0x80612187968253 0x1e5a112c2470f2d 0x9dc3cb422d848a 0x90e15887968483)) (q (w 0x1e5a122c2b70f2d 0x92c3cb42478492 0x30e06187968493 0x1e5a062c0c50f2d) (w 0x4bc3cb424b84fe 0x96613a8796825f 0x1e5a110c2210f2d 0xad43cb42238446))))))))) (q (q (q (q (q (q (q (q (w 0x4c6098879684b7 0x1e5a09ac1350f2d 0x8bc09c4137826e 0x4f6117813c8273) (w 0x1e5a12fc8e70f2d 0x264c3cb4275912e 0x9fe4bd879684ef 0x1e5a140c8cd0f2d)) (q (w 0x28e43cb428393c6 0xa562728796851f 0x1e5a158c9c70f2d 0x28743cb42b5888e) (w 0xae63a78796856f 0x1e5a15ec9ab0f2d 0x20b43cb42d595f2 0xb661178b4a85af))) (q (q (w 0x1e5a17bca6f0f2d 0x2eac3cb42f98b9e 0xc5e5f687968623 0x1e5a18ccc290f2d) (w 0x8bc64d4323996e 0xcc65118796865b 0x21ba1a6c70b0f2d 0x23243cb4355845e)) (q (w 0xd664b6879686af 0x1e5a06bc0d70f2d 0x14b43cb40fb81f6 0xdf61178c7886c3) (w 0x1e5a1c8ca8f0f2d 0x21243cb439394ea 0xa6614c8796872b 0xc52136c26d0f2d)))) (q (q (q (w 0x8bc5974315845e 0x71e0e38796876f 0x1e5a0e1c1c30f2d 0x1fac3cb400d801a) (w 0x7760ee879687bb 0x1e5a1f2c22f1401 0x1e543cb43ef8c96 0xa46148879687e7)) (q (w 0x1e5a1b7c36f0f2d 0x8bc06743fd8eba 0x8be2748796819f 0x1e5a173c2e70f2d) (w 0x21e439040d981b2 0x143db440b85f6 0x34464544158f72 0x10662528894882f))) (q (q (w 0x2cd425284ed06aa 0x1f5c1da880a86ab 0x27e2218c5e10c4e 0x1dac38087630ff2) (w 0xeb464083528873 0x10fe4b980f28877 0x1d940608ccb0475 0x202a223c76f0ca2)) (q (w 0x2ea461d445395ca 0x134a22ac21504ae 0x95a235c40d0b2e 0x2dc67241038206) (w 0x229c160845488db 0x294c22ac11b022e 0x1ab435987e70d26 0xa244f98c5e88e3))))) (q (q (q (q (w 0x22a45f4857318ae 0x1dac38087650fd2 0x1d8c3fc882315c6 0x11de2f085c518d2) (w 0x105620a81e10f81 0x2c22240c2a1048d 0x114188826d0b5a 0x12761c9836706e2)) (q (w 0x12de25f80590c85 0x146c2918c25024d 0x28244cc8436824f 0x28ea21bc7f90fca) (w 0x19c451044bd828e 0x10da26ec5c70ede 0x1d8c06a89610c46 0x306412344e58b8e))) (q (q (w 0x192445a839b0b56 0x291c318884512f2 0x13a613c861289cf 0x1dbc34b89270f22) (w 0x26b416387ad0b86 0x1f343de87b30f42 0x13c642e87cc89d7 0x7843e644eb89d6)) (q (w 0x103c1f6863683c3 0x1b4c17f832d00aa 0xe24297873f0e82 0x5dc2b985750236) (w 0x206438088ad02f6 0x1dbc3b2876b0d2e 0xa3c60b809f0b8a 0x1ef43d0879101ce)))) (q (q (q (w 0x26b4274417783c2 0x13ac3e681770f42 0xb0c0e681d103b2 0x5de15f81c90326) (w 0x26320c9c56108e5 0x20641de41cd855a 0x13fc26041d190b2 0x28f2182c3050a66)) (q (w 0x4c426443bd80aa 0x76457544e98a0e 0xe5c24741d583aa 0x1bcc2cc854c83b3) (w 0x32c2275cac5046e 0xf644ea44f783e2 0xc1c1f183668a4b 0x33241c0452d89fe))) (q (q (w 0x14be5a08307105e 0x297c1a388330ea5 0x14de130852d0f9a 0x1b401083e51611) (w 0x146404543e5860e 0x16843d084c10bc2 0x14ee1838a0317ba 0x124427f87890b11)) (q (w 0x6cc0c181388ac3 0x29dc35687f90ac2 0x123c39283a1022a 0x3c1be853b08d2) (w 0x2dcc27f835b07ca 0x14dc296852f0f9a 0x2dcc04a853a8307 0xac45c84c8812b)))))) (q (q (q (q (q (w 0x7642348095001e 0x14bc3e6818306e2 0x13fc183853716e6 0x15fc45d87ca812b) (w 0x8401583710992 0xae5b984ff060e 0x2dcc015866d0f95 0x12ec01e81388057)) (q (w 0x1f2c39284ff0bb6 0x76439283710046 0xac234843d091e 0x13fc18383350a5e) (w 0x1f2a015c0950a5a 0x18b42c2403d812a 0xd6c1e18a5f0a62 0xf40028c01068e))) (q (q (w 0x13fc183852d0056 0x16b4182848e8057 0xedc18a8b091692 0x31a015c3070056) (w 0x10a42d683fb1a0a 0x13fc183802b0842 0x3c1eb83328057 0xc1c1fd838105b2)) (q (w 0x16b415a403d89fe 0xf8c3ea409586ae 0xe4c27f8095001e 0xe02015c3070056) (w 0x26142fe409587f2 0x218453b8595022a 0x1d9432887e9055a 0x13fc18385c70ede)))) (q (q (q (w 0xac22582610f9a 0x3c03383308307 0xc1c5c283170186 0x106c24086008367) (w 0x1d943f481b308f2 0x112c13087cd0b8e 0xc1c27485190056 0x60c09888890b5e)) (q (w 0xf409841b389fe 0xfe444483050ee6 0xf627f81b30b5a 0x6ce29a81350991) (w 0x130428c8c4b128d 0x178427f83070b42 0x1f342e387650fd2 0x766015844b04c2))) (q (q (w 0x60c2b383490095 0x1e4425e87c6856b 0x59466242d981aa 0x17c406181a1001e) (w 0x251c23c80d7170a 0xd5c28c8381012a 0x1d4c2378c7b0f32 0xad43d082d9094a)) (q (w 0x60c0d985c703b2 0x1ef413087cd007a 0xac22584ff060e 0x25606a81e6807b) (w 0xac228803d0f95 0x35e03285248057 0x5963f287f91055 0x3a0c1c93f051d))))) (q (q (q (q (w 0x6ce5b982f70186 0x97a01dc03b17a9 0x9dc13a81a1026a 0x11ec64141358482) (w 0x7664418523108e 0x15240db8bb718e1 0x1c043b187f910ea 0x1b5c49441e78ed6)) (q (w 0x291431386550b22 0x27cc0e58c7084eb 0xeac6318c4c84ef 0xffc0708448851f) (w 0xdc3fa42b58b7e 0x234412342d9914e 0x164c5bf8264860b 0x30420542658a92))) (q (q (w 0xc5e22a88d6862b 0x189c3158463092d 0xcce25b86a08663 0x5c28e86471271) (w 0x256200bc4b50966 0x20f44534347972a 0xd6e16187e70ff2 0x1e440348063001d)) (q (w 0x1bb41ea834e80d3 0x154c24a83b2869f 0xdc63fc87e5075a 0x46c275893309a9) (w 0x8ec2cc82170432 0x34431b411b846e 0xcc2454393819a 0x1a041c988f51806)))) (q (q (q (w 0x19c432881950cf2 0x8542e3876f0d86 0xdec1bf848c8067 0x6460c88790832b) (w 0x60a1bfca470459 0x4c43c841838532 0xeb60cf82248263 0x1eb21d9ccd30f21)) (q (w 0x2e9201ec7b3007a 0xf0e2a48c611276 0x1f320e6c5e10399 0x6343c843d797ee) (w 0xf8e43e8790831b 0x29121f2c6510d71 0xb1431342898512 0xe021fcc595042a))) (q (q (w 0x21321fdc49b0932 0xcdc1fb882f00ee 0xffe1da855680ef 0x2942205c1771981) (w 0x16fc5a1442185da 0x10f628687908853 0x11a63c8828513fd 0x2c92115c22b0c1d)) (q (w 0x24bc0f0447b8936 0x105612e84148903 0x7820ffc5a503fd 0x8841ee448b923e) (w 0x123e2aa860487bb 0x3aa04cc09b0131 0x73c13b409b8182 0x1fe2a8807e8183))))))) (q (q (q (q (q (q (w 0x8d2075c32706e1 0x17dc11941cf8526 0x24425088090cc6 0x1ce43728b5f0f22) (w 0x1f7c650880d0e22 0x7841f48ba70e1a 0x142c3c8409185e6 0x80e10187908467)) (q (w 0x1e42102c2050f21 0x4a43c8412b8256 0x7e60fc87908253 0x1e42106c20d0f21) (w 0x14143c8420f841e 0x9de2878790846b 0x1e42149c5010f21 0x141c3c8437189de))) (q (q (w 0x12de27a87908967 0x1e4225dc4fb0f21 0xa143c8427d84fa 0x9e613c8790850b) (w 0x1e42125c24b0f21 0x6043c841fd83fa 0x1be03787908303 0x1e42031c0630f21)) (q (w 0x4bc3c8406780ce 0x96612c8790825f 0x1e420aac1550f21 0x5643c8415782ae) (w 0x57e0af879082b3 0x1e420aec15d0f21 0x4cc3c8412d825a 0x1b603687908267)))) (q (q (q (w 0x1e420c2c1850f21 0xb43c8415b82b6 0x6260c48790805b 0x1e420c3c1870f21) (w 0x5bc0b4418f831e 0x5ae0b7816a82d3 0x4e209dc16f0275 0x5bc28b413982de)) (q (w 0x13560b78514897b 0x1c2274c16f0a25 0xa64141407182de 0xa0e09884c482df) (w 0x138a275c20f031d 0x1bc51344e382ba 0xa4c14144ef887a 0x138e2de84e28507))) (q (q (w 0xb340ae827904cd 0x5e45158d0689eb 0x2504204417d82fa 0x13fe62083d489f7) (w 0x1406620892d111d 0x2dc07980150471 0x61456d800e802b 0x9e427540238046)) (q (w 0x2d740958658830b 0x190a095c279031a 0xb8a055c0ab11aa 0x1cec4ae44eb8496) (w 0xc3426445058f16 0x9e4134430d8a66 0xd0c02686e884d3 0x136271865904f2))))) (q (q (q (q (w 0x2221a1c1f914f9 0x4e201fc08d007e 0x131c1d281bd004e 0x2b9c26688f4804f) (w 0x22c2044c59701aa 0x1f420a41bd890e 0x6221d2c42b1a1e 0x146c0e744158266)) (q (w 0x56c0748266839f 0x2ad41e0811081d3 0x1f32088c5bf07ee 0x1d943d081cf058e) (w 0xfe20e7c7c90b8a 0x190c36483bd0ad6 0x308420586a10332 0x8ec2ca8219042e))) (q (q (w 0x59c18a8bbb13be 0x194408e80bb11ca 0x1d943ef88190ede 0x1f242e287630ff2) (w 0x1ecc22581ce82cf 0xdc4f0416782ce 0x214407982191846 0x1944338811d17c2)) (q (w 0x241402f87650fbe 0x2cc01bc76f0d2e 0x1dbc34b8c2b03e6 0x66608e87c90b8a) (w 0x9843e680b313bd 0x1f240cc87ad02ce 0x2a410c823882cf 0xd401c80f28333)))) (q (q (q (w 0x1eb433187c4806b 0x2ad201cc277046a 0x4cc47d41cf953a 0x2b2a1dec371094a) (w 0x2ad21fcc4bb066a 0x27ba266c3370082 0x140c4a5849d0b42 0xc6c1e14507860e)) (q (w 0x2c9c0728491088a 0x245a1e1c3f70b6e 0x2214116450b8626 0xa142ed422d8846) (w 0x13a4491450d84ee 0x143e002827b106a 0x144e22080490225 0x4f40d082270255))) (q (q (w 0x63c0c6820303f2 0x63a095c4bb02ba 0x9dc2ed413d827e 0xfdc0e7451584fa) (w 0x1040228ab4839f 0x644667818c8083 0x81610281908a2f 0x6e00e801b0d71)) (q (w 0x10ca135c2a504d5 0x2952219c435075e 0x145221ac15d06e2 0x31f228ac5b908a2) (w 0x34e06983290fe2 0x20144118c7711a5 0x178425089530c4e 0x20c40aa83dc8653)))))) (q (q (q (q (q (w 0x4a40c84245848a 0xf760ab80430342 0x55c20d8041030d 0x88c00786191306) (w 0x92410080c50b56 0x291c125836f0632 0x5646624041841e 0x291c30b4525896e)) (q (w 0x1b0c0a388a48a5b 0x14be3b188750ede 0x1322017c02f0271 0x36209cc2930262) (w 0xf740c440d98496 0x4b429a8aae8a67 0x14fc09684c28a6b 0x6e40df8190825b))) (q (q (w 0x63c09885108373 0x87404941bf830e 0x4fc4c4409392e6 0x81609482048a6f) (w 0x130c17685af0609 0x127c48943058992 0x63402785168993 0x145e03087bc809f)) (q (w 0x63a29dc1ab0c01 0x7f625b81fd02b2 0x15a41ce83910491 0xdc409884c3098a) (w 0x1421c8c24b094a 0xd040af806301ca 0x15c40f7875e80a3 0x52402c41ef8ae6)))) (q (q (q (w 0x5262a5898e80b3 0x21020b5c1e502d5 0x25cc519454b82e6 0x129427686528aab) (w 0x15d642f83d28ac3 0x20645288949184d 0x49c29d45798fd2 0x15a2093cc2b0666)) (q (w 0x88c445433384fe 0x3bc33c828c8a77 0x5aa077c99b0726 0x6bc2fd4047808e) (w 0x10fc34e416b8ece 0xcf6072833c835f 0xd146168045037d 0x1241978344808b))) (q (q (w 0x4c41e287c4837f 0xe5411282a1022a 0x642197c0c3033e 0x4ce03684b30266) (w 0x23d202ec05d06a1 0x213c007434592e6 0xdf42114351927e 0xdb41b3806d072e)) (q (w 0x112c1fb83351042 0xb3407443678606 0xe4e1ed838081d3 0xf1616181d50c55) (w 0x1c043b187f90315 0x5544d6418b8ed6 0x84c214887687b7 0x108e2d5861a8427))))) (q (q (q (q (w 0x2661c084a70131 0x73c1e0882f159e 0xfdc1be83b7018e 0xfdc2268a6515ea) (w 0x10fe1b884c28853 0x22ba253c2350bad 0x126c54145698cb2 0x16dc00284288af7)) (q (w 0xbc260442988f2 0x14c454b85a71656 0x1f12017c62d09fa 0xbe01784c1815a) (w 0x2622bec44f1369 0x73c1e08acf0606 0x2bd41db837d018e 0xfdc203844d14ca))) (q (q (w 0x23aa04cc5b7000a 0x1f1430a84fd0b4e 0x1eb401780ad0a72 0x1f32017c62d1526) (w 0x2643d940c7890a 0xa142ee41cf88f2 0xdf631982330607 0x73c566845f0982)) (q (w 0x1eca0e7c5670b6e 0x16dc23c8469005e 0x1eca017c1cf089a 0x113401780c7818e) (w 0x51c238402f839e 0xede3738504839f 0x9ec22784e90bad 0x18bc2db800509c2)))) (q (q (q (w 0x101e2db857c8783 0x200c4e880831205 0x19bc1c083fb0342 0x17b42f7853d0a7e) (w 0x115430c861d0d82 0x73c3f188d70542 0x1e840a384070f5a 0x1f1c3d9862f0c7e)) (q (w 0x33a43d04083800a 0x1f1c04187c50782 0x20e3d9832d000a 0xf0631782850825) (w 0xf044d681f90eb5 0xe2203c62f050a 0x21a45438a9f11e2 0x1ad435d87350e5a))) (q (q (w 0xa843f18c3f0d66 0x1e8410a809b0782 0x8d43e284a1080e 0xa1459d85d70f5a) (w 0x1ecc19687c90106 0x11e4214862f0f8e 0xbe01785b7000a 0xbc06384790131)) (q (w 0xe613c80e8805f 0x2a9a04cc01d0601 0x89c0aa81a1135a 0x39c30582670b56) (w 0x289204dc279059a 0x108c0dc8021004a 0x55428889ad0ad2 0xe4133835102ba)))))))) (q (q (q (q (q (q (q (w 0x16fc16680e70c16 0xbe01787ca8043 0x16ec59483bd001d 0x16ec59440c787ee) (w 0x3c5ac841481d3 0x9c456d84df0676 0x16fc252815d09c6 0x6e617a89ae82ab)) (q (w 0x31320aac37102a9 0x89e40583af0dc6 0xb0c0e98bb703b5 0x76e115800e83a7) (w 0x8613c809b0041 0xb8a04dc7cf139d 0x39c166826707b6 0x2204578430184f2))) (q (q (w 0xa94155869c86a3 0x20643818be08557 0xbbc52643c190b2 0x103420885fb07d6) (w 0x1f621edc8190fd2 0x209c2688a9f064a 0x11c5a6440790ea 0x44c0248a610b62)) (q (w 0x1265c78be0808f 0x1c243288ce7046d 0x1eb43d987c5119e 0x18bc14282150166) (w 0xc040c082668827 0x104c3d080e7059a 0x18bc2eb84a7089a 0x1f2c01782850b6e)))) (q (q (q (w 0x1dec2cb84068303 0xab40e689450eea 0x1f340e6c5490176 0x1eb43d987c70f92) (w 0x1f2c2268005005e 0x50c34841818302 0x5ea203c4f703e2 0x263a0bdc1430182)) (q (w 0x1c04562811b0512 0x1c1432888750ff2 0x152422987090dfe 0x105645084108827) (w 0x1bcc144840910a9 0x19443fc89a9158a 0xc943ec87090dfe 0x101c2a48413076e))) (q (q (w 0x522209c41505de 0x7443aa81f30546 0xedc37088bd044e 0x104c1bb831f117e) (w 0x105417780ad080e 0x17d421580bb00be 0x11343d980050f8e 0x6fc5bc8616815b)) (q (w 0xe8415f80cb0542 0x189c4e88ac50236 0x194443a87f9091a 0x1bfc22d85e70ce2) (w 0x1244229880b0e12 0x1ecc05d87ad0856 0x5260ca87c70a92 0xd2c2c985971639))))) (q (q (q (q (w 0x6562a48411081a 0x6fe42a81430811 0x26a4562811b0512 0x194443a87f91432) (w 0x5240ca87090dfe 0x2ec2a483cf07a2 0x20c3d687b30f8e 0x2b422685b70c5e)) (q (w 0x20e3e487ad000a 0x19443618147062d 0x1eb40e687c6815b 0x1f2404181498f9a) (w 0x604002844d0f66 0x442041c7cb005e 0x2a6a088c2cd01ce 0x9ec0884181850a))) (q (q (w 0x1ecc1968adc8223 0x20c2db8180832b 0xa141d941818f96 0x1cac3a641cd8b6e) (w 0x89e2a4851b13e2 0x73400287c70f8a 0x1f2c01787c90f9a 0x6063d681810106)) (q (w 0x12e408184f901e1 0x1e842ea8215028e 0xfdc2db84e10c5e 0x3c605980050f8e) (w 0x1f1c10a81cf10c1 0x1408841cd800a 0x3c43e681cd0f42 0x6043e5808300be)))) (q (q (q (w 0x1f1411387fe81e3 0x175400287c70f92 0x16dc01780f109d2 0x1f2c00281810106) (w 0x1c2439e846a81e3 0x522088c0ad028e 0xcb408887a109c2 0x1f1c3e487b30a92)) (q (w 0x604041802f000a 0x20e3d680f10f96 0x3c622785b70a19 0x26fa0a4c0830f96) (w 0x280a024c2150092 0x26a447b84910196 0x142402441818fce 0x152408e81d70376))) (q (q (w 0x26d43e387c5028e 0x113c2db80050ffe 0x52404187c90f96 0x736068832a8093) (w 0x1f1c0c086ad10c1 0x60610a85b7000a 0x1eca0e7c0050f8d 0x1243e481810c9e)) (q (w 0x12604181490f96 0x113c3ff8a5d0f41 0x124458c8c608303 0x152422284430636) (w 0xc5e13d8ad083af 0x178405981a90f89 0x6043e487a1062e 0x20c3e5802f0092)))))) (q (q (q (q (q (w 0xa1450a40498292 0x161c5c840838b6e 0x198c08a85190312 0xbcc382872d1942) (w 0x1f143e387b3032a 0x83c22f86331246 0x8cc2b38005050a 0x1f2c024802f0106)) (q (w 0x6240b681908107 0x154c38487d88293 0x40c0688111015a 0x2b60a3821500be) (w 0x1f1c3d080130f89 0x159c002844d0a1e 0x7e00f87c48027 0x13f4009856708be))) (q (q (w 0x1e8419680ac8027 0x1451887c70f66 0x117c00f856708be 0x4c31988bb0ace) (w 0x20c02487cb005e 0x1f2c0248567036a 0x148c1dc8b608027 0x218404588130d5a)) (q (w 0x1784059847f090e 0x23ca00fc2ad042a 0xc842a488750a6e 0x86404c805c805f) (w 0x1bb4366886114ee 0x157c0264049890e 0x5744b784df0336 0x13625283710b7a)))) (q (q (q (w 0x1761c583870fc1 0x17841938495068d 0x265c09985f88107 0xce44b782cb03f2) (w 0x16f40ae84bb094a 0x1761c7805c8117 0x22f43a58c971819 0x2b61e8873b10ea)) (q (w 0x1fe43eb84db0811 0x129421f41038926 0x5741b884de8223 0x21c45444133894a) (w 0x1f94506823682db 0x3cc335866910b2 0x66e10181a08303 0xb9417481f91359))) (q (q (w 0x1b1440188868353 0xaec40141b583be 0x6a614281a912ce 0x18bc0d48c3d0b39) (w 0x4c3de87ad0f8e 0xd4210cc7cb000a 0x178415680b3003e 0x17fc4f28048803f)) (q (w 0xbc3ba86ad0dbe 0x122c00f87a104f6 0xab42f08493092a 0x1ef43e6870f0642) (w 0x8643e487ad0f8e 0x7e3e580050026 0x1382024c2770605 0x1144024421988a2))))) (q (q (q (q (w 0x120447b87ff0f66 0x216440c87e710c2 0x143e3866b0cd2 0x206a024c0d5042a) (w 0x6ec18d87c50a06 0x1ecc0d484511702 0x1f1c0f087cd0ffe 0x4f20ddc0d5000a)) (q (w 0x95c13b8285041a 0x218435687e711ee 0x12407980530376 0x1f1c059821501aa) (w 0x8643d94049800a 0x1eca09ec1e10f9a 0x2720ddc5150916 0x9ec2dc84511296))) (q (q (w 0x19442a68c6a813b 0x34c38485990e6a 0x1204242826f03a2 0x6ec04e87b307d2) (w 0x1243d0813d055a 0x1ef400287c70166 0x1f2c009801f0f92 0x1fe420187ee803f)) (q (w 0x35c1c040498a92 0xf641c0409d9992 0x1b4033800e81a7 0x4e00987bc80db) (w 0x35e3e581a90f99 0x4f62dc827d0bad 0x1f2c00f863301ad 0x2cc58d881281af)))) (q (q (q (w 0x7c1078013055a 0x4f43d087cb050a 0x35c3e5801f0466 0x35e00f87cb0c66) (w 0x1e8209ec1cf0f95 0x35c009813d187a 0x7c2b387cb08be 0x60406589b28353)) (q (w 0x4fc4b482a10166 0x9ec51887c50e66 0x4f40d4801f0c66 0x1f2c06b805f0026) (w 0x1f2c00f856708be 0x68200fca730027 0x299c1eb8343025a 0x107422480f7038a))) (q (q (w 0x15ec0638ac701be 0x16ec26184c5073a 0x8e43de811507ee 0x194410a834911f2) (w 0x1f1c25283bd06e2 0x2cc00985c70ede 0x319c1a240c78f8a 0x147440540d78d3a)) (q (w 0x276c2318c4d1986 0xa8c06b840b078a 0x1dac38087630ff2 0x4c2e3876f0d86) (w 0xd6c06b40f78356 0x6ac07b85e1054a 0x23e44bf82390e42 0x19c43618763042a))))))) (q (q (q (q (q (w 0x4c2e3876f0ca2 0x31c3e480b301af 0x8540ea81d2818f 0x1d8c3fc876f0d86) (w 0x4c2e3876b0e02 0x7e063801e825b 0xf4424883eb14f1 0x6c0dc8ac7081e)) (q (w 0x1ef40d580330022 0x1843f188e501ae 0x1f243d9832d0f8e 0x20643b78651042a) (w 0x22f43b187f90eca 0x7c22c85c70eda 0x461a480130b82 0x2a454481ad029d))) (q (q (w 0x85444d82370032 0x12842f380be8033 0x15cc3a188470e42 0x23f40fa83cf07a2) (w 0x53438086510eca 0x157432086a70d3a 0x1dbc3618875042a 0x1fe42a4890b0ed6)) (q (w 0x1bac00985c70ec6 0x4c2e3876f0ca2 0x8542ae869d08ce 0x5343b5876f0d86) (w 0x1fe42a4890b10ea 0x7e00985c70ec6 0x7c019c1a719c1 0x15242ae890b0032)))) (q (q (q (w 0x194436182150f92 0x1d8c3fc88750ede 0x442e3876b0e02 0x16f409940118026) (w 0x15c01a83528033 0x1db445e876f0ce2 0xd607384f4803f 0x136026827902a9)) (q (w 0xd6009803504c1 0x1f1401a87d10f99 0x1f242e18349009a 0x1f1c00887a10026) (w 0x4fc37781fe806b 0x39c66f82670922 0x152443a82cd0c16 0x1d8c01787bd009b))) (q (q (w 0x98202bc0130b86 0x9e402b87cd009a 0x1f2400985c30ec6 0x4600887a1006a) (w 0xacc15d88031579 0x3d4530403592ce 0x11b436c404d81ce 0x1c7435c80cd01a2)) (q (w 0x2cc562821516ce 0x25c23a40578026 0x6841768aa7144a 0x1ec13187f3135a) (w 0x44c18d833b0536 0xd242e0804d021e 0xfdc25282cd0b76 0x4fc109407b84c2))))) (q (w 0x214c08a823902f2 0x1a5c03d849107f6 0x32c13087630ff2 0x2cc07980570f42) (w 0x1b0c328805f0ce2 0x129400985c90ede 0xf7 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2040039),(3,3173083187703512612868),(6,127008962437172),(8,131946294714408),(9,983093),(10,11364455386441161293829),(11,59152937974807478700581977515066728454),(12,1071983720276615208),(13,1387146622072692741),(15,1697901044882898951),(16,5132063720527024878536218522345512),(17,64986515060305552884154408),(19,4787215711312213236697871264686121),(21,132506520821961),(22,136901613223976),(23,1022594089789497723069150191689),(25,1657386792661786669),(26,17181941944),(27,933437317691589854942084800532),(28,118209782013992),(29,21460573363691889757585447),(30,1085493412398530632),(31,114361021595783),(32,633901773564504360600534941736),(34,41210936217151953591498793041642553384),(35,569519521387264314459261419561),(36,124826203070192278257057847),(37,824225259779063860),(38,9150584977888137232567),(39,574473698805677192465142054952),(40,127008022519848),(43,11438368464625278984215),(44,10920936402533069692935),(46,4169459612149284053069),(48,8120885333),(49,9195020328),(51,110510113611816),(52,9799016488),(54,110510717607976),(55,13490004008),(56,900795251014271017),(58,936860882209669252),(59,76472749417889753648931015),(61,76473081517828766668595241),(62,139102516093015),(63,4612194986215491715130),(65,4612194981816908308559),(66,1035875747950420009),(67,139103724814389),(68,103374595022301687643037749),(69,72544072604074632231182376),(72,3800484190580992712726),(73,1032561981677117641574324527108),(74,544992185599582249),(76,11953940565911115702309),(77,487303127007544443287889510947295469166636),(78,76472528043444022132899975),(79,1139511319159767112),(80,8523364137141049639047),(81,968371786755506323),(85,14943393974161281957892),(86,108505261770026216487231561),(87,1531274456545533971),(92,16711622708),(94,169331032236068),(96,1720571877149515823),(97,117107988783156),(98,117107988668468),(103,8523359642333554999349),(105,119860794851529),(108,1031422182812975144),(113,12282159236),(116,1040453574143393927),(117,1860055372493676623),(119,732890728431811546300861833237),(120,136903627710504),(123,1382800026888452581532471081678207522137227268),(124,76170296588543660286705811),(125,767592647460862372924252127254),(127,66526695055413),(129,124826202971104288415596588),(131,846777896961876020),(136,1062976521021718568),(141,59489200073338491438781840408640299028),(143,999917878962077843),(147,284376797733341491295310610799421429039327745113473028),(148,95118829191208),(149,571997214337983601443470745640),(150,508950742049398831),(151,90718635196456),(152,125905154768936),(154,626472924587502940611713089588),(155,125905155432500),(156,8892393618947298459688),(157,1026915284114505769),(160,15975128093302922223652),(164,574473698252265859756737200168),(165,128462463042699176935047215),(171,96218475716648),(172,127005338427432),(173,100616522227752),(174,127005875298344),(175,127004801294376),(176,1031444175261311109),(177,14228103221),(178,1860047125552488470),(179,8854982146464458121257),(180,819750800901324841),(181,14020088513051010760749),(182,38093843204517340408025735207143954331585451753476),(183,1108011414696673332),(184,4464621029224144510998),(186,93693780387188791245455369),(187,68177841610799),(189,115465624975075979928346632),(190,63145551070500690278935408448658243592),(191,111234309995293603084910637),(193,1031442524449833012),(194,8892375579258008961064),(195,6789194543930004275240),(196,8560118009300832780328),(197,1697919188234534959),(198,8560118003803140194344),(199,8560118009300832550952),(200,8560118009300698333224),(201,8855477612803018834121),(202,12544740788775009460277),(203,1121500773102043188),(204,169328347742227),(205,102266461077544),(206,16980295892),(207,12013690932),(215,693263953453546403948050579460),(216,1121499673590276148),(217,8449577176790337634356),(218,1153060609002799292),(219,14094969864054763028527),(220,1477227412391010309),(222,208915598770253),(223,7748160274177124702091003992285223),(224,940927521757194292994217672710),(225,9335083949869669654580),(227,8449568153646620778548),(230,98530627489893313900109847),(235,4990007617582793320975727556616290),(236,63140865400599605219497783656528166958),(237,139100771369092),(238,4888650045273899197649841059971124),(239,139104395952301),(240,8322211925),(243,1697919188838514735),(244,563012082606973001),(245,13577312601636193280037),(247,13577434216972436750444),(251,504435047391412268),(252,11879702568),(253,940933566386332928225162371080),(254,8892371076208741384232),(256,846777896962129972),(257,11879686184),(258,72846340749789057327202344),(259,1085494519158989007),(260,633898146602546530434740592702),(261,9445872508951737270445),(262,1450024),(263,16174686248),(269,1878034033922203674),(271,1711436585125773371),(272,12282388532),(273,12550823988),(274,828760198978109492),(275,4612194981816908349513),(277,16980074643),(278,63142711327683824854047714339330146356),(279,1085494519158644788),(281,136905372803112),(282,136904835899432),(286,1720437186975457367),(287,14228070487),(288,136901614297140),(289,12685107252),(290,1107989424463314984),(291,846774597487591476),(292,846777896022474804),(293,12415565864),(295,124826092322162295106363431),(297,77380144830941367941718201),(300,101717106917416),(301,139100906020916),(302,1139537163924217958),(303,1121499673590530100),(304,16980295801),(305,544975691784421417),(306,945894397951657019323762663507),(308,9076653868811560468520),(309,1387177408666705940),(310,70126147164364874680680500),(312,8560329705974398378119),(313,693330445517359356725396832262),(314,63477898173745781884998598458960363564),(316,12416639016),(319,1022420481855488052),(320,633901773785977887723682725940),(321,8892362092100639424552),(322,16711622696),(323,12101528030948740333609),(324,210014103380027),(325,1396149423549374486),(326,732948758531360015135107252228),(327,13577312605487638372397),(328,574473397238435683150463270964),(329,132506789388328),(330,8412688192242478899252),(331,9335178530960543686844),(332,125906900672564),(334,14020088513050473570349),(335,13221798029),(341,1783494176009527342),(344,14429904948),(346,999917328065290387),(347,9445872497402301284404),(348,17181376564),(350,1121500773101920308),(355,1139528917520556215),(361,1040432681274720431),(362,544758000333941088812128059444),(363,1153060609606778932),(364,1396149973036736519),(365,544992185599729719),(371,1139547611433074740),(376,940942028867065720432688177160),(379,968391031362986036),(380,9187591057124946509876),(384,9445872494654797512744),(386,6896603643066257636832965005320244),(390,8892375604549931081892),(392,117107988676660),(394,12545173134338767101957),(396,1112492474402897972),(401,81372182396980),(404,7748766871445798781374069129822252),(407,1032506374852965545266821627944),(408,14094888792662588637246),(409,4706086068665628226504392199807028),(412,8560329705973458854023),(414,9076798001593970188423),(415,68727597809758),(422,1139547610493452340),(423,6652907678793014106880527666061382),(426,76473081517822177854128181),(427,8560320698774203703348),(428,4787215711312250152694669764755508),(430,9076838533990616522902),(431,1477236208014245893),(432,8560320691626237272116),(433,1860047126156468231),(434,1387177411485278249),(435,574474001627558523517201195048),(439,959370085729984564),(440,128108608659496),(444,224306412503116),(446,136905372663848),(447,1139511872741081140),(456,72544072604080680617803816),(457,132505782591692),(458,959370087072161844),(465,131957302001805),(466,1139477233024032821),(468,13209409044479287631951),(470,828752501322965044),(472,136901480038550),(477,101167352037511),(480,126034243351505879311917076),(481,41376602901658492478734476551999905833),(485,132506655056079),(490,504452641725202508),(493,567611759686290796808266758208794422247444),(494,574460400068223072287630721064),(496,9445872508951737245872),(497,8892235968219316289576),(498,1950088878778253332),(503,55615199933282455378272308),(505,1121531563320606772),(506,15052948535398095282194),(508,571993588077164205907767263272),(509,14967038156),(510,1139543211641331764),(511,33854018585813373099032620),(512,72846340893926240267346056),(516,283758665985802284),(517,14093870985746221768751),(523,1261038134985129991),(524,1040457421494190213),(528,1531332183590658133),(529,1139540462862303411),(536,14093875471751313981502),(537,1540278906820091926),(538,1040457421293019176),(539,124830151204843860328374294),(540,1697925786579361840),(541,14094789721716653891592),(542,132506789158952),(544,999917878962077846),(547,1697903792789823493),(553,102762199935973787097989140),(554,11437229052819237290021),(559,16711024712),(566,1387137825644027909),(567,1085494519158907081),(569,1071983720276877513),(571,563016481458995308),(573,118761685901447),(576,22817726549),(581,5839167548),(583,549495786166476847),(590,574473397201542205999301558324),(593,216060880781411),(598,224853684822022),(601,128108474212392),(603,132506789404712),(605,128108608430120),(606,9150666052578913615913),(607,17531453724441157293981700),(612,1044961018638082147),(614,74356907868130568133746823),(618,9150666052579047833641),(620,563016479042773062),(621,210015110283311),(622,4612231001815954939945),(625,8560329705973257527336),(626,8560329648243057811511),(627,9335137994715539210292),(628,8855486620552901754921),(629,9445588753034395418664),(631,1085478024404041768),(632,8322490455),(637,7708078258233090969298211220865044),(639,846784840594570454535097647177),(640,3969998168732257974774681145889250850541551622),(643,5111783786803783824769747535724596),(645,8449581681490282053765),(649,69521425955105635021865110),(651,14362288213),(658,9076883578784056729640),(661,33853944789819433645621292),(662,1153060609606910004),(663,13909340484165022703657),(665,574460400068223070638363279400),(666,1085494519158644776),(669,9076816018191838306356),(673,609136020532996765652469596294),(677,36572035423903963441954825),(682,34154294474150744785346564),(683,33854018585804027250196524),(684,544992183452082217),(686,128461577598983638876569647),(688,1139537714687353033),(690,983018085083682111700768989205),(698,911225422852338105129867214896),(700,126038966321514534566322261),(701,1031446924644491461),(705,9482711949501822779528),(742,544961945942671368),(753,1711436584253612092),(754,309517956776599760057577979950),(773,118209849516210),(784,10920927395334150545449),(795,213856219611140),(798,218254266122244),(801,222652312633348),(802,3318039),(803,224851335888900),(804,1139543212245459132),(808,3547445),(810,216057927548972),(812,12819292332),(814,3318029),(816,213861052039244),(818,1153060608666992819),(819,3350807),(823,3514649),(824,3547417),(827,3547421),(829,3219749),(830,3252517),(834,3252519),(835,3285287),(841,3481897),(843,3547433),(844,1153058410315186228),(845,222657145061452),(846,217707194990636),(847,14757823148216879308818),(848,222105241501740),(849,224854020571180),(850,224307217989731),(853,1878068121400131634),(862,549495783079452719),(865,3547447),(872,3252551),(873,3318085),(877,3318111),(885,169333179736117),(886,217709342736460),(888,4612194981816908365865),(889,762589200042650530363560067078),(890,1031444175731146949),(891,1261054626384470024),(896,3481969),(899,13909259409475521249300),(903,508963389050642505),(905,3514711),(909,544968543817842708),(910,544968543952085012),(912,11363649242107861958661),(916,1878069770868924493),(923,4501501006573151379494),(929,37480722248663321169739820),(930,33854018585810625662386222),(931,37480722248671019093557292),(937,1040457422299799716),(958,115154353777909426801123369),(961,563016477566214189),(966,139104396026033),(969,940872212958121493595920220206),(979,124830151204858703735406647),(999,13208377720165357772847),(1000,207266331369573),(1003,210015110283326),(1005,114860497212371975625351241),(1006,210013029818430),(1007,3416421),(1009,1387155418501275701),(1010,3383639),(1011,3383607),(1012,3416445),(1015,1720443784716410942),(1017,139103053717710),(1020,3383679),(1021,169328817643570),(1023,17249017980),(1025,1564844),(1029,427891448395448396),(1035,15385039467770273890324),(1036,3416405),(1038,1040457422434017446),(1039,68727597793333),(1040,1040449725718405270),(1041,210015110414430),(1047,1139528917520589001),(1048,12685000756),(1050,136905372663991),(1051,999917878962102407),(1052,222105442885678),(1053,12416639028),(1056,544965795038658580),(1059,3320765255823988736044),(1061,3136320334185749331972),(1062,981902929958609095),(1065,9335083949870810767524),(1067,4464607518426269147177),(1069,9445872508950931939516),(1070,16979533911),(1071,1657386792527716400),(1073,9076770979996205916295),(1080,15385134050510213914643),(1081,6247705145132758223098010373619716),(1082,3383655),(1087,68727597662268),(1089,208915598770236),(1092,8560320698775009566884),(1094,1139543212379906212),(1096,2140029502323630850052),(1097,76171182117838041390874820),(1102,9076626847213796294806),(1107,1396149973036736550),(1110,10920927384338698674214),(1112,208915598770268),(1113,1531278304836354068),(1118,3514697),(1119,1477224663142154281),(1122,4706086072895540145821421006397460),(1123,8523251547150365376647),(1127,1531279404817883209),(1130,1531274456545263635),(1131,1387155418165714980),(1133,1711498158918287452),(1135,4612231013362102345748),(1136,115465550341421858787196990),(1138,1387155418031472676),(1142,104465954111549),(1146,1396146124611698710),(1148,36573769570976976991485972),(1150,111225344864146485800189992),(1151,9076770979996205498463),(1154,10920927395334150496294),(1157,210014103363639),(1158,9076816017641746686098),(1164,9076843046387410083975),(1165,15384967400829514850324),(1171,1333105625097642022),(1179,1720442135448969310),(1183,118209782145156),(1184,14020912673427523215380),(1185,14021128846212858519629),(1186,68725181661244),(1187,68727597793372),(1190,1523889),(1191,1697907642758242340),(1193,4095641104608263618604),(1199,140753663131832),(1208,68727597604924),(1209,218256749289476),(1210,68727597678654),(1212,9445872513900143747260),(1216,8892371100950437871782),(1217,77380587633869974691758132),(1219,208923115888765),(1221,16174882951),(1224,8389599253),(1226,1612349146651205670),(1230,9076626847213796245567),(1231,13208332683068834127879),(1232,1261029337617039367),(1233,68727597359157),(1236,15237519568273140015145),(1240,74357793388417197140459718),(1245,103366442483775),(1246,13208377720165559099433),(1248,1612345296145604655),(1249,170428463505427),(1252,544958097450631176),(1254,1153058410315055156),(1261,1720545485649223727),(1263,37783396483985286208233492),(1266,1711436585461653564),(1267,13208377720165358035017),(1268,990910129817329812),(1269,208915598639163),(1270,1711436585461579821),(1272,1711436585461653596),(1273,210014908588079),(1275,70125372288515545213739141),(1277,93695883338531192606916646),(1278,1040453574143418569),(1282,544973491284549637),(1283,1612345298024325127),(1287,841829755485587614731245502468),(1291,1603336998922854436),(1292,1860048775423967270),(1293,210013029621815),(1298,990910129817288852),(1300,1603406269162233892),(1303,108312969494662),(1305,1783487578738401321),(1306,1333121018260430853),(1309,113945723074663231493816342),(1313,13429788191944442880044),(1315,16980090932),(1316,544982288182992949),(1319,1108005919353659542),(1321,10920936402533539455012),(1323,140753663148220),(1324,63473172402020505893931246749171007532),(1327,16913244367),(1330,1121517267924459668),(1332,9076798001593969721415),(1333,13134568224772871299149),(1341,8523395679932774531204),(1344,186925366026322),(1348,6287802010311564371225781291073540),(1349,1612345298024800335),(1352,1531279404817883141),(1354,1387137825576951828),(1356,139104395657399),(1360,972895730502000735),(1364,169336804188213),(1368,13578406981846893895725),(1373,118207634522244),(1376,1139547609352544440),(1377,1720437186371412047),(1378,1387137825308483604),(1379,1040453574210543748),(1382,1121531563320582360),(1383,1031445275377049801),(1384,1121522215726686392),(1386,104466222629048),(1391,1603340847884836900),(1393,68727597809726),(1394,1531276106215890964),(1397,544969643463712806),(1398,68727597834341),(1400,1387141674270367764),(1405,1121518367771648213),(1413,8707908163812835532964),(1425,9076798002144061571207),(1429,9335137996365948010660),(1432,563016481458937918),(1437,1153058408234557624),(1443,68727597662261),(1454,8523251547150365376678),(1456,3320765255824324354092),(1459,4464566959640202780692),(1462,13577312605486698831920),(1467,238048294395957),(1469,1860047126156558374),(1470,4706086072895540253909463344054357),(1475,188022595969046),(1481,188022327394323),(1484,544982288719904821),(1485,1540287703248609299),(1489,1261055728110698504),(1492,1396146124611772457),(1494,1396163716931960851),(1495,139100503179316),(1497,56494725401866776300593047678365106182),(1500,15385071001762416369684),(1505,14093857468346309992470),(1516,124833028351988749761298454),(1519,9445872506201615990972),(1525,27203967239142594794635270),(1527,1396163717401862197),(1532,10920927384338698674184),(1538,405368501919383624),(1540,10920936392637465042952),(1545,463918595274367014),(1557,1333105625097642020),(1560,563012082606710825),(1563,34156176249234388490338350),(1564,12544240880419607224340),(1566,463918595274367017),(1568,1540287703517159497),(1570,13134536697925339521029),(1574,1657386791655301168),(1575,1477224663142137897),(1576,37782252628212985899630636),(1577,10920756244804012417032),(1584,1720443784716410974),(1586,1657386792661942317),(1587,30829748429675369062522886),(1588,13909408048608216727629),(1591,11363649245956488470569),(1592,1612356293946564646),(1593,14094924823110016024614),(1595,1612345298024652847),(1597,1085497268072390852),(1598,1261055727171174407),(1599,14094852772111974023247),(1600,210015110160455),(1602,807160482324201356930176049158),(1604,732949363068065805943653335046),(1608,68727597293607),(1612,1531270607114051604),(1614,1878099459092267090),(1620,12544204851622588293140),(1623,1387164214124494853),(1625,4612235519711112765522),(1632,1720442135448633391),(1633,1657386792527462447),(1636,1139531116745236676),(1638,1112516666678870180),(1646,77380439978837750060744888),(1661,122059683774614),(1669,6004321182253595136336352428212229),(1671,139103723774005)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2652809 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22fc17783cf08a5 0x1244026831b04c6 0x1d9440c83490b82 0x98442e876d117a) (w 0x9a04bc0130b92 0x10341e6853d08f2 0x5841f388bf0702 0x29ec221831b0676)) (q (w 0x20641a485c1009a 0x12943b688bd0eca 0x3cc06585bb149e 0x17c2e4876f0ce2) (w 0x424057404d8026 0x62c0dc86f3000e 0x22f43b28819003e 0x3cc02b8ac50eda))) (q (q (w 0x194402f86710166 0x4c2e4876f0d86 0x4c64c8b98800f 0x11e4383401f8166) (w 0xbb42638027022a 0x14f400383cd003e 0x1ecc04b804d07f6 0x1f14252807b08b2)) (q (w 0x3cc02b87a102ce 0x19c436185c10166 0x1d9440c876f0ca2 0x98442e805f0b92) (w 0x4c3e483490f8e 0x2862003c0110f9a 0xb340238491037e 0x3cc08d80cb0546)))) (q (q (q (w 0x194433880b3158a 0x1d8c3fc88750ede 0x1e84265805f0b92 0x1c1a480130ab2) (w 0x1f2400887cd04c2 0x7c462940078026 0x9ac23f8a590812 0x30c43758b47103e)) (q (w 0x1dbc32886970166 0x7ec14e87630ff2 0x17c3b287e90bc2 0x4c2e4876d117a) (w 0x7c46298cc0804f 0x1f240138006808f 0x126c19e40078022 0x9e12e87d28023))) (q (q (w 0x13618e83cf117d 0x202a02bc9a30025 0x102441189f3189a 0x148423f843100fe) (w 0x2cc40f8b4704d6 0x6ba03dc5e10026 0x1fe328867104d6 0x8ea04bc56d117d)) (q (w 0x134a054ca9503d6 0x2a201dc4d10076 0x18f2019c5490066 0x66a054c6851a16) (w 0x270420440bf83f2 0x4c1358b311282 0x35e074800e818f 0x10244ba83ff15c5))))) (q (q (q (q (w 0x211c4e08ae281cf 0x310426c894112a6 0xc8443a87e501d6 0x1944059801304d6) (w 0x1d8c3b287e90ede 0xea07ac0130b86 0x15242ca85990816 0x12241c9820a8077)) (q (w 0x18c452b81b51006 0x83c25b863107c2 0x194457887cd0542 0x4c2e5876f0166) (w 0x77a087c0070f8e 0x1f14401819508f2 0x1f34318888d14ae 0x45415087c7000e))) (q (q (w 0x43c3d987e311ae 0x1d9440c876f0ca2 0x43e3d080130b96 0x8c13885af0141) (w 0x83c13c81850312 0x1c3e3815d096e 0x9e454c4023821e 0x43c01180070f86)) (q (w 0x8c1d287cc8047 0xc6c4c040238026 0xbb40bc8263027e 0x14c44468c7b022a) (w 0x17243b7869700be 0xa2c0d388908143 0x5140cc80b701da 0x2d9c3108c6f17f2)))) (q (q (q (w 0x1f143d08905023a 0x194434b86c300be 0x8c00985c90ede 0x2cc5628036816f) (w 0x4c2e4876f0ca2 0x28405b824d0f8a 0x1f1c0098023000e 0x8e3e6801304c2)) (q (w 0x173205bc7a100ae 0x1fe42f089f31922 0x3b600985c70ec6 0x102457183ff0fad) (w 0x1dbc328894104d6 0x1d8c3fc87650fd2 0x2d72087c0130b8e 0x9e43e3815d1552))) (q (q (w 0x2cc087411b859a 0x1dbc328811a821f 0x2dc01180130b8e 0x17c076810e816f) (w 0x159c01180b700ae 0xa4c1294023800e 0x9544b987210f8a 0xd452b869d057e)) (q (w 0x1c6c15082a90546 0x18c410a80130166 0x194426580070f9a 0x1d8c43a82150aba) (w 0x170c3b5876f0d86 0xc0205bc0130046 0x1ef431887a1041e 0x2de00380b70f9a)))))) (q (q (q (q (q (w 0x182a076c2a516ed 0x1ef43d082791552 0x170c3b7865100ae 0x2de05b80578026) (w 0x3d4087c4f10025 0x4a05bc023016e 0x2a5461540f58ab2 0x133c1984117822e)) (q (w 0x7dc20486db0b9a 0x1bcc18f82a31072 0x5ec3288117064a 0x1d8c43a87f900be) (w 0x3d42e1876f0d2e 0x166450341338026 0x4f600986f30e36 0x16450280ab0131))) (q (q (w 0x4240fb86d31856 0x1d9440c82a31072 0x3cc34b8117027a 0x1d8c43a805f0ce2) (w 0x22fc1c2876f0ca2 0x98c2e1876d117a 0x1fe40bd80370026 0x17c34b811701ea)) (q (w 0x1dbc328876310ea 0x159c00981330b86 0x2cc05b8023000e 0xe142b384fe806f) (w 0x22f445f83a9050e 0x21d419087e50eda 0xdc00985c30ec6 0x1e0038023016e)))) (q (q (q (w 0x1c743b781ab07c9 0x2272011c0130b8a 0xde2df80e10452 0x1a5c4f98c911159) (w 0x17143b187f90ede 0x1e8a02cc5e10026 0x1e6c3d2879f08e6 0x1d0c2ba8576816f)) (q (w 0x187c5b688fc81c3 0x3841ba83f50d56 0x7d42088c67114e 0x3fc00180010036) (w 0x8540598841024a 0x20643b786510d86 0x172c3b587010eca 0x1a8c35286f90026))) (q (q (w 0x1a7433e86550d52 0x1d0c0fa857281c3 0x4c2e5876b0e02 0x18aa07fc6550d52) (w 0x1f1a08bc2c5092e 0x6605b87c50032 0x3fc1b98375022d 0x1b1c07080190a8e)) (q (w 0x1fe435186550e3e 0x2de00985cb0ec6 0x1aac24b83eb0d3d 0x1a2434384a30db6) (w 0x2bac16c81510d06 0xb0448583b51386 0x1dbc36187651436 0x4c2e587630ff2))))) (q (q (q (q (w 0x1fea070c5e9042e 0x38400c85470512 0x1dbc32880b7042e 0x4c2e587630ff2) (w 0x31341c4880a816f 0x1b0c4ed812d0ae6 0x1c043b187f90ede 0x154400985cb0ed6)) (q (w 0x406d801481c3 0x19ec33381250006 0x8e424b87190e3e 0x1dbc32886710166) (w 0x158c1d380130b96 0x179c31580e10032 0x154420581770b2a 0x1fe42b380b70392))) (q (q (w 0x6600985cb0ec6 0x8da05bc4ab0d55 0x23d206dc2170546 0x1c7407b80d11342) (w 0x1b0c0598caf1082 0x172c3b786510ce2 0x9ca068c2150026 0x48c18a8599002e)) (q (w 0x19c400180010e42 0x1f7c40c876f0ca2 0x600985cb0eca 0x1c041c281f50aed) (w 0x238400985cb0ed6 0x1f7c4238c37092e 0x1c7c3b187f90eca 0x36c32a86a90d46)))) (q (q (q (w 0x172c3b786510166 0x2dc11c40038026 0x5e3b786510eca 0x5c2cc82310969) (w 0x7d403985770216 0x1f7c3b7867707a6 0xbf43b587010eca 0x2b94230845d08ca)) (q (w 0xc1ba85e70c52 0x1fe43b288190002 0x1a8c37c86d50ec6 0x1aa435086450cba) (w 0x194405980db0caa 0x102400985cb0ede 0x1dbc32880b301b6 0x153c000c0130b96))) (q (q (w 0xe003801901a2 0x1fe431581f51899 0x172c3b587010ec6 0x195435484090026) (w 0x1dbc328800101b6 0x2cc000c0130b96 0x1c00c80d10006 0x1fcc010879a8007)) (q (w 0x1ecc3e687c713fa 0xeac2b884af081e 0x159c00985c1074e 0x15c200bc4910f7a) (w 0x1d943ef851d14d6 0x202a010c76b0e02 0x1dbc3288239002e 0x1dac38087651032))))))) (q (q (q (q (q (q (w 0x2cc00c80130b96 0x179c31580e10042 0x5dc2ca85910b26 0x6400185510816) (w 0x172c3b187f9000e 0x27c3cf40038026 0x27f441783fa802f 0x13ba010c7ad0033)) (q (w 0x1d9440c801f05da 0x1ecc19a80130b96 0x1f343e387ad0042 0xc00387c90f7a) (w 0x8621a879c8007 0xe02039c09f0f39 0x27f424d849906ce 0x8601087b4816f))) (q (q (w 0x8a001c10f0005 0x1c3d640d18166 0x346068800281c3 0x3cc02983f90f41) (w 0x4c2e3876f0ce2 0x2cc41080cb0896 0xbb41aa87c481ef 0x45409080211236)) (q (w 0x19443b282a90476 0x42e00985c70ede 0x42a08bc65904d1 0x138a085c7c7066a) (w 0x1e7428f81211452 0x42c05d80730042 0x1f7c3e383350976 0x3dc00985c70eca)))) (q (q (q (w 0x1c00187c701c2 0x2dc3dd402181a2 0x1ec425d80230176 0x16bc08b4073800e) (w 0x1cc3d4815d09c6 0x843d884bb066a 0x68c00387c70b76 0x1b409540218006)) (q (w 0x45c2b3808b0452 0x574009801704f2 0x68c003879f0b7a 0x33c00180d11a1e) (w 0x4c0108027000e 0xc08787c28007 0x4fc22a40038042 0x171c3b786c3103a))) (q (q (w 0x235c5b387c50026 0x194400c87b30176 0x1f1c00985c70ede 0x33ea00bc0e10006) (w 0xf7c06940198936 0xc2c4fb84188043 0xefc1e382b5001e 0x11cc27681930672)) (q (w 0x159c0b387c5094a 0x1e8419a8013013e 0xc3e380e1000e 0x9a001c7cd002e) (w 0x5e0098003010e 0x23d4338854b1745 0x171c3b786c301aa 0x13c43e140278026))))) (q (q (q (q (w 0xe0018013002e 0xda400bccc90041 0x37c036800f0612 0xfec03b88370882) (w 0x863d6882f0896 0x42400d80af1511 0x36c5248215003e 0x8c0a580130176)) (q (w 0x1b0c3b580bb042a 0x1d9440c876f0ca2 0x1ecc2e387630ff2 0x253a00dc0130042) (w 0x76223801d0212 0xcc07f838511f9 0x1dbc32880bb0a92 0x4c2e3876b0e02))) (q (q (w 0x1ce04f87a08047 0x179c54583850e8d 0x102c0f38cc30b22 0x1fe443a80230182) (w 0x1dac38080330ec6 0x2ec2e3876f0ca2 0x72c66140238026 0x8c4ca8001095e)) (q (w 0x1524019803b11ca 0x2064215801f00e6 0x1d8c3fc88750eca 0x36c00d876b0e02) (w 0x171c3b786510176 0x98400980210f66 0xb1c3d040018026 0x6e00987ad0ab2)))) (q (q (q (w 0x1b4c13a837305fd 0x102a010c6a10812 0x1524010814318e2 0x10ac00f8073003a) (w 0x1fe443a87651032 0x36c56280f50ec6 0x98400d87b30176 0x42e2876f0ca2)) (q (w 0x2f41e0401d8026 0x1dbc328801d023a 0x1ecc05d85c50eca 0x4c00082610036) (w 0x63e680070006 0x2c2a001c26b09f5 0x19444a0401b8966 0x763b287e90ede))) (q (q (w 0x1e8200fc0570001 0x171c3b786510236 0x2cc00988f90026 0x5b2010c01f0002) (w 0x1af43c182c1002a 0x8545f780d50112 0x194433886c30eca 0x171c3b187e50ede)) (q (w 0x21ca011c5e10026 0x31dc2178599002a 0x19f425686a3018e 0x146c37683790382) (w 0xa7423b8c6906c6 0x1fbc11e854918c2 0x1fa43b786510ce2 0x17843fc88750eca)))))) (q (q (q (q (q (w 0x4c2e3876301d6 0x121c5a340158046 0x1ecc01587c50652 0x21d43d680610026) (w 0x40c00a87c90ff2 0x1d8c3b7865104d6 0x4c01185c7003a 0x1c00f80210166)) (q (w 0x159415540158002 0x1fc0b98454803f 0xd943e240218d86 0x1dbc32887c90056) (w 0x1ea011c0130b8e 0x1d8c3fc876f0ca2 0x4c2e3876b0e02 0x4c2e3801d0046))) (q (q (w 0x3b400f40238166 0x84420401f96ee 0x11b43c186c31752 0x171c3b78651042a) (w 0x1b0c5d4801f0026 0x4c3c185c70ede 0x400a81630046 0x2a200fc0070f5a)) (q (w 0x1a94438864300b6 0x1a84351869d0fde 0x31f413586970006 0x1d943f4829d0ce2) (w 0x19443b187f90bc2 0xe00985c70ede 0x6dc24a8c691809 0x40c00184db0aa2)))) (q (q (q (w 0x1fe43b7865104d6 0xa743b587010ec6 0x4c2e387650fd2 0xe00989df0bc2) (w 0x8624a8ac318fd 0x39a001c0270005 0x1645dc85270652 0x1d8c3fc88750eca)) (q (w 0x1dbc328826b003a 0x8fa011c0130b8e 0x8c00987c50056 0x7413581030f92) (w 0x1d8c3b78651004e 0x4e05980130b8e 0x1eb400980b30005 0x540008007003e))) (q (q (w 0x11ec08f800e8003 0x1fcc184884d0936 0x112c4f484250912 0x10ea001c82f07ee) (w 0x1db445e87630ff2 0x4e000853a800f 0xa0c37a80158342 0x129411782070a4a)) (q (w 0x3a00ec0010b76 0x6440218311075a 0xa4c10783610312 0x7e000824b0262) (w 0x112c2598ccd10c5 0x4c41fb83070366 0x297c0c940238002 0x71c49f4027959e))))) (q (q (q (q (w 0x16fc110816f1076 0xee31880408067 0x430d841f048d 0x2cac2d385af148e) (w 0x4c429881390526 0x7e40d040418002 0x112420e80450386 0xfec0728b23067a)) (q (w 0xc6401183f70b82 0x804111827f10a6 0x92c12480c5001e 0x40988a4706de) (w 0x57c48c818c8047 0x314007802306e2 0xdbc13f83190492 0x40988a470496))) (q (q (w 0x1f32011c7cd0082 0x35a011c02304c2 0x1061fb83130af6 0x126c00c80e91575) (w 0x6cc225809c8087 0x1eb4000882f060e 0x106c23d40458f9a 0x30c062800f0fe6)) (q (w 0x3140c140578002 0x43424c890c80b3 0x32c07d824680e7 0x1fcc0218019026e) (w 0x6600083f7144a 0xd62021c07900e5 0x25e4332861d0b4e 0x294c08a8631148e)))) (q (q (q (w 0x14c42e5876f0d2e 0xa6417140738002 0x18c43c68a471076 0x2843e380730f42) (w 0x43e68023008a 0x44c03c826c80e7 0x124415f849f06de 0x14bc26981150196)) (q (w 0x294c0b889a909aa 0x17042658549028e 0x21d43b786970692 0x1de00085cb0ec6) (w 0x10413180df14d1 0x16ec1fb82ed0af6 0x32c02180e88083 0x30c06280f3001e))) (q (q (w 0x42dd83f7014a 0x289419d87f28087 0x70c40180430032 0x1dc3e384a50082) (w 0x17c3e68a470f92 0x172c3b786710d86 0x40398023008a 0x1e8402c83228033)) (q (w 0x1f43de80190002 0x401d40198f9a 0x140c266836c8047 0x113418381b3066e) (w 0x186201dc0010b6e 0x16942cf824700ae 0x31428540458002 0x1662dd835c80af)))))))) (q (q (q (q (q (q (q (w 0x2b0200cc0190f95 0x43e680190172 0x291c14885dc80e7 0x4c401682350ffe) (w 0x1de00087cd0032 0xc1c28180170939 0x5e00087ad08a2 0x38c0cb82d10269)) (q (w 0x16e41108241038e 0x5c3e38c3d0f42 0x1cc3de800500ee 0x5e00087cd0032) (w 0x660cf80c30449 0x78c00780df0225 0x6240a4815703ca 0xfec125820f06c2))) (q (q (w 0x9343e48293061a 0x1ef400084cb0262 0x1f1c00e87c880e7 0xae200ec7bd00e6) (w 0x17d431a80010496 0x7600e8567002e 0x220c125820f11d9 0x44429a85191006)) (q (w 0x1f2401e82db0f8e 0x1d943f48131080a 0x7400080170b8e 0xe64027836a80e7) (w 0x364197854500da 0x1d4c44485af0496 0x17d418384b30036 0x159c098824d002e)))) (q (q (q (w 0x304c3e3401b8002 0x6440c38371027e 0x92c197820d00d2 0x74039801b0f5a) (w 0x4c400b85c70eca 0x13641a7401b8002 0x13e0008056803b 0x7e410182230341)) (q (w 0x178c15082e10402 0x1aa40fa843916c2 0x1fa423b85230caa 0xb0c16082bf0eca) (w 0x92c2e185e118d2 0x6c3e540578002 0x6600080188037 0x2eb45c984331909))) (q (q (w 0x354368863d07e2 0x1f2401587ac80d3 0x5ec0d289fa8057 0x17c0a38a531812) (w 0x21d43b786970d86 0x1b62e487630ff2 0x2892039c02b0f8e 0x1040218c7b130e)) (q (w 0x19c402f80171006 0x17243b287e90ede 0x1ef4000822f094a 0xae3e4802b00e6) (w 0x6cc2258aa118c1 0x400b87ad0f8e 0x95c36b81cc8087 0x148c64085990caa))))) (q (q (q (q (w 0xb0c23b84d709a6 0x51c59885490582 0x21d43b786c30f82 0x10c2e487630ff2) (w 0xac2e487630ff2 0x9c3d64043802e 0x159c00b85f50f7a 0x9e00d80430056)) (q (w 0x45423b84c909a5 0x1a5c0a38a530a92 0x17243b188750ede 0x135400b802b0f8e) (w 0xac01383490ace 0x281409340438036 0x11e445889eb0ade 0xc4413188bf144a))) (q (q (w 0x1fa422480e90636 0x11c3b688bd0eca 0x1dbc34b805f0bc2 0xfdc2e487630ff2) (w 0x22c2039c0010b76 0x1e4c493847f0ad6 0x25d419f8a1b04a2 0x33402080730922)) (q (w 0x19c44c880f30196 0x1dbc34b8047000e 0x17840fd87630ff2 0x1db445e87650fd2) (w 0x5c015805f0b92 0x6c01380430f7a 0x19c44c88ba2804f 0x1f22015c5c70ede)))) (q (q (q (w 0x5c26e8405007a 0x10629081bc807b 0x15402d80690dda 0x1fa43b786c30056) (w 0x8406a8b870eca 0x1d8c3fc87e5007a 0x6c26e80170b8e 0x6e3e58017004e)) (q (w 0x1e82010c56f189d 0x310400e40278036 0x22f43b187e50642 0x171c02f80070eda) (w 0x249c04c8020803b 0x264463e81531912 0x1a2436782a7043e 0x19c434d86610f26))) (q (q (w 0x1043b688bd009a 0x178402387650fd2 0x1dbc34b87630ff2 0xeea010c05f0b8e) (w 0x6401ec00f02b6 0x4c41108259038e 0x159c02540418002 0x401940438002)) (q (w 0xae2019c0270f7a 0x5c2fa86351076 0x10e00080270086 0x1014006801d0f8d) (w 0x3600080170952 0x11fc4f589ed0205 0x1d8c41d802f0042 0x342e287650fd2)))))) (q (q (q (q (q (w 0xcc02184a9080a 0x5c013801b0082 0x150a006c7cb0002 0x2b3200dc3c31576) (w 0x1ef4006844d0b6e 0xb741218532803b 0xb42ed85dd0632 0x7e429940218002)) (q (w 0x8414882431062 0x8d400c8361001e 0x40068131005a 0xfdc00d87c88033) (w 0xec226804f0b6e 0x1f1c00b800d000a 0x6400e800d000a 0x2f6200dc7bd0f42))) (q (q (w 0x1144283401d8fce 0x400680170bea 0x117c042801e802f 0x7e00680050ace) (w 0x30f405c80170f59 0x6400d801f001a 0x3400287c70002 0x4fc4ce40178f42)) (q (w 0x16e4071816e8033 0x5c1208221038e 0x1922006c001001a 0x541c04017948e) (w 0x56239846f0ab6 0x20643f488db0609 0x9fc5be401b8002 0x5a00fc0010492)))) (q (q (q (w 0x76c0d040178002 0x9e19982488043 0x3372017c2a1003d 0x2e41f986330b6e) (w 0x8d400f40338002 0x9a00fc0010262 0xb411a8001001a 0x3a013c0010262)) (q (w 0x802016c06500d6 0x4112403b8002 0x10e00080b88083 0x91a026c0011075) (w 0x4124404f8002 0x1ce00080c280d7 0x67a03bc0010189 0x4110407b8002))) (q (q (w 0x1fe000822280fb 0x4da042c00104b5 0x452340878002 0x22e000825e8113) (w 0x20c204cc0010361 0x413f409d8002 0x2860008280813f 0x260a054c001175d)) (q (w 0x414a40af8002 0x2de00082b68167 0x41a05cc0010579 0x416a40bb8002) (w 0x30600082d6817b 0xbda061c0010d31 0x417c40c58002 0x33e0008318818f))))) (q (q (q (q (w 0xc8a068c0010519 0x41a640d38002 0x366000835681af 0xe5206dc00101f5) (w 0x414c40df8002 0x38e00081c281c3 0x2732073c00103b9 0x41f740eb8002)) (q (w 0x3d600083f281db 0xdba025c0010095 0x41fe40f78002 0x3fe000822e81f7) (w 0x902081c0010561 0x417341078002 0x43600082b88217 0x4c2087c00109cd))) (q (q (w 0x412541118002 0x45e000816e8227 0x4ba08dc00106fd 0x4094411d8002) (w 0x48600084ea823f 0x8b2091c0010409 0x429641258002 0x4a60008244824f)) (q (w 0xe42095c00107b9 0x4077412d8002 0x39c2ad81a08003 0x1032073c00d01fe) (w 0x294c3d640ef9952 0x43c00b81150222 0x342e3876f0d2e 0x121401785fe802f)))) (q (q (q (w 0x1ecc08882930226 0x1574295402f801a 0x27ac208859b071a 0x1214540894702d6) (w 0x1dbc361876b016a 0x21d43b287e91032 0x1f342f085c70ec6 0x1ecc3e484a9002e)) (q (w 0xe6c1c04017801a 0x2142f780130c36 0x81c2dd8c7b01ce 0x7843e687bd0a62) (w 0x4e252800d0f66 0x81c07f84a50029 0x5ac1ed40158b76 0x17c00380b5090a))) (q (q (w 0x12a401780150f5a 0x1ecc2e387650fd2 0x5c3e380130bc2 0x1ecc28b800d0f92) (w 0xd240194013801a 0x4c3e584fd08be 0x6a009c00d0f92 0x12142f0887f0542)) (q (w 0x5e210880a802b 0xbd4055867f01a1 0x1a4c3378411082e 0x1aec35f86c11032) (w 0x4c3d0401b80be 0x1f2c1428ad08027 0x12cc06c80c8805f 0x200c56a4033801a))))))) (q (q (q (q (q (q (w 0x99420782ed01c6 0x1d8c40c88750ff2 0x1f2c22c85c30eca 0xcc09680270f8e) (w 0xec052807b00fe 0x44c04f806b019e 0x4c2b381110112 0x1f1a019c00d0f66)) (q (w 0x21609f8147103a 0xebc2cb80ef1015 0x26a442b84d315ca 0x5a2052c8750a92) (w 0x157c06c807500ca 0x158427683bf0792 0x12942398193103a 0x206405a80a50f8e))) (q (q (w 0x159c2e387650ec6 0x10ac00687b30026 0x1963e68033010a 0x1f2c2db85030215) (w 0x292032c7cd00ca 0x60a381710002 0x1d61f388ff0fb9 0x153c42f8c651485)) (q (w 0x2fac39f8a33079e 0x11f431b863d0436 0x103417a81090202 0x1892042c819081e) (w 0x124418d8927012e 0x1d4221844504a2 0x334042859307ce 0x2d420b80f30196)))) (q (q (q (w 0x1c0400087c70b76 0x1a5c40c87f9117a 0x1d8c3b6876b0ce2 0x170c22c876f0eca) (w 0x343d984a90b82 0x1943d6805f0856 0xce3e680330026 0x1f2c3ff80430069)) (q (w 0x1d92019c7cd0066 0x343d985c7002a 0xbc25981110066 0x2cc402b8936802b) (w 0x1fe409687c70a92 0x342b385c70ec6 0x44400980330bc2 0x2dec3ba402f802a))) (q (q (w 0x6242ff8597027e 0x152416e8485128a 0xa142eb87c70542 0x142db8027046a) (w 0x44400a802f0f96 0xcc2f0800d0f66 0x31a400b40158026 0xdec1d388931046)) (q (w 0x11cc0c984ed0a8e 0x1fe42f085f50ace 0x206400087c7094a 0x1d8c3b786970eca) (w 0x10ac00a80330b8e 0x12a4009800d0f66 0x15e40438ac6802f 0x1ecc31484310922))))) (q (q (q (q (w 0x12942f0842b001a 0x237c20b8bb2804f 0xb040ec80b5090a 0x1f6c0238007004e) (w 0x5c3d6845900be 0x1fa43fc80010f8e 0x1d8c33886971032 0x17042e3876f0eca)) (q (w 0x343d9842b0952 0x5400980330bc2 0xfb417a8a888003 0x2a0420889ed0b36) (w 0x5e24288190fd2 0x127c46285d10a25 0x134c06581150922 0x1e1c0798a5318e6))) (q (q (w 0x5c335868f0e6a 0x2d4242801b021a 0x10c56887ad00be 0x1cdc15f82c10586) (w 0x143e381470a92 0x178400a80010f96 0x1ecc00984a90066 0x145c3d94001801a)) (q (w 0x7a00ac00d0002 0xa14242848b0542 0x1ef43d980150f96 0x40ce87cd0bc2) (w 0x1bfc2404015801a 0x1f1c0a38549003a 0x5403087cb000a 0x1ecc00087bd01aa)))) (q (q (q (w 0x1a82000c013001a 0x1bda009c1f303e2 0x7cc25f4015819a 0x5e02f8c2b1392) (w 0x22a000c0010f41 0x1ef200dc2a1022a 0x1eca00ec0010206 0x74030800d801a)) (q (w 0x122c006401f8f96 0x3c04c82a1003a 0x2e42dc811701ba 0x6000801f01c2) (w 0x3142258837001d 0xc417807307f6 0x37c05d800e8007 0x1cc03b800e801b))) (q (q (w 0x1dc08e8040803b 0x9e095818e803f 0x482017c11307c5 0xce044820f0c62) (w 0x8c019811f1005 0xd608e806a8047 0x16fc01c81290019 0x28a020c11300fa)) (q (w 0x11e03d807301f2 0xd600780770069 0x3a023c047001d 0x44c08f811d006e) (w 0xb2401340378072 0x18c02882e10a22 0x40898089041a 0x37c0018023006a)))))) (q (q (q (q (q (w 0xfea011c1130112 0x112c03388370802 0x1cc0924027887a 0x112c013800f00f6) (w 0x48a013c3f7018a 0x200c03c80630b06 0x83c089895f05c2 0x1f142e387d10f92)) (q (w 0xca43e340398002 0x14a42a3855b1216 0x2040f6847f090e 0x17fc44182cf02ae) (w 0x1fa401c82a1013a 0x1d8c3fc88750eca 0x1f443e4820f0bc2 0xe600087c50b8e))) (q (q (w 0x7f201ac0df0069 0xca400387c700a6 0x14a421882c116c2 0x17fc441847f090e) (w 0xe401a82a1013a 0x1f443e480270f5a 0x1fe401187cd0bc2 0x1d943b187e910ea)) (q (w 0x1ecc02087a10b8e 0x8e00081130f8a 0x4ec24d80450679 0x49c06085390fe6) (w 0x18c4004808907ee 0xb0c2ab40278002 0x11a020c7d71046 0x1f343e887c91316)))) (q (q (q (w 0xfdc062844b0006 0xe00087c50b8a 0x443f9885b0701 0x18c4013859f0bda) (w 0x27a008c08907ee 0xe6409d803f05be 0x30414b83a30a82 0x26c43f983fb0b4e)) (q (w 0x16ec02c80e90682 0x1f2425e89bd0f8e 0xfdc00480e50022 0x1f142e2876310ea) (w 0x6d2004c0010112 0x1f1a008c6310112 0x443f9806d0796 0x4600187ad0ace))) (q (q (w 0x9405b82df0119 0x3e0078a2f0052 0x1c44a6829f0119 0x3c005822b01ee) (w 0x2f41768c4f079a 0x2e04483f7084e 0x13c10d8115002d 0x2c4053810501fa)) (q (w 0xcec06580f301b6 0x7400587f300b2 0x443e489bd0f8e 0x1d941fb80890012) (w 0x1dbc34b86710d86 0x1db445e876310ea 0x1eb402f87c50b8a 0x1b2004c0010006))))) (q (q (q (q (w 0x5aa005c5c50fa2 0xb0c020874508fe 0x25d450d833f0706 0x1f1c074849107f6) (w 0x1fe43b287e90016 0x1c3e885e10ec6 0x402f87c50b8a 0xe7c038808c801f)) (q (w 0xf2c22d8381061e 0xf344a183d50422 0x1eb43e282ed189e 0x4600087c70f92) (w 0x4542558c9d009d 0x104405846102fa 0x27ac0b585270542 0x109c23c85fb0bfe))) (q (q (w 0x3c00e800b0022 0x1f342f087d1000e 0xc3d6805f0012 0x1dbc34b87b307ee) (w 0x1fe43b287e90fbe 0x17143b688bd0ec6 0xe00080230f8a 0xc004c1030f41)) (q (w 0x14e4332803a8007 0x18c40198803023e 0x10c2005c0890226 0x1f241f5820f1376) (w 0x25c43e88a810542 0x20643e287cd0e52 0x171c3b187f90eca 0x3e00080030226)))) (q (q (q (w 0x4740af81590041 0x44c0c8818f023e 0x46c05d80c88023 0x5e044807f0456) (w 0x242c04d8a8b11f9 0x12842a48ab10f9e 0x1fe443a87650fbe 0x171c3b587010ec6)) (q (w 0x1f1c25d80108043 0x1f141a4806f0042 0x2e000800b0f92 0xec25885190845) (w 0x30e423c81150b2e 0x1eb417988cf102e 0x2d400b80bf0016 0x20643ef800f0112))) (q (q (w 0xc20285c70eca 0x2e00087c50226 0x1f340768aed0095 0x2c3d080370152) (w 0x400181130f8a 0x12bc0a086a08017 0x2a442fd859b0c86 0x105c46a8411055e)) (q (w 0x25c42428a8113d6 0x19c43e685e1016a 0x1d943f488190ede 0x3e00087c50b8a) (w 0x18ac5e185551899 0x822008c54f1216 0x14e42ef8bdf072e 0x200c16481b5015e))))))))) (q (q (q (q (q (q (w 0x84452b82bf059e 0x22420287c90c62 0x191c42580928043 0x286c0098101146a) (w 0x114c1bc86ed0d36 0x120c23e84171032 0x189c2c88c448027 0x1fe43b287df0022)) (q (w 0x17143b587010ec6 0x22cc62240118a9e 0x23c016402385f6 0xe8c35081ef0c86) (w 0x164430d817f0a32 0x9600085670bbe 0x25cc10e81750029 0x3134350869d0c86))) (q (q (w 0x943d64015851e 0x5456186251872 0x153c48580110586 0x1a5c36184790026) (w 0x1dac38087630ff2 0x8c3b78671082e 0x17143b288190fbe 0x102c48580148023)) (q (w 0x283c2c98ac30a9e 0x840118011081a 0x17d404480b5082e 0x1dbc33886c3001e) (w 0x1fe43b287df1032 0x17143b587010ec6 0x4001800b0f8a 0xe3e587bd0012)))) (q (q (q (w 0x1f24004c23301e9 0x39400e400b8b6e 0xfdc2268a6503ae 0x7a43d9400f8b6e) (w 0x12841138479001e 0x1f143e387cd0f5a 0xc07880050016 0x2fc175400b8002)) (q (w 0x2b043178089002e 0x1ef4001800b050a 0x10c319810c8017 0x46001800f8f92) (w 0x18bc0858b3b09d1 0x402185b7000a 0x2bec24287b28027 0x12443be89f108f2))) (q (q (w 0x4c3e686f10a36 0x159c3e287c70a92 0x2c00180050022 0x31a001c7bd0002) (w 0x8cc04480d70836 0x3ea004c00906fa 0x1e8406988350836 0x1f2422f8009187a)) (q (w 0x1f2c00287c70f9a 0x191a004c00309e2 0x1c4c1bc835f1736 0x1cec0568031117a) (w 0xc8401a84950926 0x1eb4274870f13ce 0x28406180eb08a2 0x15243ff80890086))))) (q (q (q (q (w 0x1f1c25080090ace 0x13c43e687cb000a 0x2600080030f8a 0x14c017813f1475) (w 0x35416d802b0f5a 0x1792005c0030b8e 0x1f1443f8883090e 0xc2e387650fd2)) (q (w 0xe401a40118002 0x242c16180110542 0x12dc27287a7086e 0x1f24089800b0f8e) (w 0x171c3b187f901aa 0x2e3e580030012 0x1bb408c8a1702d5 0x16c03440118d3a))) (q (q (w 0x1254008802b00aa 0x1e9c21b890b0586 0x17843d684f309ca 0x1f7c3b786c30f92) (w 0x2e1c3fc87650fd2 0x242e387630fca 0x2543e387c501aa 0x2c26e80010006)) (q (w 0x2e3e580090006 0x13403e801f0079 0x12845cd85008023 0x1f943b287df133e) (w 0xc2e1876310ea 0x32009c0010f8a 0x1f1c16988c7013a 0x1c17882cd0026)))) (q (q (q (w 0x1f7c3f4801100be 0x170c22b87650166 0x1f4026804b0692 0x10ac3e5800b0f42) (w 0x43e280090006 0x32c1d84007801e 0x2bb4003400b80fa 0x3600087c50012)) (q (w 0x26543f7842d049d 0x21d43fc804902ca 0x152425080090bc2 0x343e580050f8e) (w 0xc06a80070f8a 0x11fc628400f8002 0x27c44f2817f00ba 0x3c3ba87270e96))) (q (q (w 0xc04185e1091e 0x1f1c2a484a10012 0x1f1400687cb000a 0x1fba007c001000e) (w 0x21d43fc89950032 0x143e385490012 0x41c03e80070f8a 0x1f2c00787a10b72)) (q (w 0x2b7a008c001001a 0x1dd439389e50036 0x1f1c00787a10022 0x146c00687cb000a) (w 0x43e28009000e 0x26001823f000f 0x143e3809108bd 0x1f1406a80090f96)))))) (q (q (w 0x400180070f66 0x117c0058090801b 0x243e580050f8e 0x1f14001800d0f42) (w 0x32cc00080070f66 0x1ecc0f083e90bc2 0x400187c5000e 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  intro h12 h14 h16 h28 h44 h52 h58 h59 h63 h64 h112 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u80 := (R u16 Z777 16)
  have u15 := (R u16 (R u14 (R u12 Z778 12) 14) 16)
  have u8 := (R u16 (R u14 (R u12 Z788 12) 14) 16)
  have u32 := (R u16 (R u14 (R u12 Z789 12) 14) 16)
  have u48 := (R u16 (R u14 (R u12 Z790 12) 14) 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u72 := (R (R (R Z3909 u8 8) u48 48) u112 112)
  have u79 := (R (R (R Z3972 u15 15) u48 48) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u96 := (R (R (R Z4070 u32 32) u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u53 := (R (R Z4135 u48 48) u112 112)
  have u117 := (R (R Z4136 u48 48) u112 112)
  have good : Claims4 f s2652809 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u96 Z1217 96),(R u121 Z2109 121),(R Z3182 u64 64)⟩,⟨(R u79 Z343 79),(R u96 Z1433 96),Z2346,Z3498⟩,⟨(R u16 (R u14 Z675 14) 16),(R Z1737 u33 33),Z2686,Z3708⟩,⟨Z1022,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2900,Z3879⟩⟩,⟨⟨(R u65 Z63 65),(R u121 Z1265 121),(R Z2164 u122 122),(R u63 Z3227 63)⟩,⟨(R u65 Z450 65),Z1500,(R u57 Z2490 57),Z3524⟩,⟨Z901,Z1773,Z2767,Z3763⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1939 101),(R u121 Z2936 121),(R (R Z4056 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z116 65),Z1328,Z2218,Z3323⟩,⟨Z479,(R u63 Z1566 63),(R Z2588 u122 122),Z3578⟩,⟨Z941,Z1811,Z2799,Z3816⟩,⟨(R u85 Z1110 85),(R u101 Z1995 101),Z3052,Z4126⟩⟩,⟨⟨(R Z164 u8 8),Z1373,(R u37 Z2287 37),Z3403⟩,⟨Z554,(R u96 (R Z1653 u80 80) 96),Z2643,Z3653⟩,⟨Z979,Z1858,(R (R Z2853 u117 117) u127 127),Z3854⟩,⟨(R u85 Z1159 85),(R u72 Z2053 72),(R u63 (R u57 Z3106 57) 63),(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u96 Z1223 96),Z2135,Z3192⟩,⟨(R (R u72 Z403 72) u80 80),(R u21 Z1449 21),Z2361,Z3505⟩,⟨(R u16 (R u14 Z687 14) 16),Z1753,Z2690,Z3715⟩,⟨Z1037,(R u37 Z1908 37),Z2908,Z3883⟩⟩,⟨⟨(R u65 Z68 65),(R u121 Z1277 121),(R Z2169 u122 122),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨(R u12 Z462 12),(R u14 Z1517 14),Z2541,Z3546⟩,⟨Z920,Z1785,Z2771,Z3776⟩,⟨(R u21 Z1080 21),(R u37 Z1959 37),(R u121 Z2940 121),Z4063⟩⟩,⟨⟨(R u65 Z127 65),(R Z1339 u122 122),Z2222,Z3328⟩,⟨(R (R Z507 u76 76) u78 78),(R u96 (R u79 Z1582 79) 96),(R Z2593 u122 122),Z3610⟩,⟨Z946,Z1818,(R u63 Z2811 63),Z3825⟩,⟨Z1129,(R u101 Z2000 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R (R Z4137 u48 48) u112 112)⟩⟩,⟨⟨(R u72 Z179 72),Z1389,(R u101 Z2304 101),Z3432⟩,⟨Z558,(R u96 (R Z1657 u80 80) 96),Z2674,Z3661⟩,⟨(R Z983 u81 81),Z1866,Z2862,Z3861⟩,⟨(R u85 Z1170 85),(R u57 Z2067 57),(R u63 (R u57 Z3118 57) 63),(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨Z35,(R u96 (R u72 Z1228 72) 96),(R (R Z2143 u44 44) u58 58),Z3200⟩,⟨(R u1 Z408 1),Z1470,Z2382,Z3510⟩,⟨(R (R u79 Z774 79) u80 80),Z1757,Z2694,Z3721⟩,⟨Z1041,(R u37 Z1915 37),(R u57 Z2923 57),(R (R Z4025 u48 48) u112 112)⟩⟩,⟨⟨Z88,Z1293,(R (R Z2191 u44 44) u59 59),(R u96 Z3305 96)⟩,⟨(R u14 (R u12 Z470 12) 14),(R u96 Z1527 96),(R (R Z2562 u52 52) u58 58),Z3566⟩,⟨Z924,Z1797,Z2790,Z3783⟩,⟨(R u21 Z1086 21),(R u37 Z1970 37),(R u121 Z2944 121),Z4112⟩⟩,⟨⟨Z139,Z1358,Z2263,Z3339⟩,⟨(R u12 Z520 12),(R u79 Z1591 79),(R (R Z2615 u52 52) u59 59),Z3635⟩,⟨(R Z959 u17 17),(R (R Z1842 u44 44) u52 52),(R u63 Z2815 63),Z3829⟩,⟨(R u21 Z1140 21),Z2023,Z3095,Z4146⟩⟩,⟨⟨(R Z191 u76 76),Z1393,(R u101 Z2317 101),Z3439⟩,⟨(R u16 (R u12 Z570 12) 16),Z1724,Z2678,Z3670⟩,⟨Z990,Z1870,(R (R Z2880 u52 52) u64 64),Z3866⟩,⟨Z1189,(R u57 Z2080 57),(R u121 Z3150 121),Z1189⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u57 Z1245 57),Z2154,(R Z3207 u122 122)⟩,⟨(R u65 Z440 65),(R u85 Z1488 85),(R u79 Z2421 79),Z3517⟩,⟨Z896,(R Z1763 u97 97),Z2753,Z3752⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1934 101),(R u57 Z2927 57),Z4047⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1312 u28 28) u58 58),Z2198,Z3318⟩,⟨(R u12 Z474 12),(R u96 Z1539 96),Z2579,Z3572⟩,⟨(R Z930 u81 81),Z1801,Z2794,Z3789⟩,⟨(R u85 Z1106 85),Z1983,(R u121 Z3029 121),Z4121⟩⟩,⟨⟨Z151,(R (R Z1366 u28 28) u59 59),(R (R Z2275 u76 76) u112 112),Z3359⟩,⟨Z532,(R u96 Z1641 96),Z2630,Z3645⟩,⟨Z969,Z1846,Z2838,Z3833⟩,⟨(R u21 Z1144 21),(R u72 Z2044 72),(R Z3101 u122 122),(R u21 Z1144 21)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),(R u96 Z1425 96),Z2329,Z3488⟩,⟨(R u79 Z657 79),Z1729,Z2682,Z3696⟩,⟨(R (R Z1013 u28 28) u52 52),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2889,Z3875⟩,⟨(R u96 Z1213 96),(R u121 Z2096 121),Z3178,(R u96 Z1213 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u96 Z1219 96),(R Z2112 u97 97),(R Z3183 u58 58)⟩,⟨(R u79 Z346 79),Z1435,(R u14 Z2347 14),Z3500⟩,⟨(R u16 (R u14 Z682 14) 16),Z1749,Z2687,Z3710⟩,⟨Z1027,Z1905,Z2902,Z3880⟩⟩,⟨⟨(R u65 Z64 65),(R u121 Z1268 121),(R Z2166 u122 122),(R u63 Z3231 63)⟩,⟨Z455,(R u14 Z1506 14),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3525⟩,⟨Z903,Z1774,Z2768,Z3767⟩,⟨Z1076,(R u101 Z1941 101),(R u121 Z2937 121),Z4057⟩⟩,⟨⟨(R u65 Z117 65),(R Z1336 u122 122),Z2219,Z3325⟩,⟨Z495,(R u63 Z1571 63),(R Z2589 u122 122),Z3579⟩,⟨Z943,(R Z1813 u97 97),(R Z2802 u117 117),Z3817⟩,⟨(R u85 Z1111 85),(R u101 Z1996 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4131⟩⟩,⟨⟨(R u72 Z173 72),Z1375,(R u37 Z2290 37),Z3427⟩,⟨(R u79 Z555 79),(R u96 Z1654 96),Z2644,Z3654⟩,⟨Z980,Z1859,(R (R Z2856 u117 117) u127 127),Z3858⟩,⟨(R u85 Z1166 85),(R u72 Z2056 72),(R u57 Z3111 57),(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u72 Z1224 72),(R (R Z2138 u44 44) u58 58),Z3193⟩,⟨(R (R u72 Z404 72) u80 80),(R u21 Z1452 21),Z2372,Z3506⟩,⟨(R u14 Z696 14),Z1754,Z2691,Z3716⟩,⟨Z1038,(R u37 Z1910 37),Z2909,Z3885⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z1280 121),Z2170,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨(R u12 Z463 12),Z1518,Z2548,Z3560⟩,⟨Z921,(R Z1787 u33 33),(R Z2776 u53 53),Z3778⟩,⟨(R u21 Z1081 21),(R u37 Z1960 37),(R u121 Z2941 121),Z4104⟩⟩,⟨⟨(R u65 Z128 65),(R Z1340 u122 122),Z2251,Z3331⟩,⟨Z512,(R u96 Z1584 96),Z2594,Z3613⟩,⟨Z954,Z1819,Z2812,Z3826⟩,⟨(R u21 Z1130 21),Z2009,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),(R (R Z4138 u48 48) u112 112)⟩⟩,⟨⟨(R u72 Z180 72),Z1390,(R u101 Z2307 101),Z3433⟩,⟨(R Z562 u76 76),(R u96 (R Z1658 u80 80) 96),Z2675,Z3663⟩,⟨(R Z985 u81 81),Z1867,Z2863,Z3862⟩,⟨(R u85 Z1171 85),(R u57 Z2070 57),(R u57 Z3124 57),(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1235,Z2144,Z3204⟩,⟨Z429,(R u85 Z1475 85),(R u63 Z2394 63),Z3512⟩,⟨(R (R u79 Z775 79) u80 80),Z1758,Z2696,Z3722⟩,⟨(R u21 Z1044 21),Z1931,(R u57 Z2924 57),Z4026⟩⟩,⟨⟨(R u1 Z91 1),Z1296,(R (R Z2193 u44 44) u59 59),(R u96 Z3308 96)⟩,⟨(R u14 (R u12 Z471 12) 14),(R u96 Z1530 96),(R (R Z2563 u52 52) u58 58),Z3568⟩,⟨Z925,Z1798,Z2791,Z3784⟩,⟨(R u85 Z1103 85),(R u37 Z1971 37),(R (R u121 Z2945 121) u122 122),(R (R Z4115 u48 48) u112 112)⟩⟩,⟨⟨Z141,(R (R Z1363 u28 28) u59 59),(R (R Z2271 u76 76) u112 112),Z3341⟩,⟨(R u12 Z521 12),(R u79 Z1596 79),(R (R Z2616 u52 52) u59 59),Z3639⟩,⟨(R Z962 u17 17),(R (R Z1843 u44 44) u52 52),(R u63 Z2823 63),Z3830⟩,⟨(R u21 Z1141 21),(R (R Z2033 u8 8) u48 48),Z3096,Z4152⟩⟩,⟨⟨(R (R Z270 u5 5) u8 8),(R u96 Z1421 96),(R u101 Z2320 101),Z3445⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z1726,Z2679,Z3677⟩,⟨Z992,(R u37 Z1873 37),(R (R Z2881 u52 52) u64 64),Z3868⟩,⟨Z1195,(R u57 Z2083 57),(R (R Z3155 u117 117) u127 127),Z1195⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u57 Z1248 57),Z2156,(R Z3209 u122 122)⟩,⟨(R u65 Z441 65),(R u85 Z1490 85),(R u79 Z2426 79),Z3519⟩,⟨Z897,Z1765,Z2764,Z3755⟩,⟨(R u85 Z1060 85),(R u101 Z1936 101),(R u57 Z2928 57),Z4053⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1314 u28 28) u58 58),Z2205,Z3319⟩,⟨(R u12 Z475 12),(R u96 Z1541 96),Z2580,Z3574⟩,⟨(R Z932 u81 81),Z1808,Z2795,Z3791⟩,⟨(R u85 Z1107 85),(R u101 Z1985 101),(R u121 Z3039 121),Z4122⟩⟩,⟨⟨(R u12 Z155 12),(R Z1367 u59 59),Z2276,Z3375⟩,⟨(R Z538 u15 15),(R u96 Z1643 96),Z2639,Z3649⟩,⟨Z970,Z1851,Z2839,Z3835⟩,⟨Z1154,(R u72 Z2047 72),(R Z3102 u122 122),Z1154⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),(R u96 Z1427 96),Z2335,Z3489⟩,⟨(R (R Z669 u69 69) u78 78),Z1732,Z2683,Z3703⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1889 101),Z2893,Z3876⟩,⟨(R u72 Z1214 72),(R u121 Z2100 121),(R (R Z3179 u58 58) u64 64),(R u72 Z1214 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1221,Z2117,Z3186⟩,⟨(R (R u72 Z400 72) u80 80),(R u96 Z1438 96),(R u14 Z2348 14),Z3501⟩,⟨(R u16 (R u14 Z683 14) 16),Z1750,Z2688,Z3712⟩,⟨Z1029,(R u37 Z1906 37),Z2906,Z3881⟩⟩,⟨⟨(R u65 Z65 65),(R u121 Z1271 121),(R Z2167 u122 122),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨Z459,Z1507,(R u121 Z2516 121),Z3540⟩,⟨(R Z906 u17 17),Z1775,Z2769,Z3774⟩,⟨(R u21 Z1077 21),Z1957,(R u121 Z2938 121),Z4058⟩⟩,⟨⟨(R u65 Z118 65),(R Z1337 u122 122),Z2220,Z3326⟩,⟨Z505,(R (R Z1574 u15 15) u32 32),(R Z2591 u122 122),Z3591⟩,⟨Z944,(R Z1814 u97 97),(R Z2803 u117 117),Z3820⟩,⟨(R u85 Z1112 85),(R u101 Z1997 101),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R (R Z4133 u48 48) u112 112)⟩⟩,⟨⟨(R u72 Z174 72),Z1381,(R u37 Z2291 37),Z3428⟩,⟨(R u79 Z556 79),(R u96 (R Z1655 u80 80) 96),Z2645,Z3656⟩,⟨Z981,Z1862,(R (R Z2858 u117 117) u127 127),Z3859⟩,⟨(R u85 Z1167 85),(R Z2058 u112 112),(R u57 Z3112 57),(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u96 (R u72 Z1225 72) 96),(R (R Z2140 u44 44) u58 58),Z3198⟩,⟨(R (R u72 Z405 72) u80 80),(R u21 Z1458 21),(R (R Z2377 u78 78) u112 112),Z3508⟩,⟨(R (R u79 Z771 79) u80 80),Z1755,Z2692,Z3718⟩,⟨Z1039,(R u37 Z1911 37),Z2910,Z3886⟩⟩,⟨⟨(R u65 Z70 65),(R Z1282 u81 81),Z2181,Z3301⟩,⟨(R u14 Z465 14),(R u14 Z1519 14),Z2551,Z3563⟩,⟨Z922,(R Z1788 u33 33),(R Z2777 u53 53),Z3780⟩,⟨(R u21 Z1083 21),(R u37 Z1961 37),(R u121 Z2942 121),(R (R Z4105 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z129 65),Z1341,Z2252,Z3333⟩,⟨(R u12 Z515 12),(R u96 (R u79 Z1585 79) 96),Z2610,Z3620⟩,⟨Z956,Z1822,Z2813,Z3827⟩,⟨(R u21 Z1131 21),Z2011,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z4139 u48 48) u112 112)⟩⟩,⟨⟨Z183,Z1391,(R u101 Z2311 101),Z3436⟩,⟨(R u16 (R u12 Z566 12) 16),Z1712,Z2676,Z3665⟩,⟨(R Z988 u81 81),Z1868,Z2869,Z3863⟩,⟨Z1180,(R u57 Z2074 57),(R u121 Z3137 121),Z1180⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 Z1239 57),Z2148,(R Z3205 u122 122)⟩,⟨(R u65 Z434 65),(R u85 Z1481 85),(R u63 Z2399 63),Z3514⟩,⟨Z883,(R Z1760 u97 97),Z2698,Z3724⟩,⟨(R u21 Z1046 21),(R u101 Z1932 101),(R u57 Z2925 57),Z4040⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1310 u28 28) u58 58),(R (R Z2194 u44 44) u59 59),(R (R Z3311 u112 112) u127 127)⟩,⟨(R u14 (R u12 Z472 12) 14),Z1533,(R (R Z2565 u52 52) u58 58),Z3569⟩,⟨Z927,Z1799,Z2792,Z3786⟩,⟨(R u85 Z1104 85),(R u37 Z1972 37),(R u121 Z3027 121),Z4116⟩⟩,⟨⟨(R u12 Z149 12),(R (R Z1364 u28 28) u59 59),(R (R Z2272 u76 76) u112 112),Z3342⟩,⟨(R u12 Z522 12),(R u96 Z1636 96),(R (R Z2618 u52 52) u59 59),Z3641⟩,⟨Z967,(R (R Z1844 u44 44) u52 52),(R u63 Z2824 63),Z3831⟩,⟨(R u21 Z1142 21),(R (R Z2035 u8 8) u48 48),(R Z3099 u122 122),(R u21 Z1142 21)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1422,(R u101 Z2322 101),Z3456⟩,⟨(R (R Z644 u5 5) u15 15),Z1727,Z2680,Z3680⟩,⟨Z995,(R u37 Z1875 37),(R (R Z2884 u52 52) u64 64),Z3873⟩,⟨(R (R Z1203 u8 8) u32 32),(R Z2086 u33 33),Z3158,(R (R Z1203 u8 8) u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u57 Z1251 57),Z2158,(R Z3210 u122 122)⟩,⟨(R u65 Z443 65),(R u85 Z1493 85),(R (R Z2429 u112 112) u127 127),Z3521⟩,⟨Z898,Z1770,Z2765,Z3756⟩,⟨(R u85 Z1062 85),(R u101 Z1937 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4054⟩⟩,⟨⟨Z113,Z1322,Z2213,Z3321⟩,⟨(R u14 Z476 14),Z1544,Z2583,Z3575⟩,⟨(R Z934 u81 81),Z1809,Z2796,Z3792⟩,⟨(R u85 Z1108 85),(R u101 Z1986 101),(R u121 Z3040 121),(R (R Z4124 u48 48) u112 112)⟩⟩,⟨⟨(R u12 Z156 12),Z1370,(R u37 Z2278 37),Z3378⟩,⟨(R u79 Z550 79),(R u96 Z1647 96),Z2641,Z3651⟩,⟨Z971,Z1853,Z2842,Z3840⟩,⟨(R u85 Z1156 85),Z2049,(R Z3104 u122 122),(R u85 Z1156 85)⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z1429,(R u14 Z2336 14),Z3491⟩,⟨(R u16 (R u14 Z672 14) 16),(R Z1734 u33 33),Z2684,Z3706⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1891 101),Z2894,Z3877⟩,⟨Z1215,(R u121 Z2102 121),(R (R Z3180 u58 58) u64 64),Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u96 (R u72 Z1222 72) 96),Z2122,Z3187⟩,⟨(R (R u72 Z401 72) u80 80),(R Z1444 u76 76),(R u14 Z2349 14),Z3503⟩,⟨(R u16 (R u14 Z684 14) 16),Z1752,Z2689,Z3713⟩,⟨Z1036,(R u37 Z1907 37),Z2907,Z3882⟩⟩,⟨⟨(R u65 Z67 65),(R u121 Z1274 121),(R Z2168 u122 122),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨(R u14 (R u12 Z460 12) 14),(R u14 Z1510 14),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3545⟩,⟨(R Z908 u17 17),Z1782,Z2770,Z3775⟩,⟨(R u21 Z1078 21),Z1958,(R u121 Z2939 121),Z4062⟩⟩,⟨⟨(R u65 Z126 65),(R Z1338 u122 122),Z2221,Z3327⟩,⟨(R (R Z506 u76 76) u78 78),(R u96 Z1580 96),(R Z2592 u122 122),Z3608⟩,⟨Z945,(R Z1817 u97 97),Z2806,Z3823⟩,⟨Z1128,(R u101 Z1998 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R Z4134 u48 48) u112 112)⟩⟩,⟨⟨Z177,Z1388,Z2299,Z3430⟩,⟨(R u79 Z557 79),(R u96 (R Z1656 u80 80) 96),Z2646,Z3658⟩,⟨Z982,Z1865,Z2859,Z3860⟩,⟨(R u85 Z1168 85),Z2064,(R u63 (R u57 Z3117 57) 63),(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u96 Z1226 96),(R (R Z2141 u44 44) u58 58),Z3199⟩,⟨Z406,(R u21 Z1461 21),(R (R Z2379 u78 78) u112 112),Z3509⟩,⟨(R (R u79 Z773 79) u80 80),Z1756,Z2693,Z3719⟩,⟨Z1040,(R u37 Z1913 37),Z2911,Z4024⟩⟩,⟨⟨(R u65 Z71 65),Z1288,Z2188,(R u96 Z3303 96)⟩,⟨Z469,(R u14 Z1520 14),Z2560,Z3564⟩,⟨Z923,Z1796,(R Z2778 u53 53),Z3782⟩,⟨(R u21 Z1085 21),(R u37 Z1969 37),(R u121 Z2943 121),Z4106⟩⟩,⟨⟨(R u65 Z130 65),Z1352,Z2257,Z3337⟩,⟨(R u12 Z516 12),(R u96 (R u79 Z1587 79) 96),Z2613,Z3632⟩,⟨(R Z957 u17 17),(R (R Z1839 u44 44) u52 52),(R u63 Z2814 63),Z3828⟩,⟨(R u21 Z1133 21),Z2017,Z3088,Z4141⟩⟩,⟨⟨(R u72 Z186 72),Z1392,(R u101 Z2316 101),Z3437⟩,⟨(R u12 Z567 12),Z1723,Z2677,Z3668⟩,⟨Z989,Z1869,Z2875,Z3864⟩,⟨Z1182,(R u57 Z2076 57),(R u121 Z3138 121),Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 Z1242 57),Z2150,(R Z3206 u122 122)⟩,⟨(R u65 Z437 65),(R u85 Z1482 85),(R (R Z2404 u15 15) u48 48),Z3515⟩,⟨Z894,(R Z1761 u97 97),Z2699,Z3737⟩,⟨(R u21 Z1050 21),(R u101 Z1933 101),(R u57 Z2926 57),(R (R Z4041 u48 48) u112 112)⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1311 u28 28) u58 58),(R (R Z2195 u44 44) u59 59),Z3317⟩,⟨(R u12 Z473 12),(R u96 Z1537 96),(R (R Z2567 u52 52) u58 58),Z3570⟩,⟨Z929,Z1800,Z2793,Z3787⟩,⟨(R u85 Z1105 85),(R u37 Z1974 37),(R u121 Z3028 121),Z4117⟩⟩,⟨⟨(R u12 Z150 12),(R (R Z1365 u28 28) u59 59),(R (R Z2274 u76 76) u112 112),Z3353⟩,⟨Z528,(R u96 Z1637 96),(R (R Z2619 u52 52) u59 59),Z3644⟩,⟨Z968,Z1845,(R Z2829 u53 53),Z3832⟩,⟨(R u21 Z1143 21),Z2043,(R Z3100 u122 122),(R u21 Z1143 21)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u15 15),Z1424,Z2325,Z3458⟩,⟨(R u79 Z656 79),Z1728,Z2681,Z3689⟩,⟨(R (R Z1011 u28 28) u52 52),(R u37 Z1879 37),(R (R Z2885 u52 52) u64 64),Z3874⟩,⟨(R (R Z1206 u8 8) u32 32),(R u121 Z2093 121),Z3166,(R (R Z1206 u8 8) u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1256 u17 17),Z2161,(R u63 Z3226 63)⟩,⟨(R u65 Z447 65),Z1496,Z2488,Z3522⟩,⟨Z899,Z1771,Z2766,Z3757⟩,⟨(R u85 Z1066 85),(R u101 Z1938 101),(R u121 Z2935 121),Z4055⟩⟩,⟨⟨(R u65 Z115 65),Z1325,Z2217,Z3322⟩,⟨(R u14 Z478 14),Z1553,Z2586,Z3577⟩,⟨Z936,Z1810,Z2797,Z3810⟩,⟨(R u85 Z1109 85),(R u101 Z1987 101),(R u121 Z3041 121),Z4125⟩⟩,⟨⟨(R u12 Z161 12),Z1372,(R u37 Z2284 37),Z3384⟩,⟨(R u79 Z551 79),(R u96 Z1650 96),Z2642,Z3652⟩,⟨Z972,Z1855,Z2851,Z3841⟩,⟨(R u85 Z1157 85),(R u72 Z2050 72),Z3105,(R u85 Z1157 85)⟩⟩,⟨⟨(R u72 Z336 72),(R u96 Z1431 96),(R u14 Z2339 14),Z3495⟩,⟨(R u16 (R u14 Z674 14) 16),(R Z1735 u33 33),Z2685,Z3707⟩,⟨Z1017,(R u101 Z1895 101),Z2899,Z3878⟩,⟨(R u96 (R u72 Z1216 72) 96),(R u121 Z2106 121),(R (R Z3181 u58 58) u64 64),(R u96 (R u72 Z1216 72) 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
