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
private def s2695797 : Store4 := (node (node (node (node (node (lf 155655) (lf 101167352037526) (lf 136905372803303) (lf 12214992950)) (node (lf 1812111379) (lf 112713432342661) (lf 1007715) (lf 11275165736)) (node (lf 29140078338053) (lf 1695823) (lf 3514795) (lf 15034024008)) (node (lf 15906218125) (lf 136903762043093) (lf 3490133) (lf 15906218125))) (node (node (lf 2483200005) (lf 12685107355) (lf 9150634525732254580904) (lf 12215107638)) (node (lf 116560313360516) (lf 127007486189767) (lf 1745077) (lf 131953475846196)) (node (lf 88859811084653856798556166) (lf 16040714383) (lf 3408169) (lf 15034138710)) (node (lf 11745419407) (lf 1810525) (lf 3375461) (lf 11745419407))) (node (node (lf 13355786375) (lf 1432179320012849198) (lf 110016382146554406048989228) (lf 12215148598)) (node (lf 819742003734659206) (lf 119310502125705) (lf 1711436586065690684) (lf 1572931)) (node (lf 1333088032240467976) (lf 123709085524113) (lf 3522869) (lf 15301697636)) (node (lf 106114751766673) (lf 123710025195679) (lf 3375473) (lf 106114751766673))) (node (node (lf 900812294115631236) (lf 680003) (lf 132507192058031) (lf 16107462768)) (node (lf 105014032031895) (lf 1679437) (lf 141303956250849) (lf 14228676692)) (node (lf 1532067) (lf 1531274456545656852) (lf 3408201) (lf 1532067)) (node (lf 1387137825643986964) (lf 1603336999258325028) (lf 3441021) (lf 1387137825643986964)))) (node (node (node (lf 1335429) (lf 136902151184567) (lf 136904835915945) (lf 14228258900)) (node (lf 3556941843) (lf 8412670172895966150788) (lf 811059) (lf 100067638165556)) (node (lf 95119098552453) (lf 6375989319) (lf 3375385) (lf 131954818023496)) (node (lf 7449485359) (lf 123709622493385) (lf 3424599) (lf 7449485359))) (node (node (lf 10000343173) (lf 68723570860085) (lf 876643) (lf 14228373588)) (node (lf 3691175943) (lf 127008023109831) (lf 16711884985) (lf 12214362166)) (node (lf 127005875314855) (lf 62127843418185) (lf 3195179) (lf 15772336214)) (node (lf 8781505959783715618958) (lf 68725718556749) (lf 3506533) (lf 8781505959783715618958))) (node (node (lf 13356032135) (lf 106115691372703) (lf 8855504637150434525356) (lf 1597603)) (node (lf 153933104447496) (lf 8560226109437932765320) (lf 1153060608667254972) (lf 14362869846)) (node (lf 128105521225897) (lf 6107603027) (lf 3473719) (lf 131956831289446)) (node (lf 132503030800529) (lf 1004422578034032798) (lf 3482023) (lf 132503030800529))) (node (node (lf 112161729912964) (lf 1613893) (lf 1076488969238724782) (lf 16912769148)) (node (lf 999903581552427150) (lf 7315497029) (lf 1157563659344281792) (lf 1835203)) (node (lf 4094042157) (lf 1540282755446358086) (lf 3162443) (lf 4094042157)) (node (lf 1499191) (lf 1612349146651181126) (lf 3359103) (lf 1499191)))) (node (node (node (lf 1597575) (lf 136901614280873) (lf 136904835899593) (lf 1925264)) (node (lf 696341) (lf 56630687899719) (lf 2040037) (lf 109963242962996)) (node (lf 30239724216359) (lf 7449731087) (lf 3522841) (lf 15034122324)) (node (lf 4228243471) (lf 1008925627905638600) (lf 3359067) (lf 4228243471))) (node (node (lf 2617319431) (lf 139101174472891) (lf 1941613) (lf 15436333158)) (node (lf 47832446984199) (lf 44535120453701) (lf 8389615675) (lf 117659958689846)) (node (lf 6715398561535624495238) (lf 123709085573265) (lf 3457327) (lf 15302656100)) (node (lf 1369121227842879528) (lf 139103322218715) (lf 3424615) (lf 1369121227842879528))) (node (node (lf 40134925950983) (lf 106115557171377) (lf 62129856897103) (lf 14362632278)) (node (lf 120409073868947) (lf 12175328519692063703106) (lf 210014908956734) (lf 1572971)) (node (lf 8560118005452542083208) (lf 6107586579) (lf 3277119) (lf 16108052592)) (node (lf 3557187603) (lf 1153045214564942032) (lf 3539315) (lf 3557187603))) (node (node (lf 927837190414786694) (lf 46734143692805) (lf 1657386792662171728) (lf 11274838056)) (node (lf 417827) (lf 14027432133) (lf 3195139) (lf 16107044931)) (node (lf 7315365933) (lf 119311441649815) (lf 3342667) (lf 7315365933)) (node (lf 1396146124410372118) (lf 130857454854342) (lf 3473791) (lf 1396146124410372118)))) (node (node (node (lf 1089541) (lf 4228358203) (lf 132506789159081) (lf 1294371)) (node (lf 3556941829) (lf 56630687883271) (lf 2072789) (lf 125356405981236)) (node (lf 56627600613383) (lf 16040730831) (lf 3211559) (lf 15772319828)) (node (lf 12819243183) (lf 6376087635) (lf 3318163) (lf 12819243183))) (node (node (lf 4765048839) (lf 1135011022429913260) (lf 68727060930637) (lf 16912728188)) (node (lf 100615985488007) (lf 1477220814650114056) (lf 2072701) (lf 12214689846)) (node (lf 26940786663461) (lf 114912724066449) (lf 3391797) (lf 16107962480)) (node (lf 106114751783057) (lf 1826911) (lf 3178861) (lf 106114751783057))) (node (node (lf 92918464454789) (lf 1153027620231119024) (lf 7449927759) (lf 15436374118)) (node (lf 499733) (lf 1695939) (lf 141304224751841) (lf 16913006716)) (node (lf 10994736881380318609442) (lf 1531274456545771588) (lf 3227973) (lf 16913358972)) (node (lf 33538661834789) (lf 106993846205060452603936802) (lf 3219847) (lf 33538661834789))) (node (node (lf 936845489248256140) (lf 97926090784102505085681668) (lf 9445818464107210014896) (lf 117659019165736)) (node (lf 1351717) (lf 13758931085) (lf 3326211) (lf 16912449603)) (node (lf 15906250925) (lf 118761685827734) (lf 3375445) (lf 15906250925)) (node (lf 101717107859607) (lf 132506789404901) (lf 1179683) (lf 101717107859607))))) (node (node (node (node (lf 9518817198302440767492) (lf 104465886920854) (lf 132506789404873) (lf 1573008)) (node (lf 10134659219) (lf 117111478853765) (lf 1007699) (lf 131952670539816)) (node (lf 55528894341157) (lf 5436465223) (lf 3547567) (lf 125357748158536)) (node (lf 1433647) (lf 123709622509769) (lf 3539285) (lf 1433647))) (node (node (lf 4630683653) (lf 12819325083) (lf 9150666052578913616040) (lf 1573022)) (node (lf 1237015) (lf 127008023060679) (lf 17249018089) (lf 16644472884)) (node (lf 88859811120685952352403462) (lf 8781650092566125265038) (lf 3457321) (lf 125358687682646)) (node (lf 16040452263) (lf 68725718605909) (lf 3391845) (lf 16040452263))) (node (node (lf 11208351879) (lf 106115691405495) (lf 110016824881924623630434348) (lf 1572899)) (node (lf 963870386419851410) (lf 119311039013001) (lf 1711436586065559612) (lf 1597632)) (node (lf 1333091880732491784) (lf 132506252353681) (lf 3359031) (lf 131956697071716)) (node (lf 132504104607917) (lf 123710025162959) (lf 3408241) (lf 132504104607917))) (node (node (lf 1207006484530044932) (lf 811075) (lf 131407143362735) (lf 2031651)) (node (lf 122606218076311) (lf 5436448837) (lf 141303956250817) (lf 14362001475)) (node (lf 1053944579064430754) (lf 990910679573102740) (lf 3424585) (lf 1053944579064430754)) (node (lf 11363464594523139899412) (lf 1603340847750348836) (lf 3473789) (lf 11363464594523139899412)))) (node (node (node (lf 1597573) (lf 136901614297257) (lf 128108608430249) (lf 14362476630)) (node (lf 5704425491) (lf 1630279) (lf 679987) (lf 12886376500)) (node (lf 8412526040113757855906) (lf 7449731143) (lf 3408153) (lf 16644636744)) (node (lf 4228243495) (lf 136904298930389) (lf 3473751) (lf 4228243495))) (node (node (lf 13221568645) (lf 68723570810925) (lf 1007723) (lf 14362591318)) (node (lf 5838659591) (lf 7896134315035445444742) (lf 1153058409375531192) (lf 13087719478)) (node (lf 127004935774343) (lf 1513271052884099148) (lf 3244331) (lf 131955757547606)) (node (lf 1450033) (lf 8389369941) (lf 3539301) (lf 1450033))) (node (node (lf 1122313) (lf 106115691307167) (lf 9298226494919463764140) (lf 13423108168)) (node (lf 1270064576834265106) (lf 8560262138234951729288) (lf 7449862207) (lf 1835200)) (node (lf 128105521160329) (lf 5704933395) (lf 3506487) (lf 16644882534)) (node (lf 132504104607889) (lf 123709890961617) (lf 3359091) (lf 132504104607889))) (node (node (lf 96217938927759) (lf 46734412161093) (lf 1974385) (lf 98967321215016)) (node (lf 1335331) (lf 7315628109) (lf 1157563658807279808) (lf 15301640259)) (node (lf 3288702989) (lf 1540282755446358038) (lf 3244363) (lf 3288702989)) (node (lf 34638307680279) (lf 1612349146651181094) (lf 3383707) (lf 34638307680279)))) (node (node (node (lf 1335443) (lf 136902151184553) (lf 136904835899561) (lf 16107307120)) (node (lf 3556941829) (lf 47833655336967) (lf 2040021) (lf 116560312827956)) (node (lf 56628003282983) (lf 100949364644900102929432590) (lf 3244315) (lf 125358553464916)) (node (lf 7449600047) (lf 1117012018962530504) (lf 3391835) (lf 7449600047))) (node (node (lf 4764803079) (lf 106115557138605) (lf 68727060930661) (lf 1294443)) (node (lf 100615985488019) (lf 40136939708425) (lf 1007707) (lf 15033876534)) (node (lf 8486285992611741450374) (lf 132505178595473) (lf 3178801) (lf 15436873830)) (node (lf 1369155862660497452) (lf 123709890928845) (lf 3457383) (lf 1369155862660497452))) (node (node (lf 2751537157) (lf 9445602264933595545776) (lf 62129856897071) (lf 1835043)) (node (lf 102265185853586) (lf 1695949) (lf 210014103650366) (lf 1925312)) (node (lf 8560118009301034123400) (lf 1744981) (lf 3309887) (lf 2031723)) (node (lf 3959873587) (lf 1153045214564909264) (lf 3252619) (lf 3959873587))) (node (node (lf 927837191354310790) (lf 55530236715013) (lf 1657386792662171696) (lf 13087604776)) (node (lf 811043) (lf 14832771277) (lf 3227907) (lf 16107724912)) (node (lf 7315234829) (lf 122060287959238) (lf 3490125) (lf 7315234829)) (node (lf 1396149973036613654) (lf 130857454854310) (lf 3506559) (lf 1396149973036613654)))) (node (node (node (lf 1409359877) (lf 4094124083) (lf 136904835670185) (lf 1335454)) (node (lf 5704687637) (lf 98530627489893313900199942) (lf 2072757) (lf 126455917625396)) (node (lf 56628540203047) (lf 14966972615) (lf 3227943) (lf 131955623329876)) (node (lf 11879702671) (lf 104576584825608357357961242) (lf 3514795) (lf 11879702671))) (node (node (lf 9597689991) (lf 1564735) (lf 68727060930605) (lf 11275624488)) (node (lf 118208171532423) (lf 1477224663142154248) (lf 68727732019293) (lf 131953610063926)) (node (lf 22542605918217) (lf 132506252353741) (lf 3424565) (lf 2031840)) (node (lf 132504104607919) (lf 6376087639) (lf 3309933) (lf 132504104607919))) (node (node (lf 110510650499205) (lf 1153027620096901296) (lf 7449927727) (lf 1925155)) (node (lf 761877) (lf 1794255) (lf 141304224751809) (lf 13422362691)) (node (lf 1433773) (lf 1531274456545771540) (lf 3293509) (lf 16644964464)) (node (lf 29140480991253) (lf 1876069) (lf 3375485) (lf 29140480991253))) (node (node (lf 936845489248256136) (lf 97926681079912863791333380) (lf 9445818464107209818288) (lf 15033761832)) (node (lf 29140078370853) (lf 15906611405) (lf 3350935) (lf 16913031292)) (node (lf 12684992677) (lf 122060220711062) (lf 3391829) (lf 12684992677)) (node (lf 855785096552431766) (lf 136904835916005) (lf 1335440) (lf 855785096552431766))))) (node (node (node (node (lf 1106053) (lf 106115288719541) (lf 132506789404841) (lf 1597584)) (node (lf 10403111059) (lf 8412670172896167502018) (lf 1007667) (lf 16644374568)) (node (lf 55528894275589) (lf 6376005711) (lf 3383707) (lf 126457259802696)) (node (lf 3288719399) (lf 136904298930391) (lf 3359063) (lf 3288719399))) (node (node (lf 4630814725) (lf 104466222637210) (lf 893035) (lf 1597598)) (node (lf 3691175955) (lf 118210990497927) (lf 16712016089) (lf 138550545711156)) (node (lf 127005338443943) (lf 1712209) (lf 3522857) (lf 126458199326806)) (node (lf 16040583343) (lf 6241869909) (lf 3424613) (lf 16040583343))) (node (node (lf 11208417415) (lf 106115691405471) (lf 139104396091565) (lf 1573027)) (node (lf 963870386419851398) (lf 8560262142083443769540) (lf 14020088513050138345532) (lf 13423345736)) (node (lf 101716168335497) (lf 8855378520966094717072) (lf 3408183) (lf 16644866148)) (node (lf 106114751733905) (lf 123710025162911) (lf 3441009) (lf 106114751733905))) (node (node (lf 112709673787525) (lf 1614019) (lf 1080995317913796782) (lf 2031779)) (node (lf 105014032031887) (lf 6241787981) (lf 141303956119745) (lf 14362894422)) (node (lf 1417261) (lf 1761367) (lf 3457353) (lf 1417261)) (node (lf 1387141674136010772) (lf 1062977070777794724) (lf 3506557) (lf 1387141674136010772)))) (node (node (node (lf 1204359) (lf 106115288703145) (lf 136905372803301) (lf 1835152)) (node (lf 172037) (lf 47834058006599) (lf 1666398938913718322) (lf 12080144436)) (node (lf 8412526040113556504708) (lf 5302181903) (lf 3473689) (lf 138551887888456)) (node (lf 3154436111) (lf 136903762026697) (lf 3490135) (lf 3154436111))) (node (node (lf 13221601413) (lf 8389107765) (lf 1941739) (lf 1835166)) (node (lf 5838921751) (lf 8486430125394151096454) (lf 1024123) (lf 109963377180726)) (node (lf 127005875364007) (lf 123709085573321) (lf 3309867) (lf 16644751446)) (node (lf 62125695688745) (lf 8389369933) (lf 3359079) (lf 62125695688745))) (node (node (lf 2751537159) (lf 106115691421881) (lf 1957999) (lf 14227767331)) (node (lf 120407194820755) (lf 8560262142083443769480) (lf 210014909087838) (lf 15302393956)) (node (lf 8560118009301034123428) (lf 6107619411) (lf 3522871) (lf 138553901154406)) (node (lf 3691421747) (lf 1013431976714764496) (lf 3391859) (lf 3691421747))) (node (node (lf 113810124972175) (lf 55530505183301) (lf 62129856946257) (lf 100066832859176)) (node (lf 303139) (lf 7315496973) (lf 3162371) (lf 15302418532)) (node (lf 7315267629) (lf 1540278906820018198) (lf 3260747) (lf 7315267629)) (node (lf 1396149973036711974) (lf 1612345298024710182) (lf 3408255) (lf 1396149973036711974)))) (node (node (node (lf 1597587) (lf 864792845495992488) (lf 136905372803273) (lf 2031760)) (node (lf 5704425477) (lf 56629748359175) (lf 2039989) (lf 117659824472116)) (node (lf 30239321546759) (lf 14027448519) (lf 3490077) (lf 126458065109076)) (node (lf 91277957943850287122137102) (lf 6376104027) (lf 3440987) (lf 91277957943850287122137102))) (node (node (lf 2617434119) (lf 139101174472885) (lf 62129722662989) (lf 16107421808)) (node (lf 118208171532435) (lf 1477224663142154308) (lf 1007675) (lf 125356540198966)) (node (lf 8486322024707295297670) (lf 123709085556937) (lf 3211569) (lf 1835115)) (node (lf 106114751783081) (lf 139103322218701) (lf 3506535) (lf 106114751783081))) (node (node (lf 4899020805) (lf 1153027620231151800) (lf 7584211023) (lf 1835171)) (node (lf 119859250946194) (lf 1679555) (lf 1720442135247568958) (lf 16107700336)) (node (lf 8560118009301034107016) (lf 51132995625029) (lf 3547567) (lf 2031851)) (node (lf 3691405331) (lf 1153045214430691536) (lf 3449251) (lf 3691405331))) (node (node (lf 792713258540826760) (lf 55531042086981) (lf 1657386792527724592) (lf 109962437656616)) (node (lf 1351843) (lf 15906513101) (lf 3252619) (lf 2031683)) (node (lf 11879686309) (lf 999917878962077846) (lf 3359055) (lf 11879686309)) (node (lf 105015777091751) (lf 127558852591782) (lf 3539327) (lf 105015777091751)))) (node (node (node (lf 2483101701) (lf 4228341787) (lf 9150666052579048063176) (lf 11275583528)) (node (lf 46732801122309) (lf 98531217785703672605851654) (lf 1876181) (lf 12080472116)) (node (lf 56628540137479) (lf 16040714439) (lf 3309863) (lf 16644735060)) (node (lf 16040468655) (lf 14967087323) (lf 3228003) (lf 16040468655))) (node (node (lf 10134560903) (lf 4228341815) (lf 68726792429645) (lf 12080021539)) (node (lf 118209782210711) (lf 1477224663142137864) (lf 68726792364093) (lf 16644489270)) (node (lf 10920688686960707141640) (lf 123709085556881) (lf 3473717) (lf 16913268860)) (node (lf 132503030849681) (lf 6376054863) (lf 3285391) (lf 132503030849681))) (node (node (lf 110512261177481) (lf 565315) (lf 110620845065368920025317422) (lf 1335403)) (node (lf 761917) (lf 1794243) (lf 141304224686305) (lf 13423370312)) (node (lf 1532077) (lf 1531270608053633044) (lf 3227975) (lf 138554572243056)) (node (lf 1387141674136125476) (lf 1603340847750594628) (lf 3391869) (lf 1387141674136125476))) (node (node (lf 936845489248239752) (lf 97926681115943859833552900) (lf 9445818464106941382832) (lf 125355600674856)) (node (lf 29139809902597) (lf 14832738445) (lf 3416479) (lf 116561655005256)) (node (lf 12684992653) (lf 123709622509781) (lf 3424597) (lf 12684992653)) (node (lf 104465954168998) (lf 128108608659657) (lf 11275468840) (lf 104465954168998))))) (node (node (node (node (lf 1204357) (lf 106115288719529) (lf 136904835915977) (lf 13422952520)) (node (lf 1220629) (lf 7822338331541218279556) (lf 811091) (lf 138549740404776)) (node (lf 88255274378863047984037892) (lf 7449747535) (lf 3244301) (lf 13422649416)) (node (lf 4228259887) (lf 136903762043081) (lf 3408215) (lf 4228259887))) (node (node (lf 9463472261) (lf 1548349) (lf 909419) (lf 13423067208)) (node (lf 5838659603) (lf 127007083520135) (lf 16712016057) (lf 12886392886)) (node (lf 100616656707719) (lf 62127843434569) (lf 3162411) (lf 14362173526)) (node (lf 16040452239) (lf 8389369947) (lf 3457381) (lf 16040452239))) (node (node (lf 13355901063) (lf 106115691372719) (lf 132507057627309) (lf 1335363)) (node (lf 188425) (lf 7969930299079227113608) (lf 16980353213) (lf 14228652116)) (node (lf 101716168319113) (lf 5839167571) (lf 3424567) (lf 138553766936676)) (node (lf 132504104607913) (lf 123710025097375) (lf 3457393) (lf 132504104607913))) (node (node (lf 112161729937549) (lf 1630403) (lf 1080995317913600174) (lf 16912449571)) (node (lf 999903581552459918) (lf 6241755205) (lf 141303419248833) (lf 1835075)) (node (lf 3288703013) (lf 52232641372183) (lf 3490121) (lf 3288703013)) (node (lf 846777897163456660) (lf 1892455) (lf 3539325) (lf 846777897163456660)))) (node (node (node (lf 1335431) (lf 136902151184565) (lf 132506789388489) (lf 1179755)) (node (lf 434197) (lf 56630151028807) (lf 2072825) (lf 13087703092)) (node (lf 1368103) (lf 7449862223) (lf 3490073) (lf 117661971955796)) (node (lf 7449468967) (lf 136904298930377) (lf 3539287) (lf 7449468967))) (node (node (lf 7231862348606289805445) (lf 106115557187765) (lf 1958123) (lf 15302115428)) (node (lf 47832446984211) (lf 1646665) (lf 8389615707) (lf 116560447045686)) (node (lf 127005875298439) (lf 132506252353743) (lf 3326251) (lf 138552827412566)) (node (lf 62125695672361) (lf 123709890978005) (lf 3408231) (lf 62125695672361))) (node (node (lf 4899020807) (lf 106115691389105) (lf 7584211047) (lf 14228414548)) (node (lf 120409073901723) (lf 8560262142083443753096) (lf 210014909087806) (lf 15436611686)) (node (lf 8560081976655523119240) (lf 5839151123) (lf 3211583) (lf 16107044971)) (node (lf 3959857203) (lf 1153045214564942040) (lf 3506547) (lf 3959857203))) (node (node (lf 113811198828687) (lf 55531042054213) (lf 62129856946225) (lf 12886278184)) (node (lf 319523) (lf 100344827939109294114897932) (lf 3187075) (lf 15436636262)) (node (lf 4094009381) (lf 1540282755446259734) (lf 3293515) (lf 4094009381)) (node (lf 1396149973036711958) (lf 1612349146650951718) (lf 3441023) (lf 1396149973036711958)))) (node (node (node (lf 873787397950718084) (lf 1116994424628740264) (lf 136905372803241) (lf 16912613500)) (node (lf 5704687637) (lf 56630687948871) (lf 2072805) (lf 15033860148)) (node (lf 56628540153895) (lf 14966989007) (lf 3178789) (lf 14227955796)) (node (lf 11879702695) (lf 6241869907) (lf 3490139) (lf 11879702695))) (node (node (lf 4764917767) (lf 139101174472877) (lf 62129722662957) (lf 2031774)) (node (lf 118209782145171) (lf 12101424440460528091144) (lf 8255135803) (lf 126456051843126)) (node (lf 1384489) (lf 132505178579145) (lf 3375413) (lf 1925344)) (node (lf 132503030849705) (lf 1135028616763703500) (lf 3539303) (lf 132503030849705))) (node (node (lf 4899282953) (lf 1153027620231151792) (lf 7584210991) (lf 15302156388)) (node (lf 4093861909) (lf 1794253) (lf 141304224751857) (lf 2031808)) (node (lf 483375) (lf 51132995510293) (lf 3178821) (lf 16912449643)) (node (lf 1482805) (lf 6913040483) (lf 3187075) (lf 1482805))) (node (node (lf 936828446616682632) (lf 55531042021381) (lf 9445818464107210014928) (lf 116559507521576)) (node (lf 1368227) (lf 14832738501) (lf 3293443) (lf 2031811)) (node (lf 12685025453) (lf 122060287959190) (lf 3293521) (lf 12685025453)) (node (lf 105015777091735) (lf 130857387475110) (lf 1294480) (lf 105015777091735)))) (node (node (node (lf 4630585349) (lf 12819341499) (lf 9150666052579048063144) (lf 12080889908)) (node (lf 116560313360530) (lf 118211393167559) (lf 1876149) (lf 15772057652)) (node (lf 88858040197222780681601030) (lf 16040845519) (lf 3375401) (lf 138552693194836)) (node (lf 12819226791) (lf 122060556427418) (lf 3342691) (lf 12819226791))) (node (node (lf 11208302727) (lf 4228309039) (lf 68726792429613) (lf 12080930868)) (node (lf 118209782145159) (lf 128107132035271) (lf 1711436586065690716) (lf 138550679928886)) (node (lf 1333091880732508196) (lf 132506252353737) (lf 3506485) (lf 126459138850916)) (node (lf 106114751766697) (lf 123710025195735) (lf 3342703) (lf 106114751766697))) (node (node (lf 900812294115631238) (lf 581699) (lf 132507192058063) (lf 1925283)) (node (lf 10478164998019837231116) (lf 1053962173398220994) (lf 141304224555201) (lf 14227767363)) (node (lf 1532079) (lf 12544200348022960848916) (lf 3375433) (lf 16913465468)) (node (lf 1387141674136125460) (lf 1603340847750594596) (lf 3416479) (lf 1387141674136125460))) (node (node (lf 1543675923) (lf 117111747322053) (lf 9445818463007429755056) (lf 126455112319016)) (node (lf 55528894308389) (lf 15906480269) (lf 3449251) (lf 117661166649416)) (node (lf 15906349229) (lf 119311441764553) (lf 3473749) (lf 15906349229)) (node (lf 104465954168982) (lf 128108608659625) (lf 12080775220) (lf 104465954168982))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13423b0c29106d1 0xd1c1b54763895a 0x168e2ef85a28ecb 0x25c0ef47678b86) (w 0x17ac2c24769839a 0x150a3b6c55f0ed7 0x1dc6284876f8bd6 0x7b23b9c5df0bb9)) (q (w 0x41c0ac823f0222 0x13bc27a85170a56 0x1dd600184ed09e6 0x14223bbc44f099d) (w 0xf0416f47798ed6 0x122c1b5477b878e 0x1dfe0e681ee8efb 0x17a23c0c34706b5))) (q (q (w 0x1e162ed87838bd6 0x1e1e1e1829f06e9 0x12fc3c4c7730b85 0x23c0ef478b88e2) (w 0x1e3e24d875e8f1b 0x13643654791892a 0x139436c44db89b6 0x58a26dc4db0e7a)) (q (w 0xfa2122c2450496 0x17ac2bc479387ae 0x84c25545858b0a 0x1e5e2c2835c8f2b) (w 0x172e28285cb0919 0x162a3ccc5d50a75 0x14da3cdc5b30b92 0x106c255479d8ede)))) (q (q (q (w 0x1e862ef857a8f3f 0x13323d1c2a306f1 0x6c0f047a5895a 0x1ea62ea857c8f4f) (w 0x1604280853f03c1 0x1eb61e283768f57 0x1ebe1b484830999 0x176a3d8c4ad099d)) (q (w 0x105425547b38bd6 0x1ede0df81628f6b 0x6360c8818d03d9 0x7b20c8c27f06c5) (w 0x7340f047b98a86 0x1ef62f585c08f77 0x12543dfc48f0d49 0x145628085148f83))) (q (q (w 0x123c3e1c4990e39 0x1f1e2ef85c28f8b 0xb4429685990add 0x123c35147c982b2) (w 0x49c10047cb8936 0xc3418887ae824f 0x56427d852e861b 0x14be24483e08623)) (q (w 0xb323d7c44f09a5 0x14e2178c2cb05e2 0x1bdc00b47cd8bbe 0x166c29f46f78cca) (w 0x1eac1ae47cf8b02 0x169c2e4857e8f57 0x1f4e1f0835d0fa3 0x12b4219844f0f15))))) (q (q (q (q (w 0x78c245835e8fab 0x1f5e2cd858083c7 0x13223ecc1c702a9 0x17ac2d647db8862) (w 0xd723efc5a10fbb 0x14b40ac47e18916 0x1f8e1d083d48a5b 0x133c2f4c7bd0bd1)) (q (w 0x1f9618e84688f7b 0xb7a3f3c1290401 0xf5418d839d05ee 0x189400b431b87a6) (w 0x71c0a9461b8c36 0x1e642f046258832 0x1fa62ea85e08f33 0x7943f5c7990985))) (q (q (w 0x1fbe2ef85208fdb 0x122c0ef47f18a72 0x16262ea85888fe7 0x158a3fac3690bde) (w 0x17542a347f78baa 0x174c27945478bde 0x1fee001852b0ff3 0xb4400187f90ad5)) (q (w 0x1ff60e681dc8ff3 0x15823ffc5d30ad5 0x1ee2400c57b0bbe 0x12240f647b98a0a) (w 0x20160e681ec9007 0xf7227cc4fb09f1 0x166c2c644fb890e 0x4fa403c54b0b1b)))) (q (q (q (w 0x12b425f480981fe 0x203604d835a9017 0x1b12407c0ff07c5 0x95a408c6cd04de) (w 0x10cc35d4813844e 0x5e423b48158d6a 0x205e23b844b08fa 0x1442403c80703e1)) (q (w 0x15c15d45118a06 0x206e13783589033 0xd6a40ec7a90bc1 0x17842c084c30906) (w 0x14ec29f84ff0a02 0x13d427980028a03 0x13d611684c289e7 0x122c27f857d06b5))) (q (q (w 0x140426181df0bc2 0xd8440082b689ff 0x14ee3f7857a856f 0x15f60cf819704a5) (w 0x1a622c0c0570571 0x1a223f7c69104de 0x2441b0481f812e 0x149628185249043)) (q (w 0x1a822a6c5030a99 0x1a64345843309c6 0x209611d84ce9047 0x15023ddc0970f75) (w 0x160c3dd85038a06 0x9dc1388702904f 0x1fee3fd81589053 0x562280c50103bd)))))) (q (q (q (q (q (w 0x20741ad452b8a56 0x12041ee482b897e 0x15ae2b582d0905b 0x171a417c22f02c5) (w 0x177c28545c78b92 0x168c2b048318a72 0x15ec3f081e09067 0x13f62b084fd0a72)) (q (w 0x159229cc09703c1 0x20041ae45658b92 0x20d602b85fc8af7 0xa41bc7a10a15) (w 0x1d1a276c4ef09da 0x13be24887c101fe 0xdb441cc76b0a6d 0x20ee1a380ad0f76))) (q (q (w 0xdb2291c5c90a45 0x201c1b6483d8ef2 0x21062818538907f 0x210e36482090d61) (w 0x7c2422c83103c1 0x3fc0a04847839a 0x14142a181f09093 0x77c24284c28a0b)) (q (w 0x8b404d85008a87 0x212e21984be8a03 0x213621d822b0981 0x212a038c1a100e1) (w 0x8cc41741a18bca 0x13342f48472905f 0x1e763ce81de909f 0xd8a428c3c50799)))) (q (q (q (w 0xeac280485384d2 0x8b41d584fe8a03 0x215624483de89ff 0x15042d2885783c2) (w 0x179c2f085550baa 0x12241ab81e08a83 0x168425f83df07c6 0x10cc07f85db0a6e)) (q (w 0x155640e84c286af 0x8b404d83ab0f02 0x11f417a847890b3 0x1ef63de847285eb) (w 0x216e1b6848707d1 0x96412a81b9105d 0x2441d5878090bb 0xeac2aa835a90bf))) (q (q (w 0x113c2664555895a 0x218e1d5835a90c3 0xfd2432c5d50bdd 0x5dc12a486787f6) (w 0x200415e486984b2 0x1fa63f485a49003 0xde2435c3bf06e5 0x2442aa486d816e)) (q (w 0x1d942c2835a90df 0x21ce02b860690e3 0xd722dac59b0b69 0x1ecc2d648759022) (w 0x10cc1f584c10b5b 0x1e6c1b647b387ae 0x16d42b3487787de 0x11c02482008acf))))) (q (q (q (q (w 0x79e07c81e68b6b 0x1f2243cc31d08cd 0x171222cc45908b6 0x16c423985c58baa) (w 0x1eca43dc43307d6 0xdb23d9c4ad089e 0xd1c14887810b0a 0xf5c227887a90fb)) (q (w 0x21fe22783e890f7 0x26c11683ab03c5 0x2206227847283c7 0xed4441c33507a9) (w 0x221e40e84c4910b 0x9d421e888986be 0x16962ea85a49117 0x16c2446c7d107b9))) (q (q (w 0xee41e9486590ca 0x1a7c3bd861e911f 0x70c122477b8d1e 0x16ca448c25504b6) (w 0xcbc1e945b38b92 0x22561e283d29127 0x225e19783c307a5 0x78a44cc4330981)) (q (w 0x169a0f1c57f0a7a 0x100425545a78b92 0x158a44ec4e11137 0x65c12c45638b8a) (w 0x8cc41782450b8b 0x96c0e08244913f 0x1ac0d448a184aa 0x20bc44f82450372)))) (q (q (q (w 0x58a44fc8a10466 0x96c12182470386 0xa2c1fa48a384aa 0x58a453c10f114b) (w 0xdf41bb48a98486 0x79e04381e69157 0x11d2456c04107e9 0x1a2457c4bf0f12)) (q (w 0x13e400148b185fe 0x22be25688ae89f3 0x22ce113823b04a9 0x171612385c503f9) (w 0x130a45ac29107dd 0x68c0fe48b78756 0x22ee1eb83ea9173 0x22f6087823b03f5))) (q (q (w 0x17762ee87c708e5 0x1f1e14883d707d9 0x155604883470aa9 0x30e062800d0185) (w 0xd72062c24504b1 0x17542d848bf8566 0x8dc11881628b63 0x230604d88628bab)) (q (w 0x57e0ad815f0471 0x216211cc34710e1 0xe3c3da4871895a 0xb443ff85589187) (w 0x70c12d47ff84f6 0x9bc3a342338466 0x10c03848c58e1a 0x1c621784688087))))))) (q (q (q (q (q (q (w 0xab2232c42f08c9 0x99c15542ad84ce 0xa1613282848557 0xa1a144c2650511) (w 0xe0c3c3428784ca 0x4c607b813088d3 0x4ca09ac0f70269 0x10bc233413381ee)) (q (w 0x1126216844888cf 0x432216c42d0895 0x3d4085410d81ea 0x112e21787e48217) (w 0x21e2277c48f09dd 0x1384461442f885e 0x110e21284428f0f 0x47a220c4250881))) (q (q (w 0x3bc091411f81de 0x3be07781208247 0x9ea090c25d04f9 0x97c14d427b84ba) (w 0xa6e12f829c84fb 0x117213cc25d04f1 0x10a41ec429d884e 0x41e076810687b3)) (q (w 0x13fa18dc2650635 0xea4445445d8136 0xc361de830c89ff 0x1dd222cc42708b1) (w 0x13dc00140ed81da 0xe278800289ef 0x562278c52702b1 0x14c40ca41598a52)))) (q (q (q (w 0x149e2b482d0832b 0xb42294c56d05a1 0x15c416845318ade 0xbbe2b982ee85a3) (w 0xe6a189c5750625 0x164c1cd45698b22 0x15be2cb839a8adb 0xf621cdc5950735)) (q (w 0x167c1ec45718b3a 0x15ce2e6848c87b3 0x12322bac5d10919 0x17ac189448d8b9e) (w 0x15a62f585688627 0x15ca2b6c5df0ad9 0x17240ca45738bbe 0x143e2cd850e832b))) (q (q (w 0x15ba177c59b05dd 0x175c278456f8b36 0x149e2eb852689e3 0x562001c5d90005) (w 0x174c28d41598bb2 0x15662e985588a37 0x15c22aec5d30ab9 0x16f429445718ba6)) (q (w 0x156e2cc855a8a53 0x13da2bbc5990aed 0x166429844f78b32 0xb6616c80168a63) (w 0x5a132c265002d 0xb5400b426784ce 0xb7616e801685ab 0x5a2c8c673002d))))) (q (q (q (q (w 0x1b7400b45938dda 0x165e37080168b2b 0x5a2ccc6c3002d 0x1bcc00b459b8df6) (w 0x167e37280168b3b 0x5a2dec6ab002d 0x1ba400b45c98dde 0x173e34780168b9b)) (q (w 0xb7a00bc605002d 0x192416f4015802a 0x2e00582de8ba3 0x1742008c01105bd) (w 0x3cc1ec42df8cbe 0x3ce079857087b3 0x164a2b8c63b0b21 0x192c2ca45918cae))) (q (q (w 0x165632785968b27 0x166a2cbc6450b31 0x19842ce45998cd2 0x1676328859e8b37) (w 0x17222cfc6410b79 0x19542e645bd8cb2 0x173631f85ce8b93 0x215a00bc5fb002d)) (q (w 0x14bc0ee45cf81fe 0x73c3fd452f81fe 0x7940ef80fd03a2 0x1f342d1852e8ba3) (w 0x4400a86f68a5f 0x7722e9c7550016 0x178428185a510aa 0x3fc21984c10bce)))) (q (q (q (w 0x176609483f48baf 0x10940b682e90f91 0x13ca2efc3df07c2 0xdac1b7834f0526) (w 0x1a84227869a8bd7 0x14f42d383de8bf7 0x774322c4810c0b 0x192621980ff0bae)) (q (w 0x9540dc81c11151 0x91c12c465784b6 0x195c2ea81b90cb3 0x175c24286488cbf) (w 0x19262ab82788baf 0x19ce1a583490ff1 0x1f343d087e103bd 0x44c08c87fa8d1f))) (q (q (w 0x7040dc81628d57 0x1b7605284f28d87 0xf5c227811707d5 0x1b9608b88ba8dc3) (w 0x19943aa86c30c29 0x1bb60ea81ee8dd3 0x9240ff46ef814a 0x18dc10280bd0de7)) (q (w 0xe843ed46fb8d7a 0x1f961eb887e8eeb 0x2c00880150b2d 0x215e08a81f090ab) (w 0x188a36ec0a90db9 0x10cc1ee4879817a 0x222e256889890ff 0x130a454c42b097d)))))) (q (q (q (q (q (w 0x10cc40548c38962 0x61c0c484ce9017 0x98412e8358918f 0x149c2dc84429193) (w 0x13c429948cb884a 0x5b422141b38366 0x14ce1bf83768887 0xfb2454c4251151)) (q (w 0x61445d4037806e 0x9d433948cd8312 0x2326464835b06c2 0x9e201ac035006d) (w 0xf5c1ee403785c6 0x10ac21384cc919f 0x10fc0b484c091a3 0x20b641684c091a7))) (q (q (w 0x50246ac12d0405 0xdfc3d140218042 0x80c024837a86ff 0x1b4e36988548093) (w 0x1e242ac4b5099d 0x2092199c06d0666 0x541334825889a 0x14c42dd844091af)) (q (w 0x2c008859c8b77 0xde2394c729002a 0xae246cc2a5017e 0x45c0a048db84e6) (w 0x12fc3f483dc91bb 0x95a21ec43d05c6 0xc2c1f647e98396 0x237e08b83d70dca)))) (q (q (q (w 0xfb2470c23f0a59 0xa2c1ba48e38b5e 0x1ee63dc851e91cb 0x227c42e81a5105d) (w 0x6ec0b1485d9142 0xa2c1bd489f8386 0x217430948e78146 0xa9446b48e98ea2)) (q (w 0x442cd48d7853e 0xb2a475c751002a 0x4c2165c2f10512 0xbc61fa83f10346) (w 0xae166802b0589 0xb1a144c2890589 0xce416342cd807a 0x11ca140c05b0502))) (q (q (w 0x171c1ef88bb0272 0x6f403580788673 0x23b603685d2837b 0x7c213ec03904f9) (w 0x14ac27b86dd023a 0xc0c1f448ef8a5a 0x9c03c4307860e 0x138c25548f180f6)) (q (w 0x1ed61c687b491e7 0x1e403d802700d1 0x1a605181fa804f 0xf1c47ac32d07a5) (w 0x113c256878a91ef 0x113c256884e8f17 0x10cc25687bc909f 0x120424388888f7b))))) (q (q (q (q (w 0xd7c24184c49113 0x16a42d387d70bc6 0xfc456435f87ba 0x114414783e88b53) (w 0x13b42ab827a88a3 0x155e0d288b884f7 0x2e605980b90ae1 0x22b6218832508f5)) (q (w 0x4ca410c26f1041 0x2ac27c48b9808a 0x15ac16885eb014e 0xa3418683128bd7) (w 0xc363c1876b08aa 0xc4e25584930721 0x21fa47cc79b07d1 0x1e6c1f6487f87ae))) (q (q (w 0x21842f484708f37 0x9bc3e945e9889e 0x1f7442d48fb87ae 0x157c15d485b8ed6) (w 0x23f619f847e8abf 0xd7247fc865099d 0xeac4104901911a 0x241613783609207)) (q (w 0xf4a483c3d707bd 0xe641ad4909867e 0x2b41b64399872a 0x24360e681de9217) (w 0xf3a487c5650571 0x16cc1f6491189ca 0x102415649138a92 0x1f3c0ef49158836)))) (q (q (q (w 0x24661a183d0922f 0x1bc074491b89ba 0x1dac485491d878e 0xa260158288923f) (w 0x16aa490c33107a5 0x14dc0ef49238a06 0xe143d649258b96 0x249e11d82588f5b)) (q (w 0x1232494c1cd0ae5 0x12b41318261039a 0xdcc02383769257 0xd743eb892a925b) (w 0x1a3412e8261012e 0x1b7e24984950dbe 0x1aa436f848f0df1 0x1141c383788d53))) (q (q (w 0xf743b38470808b 0xae43b6890a8dbf 0x12442d482ca8ecf 0x1420382a70926) (w 0x1aa635486f4854f 0xe7a195c5770655 0x12b422e4577877e 0xbc402283f48edb)) (q (w 0xfa2022c4070546 0x4dc21045678ace 0xb3e19f82ce8843 0x7c20edc1db0ae5) (w 0x542ca492b8efa 0x24be38c80110016 0x1eda498c19d08cd 0x4ec15c47b7836a)))))))) (q (q (q (q (q (q (q (w 0x1f223e3c7c70522 0x47a499c23d047e 0x47e1f483ed031e 0x420c7c3b10aed) (w 0x7ba2bbc32d066a 0x1dac3b780ad0efa 0x1d4400588ea8efb 0x23ae21983de8ea3)) (q (w 0xf82093c0bf024d 0x201c1b5493584de 0x24de2a384ce900f 0x218249cc20f0c85) (w 0x217430c493b8772 0x139432d80eb0bf2 0x198c32989390c86 0xfcc18e82aa81d7))) (q (q (w 0x193424986628bf3 0x18f407885008c33 0x12aa075c61901d6 0x89c3ed40f1871e) (w 0xbfc0c084488c33 0x21e04388528c7b 0x3ae075848f0ccd 0x198a18bc31707a9)) (q (w 0xe241ea40eb81d6 0xc640384643867e 0x2252326c47908fe 0x219443046538686) (w 0x141628285368cb7 0xf62079c26301e5 0xb9421e426384c6 0x10f633088e887b3)))) (q (q (q (w 0xc3232fc4df0cbd 0x14030430d877a 0x1c050405f80be 0xc9c1864061813e) (w 0x1a1402e8614813f 0x286041837880bb 0x1fea186c8790d4d 0x61c10c807f006a)) (q (w 0x7c409f81e103ba 0x15342928503100a 0x198e0758117039a 0x198c09f816903b9) (w 0x45c0e685250a06 0x64c3dc813e8cc7 0x199e3728117119a 0x8c01a807f09ed))) (q (q (w 0x1dbc0f083e103e2 0x148428f87cd0b46 0xf5c0f486a9039a 0x8e075811701fe) (w 0x73428187a70cc5 0x15d201ac1e90d52 0x13dc13c84af0696 0xacc174846f0886)) (q (w 0xf841ef85df003e 0x4fc01980350b56 0x156c2dc80230282 0x7a4354852d09e2) (w 0xf5c08b83ed11be 0x109c07f81cd0cce 0x15d2011c0eb0dca 0x15d203fc4b706a2))))) (q (q (q (q (w 0x156425882790ce6 0x3ac174856b1196 0x13b41a4864884f3 0x9e425b807f0aea) (w 0xba4237816d0046 0x16ac1f083df0566 0x237c0f486a9006a 0xcc09f86e5084e)) (q (w 0xf5c08b83ed0282 0x1164079403581d6 0x5c40c982190a56 0x22a425f8763099a) (w 0x1dcc2b9856d0be6 0x2043b285870b1a 0x7a435481d5015e 0x238203fc0eb068e))) (q (q (w 0x12fc3b181710432 0x16343b985f31152 0x14aa040c0eb0b0e 0x176c46884bf02e2) (w 0x8fc2b985cb0bda 0x9e607581eb0432 0x22a416880d70add 0x13442f685f30ee6)) (q (w 0xa34148826304f2 0x13dc27c808106d2 0x7a435480b109e6 0x35c1cd427981d6) (w 0x16e422084550a62 0x5c410c823f09e2 0x22a425f8763099a 0x162404087730be6)))) (q (q (q (w 0x9e43b285870b1a 0xd1c0f486a900fe 0x3ac135827104de 0x13e413185ca80ff) (w 0xa4c14880af03d6 0x1e0c1b4836b0ec6 0x3ac0f486a90ed6 0x130c03f835a8103)) (q (w 0x9c404085db0af2 0xa7203fc34704de 0xc442df82630866 0x86411f8171091a) (w 0x130c146829103d6 0x1d8c26688d1097e 0x1e0c2f2836906d6 0xd642bc87d70ed6))) (q (q (w 0x1fe075834700fe 0xd62040c10503c1 0x35e1a3826f1002 0x7920f5c0eb04f5) (w 0x1f1c1f042638f9e 0x15fc3ee85650b4e 0xf5c1a3881b0af2 0x1dbc3b5892a84f3)) (q (w 0xd3c053836c84f7 0x22b2188c291053b 0x248c1f043518356 0xcfc1c9439b83c2) (w 0x21f2213c3cf07a2 0x86c0f64441815a 0x200c1f5421b8432 0x61e0c481870887)))))) (q (q (q (q (q (w 0xf5c0c4c29107d1 0x11be05680c888b3 0x1fe225bc0a706d5 0x1d941b480a7052e) (w 0xa441b644ed81d6 0x9b421a83dc8adb 0x7540f8456f890e 0x5400b4589815e)) (q (w 0x5e30880110016 0x173a18bc317079d 0x10dc3e445b98b46 0x3ac1f083df05d2) (w 0x16fe151886a85d3 0x133625983bb0999 0x3ac1dd83bd0f91 0xcf4198800a8bbf))) (q (q (w 0x174607585d08be7 0xa308c0eb0d55 0x3ac339400381d6 0x13e607584f88cc7) (w 0x13da279c0eb09e5 0x3ac29644f781d6 0x14ae075852a8a5b 0x562278c0eb09e1)) (q (w 0x3ac464415981d6 0x19ce07587c88ccf 0x1b720d9c0eb0365 0x3ac47746ab81d6) (w 0x17ae07585ea8dbb 0x1eb2075c0eb1265 0x9b41ee46e5817a 0x147407747a78ce6)))) (q (q (q (w 0x3fc33c47b989ee 0x442e447c98e46 0x1cde39b80150016 0x20123e7c4f905a1) (w 0x46c22d823f126e 0x1fe605b83768fb7 0x7343fdc0ff03c1 0x5fc0bc82569003)) (q (w 0xc16182847082f3 0x1f341d5809b0a85 0x9ac3e745438ee6 0xd8c01482c684d7) (w 0x2b40f740298506 0x169c0f14803839a 0xfda0f1c0ff101e 0x157414d43f78252))) (q (q (w 0x10cc1af48538ad6 0x20121afc22d0756 0x12b43bb4865822e 0x1ef243cc7830eef) (w 0x25c06447bd889e 0x22b628880c89153 0x19ca464c8e507dd 0x104407848cb8876)) (q (w 0x8f40b8802281e3 0x1f340e6886503ba 0xf7c28f87dd0ede 0xf5c07f85210b46) (w 0x7f445c81fe8a3f 0x9e6137827890cb 0x9ea45cc51f027d 0xe3c155427b815a))))) (q (q (q (q (w 0x5c41ef48cd870a 0x3fc45c417182de 0x74430848b9822e 0xe8c25f48df839e) (w 0x8ec03448e1895e 0x241c3ef802280d3 0x175c115822901fe 0x1db434f40238866)) (q (w 0x1c642478759092a 0x1dac2b6469f8926 0x47c27b851c8e33 0x1d6611685d6823f) (w 0x16c4483813907d5 0x169419c47df8b46 0x176c2f085e30fba 0x8ec3bb433987ae))) (q (q (w 0x23a614887e491cb 0x96a472c78311c9 0xce425f48ef844e 0x12fc40e881a9247) (w 0x1fd63fa88609257 0x17bc24385b10311 0xa4422788610fea 0xf5c07f88ea8feb)) (q (w 0x24ce137835c91d7 0x22ea49bc6ab0a55 0x73c0ee4939821e 0x25c137868e927b) (w 0xf141be83cc8d1f 0x25061de856a927f 0x21424a1c3bd05a1 0x45427948518706)))) (q (q (q (w 0xe5425f41158a56 0x2ac27c44af895e 0x14c2794945814e 0x12c411484c0928f) (w 0x9624a4c6730963 0x12b4430494b840e 0x253e3f382ac929b 0xe4a4a8c29309e5)) (q (w 0x254e1e883cf0682 0x1d524aac1590a31 0x2554077469f8d3e 0x252e124894a8eab) (w 0x25560f280fb0ba1 0xfaa4abc34308f5 0x218622788610902 0x256602680ab0191))) (q (q (w 0x251427c829906d9 0xda418587a492b7 0xd04164495d877a 0x50c0c281228593) (w 0xe40a041238282 0x257e055804d06da 0xc2400f82b30ffd 0x1d941cc836d0192)) (q (w 0xd1c1ad835d05ce 0xe961d2835a8567 0x1ffe201833f0589 0x9024b0c3350ea1) (w 0x22f43d749638226 0x3dc0b148bd90c2 0x7fc1008243048e 0x6c01049658d3e))))))) (q (q (q (q (q (q (w 0x259e28c81228043 0xc0e181830b08e1 0x3fc0e680fb01d9 0x12d410c84d081db) (w 0x6bc0d6852a8433 0xea41d1856a8617 0x24f6114893c92d3 0x7440e7861107d5)) (q (w 0x7f24b5c0fb0912 0x14415c496d81ee 0x2bc37640518526 0x58e34f8162815f) (w 0x91218dc69f0635 0x1a7c41742458d3e 0x205e34f88168ddb 0x228a417c69f1121))) (q (q (w 0x1a7c45048918d3e 0x31634f80c49143 0x2a2eac69f0ba9 0x1a7c32b400b8d3e) (w 0x1b0e34f86c28caf 0x52008c69f0021 0x1a7c42e40158d3e 0x227e34f889e90bb)) (q (w 0x197a451c69f11ad 0x1a7c3db465f8d3e 0x15de34f85768f6f 0x17322f9c69f0be5) (w 0x542cf469f8016 0x542cc48d78016 0xcb42bb800b12df 0x442de4577866a)))) (q (q (q (w 0x252a4b8c00b002a 0x8cc0624973838e 0x15b24bac4e7038e 0x4434f45858b0a) (w 0x8c43db469f802a 0x2c00a857092ef 0x95412187b692f3 0x1edc32c497b84b6)) (q (w 0x19664bd82310baa 0x25ba4bec03306d9 0x1a5a4b7c00b0022 0xf5c1f0497f812e) (w 0xf8e21983e287c3 0x25ba4bbc9771295 0x444bc4981867a 0x235e00888d692f3))) (q (q (w 0x3ba4c1c24302c5 0x162405789858316 0x137c4bb897a815f 0x25ee0df824492ef) (w 0x8dc11887b70189 0x260e12389828f6f 0xaca135c27104d5 0x133a4c3c35d04de)) (q (w 0xcbc1e8498988ae 0x137436c498b89ba 0x115c23944dd89ce 0x18e426e8972931b) (w 0x153c12044dd8eba 0x5bc083415982b2 0x5be17282b4820f 0x221a4b9c23d0a55))))) (q (q (q (q (w 0x221e46083ab045a 0x263e3d4881b0d21 0x17e620485f907e9 0x1e7a4c8c42f07e5) (w 0x6942174993871e 0x26561248636885f 0x105c129882508f1 0x130c3508227038e)) (q (w 0x179421888230866 0x15e43eb882b0f06 0x1a641d58863095a 0x94e34584910f82) (w 0x20aa3c4c7891131 0x20961d588238122 0x10cc41148638866 0xeac33289750eb6))) (q (q (w 0x12b431b86d70e76 0xcf42e94823868e 0x1e6c48549758662 0x265e1e385d28f37) (w 0x16161a385851035 0x1e3a4ccc0910471 0x1634159478f9046 0x15142a587a10a1e)) (q (w 0x27c146855e9047 0x1e3c24f87448abf 0x105c27084aa8f1f 0x21e643c85da9337) (w 0x2632236c46d0569 0x22b42c7498d918e 0x267e0b38472933b 0x114e229811b07d5)))) (q (q (q (w 0x1e3a465c4391195 0x5ec12d478f892a 0x1408649a1818a 0x94a0bac1750bf2) (w 0xd1c3c786a30122 0x5440ba815284a7 0x1e3e446835882eb 0x1e3c3eb84810341)) (q (w 0x1ea0d0c43306b2 0x1b5a0a4c14b0292 0x52e129820d0422 0x1a2a108c29910ed) (w 0x94c0a586a30426 0x94e137878e8297 0x214a1acc8710295 0x1d941b683bd0066))) (q (q (w 0xd1c28585870192 0x21de1ac875e8f1f 0x250a446c04f0191 0xd1c3c7876512b6) (w 0x250e0e685008f1f 0x1dac28787d70565 0x17e2159c5370a7e 0x23fc45d495b8252)) (q (w 0x268e08781f091ff 0x26961d483a30ce5 0x269e1ac84db0ebd 0x23e20d0c26f0341) (w 0x1fd414887610902 0x23e619d83d48ec3 0x23024d4c4ad110d 0x11fa4d5c53f0fae)))))) (q (q (q (q (q (w 0xe3c4844337866e 0x26b61ac86d89213 0x5d24d7c4090955 0x82c094895b0b52) (w 0x229c48541758812 0x5d22d4c76b03e2 0x11b448041758922 0x1d341eb829108b2)) (q (w 0x15fc3ee856502ea 0x2314386835d0af2 0x82c24889930e8e 0xd7a236c34706ca) (w 0x3dc0a648899112 0x1204443490181ea 0x26ce19780709363 0x155e23c847f0aae))) (q (q (w 0x4a42ec82c102a5 0x26d620984aa8583 0x1da2236c46d09b9 0x11b435f88031166) (w 0x75c2c1854d0a06 0x2312236c0970426 0x264c236835d0922 0x26b410989a7068e)) (q (w 0x52c04b835910ee 0x1f3a1acc3590e7a 0x11c2236c299052e 0x137c39d44dd8ac6) (w 0x3223e7c6d70ac7 0x2ac285858712fa 0x1f3e3e7835890ef 0x25f61d883b50ba5)))) (q (q (q (w 0xd6410389770c6d 0x18521acc6d70cca 0xee41b2835312a6 0x8ec40949778e76) (w 0x200c3b481c51027 0x160c2a685030c2a 0xd1c4bb83a106b6 0x3743b44977812e)) (q (w 0x1d9411c858f0a06 0xd6435e80ad12ee 0x52c04b87cf0e76 0x82c3f340dd8dae) (w 0x1d86227876086b3 0x9523e7c5af0f25 0x1edc4bbc25b12f6 0x25ee3ee80348f6f))) (q (q (w 0x7841cd853704ee 0x73407f83d70a3e 0x3b607e80ec934f 0x26b607f826f0f55) (w 0xfc4087828b107d 0x14944bd49b787e6 0x3fc1ef85ab0b42 0x1f4a4bdc1cd07ae)) (q (w 0x1eea4d6c9ad0912 0x151441187cd01fe 0x26e604b80ad1006 0x26b24cec99d0ec9) (w 0x9aa4d6c0ff04de 0x23dc310426b84ba 0x140c2d385ce9377 0x21924dec5830afe))))) (q (q (q (q (w 0x1a222bec1fd0afa 0x173a4dfc20f0412 0x132428185a30862 0xdac1d0858f0b0e) (w 0x25524e0c3470472 0x25c4ce82b3009a 0x163c28181e4933b 0x3fc4e08765044e)) (q (w 0x22ec0e786109387 0x26f43ee85cb086e 0x258a308c3d70af2 0x172c45d84d5039e) (w 0x22ee1eb87dd0f06 0x16840f286190b9d 0xd6c1d088bb0a6e 0xf5c3e982770c22))) (q (q (w 0x13b2308c44f01fe 0x121425985391072 0x13dc2a982750c22 0x3fc1eb87d304ee) (w 0x1ab2242c097068e 0x322259c6b3071e 0x175412b44f79062 0x1f743c188608a73)) (q (w 0x186606e86848c23 0x95a418c1cb0c29 0x85c4188861932a 0x22ee247813703ae) (w 0x168c1ad87750b9d 0x26f23bac7cd0f42 0xe84429835b086a 0xdb41e883bd0776)))) (q (q (q (w 0x80c05180e31382 0xd041128809021e 0x18dc39d86150dd2 0x1bd43a981ab049e) (w 0x1d6c09b82170e16 0x1dd443b85870a42 0x21841a381d7012e 0x22ec09b81d7042e)) (q (w 0x26441fa40e3891e 0x218624b8744844b 0x1852071c48f01c6 0x8ec4dc86bd0cae) (w 0x199437a875304aa 0x38e24780e310ef 0x376342848f01b9 0x109a071c48f01c6))) (q (q (w 0x1ea45dc3b90742 0xd041d883b511da 0xed6025861512a6 0x22b2071c0e30f95) (w 0xdb41dc858f076a 0xd1c1b28353133a 0x80a456c6f50ea6 0xa2c39d88ad0146)) (q (w 0x1a8c1ed83fd07ea 0x4b404886370306 0x1cec1dc83b4915b 0x1dac287836b0192) (w 0x80c29b853f0146 0x22b43a280ff03ca 0xd4c1288217025a 0x1d2c385834706ca))))))))) (q (q (q (q (q (q (q (q (w 0x4dc35185d5044e 0x8d40488637048a 0x962128c665046e 0x18dc12282510dd2) (w 0x38c3328231046e 0x158c2478619091e 0x270443040e3891e 0x1852128c6a3012e)) (q (w 0xf1c07483b580da 0x1d6c24288608dd3 0x18dc12482571062 0x1d4c12880ab014e) (w 0x21dc10b81e90dea 0x94624781370d46 0x12c14582c90c29 0x161c13480c906da))) (q (q (w 0x3fc3ba87d30a16 0xd1c20f874507ae 0x1a8c04b813707ce 0x1dd43e742c9892e) (w 0x113c164836710c2 0x92412b88310eb6 0x85c128873b0c6e 0x25c09b834710ee)) (q (w 0x186424d848f0d46 0x1c2c0718563091e 0x270c4ce4251891e 0x1f5c1d284ec8593) (w 0x9d429b853f0ed6 0x3fc3e981e504ee 0x2ac430834707ae 0x19942ea81830592)))) (q (q (q (w 0x1d4c37a82270d46 0x109a164c2350122 0xe961b28353098e 0xba40e884b51249) (w 0x1f343b585a70f1e 0x9dc13a85370a7a 0xf5c07f87d303ca 0x46410842e9868e)) (q (w 0xd1c17482b312aa 0x1ac30a4119889e 0x1d6c08c80a301d2 0xee41de83bb074a) (w 0x8dc31b82450592 0x19942ea81830e76 0x89c11a80910d46 0x38c12887530dea))) (q (q (w 0x158c24780dd091e 0x442c940e3891e 0x1da208cc0150016 0x41e28b87bb020e) (w 0x2182108c9290d39 0x1a8c04b8347135a 0x123c06e80e3091e 0x37624786d70936)) (q (w 0x38e20084030e15 0x65e0d1819708f1 0x8d6290858712bd 0x16fa128c0fb03b9) (w 0x138448442b38706 0x98613086628593 0x26820f5c25d03d5 0x81c32c40f581ea))))) (q (q (q (q (w 0xe9612f885285d3 0x232a160c40b0581 0x97c2364403884a 0x1fe256807e84bf) (w 0xd7a0c3c11b030d 0x4057435f8136 0x107e193855e815f 0x150a01ac0ff0069)) (q (w 0x137c3db4427845a 0x11be02b846e88db 0xd2242c28b0589 0xfb225ac7dd0a46) (w 0xf044cb425f84be 0xcd4196800a898f 0x145e07e81e089db 0x2b43cd8489107d))) (q (q (w 0x157e19883d08a87 0x1bf22b1c0150c35 0x1f342dc45bf8926 0x186610486ca8b73) (w 0x3a232cc0dd0f89 0x1762331c3c700da 0x1dd6204895b008e 0x58a0ccc19902c5)) (q (w 0xca4177417b82f6 0x77a177c43504da 0xc4b3478f839e 0x1ede05686208f37) (w 0x1f161dd834d06d5 0x1f3e11f81111009 0x792058c0b110ad 0x792043c52f010e)))) (q (q (q (w 0x26401a452f8fe2 0x1f3429185b30ff6 0x1fea04cc5450a92 0x16ac29285030042) (w 0x73407f897b120e 0x121c4894021822e 0xfd2429c83f03e2 0x122c42948579346)) (q (w 0x25644aa45438a86 0x2b42a14853811e 0x150a430c1170a87 0x1c2c2a1c1170522) (w 0x1e763ce880290ef 0x11ea422c84508dd 0xf1c1e948ad80e2 0x122c2b648cb865e))) (q (q (w 0x1e40be802691db 0x16061488580804f 0x1d820bcc1790891 0x1842224c7f50906) (w 0x113c2664611822e 0xa2c1b38856899b 0x1fd60ec89068ec3 0x236a0d4c06f0351)) (q (w 0xd3c25b485780aa 0xa44188811e869f 0x2ac14c885a823f 0x1dac3ee811e896f) (w 0xe6c24587d2823f 0x233a46dc0ff04de 0x1f4613789330fa2 0x134a484c37d06e5)))))) (q (q (q (q (q (w 0x7ec1bb823b0772 0x24a605e86629227 0x18cc05e838506ed 0x254e35c87270ea6) (w 0x1c9c4a983c50c65 0x1bce10486f28c67 0x1cd23f9c7f306b5 0x101c1f846338c66)) (q (w 0x23ce10488f292a7 0x18a088c1110229 0xe7c00a406385da 0xdc42da82aa822b) (w 0xfcc1fa820108be 0x44435581f085db 0x16d60e680890126 0x1aac2d3827307c5))) (q (q (w 0x16d43fd80c90a7a 0x175c11582290a56 0x73407f80570f9e 0x8fc08d88fe8b6b) (w 0x77c3cc84c491ff 0x256e116809b0756 0x20bc062822f113d 0x16344c3422f8466)) (q (w 0x8ce1a3850f0fae 0x20be04d89171181 0x34a48bc3b1079d 0x24b4156416182c2) (w 0x132424b817892bf 0x586009816092c7 0xbc16e80bf0091 0x19c24b82850216)))) (q (q (q (w 0xb5c069815d0446 0x23540b1402f82c2 0x8dc26440499306 0xdec1568049088a) (w 0xbc006808501a2 0xb5c16d834500be 0xab2017c49b00c2 0x340fa842307e6)) (q (w 0x119c0698257092e 0x56c0ae82370382 0x34402482ac80bf 0x258a024c2db001a) (w 0x124030c0d30442 0xb6c1b8805f1306 0x246c32f838505ae 0xe0c1e882e9005e))) (q (q (w 0x137c0c7891706fa 0x182024c3bf0762 0x1241bd80b703ee 0xb5c017865f1236) (w 0x245c1c1837d031e 0xba41df83b107a2 0x1b0c29c402f89be 0x10c101404980d6)) (q (w 0x92405e80e90092 0x63c01782db019e 0xe1433283bf09be 0xbe26f83bf122e) (w 0x10e34980dd0d29 0x1cb2024c6590e59 0x186017805f8412 0x1944030865f0c15))))) (q (q (q (q (w 0x193a017c659005e 0x126430440618932 0xa7c1b940678cbe 0x19c10487c281a3) (w 0xf0c47a406180c2 0x34e13788ce80cf 0x197a085c6050ff5 0x374328860b00be)) (q (w 0xe0c068405f80c2 0x123c30a40618786 0xf441e2863681a3 0x344017897509be) (w 0x24a2017c05f091e 0xbc4be86370492 0xbe02f848f01a2 0x34641a88730ce9))) (q (q (w 0x1ffa033c38300cd 0x1d444b882651146 0xe0c00880150016 0xc5400882ac82bb) (w 0x7061e1892082c3 0x5a0fac3bf122d 0x7d430d88950682 0x30200bc4df0706)) (q (w 0x1e8c1b981f7878a 0x7dc1bc42218706 0x5e16c801683ef 0x7d400b80670021) (w 0xb7a00bc4df0706 0xe0c0fa801700ce 0xe0c26f888509be 0x137c0fa80150016)))) (q (q (q (w 0x2dc13240178706 0x1f7c2f74223817e 0x2534227884f0bda 0x942132c43307ae) (w 0x99c1b942518456 0x1ac406e86ae850b 0xba624a817485af 0x23c116852f1091)) (q (w 0x100444e82ed021e 0x1b1c10487590e36 0x125438f869301fe 0x1c4402b82af091e) (w 0x11341a843718e26 0x11640a18819120e 0x1f7429185650b4e 0x1c6c0f285370a7a))) (q (q (w 0x3fc3ac808f045a 0x1a4a0a1c29100ae 0x1c543898143092a 0x17c38f84e506e2) (w 0x17e36383650e22 0x1b1c27281c51295 0x19dc38886290c12 0xe144cd405f80be)) (q (w 0xd460e6879c8287 0x24ca1b8c4170fb1 0xfd21d8c8db090e 0x116632882a301ee) (w 0x5ba24dc1c71201 0xa3c15a416f85ce 0xc54156428f860e 0x14e61d988828a5f))))))) (q (q (q (q (q (q (w 0x113c3bb806910b5 0x8f442a40698f06 0xec604b83b08c0b 0x9f61f5827d07d1) (w 0x73429b84b50a79 0x13941098992896b 0x197e41c890a8ca3 0x124c145883b0c9d)) (q (w 0x242cf845905e2 0x19a222cc013001e 0x1e762de8023091e 0x3fc104859f08b2) (w 0x19442b8820f0b9a 0x4c00780090caa 0x1164203879c88b3 0x83c10485cd0b3e))) (q (q (w 0x4c00780090ae2 0x25b222cc6550ca2 0x23ac2cf85a111ca 0x10cc32885710042) (w 0x101c2de848f0cd2 0xe3c27284590956 0x3c00480130caa 0x116424a863e88b3)) (q (w 0x12540f185cc88b3 0x164c249864f04de 0x123c334843308b2 0x3c00480130b22) (w 0x25c3e885bc83c7 0xd941a3814b0bf2 0x3c004859301ee 0xf5c1af40f78026)))) (q (q (q (w 0x125420485cd0b7a 0x3dc2ce83850956 0x9bc24786690866 0x195427284930c9e) (w 0x3c00484590b26 0x16440f1863b0026 0x3de00780090026 0x78e07f88270761)) (q (w 0xd7e07f822d0ff9 0x143c32e86470b69 0xd7c29b853f0ede 0x78c2ca84990cd2) (w 0x84c2b882090b3e 0x164c07b820f0b9a 0x4c004859108b2 0x124c2ca40f7801e))) (q (q (w 0x116610989b486bf 0xf3a07bc49101ed 0x1e2423942f385e6 0x16d6219844f095a) (w 0x2400980f70b2d 0xebc1e740f7801e 0x1bda323c3bf0bf3 0x24009800f01ee)) (q (w 0x193e1c2837281ef 0xfda158c2b107b9 0x1ebc26985bd089a 0x3221fbc0f704ce) (w 0xfec37b44d38122 0xfc40d1846687f7 0x193c211465587ea 0x88639b8221078a))))) (q (q (q (q (w 0xb7409681250c36 0xb6432a83fb05aa 0x4b623580f704ce 0x195409884090ded) (w 0x11ac07b826705b2 0x1344a3412d825a 0x5040e881cf0616 0x13607f87fb1012)) (q (w 0x165404b84950b99 0x14ec1d841318926 0x16620e7c0571092 0x14842dc8433091e) (w 0x4c424a85cd1092 0x1bdc203859300ae 0x43c09681290ae2 0xb6432a83fb0b22))) (q (q (w 0x4b623580f704ce 0x8240fd80bd0c35 0x8ec16a82dd0da6 0x1bdc07b82d9025a) (w 0x1bdc2048220825b 0xb5416e812d0c36 0xb64133865507f6 0x9f2096c46b01ee)) (q (w 0x16c449c41318aba 0x3042f7820903fa 0xde42cc8591129a 0x123c24883b9078a) (w 0x1b4c133864f070a 0x4b42de844f0476 0xb7416a82d90e6e 0x22a2096c6f701ee)))) (q (q (q (w 0x101c2de422180ae 0xec43c181190f5e 0xb6416e89bd06ae 0x10cc25680f705aa) (w 0x1e844814119812e 0xfdc32885ed0b26 0x16542c881190ae2 0xee425584910b9a)) (q (w 0xe1424a84930b32 0x1cdc017864f09ca 0xb6436982670412 0x4b407b82d505ba) (w 0x193c1c281f68233 0x46608c80f704ce 0xb5416e82d90e6e 0xbc2096c6f701ee))) (q (q (w 0xeac44441f7880e 0x1bda13ec43304de 0x124c37b43578922 0x11bc41b893287ef) (w 0xeac49543fb868e 0x125443885cc8847 0x4b439480dd0b32 0x3dc16e82d505b2)) (q (w 0x113c0c4412d86be 0x4b609686f68313 0x24b216ac3c31259 0x11543d242d9877e) (w 0x139c1a183d48a77 0x120c24082528b33 0x2240014253897e 0xd1c32f87688903)))))) (q (q (q (q (q (w 0x101c15082888b9b 0x1cde116882e8cbb 0x47e02a804f023d 0x21123c4c117108d) (w 0xc7c1b9479d839a 0x15c46e47af87e2 0x1f461d988f88f87 0x1f66047822d03c9)) (q (w 0x4823efc3090749 0xefc1bb480985c6 0x20be15187fe904f 0x59e0b4816703c9) (w 0x2a41cc447066d 0x197214fc8a3053e 0x254c32a82d30632 0x9ec453836e8cbb))) (q (q (w 0x1ef213dc0ad0ed6 0x13021b7c5b51166 0x964113823b10f2 0x10cc1b781ab04b6) (w 0xcec3bd41ab895a 0x1a7a1b7c3cf07aa 0x1ca34fc33d0662 0x121c49541a7834e)) (q (w 0x212c2f085a507ba 0x1ef61d582788ef7 0x105434d82790d21 0x101c4c742798802) (w 0x994425869b0bc2 0x19ac25682790d42 0x10c1a3814b0d4a 0x1a4a021c3650d26)))) (q (q (q (w 0x11544d2483b81ae 0x58e0d2816288ab 0xa12098c1310a55 0x2ee1bb80bb016a) (w 0xa162a685b10885 0xb54327852f07a5 0x187a221c3850786 0x194c2ff4845878a)) (q (w 0x208434946538c3e 0x212619283d2908f 0x1a7c1d083af1075 0x195234fc3d31222) (w 0x11ac151840700c2 0x84c4d7483b8d22 0x212c1d083ce909f 0x10cc13283390772))) (q (q (w 0x1efc256838509ca 0x21c6248869890ab 0x1a6c23585fb10aa 0x194c35048558cd6) (w 0x194a42ac21310aa 0x1a82329c38509ca 0x1a6c25386530356 0x1efc248869909ca)) (q (w 0x21cc42a84aa90e7 0xdba42ac4e5070a 0xa2c162828905ee 0x1e1c19f89bf10c2) (w 0xdbe33584e5071e 0x19ac1b787bd0d21 0xdbe34c86930f7e 0x1ef6249814b0d25))))) (q (q (q (q (w 0xe8448884a90355 0x99419c83b91096 0x139435085fb0866 0x1ef433587bf095a) (w 0x124434c88550d2a 0xeac13c45fb8d36 0x1ef433585fb06de 0x124c24886930d32)) (q (w 0x215434a87bf0d36 0xf4c1a085fe84f3 0x17ee1a185fe86df 0x11fc23e817f02c5) (w 0x2f44554163843e 0x1a6e14a82b888fb 0x6ee23b81bb00e1 0x1f742d282b10f25))) (q (q (w 0xac61eb85db0bc2 0x4423c9c0550579 0x6ec23f41d383a6 0x17d414285ee8377) (w 0x138c44d4285899e 0x1ef605e83768beb 0x11d242ac0bd0de5 0x2b44cc4861835e)) (q (w 0xe3c20384ab137e 0x1a8c34b827909ca 0x11dc22687a490e7 0x10c419286a10f06) (w 0x10c06b81a10af2 0x124434c881b1256 0x1a240ba866b00ae 0x12b4439869100fe)))) (q (q (q (w 0xd9413c84e50f7e 0xd1c351869706a6 0x10e35187bf0756 0x1a8c02184930d25) (w 0x1a8c32986968087 0x124c3d4884680ff 0x24441d0884b0bc2 0x1fc350883b108a)) (q (w 0x12b41c284910d32 0x1a8c34b82790f7e 0xd1c256842280ff 0x1fc34a84930d26) (w 0x1efc24886990866 0x101c25540d78d46 0x35c3484175871e 0x1a5c13c84e502ea))) (q (q (w 0x25443b340d78d46 0x9bc4b4808b012a 0x15c219892b07f6 0x1a743468871068e) (w 0x1a5402183bd095a 0x19ac4df87bf00fe 0x1a8c35080d70426 0x1a6434f85fe8117)) (q (w 0x1a4c1c584911092 0x10c1dc80570116 0x84c335807f0d2a 0x1a5c27286a101ae) (w 0xe3c1b7408b8d46 0x1a8c272808b0d22 0x1fc34a80430772 0xd9c269408b8d2e)))))))) (q (q (q (q (q (q (q (w 0x15fc28885650572 0x1a641a3881b0b06 0x1a443df83ab00ae 0x10c1dc82c90fde) (w 0x124c349807f0d2a 0x10e34b86a30116 0x71c12c85fb02c5 0x10c335821312ee)) (q (w 0x22c200861f0c7e 0x1a5c351827909ca 0x11bc41b87808087 0x1a8c248804280ff) (w 0x22e0b083748087 0x13ca06bc321034d 0x1a2a0d0c055009e 0x1ac01340438086))) (q (q (w 0xa2c1f440278372 0x8020d3c48706e6 0x139c4ab4201816e 0x86412042798396) (w 0x12b426887a50326 0x1f4210cc5310aa6 0x1dcc416432189ce 0x69423343678b46)) (q (w 0xb417c8286834b 0x10cc27d8932805b 0xa1e2d187a104de 0x66217cc0930901) (w 0x3220bbc21f02ee 0xb9c0f540d181a2 0xe6a0ccc35d06b6 0xeac36341eb890e)))) (q (q (q (w 0x108e096859a86df 0x19e207bc0f70cc1 0x1cda240c67701ba 0x1d7439584d1868e) (w 0x37439644d38e36 0xecc4bc44fb8e3a 0x26140f84531875e 0xd2c499455383de)) (q (w 0x2dc4a7886c8b37 0xab41bc45fb824e 0x1e922ffc1270fce 0xd7230fc7630326) (w 0xecc2e9426384c6 0x123c02445d3875e 0x18e0b980628093 0x11f20b9c49b01ed))) (q (q (w 0x75c0a5447d878a 0xdc610983708937 0x1eba31fc383105d 0x5dc0b146538552) (w 0xd60e6803482c7 0x5720bbc4e7045d 0x137c1e7415d85be 0x47e02b811e845f)) (q (w 0x1ca10cc8d10431 0x1ce03e80770336 0x1ae203bc30901d5 0x66e21584290422) (w 0x108a108c0970d49 0x8b43c6442b8016 0x7c00d839a8cc3 0x147c3fe8141096a))))) (q (q (q (q (w 0x3fc1eb81cd022e 0x200c03b836a8037 0x2b43b7876b1216 0xe8c08b87de80ef) (w 0x7c4485836b0752 0x1dbc3b5835b0162 0xd1c28585090f42 0x12d604b81cd015a)) (q (w 0x1c0c3eb89690ccd 0xa6c433853f0aba 0xa2c18487050f76 0xdac08781170276) (w 0x1dbc3b581f11216 0x25640e683470db6 0x1c3425a80c900a6 0x25c056870701ba))) (q (q (w 0x4ec41185888537 0x15e43dd87fb0332 0x324029829b0a6e 0x73404b84b512b2) (w 0x2b41a386db0e0e 0xdaa0ccc0dd0e1a 0xa6e056890b0fbe 0x25602980950191)) (q (w 0x1394325885d0c0d 0x19d40cc8691041e 0x666313870b0d8a 0xbce1e282f31129) (w 0xfba184c1610c9d 0xae20c9c18b0326 0x77a15dc2bb1012 0xdae0e681ef1166)))) (q (q (q (w 0x18e21f7c3c10bf1 0x15c15b44b5878a 0x245438688c50d0e 0xe841928315057e) (w 0x24b414583cf07a6 0x12441c284ab06e6 0x824249871f0422 0x122c1cd42b7892a)) (q (w 0x157604b83d711f6 0xc5c1ea83bf1301 0xd1c1d0872f079e 0x1a6a18bc93306c2) (w 0xa3c2b582610342 0x1ca147c3490696 0x21ac2f9896f00ca 0x110c2ff82ad017a))) (q (q (w 0x10d4147856d0e5e 0x1f742b285a701a6 0xc5c2bc857f0ed6 0x129437c875700b2) (w 0x1d341eb84a70946 0x1d7404b87470812 0x1c3424888c5082e 0x1f04249871f0836)) (q (w 0x1b62032c617000a 0x160c2a6850306d6 0x1ce04b8617062e 0x110c09385fb0231) (w 0x102420d84a3094a 0x2f620b875d094e 0x4661a387970ad9 0x46403280bd0e5d)))))) (q (q (q (q (q (w 0x129c25280730d7e 0x1d342ae8105012e 0x106c38688c50812 0x1d1c249871f0946) (w 0x18e2032c7c10922 0x2f605180738f5a 0x1bcc31c412780ca 0x2b435f86d9051f)) (q (w 0x28c09382ad8e5e 0x26c3e0406580ca 0xdca04dc4930e3e 0x136c3ca412792be) (w 0x46439783850db2 0x1244462870d00ca 0x1b6218bc4930e3e 0x1a1c18b836b8ca2))) (q (q (w 0x136c42743178136 0x110e1c283738db2 0x1dac13d87611215 0x7342c185790a9a) (w 0x1dd41a386bf1266 0xdac38684430e5e 0x1c7c24887470f82 0x24ca1b5c0650926)) (q (w 0xdac3a64443868e 0x26e343809b062e 0x16a42bc407380e6 0x84411984430a96) (w 0x1e4437c87570e1a 0xd1c03284910e8e 0x1f040e684930e3e 0xe3c1b940658e5e)))) (q (q (q (w 0x1d341ac86bf00ca 0x1a1c04d8073062e 0x28c05e82ac80cb 0xfec3a3406580ca) (w 0xbdc14440738122 0x113c142409b858a 0xbcc04540bd822e 0x209c31c83c5112a)) (q (w 0x13bc3e1408b8146 0x22c0f885490a46 0xe1424a86a5039a 0x136c15785430e5e) (w 0x22e032811707ce 0x152402985b30069 0x3fc28f81f10282 0x12443528747039a))) (q (q (w 0xd60328117092a 0x18e441385771129 0xd405180ad0e5e 0x136c045870d071e) (w 0x14dc1a3891e806b 0x1143dd828b0e5e 0x1f04277871f03ee 0x4dc1c78493054e)) (q (w 0xd43a681e900ca 0x22541f785f2806b 0x1cbc31c83c50176 0x1c7c04786170f3a) (w 0x1f043a381e301fe 0x1c3426d86690922 0x1ca045c065006a 0xe2c397871f0922))))) (q (q (q (q (w 0xd4386808b070a 0x1de4110403580ca 0x1602039c3470ada 0x2102045c3470af6) (w 0xec446d85830912 0x7de04b81e381fe 0x1d1c032870d0f82 0xa1604786a48423)) (q (w 0x844156c4930e3d 0xc6c16742118922 0x16e19f802b00b6 0x89c2be82490c71) (w 0x3fc09b87cd03ca 0xa3e051828e859f 0xa3c1a0888f0ec9 0x5d416785870c2e))) (q (q (w 0x1afc36c84db0412 0x1cbc108838f006a 0x1d1a032c2ad00ca 0x1963e080650922) (w 0x1b6426d84b5056d 0xa1403280350d7e 0xb0417640358f22 0xd43af40658252)) (q (w 0x32409d87ba8423 0x201c2c785110a06 0xd1c05680970eca 0x84439e413b839a) (w 0xa1607e84f88423 0x9aa147c2fd00f1 0xd841ad83490696 0x60417f842c855b)))) (q (q (q (w 0xb062938648856f 0x19cc2ad88e1006d 0x190a01bc2e30a5a 0x10ec43042cf89ce) (w 0x6060c088b085fb 0x223201fc03f0269 0x5a423941358152 0x28c1bd41698982)) (q (w 0xb7e16f829e85ff 0x10a18bc1cb0c15 0xd439e431b8dda 0xb6416a801086d7) (w 0x41d2829c85ab 0xdce1be86468003 0xc3c33989890b75 0x74a187c763099e))) (q (q (w 0x125402141d383aa 0x124c32c84d2874b 0x18d21d8c365039a 0x5d42e288650492) (w 0xe941d886bb0412 0xec6384865109ca 0x269c25582090d75 0xebc1e9871b057e)) (q (w 0x1a0c1c7886b077e 0x139424887430ca2 0x1d441798634857f 0x1394033838f057e) (w 0x82417842bf811e 0x101c15381750546 0xfee1c784e50ca2 0xf3c1ea83bf12c1))))))) (q (q (q (q (q (q (w 0xfec3a482bf00ce 0x13941c783b10e56 0xafe39c8709074a 0x18941b8819f02f5) (w 0x96c10f81630586 0x71c0b9879f04b2 0x5ce20a84e30426 0x5b43e7821b0365)) (q (w 0x22e404c801b084a 0x6e08b81cd0042 0x269a010c541097d 0x734268416d812e) (w 0x6ce17d81ba82f7 0x1f6210dc2131335 0x3fc39083471356 0x1cc41c387110cf6))) (q (q (w 0x23cc3da87870e7a 0x138c104848f0922 0x121210fc173082a 0x1dac46b836905ee) (w 0xd6c3db857911ee 0xf541d083470472 0xfec0d988d68587 0xcfc20a84e300ce)) (q (w 0xb0a0d9c2c9073a 0xf541d986af0122 0xb0c4dd88d68587 0xee41ce81b31086) (w 0xcfc164878707aa 0x105427186b30966 0x6ce1d282bf043e 0x18a2161c0970471)))) (q (q (q (w 0xee4161892f11ee 0xcfc1ea839d0742 0x2b4164838f09c6 0xb0c30442f78926) (w 0xecc17d847f0396 0xee420a80ad05ee 0xcfc1ea83a10592 0x11fa17bc38f09c6)) (q (w 0xf5420a82fb062e 0xc5e1c784e3067e 0xc5c39488f70c55 0xcfc1ea839d05ee) (w 0xbde164838f09c6 0x26c0dd82fb05bd 0x19c24883fb0926 0xb241ea839d05ee))) (q (q (w 0x1054271838f067e 0x6c02287328137 0x6ee33d84910e62 0x26417bc4910e61) (w 0x19ec0e6811703e2 0x197c3fd4099815a 0xbc404b83470516 0x124415387110e62)) (q (w 0x1c8404c87330926 0x19ec0e684150376 0xd1c39b873c8133 0xe34390871101ba) (w 0x73404d8099070e 0xafc0b9821f0366 0x1cdc3864099874a 0x1bf437f80dd068e))))) (q (q (q (q (w 0x26e0e6838b070a 0x15140b9c7cd0cc1 0x16fa0d9c11703e2 0x1c0404d821b0332) (w 0x6661d282bf0132 0x189c44a83430c0d 0x138c04d81990dfe 0x26438083a5057e)) (q (w 0x219412486268137 0x22440af821b0bea 0x824017864b03ae 0x3fc3ec419989c6) (w 0x26cc23c41bb8cea 0x71c20b82e908fe 0x160c21885030376 0x1bfc1a388c1110e))) (q (q (w 0x1bf42568199070a 0x124c386870302be 0x82401784911122 0x192c380809b0d5a) (w 0x75c15f84e30132 0x5cc2854099874a 0x46c0c381948137 0x5ce11f818d08b6)) (q (w 0x1d6a0c3c3b30321 0x814021418d8132 0x65604780428323 0x20e20ccc5030fb1) (w 0xe741ea41bb8386 0x103c47e41c387a6 0x88c13382c4840b 0xa7a05fc0bf016e)))) (q (q (q (w 0xe0c05b886d104e 0x227c22388ac8437 0xb4c1218983048e 0x6ec05f8964843f) (w 0xcfc27382070832 0xe240c340bf8706 0x6ee3b68042830f 0x1a9a111c4e308cd)) (q (w 0x13943594243841e 0x13641c281f4848f 0x99e4d4867683eb 0x1c8214fc31d1199) (w 0x10bc1f942bf81ba 0x82c20481fd0bb2 0x17c37e42c58252 0x94e40e825280bf))) (q (q (w 0xf7217dc2c50d65 0x110c2bf85a71362 0x52c108881f0866 0xb5c13783470936) (w 0xe1425986af0d62 0x124435a82fb0716 0x213a17dc2c50d76 0x1a9c17d82c5048e)) (q (w 0x6642d54247858a 0x1ad43ac80428333 0x1aec123866d0486 0x123c35f42438922) (w 0x7dc1d242438486 0x5d2162c66d0d6a 0x1ab4359817589ca 0x124412386a7058a)))))) (q (q (q (q (q (w 0x124c35742438486 0x8240ba42438486 0xeac129882082eb 0x179c44542538866) (w 0x150432284c4858b 0x10cc07f83ab0fb2 0x8b433786cd0d8e 0xc5e3b6871285f7)) (q (w 0x9f433a431d8eb2 0x5d418e867d0cee 0x124c0ca82fb045a 0x91c24884950086) (w 0x7dc37f427d8486 0x1204391870f05f7 0x1b340fb86c4863b 0xe7633783718d8e))) (q (q (w 0x9f41d8c48f0069 0x10c0fb870884fb 0x1b521eec6830e86 0x5d638d83dd02ea) (w 0x21e07f87cd010d 0x9f424a849302e9 0x5d612182470922 0xa8c32e427d8e72)) (q (w 0x20aa1eec407070e 0x4279440f868e 0x1c844ac895d12d2 0xf8c13b835507ba) (w 0xd4c39a86e707ce 0x161c28581f70e02 0xea447085b90bda 0x10cc07f85411016)))) (q (q (q (w 0x262422a40018e62 0x43c0fe823b099e 0x42d58503009a 0x12c411584ad1016) (w 0x150429085ed0bae 0x1b9c219897f0b72 0x125402180ff0e6a 0x1cf2000c67b0e62)) (q (w 0x1c42000c001091e 0x9f412180010926 0x186412381750922 0x1c42000c24302ea) (w 0x264249804d83ee 0x1cc4000846b0d96 0x71c03241758922 0x19ec10586cb0bea))) (q (q (w 0x1acc000840102ea 0x5d627186ca80cb 0x205a032c0650749 0x90e46682d3065e) (w 0x6ec02fc05f0e1d 0x22743c38385048f 0x424a84930922 0xbee17d872284fb)) (q (w 0x90e270829f0485 0x10a14fc1f70c4d 0x1244249849506e2 0x16c104860286ab) (w 0x9f41048355071e 0x16e000840109c2 0x11ac10a81f70131 0x12ac13ec043026e))))) (q (q (q (q (w 0x1abc24a82f10486 0x124c248805b0d6a 0x14000840109c2 0x161d884b9026e) (w 0x124c33b84950375 0x1424780350416 0x11fc0e5866e80b7 0x3441a182670862)) (q (w 0x110c1a385830a22 0x19f433a8679012e 0x1e1c1c282e900be 0x1254021805b113a) (w 0x100427084930922 0x1424780350146 0x117402140058002 0x12b400286af092a))) (q (q (w 0x16249848f006a 0x90a02dc3cb0229 0xcec02d40d1808e 0x83c13e866c80b7) (w 0x6ee35381158426 0xee423f80e100b5 0xb0c21882590b3e 0x221c0e3812b08be)) (q (w 0x19b41f883f50756 0x10c44e81f701a2 0x1a9c04c8495022a 0x30c1a38035095a) (w 0x28c23586b105ae 0x138424986af000a 0x1ad403280010802 0x6ec255405b8922)))) (q (q (q (w 0x124c357805b070a 0x194000840109c2 0xaaa02dc4910d6a 0xb0a061c0470592) (w 0x28c2ce85950fc6 0x70c1e441158772 0xcfc06181150166 0x138424a80430556)) (q (w 0x7dc2c940c3808e 0xa8c2c885710b2a 0x11c22f80c3016e 0x124425483f507e6) (w 0x125402180050926 0x7e410580010802 0x10c32c831c8187 0x18740e7862e822b))) (q (q (w 0x17c235839d0132 0x73c2c8412b8f0e 0x4ac05980b90b26 0x4bc1c2878700be) (w 0xe143ba83f5021e 0x123c44e878701a2 0x16c24a80430186 0x10042498491000a)) (q (w 0xe72002c0650002 0xbb4087812b0de6 0x1444e838506b2 0x125402187870926) (w 0x1244000840100ca 0x454123803480b7 0x124c24a805b0416 0x2502059c0650922)))))))))) (q (q (w 0xda414e84f30746 0x1f5c145895906b6 0x14fc3ff876b0a1e 0x79413482770a6e) (w 0x25c25684ff04c6 0x1b4411680ff068e 0x1b1c421866f0d82 0x123c01a84930086)) (q (w 0x12443668001071e 0x82403284950166 0x1872059c05b0416 0xe7205cc62f053e) (w 0x124405983850f46 0x12540218493000a 0x16c105820900ca 0xb))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,136905305677878),(1,1769950938648330244),(2,136904701304886),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,76472860093845647872565441),(13,4132534598801587347497),(16,309521886043794948979329105940),(17,37783101291044110716018729),(19,62871669760841434258464913),(20,66498890031625530464845957),(21,8560262142083443769477),(22,116561655931021),(23,139103321989303),(26,138555177050236),(27,34712057830203448895141745416022092771068114993156),(31,1035927981531652233),(33,1474612),(34,9187518998432269648040),(36,2072790),(38,8265096163673118253097),(40,12101455965657785245703),(46,136352931848232),(47,75264044950195159594098772),(48,123709488226505),(49,147341873094660),(50,136904701640758),(51,1153045214095073481),(52,8377090783557078034445216713990214),(56,131407076245678),(57,31133049971391630768676886),(59,68623545440669773249277383509623087148),(63,27808503967451400672452628),(64,11363649242107861958661),(67,1032508491654038715962998825001),(69,31133049971391631775309844),(74,1261054627659563013),(76,136902150586440),(77,154489772744754),(79,1860048774350102601),(80,972895730300788883),(87,93702598165064096694992915),(88,11437373169107428777991),(92,8412616109906610266165),(93,8191327264454925869188),(94,4501514517372033490985),(95,40047557447557594054501756750290763908),(98,77378373727307819071586463),(105,13134568225872584286281),(107,131402243891334),(110,16979255381),(113,132506789404744),(117,262470492037476332793527459884),(118,51509734935509093791522631834990166022),(119,10847144907794660253702),(120,9445854487955688202424),(121,218259904036963),(122,9445602261634255200415),(123,1966243),(131,960734561463297070718536450052),(133,267425577478387965482737369108),(134,1026919682631049348),(136,2150098843603716459575852614696964),(140,31133049971391631775154196),(143,1022569605905532875519182684169),(144,11953940565911115702276),(145,732949363068065805943653335046),(147,8486502191785355886792),(150,80273342496881),(152,487302628465916385529830490323858858819628),(153,1035923583082487942),(154,1261048031529304071),(157,3468379745757912539177),(161,9187564039927041032361),(164,8597119588787312271502),(165,92914571714612),(172,3910993502292410744876),(174,557138912068617926376648736870),(175,138551150149807),(176,8486484173537817460935),(177,77380144830929270763659426),(179,1387137825576951828),(180,940945655644529074519124312109),(182,3800484189479467655209),(183,1477231810236194886),(184,1603336999258267693),(185,128461577598983638876569647),(186,141303956250848),(187,72846082535910472374567071),(188,77380107959970117470134462),(189,562997787881824309),(192,15905955972),(195,1013427027905683604),(196,13208377720165358035017),(198,131954348261448),(199,1139534415481462938),(200,106115288719412),(201,1612345296145604655),(202,1474581),(203,9445818463007429484711),(204,196271214600228),(205,1878101112252096594),(208,1787969188669833225),(210,131957436039359),(211,108207052182773762571952211),(212,71938724074897649618436255),(213,77378373727279777565171813),(217,37782732139963465796493334),(221,75264524434920187529699382),(222,8892267488468435869836),(224,9445746394417134690449),(225,1153045214363582672),(233,262463237633895815541051154436),(237,126035018141776923609833493),(241,3726625148993387438100),(243,846777897162416149),(245,30528439411059537521967124),(250,1139547610023682263),(251,454910296507981865),(256,968375087236694163),(258,77380144848955216427032752),(264,2064508),(268,7748189982017836973216184903639094),(269,68010010372119423368839315),(271,5192893615154672578542877728497826),(272,10330559527381406916630),(273,9482747981599390310574),(274,1080991469421314214),(279,9335065933273747882177),(281,1062184593451192378466970550292),(282,15348082927576656674823),(284,3468402264857574031380),(290,869299742987010207),(296,11363757328498919055401),(297,563012082606973001),(303,59485103001838242485684987619474292740),(304,32039670540121858879045636),(306,4612194981816908365865),(309,262470492295739760873408970758),(316,8892402629996791210129),(317,15238055566997541543991),(320,7969916788280344584325),(322,123615100264526885496700934),(323,126035128889805807785943060),(324,574473094970082798742581878982),(327,8154397742013869072526),(333,56826647007790112698964401252653785094),(339,1121523315305422983),(341,963883583378350214),(342,841831266642862133021270769670),(344,115154243088435036375621705),(345,1040455223679312073),(347,138554371768461),(349,812186592452325402544458235908),(351,139103255052373),(352,2150158272584468679683760567369732),(354,1945623766084919356),(357,574473094970082794893887996036),(358,65289669010057028514799751),(359,8892344074404737130689),(360,15053020595190753755202),(362,1013428677844238471),(363,1139528367697477686),(364,1013430327178879111),(366,986377388634980484),(367,8043748803320638677191),(375,129661463572743782413180940),(376,8560329690579020873862),(377,9445746394417134674079),(378,9445818464106941358256),(379,16711942244),(380,1769950940997263366),(381,68916667825264620825124905),(382,13577366650331427348521),(383,122060220710935),(385,1657386792527716423),(386,13577312605488510918735),(387,1612345298024800335),(388,5050889511737605900083867579678920),(389,14610330271413866733609),(390,118210386124854),(391,4259612494375747470105333765986047986839797804),(392,1540287703248609299),(393,77380439978843247753101496),(395,1026937271662444597),(397,869298643609600052),(400,8892344072205713907905),(405,1824019427172663372),(409,8892262985418564313228),(411,77380144848956864352297136),(412,115154353777909426801123369),(423,188022797295635),(424,3210012724991399206932),(427,125903880372356),(431,1121476580557750356),(435,15385147566807593812028),(437,16913473660),(439,116561118470237),(440,8412670170696606195753),(441,1153045214363574485),(447,1040449725718405270),(460,1531276106215890964),(461,30528992813381748808515604),(466,2039860),(472,16711950460),(474,136353334681743),(492,4612235513113841639501),(496,1603338098971279396),(497,13134644792563807584292),(503,9445746396066469290143),(507,117107787350148),(509,9187519003930767466689),(513,309519165997544756919495245870),(519,37783433354950489970221076),(527,508954591950872584),(528,9150634525732254580777),(529,131951194325124),(531,229256563695669),(533,8855419053362740609158),(534,1135037413527748780),(542,77380107761787543066239088),(544,31133234447846165530992660),(548,508963389050642505),(549,131407076188334),(552,13208377720165357969481),(553,13208377720165357772847),(556,9445854487955084157097),(562,131957436235950),(564,1013428127551529110),(566,76472859994754359093379231),(567,10330568534580795875348),(574,1013428127954034847),(576,1139528367697362984),(582,1927607717301207090),(599,1711436585126060123),(600,1711436585125765173),(603,1860047126156468231),(611,1117016417612955807),(614,1720437186975457367),(616,562997787881807922),(617,76171182036763894597722162),(622,1481746407194722384),(630,1013429776953188485),(632,1751958533056086060),(633,1787965337157812228),(634,1711436586065559605),(635,169876023050248),(636,1842008532686258180),(637,139104865665236),(638,12138340443856163864596),(640,68725181423666),(641,3547445),(642,1391642524783001622),(647,3514649),(648,3547417),(650,3514653),(651,11363433067675876753413),(653,3252519),(657,3481897),(658,3547433),(660,14794766178158820032578),(661,1783483730447679532),(663,1035942826683719814),(664,8302030245798761267240),(665,999917329072070806),(668,9445746394417000456393),(669,1720443784716337231),(673,463918595274367017),(675,3137847),(678,3547447),(681,767611684168060962188527058950),(682,68725315903548),(683,5192893616968946864287941949579440),(684,3252549),(687,9445746397716005118097),(689,8043708269821393158276),(690,3481929),(691,1481744757457436742),(692,124826092304153396034289690),(693,14610298737421724516418),(694,12618036865013211799574),(695,13134590742770001485897),(697,1878068121400131634),(698,1945622115810689074),(706,31133566511758590756855830),(710,3514711),(712,1026900988382969956),(714,954843394345042004),(715,105562915258500),(716,8892344074404938391697),(717,12544240880419002810387),(718,963850593599782998),(719,819735405523927094),(721,3416421),(722,3449189),(723,3481957),(726,3121511),(728,3449191),(729,3481959),(730,4612194981816908087344),(734,1035908187637710950),(739,3481969),(740,123155101302916),(741,1860053722890649650),(742,3210116313280722427957),(743,107605761626495690282967060),(744,51177427936563469212387987541813526534),(745,1117016417478811854),(746,1139516821281816738),(747,4612194980714644938793),(750,1715933587817988144),(751,262472003526792244406432153644),(756,4501514520123564343376),(757,56826646987983072070380302455825514500),(770,210014103363639),(776,15237519568273140015145),(781,86871217586308),(783,210015110283311),(793,7181353014),(798,131957302001805),(799,8892371098751414640836),(802,1391679912071176228),(806,77380144848956866029813934),(807,1121520017173307590),(809,1044962121640239311),(810,1080991469421576390),(811,77378373745326616365777041),(812,2072663),(813,1616859344019447902),(816,169333179719730),(817,8301967182756440096913),(825,262470492037476332793191841836),(839,15385039467770274086965),(852,1491011),(853,1787965339640979460),(865,869296994543485073),(873,119860593524928),(878,421967749342159459622661963987299036446724),(879,34156213174253781957345348),(880,13208377720165559099433),(882,1121520016703283359),(884,9150598484288301424790),(887,170428463505427),(889,1121502422369558678),(891,136349240836228),(893,1117010918041362486),(908,15237474523479968129046),(923,562996688168853554),(938,262474118076930293647676858374),(940,563012082606710825),(945,210015110283326),(946,1540282755446382614),(948,1387155418501275701),(949,3383639),(950,8389304373),(951,3383607),(952,2547993),(953,3416445),(955,1720443784716410942),(957,2535603291982183791527822849810500),(958,1860038328989499447),(959,1396149973036736534),(960,1531274456680013844),(961,3383679),(962,3137917),(963,1121528813467541688),(964,11437445226701668032534),(965,4612194984565821636688),(967,1387141674538803220),(968,1482876),(969,1477224663142137861),(972,3121461),(973,49183504813245866964854251157456994308),(974,26296830048980065459666964),(976,3416405),(979,3969679664935280474793129573946818688950059052),(980,3449173),(981,25692699239112873404039188),(982,1121520016703086742),(984,210015110414398),(985,4612194981816908087334),(987,100066162040855),(988,252559716987521837668862312452),(989,1387155418165714980),(990,999917878961954975),(993,10920936402533539455012),(994,188022595969046),(995,7261914757906635710466344683380773),(996,8412679160296561352741),(997,2072628),(998,3416373),(999,1396146124611772457),(1000,9445818456959042101453),(1001,30528992889958886600376340),(1002,4612194981816908349520),(1003,3514709),(1004,169333179719716),(1005,549495783079452719),(1006,3383655),(1008,1531270607113969684),(1010,1612350795918647366),(1012,9445818439365111021713),(1013,1391681012522254396),(1014,37783433282875301464145940),(1016,2531625),(1017,102770058275970783923052564),(1018,107598382906348208862437427),(1019,3449161),(1020,999917878961954963),(1021,11363649242107862130708),(1024,11363649243207575085076),(1025,1396163717401862197),(1026,1396149973036736550),(1027,28412966863738020437475350),(1029,1711436585461653596),(1030,1531274456545771573),(1031,13134568224770857803817),(1032,1026930679088848965),(1033,1153027619290603581),(1034,8855464076159572877366),(1035,633901471333153050184327495884),(1036,1477224663142154281),(1040,1531279404817883209),(1042,563017030879060050),(1043,1013430327178879126),(1044,1026930671908069381),(1045,37783433354950489835978772),(1048,136355616661681),(1049,2924873),(1050,92368641007625),(1054,1265559329550417942),(1055,26297162157928486757777430),(1057,1121513967375269942),(1062,14020088513050473570349),(1063,9445854489054595784873),(1064,8302025743298780012703),(1065,6247675436386458554056759809785897),(1066,1121514517668749471),(1067,1477236208014245893),(1068,563017029469773877),(1069,15237506057473788264470),(1071,186925366042709),(1073,4612235519711112765522),(1076,1153027620231119021),(1077,1013430327178879174),(1079,68725181661244),(1082,102767107283366575700852756),(1083,9150485837116099452969),(1085,4612194981816907989030),(1086,31133234447846165530722324),(1087,13134644792563942072388),(1088,1657386792527913008),(1090,9445872500154570481865),(1091,4612235516961259929653),(1093,1711436585461653564),(1097,9445818456959444779215),(1098,9445746394417134698655),(1099,9445818456959042117839),(1100,14020088513050473963580),(1104,77378373745326614956466321),(1106,127558852329543),(1109,1013431976379195542),(1111,4612194984565083340848),(1114,13208364209365737611302),(1115,1711436586065502268),(1117,633900262407274878863317655645),(1118,945894395664112099661947134046),(1119,102761830983071316857487369),(1121,1711436584052031547),(1123,210014908588079),(1124,886432171481282684980134993958),(1125,9445818456959042052255),(1127,1603340847884836932),(1128,25636462686),(1129,14020088513049668231213),(1132,972895730502393991),(1135,2150190453584401461496005454520324),(1137,1873554076412198950),(1139,122060219670551),(1140,13208377720165559361609),(1141,107599010140683813456879657),(1142,12618036865012607639574),(1143,1153027619828400189),(1144,936845489248256133),(1145,9187564043775398912183),(1147,9445746394416597770399),(1150,77380144848956865694474416),(1151,4501501006575768625199),(1154,12544240884268099248148),(1155,1603340847884836900),(1156,1013431976379195590),(1158,1387141674270367764),(1159,1914069978505052168),(1161,945851479941218434641363648622),(1164,9445818456959444811921),(1166,8301967182757513912470),(1169,2535603291982257610035363467460649),(1170,36875853429412795251048468),(1171,1153027619828400191),(1175,981901280825409620),(1176,131957436039345),(1178,13134536697925339783204),(1179,262463237744594295481530769412),(1181,1720497661390233703),(1182,1387177408666705956),(1183,8302025743299115614367),(1185,68725181440053),(1186,1842020080779714564),(1188,517249969098023311461261407400700556984364),(1190,1720443784716410974),(1193,1121527164602753222),(1194,6247244621162532862840330308976646),(1196,1261055727171174407),(1197,4612235516961259692082),(1198,14094852772111974023247),(1202,869295895434592406),(1205,59485184138905807599756631675259625476),(1209,14610298722576773791788),(1212,981897982156013608),(1214,1139547060267884750),(1215,123157382602773),(1217,869299743725289634),(1221,9335137992517187502287),(1222,14094969864054763257903),(1229,9187564039927108141225),(1231,13577312605488510509093),(1234,2535563671855448907461402672087084),(1236,563009332754137141),(1243,589329584920166279649178304534),(1246,12581165902558564524052)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695797,get4 s2695797 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695797 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ac15780990d4d 0x1aba02dc001000a 0x435a84930376 0x1802059c0050922) (w 0x96412d81630686 0x2cc35381c70c82 0x1ad402181f70cda 0x1abc02d86ad0922)) (q (w 0x10042708493000a 0x624a80650002 0x1da002c4e5109d 0x142407d83a90746) (w 0x1aa4110879d00fe 0x374108834703d2 0x1202dc097015a 0xcc14d4065870a))) (q (q (w 0x1de42689488067 0x1c4203fc5030589 0x74c0f940b3857e 0x30e0f486a903de) (w 0x346219826f06cd 0x1b2208ac1710f4d 0x10cc3bd412b89a2 0x1c4a097c4ad04de)) (q (w 0x820b1c6770eb2 0x19da0b8c0ff0866 0xaa0ddc67504de 0x2b4315402b89da) (w 0x54008842a839f 0xc9c18182b483a7 0x79a0f7c5c30ac2 0x34414383e3044e)))) (q (q (q (w 0x1b22068c26f0b46 0x1c820f3c6cb070a 0x7dc33d41f3871e 0x7ae0f587aa83f3) (w 0x90e2a5850f0191 0x3243eb859b0341 0x1a3c3b4850b0a7e 0x91e04b81e90d52)) (q (w 0x1aac0f887710441 0x7a4354852b0222 0x7e43804111839a 0xa9c17841f98e62) (w 0x40f48223109e 0x254c20383f50346 0xa2418c86cb0347 0x101c248849312a6))) (q (q (w 0x62c01887548447 0x140c3bf80c90ff6 0x8a42c7854d0a22 0x17341b6883f0456) (w 0x1c440568097068e 0x73439087350e62 0x123c131c21104b7 0xe94248828b0546)) (q (w 0x98a133c3e70002 0x124c111828b0546 0x123c00083a507ce 0x123c1b542238922) (w 0x68c249826684c7 0x68e11182d30d96 0xe940e6812b0d8d 0x123c0d180350002))))) (q (q (q (q (w 0x50c32a412b8926 0x1141fa8653028a 0xacc01584930596 0x7a409582a30922) (w 0x1160d184070002 0xe841ea83410c15 0x1f2404b84330042 0x95a095c70f0e46)) (q (w 0x26dc1138931034a 0x2b40e683470b9a 0x51619a81d28287 0x12b4095814302c5) (w 0xfec2478035074a 0x26423584930922 0xbc4150828b055e 0x1400081e9054e))) (q (q (w 0x101c0d1804509ca 0x19dc2e68678800b 0xd6c173829a808b 0x2c41cc87350f56) (w 0x25c0e6813b068e 0x1f5c29b876b0ede 0xf9c39087bb0a7e 0x141c3838f0002)) (q (w 0x2c61d280ff055e 0x4ae40782e308e9 0xe341c780b10e21 0x22941b640b1800a) (w 0x4056810f080e 0x40c11487548277 0x146417c81e1121a 0x140c40185530316)))) (q (q (q (w 0xf9c09d858f0a9a 0x8440e681e90d52 0x2b405883a5091e 0xf9c12d40b18002) (w 0x8441c3838d071e 0xf6c1d2848f000a 0x66c2c341438002 0x50c01c813b0162)) (q (w 0xe940eb800103d2 0x141c381f28163 0x3241d480328277 0x25c1ad83990336) (w 0x1e8405681d703d2 0x152c287858d0e22 0x2c40f888070a8a 0xf9c09d80ad0286))) (q (q (w 0xe3c00083a5039a 0x123c0028211071a 0xd1c3884033855e 0xe341c780330276) (w 0xe3c17b4033800a 0x1b12002c033000a 0x70449740338132 0xe1441384e505e6)) (q (w 0x1c4438786290c12 0x1eb405c40b18d8e 0x3bc09b82fb03f2 0x32c0ab821d100a) (w 0x144c28c806301be 0x20a435580030a0e 0x120c1a4895b0922 0x2c41d5873706c2)))))) (q (q (q (q (q (w 0x32405180a50152 0x140f486a907ce 0x14dc3b7822d011e 0x14fc3eb85150a1e) (w 0x734247836b0cc2 0x262031c001074a 0x1ee402b87030866 0x1dfc40880310316)) (q (w 0x256c24880c703e2 0xd84241834b003e 0x1aa41f383ab0e6e 0x1dbc047800503d2) (w 0x198429f87d70a6e 0x7e00083a5039a 0x15c33b80650d8d 0x7c388870f0dfa))) (q (q (w 0x123c1b5800500c6 0x1e64486401f8926 0x13dc33040318982 0x19602b8063811e) (w 0x1c4a058c08f0061 0xe940e684930a02 0x2c205cc4910002 0xe9425680b90866)) (q (w 0x2c61d2822d0002 0xc6047822d0061 0x1420482130625 0xdaa05cc01f06ca) (w 0x1a0a058c48f0162 0x31e05884010812 0xdb205cc4e30171 0x161c3eb80c9117e)))) (q (q (q (w 0x15d42b9848d0a22 0x124c38b8097068e 0x405681cd0852 0xada065c01f074a) (w 0xd0c23f807d0922 0x123c33b86090392 0x37e02584e10926 0x8f411f822b0ea9)) (q (w 0x14fc40181f10ed2 0x13c06f82330a96 0x1aa41f3846f0192 0x405681cd03d2) (w 0x12b4065801f074a 0xe940eb819504c6 0x41d281cd0136 0x19433d409b84c6))) (q (q (w 0x73404d86cb0172 0x98c00080ad074a 0x124c269409b803e 0x123c00083a5039a) (w 0x26c00f83650162 0x26c03280c68137 0x7c05683a5039a 0x1401982630002)) (q (w 0x124438140018162 0x25343c2888a800b 0x18bc1e28722803f 0xc0c08280368137) (w 0x23fc2f488cf0962 0x1aa421987e5120e 0x16c42d1844f03d2 0x21342f885c70bde))))) (q (q (q (q (w 0x25342f68773095a 0x2c610986c4806f 0x6740ad842d11f9 0xcfc14488170896) (w 0xce23580328173 0xcc38488630009 0x3741a38035095a 0xe141c586ff0dfa)) (q (w 0x11640d58702800b 0x1c2401a86c509ca 0x1c14058899b091e 0x1982002c0050002) (w 0xce1d5822d0fd6 0xee41e284490cf1 0x92443489648163 0x21f433680a30412))) (q (q (w 0x41a063c0970882 0x6ec138853f09e2 0x20fc08c82330236 0x84404b82290456) (w 0x19dc2408045068e 0x73415786810ce2 0x11633c8291015a 0x10c425e84c90d0d)) (q (w 0xd8406982270742 0x25c3d085a30d1e 0x37e10780428197 0xc941a188350579) (w 0x32c2b0861d112a 0xe14248867d04de 0x433f8353008a 0x19ec235809909c6)))) (q (q (q (w 0x83c02182090cda 0xc844658978808b 0x32e1c5861d07de 0x19ec27180450cee) (w 0x19ec27180ca808b 0xf1444b81268197 0xeac06340ef8002 0x19e42408211018f)) (q (w 0x18740bb804301de 0x138c000867f0c76 0x19ec2358099055e 0x3be0658677008a) (w 0x18ec0bb80c70085 0x26427180010cfe 0x19e4108804508d6 0x19ec07783850902))) (q (q (w 0x11630e80cb0cee 0x21f433680a30de5 0x1a1c04883ab0882 0x31e000867f01ba) (w 0xf4c29883310bf9 0x19fc1c580b1079e 0x31c33b84e50002 0x14ba058c0450d06)) (q (w 0xbcc327816105b2 0x19e41c28895078a 0x139400082af0162 0xf4c1a085fc8163) (w 0x13940588675071e 0x19f410780f0818f 0x1dcc213880b0086 0x25341ea85ed0742))))))) (q (q (q (q (q (q (w 0x12044bc8687066a 0x31c1dc83c50782 0x1a0c000867f0cee 0x19d41c788f7008a) (w 0x25e2022c4e50162 0x23dc02283ef0a72 0x13940588675071e 0xe6a022c67b0c3a)) (q (w 0x322058c277020a 0x86202ac0550126 0xf7a063c76301d6 0x10a065c437133e) (w 0x127c02140ef8942 0x4ee1068042820f 0x8520a1c1d7042d 0x75c086415783ae))) (q (q (w 0x5863c88042821b 0x10a0afc1d702bd 0x10f402141638df6 0x66e0eb897e832b) (w 0x10a0bbc1770085 0x1f84040404381a2 0x438a408184ee 0x59406140d18e3a)) (q (w 0x7c43e7893682cb 0x121c1f5419d839a 0x8f407641a386b6 0x14c11e86dc81db) (w 0x4fc0a081af035a 0x1b8c39387c30132 0x294402853d0a46 0x73429b876f03e2)))) (q (q (q (w 0x84c33c811701be 0x3b442180010e4a 0x20140f880a50152 0x1b8c39385370ede) (w 0x210c08b80df039a 0x439282130cf2 0x734024872f0cc2 0x7c2054c84301be)) (q (w 0x24c28b40ed8486 0x201411e819c827f 0x1f0c07dc0fd01f6 0x14dc29e876f0a46) (w 0x3c607887228283 0x676008800b0ac5 0x1c720a2c32d0289 0x1d140d2c3ab093a))) (q (q (w 0x6b6256888b0986 0x188a0d7c0270635 0x21c47141bb88fa 0x87c3428203021e) (w 0x7c0c684e7017e 0x8b43a2874b07ae 0x124c19a849d055e 0x20c009800701de)) (q (w 0xa8c14587f90772 0x1d7c0c383830142 0x512003c4930932 0x21e1c1802910d6) (w 0x28601784930ebd 0xa2c0d685ad0fc9 0x185205fc2a30e96 0xabc05f818d0b32))))) (q (q (q (q (w 0x3bc116849d0e8a 0x28624983830142 0x284014833f010d 0x124c1c188d90dee) (w 0x4c003821a8053 0x74a003c1bb0052 0x1d2a014c15d08d6 0x18c2050c2b30926)) (q (w 0xa20aec335127e 0x574014c0610142 0xb1c01e84228143 0xdfc15180870106) (w 0x9fc0c380a10c7e 0xa61c18029066a 0xf615282cd06f1 0x1c041893f0181))) (q (q (w 0xcd413f803d030e 0xdc35e403d8706 0xde3a987450ebe 0x22ac1dc83c50c6a) (w 0x1c24e82af007a 0x3bc24984990052 0x124c16786d6807b 0x8b405f403d807a)) (q (w 0xcfc3a2875f0eb6 0x24241e684990926 0x3bc1dc849d0706 0x209c16f8378810f) (w 0xe0c03082d50182 0x52050c03d000e 0xe0c0418469104e 0x6342744083807a)))) (q (q (q (w 0xf341e7833f006e 0xf1407784990926 0xabc04380830142 0xa4003849d0706) (w 0xd8c14183f6800f 0xe0c01e800705aa 0xddc042839e800f 0x1840038015077e)) (q (w 0x1b52003c383007a 0x1840e94029831a 0xde00383b3075e 0x1b4c27388950339) (w 0xecc01b833f00c2 0x1e1c18007075e 0xe0c19f84e71129 0xf606e8210806f))) (q (q (w 0x1fca041c22d116d 0x1ac2042c7cd0f42 0xa3a043c7b7039e 0xc6c0d781b900d6) (w 0x2fe08989548143 0x19ba060c3bf024d 0x302022c685008a 0x30600082db070a)) (q (w 0x113c241893b034d 0x20604e80808227 0x2212093c4bd06c1 0x5a0aec38309be) (w 0x5e26f815d00ce 0x126400b848f09f5 0x19e1e3855e802f 0xf0c44a83150c9d)))))) (q (q (q (q (q (w 0xe140e085f7070a 0x3ee07d87ba82bb 0xf920aec4df02b9 0x23c401681470302) (w 0x71403c807b0292 0x18dc30a833100da 0x5c24c81e90286 0x9c2ea402d82ba)) (q (w 0x18dc30a83311142 0x124016848f0cca 0x1d12013c2d309be 0x1852013c027091e) (w 0x15bc3ad402d838a 0x4d41d082611316 0x143c040836106ba 0x152c3e687a10b46))) (q (q (w 0x25c3a983010a8a 0xbfc3bf406d84de 0x137c2ea82570476 0x1994154802d00da) (w 0x1c741e181f7008a 0x126427d80170e16 0x92c0d4407b804e 0xb403d8463024a)) (q (w 0x1c740fb80450c6e 0x5c38580270932 0x39c05a80d480f7 0x8c42ea806f123a) (w 0xf0c16d84df04ae 0x199431b84fb005a 0x126438e81f7008a 0xb600b870b004e)))) (q (q (q (w 0x1be1e583b50645 0x10c415e8833119d 0x1bc1e884c9064a 0x1074232814f0096) (w 0xe6c07c83db09be 0x1d2c137809707ae 0x11b4127824d00f6 0x92c0fb80450cca)) (q (w 0xdd40e681ed021e 0xb411d877f0146 0x5c385806d0c6e 0x13ec1e180270e3a) (w 0x1e0c302406f8932 0x11ec156844d0af2 0xcbc4c584450742 0xae2040c30109be))) (q (q (w 0x53c145804b0ace 0x1d6c20e806f089e 0x46c08e86dd0102 0x93c0f686ef021e) (w 0x40c016823b048a 0xf5c1cd80b101f2 0x11b4036807b0e96 0x7340f486a90c6e)) (q (w 0xf0c3a9866507b6 0x114137809709f6 0x9c24c871d03ee 0x1c12013c0170e16) (w 0x1bf4002867502da 0x84c23640058002 0x9e2478026805b 0x1852025c48f0e59))))) (q (q (q (q (w 0x25f426f83c51232 0x123c31b8049004e 0x1b624786368093 0xe140fa82f303a5) (w 0x16416e406f89be 0x3941bd80750082 0x1b0c31e817901c2 0x10606680f7019e)) (q (w 0x28c3bf824712e5 0x60c035854501d2 0x89c2ea824d0d1e 0x11b408180410992) (w 0x7dc137804503d6 0xd140c784970e8a 0x1d4c07b81cd03a6 0x25f41e880170e16))) (q (q (w 0x1c7404b83c509be 0x9c024806f0932 0xcf430a404180da 0x1bc4be83d10082) (w 0x9c26f806d078a 0x37402540278092 0xb43144041804e 0x3442a1804509f6)) (q (w 0x9c020870f0dfa 0x12407b80170932 0x196c3f240178f96 0xb60aa8044804f) (w 0x112020c4ad0105 0x4392405982a2 0x1b624c82d680d7 0x112037c0990ded)))) (q (q (q (w 0xcfc0a240758832 0x20642f803c80f7 0xf2041c3890a71 0x155401e40b590b2) (w 0x33e22d88fe819b 0x2c2068c25d0581 0x10d4095409d813a 0x34c25d81da8163)) (q (w 0x1140a583d70b0a 0x162c2d985650f8e 0x161c2d183e10232 0x9bc01e83470ada) (w 0x38620b804481ab 0x112072c1bf0089 0x6d402240e78212 0x3de0e2804481d3))) (q (q (w 0x112084c1c70089 0x106c02241198826 0x4761ff80448237 0x112092c4050089) (w 0x82c022412b8816 0x50e1098044826b 0x1120a2c2070089 0x6dc022413b8276)) (q (w 0x4a60948044828f 0x1120a4c14d0089 0x4dc099404582a6 0x4de09b81568267) (w 0xc3a063c8d1018d 0x4a41fa414b884a 0x53e04c8596829b 0x4b40fb806f0b2d)))))))) (q (q (q (q (q (q (q (w 0x1bc1ab859080df 0x34c093868e80df 0x168c3d0809704de 0x12ac0a18596824f) (w 0x3842e484e1070a 0xd7c37b842300de 0x4a40a281fa80df 0x54e03786f682a3)) (q (w 0x556084814504b1 0x35405186f30c35 0x54c2ce84910b22 0x42de83f70b2a) (w 0x173206ac12d0132 0xa4406a859f11de 0x4240a1809909c6 0x16540a9859d025a))) (q (q (w 0x42de842307ee 0x7dc0a740d58b2e 0x1bdc06a84910b22 0xe9409683f70b2a) (w 0xadc23d40d58dee 0xa4402a87b8825b 0x740f040398072 0x260a00ec0930192)) (q (w 0x51402c81fd01ce 0x1d4c04c86d080ab 0x26424786d881cf 0x122c243810a829f) (w 0x42e07f89bd06b6 0x514155804703fd 0x1e2023c14d1306 0x78201dc07d0076)))) (q (q (q (w 0x172a03ec08903a2 0x2263ee87830226 0x244c1dc810f1191 0x113c3ee8783117a) (w 0x39402a810c8227 0x4ac094804500b2 0x7fc0cf8132808b 0x1e3a02ac0b70402)) (q (w 0xa1416840598452 0x2de2018439127a 0x97a072c4f703c9 0x12ec49281d111be) (w 0x241c1ad843f0746 0x14fc3ee85a70fae 0x9d413b85370a7a 0xf5c07f87d303ca))) (q (q (w 0x2562086c03d068e 0x4ce0558299107a 0x53621f810307bd 0x1c20a9c075066d) (w 0x1d40a98477028e 0x5c01786ae828f 0x150c35f41538d8e 0x2c06a41578e9a)) (q (w 0x1c2005c0150022 0x4612b847b02be 0x2a00ac7d10015 0xdf417983ef112e) (w 0x225c1b9801482bb 0xf1c005401586fa 0xebc03d416d87de 0x5e61c483d3079e))))) (q (q (q (q (w 0x205c0b6831f0791 0x60619083d30386 0x172a0c3c10f1169 0x9420c6c1d50696) (w 0x8a4461418f839a 0x2400780d4833b 0x1c417a40098026 0x4e09a84aa801f)) (q (w 0x36000800d00a9 0x156198833d0015 0x12aa038c3ab06d5 0x138c07080d58286) (w 0x1c60388710833f 0x17720a0c1170281 0x59e21d884d02ce 0x1c6247849300e1))) (q (q (w 0x69e38f80230e25 0x6a61c3811b0955 0x1cea090c0250241 0xbc35e407180e2) (w 0x11f431b41ad802e 0x10cc01881af8d7a 0x1c74256849d0e8a 0x1b5c0d6875f0756)) (q (w 0x1e4a0dac75b00e2 0x175c3a241b784e2 0x5438e41b9845a 0x139c0d6875f0756) (w 0x6d60da86d700e2 0x18820ddc3ab0c51 0x5c1c2822f078a 0xe141e74017805e)))) (q (q (q (w 0x1c40da83a109ca 0xbc1e281ba805f 0xe8400b80350926 0xdba00bc071036a) (w 0x6d400b82630926 0xbe2298130802f 0x42a038c7eb1219 0x1c40d7410b8866)) (q (w 0x8b40478017095a 0x4c639d81ad0ebe 0xfa422882950559 0x1d7a0d7c7dd0f52) (w 0x1c7439d81ad0eda 0x1ef2098c6d70262 0x2412241b5878a 0x6fe004831a8377))) (q (q (w 0x3120e0c0091141 0x242ea40c58012 0x71600486568387 0x2ea0e3c0091305) (w 0x240bb40bb8012 0x28600480a082ef 0x112023c009008d 0x35c13c40098012)) (q (w 0x5f40bf803b00f2 0x71412c8249038e 0x18da01dc4e70686 0x200201bc6d7006e) (w 0x8607f80210c8a 0x6ba022c48f0261 0x21bc2ed85e1090e 0x113c04b822d0082)))))) (q (q (q (q (q (w 0x1ccc39c873d0083 0x5c39a87010e22 0x4c41c283810002 0x45c07d4079808a) (w 0x241206bc5030a9a 0x1e2a07dc7110336 0x5f6219880b0562 0x124c098417f889e)) (q (w 0x1c4409782f68337 0x4bc38a41af86d6 0xbcc184412f8e7e 0xd94317809b112a) (w 0x5f427280c10002 0x4248812f089e 0x1b1c36880408137 0x6bc04d80010d9e))) (q (q (w 0x11403c801706d6 0x1b7204dc19b0262 0x7340c6817300b2 0x3063ee8097095a) (w 0x30435d81b50c69 0x169c49a814d020a 0x15e42bf854d0a06 0xf5c13783610b06)) (q (w 0x1c6c04b84910e86 0x1d2439c86f10e9e 0x1e400080170136 0x66c098804506d6) (w 0x1ab40da8626808b 0x124c2488703000a 0x1e409880450e02 0x160c2db81a2800b)))) (q (q (q (w 0x442022c0d7022e 0x63c02c813f014a 0x1140a080ed08b6 0x25c02b81cd022e) (w 0x202c04485da808b 0x1cf417b84ad07ae 0x40e6848f0e66 0x4d40d44079870e)) (q (w 0x22624784eb0d4e 0x22435988550c59 0x13940d4407980f2 0x250c36340898286) (w 0x224247836b000e 0x176c18681128137 0x4d424886cd1016 0x224367809b0d4e))) (q (q (w 0x403c848f06d6 0x140988017070e 0x1e600282af0052 0x1e241dc80a30a65) (w 0x4c2044c76f0c22 0x42c39f409b84c6 0x1982052c0010822 0x1c39980890a6e)) (q (w 0x82044c1cd0002 0x25c248873f0866 0x69a010c0010e2a 0x22401089430922) (w 0x26c25c82af0052 0x1403c8131002e 0x22604b81708043 0x1c24887150e7e))))) (q (q (q (q (w 0x1ad204dc0010e66 0x35e24888151246 0xcc3f685af12d5 0x1bc00c822d084e) (w 0x5c4375871311b2 0x23c104800d070e 0x1b32006c44f095a 0x124c00686c70112)) (q (w 0x26c22780d70922 0xd9431982af0052 0x5c0108263095a 0x1603c80050262) (w 0x3628181030181 0x15fc04e839b0a9a 0x25c13785830af2 0x1cd438880fb07ae))) (q (q (w 0x124c1c287310e66 0x11ac000819f0132 0x660f486a9039a 0x160c2bc800d0afd) (w 0x49c1b081eb0a8a 0x1b1c04b8811013a 0x1b4436683d70926 0x1aa400c86c50d9e)) (q (w 0x124400081e9039a 0x1932006c48f06d6 0x3e42188149032e 0x15fc2d383e101a6) (w 0x1ccc38880fb04de 0x138c24983850e62 0x50c084819f0132 0x66070846b0002)))) (q (q (q (w 0x1b2c35384e10025 0x1244006801903ce 0x14070801706ca 0xfc016400d8262) (w 0x7dc38a40138292 0x8600080198e7e 0x1c4a016c01b0e61 0x123c01a8741008a)) (q (w 0x7a4016801b0d52 0x6e23580990042 0x18a2010c04d0e61 0xb61c286af036a) (w 0x7dc35a81b50c5d 0x6c0108385005a 0x1034249846b0132 0xb40fb86b48067))) (q (q (w 0x841c2801b11e6 0x124c23580990922 0x1409880170066 0x541b84017801a) (w 0x5c365849109c2 0x3600680050262 0x1a9c21881cd12b5 0x53c2568135028e)) (q (w 0x123c27080b9067e 0x41c384150922 0x26400386c70f0e 0x56030846b055e) (w 0x5409b86e50c45 0xabc04c86cb0f0e 0x4c4002846b001a 0x10ec04f80ea800b))))))) (q (q (q (q (q (q (w 0x198401883510a6e 0x12b404783a7075a 0x1d7c006c22d039a 0x1d6c385873b035a) (w 0x1bd43a980050e5a 0x61c03440158dae 0x5e148844f0fba 0xfcc0ad8463008d)) (q (w 0x6e08e8129044a 0x15e424e80810e39 0x1cb400d874b002e 0x6b43af80050e16) (w 0x860a2875b0e76 0x2264258898d0229 0x176c2d085c10be2 0x5c1ca83bd0b66))) (q (q (w 0x12b422488e907ae 0x1fc33040178866 0x9240fe402d845a 0xce0948637028a) (w 0x843a280170e96 0x1d7c00a86bd028a 0x1d4c37a873b035a 0x1c2c36b872d0eb6)) (q (w 0x6b439d4015800a 0xb9426e816e802f 0x13f40db402185d6 0x2514192826b01fa) (w 0x1cc1e680ab014e 0x127438e8393012e 0xee41ca802105a2 0x113c14884490e76)))) (q (q (q (w 0xe843a986f50e96 0x15c002872d083e 0x159402840218e16 0x143407e812109e6) (w 0x18c06480e503a2 0x1564116808f00ae 0x1f643f88122806b 0xd4055894501fa)) (q (w 0xeb42b582d10a36 0x107c1a98057074e 0xf6c1f3800d00ae 0x1bd43a980050e5a) (w 0x2d438e403f8eb6 0x1d7c2568021007e 0x1d6c39686d7002e 0x6e43858015000a))) (q (q (w 0x1d6c00a80170ebe 0x5c3af40158dae 0x59c33940218dae 0x1dc2f3850300b2) (w 0x1ecc0c285b4807f 0x12b4047822d007e 0x1b7a01fc433089e 0xfa022c2e705ca)) (q (w 0xf5c02287530dea 0x9a01fc44f0866 0x9e2568297077a 0x17b42d187f50ae5) (w 0xeec1cb84cd003e 0x10cc1eb8027007e 0x1439681a50e8a 0x174004401f895a))))) (q (q (q (q (w 0x12b401886bd028a 0x1ec2004c7450866 0x22013c8030a8e 0x1b5c00f874b034a) (w 0x563ad80150042 0x8400a81a50371 0x5c36b40158eb6 0x1af4429801a802f)) (q (w 0x1bd422b84cb1006 0x1cb436b875b0ea6 0x3f44a2401f800a 0xaea01ac7d9006a) (w 0x2bc00e81a10072 0x734056823f03e2 0x1ec401a801b0d7a 0x1b5c39686f5003e))) (q (q (w 0x1534002870b0e96 0x1e0c2f385030a22 0x146c2f087f70bb6 0x90200ec7450ab2) (w 0x17ac049890d00b2 0x14a42a8861f0ec6 0x1dac2f38503003a 0x1bd42b582d10f06)) (q (w 0x1c2c2ed809f0ea6 0xd4c002872d0eb6 0xcc01886bc803b 0x10cc25686d70bae) (w 0x1d2c00e80210eb6 0x5401084ad0986 0xa4c04785d0803b 0x6c00fc81905fa)))) (q (q (q (w 0x11c426588030d7a 0x12b43a986f5131a 0x1d6c19484390dae 0xd6002872d0e16) (w 0x47400d827b0d79 0x263401a801f0e5a 0x153436b87530dea 0x176c3c185e70a06)) (q (w 0x178c2e385e10fee 0x1439684ad0986 0x1c2c3ad83290872 0xbe4038401b8e8a) (w 0x6c401985350d7a 0x203c15e816b009e 0x9b4177898d115e 0x7421c83290036))) (q (q (w 0x1e0c3a586d70dea 0x17842d287f70bb6 0x130c2f285e30b8e 0x1d6c00a8021095a) (w 0x25c3c0401b8e16 0x1ea400d801d8e3a 0x1439684c30bc2 0x6e01084ad002a)) (q (w 0x177c0758457004d 0x7e1158229077a 0x6e00d822d0041 0x1d142eb849d0011) (w 0x14ec0634027893a 0x9a00fc22b003e 0x14c27c4027845a 0x8940948959027a)))))) (q (q (q (q (q (w 0x1af42e581d103b2 0x60c46380f30316 0x15ac168814b003e 0x25740ce84c30ce6) (w 0x1dac3c185e507fa 0x1f5c3a285110a4a 0x10cc21d85830af2 0x25c1a3882b06b6)) (q (w 0x1d4c37a80270e3a 0x1d6c00a80050e5a 0x7e3a58021095a 0x8424e80090eb5) (w 0x1d143ad85d70013 0x13ca013c021093a 0xc2c0498487046a 0x2c42e783df00fa))) (q (q (w 0x9c114800901fe 0x1d4c37a849d0e8a 0x1dcc3a580050e5a 0x17842d285e70a06) (w 0x10e425f85e30b8e 0x1d6c36b801b003e 0x2600a8021095a 0x2438e8097081d)) (q (w 0x1cb400d801f0872 0x12b43ad8015000a 0x1f62004c6d70042 0x5642a780030202) (w 0x87405680ab0482 0x1f141a787630c3e 0x140c3b587830ad2 0x1d4c37a85e70bb6)))) (q (q (q (w 0x1cb41a683bb095a 0x203438e4003800a 0x5400184f48037 0xe0048021095a) (w 0x2dc0ee81391101 0x64c35e81fb028a 0x2b4244810f0476 0x62445a87770146)) (q (w 0x12dc42d85c70622 0x140c3b587dd0f06 0x130c2f385db0bc6 0x113c25687530dea) (w 0x11241de83bb0522 0x8b4002872d0e16 0x9406840098dae 0x1f5443f890707b2))) (q (q (w 0x12743a2843307ae 0xabc256875306a6 0x16944a683bd003a 0x176c2f087830f52) (w 0x12b427a80050e5a 0x5401080030012 0x127400d40098eb6 0x1e843b9880b0e8a)) (q (w 0x241a684cd0bda 0x54002872d0006 0x1c62001c75b0042 0x42004c5090916) (w 0x8ec1d0834300ce 0xd4403884310c2a 0x12b4047822d0062 0x150c08484e70ebe))))) (q (q (q (q (w 0x14396874b0e16 0x2406440118006 0xec0a2805700c6 0x1cb404786150396) (w 0x1af4002870b0006 0x1d7c36b873b0022 0x11fa004c74b002e 0x185421880118686)) (q (w 0x1af427380030062 0x4940018109095a 0xc39686590ebe 0x1943854015800a) (w 0x1d7c00a86bd039a 0x56002872d0cb2 0x1f6407f849d0e89 0x1439686590ebe))) (q (q (w 0x23c064850b0f9a 0x54124815500ae 0xc004873b09ce 0x204a004c70b0dae) (w 0x200c3b484e70212 0x152c29f873b00b6 0x1d4c37a86bd0466 0x1cb404b86d70006)) (q (w 0x22ec3b24015800a 0x14243d0876b06b6 0x139c0aa82210a16 0xd1c00a82490e76) (w 0x1cb4004871d012e 0x1438586d70006 0x10840af800e8013 0x131c24e81cb0fd2)))) (q (q (q (w 0x185433185d31232 0x3e0d6800309ce 0x147415e828d0655 0x1e6c091827310ae) (w 0x1f6429e85230aca 0xb8424e874501fe 0x174c30a8919098e 0x15c00783e70dd2)) (q (w 0x6b4273875f02aa 0xc23586f50e76 0x29c05580a30e16 0x2405686bd0492) (w 0x3e36b80050e5a 0x16bc28180bf07d9 0x1cdc04285830912 0x25c11683ab0102))) (q (q (w 0x55400ac03d068e 0x1d2c148873b09ce 0x1c2c00187530dea 0x2b435e82490156) (w 0x1c7436b872d0012 0x4200bc005001e 0x26a421886150396 0x1cb438e803d068e)) (q (w 0x1cec00184e7000a 0x5440fb874507f2 0x924007871d002e 0x2405180ad0d7a) (w 0xc002872d0e16 0xe240c040098dae 0x3e273833f093a 0x1d4007817b0e39))))))))) (q (q (q (q (q (q (q (w 0x1d7c002872d0006 0x1d7c0d986bd035a 0x1b5c3a5873b035a 0x1af405681cd0012) (w 0x1c72008c0050e5a 0x1d7c39d800f09a2 0x734008865901c6 0xc002872d0d7a)) (q (w 0x3e00482af0dae 0xb3c1c488f70ba5 0x20c4102401189ce 0x8b4218810d0e8a) (w 0x139c3a986f51352 0x25c0d6875f0006 0x554002872d068e 0x4438e824909ce))) (q (q (w 0x20c447e40178006 0xc27389a90862 0x1cb41a381ad0ebe 0x5c3a580e3000a) (w 0x3c39d80110e3a 0x1b5c0018009055e 0xd1c44340038c6e 0x1dac47681de8013)) (q (w 0x32428585090f9a 0x96407481c2801f 0x2b435b401184aa 0x8dc0dd40178002) (w 0x460a180110382 0x8b4047800d00e1 0x46c06a400d895a 0x124c06687108037)))) (q (q (q (w 0x143908263045a 0xeac020401d8006 0x1bfc39784930e1e 0x1cac393804b0e4a) (w 0x7e0018001000a 0x1c0a010c2630005 0x32012c1cd005a 0x9412c80f70c1e)) (q (w 0x13940a184ab0232 0x8b404783510476 0x1b4400640258716 0x1c5c00640278d8a) (w 0x20401380250dfa 0x23c486853f0fae 0x6ac35a400d845a 0x1adc1c584ab0232))) (q (q (w 0x960a184e50002 0x94013c0cd0d5d 0x8b4354800d0d4e 0x1e242378704801b) (w 0x14dc29f876f0a1e 0x5b2012c0ad121a 0x1541e983d50766 0x54357838b07de)) (q (w 0x3c05580870c02 0x1a9c02b829109ca 0x9435c86ad0d6e 0x7c354808f000a) (w 0x3e11680030002 0x8ec12c80f70c25 0x1b541a884e50286 0x8b4007800d0d76))))) (q (q (q (q (w 0x7c04780030042 0x33402f400d803a 0x8b400284930922 0x124c001400f8006) (w 0xb606686c6804b 0xc00f800f04c5 0x7e24986c6801f 0x100a006c00f0019)) (q (w 0x133430284c1077a 0x140c3c185e7129a 0x7343ed81df0a6e 0x6a007c4ad089e) (w 0x3a00dc38f09ca 0x1b3c354822d011e 0x6c36486a70002 0xabc0148003000a))) (q (q (w 0x139401180f0801f 0x1c9436486b10152 0x8e0018001000a 0x45c48680ad0a09) (w 0x6644754031839a 0x5ec38a403381fe 0xc401340358d6e 0x4116808f006a)) (q (w 0xc00780230926 0x1b22007c2af0052 0x14249801b005a 0x12aa011c22d0006) (w 0x139410483ab014a 0xe3c00086cf0e2a 0x124418b4027811e 0x8c01280270066)))) (q (q (q (w 0x341578029001e 0x36010801d0006 0x1c3a007c04b0e5d 0x7600180050926) (w 0x3d4062815b0025 0x143b6800e8027 0x44316400f803a 0xc306836b0d96)) (q (w 0x7609a83128023 0x4426b84e30db1 0x1b2a008c003001a 0xec400840218132) (w 0x249c1a840118006 0x3c116808f0047 0xc0a1800d0212 0xabc00e86b3004f))) (q (q (w 0x14001800d01c2 0x3423580210d96 0x5d400ec0110006 0x17a010c00d0006) (w 0x9c35740298922 0x67c00d838b0052 0x3400184e1000a 0x9e2a384d48037)) (q (w 0x44010801b003d 0x8b401140118006 0x188200dc097007a 0x6c07080010026) (w 0x3408480030286 0x10c40044013801e 0x425680130aae 0x424007803d01c2)))))) (q (q (q (q (q (w 0xd4c0cf83910286 0x11ac04c82af000a 0x1a9a004c003001a 0x24007803d02f6) (w 0x47c48740138022 0xf5c2bc857f0522 0x1b3440888750d8a 0x7a409a84910f0e)) (q (w 0x1b04367801d0026 0x3400180010012 0x3c0088097068e 0x2427081748013) (w 0x1ada004c00d0006 0x439986cf0092 0x1b2008c00d0006 0x3c00280110a86))) (q (q (w 0x73403140118012 0x55c02b86b7002e 0xc000800f0022 0x224c00540118012) (w 0xe2c3e883ef02da 0x4cc00a400b8c42 0x2c3578347012e 0x1a9c35c86b309c6)) (q (w 0x3400885430522 0xc00786a90012 0x4dc3c386ca8017 0xc00580990d8a) (w 0x2e004800d08d6 0xc00084910031 0x54c05940118012 0xa4400a401381ba)))) (q (q (q (w 0x5604b83470266 0x5200bc4910e81 0x78c045801704ba 0xabc0088029012e) (w 0x3c00580090006 0x432005c025000a 0x25c24886cd045a 0x39c36786c10d8e)) (q (w 0x11ac000800b0132 0x8440018009001a 0x94002800f0026 0x5e4041816c8003) (w 0xac05d40038712 0xe0c09582b30546 0x40834005878a 0x2e00080ee8013))) (q (q (w 0x37a006c0010749 0x40c8400f8002 0x4e00081608023 0x58a00ac001037d) (w 0x40ca40178002 0x6e00080428033 0x28200ec00102ed 0x409d401f8002)) (q (w 0x86007801c8003 0xd0c3f4801f1231 0x7431b401f89ce 0x21dc39640238002) (w 0x26942018168804b 0xae006871c8053 0x1cb2016c00d0e95 0x3439d403180d6))))) (q (q (q (q (w 0xd600e862e8067 0xd201cc00d0e89 0xcc3a186cd001e 0xca01ac0090e8a) (w 0x8c0194037806e 0x32447382b88077 0x160c2bf85110aca 0x9bc04883ab1042)) (q (w 0x18dc1e2815d0e3a 0x1b5c273803b00ae 0xd401980370e16 0x18ac01bc00d0026) (w 0xec01086c88077 0x8601b80330e5a 0x86010800d0eb5 0x8e01980230dad))) (q (q (w 0x7c11d81650375 0x46008801c803f 0x9e4061844d004d 0x36c2628431087e) (w 0x11bc30a808d01b2 0x1d4c3be85db0a12 0x1d7c25686bd015a 0x1c2c0108035035a)) (q (w 0x1b5c31b84e70006 0x4b200ec0230066 0x24642e9833308be 0xee430a83430396) (w 0x943a581ad003a 0x1b5c31b84e70006 0xd9401186bd0066 0x6f200ec0090042)))) (q (q (q (w 0x1fa400a8461025a 0x2427383430396 0x1d2c00e823b0c2a 0x8c1b28003004a) (w 0x6b427380210d7a 0xe01986d70c6e 0x18541dc8095003d 0x160c11c854d0a22)) (q (w 0x1c7404880810756 0x6b43af86370006 0xcc35e80ad0dae 0xe3a980230042) (w 0xc31b80110dad 0x1d6c001c00d0066 0x139400c86348023 0xc36a800f0066))) (q (q (w 0xeac01540038022 0x5600480388023 0xba00cc00d0dad 0x4200ec0cb0c0a) (w 0xc1c00e40118016 0x1f743c185a50b8e 0x1f542ed85e10bc6 0x1d4c15780111016)) (q (w 0x541eb844f001a 0x181401440118006 0x7bc2e185ed0bc6 0x9bc00d83a30b4e) (w 0x44385817f01a6 0x113c067800b0056 0xc00a8433095a 0x600687530002))))))) (q (q (q (w 0xcc00680050c6d 0x2c129802a800b 0xb400280118e16 0x6400686bd0002) (w 0x4c00180150d52 0xeb418280ea8003 0x1f7440588d30b82 0x1b8419c887b095e)) (q (w 0x113c05e811704ca 0x160018433095a 0x21441db82810c29 0x12e431b83c50176) (w 0x1ec15180070706 0x1401680330566 0x5400687530d7a 0x400680110d52))) (q (q (w 0x60018013002a 0x7a400c800d002d 0x13940d540018002 0xc400187230026) (w 0xcc364872d001e 0x2092000c0090002 0x10cc005871d068e 0x4c25680010e8a)) (w 0x680090006 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h16 h28 h44 h52 h58 h59 h63 h64 h122 h188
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
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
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
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695797 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1391 u89 89) u123 123),Z2678,(R Z3902 u8 8)⟩,⟨(R u1 Z411 1),Z1751,(R u57 Z2923 57),Z4028⟩,⟨Z900,Z1958,Z3337,(R Z4105 u48 48)⟩,⟨(R u85 Z1112 85),Z2252,Z3713,(R u85 Z1112 85)⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1481 85),Z2697,(R Z3965 u15 15)⟩,⟨(R (R Z511 u76 76) u78 78),Z1797,(R u122 (R u121 Z2982 121) 122),Z4046⟩,⟨Z959,(R u101 Z2000 101),Z3509,(R Z4124 u48 48)⟩,⟨(R u85 Z1167 85),Z2329,Z3775,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1574 u15 15) u32 32),Z2776,Z3986⟩,⟨(R Z559 u76 76),Z1853,(R (R Z3180 u58 58) u64 64),(R Z4065 u32 32)⟩,⟨(R (R Z1013 u28 28) u52 52),Z2055,Z3570,Z4142⟩,⟨Z1222,Z2412,Z3826,Z1222⟩⟩,⟨⟨(R Z193 u76 76),(R u37 (R u1 Z1677 1) 37),Z2839,Z4010⟩,⟨Z762,Z1905,Z3307,Z4082⟩,⟨(R u85 Z1069 85),(R (R Z2143 u44 44) u58 58),Z3653,(R u85 Z1069 85)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z2565 u52 52) u58 58),Z3876,(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1427,Z2682,(R Z3907 u8 8)⟩,⟨(R u12 Z462 12),Z1763,(R u57 Z2927 57),Z4034⟩,⟨Z921,(R u37 Z1969 37),Z3432,Z4110⟩,⟨(R u21 Z1133 21),Z2260,Z3719,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z63 65),Z1507,(R u37 (R u21 Z2719 21) 37),(R Z3970 u15 15)⟩,⟨(R u12 Z520 12),Z1808,(R u122 Z3094 122),Z4051⟩,⟨Z971,Z2023,Z3519,Z4128⟩,⟨Z1180,Z2346,Z3782,Z1180⟩⟩,⟨⟨(R u65 Z130 65),Z1585,Z2802,Z3992⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z1867,(R Z3208 u125 125),(R Z4069 u32 32)⟩,⟨Z1033,(R u57 Z2070 57),Z3577,Z4150⟩,⟨Z1227,(R Z2434 u127 127),Z3830,Z1227⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1712,(R Z2858 u127 127),Z4014⟩,⟨(R Z775 u80 80),(R u37 Z1911 37),(R Z3312 u127 127),(R Z4086 u48 48)⟩,⟨(R u21 Z1078 21),(R (R Z2191 u44 44) u59 59),Z3661,(R u21 Z1078 21)⟩,⟨Z1341,(R (R Z2615 u52 52) u59 59),Z3880,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1435,Z2687,(R Z3913 u8 8)⟩,⟨(R u14 (R u12 Z472 12) 14),Z1773,(R u122 (R u121 Z2974 121) 122),Z4038⟩,⟨Z941,(R u37 Z1974 37),Z3439,(R Z4115 u48 48)⟩,⟨(R u21 Z1143 21),(R Z2271 u76 76),Z3733,(R u21 Z1143 21)⟩⟩,⟨⟨(R u1 Z91 1),Z1530,Z2753,(R Z3974 u15 15)⟩,⟨Z532,Z1819,(R u57 Z3112 57),Z4055⟩,⟨Z983,Z2046,Z3540,(R Z4133 u48 48)⟩,⟨(R (R Z1203 u8 8) u32 32),Z2358,Z3787,(R (R Z1203 u8 8) u32 32)⟩⟩,⟨⟨Z151,Z1643,Z2812,Z3998⟩,⟨Z663,(R u37 (R Z1888 u5 5) 37),(R (R u63 (R Z3234 u59 59) 63) u64 64),(R Z4073 u32 32)⟩,⟨Z1039,(R u57 Z2083 57),Z3610,Z4155⟩,⟨(R u57 Z1245 57),(R Z2485 u80 80),Z3841,(R u57 Z1245 57)⟩⟩,⟨⟨(R Z349 u69 69),Z1727,(R (R Z2880 u52 52) u64 64),Z4020⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1932 101),Z3319,Z4095⟩,⟨(R u21 Z1085 21),Z2205,Z3670,(R u21 Z1085 21)⟩,⟨(R (R Z1365 u28 28) u59 59),(R (R Z2641 u113 113) u123 123),Z3884,(R (R Z1365 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1449 21),Z2692,(R Z3961 u15 15)⟩,⟨(R u14 Z476 14),Z1785,(R u122 (R u121 Z2978 121) 122),Z4042⟩,⟨Z946,(R u101 Z1987 101),Z3500,Z4119⟩,⟨(R u85 Z1157 85),(R u37 Z2287 37),Z3756,(R u85 Z1157 85)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1551 u78 78),Z2767,(R Z3979 u15 15)⟩,⟨Z555,(R (R Z1842 u44 44) u52 52),Z3158,Z4059⟩,⟨Z990,Z2050,Z3564,(R Z4137 u48 48)⟩,⟨Z1216,Z2382,Z3810,Z1216⟩⟩,⟨⟨Z179,(R Z1657 u80 80),(R u63 Z2823 63),Z4004⟩,⟨(R u16 (R u14 Z683 14) 16),(R u101 Z1894 101),Z3302,(R Z4077 u32 32)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2138 u44 44) u58 58),Z3635,Z4159⟩,⟨Z1293,Z2511,Z3868,Z1293⟩⟩,⟨⟨(R Z403 u80 80),Z1734,Z2907,Z4024⟩,⟨Z883,(R u101 Z1938 101),Z3327,Z4099⟩,⟨(R u85 Z1106 85),(R (R Z2220 u105 105) u123 123),Z3707,(R u85 Z1106 85)⟩,⟨Z1375,Z2674,(R Z3898 u8 8),Z1375⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1393 u89 89) u123 123),Z2679,(R (R Z3903 u8 8) u32 32)⟩,⟨(R u65 Z434 65),Z1753,(R u57 Z2924 57),Z4030⟩,⟨Z901,(R u37 Z1959 37),Z3339,Z4106⟩,⟨Z1129,Z2254,Z3715,Z1129⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1487 85),Z2699,(R (R Z3966 u15 15) u32 32)⟩,⟨Z512,Z1799,(R u122 Z3089 122),(R Z4047 u60 60)⟩,⟨Z962,Z2009,Z3512,Z4125⟩,⟨(R u85 Z1168 85),Z2335,Z3776,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1580,Z2777,(R Z3987 u32 32)⟩,⟨(R Z561 u76 76),Z1862,(R (R Z3181 u58 58) u64 64),(R Z4066 u32 32)⟩,⟨(R (R Z1015 u28 28) u52 52),Z2057,Z3572,Z4144⟩,⟨Z1223,Z2413,Z3827,Z1223⟩⟩,⟨⟨(R (R Z270 u5 5) u8 8),(R u37 (R u1 Z1678 1) 37),Z2851,(R Z4011 u60 60)⟩,⟨Z763,(R u37 Z1906 37),Z3308,Z4083⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2165 u105 105),Z3654,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R Z1313 u58 58),(R (R Z2567 u52 52) u58 58),Z3877,(R Z1313 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1429,Z2683,(R Z3908 u8 8)⟩,⟨(R u12 Z463 12),Z1765,(R u57 Z2928 57),(R Z4035 u32 32)⟩,⟨Z931,(R u37 Z1970 37),Z3433,(R Z4111 u60 60)⟩,⟨(R u21 Z1140 21),Z2261,Z3721,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z65 65),Z1518,(R u37 (R u21 Z2720 21) 37),(R Z3971 u15 15)⟩,⟨(R u12 Z521 12),Z1813,(R Z3103 u123 123),Z4052⟩,⟨Z972,(R (R Z2035 u8 8) u48 48),Z3521,Z4129⟩,⟨Z1182,(R u14 Z2348 14),Z3783,Z1182⟩⟩,⟨⟨Z141,Z1587,Z2804,Z3994⟩,⟨(R (R Z644 u5 5) u15 15),Z1868,(R u63 Z3231 63),(R (R Z4070 u32 32) u48 48)⟩,⟨Z1035,(R u57 Z2074 57),Z3578,(R Z4151 u60 60)⟩,⟨Z1228,Z2472,Z3833,Z1228⟩⟩,⟨⟨Z334,Z1723,Z2859,Z4017⟩,⟨Z830,(R u37 Z1913 37),(R Z3314 u127 127),Z4087⟩,⟨(R u21 Z1079 21),(R (R Z2193 u44 44) u59 59),Z3665,(R u21 Z1079 21)⟩,⟨Z1353,(R (R Z2616 u52 52) u59 59),Z3881,Z1353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1438,Z2688,(R Z3914 u8 8)⟩,⟨(R u12 Z473 12),Z1774,(R u122 (R u121 Z2975 121) 122),Z4039⟩,⟨Z943,Z1983,Z3445,Z4116⟩,⟨(R u21 Z1144 21),(R Z2273 u76 76),Z3735,(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z92 1),Z1537,Z2764,(R Z3975 u15 15)⟩,⟨Z550,Z1822,(R u63 (R u57 Z3117 57) 63),(R Z4056 u48 48)⟩,⟨Z985,Z2047,Z3545,(R Z4134 u48 48)⟩,⟨(R (R Z1206 u8 8) u32 32),Z2366,Z3789,(R (R Z1206 u8 8) u32 32)⟩⟩,⟨⟨(R u12 Z155 12),Z1654,Z2813,(R Z3999 u48 48)⟩,⟨(R (R Z665 u69 69) u78 78),(R u101 Z1889 101),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R Z4074 u32 32)⟩,⟨Z1040,Z2117,Z3611,(R Z4156 u60 60)⟩,⟨(R u57 Z1248 57),(R Z2486 u80 80),Z3854,(R u57 Z1248 57)⟩⟩,⟨⟨(R Z352 u69 69),Z1728,(R (R Z2881 u52 52) u64 64),Z4021⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1933 101),Z3321,Z4096⟩,⟨(R u21 Z1086 21),(R (R Z2217 u105 105) u123 123),Z3677,(R u21 Z1086 21)⟩,⟨(R (R Z1366 u28 28) u59 59),(R (R Z2642 u113 113) u123 123),Z3885,(R (R Z1366 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1452 21),Z2693,(R Z3962 u15 15)⟩,⟨(R u14 Z478 14),Z1787,(R u122 (R u121 Z2979 121) 122),Z4043⟩,⟨Z954,(R u101 Z1995 101),Z3501,Z4120⟩,⟨(R u85 Z1158 85),Z2299,Z3763,(R u85 Z1158 85)⟩⟩,⟨⟨(R u65 Z115 65),Z1553,Z2768,Z3982⟩,⟨Z556,(R (R Z1843 u44 44) u52 52),Z3166,Z4061⟩,⟨Z992,Z2051,Z3566,(R (R Z4138 u48 48) u60 60)⟩,⟨Z1217,(R u63 Z2394 63),Z3816,Z1217⟩⟩,⟨⟨Z180,(R Z1658 u80 80),(R u63 Z2824 63),Z4006⟩,⟨(R u16 (R u14 Z684 14) 16),(R u101 Z1895 101),Z3303,Z4079⟩,⟨(R u85 Z1060 85),(R (R Z2140 u44 44) u58 58),Z3639,(R Z4162 u60 60)⟩,⟨Z1296,Z2541,Z3873,Z1296⟩⟩,⟨⟨(R Z404 u80 80),Z1735,Z2909,(R Z4025 u48 48)⟩,⟨Z894,(R u101 Z1939 101),Z3328,Z4100⟩,⟨(R u85 Z1107 85),(R (R Z2222 u105 105) u123 123),Z3708,(R u85 Z1107 85)⟩,⟨(R Z1388 u89 89),Z2675,(R Z3899 u8 8),(R Z1388 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1421,Z2680,(R Z3905 u8 8)⟩,⟨(R u65 Z443 65),Z1759,(R u57 Z2925 57),(R Z4031 u60 60)⟩,⟨Z903,(R u37 Z1960 37),Z3341,Z4107⟩,⟨(R u21 Z1130 21),Z2255,Z3716,(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z45 1),(R (R Z1496 u89 89) u125 125),(R u37 (R u21 Z2710 21) 37),(R Z3968 u15 15)⟩,⟨(R u12 Z515 12),Z1800,(R u122 Z3092 122),Z4048⟩,⟨Z969,Z2011,Z3515,Z4126⟩,⟨(R u85 Z1170 85),(R u14 Z2336 14),Z3778,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1582,Z2794,(R Z3988 u32 32)⟩,⟨(R Z563 u76 76),Z1865,(R Z3183 u58 58),(R Z4067 u32 32)⟩,⟨Z1023,Z2060,Z3574,(R Z4145 u60 60)⟩,⟨Z1225,Z2415,Z3828,Z1225⟩⟩,⟨⟨Z286,(R u101 (R u65 Z1692 65) 101),(R Z2854 u127 127),(R Z4012 u60 60)⟩,⟨Z764,(R u37 Z1907 37),Z3309,Z4084⟩,⟨Z1076,Z2170,Z3656,Z1076⟩,⟨(R (R Z1314 u28 28) u58 58),(R Z2590 u113 113),Z3878,(R (R Z1314 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1431,Z2684,(R (R Z3909 u8 8) u48 48)⟩,⟨(R u14 (R u12 Z470 12) 14),Z1770,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4036⟩,⟨Z934,(R u37 Z1971 37),Z3436,Z4112⟩,⟨(R u21 Z1141 21),Z2263,Z3722,(R u21 Z1141 21)⟩⟩,⟨⟨(R u65 Z68 65),(R u14 Z1519 14),(R u101 (R u85 Z2736 85) 101),(R (R Z3972 u15 15) u48 48)⟩,⟨(R u12 Z522 12),Z1814,(R u63 (R u57 Z3106 57) 63),Z4053⟩,⟨Z980,Z2042,Z3524,(R Z4130 u60 60)⟩,⟨Z1189,(R u14 Z2349 14),Z3784,Z1189⟩⟩,⟨⟨(R u12 Z149 12),Z1633,Z2806,Z3995⟩,⟨Z657,Z1869,(R (R u63 (R Z3232 u59 59) 63) u64 64),(R Z4071 u32 32)⟩,⟨Z1037,(R u57 Z2076 57),Z3579,Z4152⟩,⟨(R u57 Z1239 57),(R Z2483 u80 80),Z3835,(R u57 Z1239 57)⟩⟩,⟨⟨Z335,Z1724,Z2862,Z4018⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1915 37),Z3317,Z4088⟩,⟨(R u21 Z1080 21),(R (R Z2194 u44 44) u59 59),Z3666,(R u21 Z1080 21)⟩,⟨(R (R Z1363 u28 28) u59 59),(R (R Z2618 u52 52) u59 59),Z3882,(R (R Z1363 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1441 u76 76),Z2690,(R (R Z3915 u8 8) u60 60)⟩,⟨(R u12 Z474 12),Z1775,(R u122 (R u121 Z2976 121) 122),Z4040⟩,⟨Z944,(R u101 Z1985 101),Z3456,Z4117⟩,⟨Z1154,(R u37 Z2278 37),Z3737,Z1154⟩⟩,⟨⟨(R u1 Z102 1),Z1539,Z2765,(R Z3977 u15 15)⟩,⟨Z551,(R (R Z1839 u44 44) u52 52),(R u63 (R u57 Z3118 57) 63),Z4057⟩,⟨Z988,Z2048,Z3546,(R Z4135 u48 48)⟩,⟨Z1213,Z2369,Z3791,Z1213⟩⟩,⟨⟨(R u12 Z156 12),(R Z1655 u80 80),(R u63 Z2814 63),(R Z4000 u48 48)⟩,⟨(R (R Z669 u69 69) u78 78),(R u101 Z1890 101),(R u63 (R Z3237 u59 59) 63),(R Z4075 u32 32)⟩,⟨Z1041,Z2122,Z3620,(R Z4157 u60 60)⟩,⟨(R u57 Z1251 57),(R Z2487 u80 80),Z3861,(R u57 Z1251 57)⟩⟩,⟨⟨(R Z400 u80 80),Z1729,(R (R Z2885 u52 52) u64 64),Z4022⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1934 101),Z3322,(R Z4097 u60 60)⟩,⟨(R u85 Z1103 85),(R Z2218 u105 105),Z3680,(R u85 Z1103 85)⟩,⟨Z1372,(R (R Z2644 u113 113) u123 123),Z3886,Z1372⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1461 21),Z2694,(R Z3963 u15 15)⟩,⟨Z479,Z1788,(R u122 (R u121 Z2980 121) 122),Z4044⟩,⟨Z956,(R u101 Z1996 101),Z3505,(R Z4121 u60 60)⟩,⟨(R u85 Z1159 85),(R u101 Z2304 101),Z3769,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u63 Z1566 63),Z2770,Z3983⟩,⟨Z557,(R (R Z1844 u44 44) u52 52),Z3178,(R Z4062 u60 60)⟩,⟨(R Z1010 u28 28),Z2052,Z3568,(R Z4139 u48 48)⟩,⟨Z1218,(R u63 Z2399 63),Z3823,Z1218⟩⟩,⟨⟨Z186,(R u37 (R u1 Z1666 1) 37),Z2829,Z4007⟩,⟨(R u16 (R u14 Z687 14) 16),(R u101 Z1898 101),Z3304,Z4080⟩,⟨(R u85 Z1062 85),(R (R Z2141 u44 44) u58 58),Z3645,Z4163⟩,⟨(R (R Z1310 u28 28) u58 58),(R (R Z2562 u52 52) u58 58),Z3874,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R Z405 u80 80),Z1737,Z2910,Z4026⟩,⟨Z897,(R u101 Z1940 101),Z3331,Z4103⟩,⟨(R u85 Z1110 85),Z2250,Z3710,(R u85 Z1110 85)⟩,⟨(R (R Z1389 u89 89) u123 123),Z2676,(R Z3900 u8 8),(R (R Z1389 u89 89) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1425,Z2681,(R Z3906 u8 8)⟩,⟨Z459,Z1760,(R u57 Z2926 57),Z4032⟩,⟨Z906,(R u37 Z1961 37),Z3375,Z4108⟩,⟨(R u21 Z1131 21),Z2257,Z3718,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z62 65),Z1500,(R u37 (R u21 Z2716 21) 37),(R Z3969 u15 15)⟩,⟨(R u12 Z516 12),Z1801,(R u122 Z3093 122),(R Z4050 u32 32)⟩,⟨Z970,Z2017,Z3517,Z4127⟩,⟨(R u85 Z1171 85),(R u14 Z2339 14),Z3780,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1584,Z2795,Z3991⟩,⟨(R u16 (R u12 Z570 12) 16),Z1866,(R u122 Z3203 122),(R Z4068 u32 32)⟩,⟨Z1029,(R u57 Z2067 57),Z3575,Z4146⟩,⟨Z1226,Z2417,Z3829,Z1226⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R u101 (R u65 Z1698 65) 101),(R Z2856 u127 127),Z4013⟩,⟨(R Z774 u80 80),(R u37 Z1910 37),Z3310,(R Z4085 u48 48)⟩,⟨(R u21 Z1077 21),Z2188,Z3658,(R u21 Z1077 21)⟩,⟨(R Z1335 u89 89),Z2594,Z3879,(R Z1335 u89 89)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1433,Z2685,(R Z3912 u8 8)⟩,⟨(R u14 (R u12 Z471 12) 14),Z1771,(R u122 (R u121 Z2973 121) 122),Z4037⟩,⟨Z936,(R u37 Z1972 37),Z3437,Z4114⟩,⟨(R u21 Z1142 21),Z2266,Z3724,(R u21 Z1142 21)⟩⟩,⟨⟨Z87,Z1527,(R u101 (R u85 Z2742 85) 101),(R Z3973 u15 15)⟩,⟨Z528,Z1818,(R u57 Z3111 57),Z4054⟩,⟨Z982,Z2045,Z3525,Z4131⟩,⟨Z1195,Z2356,Z3786,Z1195⟩⟩,⟨⟨(R u12 Z150 12),Z1637,(R u63 Z2811 63),Z3996⟩,⟨Z660,Z1870,(R (R u63 (R Z3233 u59 59) 63) u64 64),(R Z4072 u32 32)⟩,⟨Z1038,(R u57 Z2080 57),Z3608,Z4154⟩,⟨(R u57 Z1242 57),(R Z2484 u80 80),Z3840,(R u57 Z1242 57)⟩⟩,⟨⟨Z346,Z1726,Z2863,(R Z4019 u32 32)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1931,Z3318,Z4090⟩,⟨(R u21 Z1081 21),(R (R Z2195 u44 44) u59 59),Z3668,(R u21 Z1081 21)⟩,⟨(R (R Z1364 u28 28) u59 59),(R (R Z2619 u52 52) u59 59),Z3883,(R (R Z1364 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1444 u76 76),Z2691,(R Z3916 u8 8)⟩,⟨(R u12 Z475 12),Z1782,(R u122 (R u121 Z2977 121) 122),(R Z4041 u48 48)⟩,⟨Z945,(R u101 Z1986 101),Z3488,Z4118⟩,⟨(R u85 Z1156 85),(R u37 Z2281 37),Z3739,(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1541,Z2766,(R (R Z3978 u15 15) u60 60)⟩,⟨Z554,(R Z1840 u44 44),(R u57 Z3124 57),Z4058⟩,⟨Z989,Z2049,Z3563,(R Z4136 u48 48)⟩,⟨Z1215,(R Z2380 u78 78),Z3792,Z1215⟩⟩,⟨⟨(R u12 Z161 12),(R Z1656 u80 80),(R u63 Z2815 63),Z4002⟩,⟨(R u14 Z677 14),(R u101 Z1891 101),Z3301,(R (R Z4076 u32 32) u60 60)⟩,⟨(R u21 Z1050 21),Z2135,Z3632,Z4158⟩,⟨Z1288,(R u57 Z2490 57),Z3866,Z1288⟩⟩,⟨⟨(R Z401 u80 80),Z1732,Z2906,Z4023⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1936 101),Z3325,(R Z4098 u60 60)⟩,⟨(R u85 Z1104 85),(R (R Z2219 u105 105) u123 123),Z3694,(R u85 Z1104 85)⟩,⟨Z1373,(R (R Z2646 u113 113) u123 123),(R (R Z3897 u8 8) u15 15),Z1373⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1475 85),Z2695,(R Z3964 u15 15)⟩,⟨(R (R Z508 u76 76) u78 78),Z1796,(R u122 (R u121 Z2981 121) 122),Z4045⟩,⟨Z957,(R u101 Z1998 101),Z3508,Z4122⟩,⟨(R u85 Z1166 85),(R (R Z2325 u105 105) u125 125),Z3774,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u63 Z1571 63),Z2771,Z3984⟩,⟨Z558,Z1850,(R (R Z3179 u58 58) u64 64),Z4063⟩,⟨(R (R Z1011 u28 28) u52 52),Z2054,Z3569,Z4141⟩,⟨Z1219,Z2409,Z3825,Z1219⟩⟩,⟨⟨(R Z192 u76 76),(R u37 (R u1 Z1672 1) 37),Z2838,Z4008⟩,⟨(R u14 Z696 14),(R u101 (R Z1904 u69 69) 101),Z3306,Z4081⟩,⟨(R u85 Z1066 85),(R Z2142 u58 58),Z3652,(R Z4165 u60 60)⟩,⟨(R (R Z1311 u28 28) u58 58),(R (R Z2563 u52 52) u58 58),Z3875,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u1 Z408 1),Z1749,Z2911,Z4027⟩,⟨Z898,(R u101 Z1941 101),Z3333,Z4104⟩,⟨(R u85 Z1111 85),Z2251,Z3712,(R u85 Z1111 85)⟩,⟨(R (R Z1390 u89 89) u123 123),Z2677,(R Z3901 u8 8),(R (R Z1390 u89 89) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
