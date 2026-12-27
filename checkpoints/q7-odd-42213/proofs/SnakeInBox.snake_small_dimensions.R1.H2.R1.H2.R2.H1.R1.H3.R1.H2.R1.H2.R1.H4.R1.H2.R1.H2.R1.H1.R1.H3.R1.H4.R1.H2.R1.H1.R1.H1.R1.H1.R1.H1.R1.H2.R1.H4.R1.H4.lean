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
private def s2695797 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116561655005256) (lf 57349) (lf 57349)) (lf 1433647) (lf 62127843434569) (lf 1153060608667254972)) (node (lf 756683911430455428) (lf 104465954168998) (lf 8255152219) (lf 3350935)) (node (lf 819742003734659206) (lf 565315) (lf 131407143297191) (lf 11275583528)) (node (lf 88859811084653856798556166) (lf 119310502125705) (lf 62129856897071) (lf 136350717116456))) (node (node (node (lf 1597587) (lf 131955623329876) (lf 1597587) (lf 1597587)) (lf 16040583343) (lf 8855446076609906966728) (lf 141303956250817)) (node (lf 936828446616682632) (lf 1531963) (lf 123709890978005) (lf 3178833)) (node (lf 761883) (lf 97926681115943859833552900) (lf 128108608430249) (lf 16912728188)) (node (lf 26391030841352) (lf 12175328519692063703106) (lf 62129722499121) (lf 138550545711156))) (node (node (node (lf 13221798021) (lf 16644833400) (lf 13221798021) (lf 13221798021)) (lf 132504104607917) (lf 50583239688212) (lf 3326217)) (node (lf 5704425491) (lf 106115557187765) (lf 123710025097375) (lf 3178861)) (node (lf 811043) (lf 56630151028807) (lf 893035) (lf 14228414548)) (node (lf 8560118009301034107016) (lf 7315497029) (lf 1007667) (lf 1597632))) (node (node (node (lf 13356032135) (lf 16644923512) (lf 13356032135) (lf 13356032135)) (lf 32988906012692) (lf 122060220711062) (lf 3326247)) (node (lf 1237015) (lf 105015642808479) (lf 1876069) (lf 1573008)) (node (lf 95119098552453) (lf 7896134315035445444742) (lf 110016824881924623630434348) (lf 16912449571)) (node (lf 1417261) (lf 6375989319) (lf 2039929) (lf 14362001475)))) (node (node (node (node (lf 155655) (lf 126457259802696) (lf 155655) (lf 155655)) (lf 4228243495) (lf 123709085573321) (lf 7449862207)) (node (lf 900812294115631236) (lf 106115288719541) (lf 4501428942933745877018) (lf 3293509)) (node (lf 1543675913) (lf 1614019) (lf 127558852591782) (lf 1294403)) (node (lf 100616656707719) (lf 119311039013001) (lf 7449927727) (lf 12080144436))) (node (node (node (lf 2483101701) (lf 125358687682646) (lf 2483101701) (lf 2483101701)) (lf 62125695688745) (lf 5704933395) (lf 3162371)) (node (lf 936845489248239752) (lf 12819341499) (lf 139103322218701) (lf 3162451)) (node (lf 761917) (lf 125908377215173) (lf 136904835899593) (lf 12080930868)) (node (lf 101716705222823) (lf 1925325) (lf 62129655382064) (lf 109963377180726))) (node (node (node (lf 4764803079) (lf 15772450916) (lf 4764803079) (lf 4764803079)) (lf 132504104607889) (lf 52232641372183) (lf 3293463)) (node (lf 3556941829) (lf 139101174472877) (lf 1004422578034032798) (lf 3211631)) (node (lf 29140078370853) (lf 56630687948871) (lf 1941739) (lf 1835171)) (node (lf 876603) (lf 15906513101) (lf 67076786634802) (lf 1835200))) (node (node (node (lf 4899020807) (lf 138554572243056) (lf 4899020807) (lf 4899020807)) (lf 1499191) (lf 123709622509769) (lf 3260715)) (node (lf 5838659591) (lf 106115691389105) (lf 59380406698052) (lf 14228258900)) (node (lf 6641602578041397330052) (lf 1646665) (lf 132507057823917) (lf 12886278184)) (node (lf 4094009381) (lf 7449731087) (lf 1153058409375531192) (lf 15301640259)))) (node (node (node (node (lf 1106053) (lf 136352864600136) (lf 1106053) (lf 1106053)) (lf 7449600047) (lf 123709085556937) (lf 7382745150)) (node (lf 112161729912964) (lf 136901614297257) (lf 1810525) (lf 3293511)) (node (lf 1269787) (lf 55530505183301) (lf 136904835916005) (lf 14362591318)) (node (lf 127005875298439) (lf 8560226109437932765320) (lf 131407143362735) (lf 117659824472116))) (node (node (node (lf 4630814725) (lf 131955757547606) (lf 4630814725) (lf 4630814725)) (lf 106114751783081) (lf 102157552558725185994768402) (lf 3252619)) (node (lf 3422740499) (lf 1548349) (lf 1826911) (lf 3244383)) (node (lf 999886538786652302) (lf 117111747289221) (lf 136905372803241) (lf 1573027)) (node (lf 101716168319113) (lf 1794243) (lf 141303419314353) (lf 125356540198966))) (node (node (node (lf 9597689991) (lf 15435915366) (lf 9597689991) (lf 9597689991)) (lf 3557187603) (lf 51682885550102) (lf 3227941)) (node (lf 5704425477) (lf 4228309039) (lf 9445746397716005191888) (lf 3187075)) (node (lf 55528894308389) (lf 98531217821735768159698950) (lf 62129722662989) (lf 15436374118)) (node (lf 1532077) (lf 15906611405) (lf 2039989) (lf 1925312))) (node (node (lf 4899282953) (lf 34088551858198) (lf 136904298930377) (lf 3211569)) (node (lf 10256777044238822162438) (lf 141300197695665) (lf 1062977070777794724) (lf 15436218470)) (node (lf 30239724216359) (lf 43985364631620) (lf 139104127590605) (lf 116559507521576)) (node (lf 12685025453) (lf 16040730831) (lf 1007707) (lf 1925187)))) (node (node (node (node (lf 1204359) (lf 125358553464916) (lf 1204359) (lf 1204359)) (lf 16040468655) (lf 132506252353737) (lf 141304224686305)) (node (lf 113811198828687) (lf 136902151184553) (lf 68725718556749) (lf 3244363)) (node (lf 120409073868947) (lf 55531042086981) (lf 132506789404873) (lf 1294443)) (node (lf 26940786663461) (lf 647245) (lf 1076488969238724782) (lf 12080472116))) (node (node (node (lf 13221568645) (lf 15436873830) (lf 13221568645) (lf 13221568645)) (lf 132503030849681) (lf 50583239802948) (lf 3326211)) (node (lf 10403111059) (lf 4094074925) (lf 123710025195735) (lf 3162467)) (node (lf 1335331) (lf 8412670170696942895236) (lf 9150666052579048063144) (lf 1597603)) (node (lf 8560118009301034123428) (lf 5436448837) (lf 9445818464106941382832) (lf 131953610063926))) (node (node (node (lf 11208351879) (lf 138553901154406) (lf 11208351879) (lf 11208351879)) (lf 1482805) (lf 122060287959238) (lf 3211559)) (node (lf 117110136283269) (lf 106115691372719) (lf 1153045214564909264) (lf 1335440)) (node (lf 88253503491431971867082756) (lf 118210990497927) (lf 62129722466349) (lf 1925283)) (node (lf 1925295) (lf 1695823) (lf 1876181) (lf 13422362691))) (node (node (lf 92918464454789) (lf 105015777091735) (lf 1117015867454554312) (lf 3244351)) (node (lf 100615985488007) (lf 1153027620231151792) (lf 60480052543558) (lf 16644178040)) (node (lf 56627600613383) (lf 43985364615176) (lf 9298226494919463764140) (lf 126455112319016)) (node (lf 12684992653) (lf 16040845519) (lf 68727664902236) (lf 16643981379))))) (node (node (node (node (node (lf 155653) (lf 117661166649416) (lf 155653) (lf 155653)) (lf 3288719399) (lf 62127843418185) (lf 8255299679)) (node (lf 900799099506311300) (lf 104465954168982) (lf 6376087635) (lf 3178821)) (node (lf 963857191810515078) (lf 581699) (lf 130857454854342) (lf 12080889908)) (node (lf 88859811120685952352403462) (lf 128106595147913) (lf 7584211023) (lf 138549740404776))) (node (node (node (lf 873787397950718084) (lf 136353669906516) (lf 873787397950718084) (lf 873787397950718084)) (lf 16040452239) (lf 8855378520966094717072) (lf 141303956119745)) (node (lf 7674638247921714299016) (lf 4228358203) (lf 139103322218715) (lf 3211601)) (node (lf 4093861909) (lf 117111747322053) (lf 136905372803301) (lf 11274616867)) (node (lf 26391030824968) (lf 1695949) (lf 62129789829200) (lf 12886392886))) (node (node (node (lf 7231862348606289805445) (lf 16913268860) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 106114751733905) (lf 990910679573102740) (lf 3293453)) (node (lf 46732801122323) (lf 139101174472891) (lf 122610245099679) (lf 3244397)) (node (lf 1351843) (lf 56630687899719) (lf 909419) (lf 14362001443)) (node (lf 385069) (lf 7315628109) (lf 811091) (lf 13423345736))) (node (node (node (lf 7305658333200028598407) (lf 16912449643) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 29140413874196) (lf 123709622509781) (lf 3162411)) (node (lf 3691175955) (lf 864796144299327662) (lf 59930162520101) (lf 1179715)) (node (lf 125905692598437) (lf 8486430125394151096454) (lf 110016824868412175078228012) (lf 16912769148)) (node (lf 3288703013) (lf 7449731143) (lf 17249018089) (lf 14362894422)))) (node (node (node (node (lf 286727) (lf 13422649416) (lf 286727) (lf 286727)) (lf 3154436111) (lf 132506252353743) (lf 8188182622)) (node (lf 1207006484530044932) (lf 101717107974313) (lf 14967087323) (lf 3342661)) (node (lf 188425) (lf 1630403) (lf 1071984270166769830) (lf 1597598)) (node (lf 127005875314855) (lf 128107668906121) (lf 110620845065368920025317422) (lf 13087703092))) (node (node (node (lf 4630585349) (lf 126458199326806) (lf 4630585349) (lf 4630585349)) (lf 62125695672361) (lf 6107619411) (lf 3187075)) (node (lf 1204243) (lf 12685107355) (lf 9298167940976811344076) (lf 3277139)) (node (lf 414364152811913228) (lf 117111478853765) (lf 136904835899561) (lf 12214255651)) (node (lf 128104984289447) (lf 1695939) (lf 141303419347177) (lf 116560447045686))) (node (node (node (lf 2617434119) (lf 131956697071716) (lf 2617434119) (lf 2617434119)) (lf 8855234388183685070992) (lf 51682885648454) (lf 3326231)) (node (lf 5704425477) (lf 1135011022429913260) (lf 123710025212113) (lf 3285391)) (node (lf 24741763391493) (lf 56630687883271) (lf 1958123) (lf 15301640227)) (node (lf 10994736881380318609442) (lf 14832738501) (lf 2072825) (lf 15302393956))) (node (node (node (lf 40134925950983) (lf 138555109113976) (lf 40134925950983) (lf 40134925950983)) (lf 34638307680295) (lf 136904298930391) (lf 3309867)) (node (lf 5838921751) (lf 141300197744817) (lf 59380406698020) (lf 14362476630)) (node (lf 8412526040113757855906) (lf 44535120453701) (lf 139104396091597) (lf 11274838056)) (node (lf 7315234853) (lf 4058707078566841466894) (lf 1024123) (lf 15302418532)))) (node (node (node (node (lf 1204357) (lf 138551887888456) (lf 1204357) (lf 1204357)) (lf 4058562945784431820814) (lf 132505178579145) (lf 67077592039486)) (node (lf 87420906365063) (lf 106115288703145) (lf 68725718605909) (lf 3342663)) (node (lf 102815008776339) (lf 55531042054213) (lf 128108608659657) (lf 1835166)) (node (lf 6715398561535624495238) (lf 8560262138234951729288) (lf 1080995317913796814) (lf 15033860148))) (node (node (node (lf 9463472261) (lf 136353804124246) (lf 9463472261) (lf 9463472261)) (lf 97318524493969) (lf 1744981) (lf 3260675)) (node (lf 3025491222364862709779) (lf 4094124085) (lf 6376087639) (lf 3293535)) (node (lf 999903581552459926) (lf 8412670172896167502018) (lf 132506789159081) (lf 548899)) (node (lf 128105521225897) (lf 1925339) (lf 9445818464107210014928) (lf 126456051843126))) (node (node (node (lf 10134560903) (lf 15772467302) (lf 10134560903) (lf 10134560903)) (lf 3959873587) (lf 122610110881991) (lf 3309861)) (node (lf 5704687637) (lf 1432179320012849198) (lf 1013431976714764496) (lf 3219847)) (node (lf 55528088969221) (lf 118211393167559) (lf 62129722662957) (lf 876579)) (node (lf 1925293) (lf 14832738445) (lf 2072805) (lf 16107700336))) (node (node (lf 9740205152082650513412) (lf 30239925518358) (lf 1008925627905638600) (lf 3277107)) (node (lf 100615985488019) (lf 869299194305118384) (lf 1892455) (lf 1179755)) (node (lf 56628003282983) (lf 360328107062231048) (lf 139104127590573) (lf 117659019165736)) (node (lf 11879686285) (lf 14966972615) (lf 1007675) (lf 1597547)))) (node (node (node (node (lf 1335431) (lf 126458065109076) (lf 1335431) (lf 1335431)) (lf 12819226791) (lf 123709085524113) (lf 141304224686273)) (node (lf 927837190414786694) (lf 864792845495992488) (lf 6241820749) (lf 3260747)) (node (lf 102265185853586) (lf 55531042021381) (lf 132506789404841) (lf 1925278)) (node (lf 22542605918217) (lf 745549) (lf 1974385) (lf 15772057652))) (node (node (node (lf 10000375941) (lf 1835115) (lf 10000375941) (lf 10000375941)) (lf 106114751766697) (lf 50583239802900) (lf 3350935)) (node (lf 1220629) (lf 68723570810925) (lf 123710025195679) (lf 3195235)) (node (lf 303139) (lf 8412670172895966150788) (lf 9150666052579047833768) (lf 13422362659)) (node (lf 8560081976655523119240) (lf 6241787981) (lf 9445818463007429755056) (lf 136351656640566))) (node (node (node (lf 13355835527) (lf 16107044971) (lf 13355835527) (lf 13355835527)) (lf 33538661834789) (lf 999917878962077846) (lf 3227943)) (node (lf 98966046916740) (lf 106115691372703) (lf 1153045214430691536) (lf 11275468840)) (node (lf 88255274378863047984037892) (lf 127007083520135) (lf 68726792429645) (lf 16107044899)) (node (lf 1532067) (lf 5436465223) (lf 1876149) (lf 13423370312))) (node (node (lf 110510650499205) (lf 101717107859607) (lf 1794139) (lf 3277119)) (node (lf 118208171532423) (lf 1153027620231119024) (lf 60480052543526) (lf 16912613500)) (node (lf 56628540203047) (lf 119310502125765) (lf 1957999) (lf 11275165736)) (node (lf 15906349229) (lf 16040714383) (lf 68727664902204) (lf 16644595832))))) (node (node (node (node (node (lf 286725) (lf 15034024008) (lf 286725) (lf 286725)) (lf 4228259887) (lf 1513254010252525640) (lf 8255299647)) (node (lf 900812293645844612) (lf 101167352037526) (lf 8255168603) (lf 3195205)) (node (lf 963870385950048390) (lf 680003) (lf 130857454854310) (lf 12215107638)) (node (lf 100617059377319) (lf 114912455598217) (lf 7584210991) (lf 100067638165556))) (node (node (node (lf 1089541) (lf 138552693194836) (lf 1089541) (lf 1089541)) (lf 8781505959783715618958) (lf 5839167571) (lf 141303419248833)) (node (lf 936845489248256140) (lf 4094124083) (lf 123709890928845) (lf 3244369)) (node (lf 499733) (lf 125907840344261) (lf 132506789388489) (lf 11275624488)) (node (lf 97318121824421) (lf 1679555) (lf 62129789829168) (lf 12214362166))) (node (node (node (lf 1543577607) (lf 126459138850916) (lf 1543577607) (lf 1543577607)) (lf 132504104607913) (lf 1761367) (lf 3162391)) (node (lf 434197) (lf 106115557138605) (lf 122609976598687) (lf 3309933)) (node (lf 1368227) (lf 47833655336967) (lf 876643) (lf 14362632278)) (node (lf 483373) (lf 14027432133) (lf 811059) (lf 14228652116))) (node (node (node (lf 1122313) (lf 16913358972) (lf 1122313) (lf 1122313)) (lf 32988905898004) (lf 119311441764553) (lf 3195179)) (node (lf 5838659603) (lf 860289795624386718) (lf 55531981545509) (lf 1597584)) (node (lf 99517145063557) (lf 8486466154191170060422) (lf 139104396091621) (lf 98967321215016)) (node (lf 4094042157) (lf 5302181903) (lf 16712016089) (lf 1835075)))) (node (node (node (node (lf 548871) (lf 15772221512) (lf 548871) (lf 548871)) (lf 7449468967) (lf 123709085573265) (lf 8188182590)) (node (lf 95117487743109) (lf 106115288719529) (lf 14832853147) (lf 3211591)) (node (lf 172041) (lf 1613893) (lf 130857387475110) (lf 13423067208)) (node (lf 127004935774343) (lf 8560262142083443769540) (lf 132507192058063) (lf 109963242962996))) (node (node (node (lf 2483200005) (lf 14362173526) (lf 2483200005) (lf 2483200005)) (lf 1369121227842879528) (lf 5839151123) (lf 3195139)) (node (lf 1543675923) (lf 12819325083) (lf 1135030266232520908) (lf 3342675)) (node (lf 105014032031895) (lf 125907571875973) (lf 128108474212521) (lf 12215148598)) (node (lf 101716168335497) (lf 1794255) (lf 132507057856721) (lf 117659958689846))) (node (node (node (lf 4764917767) (lf 136354743648356) (lf 4764917767) (lf 4764917767)) (lf 3691421747) (lf 51682885648406) (lf 3178789)) (node (lf 5704687637) (lf 1564735) (lf 123709890961617) (lf 3342703)) (node (lf 55528357437477) (lf 98530627489893313900199942) (lf 1941613) (lf 15302156388)) (node (lf 1433773) (lf 15906480325) (lf 2040037) (lf 15436611686))) (node (node (lf 2751537157) (lf 34638307581975) (lf 123709622493385) (lf 3326251)) (node (lf 47832446984211) (lf 106115557171377) (lf 55531914428452) (lf 1835152)) (node (lf 8412526040113556504708) (lf 40136939708425) (lf 139104396091565) (lf 13087604776)) (node (lf 7315365933) (lf 14027448519) (lf 8389615707) (lf 15435874371)))) (node (node (node (node (lf 1335429) (lf 117661971955796) (lf 1335429) (lf 1335429)) (lf 11879702695) (lf 132506252353741) (lf 141304224751841)) (node (lf 96217938927759) (lf 136902151184565) (lf 6241869909) (lf 3162443)) (node (lf 120407194820755) (lf 46734143692805) (lf 128108608659625) (lf 15302115428)) (node (lf 8486285992611741450374) (lf 8560262142083443769480) (lf 1080995317913796782) (lf 125356405981236))) (node (node (node (lf 10000343173) (lf 138552827412566) (lf 10000343173) (lf 10000343173)) (lf 106114751783057) (lf 51132995624981) (lf 3293443)) (node (lf 10134659219) (lf 68723570860085) (lf 6376054863) (lf 3318163)) (node (lf 999903581552459918) (lf 7822338331541218279556) (lf 136904835670185) (lf 1597475)) (node (lf 128105521160329) (lf 1053962173398220994) (lf 9445818464107210014896) (lf 12214689846))) (node (node (node (lf 11208302727) (lf 131956831289446) (lf 11208302727) (lf 11208302727)) (lf 3691405331) (lf 119311441649815) (lf 3326245)) (node (lf 46732801122309) (lf 106115691405495) (lf 1153045214564942040) (lf 1294480)) (node (lf 55528894341157) (lf 127007486189767) (lf 68727060930637) (lf 1925155)) (node (lf 1433763) (lf 15906480269) (lf 2072789) (lf 16644571256))) (node (node (lf 110510650499207) (lf 34088551759894) (lf 1117015867454570708) (lf 3309875)) (node (lf 118208171532435) (lf 9445602264933595545776) (lf 56631493189671) (lf 1925264)) (node (lf 30239321546759) (lf 40136872591368) (lf 139104127393965) (lf 15033761832)) (node (lf 15906250925) (lf 16040714439) (lf 2072701) (lf 16107044931)))) (node (node (node (node (lf 1597575) (lf 14227955796) (lf 1597575) (lf 1597575)) (lf 11745419407) (lf 132505178546321) (lf 141304224555201)) (node (lf 927837191354310790) (lf 1116994424628740264) (lf 8389369941) (lf 3293515)) (node (lf 119859250946194) (lf 97926090784102505085681668) (lf 136904835915977) (lf 16107421808)) (node (lf 26391030841380) (lf 876623) (lf 62129856946257) (lf 131953475846196))) (node (node (node (lf 13221601413) (lf 1925344) (lf 13221601413) (lf 13221601413)) (lf 132503030833321) (lf 46734747664404) (lf 3178761)) (node (lf 172051) (lf 8389107765) (lf 123710025162959) (lf 3309923)) (node (lf 319523) (lf 1630279) (lf 9150666052578913616040) (lf 13423108168)) (node (lf 8560118005452542083208) (lf 7315529805) (lf 1007715) (lf 138550679928886))) (node (node (node (lf 11208417415) (lf 16108052592) (lf 11208417415) (lf 11208417415)) (lf 33538661720085) (lf 122060287959190) (lf 3260711)) (node (lf 116560313360530) (lf 106115691307167) (lf 6913040483) (lf 12080775220)) (node (lf 88255274414894044026257412) (lf 127008023109831) (lf 68726792429613) (lf 16107462768)) (node (lf 1925307) (lf 6376005711) (lf 1745077) (lf 14227767363))) (node (node (lf 110512261111941) (lf 105015642742935) (lf 6376104027) (lf 3309887)) (node (lf 118209782210711) (lf 1153027620096901296) (lf 56631426072614) (lf 1294371)) (node (lf 56628540137479) (lf 128107132035271) (lf 7584211047) (lf 15771959336)) (node (lf 15906218125) (lf 8781650092566125265038) (lf 68727664771132) (lf 16912449603))))) (node (node (node (node (node (lf 548869) (lf 125357748158536) (lf 548869) (lf 548869)) (lf 7449485359) (lf 1513271052884099148) (lf 8255168575)) (node (lf 900812294115631238) (lf 104465886920854) (lf 6376087579) (lf 3227973)) (node (lf 188437) (lf 811075) (lf 1071984270166769830) (lf 1573022)) (node (lf 127005338443943) (lf 128107668971721) (lf 7449927759) (lf 12886376500))) (node (node (node (lf 1409359877) (lf 15034138710) (lf 1409359877) (lf 1409359877)) (lf 1450033) (lf 6107603027) (lf 1157563659344281792)) (node (lf 936845489248256136) (lf 4228341811) (lf 139103322218709) (lf 3342673)) (node (lf 761877) (lf 112713432342661) (lf 132506789388457) (lf 12080021539)) (node (lf 101716168335525) (lf 1794253) (lf 62129789599792) (lf 13087719478))) (node (node (node (lf 2617319431) (lf 15301697636) (lf 2617319431) (lf 2617319431)) (lf 132503030800529) (lf 52232641470535) (lf 3277079)) (node (lf 696341) (lf 139101174472885) (lf 1008928926708908190) (lf 3342701)) (node (lf 1351717) (lf 56629748359175) (lf 1007723) (lf 1835043)) (node (lf 876591) (lf 14832771277) (lf 679987) (lf 14362869846))) (node (node (node (lf 2751537159) (lf 136355548954736) (lf 2751537159) (lf 2751537159)) (lf 846777897163456660) (lf 136903762043093) (lf 3244331)) (node (lf 3691175943) (lf 106115691421873) (lf 59930162274341) (lf 13422952520)) (node (lf 125905424130181) (lf 8486466157489704943750) (lf 132507057823949) (lf 100066832859176)) (node (lf 7315267629) (lf 7449862223) (lf 16711884985) (lf 1835203)))) (node (node (node (node (lf 9518817198302440767492) (lf 131954818023496) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4228243471) (lf 132505178595473) (lf 8188051518)) (node (lf 112161729937549) (lf 136902151184567) (lf 122060556427418) (lf 3227975)) (node (lf 1476558856) (lf 46734412161093) (lf 132506789404901) (lf 14228373588)) (node (lf 127005875364007) (lf 7969930299079227113608) (lf 132507192058031) (lf 116560312827956))) (node (node (node (lf 4630683653) (lf 15772336214) (lf 4630683653) (lf 4630683653)) (lf 1369155862660497452) (lf 6107586579) (lf 3227907)) (node (lf 5570207763) (lf 104466222637210) (lf 1135028616763703500) (lf 3211615)) (node (lf 105014032031887) (lf 125908377247941) (lf 136905372803273) (lf 1572899)) (node (lf 128105521160359) (lf 1925327) (lf 132507057660081) (lf 15033876534))) (node (node (node (lf 4765048839) (lf 138553766936676) (lf 4765048839) (lf 4765048839)) (lf 3959857203) (lf 47834259308566) (lf 3195173)) (node (lf 3556941829) (lf 4228341815) (lf 141302345474257) (lf 3252619)) (node (lf 29139809902597) (lf 98531217785703672605851654) (lf 68727060930661) (lf 15435874339)) (node (lf 1417379) (lf 13758931085) (lf 2040021) (lf 1572971))) (node (node (lf 4899020805) (lf 34088551858214) (lf 136904298930389) (lf 3178801)) (node (lf 47832446984199) (lf 141300197728433) (lf 59380406452260) (lf 15302000740)) (node (lf 1368103) (lf 44535120453641) (lf 132507057627309) (lf 109962437656616)) (node (lf 11879686309) (lf 14966989007) (lf 8389615675) (lf 15436636262)))) (node (node (node (node (lf 1597573) (lf 15034122324) (lf 1597573) (lf 1597573)) (lf 12819243183) (lf 123709085556881) (lf 141304224751809)) (node (lf 113810124972175) (lf 136901614280873) (lf 8389369947) (lf 3195211)) (node (lf 120409073901723) (lf 55530236715013) (lf 136905372803303) (lf 15436333158)) (node (lf 1384489) (lf 8560262142083443753096) (lf 1080995317913600174) (lf 126455917625396))) (node (node (node (lf 11074084997) (lf 15302656100) (lf 11074084997) (lf 11074084997)) (lf 132504104607919) (lf 51132995510293) (lf 3318163)) (node (lf 10403094675) (lf 8389107771) (lf 1576312102422495310) (lf 3342687)) (node (lf 999903581552427150) (lf 8412634141899923931268) (lf 9150666052579048063176) (lf 1335363)) (node (lf 6789194545579406164104) (lf 1679437) (lf 9445818464107209818288) (lf 15772074038))) (node (node (node (lf 13355786375) (lf 136354877866086) (lf 13355786375) (lf 13355786375)) (lf 92484965266054652776169490) (lf 122609976533143) (lf 3162407)) (node (lf 117110136283283) (lf 106115691405471) (lf 1153045214564942032) (lf 1179683)) (node (lf 55528894275589) (lf 127008023060679) (lf 68727060930605) (lf 1335403)) (node (lf 1532079) (lf 8707854109071898083468) (lf 2072757) (lf 16913006716))) (node (node (lf 110512261111943) (lf 105015777091751) (lf 1117012018962530504) (lf 3211583)) (node (lf 118209782145171) (lf 1153027620231151800) (lf 61029808136231) (lf 16107307120)) (node (lf 56628540153895) (lf 43985364631560) (lf 8855504637150434525356) (lf 125355600674856)) (node (lf 12684992677) (lf 13893165199) (lf 68726792364093) (lf 16107724912)))) (node (node (node (node (lf 1335443) (lf 15772319828) (lf 1335443) (lf 1335443)) (lf 16040452263) (lf 132506252353681) (lf 141303956250849)) (node (lf 792713258540826760) (lf 1116998273120764072) (lf 8389369933) (lf 3342667)) (node (lf 499739) (lf 97926681079912863791333380) (lf 136904835915945) (lf 16644292728)) (node (lf 22542538801160) (lf 876635) (lf 62129856946225) (lf 136351522422836))) (node (node (node (lf 11074183301) (lf 16107962480) (lf 11074183301) (lf 11074183301)) (lf 106114751766673) (lf 414377900465750036) (lf 3227913)) (node (lf 3556941843) (lf 8389107757) (lf 123710025162911) (lf 3342691)) (node (lf 417827) (lf 47834058006599) (lf 1925227) (lf 14227767331)) (node (lf 8560118009301034123400) (lf 6241755205) (lf 1007699) (lf 1572931))) (node (node (node (lf 13355901063) (lf 16643981419) (lf 13355901063) (lf 13355901063)) (lf 32988906012708) (lf 118761685827734) (lf 3309863)) (node (lf 116560313360516) (lf 105015911309471) (lf 106993846205060452603936802) (lf 12214992950)) (node (lf 99517413531813) (lf 127008023044231) (lf 110016382146554406048989228) (lf 16644333688)) (node (lf 1053944579064430754) (lf 7449747535) (lf 1135043460841767092) (lf 14228676692))) (node (node (lf 110512261177481) (lf 855785096552431766) (lf 6241869907) (lf 3326271)) (node (lf 118209782145159) (lf 1597507) (lf 60480052314150) (lf 1335454)) (node (lf 88858040197222780681601030) (lf 128107668906183) (lf 62129856897103) (lf 131952670539816)) (node (lf 8707709976289488437388) (lf 1712209) (lf 563017030879117372) (lf 16913031292))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x112a436c3870841 0x17ac307486f8686 0x21ce212844c90e3 0x21d62fc85bf0871) (w 0xcea43bc5bf0c1d 0x98243cc5db0bba 0x21f6126887b819a 0x72c168817104dd)) (q (w 0x18c4326866702b6 0x3c314862f0c56 0x130425d83b490ff 0x220e2e3844c9103) (w 0x10ea442c24d04e1 0xd4c22d4887884a 0x3141304889897a 0x1976365865c9117))) (q (q (w 0x1744446c5d710d5 0x185c30a87c8911f 0x210c31187d68c2f 0xb740ef46178c2e) (w 0x137427c42d785ae 0x224e14c85e89123 0x17a244ac6d30d2d 0x170c27648978a6a)) (q (w 0x1f0c29687ca9133 0xd5c284489b8ed2 0x227e1ab845e913b 0x1172450c5eb0c15) (w 0x16fc30548a3897e 0x10f2453c44b114b 0xd6422d48a9884a 0x22b629785e89157)))) (q (q (q (w 0x98a457c23b03bd 0x82c13748b1849a 0xc8c221420b841e 0x22ce2e587a0841f) (w 0x159430048b58ba2 0x18de31b8648916f 0x208a324c16f04dd 0x1e3a45cc5cb0baa)) (q (w 0x22f62eb88bb8baa 0xe8433586b50d39 0x172c3cf48bf8396 0xfa445348c18bae) (w 0x91417a43e587ca 0x72c31d866c87d3 0xb6c0c4827e8cdb 0x230e2e284ec914f))) (q (q (w 0xe52462c57d0c21 0x192a463c393078a 0x1fec011464b8c76 0x15ac30047fb8ebe) (w 0x232e0c2827e9193 0x6f2466c2450381 0x1802467c143028a 0x170430748d18a9a)) (q (w 0x235625484d091a7 0x72a46bc5c70879 0xfd42cc466b8cd6 0x236e1e685b291b3) (w 0xed246ec18b0509 0x136c1f9848b0796 0x8f42dd48df89b2 0x1c2c01148e18ada))))) (q (q (q (q (w 0xa14396470b8dfe 0x9140df48e3828a 0x17ac2fe48e58a66 0x23a62f585fa91cf) (w 0x1b22475c5c704c1 0x23b62c583a1112a 0x199c477c6cf0c5d 0x23bc34c48f1801e)) (q (w 0x97a477c3a1001e 0x1b3c34c48f3849a 0x23de2de84ea91eb 0x9ba47cc2b10bf5) (w 0x93413748fb8b8a 0x23fe0a884ec91fb 0x4dc09882ad05c5 0x18e631d863885c7))) (q (q (w 0x10e431dc5c309d1 0x240e05c81049203 0x17e2482c1510339 0x170c21e49078bd6) (w 0x242e069843a9213 0x1f0a486c15109dd 0xbe2487c7cb0626 0x7d42d949118562)) (q (w 0x244e2d985790b72 0x245610a81a90325 0x10e248bc07106ed 0x18bc00749198626) (w 0xac443e462f8c62 0x86c10a82f48c63 0x98c2e3843a9237 0x247e1898374923b)))) (q (q (q (w 0x1e52490c07106e9 0x1ea2491c78d0626 0x17e2492c7b10626 0x3343c249278782) (w 0x24ae06384409253 0x1832496c18703bd 0x167c179892f859a 0x3344584931844e)) (q (w 0x23c647881ca9267 0x17e2333c6670395 0x1ea249ac43b0b7e 0x13a249bc76f0316) (w 0x1a641d049398b7a 0x24ee16081de8d33 0x10e449ec5bf0bf9 0x25061898370927f))) (q (q (w 0x98a4a1c0c70875 0x1c436d4945819a 0x18ac314800e928f 0x18ae038819e8c53) (w 0x173445a8151109d 0x89c15882f29293 0x24560a289149297 0x25363e3828f0f59)) (q (w 0x9ca4a7c24d04e5 0x67a4a8c44f0b8e 0x17042fe495382a2 0x254a4abc26112ab) (w 0x240c09b495980e2 0x62c3b44903826a 0x17ac2ff495b8f46 0x257615e887a8bff)))))) (q (q (q (q (q (w 0x17e205bc0b70261 0x12442fc495f8a9e 0x155c15d85fa92c3 0xe8444a86ae92c7) (w 0x259610e809a912b 0x134a49dc2c51275 0xc342214967897e 0xaf424e85fc92d3)) (q (w 0x98c2e284ea92d7 0x25be24e888692db 0x1c40d0497181a6 0x7c00d810292e7) (w 0x113c2e184f892eb 0xbdc11a893a92ef 0x31c4b7497985f6 0x25f624e843a92f7))) (q (q (w 0x182a4bfc095014d 0x106429c49818afa 0x260e234838f0726 0x40e00980110205) (w 0x11624c2c4bd08b1 0x3dc22f49878972 0x262e2de85f89313 0x1c4373498d89d2)) (q (w 0xb1c432893a931f 0x264e487843c9323 0x13ea4cac57d09fd 0x1b4c342499789ba) (w 0x17c03082848d0b 0x266e0a382669333 0x22fa4cec3f50b2d 0x239a4cfc5870b12)))) (q (q (q (w 0x170c27e49a1893a 0x26962be89969347 0x13e24d3c57d09f5 0x15f42d249a98afa) (w 0x26b62de84f89357 0x12a44d7c41109b5 0x1e6c44087029363 0x90416b48818f16)) (q (w 0x13624d9c2f705fa 0x12fc26c49b58816 0x102c25e84d8936f 0x26ee2a785fa9373) (w 0x17a24dec0e10509 0x270630f89bf8a2e 0xb5c4e1c21505f5 0xb5a4e2c2c51276))) (q (q (w 0x271e17b82fd047e 0xb5c11a80950449 0x271c162893b138a 0xb6412081de938b) (w 0x272617b82fd05aa 0x272e0b7833d0a11 0x113a4e6c18f0501 0xd0c22849a39346)) (q (w 0x274616a81de939f 0x99a4e9c46308b9 0x266a4eac035006e 0x1740c9499b8176) (w 0x206a4ebc21b04fa 0x14224ecc8210afa 0xf2426d49db80ae 0x277e1ea809093bb))))) (q (q (q (q (w 0x24ea31cc639001d 0x270c14049e1846e 0xb6449d49c385b2 0x13fa4f1c2fd05f6) (w 0x15342db49e58686 0x27a61ad839493cf 0x27ae0b782cd04fd 0x9fa4f6c2cd0501)) (q (w 0x137427e49ef842a 0x26824f9c34313e3 0xb5c17d49f58562 0xb2416181de93ef) (w 0x27ee069897c93f3 0x27f60e681d70595 0x27be16c89ef05f5 0x22b24ffc2db04fd))) (q (q (w 0x23d434348ad88e2 0x155447ac31f0742 0x27844e44a018a9e 0x90417e49e193c6) (w 0xc4c42749e3858a 0x1644b24a039026 0x275e0a289d692cb 0x164a2ccc54b0b31)) (q (w 0xc2c1b345938a96 0x16562a5859486cf 0xd821b1c30b06c5 0xc2419943618616) (w 0xcee184833a8667 0xcd243cc30910f1 0xc2419b43358612 0xce61848338866f)))) (q (q (q (w 0x64a444c4691111 0x5140ca4193828a 0xd961858364832b 0x15da2cbc54b0b2d) (w 0x15242bc45778a92 0x5a60a181688af3 0x5aa0b6c14302d9 0x152c46c416b8286)) (q (w 0x25262e5894891b3 0x22b24cec54b1339 0x15042b148ad8c3e 0x15862a085608ac7) (w 0x5fa2afc5410abd 0x4f40c1417f827a 0x60609e81808307 0x10c212bc13f04ad))) (q (q (w 0xc041904431860a 0xc7e180831e8643 0xd421a6c3030699 0xc0c1a743518606) (w 0x56609d8158869f 0x162a18ec3010639 0x151426f458b8a86 0x56e09d815a89bf)) (q (w 0x229a0aec13b02b9 0xc2446f48a781f2 0xf9625a83e491bf 0x267a500c5411401) (w 0x4ec43f499f8a86 0x18d631a800e90ff 0x3a316c62d001d 0x198c0e5400f8c66))))))) (q (q (q (q (q (q (w 0x198e33281ca8c67 0x95a0e5c6690395 0x19d412b46658ce6 0x19a634a83a084af) (w 0xe82339c6970741 0x1a741d046758d36 0xe8634f83a08d2b 0x10c234bc6ab0861)) (q (w 0x1aa4218469b8d5a 0x1a7635f84de8863 0x137a34fc6bb09bd 0x1ae426f46a98d7a) (w 0x1916368864489bf 0x18ca32bc6d10cad 0x1b4433446338da2 0x10c636884308cd3))) (q (q (w 0x193a26fc6d109bd 0x1b4c316464f8da6 0x198e36986628c5b 0x1a7a339c6d30ce5) (w 0x1b3c31f469f8da6 0x194636786508c7f 0x1a1a32dc6cf0cb5 0x1b3c34746878d9e)) (q (w 0x3e365800e8d1f 0x19d20e5c6cb0395 0x1ad432146758d96 0x1a2635a86888c87) (w 0x1aca348c6b50d21 0x1ad431a46ab8d6a 0x1a5635a86948c6b 0x195233fc6810cfd)))) (q (q (q (w 0x1a0433046558d02 0x190634086408cc3 0x8a1d5c3ab0045 0x1cd401143098612) (w 0x1ab63f980228d03 0x8a17fc2ff0045 0xe94011430b8616 0xec61d88022874b)) (q (w 0x8a359c76d0045 0x1f6c01146b58fd6 0x1aee3ef80228d73 0x8a35ec7c10045) (w 0x1fdc01146bf8ffe 0x1b3e3f180228d97 0x8a368c7a70045 0x1f9c01146d38fde))) (q (q (w 0x1db63c580228e6b 0xed2011c6e50045 0x1ce41da40218042 0x5e00b83b48dcb) (w 0x1b9200ec01d0769 0x4e434043b58eb2 0x1ab63ab86ac8d03 0x229a17fc73705fd)) (q (w 0x50434e46e5851a 0x1aa60a086a88d3b 0x1a7a26fc14109bd 0x1c94359469f8282) (w 0x1ad63a686b48d67 0x1aea35cc73d0d71 0x1cc435e46bb8e82 0x1afe3b186be8d7b))))) (q (q (q (q (w 0x1b3a365c75d0d95 0x1cb436846cf8e8a 0x1b4e3a886d28da3 0x1db239cc7490e69) (w 0x1b6401147598e52 0x1b661808a008047 0x97a3b6c15112d9 0x23c23c5c1511186)) (q (w 0x53c3d3c251049e 0x1fea3e0c26504c2 0x218400b801d0042 0x1f7e0c585088fb7) (w 0x1e5a3f1c24d04c1 0x18ba3f3c78d0686 0x1134228842d068a 0x1e742be87968fd7))) (q (q (w 0x1fce0a8825e8fdf 0xbdc11a823f13a1 0xb6417d47f785fa 0x1fdc4fc82350fff) (w 0x26ec2e087f2914f 0x2746341831c92db 0x23ba4c5c98b09d5 0x13b2500c429084e)) (q (w 0x2ec2e18267028e 0x1182502c4410872 0x235c1304a078962 0x5cc0bc88f09413) (w 0x8fc11a81de91e3 0x2836071862e9417 0x13ea507c2cd05e5 0x284626e857d02ee)))) (q (q (q (w 0x1692509c177132d 0x67250ac5410a86 0x10f250bc13d0276 0x286e1808a19818e) (w 0x191e078800f0c8d 0x287634a86c50ac5 0xe8250fc4270875 0x9541384a218b06)) (q (w 0xb6c1414a2381c6 0xa24513c0fd144b 0x28ae24888d09453 0x13f2516c5c704e1) (w 0x13744d44a2f82ee 0x7401086bc9463 0x17041374a33802e 0x1c41898378946b))) (q (q (w 0x28e6248843a946f 0x19fc51dc5f305a5 0x28fe14482f2947b 0x28fa520c2890505) (w 0x150c2d14a3f85b6 0x13ac3a54a438a82 0x2832522c13b0282 0x3f43834a0d81ce)) (q (w 0x22ae07d88aa948f 0x1ff4524c54f09d1 0x292e18083070fd2 0x15042a385fb10c5) (w 0x293e2f589ba949b 0x17e2528c8251032 0x17bc2fe4a538a8e 0x241a52bc2b714ab)))))) (q (q (q (q (q (w 0x153c4834a598aae 0x814103860c94b7 0xc14180843894bb 0x814103861094bf) (w 0x19a4360856094c3 0x28d452e4a638a82 0x19ba51ac2050406 0x1a82117c22f0c66)) (q (w 0xb3c1374a658cd2 0x29a61ab845894cf 0x2482533c25314cd 0x13aa535c3030602) (w 0x8141374a6d8a8a 0x294e2a08a5294df 0x29c62ad83191201 0x26362ad83b91319))) (q (q (w 0x13aa539c04d09f9 0xc645004a7589ba 0x29de52f843b0882 0x29ca53cc3e709f1) (w 0x17141384a738096 0x29f61dc831c94f7 0x298a53fc4dd09d1 0x2bc2184a818786)) (q (w 0x67a057c43508fe 0x15b416b443184da 0x151c2a1860a886b 0x2a162f9860e9507) (w 0x2092543c3c309d1 0xd5c2814a898bba 0x2a3620e83909517 0x17ea536c54114d9)))) (q (q (q (w 0x17ea547c55d03ca 0x63c1434a919272 0x2a56016819e9527 0x5c010801d0d69) (w 0x54c03681a2952f 0x2a6e232889e9533 0x2a2254ec19b04e5 0x1d8c4c84a898bae)) (q (w 0x1842304991858e 0x1f445194a9f850e 0xee41de89009467 0x15042a284e89543) (w 0x2a962f9860c9547 0x2a9e04b840f0149 0x21d2554c0210615 0x157a555c3b9077a))) (q (q (w 0x162a556c6950d8a 0x1a3c34c4aaf8d9a 0x2ace2a685ba9563 0x10d617c84350b75) (w 0x8400b801d0d9d 0x3fc22f4ab5905e 0x109c21c4ab786b2 0x2aee18b83749573)) (q (w 0x284a55ec177033d 0xbe255fc2750c12 0x107421a4ac18492 0x13f220ec61b0492) (w 0x5dc26e8a1307c6 0x2b0e2328a68886b 0x2b16070833d08b5 0x142a256c3ad0959))))) (q (q (q (q (w 0x1314519450b8b1e 0x88449d4ac78986 0x25e64e389c512f2 0x2716120823703bd) (w 0x384564c33d08c1 0x2814158893e9597 0x21744bc86f6927f 0xd4c1ac8aa8940b)) (q (w 0x8400e86ca9553 0xee42744acd90ba 0x35e06b830a959f 0xe4a568c327072d) (w 0x64a463c8c70676 0x2b4e2848503043e 0xe61ca80390719 0xe3a56ac33b0719))) (q (q (w 0x6642d24ad780a6 0x116a56cc4eb132e 0x29256dc35901fe 0x2b6256ec239012a) (w 0x165a56cc4dd0afa 0x31c4be4adf87e2 0xc442ad84e895c3 0x297e52f87dc95c7)) (q (w 0xd32572c65102b1 0x1a243624ae7809e 0x2bae0be827295d3 0x19ac3338635141a) (w 0xf7c1ed84f895db 0xc041b887d895df 0xcc0524af18606 0x6141404af3814e)))) (q (q (q (w 0xc6c065844095eb 0x2be6360855e95ef 0x24257dc6210bd1 0xce05280a70066) (w 0x136257ec0e104fd 0x2c062608aff8812 0x7cc01d83d30121 0xd9a050c0a1014e)) (q (w 0x153c2d241f387e6 0x27e44e287fe9607 0x24fa582c9c90586 0x170c21f493f8626) (w 0x2c261a1891e960f 0x276a585c05706c5 0x159c2dd405580aa 0x2c1630d8b0493b7))) (q (q (w 0x2c362bf834109f1 0x2c3e3148683063d 0x2c4607980f90d65 0x652589c3131255) (w 0x160c3054b1580ba 0x298e0f58a62962f 0x1fac07280e90c71 0xfaa58cc6990742)) (q (w 0x160c19f83e587ca 0x17a42e7847287d7 0x2c6e328869888e7 0x169a58ec31309d9) (w 0x8540ca4b1f87fe 0x2c862538600842b 0x2c4a591c4190b75 0x18ec21e4b25893a)))))))) (q (q (q (q (q (q (q (w 0x2ca61898440964f 0x1362595c5eb0c19 0x2cbe2348b2d8832 0x2cc623e84830875) (w 0x2cce09e813f04dd 0xc0c59ac0eb089d 0x33421e4b37860a 0x2cee18083051673)) (q (w 0x2cf618083051431 0x135259fc5eb0b91 0xffc1b94b418c46 0xc04181837486e7) (w 0x2d1659b87e09687 0x2d1e3ee8b3b0f11 0x2d125a4c0d31151 0x11a42684b4b88c6))) (q (q (w 0xc042744b4d8832 0x107c26b4b4f860e 0x140a5a9c61916a3 0x26409b4b5586aa) (w 0x2d661ff84d296af 0x2d6e1828303089d 0x135c5aec3ff06e1 0x8400b82fe96bf)) (q (w 0x23fa5b1c40b16c3 0x135a5b2c3070602 0x10545b14b678c4a 0x2d5e2608b5696c7) (w 0x1f8c15e85d50ff9 0xe456a4b69818a 0x118c50c87dc95ab 0x13c250cc301060a)))) (q (q (q (w 0x2cf43ee4b6b8652 0x2dbe047804296db 0x117a5b8c40d09b1 0x228a1f9c45d07e6) (w 0x1fc45b148a388d6 0x2dce16682fa96c7 0x17443c4824d0b91 0x2dd62f58307060a)) (q (w 0xc0c2358b350fc1 0x188c3df4b77860a 0x116402f845c96f3 0x2bc61ff8af096f7) (w 0x173c2e68055118d 0x231e008851d06b6 0x26a618383031351 0x1fb25aecb5d09b5))) (q (q (w 0x17041384b7d89fa 0x2e0615e826096ff 0x22aa4eec9dd0c01 0x9345c048ab897e) (w 0x2e0e2be8b2a9703 0x11da5a2c4691689 0x2d143d24a199432 0x17845a58a18968b)) (q (w 0x1efa50ccb450f4a 0x2d8a5a2c4db0c4a 0x10645784b4b803a 0x2d82578ca19168a) (w 0x1fc45a54b45803a 0x2d125a5c3c70816 0x12c422587e11372 0x12842528b4b09b2))))) (q (q (q (q (w 0xc0c3df862514be 0x124450c83050fe2 0x1fc45a24a1995e2 0x2bc626084d294bf) (w 0x292a5a2c4b9091d 0x28643fa85d70bb6 0x1e245b48b471433 0x10fa50cc7a51432)) (q (w 0x124425287dd018e 0x2de4180830509b6 0x2d1e0ae81a2887f 0x10fe50c843f0ff1) (w 0x1c225a5c4bb0e11 0x13645a58a5f0982 0x28643fc8b79087e 0x297c20686e2887f))) (q (q (w 0x2576126895c96c3 0x28643fc8b750f49 0x13542518b6096c7 0x2d8c3fe8615087e) (w 0x297a5b0ca190ff2 0x10fc5b083ef1696 0x2d2e2f5896a94bf 0x10fc52f84170dc5)) (q (w 0x1e9450c87f916ee 0x29ac3ec443f8fca 0x1e96126888a8dc7 0xe5a3fcc2bd11cd) (w 0x62c0de4a198832 0x2d861ff84d694bf 0x2df245bc619116d 0xc1c181816f0316)))) (q (q (q (w 0x26a43fa4b63887e 0x2dd623687e496d3 0x38413f82db0e11 0xc14181844f16c6) (w 0x1f925b1c43f051a 0x1dac5b187e108c6 0x1f62535c7bf14d6 0x29ae5b68a6b16ea)) (q (w 0xcea5b1c07b071d 0x2db61c68039079a 0x1aea5bac88304e5 0x207c00e80170042) (w 0x2de610c859696ef 0x113a118c231115d 0x15c1b348af884a 0x2df61c6839707ea))) (q (q (w 0x2e161e1847d0741 0x2e1e16782d1117d 0x13e427e820d02fd 0x17e41df83709713) (w 0x2da5c5c5550806 0x128c5a240b7816a 0x2e36156811c968b 0x2e3e075888304e1)) (q (w 0x2b3642e80171599 0x17ec01686391709 0x2e1612f85fd04c2 0x2e4601f8035036d) (w 0x4c23d3c7a704c1 0x14543ef4131971a 0x9cc027844e971b 0xf6c1a74b9381de)))))) (q (q (q (q (q (w 0x1cbc16d86fc972b 0x1a0407c86fc972f 0x2bd616c8af48dfb 0x269e3ad89a70e9d) (w 0x50409e85250a26 0x2e6e24888e69733 0x18ae09d813d0c55 0x1c8c28a8527134d)) (q (w 0x4f45cc873b0c56 0xc344c149a78282 0x67c19e874700ca 0x1464391874f09fa) (w 0x153c39d875b0a66 0x1d2c52284ed0626 0x17242128743134e 0x50409d813f027a))) (q (q (w 0x177439f49838bd6 0x260e2e88983134f 0x2c720c4c1890d01 0x1b5a5ccc1410276) (w 0x1d5409c861d114e 0x260c3b08289173b 0xa0a4c1c72f0e8e 0x6f25cbc28b172e)) (q (w 0x9f437e8165006a 0x9f605a828b1306 0x176c3a5854f1315 0x9143b0875b093a) (w 0x1cfc0e0872f0bae 0x1a042ee8165006a 0x2d413e828100ba 0xa2c4c1813b172e)))) (q (q (q (w 0x1d842128b3e84fb 0x4fc2ee85d70e7e 0x2e40c446818282 0xb5415782830502) (w 0x99c0b2815f03be 0xa2c3aa81391276 0x1cbc57a872f04fa 0x63c28241898516)) (q (w 0x1bf6452844c84fb 0xc3419484ed0e95 0x109439f846d072e 0x1d82194c1410276) (w 0x106c1948b9d167e 0xa243a38141027e 0x1cec03289830e5e 0x4f40cf86d70c56))) (q (q (w 0xca60c487230276 0xc3420d8469072d 0x176c3a584ed0e8e 0x1cec36b83290e86) (w 0x4f40cf80650c56 0x1c8c4c181410276 0xf041b841898312 0x1d2c5cc89a68653)) (q (w 0x61c285462b8bb6 0x624599872a8a17 0x142c49d872f141e 0xd5c3aa8139048a) (w 0x1cec290872f0526 0x153c52241398c56 0x142e2eb87610e96 0x4e609c875b0bb6))))) (q (q (q (q (w 0x89c36b8adf014d 0x87c02a8059142e 0x144c284850315a6 0xd5c0c4875b0a16) (w 0x4e4391862b0e76 0x17ac503860a8a17 0x140c569857b00ba 0x6242eb87610a12)) (q (w 0x142c28c813906ae 0x1d0a09cc62b0e76 0xc7209cc1390d02 0x1a343428673084e) (w 0x13f42ad83e3069a 0x172452284ed09f6 0x1409f813d0bd6 0x1ccc0a0813b0016))) (q (q (w 0x1a042eb87610ea6 0x4e43a785db0e96 0xfd41b040058c56 0x5840e0400b8a0a) (w 0x4f623885e88273 0x15da0a0c2b111a1 0x98a0b0c3d503fa 0x14393813b027e)) (q (w 0x4fe05d89688277 0x136a0c4c23312fd 0x31409d423387de 0x136a002c0050e4e) (w 0x166209dc41908da 0x142e2da85bb07e2 0x16ea315c41f136d 0x2772340c56b082a)))) (q (q (q (w 0xac417b46858952 0x1aa618386a88daf 0x137a34ec3070d39 0xc1c34f44df860e) (w 0x1c8e23488aa8d3f 0x2782393c49914e1 0x150450e472b8512 0x1cce3ae8a048e5f)) (q (w 0x12b239dc61d114d 0x12d41f544ad8746 0x21c008808887d7 0x37400980de810f) (w 0x3761dd8aa08113 0x2aaa06fc3bb1319 0x10041f5473f8932 0x1d0e05a845e87d7))) (q (q (w 0x23fa3a3c1511161 0x291c3d1474b89ba 0x1d4e0ab82628e9f 0x2c3a3aac4251231) (w 0x106c26d475b800a 0x10b4072844e8ec3 0x11da453c343114b 0x22ae26a84d70832)) (q (w 0x182c31a85850cd5 0x98c2e08251049e 0x23fe002855309ce 0x10b430586391441) (w 0x25a600285bf0856 0x25fe15182a504dd 0x81c10288fb09f5 0x260e1a184f891f7))))))) (q (q (q (q (q (q (w 0x3ac087498d89ba 0x27764248a96934f 0x278620c846d09a1 0x23ba502c5c30875) (w 0x21cc22580e50692 0xd0c22748ef800a 0xc442a884e8940f 0x36406b4a178b86)) (q (w 0xe84249843881af 0x36600286390eb6 0x2876076825504e5 0x288624c89270871) (w 0x2dd2522c1e302b9 0x23dc4dd4a7181d6 0x13a40f5856091ef 0x8a54bc5c309da))) (q (q (w 0x1bd400e80170042 0x8ce11984d49543 0x10ec22083151401 0x2aae00285f70aaa) (w 0x2b7e16d828d04fd 0x2c3e101820d0b4d 0x1db258bc5bf162d 0x79c3974b33819a)) (q (w 0x1a5a59fc5a30b4e 0x18422d46978906 0x3d422e4b9780ba 0xd5c4c34b99897e) (w 0x2d8e1958b62973b 0x2e7e2f884b30c15 0xd3a5bfcb7f0c19 0x12d445f4ba18d26)))) (q (q (q (w 0x21ea5d1c0050966 0x144cf487b849e 0x1f0600287c0933f 0x18a2478c00511e1) (w 0x140074629800a 0x18b6002862c801f 0x18e2500c0051401 0x143174639800a)) (q (w 0x18d600286348c5f 0x19b2335c0050cd5 0x14333466d800a 0x18ce00286328ccf) (w 0x72a331c0050cc5 0x143f541cb800a 0x29de0028a768fd7 0x22fa323c0050c8d))) (q (q (w 0x1411748bf800a 0x28360028a0c845f 0x2c62576c00515d9 0x145c34b19800a) (w 0x1e9e00287a6970f 0x228a002c0051709 0xc442744b8581fa 0x197c0c04ba5917e)) (q (w 0x144c5454ba78c6a 0x2eae31a866a9753 0x2eb60c585150a09 0x2ebe41481510ee5) (w 0x18f603986290c79 0x2ec60ad86350ca5 0x2ece333865b02fd 0x8400b801d0e71))))) (q (q (q (q (w 0x18e41d04bb5907a 0x9cc2e284fa976f 0x5ec16888fc9773 0x2ef607b845c9777) (w 0x98a2b2c5650b75 0x5144964bbf82a2 0x9840168bb0925b 0x7d417c4bb184be)) (q (w 0x83447e4bc183f6 0x124c5c388bf1656 0x2f0e15d82b50932 0x160c30583dd0b45) (w 0x12d419f844a978b 0x6341af8508978f 0x2f261878bb6831b 0xcac2218035071d))) (q (q (w 0x2f362e7881e9797 0x2f3e12680eb04e1 0x1edc5e8c2db0e35 0xc4c2e6884897a7) (w 0x11c440680cd087a 0x20f4235882f084a 0x2f362e8879b179a 0x1df42a783131219)) (q (w 0x219440f885d101a 0x277428b851d0a3e 0x17342f485cb0b9e 0xea42e8879b179a) (w 0xbac17483b3075e 0x12440698440979b 0x2f5618985490c02 0x14845458887105d)))) (q (q (q (w 0x54448e4bd78a96 0x2f6e5eb877d17b3 0x15242a584190b65 0xea41d78bb497bb) (w 0x92442e4bdf8766 0x12fc1724be18dea 0x93413880e108ba 0xb340ee81d90f6e)) (q (w 0x1eda5f1cbd105cb 0x2f8c4178bd1179e 0x13c25e8cbdf059a 0x141428181a506f6) (w 0x21225f1c5490a96 0x6740a3815109e2 0x1414281816f06f6 0x1a0a1bdc5490a96))) (q (q (w 0x10dc53e820d0c66 0x13bc2d485a50056 0x262c48281a30eda 0x153c4b682bb056a) (w 0x3345ed468382a2 0x18042ea8491103e 0x277442e868310ca 0x1df41bd85130a32)) (q (w 0x14fc1d983af0752 0x2f5a341c3690a92 0x1754248881f019a 0x135a53ec5490c02) (w 0x1edc24882db0992 0x3345e783ff110e 0x20f4236881f0b52 0x20bc53e88650a9e)))))) (q (q (q (q (q (w 0x2f8c42e8a8b13ba 0x89c34182450a42 0xecc1d783a90a96 0xbac5e882e7059a) (w 0x29f61218aa08d07 0x2f461d483b3075e 0x174c40f8bd513b9 0xecc1d783a90baa)) (q (w 0x1a0c40682e705d6 0x2f5e1248aa097ab 0x2f6e1d983af0752 0x12c42ce896109ad) (w 0xffc2f588711656 0x152c286833d06ee 0x20340d0816f059a 0x2f7c5ed885d00e2))) (q (q (w 0x1a0c40682eb044e 0x2f544328bd10efa 0x25862ec88488d07 0x1e6a5eac1510345) (w 0x140a5efc6830bba 0x2f8e2a5850500c2 0x152c0c889990a19 0x20bc2128b3497cb)) (q (w 0x207c19e835f17cf 0x3ac22f8ab497d3 0x5bc0d589d704ea 0xea42a58be90a1a) (w 0x2f8c16683b3075e 0x21924ebcbe50f6e 0x99c2eb80bb12fa 0x9bc0ce85c7028e)))) (q (q (q (w 0x89c0b781ab0efa 0x11da5f4c7b70f36 0x2fa4286837f06be 0x152c5f18be513ae) (w 0x20f24ebc81f059a 0xc4c49f849116be 0x176c2eb89dd10ca 0xdfc406836108a6)) (q (w 0xcf41d983af0752 0x12445ae883c88a7 0xc4c2eb8865127e 0xea41d985db13ba) (w 0x2d7619e880d075e 0xcf45ae835717cd 0x2f9e0d5819297cb 0x7642a58be50a1a))) (q (q (w 0x2ec4b74be584d2 0x6945458267105e 0x1414281819316ba 0xba40ec854b17ca) (w 0x2f7c40f82e705d6 0x1a0c3cd85d710ca 0x114c28641a584d2 0x64a229c54b0a0a)) (q (w 0x9a40d2845317a2 0x2f7c4eb881f03b2 0x1e6c17482e705d6 0x6965e98bcd0d06) (w 0x114e34c868f069d 0x23f2341c4251215 0x2f644ee49d782ee 0xea430085d30922))))) (q (q (q (q (w 0x2d762a483b3075e 0x2f443be89d717a5 0x275e0d28853059a 0xb34595857d17c1) (w 0x175c43281a510a6 0x2c0a0d2c9d70f36 0x33408749d78afa 0x1eda5e6c0e11607)) (q (w 0x2f4e0b781770502 0x30c3518b310ce5 0xdbc2e180d9080a 0x182c2aa83dd0092) (w 0x17ac2d384ff09f6 0x1fc429f857d1356 0x6840a7886510ba 0x2f4c3cd881f033a))) (q (q (w 0x89c2ed85d90ba6 0x21245ed877d034a 0x299420240d985e2 0x2e7c25a83bd0d47) (w 0x15f44d586fd0b4e 0x2e6a5efc7f10a7e 0x2f9643282f70562 0x5cc01789e511e9)) (q (w 0x221c5cf8ba30872 0x182c3f8853f084a 0x2aaa5f4c57d0bd6 0x68c0bc879b04ba) (w 0x203403889730bb6 0xa8c5f48ab508d2 0x136426b84910bfa 0x155c1ff84b107ba)))) (q (q (q (w 0x26ac2d3860b0aaa 0xea42be85eb1706 0x1fc429f83b3075e 0x207c3be885d1092) (w 0x89c2e98865176a 0x2f6c1d983af0752 0x21242ec80d91092 0x2fa62ab88be81b3)) (q (w 0x29c209ec5290279 0x5dc0d04beb82ee 0xe5419e8a3097db 0x92420d885d0a72) (w 0x19403886f5101a 0x364270877d09e6 0x2f4e5e981a0872b 0x1c440684690729))) (q (q (w 0x2f4c1cac77d0bc2 0x1df40d28227107a 0xea41d783b3156a 0x1e6c0668b5c97a7) (w 0x152459085d7103e 0x544144879a9643 0x2fb40d187b716bb 0x3643be8227072a)) (q (w 0xebc1d98ab5176a 0x24121cacbd30752 0x1edc3cd8bd382ee 0x364113828f052a) (w 0x2c541414bef8efa 0x3f438d4bf18502 0x5bc0bb87b704fe 0x6941138151033a))))))))) (q (q (q (q (q (q (q (q (w 0xecc55a877d01b2 0x21845f783a9075e 0x21842e8879b072a 0x153c5f04395872a) (w 0xa02430c0d914ea 0x6940ec8a41162a 0x182413a4b1589e6 0x2fac0758abe97df)) (q (w 0x1df458a87b702ee 0x217255fc0d9072a 0x1c437a824917be 0x2c561ca877d044e) (w 0x13cc0d281d917e1 0x1edc0bb819c97bf 0x2afc3cd815117be 0x2afe3be80d9044e))) (q (q (w 0x207c2488109110d 0x21942ea8601162a 0x89c0a881a310c2 0xbc41ca877d0a92) (w 0xe5606c8abf05da 0x1edc0bb89a517c1 0x2afc1ca879b0512 0xea453e877d01b2)) (q (w 0x245206cc3b3075e 0x14141cac5e9051e 0x214c2a588c70a3a 0x544499486181b2) (w 0x173c3cd881f157f 0xecc28889dd0ba2 0x147c3be83af0752 0xa02288c0d910a6)))) (q (q (q (w 0xa3c58ac1a102de 0x69411385110f6e 0x214c28f877d00e2 0x992288c80d01b2) (w 0xe525efc151018a 0xd8441e862308d6 0x1444282850317c6 0x36442983af0a96)) (q (w 0x188c2388860872b 0x13621cac395107a 0x12c41388609163e 0x3ac59a84510b8e) (w 0x90c04d89028a23 0x6941d781d90326 0x16402e813690c3 0x12c438d886100bb))) (q (q (w 0xcf4283816f16ea 0x89c3db80eb0a22 0x3644298a8b105e 0x2f7442e854b034a) (w 0x2774524886490c3 0xe5c2ec84a7061a 0x170c2128065103e 0x1364258844b0342)) (q (w 0x1df4125841b09b6 0x140c0b7818b067a 0x2f7442e88610a0a 0x20bc0ec81d3044e) (w 0x364429854b1516 0x92e1d483af0766 0x2ed2430c33d0a0d 0xea41d783b30496))))) (q (q (q (q (w 0x245c5e8877c8497 0x25cc0b785049207 0x89c37a82430efa 0x2c7e2a580d910a6) (w 0x92e1258bdd901a 0x22bc40f846d1079 0x3845204be181d6 0x207c1bd88af0f36)) (q (w 0x20f40c5846d0efa 0x20bc5f087b70a0a 0x89c19e8bdd1516 0x364429854b034a) (w 0x364429824b0a06 0x12c402e424b8a96 0x6ac5ba81930e36 0x3ac0d281d902de))) (q (q (w 0x364429850d0f6e 0xdee125805d8a96 0x5bc0d589730ef9 0x2ad4234850d101a) (w 0x364429822706f6 0xebc1d9824b0a96 0x18e45d0437b8752 0xecc1bd8bb49743)) (q (w 0x21f21bdc3a9075e 0x1e6c14e881f0dae 0x90c29e85db0bb2 0xdec1bf8bdb0dea) (w 0xe5412581a50f6e 0x176c14e8be486f7 0x90c29e84db0ba6 0x240c1ff837b0dea)))) (q (q (q (w 0xe5412581a5101a 0x129c48388648daf 0x2f5c36b49038922 0x1b5e1d483af0766) (w 0x1464417851110b9 0x89c19e86d706ae 0x1edc12580d910a6 0x12fc38d451186f6)) (q (w 0x14345cb8be68daf 0x144402e8ab50dae 0x152c06c885303b2 0xea41d783b30496) (w 0xebc1d98bb506f6 0xac4527405d8752 0xa242eb82f710ca 0x21744ee89050f36))) (q (q (w 0x1c440685190a26 0x5bc0d5877d0342 0xecc1d783a9044e 0xdee0d280d910a6) (w 0x25a440f85511205 0x114422580e9084a 0x136426d8a990962 0xdfc1be882f13ba)) (q (w 0xebc1d483570a26 0xcf43f8853f0766 0x1e6c5e6881e86ff 0x1c42ed85d9050e) (w 0x21741bf880d0a7a 0xdec286883d044e 0x152c0d280d910a6 0x2c521bdc77d072a)))))) (q (q (q (q (q (w 0x27744c781a316ba 0xdec124850f0a32 0x214c0d282270efa 0xea41d783b301b2) (w 0xecc53e805d0496 0xa0202ec3a9075e 0x92e02e81a505e2 0x16941ef849d14ed)) (q (w 0x2ec40f854f0b52 0x175c13385dd10ca 0x144c4ee89050f36 0x19c0148147101a) (w 0x1df40d0819d12e6 0x89c125816f0356 0x217417882ef0a7e 0x17406c88530b62))) (q (q (w 0x6ae1d483af0766 0x1fc429f84930d45 0x16941ef89350497 0x21942a787270b52) (w 0x17742eb881f06f7 0xea430e8bb486ff 0x27741bd83b3075e 0xdee1d783a90766)) (q (w 0x1d1a1bfc0bb06fd 0x17743cd8511818a 0xecc28989dd0efa 0xdea36bc3af0752) (w 0x144c36b881f018e 0x214c42e822706d2 0x16c40d587b701b2 0xacc333437b80ba)))) (q (q (q (w 0x53c066810f141a 0x176c3cd887d0292 0x14f43f8853f103e 0x1edc2d8897302e2) (w 0x203403881a30356 0x89c1ca805d06f6 0xdec29e85d90efa 0x2f441ca805d0b62)) (q (w 0x14121bdcb1f0357 0x364429854b0356 0x22bc0708282872b 0x2a2c41785d9103e) (w 0x16c62a58503067a 0x924133837f10b9 0x51c0a886f50f36 0x64c2d889dd033a))) (q (q (w 0x1df41ca816f17c6 0xbc417781d9044e 0xdec40681a500ba 0xecc06c88530356) (w 0x254202ec3a9075e 0xcf43db81a581d6 0x1414281816f0316 0x1742a58a8b105e)) (q (w 0x214c0d5837b101a 0x2ea4406405d81b2 0x6ae2eb886481b3 0x2642177c42d0b91) (w 0x2cd21bdc2b11342 0xd821bfc0eb145a 0x198a1cac46b08e2 0x1f421d4c65903d2))))) (q (q (q (q (w 0x974220405d80ba 0x566016815884bb 0x13aa1d7c42b0895 0x23c21d9c1e903da) (w 0x1a4a2d8c24f04a2 0x268a36bc34d0c72 0x199a481c34b01de 0x124c2fc49698ca2)) (q (w 0x1c40d149a38bda 0x29f61668afc945b 0x22fa545c06106c5 0x54453a4afd8b02) (w 0x203258fc54f162b 0x18d432f480d8626 0x25b25c4cb8916bb 0x107c37a496d857a))) (q (q (w 0xac417e46f58b6e 0x2f464b5879a972f 0x22fa5ebc2a3117d 0x17e25edc5530aa2) (w 0x16c1b14bdd8252 0xac4445405b826e 0x2f8e189843c97c3 0x1742a4854b0de9)) (q (w 0x199a37ac85d107a 0x280421d4be5941a 0x2fae127825e97cf 0x20f2533ca67045d) (w 0x21743e886f50c4a 0x217619e89168deb 0x2fce06683131411 0x2fd625f846309a5)))) (q (q (q (w 0x2ae25fbc4b3176d 0x2fee1898bf98926 0xd0c21584b30895 0x101e532840697fb) (w 0x394532c0c1021d 0x54c18d84ec97ff 0x5e41a589f09803 0x301625a83a09807)) (q (w 0x259a603c0cd1411 0x2c5c225496788d2 0x174c4244c0987b6 0xac4062826502a2) (w 0x18740d5879b1642 0x4a44dd4b218bea 0x21942f5854f0bf2 0x1bd441e87d11642))) (q (q (w 0x11a42694c0b8efa 0x22fc2138942981b 0x207c4d082a30bee 0x16a42ab85550bb2) (w 0x161443887f10a7e 0x1bd42f5860b0b06 0x68c038824a9287 0x14fc24988bf03d2)) (q (w 0x17ea125c3bb0fe2 0x1674607c5f90252 0x21942f5860b1286 0x1bd441e87d11642) (w 0x250e60588490efa 0x2cc445f82b510f5 0x207c2ed879b019a 0x155c2aa85850b06))))))) (q (q (q (q (q (q (w 0x14fc2d485a70bb2 0x2192608c6f50fe2 0x20f43e88b211342 0x4340668b469827) (w 0x2ae4598864d005e 0x1fc429f88bf0c66 0x19c0868be6968f 0x2d1c10481a100da)) (q (w 0xa8c2d285570bee 0x1bd43f8853f0c12 0x172421284b6968f 0x19cc15286a90d5e) (w 0x17e423e824b0d2a 0x2d1c59585850b3a 0x1fc429f873f1826 0x212460883dd0bd6))) (q (q (w 0x20f43e88b2110ca 0x176440f424b8dea 0x1df44a1824b0e7f 0x304a125cc0b1092) (w 0x1f445908865168e 0x155439f83dd107a 0x26ac4c085a71706 0x21942f5824b0afa)) (q (w 0x1bd441e87d11642 0x92e60588490efa 0x17ec249849917ad 0x182c2c1859f0bf2) (w 0x17ac3f8853f10e2 0x2d1e0638b309287 0x1fc429f82a3117e 0x2cac2cf8bdc97af)))) (q (q (q (w 0x250c2f589a117ae 0x2c8443282290456 0x2f7637a883d0fa2 0xf84417891701b1) (w 0x17e206cc54b096a 0x2f745f3c5550932 0x21942f5894301b2 0x212441e87d11642)) (q (w 0x214c37a822b0452 0x268206cc8490e7e 0x1f44590886517ae 0x1bd41158229107a) (w 0x1edc514879a9287 0x17140cc8177128a 0xf8441784f909fe 0x1c6c2be8943096a))) (q (q (w 0x21942f589811706 0x1bd441e87d11642 0x15f42d185550e7e 0x1f44590886501b2) (w 0x92c6058849107a 0x303a06cc6f50efa 0x17ac12580d90b42 0x20f43e88b2110ca)) (q (w 0x10ea06cc77d0dea 0x160c2d341238246 0x1c41bc419987ba 0x1cfe10481a08497) (w 0x1df633381750c5d 0x250e2f6847d0bf1 0x2c8607280e90c71 0x17ea5ebc06d0c5d))))) (q (q (q (q (w 0xbea5eec5ef056a 0x36402e8c0b851a 0x1edc488887c981f 0x17543cd881f181e) (w 0xb343e8861d0356 0x199a488c86500ba 0xac43004c0f8b0a 0x234c21d82610922)) (q (w 0x1e6c40f80cd10ee 0x1f4430e81ab0baa 0x219441e85491222 0x304614582829223) (w 0x2602609c1e5117d 0x21c44884c158bd6 0x1f4414682f2982f 0x2eb442489bb0562))) (q (q (w 0x1742a5898110a6 0xb342f586f501b2 0x152e48888711222 0x12642498557170d) (w 0x1fc429f88e70bf6 0x15541d048538bd6 0x10ec2fc866d084e 0x1e6c0668bc30576)) (q (w 0x214c15882f30526 0x36402e87f10a7e 0xb442f586f5059a 0x26ec4b04853859e) (w 0x1e6a5e1c5eb12c3 0xac41798293057a 0x174429881f1786 0x1f4437a82cd01b2)))) (q (q (q (w 0x1bd42f5860b0b06 0x152e2a587b71222 0x305a429c5db1091 0x1874605454b8a96) (w 0x219406c805d0fa2 0xb6c3e84911907a 0x207a488c9110e36 0x18fc0394bc38baa)) (q (w 0x1241df863f8d32 0x221c1f0802b06da 0x22bc59889a71152 0x65c3f8853f018e) (w 0x1edc075854b01b2 0x22a64328bc31222 0x212422084691019 0x18042e9849105ca))) (q (q (w 0x1e6c1268be105f2 0x15243e8861d0356 0x22a441780c700ba 0x24443db883d10ca) (w 0x9c20d5c8651786 0x11c4a842e5941a 0x11da2a4c0eb0092 0x203626b84d50836)) (q (w 0x152c4a1854f10a5 0x6aa41ec6f50356 0x1962424c82f12f6 0x177440f48538cc6) (w 0x21263cd884910cb 0xb2e16d82cb05e5 0x15542fc83bb0b45 0x22a44b18b869153)))))) (q (q (q (q (q (w 0x17ac25a84b30c12 0x6ac2a587f10a7e 0x1ede3db8bcf0dea 0x1f4414682cb0e35) (w 0x36402e81dd03a6 0x212412c81ab0bea 0x74e41788490f6e 0x19ca0ecc1d906f5)) (q (w 0x160c25b86af17ce 0x76417982cd0c1a 0x1743f8853f107a 0x36414986f50a96) (w 0xdc202ec1ab0bd6 0x17443240d987c2 0x1760e987d1088a 0x60206cc3dd01b1))) (q (q (w 0x25840d541d390a6 0x1745e841d98dea 0x7620eec1ab0bd6 0x17ac0ee881f057a) (w 0x17602e879b0356 0x1f020d5c2db1815 0x5fa0ecc2650292 0x5bc13a417f8cc2)) (q (w 0xb2e20f85b683bb 0x26041bdc5bd09f5 0x49c3f1453f8afa 0x1bd60be89028a97) (w 0x1c6e104821109f5 0x169a3cdc3131131 0x3a408747b787c6 0x13c0d047d180ce)))) (q (q (q (w 0x19ca3f8c34f0092 0x112c3f8868d092a 0x1eda3f8ca15084a 0x109422587f107b6) (w 0xc6454384388f6f 0x72433285c88fe3 0xd2453c46658a8e 0xf8c450481f91de)) (q (w 0x20f625a844b105f 0x18bc332881f0d31 0x11d240fc425001e 0x11d61c983910832) (w 0x2c22424c3e1105d 0x1514332485380e2 0x21962f685fc8ccb 0x284c50e8543176d))) (q (q (w 0x29b4339489982ee 0xd3c50e868d0336 0xc6c2a488991742 0x269c59883bf0626) (w 0xf8459b843b087a 0x3ac4398425166a 0x14e629c83909133 0x172412b82a711a5)) (q (w 0x39412c843b0902 0x31c21284dd10e6 0x30043f88635103e 0x39412c842509ba) (w 0x2902457c87301d2 0x1ef43eb872105b6 0x2e841f185d71142 0x112c21e83130636))))) (q (q (q (q (w 0x3a407280e1084a 0x60a457c8af10e6 0x240e0cf81a30406 0x135a457c0c7115d) (w 0x1ebc30e89118836 0x1f5a4a8c7a90dbe 0x189429c496192de 0x1bec421841b09ae)) (q (w 0x175c4b0897d1026 0x2ffc2278065067a 0x1244186881f01ca 0x178421d843d1662) (w 0x22bc25884e104b2 0x30044298c0309e6 0x14e621284dd0fe2 0x14e406084b3103d))) (q (q (w 0x13746018c010fe2 0x14e64578259084a 0x18e43f8c067021d 0x241a7481f9642) (w 0x2c8440f868d089e 0x2625a83a10ce6 0x218a1a7c2cd1655 0xc6c2eb800912de)) (q (w 0x10f459883bf0626 0x14e406384250876 0x31c44c4009915e 0x262128a1b0012) (w 0x14e62eb896f0f05 0x18fa004c0c70012 0xefc189831b0a92 0x10ec21e89a71662)))) (q (q (q (w 0x21cc2128b3507c2 0x71412b463f81d6 0x120448185c902ba 0xcfc58c86590ca6) (w 0x18b431a869d00e2 0x3940758b210eb6 0xefc225830301d2 0x144c0b7850884af)) (q (w 0xac01887c3033e 0xcf43e68257062a 0x1f3c3e584250896 0x149430c85648903) (w 0x106c2028b3f0fa6 0x1f2433486e10d42 0x1f3c3e585f5092a 0x89c27b87c30692))) (q (q (w 0xac018819f0346 0x96424083430eb6 0x10ec1df80e901ca 0x109421e844b0606) (w 0x22843eb456590e6 0xc40cf84f70aca 0x12041a1875b0056 0x21cc07480e504b2)) (q (w 0x10f41df844b0606 0x95a240c4250876 0x394075800f0cca 0x95e225830301d2) (w 0x12022b2c5ef0bf5 0x1c4a240c009018e 0xa2451f82fd0c3a 0xd0c3ad45ef858e)))))))) (q (q (q (q (q (q (q (w 0xc0c07480e504ae 0x27fa12bc3bf0896 0x214e3de87210512 0xc40cf816f12de) (w 0x10f42eb82570056 0x3ac07082590876 0x1204063842510e6 0xf741d044818012)) (q (w 0x3c3ad8665122e 0x39407583011642 0x12d4334400f8892 0x15f459f48998f9e) (w 0x2d4c35087d3080a 0x1f5c37084b51132 0x1244258897d0f92 0xefc00783150602))) (q (q (w 0x2421e8b310fa2 0x1204212843b04b2 0x199425a86728d43 0x1a8448186590cba) (w 0xc407280eb0602 0x10ec1df800f0056 0x242408b310fa2 0x1996212843d04b2)) (q (w 0x25f442985ef12a1 0x68c0b782270cca 0xc540158031033e 0x96407080eb001e) (w 0x120459884b10012 0x10f41df84910fa2 0x216a2f7c4250876 0x101429286658b46)))) (q (q (q (w 0x1a1c20d86a50722 0x211c405883b0de6 0x23d418f85410a86 0xf84032807100da) (w 0x17bc227810f067a 0x2cc41868301077e 0x24212843b087a 0x20ea004c0c70902)) (q (w 0x29140d0448189a6 0xdb43ad45ef833e 0xdb447a46a18056 0x113c08783e10056) (w 0xefc4398b310d4b 0x1bce212843b087a 0x2606380090a71 0x99229cc4f704e9))) (q (q (w 0x226659981510bee 0x1e64417c82f0741 0xb3430948999132 0xf8c4a285c10506) (w 0x1e1c3d183a102a2 0x109422583030f9e 0xefc07580e1092a 0x112c181881f0876)) (q (w 0x109421e887301ca 0x12543e78b18915f 0x1094225833f0606 0x3a407288af0eb6) (w 0xefc225830310e6 0x22be212843b087a 0x1e1c47ac12904c9 0x22bc01884250876))))) (q (q (q (q (w 0x1e1a457c425087a 0x2414f88af019a 0x843ac429f8bc2 0xe44340807b00ea) (w 0x168c3ce82490a32 0x1b7420d84d70976 0x1874186890309ce 0x28ea457c05d0f2e)) (q (w 0x169c308860b14c2 0x106c1c885190f3a 0xf8c45780650dba 0xe845ca879707b2) (w 0x1e84491849511de 0x3ac3cc87030f26 0x19645908693067a 0x394074862d0cee))) (q (q (w 0x1244225830310e6 0x138421d83bf061a 0x22be212843d0626 0x125411488ef0f6d) (w 0x7b412785610cd6 0x5444a282650a82 0x1b1c18988af1666 0xc0c07286351642)) (q (w 0xefc43980e90896 0x1ede212843b087a 0x71c2a182d30c25 0x4a458c887b0a8e) (w 0x95c3ad833f092a 0x18b433b80eb0f6e 0x3a4225830301ca 0x10ec21e83bf10e6)))) (q (q (q (w 0xc0c44c4257884a 0x2282309c493077e 0x1d6c19f8b190a86 0xefc12b84930c26) (w 0x3a4072843b087a 0x112c18188731642 0x124c4174257884a 0x95a309c7990606)) (q (w 0x174c3d04257818e 0x23d4417c7950f6f 0x228427b89029133 0x109422586130cc2) (w 0xf8c45f4613833e 0x22be18188a11506 0x2514132824f0576 0x80c44c84930c26))) (q (q (w 0xc6c018819f0346 0x1b421d843d077e 0x3a414f82570196 0x1094439844b01d6) (w 0x207c60242578012 0x5444a2854104a2 0xc04598829f9666 0x109421d843d077e)) (q (w 0x3c35246138f0e 0x3e18087d10f32 0x245c1ee87cf0741 0x3942248b210eb6) (w 0xefc1808b310fa2 0x1a96212843b087a 0x151c2a282510b91 0x113c08786f30d42)))))) (q (q (q (q (q (w 0x184c00786a50d43 0xefc1808b310fa2 0x95c212843b087a 0x12041d046138012) (w 0x245c23b83ff07ba 0x1124590875b06d2 0x1f44258844501ca 0x10cc00786a10602)) (q (w 0xc042488b310fa2 0x109421d843d077e 0x187448886dc801f 0x12c43c987a11246) (w 0x109421d843d0922 0xa7c2f0800f09c2 0x10f41df83011662 0x178400784250876))) (q (q (w 0x95c004861312de 0x25bc417400f818e 0x1094065843d0636 0x2e8a14fc00f0012) (w 0x13e448144818f9e 0x22fc33183e70cb2 0x184e0cf81a30406 0x1c64350c2db050d)) (q (w 0x79424086130f6a 0x251413285c5049e 0x68c0b78203053e 0xc40708449033e) (w 0x2cc44d3810f077e 0x32c036843b087a 0x95c00780070002 0xcfc1d04007884a)))) (q (q (q (w 0x3a40728b210eb6 0x1c3b4400f8606 0x33424a843a84af 0x2421280070eca) (w 0x27e428c841c853f 0x19ac2d182010efe 0x99443d815509ce 0x1c943bd81290db6)) (q (w 0x174189876f019a 0x2e541f188a10f06 0xa7c47783a10ef2 0x112c21d83bf0ef6) (w 0x39431a82570e02 0x2c84349831301d2 0x1d94066843d0636 0x1dac0048873084a))) (q (q (w 0x12540074257800e 0x22ba007c3bf0ef6 0xaec45088710422 0x93c2e987830926) (w 0x3c018894504ca 0x21cc22582570eee 0x33421d843d077e 0x1c00484250eca)) (q (w 0x43c0248072801f 0xe843208b21089e 0x2cc421d83bf096a 0x33421e83130636) (w 0x1dec3b58073884a 0x3c00380090eca 0x2c8401888f484af 0x3014066876b053f))))) (q (q (q (q (w 0x3c59882570de6 0x10f41df877b0ed6 0x1c3b280cd0876 0xe32004c009084a) (w 0x2eda007c5190832 0x231212bc315067e 0x142220ec53f13d6 0x5140ef44818322)) (q (w 0xa0c14282d505b2 0x9c54a461380ba 0x9c01681a28c83 0x151c2a285c8804f) (w 0x207e32c89028d4b 0x20be1ed83e30b45 0xf8c44cc5f10741 0x68a457c6110c1e))) (q (q (w 0x7b42b048f583ce 0x15860a8876d04ca 0x21fa488c2cf1509 0x25460a8824d0292) (w 0x183a031c09300c5 0x26a049c5f30546 0x102c20f8415003a 0x26e02e84d7026e)) (q (w 0x17224b0c6950d51 0x8a433346a98d52 0x124c34c496f8456 0xad45f549eb8932) (w 0x284e2eb87d693ff 0xd1412b4a1b8f0e 0x186c3e44257861e 0x18bc3614a1d8c32)))) (q (q (q (w 0x28ee0a282808d87 0x29160a482b904c9 0xdd2076c0ed0165 0x13fa536c34500d6) (w 0x15f43544a7982ee 0x18643dc46038c06 0x1740ef46a98f5e 0x237e02e88de83bf)) (q (w 0x24ea16bc05d05ad 0x174489493b80ba 0x26ce02e89b29227 0x2722395c05d0e55) (w 0x1744e349c980ba 0x27de02e89f6938f 0x5a4fcc05d13f1 0x1743fb401780ba))) (q (q (w 0x282e02e8a0a8fef 0x8200ec05d0039 0x1744bc402180ba 0x271602e89c492f3) (w 0x2aa2542c05d1609 0x17439d4a9580ba 0x8c602e82308e77 0x172202ec05d1259)) (q (w 0x7ac0ae426b84d6 0x2aa60f6855e925b 0xbca582c6250e55 0x5c3ac4b09844e) (w 0x8341048b2a9667 0x5c01086d0967f 0x2f0e01086be972b 0x5c010801d0da5))))))) (q (q (q (q (q (q (w 0x1e0cb800697a3 0x6aa5f3c07f071d 0x9345c94beb848a 0x9144f189f69727) (w 0x745994bff8c4a 0x176c3a64b338042 0x1160228376980b 0x1aca605c2c30461)) (q (w 0x8c260bc0170042 0x306617e82f705aa 0xb0c4fc82310ffd 0x4c409b47ff9832) (w 0x306e2e0825e8263 0x2f0a60ec28b0011 0x1e4a5e1c017003a 0x13742764c1f819a))) (q (q (w 0x308e2998b229843 0x309600f80150e15 0x13ba324c6490375 0x25d41424c278a9e) (w 0x3ac3794975828a 0x1b9435f463f8c7e 0x1b963c187210fae 0x77a614cb8d0f99)) (q (w 0x6aa16fc2e105be 0xefc21e4c0b9816 0x307414987a29857 0x1e141468786983b) (w 0x23bc3e64c1d983a 0x109444d85210636 0x3ac439489b8f86 0x30b62f6848891df)))) (q (q (q (w 0x30be20c85330b71 0x30c641c8b8d106d 0x1034619c4171785 0x305e00e8c16986b) (w 0x77a61bc01d1729 0x27bc4fc4c3985aa 0x8240c049ef9832 0x30f60c582809877)) (q (w 0x1ef430980f30dc9 0x57c0b285d70e42 0x2bd43de416584ce 0x5960b282c71322) (w 0x99e134843f0c7d 0x30ba0b2c00702ca 0x2bd6122853316fa 0x1bea5bec5d70f79))) (q (q (w 0x175c3908a3f0486 0x31062eb8762987f 0x214c5c880b50dc9 0xb044c88231030a) (w 0x2df462085d7187e 0x25ec0638165000e 0x31c00382670012 0x99e003863e82cb)) (q (w 0x5964bd81651425 0x1e1431fcc0b1831 0x1c0c30e80c704ce 0x1ca43c987870f42) (w 0x25ec00481650f12 0x10fc063826682cb 0x240b28c1d04d2 0x99e0b7853e82cb))))) (q (q (q (q (w 0xb5a31fc61d0c7d 0x8c44fb46e58476 0x30e2429c2c90586 0xc545e4499185b2) (w 0x30406586389427 0x2e462c2860c96fb 0x2f265c6899d1759 0x302e25d84c11665)) (q (w 0x135a5a4cb4902c9 0x1f5a60cc6190816 0x59260ec6250c32 0x16142d24c3992e2) (w 0x1cc14f86f2987f 0xe8421b8165000e 0xc0425a84b3077e 0x31c44340739692))) (q (q (w 0x125458c429f80e6 0xefc1808315178e 0x20bc5d046f3884a 0x2e343e5831b11fe) (w 0xc040b280e50f9a 0x1094225804d067a 0x1fc37048ff90e6 0x1f4c3e1889b08ea)) (q (w 0xc342f084450866 0x1094225833d0602 0x1c8460e8bea9137 0x2b7c6124b8d90d2) (w 0x18744f7801b028a 0x38444d828d171a 0x226e212844b009a 0x26041d082091479)))) (q (q (q (w 0x23fc46283490a7e 0x2d241df84370602 0x23fe14f84250896 0x27be331867705a5) (w 0x184453081e70be6 0xf8c41785a70c16 0xa3420e845307b6 0x1bcc24a889b11fe)) (q (w 0x21cc070844b009a 0x30e414f8007084a 0x1bce5a483bf0602 0xbd244dc15b04c5) (w 0x27e441f82450c36 0xb6c41c88cb083a 0x1f24146871311ba 0x21cc07087491086))) (q (q (w 0x107614f8c390de6 0xb4a0bfc20902fd 0x19e42e48211049e 0x17c45cf88af0d3a) (w 0x95c1a18b210c5e 0xc0421283150626 0x2e5212bc0e901ca 0x11d425d84c100ee)) (q (w 0x91429988ab0d02 0xac413044758c3a 0x182c2a685c10c02 0x14fa1f1c3e3105e) (w 0x114c1d088c502fe 0x11d43dc849507c6 0x1e8c30e82570f52 0x1c2f084450866)))))) (q (q (q (q (q (w 0x10dc180830d0922 0x30e43de8b49077e 0xcf4439870501d2 0x10940b2841d0896) (w 0x1a0c20e87af053e 0x56a004c00902ca 0xeec1b8417f83d2 0x2403988ee84af)) (q (w 0x260b284251216 0x216c1588b091429 0xa4c2eb8bff149a 0x1c64166883b0f9e) (w 0x150c2a387570c1a 0x1e6400380090ef6 0x13ec42840738012 0x15142a1816f0316))) (q (q (w 0x151c4f6860c82cb 0x1dec3da81650a86 0x151c2e4824d000e 0x2421280730a8a) (w 0x59414687ce82cb 0x10942e4824d0f6a 0x1cc003877b0a8a 0x1422003c0090a8e)) (q (w 0x1412004c51f0016 0x11c444b400b933a 0x596110899c80e7 0xa7e2088327071d) (w 0xe421ddc97d1169 0x12742fc439186ce 0x141220ec54f07c7 0x257c43344378b1e)))) (q (q (q (w 0x210424e875f17fe 0x1c2f5871f0faa 0x11d61e484d688a7 0x114e00384531119) (w 0x114c00385db1099 0x19e62be89ac88a7 0x1a06298861f0bd1 0x13ea341ca5d187d)) (q (w 0x2fa22c0c58102f6 0x174422946f38aaa 0x24008816c88a7 0x31c1dd416d83de) (w 0x109422980070f3e 0x6f40b681be83df 0x61c2cb850282db 0xeee106860c837b))) (q (q (w 0x114e2d483df0b49 0x6d60da81b3014d 0x7bc14982970fa9 0x11c5d34297800e) (w 0x1e7c14c8786905f 0x7be00381ef052e 0xa5e2b3832509e1 0x159e25184a91665)) (q (w 0x21ac446c97103dd 0x1a408748af800e 0x242e1a28bb691ff 0x2822004c18b0011) (w 0x3e435f499d8062 0x124c45f49ad81e6 0x139421e49ed8932 0x223430b886a89cb))))) (q (q (q (q (w 0xbac1404a15800e 0x28f6170828685d7 0x16ea526c41509b5 0x11c45964b098826) (w 0x2db65b68b229693 0x17a25cac88d0fad 0x1540b64bb78a3e 0x147c148818b0012)) (q (w 0x2c1c524416d8b9a 0x50c0a281b8960f 0x2f1e20585988287 0x62c3ef8381037d) (w 0x2fa629585e88703 0x1cc21e85cd1405 0x2e5414c8a15084a 0x7bc066888d115e))) (q (q (w 0x2eaa446c88d1086 0x25a40ad48af82fa 0x2e5630e8840942b 0x3096003888d0faa) (w 0x30e625184a90fb5 0x1c7a52fc52114bd 0x1d7c446828d0c7e 0x1be231fc0070faa)) (q (w 0x12c42228433101a 0x3342128a391082 0x3106094887c911b 0x1eec075888d10e5) (w 0x7bc61288410c7e 0xa4446e463f800e 0x309616b82f6911b 0x214c17e86e505ed)))) (w 0xea61d481808dcb 0x13aa429c14f12a1 0x95182a2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,170161456337575601869779096912309474443270),(3,8120885333),(4,75264155630653003640676486),(5,8855482117501083828390),(7,72846304040972138493558980),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,80274013601924),(19,26391030702085),(25,7674764365755724210318),(28,8560262142083443769477),(34,360328107061862407),(42,127558852092039),(45,569519521055222926080761651350),(46,1040433780048076967),(49,59847953106111429574983815),(57,9445854485755054194857),(67,109962438246537),(68,14228553877),(73,6308732987),(77,42540184482971909164453014456585412758),(80,8154397711225463095432),(87,1751951388109856789),(91,999886538451083406),(107,7859209291242790887558),(108,52232104517700),(110,55531042119757),(111,68726255394893),(118,26297162090371741957390355),(129,117658348609669),(145,414377900465692699),(152,8191336240867049619598),(156,70124486732196270763475077),(157,9445818456959310536905),(158,9445854487955688202424),(159,990910679572062229),(160,1153060607592603709),(161,1044936280432255139),(172,10773132750418941878293),(173,10773348923201055662084),(174,10773348927599370608644),(176,131957302001805),(178,131957435982015),(180,810742502202318980),(181,1026919682631073957),(182,75264155630653003640766633),(191,10773348932546904498180),(192,10847144907794660253702),(193,10847144912193109417990),(196,7674633757517367353480),(198,1044962121572753543),(201,819750800968704134),(202,1035923583082487942),(204,62128782958640),(210,47833453879334),(213,9445602261084499419295),(218,8597119588787312271502),(222,72544109506572728623505575),(229,1806001728584532012),(233,262474118076930293647676858374),(236,262463237818372264576912883718),(238,91813382119446),(239,102266259734690),(247,92914571714612),(249,1035950524204638342),(261,30239925592079),(263,8117540287063462060180),(266,1035925232349929606),(279,4132548085960566751276),(280,869296994543542434),(281,1153045214430691535),(293,43985364615209),(299,418877101442646084),(302,3394583752918373408805),(307,91816805064798),(309,4501446951832817950759),(318,1071984270166646959),(331,8892375604549394178212),(335,68010047270111171421732997),(357,77380144857966263972266129),(363,869299742987010207),(367,860288145685758111),(369,67102467358087024028598414),(370,14647012066189342294020),(373,9482495749782144164006),(375,549493036447842323),(383,80273342496835),(388,887298196832829572),(389,896305396087570564),(398,11953868503918762827780),(399,11953940561512800755716),(400,11953940565911115702276),(404,490936345016475718),(409,1026937276964864197),(410,954875284611965060),(411,1026932878649892996),(412,1026937276696404100),(413,1026937276964839556),(422,12027664488512367419398),(423,12818817134),(424,12027736550504854511622),(432,963883583378350214),(433,1035941177416278150),(434,1035945575462789254),(435,1035945575865442438),(441,941292458993025032),(445,67627347927078),(447,47833453936695),(448,574474001701291445070431912105),(456,4706088545150464936051577227116678),(458,9187491977934352736390),(464,15053020595190753755202),(466,923326993851793540),(468,2150187976193350061137708989063174),(469,932334193106534532),(471,51683154124870),(472,986377388634980484),(473,55531914371117),(474,119860593524899),(477,67074370428967),(497,68727664902229),(498,4058707082415199346758),(500,77380144655278989490192553),(501,62128246087753),(505,118761685901462),(515,33853834064321745236099138),(526,563017031214735445),(536,2324537473809313357832),(538,463926292258414633),(539,1085495069048692902),(543,1491011),(553,62129655373872),(569,77380439978843247753101496),(570,9445800442560935329997),(576,1044962120432017543),(598,138553499295951),(623,213861857525859),(626,3726688205987186515988),(645,77380144848956866029813934),(648,55529028624425),(668,4095641094161963606038),(671,62129319952422),(676,47832446869511),(677,51131317674037),(687,13429734148748914294828),(688,901257829432690471489281269780),(689,13429788191944442740780),(690,68726724984891),(691,9335065932723052249140),(699,1080994217999302828),(700,1135037413527748780),(704,508963389318815791),(709,13503521126143398363182),(713,131957436235982),(714,131957436235950),(715,131957436039342),(716,131407076245678),(728,2150190453584401461496005454520324),(759,88255274414892394825711620),(767,68726725247036),(769,122105677245192745599516722),(777,869295895434592406),(779,17249017980),(788,1751936540138848260),(789,77380144799408473028944017),(790,1769950938648330244),(791,1787965337157812228),(792,103909553528885),(793,1751958533056086060),(794,1823994134176776196),(795,3318039),(796,1842008532686258180),(797,59380406575172),(798,21763099903434936109023236),(799,136350783955029),(800,22542538678277),(801,3318029),(802,3186967),(803,25994340335139282386731012),(804,574457377200217653260549808178),(805,3350807),(807,3219749),(808,3252517),(810,3350821),(811,3186983),(813,3252519),(814,3285287),(816,3350823),(817,1769972931565568044),(818,1080924390957080656),(819,1783483730447679532),(820,14352044320389790793794),(821,1819512527466643500),(822,1842030525603495980),(825,14499618272979467206722),(826,14794766178158820032578),(828,67627549253702),(831,3350847),(832,9187564039927108141225),(833,67077793480751),(834,9445872500154570481852),(835,3252549),(836,3318085),(839,3252551),(840,3318087),(842,14942340130748496445506),(843,14757823148216879308818),(844,14610298737421724516418),(845,15052948535398095282194),(846,224307217989731),(847,216060880781411),(848,869295344537821334),(849,32039854998555396720361538),(850,7181320242),(852,1157564204669861942),(853,3318111),(854,80273342496875),(857,756685010740740136),(858,1026900988382969956),(860,900800198816596040),(861,954843394345042004),(862,105562915258500),(863,1134987379439861884),(865,1643850149081956356),(869,1080944183911415920),(871,963850593599782998),(872,819735405523927094),(873,1035908187637710950),(875,212949263467218831024366600196),(876,309519165997544756919897989124),(881,13422321705),(882,77380587377133458709299359),(889,2535581007852476998544656895000622),(890,56630687752199),(894,60479448473622),(901,86871217586308),(909,56631426015279),(913,1013428127148531847),(915,68726255427661),(917,9445818439364641202338),(919,307042076661112988414421516332),(921,77380107761787543066239088),(922,1008895386771832964),(924,123155101302916),(925,76472859994754360032903313),(927,283753167957860360),(929,972895730300788883),(931,454893802491289620),(933,463926291520200745),(935,118210386124854),(937,454892702778163205),(938,454914145738465353),(940,810728206269186100),(941,247610980104290664207699984388),(944,9445746396616225005713),(950,486444288650321940),(958,17613609726801645310645872814238875652),(965,454900949786730537),(973,454910297179234340),(978,4026982453),(979,2150098844208105591415719610859524),(987,125906161991732),(992,2150098844208105591415721020260358),(1000,47831507435527),(1005,1117012568181407864),(1007,1044962120432017577),(1009,32989040254996),(1011,8486403092793753395252),(1013,119989355976491107170304004),(1015,1080990366486618164),(1016,22541464928263),(1017,454896551270432809),(1019,77378373745326616365777041),(1020,8389361717),(1021,1116972980930379896),(1023,77380587377133459648880802),(1030,633900261816965561004399952017),(1039,118478493701241618152095750),(1047,252559716987521837668862337028),(1054,68725315878991),(1060,8389255239),(1065,2150098843603716500108249126813702),(1070,109406776270889),(1072,1071984270166507591),(1074,68725651497020),(1078,72544146368541726703468748),(1079,463922444504809545),(1080,8389378110),(1081,51682885672982),(1082,563009333223923780),(1083,6308913214),(1084,112163407962244),(1085,46733271195701),(1086,46733271162933),(1087,144296340263207871467024375518977994047492),(1088,1013432525396541492),(1089,51682885394454),(1090,34088551882774),(1091,50583374045204),(1092,1013428127551529110),(1093,4026966066),(1094,1121523313090568342),(1095,12147720312),(1096,60480052568134),(1097,9445854489604351598761),(1098,12950091770787864870978),(1099,9445854480807251869865),(1100,15053097165180512075842),(1101,722987208043732522256977526788),(1102,1044962121573015718),(1103,1040450275608436886),(1104,8389509214),(1105,1121520016703086742),(1106,5839044627),(1107,56630687899667),(1108,563017031214809165),(1109,633900262407274883261902012628),(1110,1121528813467541688),(1111,17614360195764928077432756408097587204),(1112,30240126828564),(1113,136901278269492),(1114,16711122996),(1115,9335137994716412084412),(1116,16979525716),(1117,139100301197364),(1118,16979230772),(1119,262470492037476332793191841836),(1120,16979525684),(1121,55529901023268),(1122,62129319952446),(1123,1121523315305422983),(1124,9445872508950931939516),(1125,7010591510958125162646),(1126,72846340790327503502999688),(1127,1044936279962443912),(1128,1153060607593250925),(1129,6308741171),(1130,77380587521269540660576461),(1131,46733808001044),(1132,131407076188334),(1133,77380144857964063808397509),(1134,1040432681274646678),(1135,9445746394416664862917),(1136,77380587593332631719485609),(1137,101166009729078),(1138,72845197092194933510815880),(1139,8389361724),(1140,8389492796),(1141,45633759518740),(1142,2271904730338006202848682145497134),(1143,51682885673015),(1144,2150190453584585897409895756611588),(1145,32989040255012),(1146,490917101146767368),(1147,4612194984565687156772),(1148,103912238432364),(1149,463901001477644326),(1150,34088551882790),(1151,40133650972679),(1152,486444291267928132),(1153,88859811120683203371794438),(1154,454892702644117542),(1155,8389492828),(1156,54431530385428),(1157,17614096576439607659686152916426702852),(1158,486444289657053225),(1159,1026930679088848965),(1160,6308716599),(1161,633901471333153050184327495884),(1162,833265998501306502),(1163,43985364631593),(1164,454914145604223049),(1165,9445602263833815408807),(1166,414377898519330836),(1167,454910296508121096),(1168,40136872591401),(1169,8412616116498780954676),(1170,8412616117598292582454),(1171,563017029805252677),(1172,819754093932625941),(1173,6174711876),(1174,10773389486384832880644),(1175,12818792558),(1176,58337607600906981700640817),(1177,46732935602212),(1178,563009333223923732),(1179,8523296573793340145704),(1180,67627213692996),(1181,869298644079460514),(1182,68725651431484),(1183,55617265986633109827395657),(1184,454910296977907782),(1185,68726725271643),(1186,46732801359908),(1187,92368641007625),(1188,136897519493157),(1189,869299194035675185),(1190,1121513967375269942),(1191,30240126844950),(1192,486444291670319145),(1193,454892702174330888),(1194,68725651243059),(1195,563000534983155732),(1196,454903698095939622),(1197,1040437078246473768),(1198,68725181440053),(1199,563017031214735452),(1200,262474119626695511910847709250),(1201,563017031214342189),(1202,113260906021007),(1203,8302025743298780012703),(1204,1319612968828518444),(1205,68727664713781),(1206,563012082606710825),(1207,14610330271413866733609),(1208,68725315903541),(1209,40135395975206),(1210,963871487609299102),(1211,495452589698629654),(1212,77378373727310567179542673),(1213,8389320789),(1214,68725181661204),(1215,33539064520742),(1216,67077793439838),(1217,495452590436966473),(1218,1013428677844263110),(1219,1013430327178879174),(1220,972895730301067411),(1221,563009333827960868),(1222,495452590638293065),(1223,109960826789897),(1224,869299743725289634),(1225,8412616123095850827796),(1226,62129319755814),(1227,60480052568102),(1228,109413756493959),(1229,846777897162416149),(1230,3136216737647807332357),(1231,33551491928950896100589612),(1232,8389304380),(1233,68726725238869),(1234,62129320009766),(1235,47832446959624),(1236,7584145475),(1237,62129655570480),(1238,9297983259302731743356),(1239,9445746396616225038537),(1240,9445872500154570481865),(1241,77380144655277889709949087),(1242,9445818456959444779215),(1243,9445746394417134698655),(1244,9445818456959042117839),(1245,563017031214735420),(1246,101167352037399),(1247,9445854494553160745144),(1248,9187564043226247266488),(1249,1153027619828457647),(1250,1085473625552068770),(1251,77378373745326614956466321),(1252,77380144655277889710121122),(1253,127558851551271),(1254,1040435979876753583),(1255,463922444504735766),(1256,14315051745353585434628),(1257,1013431976379195542),(1258,846777897163235461),(1259,563012082741321776),(1260,1080990368634101844),(1261,77380144830940816776732848),(1262,1026940575633997924),(1263,130303671771268),(1264,77380144799411771899814089),(1265,9445818439364708311213),(1266,495452589698654246),(1267,9445818464105330507885),(1268,70126220906302428157116551),(1269,119688268305299409180672066),(1270,2535563671855448907461402672087084),(1271,3910993502292410744876),(1272,56631627399206),(1273,463926292795432998),(1274,12684599381),(1275,77378373727307819071586463),(1276,1139516821281816738),(1277,68725181661237),(1278,138551150149807),(1279,68723436593188),(1280,262468981064678267941168398340),(1281,9298185943824139460677),(1282,54432000286740),(1283,463918595878494230),(1284,382843355748802580),(1285,869296994543485073),(1286,1787965339640979460),(1287,869298094524989503),(1288,508963389520142377),(1289,2150158272886700121074969509773318),(1290,262473513614020486333089488900),(1291,508962288800735305),(1292,72846340934460285912645768),(1293,12885917748),(1294,17249050865),(1295,50583642480660),(1296,563017029335531597),(1297,4161200147),(1298,869295895434485910),(1299,968380035106267295),(1300,968380035039142047),(1301,1153060605445120093),(1302,40135395975204),(1303,463924642386993193),(1304,62129320009798),(1305,119860593524928),(1306,3691388975),(1307,454910296977907753),(1308,121501739794452),(1309,104465954168995),(1310,824254950217605270),(1311,7121289989799294664863),(1312,869299193969549462),(1313,7584178256),(1314,29140078370836),(1315,118210386387095),(1316,563012082607079492),(1317,138553766846531),(1318,9445818456959310561485),(1319,68727060865084),(1320,9298185950420471021628),(1321,8389484636),(1322,68725651243067),(1323,8389361723),(1324,68727060791341),(1325,68727060865116),(1326,8187682863),(1327,69822882502625414171885704),(1328,6308634671),(1329,307042983687519092713074475045),(1330,46730720731144),(1331,33853833906678163944341542),(1332,1040453574210543817),(1333,1777731),(1334,391853304319385607),(1335,247725470584791078),(1336,51682885427238),(1337,56631425687559),(1338,59380540940324),(1339,262473817100029646078455365636),(1340,495452588557656105),(1341,54429986775062),(1342,828762947890700311),(1343,59380540940356),(1344,307042983687532610109160570924),(1345,876638),(1346,9335137974922451017890),(1347,454917444675936324),(1348,12147720276),(1349,1035941177416278183),(1350,72846340826363998915141768),(1351,563017030409003053),(1352,563009333827764284),(1353,1040435979809579158),(1354,65894390187793823386845316),(1355,110016824881920224040419396),(1356,55528558764037),(1357,1040449725718405270),(1358,2029367050631890780169),(1359,8191322747112812363911),(1360,119860593524880),(1361,7181475908),(1362,7382483003),(1363,8892262985418564313228),(1364,13429734148748914294845),(1365,170159961016954809447304334504568998232070),(1366,2271899778577775274351287710793772),(1367,15053047628335000698926),(1368,12064648055249806393410),(1369,9445818460806795624557),(1370,981902380337037398),(1371,972895730502393991),(1372,50583642480708),(1373,454903699236519941),(1374,463901000940683272),(1375,454910295300022313),(1376,9445818439365111021713),(1377,1040453574143418569),(1378,999917878961037335),(1379,1004420928095387807),(1380,122060220317767),(1381,122060219670551),(1382,1080983771162443888),(1383,486444291670548557),(1384,70125667467949770584162437),(1385,8560329690579020873862),(1386,574473094970082798742581878982),(1387,65289669010057028514799751),(1388,508966138433806377),(1389,8191327264457543311495),(1390,8892267488468435869836),(1391,7121267464103569645718),(1392,8389304402),(1393,563005485335814217),(1394,14646949005897947717636),(1395,12027664488512367419431),(1396,2990405),(1397,463901001544548359),(1398,17614360195764928077450771906454241284),(1399,56631426162767),(1400,8302025743848535875743),(1401,936845489248256133),(1402,348489191385925354324619846342153684394153),(1403,55531511914501),(1404,14315177864286972772396),(1405,9187564043775398912184),(1406,18777597050402363529304283675741339692),(1407,9445746397715736682697),(1408,9445746394416597770399),(1409,46732801130504),(1410,8892344059559316725922),(1411,37783101282031965672341524),(1412,77380144848956864352297136),(1413,1035941177416278153),(1414,508963389319012425),(1415,62127776063527),(1416,6752265023136403062824),(1417,55531511914569),(1418,486445391383273513),(1419,62128715882575),(1420,2150168177918503742550628840783876),(1421,10810269458237556883522),(1422,454917444139032612),(1423,4612194981816908029993),(1424,1842020080779714564),(1425,77380144848956865694474416),(1426,68726255427657),(1427,486444290798026772),(1428,454914145604149268),(1429,8389509182),(1430,9445818456959444779209),(1431,9445818456959444771017),(1432,52232909922324),(1433,981897982156111924),(1434,47834259308599),(1435,5839020087),(1436,46734747664437),(1437,5704802357),(1438,696387),(1439,8388993063),(1440,9187491980684071469249),(1441,4899495944),(1442,1139534415481462938),(1443,6376087637),(1444,9445854494552758141129),(1445,8389304373),(1446,77380144799411771899830473),(1447,7248584771),(1448,9445818456959444811921),(1449,9335137992517187502225),(1450,1071984270166843593),(1451,8301967182757513912470),(1452,1013431976714764369),(1453,5839020054),(1454,1328598175166021636),(1455,77379554490089504934248516),(1456,1153045214564941905),(1457,65289853509024612403519621),(1458,55529833930793),(1459,8892344075504718577857),(1460,16106971203),(1461,8707908163812835532964),(1462,348489191426497603892315798599155198771376),(1463,505138779740014902056903049349),(1464,9445746397715736682641),(1465,1153027619828400191),(1466,423386197419933718),(1467,981901280825409620),(1468,131957436039345),(1469,122060287959175),(1470,1842018981268070406),(1471,60477300727830),(1472,68723168157716),(1473,68727060881470),(1474,1121520016703283359),(1475,262470492037476332793527459884),(1476,2089330846582459044890558647549956),(1477,4612235519709502054470),(1478,76170628539850152043577456),(1479,51682885484599),(1480,67077793103919),(1481,391858251249393671),(1482,1157564209099710584),(1483,1153027619828400189),(1484,1013428677843869843),(1485,14832083004),(1486,8523409192380991725769),(1487,7382720599),(1488,252563344724350999821138575364),(1489,262472003526792244406432153644),(1490,147019596829555599771721415410340885545004),(1491,252559716987521837668862312452),(1492,1071983720276877513),(1493,262463237744553761983627837444),(1494,1071983720276615337),(1495,8412679160296561352741),(1496,2028404386586195586886435954900998),(1497,262460819745340580137078677510),(1498,123159933731020),(1499,9445854489054595711145),(1500,495452587550883862),(1501,56628540252207),(1502,999917878961954963),(1503,454892702778335252),(1504,1153051809688305837),(1505,1135026966690889852),(1506,67077793480783),(1507,8892407130297883828398),(1508,8855477612800871088297),(1509,66498890031625530464845957),(1510,83018832584712),(1511,47832917008437),(1512,1035947774888738918),(1513,3800484172986658979881),(1514,454892702644117512),(1515,14647012054641986838534),(1516,3726656680787848798228),(1517,2292182188181463838263381710028846),(1518,68726724976693),(1519,55529364168745),(1520,12684009522),(1521,454910297112125460),(1522,262463237744594295481530769412),(1523,65289669010057028514947217),(1524,9445854487955084083369),(1525,9445818439364641104031),(1526,463901001410486280),(1527,499951789131743254),(1528,8486358059002946240680),(1529,454910296508039221),(1530,8302025743299115614367),(1531,2150170652891555898194179481714692),(1532,68725584339012),(1533,563005484866117705),(1534,56630956449865),(1535,596755108134178589692923232415),(1536,454917444138770437),(1537,463926292795170823),(1538,12148039780),(1539,46733808074805),(1540,508958440778506319),(1541,8302039248048468779060),(1542,8302034753247283642569),(1543,14610330274165867102252),(1544,855784546662424726),(1545,2150158270771006118243477641109550),(1546,68727060881502),(1547,981897982156013608),(1548,9335137992517187502287),(1549,67623992074276),(1550,141303419248764),(1551,123157382602773),(1552,56631627382820),(1553,77380144848953015792959657),(1554,77378373745326615627579551),(1555,563012082606833700),(1556,8449500604050592571494),(1557,418881500093194260),(1558,4612109407376003186714),(1559,77380144857960215047700649),(1560,8265033158364754657380),(1561,76170628652454438862200956),(1562,9298172442926566744188),(1563,981897982156128310),(1564,9335169517714511872120),(1565,10847144917140509089798),(1566,1040435979876753577),(1567,62129655119919),(1568,51132995395637)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695797,get4 s2695797 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695797 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x240c0d1865b12dd 0x284e1808a129887 0x2fc2622cb010e09 0x1e1248dc2811236) (w 0x1db2623c295051e 0x141a0a0c2650282 0x11c43d44c498b1a 0x27e417c4c4b8f5e)) (q (w 0x233c11881be989b 0x10ec515876c8463 0x1422467c425019a 0x174c426400b8016) (w 0x233e2e588cf1457 0x313e3c085cb0c7d 0x230646085cb119e 0x1be2467c15104c9))) (q (q (w 0x2e544604c51812e 0x233c51548c18b96 0xb1c06382b10f3e 0x172c62785cb1182) (w 0x5c00e86b89183 0x5fc43e4a2b8042 0xb6c51d417f9266 0x230600388c09477)) (q (w 0x28ca5cac3551891 0x1f52624c4a30952 0x23062e588c1000e 0x1cba5aac58d16a9) (w 0x26c46054c4f877a 0x314e580856709aa 0x28f20c1cb5d0305 0x15fc57e4a3d831e)))) (q (q (q (w 0x97e0a4825e95fb 0x2e72035c06b0341 0x149414b4b5d88d2 0x2e5628c8b94852f) (w 0x2d525a4c61f1691 0xc145004b558a32 0xc06180875a9403 0x3b23adc3031741)) (q (w 0xa343ff40ed84aa 0x2e761498bfe8fff 0xe02175c2f105d5 0x150437942f18a42) (w 0x1bce2a08bda8703 0x23ea57ec54315f9 0xf7460448fb82f6 0x3b621680ec9743))) (q (q (w 0x2aaa372c61d0dc9 0x1c44d34aab8a82 0x2ffe094844097b7 0x5a604c1ed0b49) (w 0xaba62ac4110812 0x53c13142af822e 0x128c25d84d498af 0x2bc62048af098b3)) (q (w 0x1d6a62dc0210e15 0x8845e4475b896a 0x317e2e7880098bb 0x18a0a0c1510281) (w 0x230445c406380ea 0xfe01f844280eb 0x22e6621824f04c5 0x18e0c8835b00c5))))) (q (q (q (q (w 0xb244fc89911525 0x310e2ea87c486b7 0x310a630c14f1205 0x11b43b04c639182) (w 0x220c3ad844e8ec3 0x4da3adc5c704a2 0x2dda441c4c1012e 0x2062632c4a30952)) (q (w 0xbe42b8822717aa 0x1aea633c7710c02 0x319c1ad801f002a 0x105c26d847700c6) (w 0x319440684bb16ee 0xb6c30e85e11106 0x384085870f0dd2 0x18e460878f088a))) (q (q (w 0x98c0a885d31031 0x43c038806d0eb6 0x1dc440b87d100c6 0x18e46084f30f1e) (w 0x25c09b83ef014d 0x318c2ea80628217 0x176441b406380ea 0x1d6e2368c5286b7)) (q (w 0x18c629c5d50f55 0x17c3ef40639182 0x77a004c51f0012 0x15ec37e4217842e) (w 0x31a620185a298cf 0x13b427583c11745 0x171412d88d31722 0xc2c3ef4c6b8b82)))) (q (q (q (w 0x317662e8bac98db 0x31aa0fbc1f703bd 0x31ae1328263049e 0x12cc21585f10911) (w 0xe842a88c688913 0xae43354c69973e 0x5543d34c6f8566 0x31a42c28c6f04ca)) (q (w 0x3a40728b210c6a 0x1d4c18b88c28f4f 0x28ec4ba48c382ae 0x28ee30e87fe92eb) (w 0x30c441d8c6b107d 0xb344c8833d03c2 0xac42e382f3089e 0x6dc0a3826504c6))) (q (q (w 0x2d6c03287ff05d6 0x1e9a618c28d021e 0x1c3438a88c307d6 0x2b7c38487190e3a) (w 0x62c2798c3101c2 0x146c51d87931476 0x43a3d3c5150a42 0xbac0df8065137a)) (q (w 0x1e9c146818b0ffe 0x1114631828d12ea 0x2304629406380c6 0x93c130406380c6) (w 0x1f3c2a483a885d7 0x269c3f182d1059e 0x934458827104e6 0x21841bf43a981d6)))))) (q (q (q (q (q (w 0x7740758b7f0af6 0xea43c341dd81d6 0xea6031819709e6 0x1bc5d3811f01d9) (w 0x269c3f1820900d2 0x10fc1268bcf04e6 0x65c45e80eb04d2 0x1e9e46084f300c6)) (q (w 0x196421686a50cc5 0x7a41518181174e 0x1f8c10480290a92 0x22c45e78273134e) (w 0x3ac134843f049a 0x1e4c30e875a8a93 0x1d6e460878f0e06 0x65c2a4878d0752))) (q (q (w 0xea63d384f300c6 0x9344588a9d0a91 0x1d6c3c647a781d6 0x13cc4d387a70f0e) (w 0x269c3d3876517b6 0x18e03184f30752 0x20da1d4c5cb0fa9 0x544516475b8ba6)) (q (w 0xddc188890a8f4f 0x4245ad486186f2 0xc14225490b9686 0xef42d243038606) (w 0x240e0a8890292eb 0x18a40fc62d103d 0x230445e4063818a 0x3ac382406380c6)))) (q (q (q (w 0x26f6215844c917b 0x15646074a9d8966 0x25bc20185a90b4e 0x5c447e45598d32) (w 0x18d46374b4385a2 0x180e31a8602981f 0x992244c4890ab1 0x2aba09fc78b027e)) (q (w 0x9343f945598cda 0x33e06787528f17 0x2abe126817704e5 0xe82618c5c30895) (w 0xc344864c638856 0x54c18b84ec98d7 0x31c615887a482a7 0x692639cb530dc1))) (q (q (w 0xd0c0d24c7582ee 0x102426841a582ee 0x31e605a80da98ef 0x134263dc1a51021) (w 0x16da63ec46d0822 0x130426c4c7f8b32 0xb3c3354c818816 0x321612c80629907)) (q (w 0x8e60e682390065 0xca643c0970065 0x2482019c0a503f2 0x2f042bb4c898686) (w 0x26042df886e9917 0x323e0bb853e991b 0x32462be81771771 0x324e094812704c9))))) (q (q (q (q (w 0x15fe2bf83491121 0x162a11cc0950471 0x152a64ac60b0422 0x15f45cf454b8252) (w 0x30a661487a2992f 0x19962a085430cc9 0x326606480bf0c71 0xa02112c0990449)) (q (w 0x2f6a118c23105aa 0x181c1354c9b818a 0x90c376426b96fe 0x78c4d54c9d85e6) (w 0x2aee0378aba993f 0x3286074834b08a1 0x2e261a188a71711 0xd2e074834b12ed))) (q (q (w 0x328e4bb826d09fd 0x1142652c16f15bd 0x3ac1bf89770c12 0x329e062854886ff) (w 0x6ea654c24305e5 0x18cc33742198432 0x25464a888469957 0x116258ec1511639)) (q (w 0x150c27d4cad88c6 0x3f44414caf8a8a 0x32ce1898aa29963 0x1ada65ac58d0a05) (w 0xe7425b82d30cfe 0x2a0c1cf81c70392 0x7262a185470c1a 0xe762a2854309f1)))) (q (q (q (w 0x10ea1cfc28f1449 0xa3c57d48eb91d6 0x32de064862e95f7 0x2e9a3bec1710ef9) (w 0x12842694cb98096 0xf042af4cbb8976 0x2bbc1ee8c30997b 0x2fae3128bea9863)) (q (w 0x163422a899906c1 0x26662828509050a 0x3243be8a0d04e5 0x271265fc24d017e) (w 0x278c4d989f70582 0x278e25184d48583 0xd8a0edc1db0235 0x174c2bb49f796f6))) (q (q (w 0x330614688ca8aef 0x128c2ea880d0dd1 0x28f45454cc38bc2 0x118442e8770947b) (w 0x32e242ec0fd0356 0x65c3a985850afa 0x168c51188fd04e2 0x1534166829d1032)) (q (w 0x180417c89c70ba6 0x1eac3f1824d0562 0x1e3c3ee87410bc2 0x1e3c062885d0bae) (w 0x45c50585d71042 0x1ba43e283ff083e 0x20043a084d70e1e 0x330c2348b4508c6))))))) (q (q (q (q (q (q (w 0x322a42ec9e30946 0x22ac545c6010ba6 0x1d143e382db13f2 0x10cc2f084a3074e) (w 0x322a65cc85d1182 0x243c5af4cc385b6 0x2d7e2b68cc30f86 0xb243c3890f180d)) (q (w 0x2d7e5af86010562 0x2c9e4918b270f29 0x11a425183a716bd 0x3f4230833d13c6) (w 0x175c0ef85d310ba 0x2d7e65c8b45022e 0x51414382db0e61 0x2d7e65c80fd16be))) (q (q (w 0x3f42308a3d050d 0x1baa170c2e108d2 0x128c1d682e1101a 0x230421985e113c6) (w 0x76a170cb5f10ba 0x3fc54f41db803e 0xccc0b580430762 0x744156808f0ba6)) (q (w 0x10e0ed83a70236 0x23e4c88a9303bd 0x15b40b5c2c90c01 0x11841b1808f055b) (w 0x10c00c80b90232 0xe9c1d68423010e 0xd8a021c5d70112 0x6413b853d0a0a)))) (q (q (q (w 0x165c08d82f90ba6 0x7340e882c9047e 0x4640478362810f 0x2a2a00cc3ad0032) (w 0x64047c11b0556 0xeb422a80871322 0x2d4c39d846b074e 0x11a426b87ff0086)) (q (w 0x18745a289e308c6 0x23a00cc4b90946 0x6423080f704f2 0xe9c021873b16a6) (w 0x278c2348463168a 0x1ffc25c84a309ae 0x282c62640198c3a 0x25941434043812a))) (q (q (w 0xb6c07e81370086 0x2d1400c83ad022e 0x76a00cc4b90c3a 0x2d1400c875f05c2) (w 0x187425c89e308d6 0x1e3c46087908033 0x21e03a88328087 0x23e46085d50e1d)) (q (w 0x4662ea88c10d75 0x1bac38884bb1019 0x46e251861d0866 0x21740e8c4bb0e21) (w 0x187414788330236 0x1cec375411b8032 0x6600c87450236 0x12ec047407580ea))))) (q (q (q (q (w 0x64460807510ba 0x16c448240198c3a 0xac417c82271532 0x98c522881b05b6) (w 0x314031808f04ca 0x20743ee825902a2 0x175440c85d50ee2 0x18743ff85d71176)) (q (w 0x17543a040758ba6 0x2a2203ac0750237 0xd4c22c41db8bea 0x18740628140847f) (w 0x80c0d142779032 0xaae0a8807112a6 0x18cc1558b2f1001 0x3142cd85610d82))) (q (q (w 0x16c402588b885c3 0x1c44a98317021e 0x103426c84691002 0xf0417088210dd2) (w 0x29142e2824f09da 0x5443ee876d177e 0x9dc63284bd018a 0x20543b888190f1e)) (q (w 0x72430e85f50baa 0x1d603a81db04d2 0x31da0edc4bd15fd 0x13043884277897a) (w 0x1d62e9807485c3 0x1d603a811b1475 0x1bfa08dc31314fd 0x9a451d88e301fa)))) (q (q (q (w 0xdec3064561851a 0x15843a287fe8e77 0x158603a88c10c3a 0x230406685d70f21) (w 0x22e6649891c901b 0x230445c85d3175d 0x175c3c8880d0ac2 0x20a2406c0751182)) (q (w 0x11a411f48b98ba6 0xb6c658423f897a 0x248a45dc6ef0e2a 0x238e063892b17b2) (w 0x2c4c3bb492b9176 0x1d42eb892b0ede 0x24ae248880d0ac2 0x305c4ee85d711c5))) (q (q (w 0x6424884a91256 0x2d82471c56100ea 0x1c0c3c68a37097e 0x238c2eb80c70282) (w 0x24ae30e880d00ea 0x105c4b2c4bf09ad 0x24ac4ee86ef0e2a 0x187440688e30032)) (q (w 0x10f42a6863a9477 0xc4c60382b10c02 0x18ee3b2876f0eee 0x18ec49588bb1475) (w 0x1d4406861d018e 0x1d62b088e30bae 0x15864a3898f0edd 0x76a03ac5d300e9)))))) (q (q (q (q (q (w 0x12fc38541db88d2 0x5c54a84590c77 0x76c1da801d0042 0x11a400c861d1362) (w 0x3a00cc80d00ea 0x2b345e88309152a 0x11a400e8021002e 0x2ad44608b7680eb)) (q (w 0xfb400e83629177 0x21fe159887e91c7 0x24ae20b85d516ed 0x278a4a3c4bd16e1) (w 0x106c550498f8972 0x11a44c7870b136e 0x12fc0804a3b8c3a 0x28f6234889f08b2))) (q (q (w 0x72544c3ab1475 0x11a44c78a8903b6 0x76c1da4a898c3a 0x1874234898f1512) (w 0x2a26234861d1362 0x18744c78021002e 0xac2204a8b88d2 0xd9622a83649527)) (q (w 0x115607f80f70611 0x2ec254fc2bd0f49 0xa0a550c5570a9e 0xb7c07e82870352) (w 0x97e15d825e85bf 0x116257fc1e9117d 0x23043d54b5f8616 0x1c3e34b618f5a)))) (q (q (q (w 0x217625d885c96e3 0x2f4633686c70ac5 0x22820b6c5d102d9 0xaf41324c4d8962) (w 0x32c60a88c77818a 0x206465885d10f1d 0x111440b880d104a 0x90c0d5480d8f8a)) (q (w 0x1c3c37487c50c46 0x6ae4068771102e 0x2304406c5d5102d 0x233629888cc9973) (w 0x2c7658e85c317c5 0x1d141ab81450a11 0x10e2ea80429987 0x6720a1c2450285))) (q (q (w 0x5360a68a7503ce 0x9bc02480b10dad 0x23ec38d8bed04ea 0xefc12b40b182ee) (w 0x1b5e44a84b684af 0x139c22184910bfd 0xd041b84895861a 0xf8445f4cc595de)) (q (w 0x5f41a384fe998f 0x332e214843a9993 0xfb41b140c38186 0x26be25289ae86c7) (w 0x15f45c18a7d12ed 0x7c16d870a94fb 0x10ea666c01b002a 0x32ac116493d927a))))) (q (q (q (q (w 0x333e1678aa49957 0x21d258ec0cd1639 0x1aca43ac30f0aaa 0x2ac41a64cd180e2) (w 0x13e239bc7570e6e 0xc723abc4fb15ce 0xa640394ab18d16 0x24cc3a040738c46)) (q (w 0x6c00a86d10b9e 0x1d640a8828f003e 0x1d2403986b3052a 0x2b9e00f801b002a) (w 0x1d8c0398b1f0d65 0x17a428e86d30b96 0x1d24238862315ce 0x2b9e00d8015003e))) (q (q (w 0x2b9e57385d10e51 0xc4c2e8890d0eb1 0x2b9c35c85cf0e82 0x1ad42e587630a9e) (w 0x243600d8015003e 0x7bc669c0cd17c5 0x6c00a86b9084a 0x13745244cd5803e)) (q (w 0x11ac2f4851f0da6 0x172c3b18cd50d9e 0x188c2e787410626 0x5457386b90e92) (w 0x2434392801f0036 0x6c00a801f0d6a 0x54415e88f2921b 0x2c7435d85d50ec6)))) (q (q (q (w 0xa64359828f0da2 0x1ae448682950eb2 0x7c00a86b515ce 0x173c35d490d8036) (w 0x2fa614c8be895cf 0x1352486c5cd1219 0x243435e4cd5878e 0x243600d8015003e)) (q (w 0x135266bcbf50dfd 0x336e25c8cd98942 0x1c66ec5dd0d75 0x296c6024cdf8ff6) (w 0x3372670c5d70ec6 0x175c3b18ce1093a 0x337600d801f002a 0x241a670c3571479))) (q (q (w 0xc4c5484ce38a9a 0x5435e4ce58a9e 0x1d32673c01b003e 0x1d8c2f589bb0bb2) (w 0x1fec08c80070d76 0x6c00f8015121a 0x1d8c66e8759057a 0x6c00f80150232)) (q (w 0x33a6023810e921b 0x5466e8a9f0eb1 0x13a2675c01b003e 0x170c468c49111a2) (w 0xc4c5f182b10882 0x17543a0887d019a 0x6c00a86b90eb2 0x174c3a64ced803e)))))))) (q (q (q (q (q (q (q (w 0x18745448cdd19da 0x1b3c3a48ceb0ec6 0x6c00f8015121a 0x1a8607e86a08e9b) (w 0x1b3c3a686d10e16 0x7c00d8145121a 0x259a3a6cce7002a 0x11ac22c47638836)) (q (w 0x2a2620d8be6921b 0x8b25f3c49910e9 0x198c1f08671122e 0x169c1e181e7170e) (w 0x15f416882cf0b46 0x100436b4cdd88fa 0x337623e8cdd0806 0x339e06080cb0c69))) (q (q (w 0x2814087836d09f1 0x8a1b6c0c70882 0x28ec35f4ceb80fe 0x1d64620836c99db) (w 0x1afc2ea85d70d76 0x3841b68cdd182a 0x12fc65684610d76 0xbfc356857d176a)) (q (w 0xec41d584450616 0xdb6385874d074a 0x5bc17c8b790a19 0x93443e82730562) (w 0x310630e85d70eb2 0x13ba0dec1bd0a11 0xc4c3938bc515fe 0x1ad42a78ce517f6)))) (q (q (q (w 0x1afc0de85eb0a2a 0xbfc356859b1882 0x6f63a683ab0616 0x2bfe03880c7021d) (w 0x1aec07081bd0d66 0x2ed425f8cad08c2 0xec41d58a330616 0xb3c166874d074a)) (q (w 0x1aea0dec70b05a2 0x1182620c5d9018e 0x43c31dc0e10c76 0x1acc0388bb51882) (w 0xc2c28985150d72 0x1d341d283b10756 0x140c10f85969883 0x243429e4cef8a12))) (q (q (w 0x1c2c5da8a3d097e 0xe941d8818f030e 0xc2c1d58cef1882 0x1ae251ec59b0e9a) (w 0x64c0dec521037a 0xc2c1d58cef0da2 0x64e51e859b0e9a 0x93c4b7806717ad)) (q (w 0x2efc482819f04a2 0x28a4385496f82a2 0xe941d88a330eb2 0x28f63a683ab0326) (w 0x3f41c784cb098d 0x2a6c2328ac30886 0x2ec06680650d76 0x28f40a8896f033e))))) (q (q (q (q (w 0xec417f86ad0a7a 0x33bc62086b50612 0x166c3a6830b0756 0x64c0c586b302de) (w 0x17444a987588997 0x132c28e86b900e2 0x5bc0c9818b0d66 0xeac6778c410d6a)) (q (w 0x64e2cd874d0616 0x9fc265c0fd0e15 0xe941d88a33051e 0x1d341d58193059a) (w 0xe2c04880a292a7 0x131a051c46910da 0x12c407e88a119da 0x8c051845908be))) (q (q (w 0xec451989530a7a 0x7345bc857b074a 0x64c28685970446 0xc2c1d58cef1882) (w 0x232a051c59b0e9a 0x28cc051828d0996 0x165c16683a50762 0xeac18581930a1a)) (q (w 0x33ba051c59b0e9a 0x1d3418583ab037a 0x6f605186d10b36 0x1ad40de85110d65) (w 0xc2c1d58cef1882 0x28c368859b0e9a 0x338414482808147 0x17445da81bd0a7a)))) (q (q (q (w 0x31040c980a30eb2 0x28cc185859b19de 0x1d341d283b10756 0x313422c40a3859a) (w 0x64e51d84690d7e 0x11820dec68f0ead 0x1afc45084b10996 0x1ae41b686d10032)) (q (w 0x28cc1858bb50326 0x1d341d283b10756 0x28e05186d30afa 0x11620c9c0711605) (w 0x1d3418588710962 0x1cd21b6c6bf0146 0x176c4ee438b8e9a 0xe941d583b112be))) (q (q (w 0x118c35d849d0e9a 0x1afc2f5836d0716 0x18ec138436d8bae 0x3344087438b849a) (w 0x3840c580cd0d72 0x1164230850d08d2 0x2e0c258857b0da6 0x6435f88711656)) (q (w 0x28cc185838b0da2 0x1d341d283b10756 0x2ed41b687590146 0x1d341d883a50756) (w 0x21c42ea86be86db 0x28c1b686bb0962 0x28c6568bb48147 0xc2c1d8836d0d76)))))) (q (q (q (q (q (w 0x28e3a683a50756 0xdb6189849d160d 0x1fec00385d90d75 0xeac0518ab50b9a) (w 0xe2e3a683b1074a 0xe2e1c5896d0d69 0xe2c35f85d51175 0xec41d283ab0146)) (q (w 0x153c3b6438b8e9a 0xaec0aa8c1a898f 0x11b45da44cb92c6 0xe941d583b11456) (w 0x96406d45118e9a 0xc24288844301b7 0xaf42ff45118e9a 0x1ad435f854f0922))) (q (q (w 0x144628885d90baa 0x28c35d863f1569 0x1d341d583a50762 0x18ec2388bb48c77) (w 0x14441c586b31456 0x1d341d583a50762 0x28c0038ab48c77 0x1d341d283ab0762)) (q (w 0xe4a288c5110d76 0x14443ed853519d6 0xc241c586b30c76 0xeac1d88a2b0616) (w 0x337a1c5c74d074a 0xeac0518ab50ba2 0x1d643a683b1074a 0x25c43ac438b8716)))) (q (q (q (w 0x2ad446086bf0ba2 0xec41d283ab0146 0x260a288cae70e9a 0x1a0c45f463b8afa) (w 0x127c24b82b7057e 0x318c5c946839376 0x168c0c084030802 0x143429e857b032e)) (q (w 0x1ab42cd86d30a12 0x1d641b4830b05fe 0x176435a854f0bba 0x1afc1c580070d76) (w 0x2ad428887fb0232 0xec41d283ab0146 0x2bb2347c16f0e9a 0x1a3c1a188a71576))) (q (q (w 0x824333866d0cb6 0x3ac1268bcf04e6 0x2f7426582ff0d5a 0x1d642ec86b50a9e) (w 0xe2c00386bb0bba 0x28c55a81190d7e 0x1d341d883a50756 0x3282347c5110ff6)) (q (w 0xc445c48afd1286 0x29fc4c684dd1576 0x153c5ee8343163e 0x140c0c5853c8e6b) (w 0x2564359450d8a1a 0x112a436c16f0316 0x165a465c42b1286 0x65c655859b0402))))) (q (q (q (q (w 0x169443685090a7a 0x1cd4369850d0af6 0x132c5ee868f0da2 0x17643ac86b50a9e) (w 0xbfc356859b0bba 0x1c35d83690616 0x28c55a81190d7e 0x1d341d883a50756)) (q (w 0x28e1c585110ff6 0x2dea08cc4bd16f5 0x16fc227438b8972 0x6642c188a08757) (w 0xe0415f85fa8997 0x107c26d450d8cda 0x2f1434145118c4a 0x1a0e2a785eb120e))) (q (q (w 0x1fca347c0bf0c59 0x1e6c21c473592aa 0x1fce1ae8cb48f37 0x2af201fc041007d) (w 0x2fc65b404180e2 0x254e1ae898490db 0x1df24aac4a51499 0x97c05f80c9056a)) (q (w 0x93413988b111e6 0x25be1dc832084bf 0x3a4c2c4b908b9 0x78c13249dd86ae) (w 0x15bc5844a3b83ca 0x2a541a98016947b 0xfbc1e38b32949b 0x272c22843ef8916)))) (q (q (q (w 0x128459949cb94e2 0x89c47c82fc952b 0x275e2f5854f13ae 0x135426d84151101) (w 0x105c2068b32957b 0x276111809c95cf 0x1e32111c49d0ea9 0x77a583c52f0eaa)) (q (w 0x6f43334b098442 0x3ec07a8b5e837b 0xb5c3814b5f88ba 0x2cca5c4c7290ada) (w 0x1c0a5c9c40b082a 0x251c36e4bd7897e 0x2f5c26a4c1b8ace 0x12e45c94c1b9836))) (q (q (w 0x1c0a620c4d509b6 0x18ac36e4c4d936e 0xe43ac4c638e06 0x2ede14c8bb69943) (w 0x12c44af849109a9 0x17ac2358623182a 0x17343ca4cb59166 0x1e7265ac797196a)) (q (w 0x318a65accb518c6 0x32d2631c46b0c46 0x2af265ac62308d6 0xcf41c68ad50796) (w 0x22b420c8c4718ea 0x2af63b2862308e2 0x22cc55e82230f19 0x1e3a111c7950f1e))))))) (q (q (q (q (q (q (w 0x275a55ec5cf03de 0x257c2488b410bce 0x188c3ce8c150962 0x17343ca88b30bd6) (w 0x12745834c758f2e 0x1e5455e8c750446 0x1e5c2e785cd0f1e 0x88e65a87911166)) (q (w 0x2cb255ec41b0db9 0x260c450878d0962 0x2c1e22280430f42 0x244c596c41f0db9) (w 0x1e3c4aa8b070af6 0x13742228043000e 0x232a583c7970f2a 0x18bc2d986990a9a))) (q (q (w 0x54c2bd858707fe 0x229c571898d122e 0x1e24236878d0fce 0x2c1c3cb84dd0f32) (w 0x1e5460180070f1e 0x10c3d087970eca 0x153c56c4153888a 0x1e540a9879d1197)) (q (w 0x10c3d087970eca 0x2b9c36e4153888a 0x1e3a571c4a1131b 0x54c583c0070bb2) (w 0xbe20a9c2230f3e 0x15ec59582cd11f2 0x17ac2dd85b90a9a 0x91422280430f42)))) (q (q (q (w 0x2c2247ccb2d02a6 0xaa42dd85b903f6 0x10c59587a09613 0x13d41354c03888a) (w 0x1bf4135cbb9088e 0xa343c280eb06fe 0x2e6e5cd84d698eb 0x31d417d82430db9)) (q (w 0x23e43f78c03059a 0x1e520a9c1530f2e 0x1e3c4dd88f98bb2 0x1e842f5879d000e) (w 0x1b72601c4450086 0xb3460182b11952 0x17ac3cb8c750c1a 0x1fbc22280430f42))) (q (q (w 0x88c3cf81530c4a 0x232c58387949807 0x18943ce8c030eca 0x111402187a102a6) (w 0x54e111879f0f2e 0x2bb2583c0fd13a5 0x38c2ab843b0c82 0x1b5c139894308fa)) (q (w 0x13ec1f085c50b86 0x5dc53c82d1059e 0x22a459587990f12 0x300e3b28c150bd6) (w 0xcf427f816f0d41 0x300c3c280fd08c2 0x12c43f787910e06 0x1e3c3ce8797182a))))) (q (q (q (q (w 0x2812601c1530bb2 0x9bc3c680c719ba 0x12c422d85c508d2 0x323c19e80e109f6) (w 0x1e643c48a791922 0x31d63b281770f22 0x31d43c784631835 0x1e8400c861d0f0a)) (q (w 0x1e5c3ce87ef1806 0x2a52601c1530f22 0x118c62089b912aa 0x2caa620c625152b) (w 0x1b044cf86330e36 0x170c2138cbd0782 0x17e42208a57057e 0x31c24e893d12fa))) (q (q (w 0x166c2f587990f12 0x16cc11b85988783 0x1e3c27083c0927b 0x54c3c88c031882) (w 0x1b721e0c7b70f2e 0x2e242da47b78492 0xbf417d89f90442 0x1ca400c829d0f6e)) (q (w 0x27f42cc4b898c4a 0x15342dd85b50816 0x1e842f582b10bf6 0x153408d878c9807) (w 0x15ec25885b5165e 0xbe41668b2b10e2 0x2a543c74b2f8c4a 0x18943ca8c03165e)))) (q (q (q (w 0x54c3c88b890f42 0x1edc11187970782 0x284400c87848f6f 0x1edc3ce88cb0f42) (w 0x1e5c3b283c10f2a 0x26ac0f18a748783 0x1bc1bc47b78aa6 0x24f649e85ba9197)) (q (w 0xd5c3c689231241 0x18844df4a95867a 0x2cbe07e845c937f 0x14742f488ef188d) (w 0x1e4c111862308e2 0x15ec45042238f3e 0x173448c879491df 0x10943cf82230f1a))) (q (q (w 0x141403089148447 0x127411140618a06 0x1e3a111c79f1166 0x88e3cf82230b9e) (w 0x24563cf8c630f25 0x2f5c5a0849112bd 0x17343ca89150f3a 0x1e4c45985eb08d6)) (q (w 0x17ac1f149158f3e 0x153c2e7878f1233 0x1e7c45985cd0f2a 0x11c428e85e89683) (w 0x2d065a0879c9713 0x22cc24e87550f29 0x88c2588b490f1a 0x173c3c789150f22)))))) (q (q (q (q (q (w 0x17343c9879f1682 0x104c4ed42238f3e 0x1d5616a82868827 0x272459c0fd08c1) (w 0x1a4317409d87f6 0x176419b43fb80de 0xe1622183c5070a 0xf163c9840d0db9)) (q (w 0xf161e285670f25 0x2cca48ac2b10bf9 0x1e4a4edc40916ba 0x2d061e38b330812) (w 0x2d065a084a10f25 0xd5c22c838719dd 0xf1425583ad07de 0x1e3c003879113b6))) (q (q (w 0x1082255c3c71682 0xf141e38421895a 0x196461d44ad8956 0x10a4316827304e2) (w 0x10ec48b80690b8e 0x1e143c780c7021e 0xcf407080fd0942 0x254c22c845d1666)) (q (w 0x9427984910f12 0x12b4266872916be 0x1e341e383ef07fe 0x2b8c3c743ef8956) (w 0x1e4c1f78791000e 0xfbe3c98b2d0e06 0x1e4a255cabd0f25 0xbe43c344ad965a)))) (q (q (q (w 0x239c5c182b1059a 0x296457e85a7044e 0x12843c7887514ae 0x12441ff878908f6) (w 0x12ac3c684ad0f3a 0xf143d083ef0f2e 0xf1c210898d099e 0xf161e284ab095a)) (q (w 0xf141f7c2230f0d 0x108657e84f8878b 0x1d62255ca7315d5 0x2ea43f744ad81ea) (w 0x25401944cf8af6 0xcf427c4033846a 0x142243ac5c308b2 0x165c1ab8513043e))) (q (q (w 0x1614335421f8b26 0x11a430e8c1a8b27 0x26363c380430f26 0x1fca49cc9390c1d) (w 0x325430747f38a1e 0x63628a818c957b 0x2b8e26c83c509a9 0x2bae0658a010871)) (q (w 0xb2a57ec0f70509 0xfba165c2490c4a 0x129459943ef8bc2 0x12b607d84ac9683) (w 0x1e4a277c1e909dd 0x257c47c4c0397ae 0x17ac4db86250f3a 0x183260dc5d50f42))))) (q (q (q (q (w 0x306c3814c418e36 0x1e4c24883c50f0e 0x123c05c83b09837 0xdc2623ca4d0656) (w 0xcf4623878d16b2 0x1164186845d16f6 0x1ca43c98c1b0886 0x12b43814b599806)) (q (w 0x300c22e84430662 0x12943c9433196b2 0xb4a198cb590662 0x183c45082110126) (w 0x12b634a867d0bd6 0x1e1c33ec62512a9 0x1e643c486830f3a 0x17642ea87a10f2a))) (q (q (w 0x12f45994b598f26 0x2845fa4c038972 0x19436e8ae7012e 0x4c2050c0bb021e) (w 0x38422d83f7016e 0xcc459987030142 0x2865ac87931806 0x1a0c3ce8b2d09a5)) (q (w 0x17643ca85d50f42 0x1e643c480a10942 0x2865ac87931806 0x28605084630f25) (w 0x2a6a05bc4a11681 0xcd2098c32b08aa 0x1a3a01ec03d079e 0xf6c61843318192)))) (q (q (q (w 0xaa40f88216879f 0x117c1c18b0a83e3 0x1584087421787e6 0xfce06287908707) (w 0x139c65e8ae912dd 0x1f721fbc03103d6 0xa1a2b0c7fd0baa 0x63e0c7827d0442)) (q (w 0x205a110c49d0f89 0x28c365427d800e 0xd7e1af84808d1f 0x1f1a240c74d0eb9) (w 0x15ec1a746cb9182 0x1dc446087728e9b 0x21a44b888308ebb 0x1c3c84ae79042))) (q (q (w 0x20ca574c78f0f3e 0x2402585c8231182 0x124c61649018626 0x129460b4b33884e) (w 0x175c0314b418942 0x5ae2ba816a96b3 0x15d61388c3b04e5 0x300e25888b30e05)) (q (w 0x2602575caeb0881 0x11fc3c487990dae 0xd04003843d0b7e 0x18ba23fc36b0806) (w 0x11fc4f580c10196 0x1e64201836b15d6 0x3061a083470f12 0xf7c2af831706e1))))))))) (q (q (q (q (q (q (q (q (w 0x11fe2a1869507d6 0x95c48383bd0651 0xf7c022862e84af 0x10ac21688bf08fe) (w 0x1b1c45084510896 0x19ac33686671746 0x21c410888a0808b 0x128425287da8653)) (q (w 0x21e2e580868897 0x120223fc4a718c9 0x17c1b241438286 0x1f6e25f8b0686cb) (w 0x7ba575c2d91981 0x129463e41ef84b2 0x9de2348276960f 0x104a466c2991199))) (q (q (w 0x11a44ee44138a4a 0x2e3600c8b8c93bb 0x2f42495c40d1255 0x7c45844bd18a82) (w 0x276e20889da83e3 0xb022acc5430ab1 0xed403a42c18c4a 0x1e6e189879a80eb)) (q (w 0x1352181c3030fd5 0x2a0c25647eb8c3a 0x2c2606687a0895b 0x1a3a46dc8db1225) (w 0x25842e44c1b802e 0x12cc55e46a58d4a 0x226644c86cd0742 0xaec47481eb11e5)))) (q (q (q (w 0xe842f5850c92c3 0x30b615f88e88a1b 0x1fcc5ae832500e9 0x1fce2cd84f313ba) (w 0x17b62f6847d0bf9 0x26dc25f8c5516bd 0xa02618cb5d08d2 0x1f12623c2891322)) (q (w 0x6725b8c7d516e2 0xaf44454a6f94de 0xa94151827098c7 0x2276289889c98cb) (w 0x934139819b1265 0x31d606680eb021e 0x31f603680cb021d 0x188c39e89790dcd))) (q (q (w 0x1dbc63a878d052a 0x1c3400388110f86 0x12fc66a89b692f3 0x23042ea881a98eb) (w 0x32d6471890c992b 0x496092812711cd 0x49e1ef83dd1141 0xf7e3c185d50ee1)) (q (w 0x32de104821109fd 0x25be1bb896f06e9 0x1c8265ec4bb19b1 0x12e46194cc1897e) (w 0x20d426a823309b6 0x2f8c22084250922 0x33442785e30bca 0x14d440985cd1406))))) (q (q (q (q (w 0x1bec45a85cf104a 0x17962128a068bc7 0x228e07088a30e41 0x1ef43eb839f0e41) (w 0x22d2503c83501d6 0x30ce2e7882501a6 0x224a4fbc9f708b1 0x20d423587d70c2e)) (q (w 0x209440985e30bca 0x1cc3eb45e38b9e 0x178e3c185e31127 0x11ac3eb8617176d) (w 0x33562128be299a3 0x224c4098cd1106a 0x173c41285cd109e 0x1e0c61985e310b2))) (q (q (w 0x3844518a068bc7 0xf2c56a45e38bc6 0x24cc4124893871a 0x178c2e788b51292) (w 0x204c58e88b49147 0x1e824a4c84f0bc6 0x173c4124a07818a 0x28624a4c5cd1292)) (q (w 0x106401c807b11be 0x246c16d872080f7 0x5440cb82650562 0x1f5c30b828f1712) (w 0x178c4a488a30f7a 0x178c2e6884e8bc7 0x17844478a07116a 0x4e603e81388bc7)))) (q (q (q (w 0xbc60c582f11331 0x185e2f1800710d5 0x210a0e0c1670381 0xf4c05246178c2e) (w 0x109c2148a129147 0x280245ac4410876 0xc4c2208be30786 0x1e442eb883491bf)) (q (w 0x12742204949963a 0x252606389490626 0x1e3a118c18b0461 0xf542bc4a078142) (w 0x11a462643d583fa 0x30ce31284191427 0x11b4571867d1101 0x17843128c3315d2))) (q (q (w 0xecc47442238446 0x267c62048818aba 0x101c1bb4ae389ba 0x95c2c3869907f6) (w 0x10c3d087890f32 0x13e4216842b088a 0x1e4a216c5c30686 0x1e1c619c7a10032)) (q (w 0x13840638b269883 0x237a593c7a1131a 0x2a644b980c702ea 0x28dc2008b270b42) (w 0x1e844c6878d0f32 0x10c5038c410f0a 0x19a44e848df8f42 0x1e243cc86828cd3)))))) (q (q (q (q (q (w 0xf6c20348df91be 0x1c9c5fd8a3713a3 0x237c3c48799123e 0x22044784b2780e2) (w 0x137445389f31576 0x1e243cc87970fce 0x49408748f186d2 0x1e6412b88991642)) (q (w 0x37c43049f38f12 0x313631c88990736 0x37e18880df06f1 0x313459080bd021d) (w 0x92c1a28317017b 0x1c406f8899122e 0xdac18b89f28623 0x37c05e8898862f))) (q (q (w 0x19b205ec7890f32 0x2f454c8a5d151e 0x2264188831714da 0x1e642f588f109e6) (w 0x2843c880df0f12 0x1c446f8b270f1e 0xcfc0938376817b 0x1e3c0508791017a)) (q (w 0x19aa05ec071164e 0x1f41cb40df99ce 0x1f45684317865a 0xe842af89a2865b) (w 0x189409d48f18d8e 0x245c3c6878713e7 0x62c1434a8f8eca 0xb3422880e1151e)))) (q (q (q (w 0x1e844388849024e 0xf6405b84b500c6 0xfbc3cf80070f1e 0x1c0c5f58786951f) (w 0x2c9e5f5870295a3 0x2e4a568cad10f39 0xf0c2db88ed08f6 0x15944e288e70a9a)) (q (w 0x19fc16982a10546 0xca445086cd0af6 0x1e243cc8729157a 0xa863ce86250bd6) (w 0x1e641ff831111f1 0x1c3c784f30f12 0xfbc3cf80630f42 0xa8443843118eca))) (q (q (w 0x1e3418884d70962 0x1e3c27986250276 0x1e843c9879d000e 0x1e1c1f7879f00c6) (w 0x1e4c3ce8a8f15a2 0x18943c342a184d2 0x2f447c43119226 0x17ac3b285fd056e)) (q (w 0x1c3c780630f42 0xc4205ec3ef0f3e 0x1e3405e851b175a 0x129405b858d16aa) (w 0x1e741508491078a 0x1e4c003878f00c6 0x1e5205ec3ef0f3e 0xc462ec82a18d06))))) (q (q (q (q (w 0x1e84003878f017a 0x1e7c3c4879900c6 0x1b5c45040bd87de 0x27ac0f48ae491f3) (w 0x26ec61380cb178a 0x17ac1b6854f14b6 0x27ae18987890f32 0x1c0c07e8adf0f0d)) (q (w 0x2a3e0c580bd0f22 0x2b463c386a10e05 0x1e52572cc031141 0x2b943d04b558ba6) (w 0x15ec568850116aa 0x1e1a280c0bd0f22 0x1a8638187910d42 0x10042d089a30dad))) (q (q (w 0xddc19e88b28b43 0x1a840b789730b42 0x1e6445084b10e06 0x2f9c3b280710f12) (w 0x1e3c3ca8ba90f1a 0x245a2d0c7910142 0x300c4d1833d0b3a 0x1d943c487990dae)) (q (w 0x1e545d4878d17ce 0x160c3c880a10f1e 0x2f454785010b42 0x2ccc25689a08d43) (w 0x3f425f81330222 0x1a8443882cd0e06 0x16842c18be70f12 0x2ea43c682690f3a)))) (q (q (q (w 0x2843c787950a02 0x1e4c54780bd0f22 0x23c22d0c7871866 0x5743d08655024e) (w 0x78c18783150ba6 0x67c0d0891706ea 0x1414281816f067a 0x1c42d0859b0a1e)) (q (w 0x1e542808ba90f1a 0x2843c787890f32 0x2a3c3b280bd0f22 0x2fec4e8892082bb) (w 0x16861898501946e 0x2b6c65046a18e4e 0x1e4c23489db1312 0x276c4c48ca091e3))) (q (q (w 0x141c0c8879308d2 0x23c425888a10af6 0x1e64350878d0a32 0x2a5446f879d0f12) (w 0x13843c880a10f1e 0x2a3c3b2815d1882 0x107c26940bd817a 0x1a86093840682bb)) (q (w 0x21ba478c49119c5 0x1f40e0442d885a 0x1e1c59387928383 0xfdc1138a2c90df) (w 0x124415885f905f2 0xfde2f584d71736 0x245c1fb84b10859 0x1c2cd83431912))))))) (q (q (q (q (q (q (w 0x1e843cb82db165a 0x189443787650032 0x1e7c05e87870f26 0x88c3c6870307de) (w 0x1d521fbc7930f0e 0x89c4e281a102de 0x10b44fa82f8885b 0x2fac07e876500e2)) (q (w 0x1894394870305b6 0x1e1c3c980190f42 0x1e44050878f0f1a 0x1e4c3c3822307ee) (w 0x384652853a8447 0x25dc0a9870309fe 0x2843f787910fce 0x1e4c05e87970446))) (q (q (w 0x10820a9c3ef0f0e 0x281452c8a57084e 0x1e24063849d12fa 0x88c3f743f797ce) (w 0xfdc3d04421817a 0x1e743c387930032 0x1e340a9878f0446 0x1b5a1fbc0bd0f2e)) (q (w 0xac44738c150926 0x1c3c4879905e6 0x169c113834117ce 0x643d083f70182) (w 0x54c3c787870f26 0x1e7421087970f1a 0xfbc3cf80bd0446 0x1e4c00c87a1069e)))) (q (q (q (w 0xf02060c4210f0e 0x1e4c060828d0a76 0xfbc05e82230f0e 0x11a459787028183) (w 0x2ba425880c10f26 0x1e5c60a83ef0866 0x1e743c380190f42 0x54e3c980bd0446)) (q (w 0x22a4334434f940e 0xc42f587ef173e 0x1e645248a750afe 0xd3c3c883690f12) (w 0x153c05e879709ba 0x1e543c380190f42 0x54c3c780c10bb2 0x2f6111879d0f26))) (q (q (w 0x170c1398acb09f9 0xc40d140c18b8e 0x212447641538056 0x23b40bb814c8447) (w 0x133c3ca434f970e 0x26343d0859b14b6 0xfde0b7889c8783 0x277a210cac91281)) (q (w 0x2d9c3c341fd83fa 0x10b63c98bd70f26 0xca41db842b0445 0x113422888a1139e) (w 0x1c0c26b84b11816 0x1e4402180eb0f42 0x166c3c48799085a 0x1e143c987870c4a))))) (q (q (q (q (w 0x1e4c3c68b2d017a 0x2d344f08ae88447 0x1e4c3c3862507de 0x27cc25f8ae8885b) (w 0x1e4c111842d0e06 0x2da111c3ef0f0e 0x1e3c381846d1602 0x1e4c3c38625000e)) (q (w 0x10b61f7879f0446 0x18942168a130f21 0x88c1e287930f0e 0x133e07388fe885b) (w 0x15fe063853b916a 0x1e4c3cc856707b2 0x88c24880bd0f0a 0x10b63c7842d0f1a))) (q (q (w 0x9142db874d05f1 0x26cc483829d0a9a 0x1e842f585fd0562 0x18943948703085a) (w 0x124405e87930f0e 0x10b61f78223078a 0x91c04b81b50b75 0x26cc36e854d053a)) (q (w 0x17f41588703120e 0x129c05b87a10bd6 0x88c24883c5085a 0x18941f780bd0e52) (w 0x118205bc7930f0e 0x10c3c98703097e 0x15d2111c0e10f42 0xe8432f863904aa)))) (q (q (q (w 0x22d424a849b0d2a 0x32aa1e2c57d0b06 0x168c2d3842d83ce 0x27e40c483ff0cd3) (w 0x333c16682d105f2 0x1c0c12183c516fe 0x1a4038861d0eca 0x1e1c36e806500de)) (q (w 0x1ca411180c7021e 0x1e743c987890f32 0x1e1402180a10f1e 0x1e844c6878d017a) (w 0x27ac3ca4189816e 0x2dc3ce81970a2a 0xf1607084608447 0x1b760508aff0f1d))) (q (q (w 0x1b743b282230a05 0x1e3c2bd8189078a 0x12741e042238142 0x2dc3ce82230f1a) (w 0x2f5c050878f0312 0x4945ed42238f26 0x14543c68765024b 0x6242bd85070a26)) (q (w 0x2f43c282230f22 0x140e5f78a708783 0x1e4407583c102de 0x88e05e87850446) (w 0xa821e0c0eb0a05 0x6243c487990446 0x1e52111c0b70f3a 0x124401c8a5b0a26)))))) (q (q (q (q (q (w 0x11a44ed896716be 0x2dc3ce87930e52 0x237c4f542a18312 0x2bfa281c0b70f3a) (w 0xa843c6846101c2 0x2284258843315d2 0xfbc0c482230e06 0xf645a386d68a0f)) (q (w 0x141c3b2851519de 0xa843c685030f2a 0x1e64219800715d2 0x1c0c2f588a90f12) (w 0x2dc3ce88a10962 0xfbc3cf82230312 0x2e8c2ab8c2c8543 0x140e3c780a10f22))) (q (q (w 0xb3c16888a10542 0x1e641118b2b1152 0x1e7405e87850f12 0x88e0c485eb016e) (w 0xa863c487990a05 0xb4416785eb1152 0x1fbc3ce88a11656 0x140e05e8785016e)) (q (w 0x66453c85571955 0x2d1c36b8849178a 0xb444508503000e 0x1fbc59588a9059e) (w 0x1e243cc82230f2e 0x2dc3ce80bd0f0a 0x6242f583ef0f3e 0x1e243cc83108313)))) (q (q (q (w 0x88e57480b70f3a 0x3194333431187de 0xddc51183fb0212 0x2cc42f685570b3a) (w 0x1e243cc86d71346 0x2f43c285830b0a 0x111443880b70f3a 0xcf4050878f04ae)) (q (w 0xc441ab878d0312 0x48c47343118312 0xe044f684271666 0x16143c487990aae) (w 0x246405b879d0b06 0x2841d787908247 0x95c091878f0a1a 0x62419e87890f32))) (q (q (w 0x2dc3ce85830b0a 0x1e341ab82228247 0xb3c1f781890246 0x2f43c283110c12) (w 0x1e7415088a08247 0x2d1c4504223816e 0x2cac16782d10446 0x2f43c285eb1152)) (q (w 0xa8609180b70f3a 0x198c33880710459 0x2f140cc83770aae 0x1e3415086d7024e) (w 0x10cc0038ae906ae 0xb3c16888a10446 0x17ac0918b2b1152 0x2f43c287890f32))))) (q (q (q (q (w 0x2dc3ce83ef0f3e 0x248a091c189067a 0x135c1ff83710ba6 0xd742b3833d097e) (w 0x10c050878f0312 0x1e4c30e898d0f1a 0x1e1c38181230f42 0x168c587842c8087)) (q (w 0x29e427f8ccf0b4e 0x1e7405e87850f32 0x10c3f78797067a 0x48e0c483ff016e) (w 0x10e421d80d10601 0x1d6424888a90156 0xc5c39189670f42 0x1e344c684690a5a))) (q (q (w 0x1e5453c87650246 0x170c27f817d1462 0x2843c787930e06 0x16f43068ca30f22) (w 0x1fbc0c4833d09f2 0x2dc3ce80430f2e 0x37a055c0bd0f0a 0x239c4838a0503da)) (q (w 0x5f466787890f32 0x2843c784ff02f6 0x16f43068ca30f22 0x1fbc0c4833d09f2) (w 0x1e1405b80430f2e 0xf6402d40d1817a 0x124c26986d706ca 0x1e6412b80d10922)))) (q (q (q (w 0x12c416681230f12 0x1e3c3c987031302 0x183465187910142 0x62419e84f90b7a) (w 0x1e7402187970fde 0xda405e8785016e 0x31c51c405b8156 0x1e8430e84d70157)) (q (w 0x1e44050878f00b6 0x260465187870962 0x13e42de85c30c1a 0x10c3cb87ef0246) (w 0x2dc3ce8189067a 0x10e05e87850f26 0x29ba02dc3b51499 0x316455a40a182e2))) (q (q (w 0x92437540b79362 0x34649d8042817b 0x1f8c06fc25907e5 0x48e00c87ad0562) (w 0x174c41480df177d 0x643d6824d0ee6 0x15b416b871081bf 0x91417c87450c02)) (q (w 0x29da0c4c0df0246 0x24740ab888501ce 0x22e41ec80cd105a 0x124425184a91176) (w 0x643d688150312 0x48c12282f9059a 0xb74388412381be 0x48e2ea81228313)))))))) (q (q (q (q (q (q (w 0x2ad2111c41915e9 0x10a150c4a30952 0xefc4934301858e 0x10c1f987e28623) (w 0xc5e15887451276 0xdfa1b2c9491029 0xf045dc43af8686 0xf062f18842877f)) (q (w 0x46400e43ef90d6 0x118c66d41198716 0x1754003881887e7 0x10e630c88d4885b) (w 0xf9c45f8b911559 0x2e1a281c8710c1a 0xa1a283c877162e 0x14540c68c6d01ee))) (q (q (w 0x4c60988392831b 0x20922b3c6791301 0x10a33cc8350c2e 0x3ac55746dd8ba2) (w 0x173c0318ae68e07 0x111412c870310aa 0x1ca616d871c8e07 0xa3c5c489c317e2)) (q (w 0x188c36e87030f72 0x1c0e40780730efe 0x1d1c2f4828f0f71 0x261c25c84d906fa) (w 0x212c039877f08e2 0x1c721bec6230b9a 0x11c41be8acd18ea 0xdf6062862303b6)))) (q (q (q (w 0x2e241ab828f15a5 0x188c039851d118e 0xdf4418407388e2 0x20fc40786dd0e06) (w 0x233410d81f686fb 0xaa40f8838911ca 0x50c44b82fb05fa 0x14bc3108299048a)) (q (w 0x7de0628bbe8287 0x79c5a1897f045d 0x2c545e9878b0a82 0x2d2c40941e782ee) (w 0xb742b4850a8437 0x24f2154c2e905ae 0xa64340450b87a2 0x20dc65887748a3b))) (q (q (w 0x172c2e688ad1086 0x221a381c143051e 0x30da3a6c4db0922 0x18840ed80730a16) (w 0x2d2424584190a5e 0x1eac063874c8a17 0x30da3a6c4db094a 0x142c4a6874d188a)) (q (w 0x2d2445684db0916 0x18843d78c4b0832 0x142e36e837d0e06 0x21cc5bb8b010e1d) (w 0x106426d848b0962 0x3ac5a484710c42 0x21cc37447038b9e 0x12941e885bb0492))))) (q (q (q (q (w 0x12c429780eb0e06 0x188420c84db1692 0x2f42dd470388e2 0x106426d852f07a2) (w 0x1c423a6c4710c42 0x1c0c3a68ab51602 0x188420c84db0916 0x16a381cb4908e2)) (q (w 0x173c449893d07a2 0x1c0c0ed85cd00e6 0x10645a484db0916 0x1ce297862108e2) (w 0x2efa381c5cd106d 0x173440b8837019a 0x1cc3ba824d0b9e 0x1b741be81430a16))) (q (q (w 0x10944fd881280e7 0x11ac40088031182 0x25e462f414388de 0x1cc40281430a3a) (w 0x1b9a285c6dd06fa 0x200c38689b7083e 0xdf431081430a16 0x50e03988050dba)) (q (w 0x26fc5f882db0e19 0x9644e489fd0a3a 0x188414780190e7a 0x14765e385b48a17) (w 0x142c23589711005 0x642e788131002 0x1cc40281430f52 0x67a039c6dd06fa)))) (q (q (q (w 0x39c42988b10212 0x23f455782cf01c6 0x216c3bf814382ee 0x21a21bec8550fea) (w 0x16d6126850b98c6 0x16240bd88fb0425 0x20820bdc2d10416 0x2b3231fc5d50c7e)) (q (w 0x18744c789b103b6 0x18fc418883f08d2 0x28d4109437d86fa 0x76c3428acc8427) (w 0x208231fc469131e 0x16d2342c5d51182 0xdf6039880f06fa 0x142a12fc15104bd))) (q (q (w 0x1c722dac24d0baa 0x208400388311862 0x20822dac4810b6a 0x11a42368831000e) (w 0x16d430e850a8e9b 0x203c1be883f049a 0x110a1bec07310ce 0x142e24885f718d6)) (q (w 0x22141398209115d 0x129410745b5849a 0x1c2ee8820841f 0x219c1be80430eb3) (w 0x187431f476580e6 0x2e6438e463f858e 0x21540bd8aec8f0b 0x10ec2e3842919c2)))))) (q (q (q (q (q (w 0x24d44d081ed056e 0x9413487f510b6 0x21a424e80c70d1e 0x1e142ee863f1042) (w 0xdf402187651062 0x1c8c38e463f901e 0x1c8c3ac88308e47 0x203c1be80430c7e)) (q (w 0x219c3a6807310ce 0xdf641f880f00e6 0x54431483c315f1 0x1f444738a4511d2) (w 0x10c06282bd18ee 0x1c8e14480428c7f 0x31dc128814f0c7d 0x21a43fa874d98c6))) (q (q (w 0x94417747658086 0x1ee400c876485df 0x212a3b2c8670eb2 0x177402188691962) (w 0x1c723c2c0190bb2 0x171c63147879452 0x1e365a580428f13 0x208400c88690f0e)) (q (w 0x3dc34747858f0a 0x27b421d478781fe 0x1d943c288308f1f 0xa3414147658f72) (w 0x3cc34747298e52 0x1dfc394871d01f2 0xd9c54486f68e53 0x124401f8af114be)))) (q (q (q (w 0xcac15e85eb0bfa 0x1d64410804308da 0x21a407e8831000e 0x1f4008828d0032) (w 0x2b8c41e88be807f 0x125c24f85c7049e 0x137447382611102 0x31415e884b0bd6)) (q (w 0x1d6441080430bb2 0x21a43fa885b000e 0x2b7c0c588550032 0x289c418403f807e) (w 0x8c201fc28d007e 0x1c72118c28d0a42 0x1d943bf8729007e 0xdf441f87b910ce))) (q (q (w 0x15e201fc073101e 0x2c8c0e0832d0272 0x6414682450a66 0x15e2196c4190c4a) (w 0xd5c01c437d87a2 0x16642dc47298a32 0x12ba2dcc419047e 0x9de25e8277195a)) (q (w 0x166446c83a3075a 0x5431289c88eb3 0x1d663ac85b68ecb 0x264416c82e703f6) (w 0xb9e20c86250032 0xbea11bc23717e1 0x246c17382370c4a 0xcb420c8729002a))))) (q (q (q (q (w 0x1d9211bc62508d2 0x1ca400a823705ce 0x16da11bc41908d2 0x136c2cc801707a2) (w 0xb641748889130a 0x11a4394862504f2 0x2f041be42798832 0xaf447442e78032)) (q (w 0x189417384da86fb 0x11a4292823704f2 0x642dc87590832 0x106423487290c4a) (w 0x16e647785b685cf 0xbe23acc54d06f9 0xa2400c82e713fa 0x9e611b82790c4a))) (q (q (w 0xe8c1d6835304ed 0x1fe4581882484ef 0x5c14f84a500ca 0x12e424880e108ae) (w 0x85426c84db0eaa 0x4400a8279138a 0xa240218729065a 0x10642348277046e)) (q (w 0x10a11bc0190c4a 0x1c3874277818a 0xa7e1208a3c84f3 0x233a173c14718ed) (w 0x1c3b88819057a 0x2052196c25904ee 0xb9c14b43539696 0xe4222bc353065a)))) (q (q (q (w 0x44299807d0462 0x106422b83270746 0x8c600c82370cf2 0x8c4193cb050085) (w 0x12944f94231802a 0x2862118c2310723 0x110c1b380350a32 0x106400b84a11796)) (q (w 0xd9e195846d0022 0x136222bc355001d 0x4420c862503e6 0x11b4195836708ae) (w 0x10c14489d483e7 0x1c8447382b1057a 0xe3c2488b010032 0xcac1b381f31796))) (q (q (w 0x7ce20c862508da 0xd9e26c848b09b5 0x247222bc4190c4a 0x12bc26d448b819a) (w 0x6420c862508ae 0x4e40e0857888af 0xa3412285331846 0x18fa09cc6250032)) (q (w 0x1dc40218c6304a2 0x1cac0218353000e 0x19e422b8a6b0272 0x9411b823103e6) (w 0xfc3128019002a 0x273 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,170161456337575601869779096912309474443270),(3,8120885333),(4,75264155630653003640676503),(5,1080991469421314214),(7,72846304040972138493558980),(11,119860593524869),(12,139103321989303),(14,119860593524871),(16,119860593524883),(17,80274013601924),(19,26391030702085),(25,62871669760841434258464913),(28,8560262142083443769477),(30,116561655931021),(31,131954348261448),(32,463910897484898340),(33,1474612),(34,170159296342062643736652451794299115651116),(42,127558852092039),(45,8043748803320638677191),(46,1040433780048076967),(48,8781695141205306163377),(49,139103724535895),(53,328789163828887559),(57,136902150586440),(58,557138912068617926376648736870),(61,633898146455049161034263830661),(67,16980295800),(68,14228553877),(71,16979837015),(73,6308732987),(77,42540184482971909164453014456585412758),(78,131402243891334),(80,247725470450524196),(81,80273342496881),(85,14831755346),(87,1751951388109856789),(88,140212619958855378489810073670331843026948),(91,5192923324204753341595912334729302),(94,1085485170893922390),(96,8191322699277344890918),(97,50583239565331),(103,55528894382085),(104,869298643609600052),(107,7859209291242790887558),(108,52232104517700),(109,81923415244853),(110,55531042119757),(111,76472860089334899002753077),(118,391843405895991315),(129,117658348609669),(133,62568921720526025079791752),(140,1013428677844238471),(141,486445391383535689),(145,633901773564549397148510896181),(146,562997787076517929),(147,8389271631),(152,38552297649236088443385209427043041416),(156,557133773322124203129974947912),(157,9445818456959310536905),(158,9445854487955688202424),(159,544758907138594382882588139556),(160,77380587498685011130130452),(161,3911173650675619242025),(166,463926289976598566),(169,37936372719621),(172,10773132750418941878293),(173,10773348923201055662084),(174,8892344075504718643345),(176,131957302001805),(178,131957435982015),(180,810742502202318980),(181,9445872497405053116589),(182,9187518997882446733481),(189,56628540227631),(191,88255274563518880117227524),(192,10847144907794660253702),(193,252559717282696764445979361284),(196,963876435948593238),(198,4685803659968301963383698298781828),(199,1044962119425319062),(201,382846104058011670),(202,1035923583082487942),(204,62128782958640),(210,463918595274367017),(213,9187505485982911357012),(218,8597119588787312271502),(222,18279035132505850278052481566780014636),(228,7181353014),(229,1806001728584532012),(232,1013432526403453014),(233,262474118076930293647676858374),(236,262463237818372264576912883718),(237,1153045214095073481),(238,1044962112981942327),(239,102266259734690),(243,4132534598801587347497),(247,99517144424533),(248,77380144830929270763659426),(251,55528894382121),(254,15905955972),(261,30239925592079),(263,8302007727800557576340),(265,4058562949632722518030),(266,1035925232349929606),(267,8597218685024631701641),(268,72241877799447149084442760),(269,1135017062964985909),(271,8855513641600037798089),(272,116561118470237),(273,42540184495352216104079567238062416041),(274,71938724074897649618436255),(279,4132548085960566751276),(281,1153045214430691535),(283,72846082634999010831032453),(284,8892267504412428329105),(287,123709488226505),(293,43985364615209),(299,68724644716614),(302,3394583752918373408805),(303,309517050082104427102773518358),(307,91816805064798),(309,33249260496571284593238038),(315,1474581),(316,116558836736087),(318,123159530381399),(331,1085493418036633764),(335,77380144830927622167339181),(336,9335065932723589333078),(340,42540184500305487898016371450104266911),(341,454903698095988777),(342,9445872508950931841197),(343,986392784616775839),(352,72846082535910472374567071),(357,8892402629996791210129),(363,869299742987010207),(367,64986515109848999223640223),(368,1013432526067851350),(369,67102467358087024028598414),(370,14647012066189342294020),(371,11073986613),(373,32989308690452),(375,549493036447866899),(376,596757225156464085333815197865),(383,80273342496835),(384,139101174472756),(385,14647138180724011745284),(388,887298196832829572),(389,896305396087570564),(392,68727664648261),(395,7896075762191297069111),(398,11953868503918762827780),(399,11953940561512800755716),(400,11953940565911115702276),(403,8892344059559316570164),(404,8389378095),(406,68916593894194580804001845),(408,1769950940997263366),(409,1026937276964864197),(410,954875284611965060),(411,1026932878649892996),(412,1026937276696404100),(413,1026937276964839556),(421,60480052453383),(422,12027664488512367419398),(423,1248992834102947482976666025335576338830311465),(424,12027736550504854511622),(425,963886876879142965),(429,15034130532),(431,1044962121572868231),(432,963883583378350214),(433,1035942826683719814),(434,7896161282199799799849),(435,1153045214363582672),(438,4612194980716322824212),(441,941292458993025032),(445,67627347927078),(446,8389492789),(447,56630687875127),(448,309519165997544756919495245870),(449,900812294114689044),(450,66498890031626076663390340),(453,1013430327178879111),(456,8892344070555909562561),(458,9187491977934352736390),(462,7181492294),(463,1121502422369558678),(464,15053020595190753755202),(466,923326993851793540),(468,16980115576),(469,67625804152854),(471,56630687899703),(472,986377388634980484),(473,55531914371117),(474,119860593524899),(477,67074370428967),(479,463918594066268182),(480,16913473660),(482,122060220710935),(487,56630687965263),(490,138554371768461),(495,92367298920488),(497,68727664902229),(498,4058707082415199346758),(500,77380144655278989490192553),(501,62128246087753),(503,16912449656),(505,1153045214363574485),(507,1040457422434017319),(509,1787969188669833225),(515,33853834064321745236099138),(521,9445818459157327061168),(526,563017031214735445),(528,67103315764159089451073609),(534,1139536058171293783),(536,2324537473809313357832),(538,463926292258414633),(539,1085495069048692902),(540,76473450434700799750308045),(543,1491011),(549,9150598491986426708088),(553,62129655373872),(554,7932987261437885997188),(569,77380439978843247753101496),(570,9445800442560935329997),(575,1139534415615606868),(576,1966243),(580,539026046698370213314010316848381196312602),(581,50583239565348),(597,463924641380319239),(598,309513422898871268334912380982),(611,4612194980714175078420),(613,68727060684848),(615,40135865565191),(623,213861857525859),(626,3726688205987186515988),(631,486444289657118765),(640,20771459326488736342944161313342373929),(641,170161456398450072011575910210939197538348),(643,2292174756914044807241926277783596),(645,4381527881580363850244113905917993),(646,2535581006945192283979031268245550),(648,8892344074404938391697),(654,5192893616968946864287943627243694),(668,4095641094161963606038),(669,32039928803546089866584084),(671,62129319952422),(676,3763527634444456624148),(677,6241574965),(684,33854018585804027250196524),(687,13429734148748914294828),(688,8322187331),(689,13429788191944442740780),(690,68726724984891),(691,62129319952454),(698,88859811125191751070040070),(699,1139542663026540716),(700,1135037413527748780),(703,3911124121526622298167),(704,508963389318815791),(709,13503521126143398363182),(713,14905478179345219928108),(714,131957436235950),(715,131957436039342),(716,131407076245678),(720,2535578531065519573113300941553705),(728,2150190453584401461496005454520324),(730,17614360195764928077464281604348329988),(732,77380144848943668265984094),(753,138555177050236),(754,463918596079820822),(758,68725852823612),(759,88255274414892394825711620),(767,68726725247036),(769,18777597035544664911038528446848352260),(777,869295895434592406),(779,138546787311701),(788,1751936540138848260),(789,77380144799408473028944017),(790,1769950938648330244),(791,1787965337157812228),(792,103909553528885),(793,1751958533056086060),(794,1823994134176776196),(795,3318039),(796,1842008532686258180),(797,508963389319077961),(798,21763099903434936109023236),(800,22542538678277),(801,3318029),(802,3186967),(803,25994340335139282386731012),(804,574457377200217653260549808178),(805,3350807),(807,3219749),(808,3252517),(810,3350821),(811,3186983),(813,3252519),(814,3285287),(816,3350823),(817,1769972931565568044),(818,16107003984),(819,1783483730447679532),(820,34156213165235035145879592),(821,1819512527466643500),(822,1842030525603495980),(825,14499618272979467206722),(826,14794766178158820032578),(828,138552828133500),(830,8892344072205713907905),(831,3350847),(832,9187564039927108141225),(833,563012082942648386),(834,139104327958615),(835,3252549),(836,3318085),(839,131951194325124),(840,3318087),(842,14942340130748496445506),(843,14757823148216879308818),(844,14610298737421724516418),(845,15052948535398095282194),(846,224307217989731),(847,216060880781411),(848,37783064411060716610093122),(849,32039854998555396720361538),(850,2474706541639984282934696663859250),(852,1157564204669861942),(853,3318111),(854,80273342496875),(857,756685010740740136),(858,1026900988382969956),(860,900800198816596040),(861,954843394345042004),(862,105562915258500),(863,1134987379439861884),(865,1643850149081956356),(869,139102583783509),(871,963850593599782998),(872,819735405523927094),(873,1035908187637710950),(875,32040039506532928642973762),(876,309519165997544756919897989124),(878,2039860),(881,13422321705),(882,76472859994754359093379231),(889,279807395833728110513388732462),(890,56630687752199),(894,60479448473622),(897,16711942244),(901,86871217586308),(909,56631426015279),(913,106115288719412),(915,68726255427661),(917,9445818439364641202338),(919,307042076661112988414421516332),(921,77380107761787543066239088),(922,4612140932571314167849),(923,403595656811166602008797437958),(924,123155101302916),(925,60480052248614),(927,283753167957860360),(929,972895730300788883),(931,454893802491289620),(933,463926291520200745),(934,54406274073127731700604969),(935,118210386124854),(937,454892702778163205),(939,98531513046213137300832328),(940,15905824821),(941,16980377700),(942,1139528367697362984),(944,9445746396616023679121),(945,8302025743298309906577),(950,486444288650321940),(958,2150098843603716459575852614696964),(963,1080982120351064196),(964,8389287989),(965,454896551404675113),(966,12080619605),(967,20771337580031890126993015319470374932),(973,454914145604149284),(978,4026982453),(979,454903698095996969),(987,62129320009773),(992,2150098844208105591415721020260358),(1000,47831507435527),(1005,1013428127954034847),(1007,1044962120432017577),(1009,32989040254996),(1013,9335065933273747882177),(1016,22541464928263),(1017,8892371100951109099721),(1019,77378373745326616365777041),(1020,8389361717),(1021,1116972980930379896),(1023,9445872482560169549986),(1030,16980377684),(1039,2068969203979667413389927084244996),(1047,252559716987521837668862337028),(1054,68725315878991),(1060,8389255239),(1070,77380587521267887567216724),(1072,144296506903556983148246651605430898327556),(1074,68725651497020),(1078,1787965339506745350),(1080,8389378110),(1081,51682885672982),(1082,8191327264451435749459),(1084,112163407962244),(1085,46733271195701),(1086,46733271162933),(1087,1182075619436259730287581555019915068943941636),(1088,68726255534125),(1089,8301967182756440096913),(1090,34088551882774),(1092,1013428127551529110),(1093,4026966066),(1094,1121523313090568342),(1095,12147720312),(1096,60480052568134),(1098,534854477731978009061391564837),(1100,1010192925890988672556984795202),(1101,722987208043732522256977526788),(1103,1040450275608436886),(1104,8389509214),(1105,8154397742013869072526),(1106,5839044627),(1107,56630687899667),(1108,563017031214809165),(1109,633900262407274883261902012628),(1110,1121528813467541688),(1112,30240126828564),(1113,999917328065290399),(1114,32039928803546089866297350),(1115,9335137994716412084412),(1117,9335034403677772824780),(1118,100066162040855),(1119,262470492037476332793191841836),(1120,16979255381),(1121,454903698095767557),(1122,62129319952446),(1124,9445872508950931939516),(1125,43985364615173),(1128,77380587354569826074599492),(1129,6308741171),(1131,46733808001044),(1132,131407076188334),(1133,633901471333153050184327495877),(1134,1040432681274646678),(1136,77380587593332631719485609),(1137,8486484173537817460935),(1139,8389361724),(1140,8389492796),(1141,414377898989232148),(1142,2271904730338006202848682145497134),(1143,16040042590),(1144,15906611325),(1145,32989040255012),(1146,490917101146767368),(1147,4612194984565687156772),(1148,309518259192499585904208871490),(1150,34088551882790),(1152,486444291267928137),(1153,727939574434689301093657149446),(1154,454892702644117542),(1155,8389492828),(1156,54431530385428),(1157,47833655304213),(1158,1121520017173307590),(1159,1026930679088848965),(1160,6308716599),(1161,633901471333153050184327495884),(1162,103912238432348),(1163,43985364631593),(1166,414377898519330836),(1167,454910296508121096),(1168,40136872591401),(1170,8412616117598292582454),(1172,819754093932625941),(1173,9335065931073985847380),(1174,10773389486384832880644),(1175,12818792558),(1176,58337607600906981700640817),(1177,46732935602212),(1178,563009333223923732),(1179,8523296573793340145704),(1180,486444291402006590),(1182,633898146602654646518383493313),(1183,55617265986633109827395657),(1185,68726725271643),(1186,46732801359908),(1187,9445746394417134690449),(1189,869299194035675185),(1190,1121513967375269942),(1191,30240126844950),(1192,8412201745201760739369),(1193,1040455223477985487),(1194,9445818456959042101453),(1195,563000534983155732),(1196,454903698095939622),(1197,1040437078246473768),(1198,68725181440053),(1199,563017031214735452),(1200,68723168157741),(1201,563017031214342189),(1202,9445746396616157954207),(1203,8302025743298780012703),(1204,1319612968828518444),(1205,68727664713781),(1206,563012082606710825),(1207,97926681115942210632744964),(1208,68725315903541),(1209,40135395975206),(1210,508967236468842544),(1213,8389320789),(1215,33539064520742),(1216,67077793439838),(1217,495452590436966473),(1218,1013430327178879126),(1219,1013430327178879174),(1220,972895730301067411),(1221,563009333827960868),(1223,9445872500154771898583),(1224,869299743725289634),(1225,8412616123095850827796),(1226,62129319755814),(1227,60480052568102),(1228,596757225156464094129975386278),(1229,846777897162416149),(1230,3136216737647807332357),(1231,33551491928950896100589612),(1232,8389304380),(1233,68726725238869),(1234,62129320009766),(1235,47832446959624),(1236,7584145475),(1237,62129655570480),(1238,9297983259302731743356),(1239,9445746394417000456393),(1240,9445872500154570481865),(1241,77380144655277889709949087),(1242,9445818456959444779215),(1243,9445746394417134698655),(1244,9445818456959042117839),(1245,563017031214735420),(1246,51683154124822),(1247,9187564043225643098296),(1248,9187564043226247266488),(1250,1085473625552068770),(1251,77378373745326614956466321),(1253,8560329633398039961622),(1254,1040435979876753583),(1257,1013431976379195542),(1258,846777897163235461),(1259,77378373727279777565171813),(1260,1080990368634101844),(1262,8892371098751414640836),(1265,9445872500154973249752),(1266,495452589698654246),(1267,9445818464105330507885),(1268,70126220906302428157116551),(1270,2535563671855448907461402672087084),(1271,3910993502292410744876),(1272,56631627399206),(1273,8892344074404737130689),(1275,8486502191785355886792),(1276,1139516821281816738),(1277,68725181661237),(1279,68723436593188),(1280,32039670540121858879045636),(1281,9298185943824139460677),(1284,382843355748802580),(1285,869296994543485073),(1286,1787965339640979460),(1287,869298094524989503),(1288,508963389520142377),(1290,262473513614020486333089488900),(1291,508962288800735305),(1293,12885917748),(1294,17249050865),(1295,50583642480660),(1296,563017029335531597),(1297,4161200147),(1298,869295895434485910),(1299,968380035106267295),(1300,968380035039142047),(1301,981897982156275784),(1302,40135395975204),(1303,463924642386993193),(1304,62129320009798),(1305,119860593524928),(1306,3691388975),(1307,454910296977907753),(1309,29140346839060),(1310,77380144830927622167199917),(1311,7121289989799294664863),(1312,869299193969549462),(1313,7584178256),(1314,29140078370836),(1315,118210386387095),(1317,138553766846531),(1318,8043748802220925706402),(1319,68727060865084),(1320,9298185950420471021628),(1321,8389484636),(1322,68725651243067),(1323,8389361723),(1324,68727060791341),(1325,68727060865116),(1326,8187682863),(1328,6308634671),(1329,307042983687519092713074475045),(1330,46730720731144),(1331,33853833906678163944341542),(1332,1040453574210543817),(1333,1777731),(1334,391853304319385607),(1337,56631425687559),(1339,262473817100029646078455365636),(1340,495452588557656105),(1341,54429986775062),(1342,455617248938149355001932865606),(1343,59380540940356),(1344,307042983687532610109160570924),(1345,876638),(1346,9335137974922451017890),(1347,454917444675936324),(1349,76472860093845647872565441),(1350,72846340826363998915141768),(1352,563009333827764284),(1353,414377896304517125),(1355,110016824881920224040419396),(1356,55528558764037),(1357,1040449725718405270),(1358,6107619350),(1359,8389058613),(1360,20771479616315401206964439781539463174),(1361,7181475908),(1362,7382483003),(1363,8892262985418564313228),(1364,13429734148748914294845),(1365,20771479616321144268780476713712910342),(1366,2271899778577775274351287710793772),(1368,15052921508301967499268),(1369,9445818460806795624557),(1370,981902380337037398),(1371,972895730502393991),(1372,50583642480708),(1373,55530236723205),(1374,13503566162689428013134),(1375,454910295300022313),(1376,9445818439365111021713),(1377,1040453574143418569),(1378,999917878961037335),(1379,1004420928095387807),(1383,486444291670548557),(1385,8560329690579020873862),(1386,574473094970082798742581878982),(1387,65289669010057028514799751),(1388,508966138433806377),(1390,8892267488468435869836),(1392,8389304402),(1397,869295345141883030),(1398,17614360195764928077450771906454241284),(1399,56631426162767),(1401,936845489248256133),(1403,55531511914501),(1405,9187564043775398912183),(1406,968375087236694163),(1408,9445746394416597770399),(1409,46732801130504),(1410,8892344059559316725922),(1411,9445746397715535339721),(1412,1135006070466060309),(1413,1139547059529613432),(1414,508963389319012425),(1415,62127776063527),(1416,6752265023136403062824),(1417,55531511914569),(1419,62128715882575),(1420,2150168177918503742550628840783876),(1421,10810269458237556883522),(1422,454910296507981865),(1423,4612194981816908029993),(1424,1842020080779714564),(1426,68726255427657),(1428,454914145604149268),(1429,8389509182),(1431,999917878961954975),(1432,52232909922324),(1434,47834259308599),(1435,5839020087),(1436,46734747664437),(1437,5704802357),(1438,696387),(1439,8388993063),(1440,8302030245798761267240),(1441,30240126918697),(1442,1139534415481462938),(1444,1121528813467713737),(1445,8389304373),(1446,77380144799411771899830473),(1447,7248584771),(1448,9445818456959444811921),(1449,9335137992517187502225),(1451,8301967182757513912470),(1452,16980435031),(1453,5839020054),(1454,1040455223679312073),(1455,8191327264454925869188),(1456,1139528367697477686),(1457,65289853509024612403519621),(1458,55529833930793),(1459,8892344075504718577857),(1460,16106971203),(1461,8707908163812835532964),(1462,348489191426497603892315798599155198771376),(1463,505138779740014902056903049349),(1464,136353804878016),(1465,1153027619828400191),(1466,423386197419933718),(1467,981901280825409620),(1468,131957436039345),(1469,122060287959175),(1470,1842018981268070406),(1471,60477300727830),(1472,68723168157716),(1473,68727060881470),(1474,1121520016703283359),(1475,262470492037476332793527459884),(1476,9445854489055199830200),(1477,4612235519709502054470),(1478,8301904128514037088368),(1479,51682885484599),(1480,67077793103919),(1482,1085494517682479270),(1483,1153027619828400189),(1485,9445746397715199139900),(1486,72846082535908822301819039),(1487,7382720599),(1488,62128246104143),(1489,262472003526792244406432153644),(1490,147019596829555599771721415410340885545004),(1491,252559716987521837668862312452),(1492,1071983720276877513),(1493,262463237744553761983627837444),(1495,8412679160296561352741),(1496,2028404386586195586886435954900998),(1497,262460819745340580137078677510),(1498,123159933731020),(1499,9445854489054595784873),(1500,495452587550883862),(1501,56628540252207),(1502,999917878961954963),(1503,454892702778335252),(1504,1153051809688305837),(1505,1135026966690889852),(1506,67077793480783),(1508,8855477612800871088297),(1509,66498890031625530464845957),(1510,83018832584712),(1511,47832917008437),(1512,37480722248663321169739820),(1514,454892702644117512),(1516,3726656680787848798228),(1517,391853303446970388),(1518,68726724976693),(1519,55529364168745),(1520,12684009522),(1521,454910297112125460),(1522,262463237744594295481530769412),(1523,563012081533165641),(1524,9445854487955084157097),(1525,8892344059559316627615),(1526,463901001410486280),(1529,454910296508039221),(1530,8302025743299115614367),(1531,2150170652891555898194179481714692),(1532,68725584339012),(1533,563005484866117705),(1534,56630956449865),(1535,46733808082964),(1536,454917444138770437),(1538,12148039780),(1539,46733808074805),(1540,508967235126427693),(1542,8302034753247283642569),(1543,262463237855265752722788368388),(1544,855784546662424726),(1545,2150158270771006118243477641109550),(1546,68727060881502),(1547,981897982156013608),(1548,9335137992517187502287),(1549,8855419053362740609158),(1550,141303419248764),(1551,123157382602773),(1552,56631627382820),(1553,77380144848953015792959657),(1554,77378373745326615627579551),(1555,563012082606833700),(1556,8449500604049652498486),(1557,418881500093194260),(1559,77380144857960215047700649),(1562,9298172442926566744188),(1564,9335169517714511872120),(1565,10847144917140509089798),(1566,1040435979876753577),(1567,62129655119919),(1569,16980115540),(1571,7121267470701042122914),(1572,1139534415615606976),(1573,1121515616441270326),(1575,307042076661112990063823175724),(1576,1117006517712838776),(1577,139100435415094),(1578,1013429776953188485),(1579,238718270792957957),(1581,8043708269821393158276),(1582,8855477612801408032937),(1584,727939572700690847966047551493),(1585,8389042226),(1586,33539064520726),(1587,131397948465174),(1588,8275502925988131232969930811449410),(1591,1819512527668027438),(1592,12684025909),(1593,9335137992517187502272),(1594,9445746394417134674079),(1595,8389042212),(1596,98966181159044),(1597,74960780054225078624641065),(1598,46731995824133),(1599,633898146602645627224366383278),(1600,9445818456959042052255),(1601,14905446627756126617644),(1602,139103723774005),(1603,62871780490838325389942929),(1604,463918595274473513),(1605,77380107959970117470134462),(1606,508963389050642505),(1607,508963389050380329),(1608,508963386433019926),(1609,6241558564),(1610,139103656788055),(1611,62129319927895),(1612,1842008535035191302),(1613,391853303447068713),(1614,8265010644216184242345),(1615,508966138433347621),(1619,459414994439020584),(1620,7121298999747529744529),(1621,3910970979345934680104),(1622,1013431976379195590),(1623,7181492262),(1624,68726255165481),(1625,58830650777673),(1626,5050889511737605900083867579678920),(1627,56629546967087),(1628,16980377687),(1629,8302021240249244057759),(1630,9445746396066469290143),(1631,8052379075887457752606388582162453),(1632,1135030816122527868),(1633,1044962120633180246),(1634,463924642991120452),(1635,2150170653798176453410861072367660),(1636,495452588758982663),(1637,50583239294995),(1638,106115691372707),(1639,7382458423),(1641,454910297112125493),(1642,454911396825079828),(1643,8302025743299115614371),(1650,4612194980716322824252),(1651,1824004582758588422),(1652,21441953300487),(1655,1080991469421576390)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695797 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7063a080070e89 0x1c3ee874d0ee1 0x2fac00c867906a6 0x704312872b0086) (w 0x10c5a5870e83e7 0x6433c81c1160a 0x2b020f9c1f30463 0x1c2c24882db122a)) (q (w 0xe3c11180810ec2 0x17ac184830b001e 0xed400e8bc30042 0x11b420c86250032) (w 0x2063958042801f 0x1c8431287f90dfe 0x189409d84910032 0x3c23686251602))) (q (q (w 0x1064312836703e6 0x4e401f81f308da 0x1154185838c801f 0x1bfa09dc0ff01ee) (w 0x1c2a0f9c469136e 0x10643128469136e 0x26244c28a4c8447 0x7222ac46901ee)) (q (w 0x11a407f838b1112 0x115c22a822288af 0x1064312800f03e6 0x7ca007c139007e) (w 0x330a0f9c4190c4a 0x18944d744578a32 0xf2c26d463f88d2 0x1d562348ab68e53)))) (q (q (q (w 0xb644e2856f18fd 0xb561d182d51322 0x854209863f0bbd 0xb5452082870032) (w 0xe9407b86250832 0xa340f984f30eaa 0xe9407b82d50506 0x106431284f30eaa)) (q (w 0x4ec309441383e6 0x18941468533053e 0x31fa14fc4690832 0x90451e856f0a32) (w 0x10643128613039a 0x29c378456f8746 0xa1c0ca8215043a 0x14643aa821705aa))) (q (q (w 0xa7c23484190c4a 0x1d6449e419583e6 0xe8c20c801910b2 0xa2431281950086) (w 0x656234889f0ade 0x65407f80f70749 0x83a07fc1f30826 0x9e4388419588da)) (q (w 0xcb41a941f381f2 0xe940798230841f 0xe440e0839103e6 0x2bac2cc8c2e83e7) (w 0x1894146824511ba 0x12c42dc42158746 0xac44748b9b0a9a 0x19e420c862505f2))))) (q (q (q (q (w 0xa5c10742178032 0x10c10b824102d2 0x85411882db0e56 0x189400c86790382) (w 0x3c07f839103e6 0x3e01f80730272 0x1c345f5874d0edd 0x200c00c88130fb2)) (q (w 0xfc312872b0086 0x28aa07fc00f0e7a 0x118c4dc895507e6 0x3c01f862501fe) (w 0x200400c821a81ff 0x3fc01f873d064e 0xa341f4400f801e 0x23a40f5826481ff))) (q (q (w 0x177433c41398576 0x7ce2ee827c82d3 0x7cc4138a290e25 0x18320f9c00f0086) (w 0x2472107c5b70af6 0x54410ac259183e 0x3c3ba8837102e 0x17540f984910ba6)) (q (w 0x186c4c8856d0c02 0xfc30d87ff007e 0x85e16c8ccd13f2 0x307c10a84910281) (w 0x20dc0a885d5102e 0x174c30d82590eea 0x7cc30d821701fe 0x20aa07fc03f001e)))) (q (q (q (w 0x32e44134215992a 0x86e078810e842f 0xac441b8bdf0ee9 0x8c62168828843b) (w 0x7cc07f800f0439 0xfc30d87ff0ba6 0x1e8a07fc00f0e92 0x188c3d7421d852a)) (q (w 0x98405f8bb084f3 0xa5e5a588168513 0x263a16acb4b0f89 0xe52196c61508d6) (w 0x594282439187ea 0xa4428f82810fbe 0xfa63d781658316 0x1eb40f7892919a9))) (q (q (w 0x11bc2358c4b0f56 0x5942e687b107d2 0x59413c8bb683df 0x249421e41ef83de) (w 0x9e627485c31252 0x9e21f4cb4b0f55 0x1e8a13cc7b1124a 0x10a0b2c16503de)) (q (w 0x142a0f7c7b112da 0x5444c5876d0176 0x1d9c10e81ee87eb 0x7be2e687b902ca) (w 0x7be0f785cb0f79 0x1d9c3d88b1d0db9 0x104e3118b88843b 0x1e8c10e87a90f5e)))))) (q (q (q (q (q (w 0x7be0f785cd02ca 0x7be0f785cf0f55 0x1f2a10ec28f0825 0x2062209c7691962) (w 0x142e4b6842d9696 0x1ddc3b8836d0edd 0x9dc209821d0a16 0x17342e880430b9e)) (q (w 0x1f0a209c1ef02ca 0x142e3e287cb163a 0x172c2f1451f8ed2 0x203a209c4130adf) (w 0x1dfc4258043163a 0x16e410e87d28b73 0x54409f421d9042 0x4fc2488734827f))) (q (q (w 0x17442e7821c8b73 0x7bc0b285cd0826 0x213a10ec83f03df 0x153c47b4413963a) (w 0x153c60f876c8bbf 0x1dd441b85d10086 0x184c2e588428c27 0x184c2e788168c27)) (q (w 0x5940f785cd043a 0x7be58e881682cb 0x166c3e480730b9e 0x8762e6883702ca) (w 0x1f244df824505e1 0x145c10e87750522 0x1f2210ec7af02ca 0x87436e42f18c42)))) (q (q (q (w 0xe8c2058912843b 0x6ac40a4395872a 0x2704235878d0357 0x5942e885cf0b9a) (w 0x187c1c883948c27 0x174428580428723 0x1b821cac5cd0b9e 0xe54238807b051e)) (q (w 0x145c30f8613051e 0x2c74039407b82ca 0x10c0cb859b0536 0x2b4c1c885e9072b) (w 0x1ec3d887ab0ba2 0x145c30f85cf0b9a 0x17d40cb801102ca 0x17443c640118ade))) (q (q (w 0x178c14885cf0ee2 0x335203dc0110b96 0x1ddc3b78773019a 0x22b4235816d0356) (w 0x1744021807b1382 0x59400885cf0b9a 0x17444b580428023 0x178c2f580110f56)) (q (w 0xe42008c5cf0b96 0xe543b3407b80be 0x5b63d18299052a 0x178c2e889fb0085) (w 0x1eac3d68b61084a 0x17a21c8c21d0b9e 0x1eac1c8846b02da 0x59428b861f0b9e))))) (q (q (q (q (w 0xe462e687b1043a 0xe5602f8b4906c1 0x38436788730d75 0xd9c26444258962) (w 0x10641ca842501e6 0xe5602f861f06c2 0x1acc35d8b1d0d71 0xe5407b83570d6a)) (q (w 0x1424282805f0b1a 0x442e785cd0bce 0x59428b85d10086 0x1c5207bc27b0522) (w 0x147c039870112b2 0x1ad213dc8ad0b36 0x3cc58886b912b2 0x5bc0c888ad04f6))) (q (q (w 0x1ec23580090a12 0x3dc2e589c1115a 0x441c885d10086 0x59428b85cf0b9a) (w 0xe7c28f4009843a 0x22344cc816f04f6 0x22b42e780091382 0x145c10e85d10086)) (q (w 0x992004c5cd02ca 0x1da415e8151019a 0x178c2e780430f8a 0x17442e687cb0b96) (w 0x24148828f043a 0xda403987a28013 0x460b280090b36 0x1ec42e7816d0f55)))) (q (q (q (w 0x1ee00485cd02ca 0xbf40f8841f0dbd 0x1e8c122872d05f6 0x10c58e876700f6) (w 0x443d485cd0f62 0x187c2e780090f56 0x174410e81650a2e 0x204c03188028013)) (q (w 0x18e09d889e8023 0x114203dc0e10ae9 0x1412077c0ef068a 0x17602e81df0432) (w 0x177a07bc3b31749 0x4ee2a78a91112a 0x1dc202ac05513d1 0xe20b2c76f0626))) (q (q (w 0x3ac388416d98aa 0x7c600e8c1a8323 0x7c210cc3651051 0x17c436b41f18042) (w 0x9ee36587c4843b 0xdb461382b11335 0xe021b2c31319ca 0x11fc26d436d8b06)) (q (w 0xf021c8c9471256 0x10440f843958b96 0x145e03987c2884b 0x9342e58c630781) (w 0x17ea004c0090dba 0x32fc333451f857a 0x17462e688068adf 0x177e38a84bf1051))))))) (q (q (q (q (q (q (w 0x145a2f3c2990f85 0x10742e845178b36 0x178c2f58517101e 0x11bc40188011182) (w 0x275c403451788d6 0x178c3e1862317d2 0x179c34085cb101e 0x145e28b80091012)) (q (w 0x3ee07a80fb0d79 0x12c425f8c8d0ee5 0x104425c8c168ba3 0x76c23484db09aa) (w 0x15de2bb86008bcf 0x15342fb86010f05 0x110408d82b10922 0x10a309c0cd17e6))) (q (q (w 0x10bc3174615852a 0xc4c309442f8b92 0x243bc85cd0eee 0x10c2cd80730c42) (w 0x320460b4295852a 0x184e3808cbd0cfa 0xa543b8863f88de 0x18fa14ac7750c42)) (q (w 0x27da31fc7750c42 0x1a0600484bf1372 0x1dcc3ae89710c2d 0x1c0416080430d02) (w 0x1cc1b486210e4a 0x1dc414a87750b36 0x25c402146818c7e 0x185c14a87250582)))) (q (q (q (w 0x1a04235875d0ee6 0x1c0431f87710eea 0x23044bd8782852b 0x2d0420686da8c7f) (w 0x11bc2e884d509b2 0x1dc431180090ef2 0x174614a877f0c7e 0x2434471838b06c5)) (q (w 0x11ac4db84bf18ea 0x241b485d10ee6 0x106c36d43638c46 0xd8c3b7847109b2) (w 0x30543c1438b8c46 0xe2c25884bf0eba 0xa543bf80090ef2 0x32f44d78c16852b))) (q (q (w 0x1dbc2388b01052a 0x1dd4380862306c6 0x1dc42368612852b 0x1e043128773000e) (w 0x26dc3804363852a 0xd8c312841908d2 0x17643bb43638eea 0x17462a7837c8717)) (q (w 0x15f44c0826b06fd 0xb44286426b81d6 0x2cac66788a9096a 0x1a062f58b9f1142) (w 0x2512359cb5d02d9 0x3342e285c309ca 0x161453085a689cb 0x1cae00383de8d97))))) (q (q (q (q (w 0x164a21cc4150871 0x258c4dd8c69056a 0x22a41d045938bd6 0x19ac19485850966) (w 0x194c2c9815b13fe 0x3a40728b210c6a 0x31da2c9c5eb12c6 0xca422483750062)) (q (w 0x95c5d1465380de 0x19ec16988710892 0x93c55047358396 0x194c39a82b50aca) (w 0x17ac1f589630b26 0x10c07480e501d6 0x1d9c38082db1482 0x1dec3b580e101d6))) (q (q (w 0x11444528bf681d3 0x29742d3456584ae 0x293c14445938b0a 0x17ac4b182b5049e) (w 0x18bc1288c628513 0xdbc2c982890cce 0x1a42f589630aca 0x20722b2c3eb16b6)) (q (w 0xab2329c8630baa 0x9dc3f142ad8c36 0x9de15882c70086 0xb345bf853906fd) (w 0x186c07586e91582 0x2d6410a42c79182 0x9de13b8445058e 0x2dfc37e860704d5)))) (q (q (q (w 0x3ac13b882113b2 0x111413d88c11036 0x7ac4d5427796b2 0x127c2c2850c858f) (w 0x1f742158381120e 0x24c2c283eb103a 0xc44201837886ff 0x57e0af80428703)) (q (w 0x10a162c2c50085 0x175c021453990f2 0x17762ee80428baf 0x10a2edc5db0085) (w 0xa2c02142938526 0xa7612c829c8517 0x10a14dc2590535 0x27540214607911e))) (q (q (w 0x1bf652080428c37 0x10a39aca290085 0x1ccc021474d947e 0x1d5649f80428e67) (w 0x22206bc0d70085 0x3044021408984b2 0x1d7612c8c1e8eb3 0x10a3b0cb9d0085)) (q (w 0xb040214765980a 0x1de612c8c788583 0x10a3c2c2591611 0x5a4021478d988e) (w 0x4612c801082d3 0x10a12cc25904f1 0x235c3a9404386ca 0x2440d42798636)))))) (q (q (q (q (q (w 0x39c3f843659046 0x2e1c07382708f23 0x174c118831914ee 0x10ec0f48031084e) (w 0x34c48e887d0882 0xa841ec85d7049a 0x2d843f0882d0922 0x135a069c019102a)) (q (w 0x20aa150c40905c2 0x2de40d989ab00c2 0x30945d782f9044e 0x1d140b5857105ae) (w 0x18042a688310032 0xb3432440618c3a 0x7d41c38389175e 0x15dc26b85d31782))) (q (q (w 0x2dc03088bb0976 0xac40a387110c02 0xa84126887d1266 0x48c5b0881501a6) (w 0x1862eb861d0032 0x8cc26a81d11569 0x334a05bc0d30c3a 0x5ae18984e90b86)) (q (w 0x175c40188150462 0x1874300854d00c2 0x11dc05b41d181a6 0x742030c0610bc2) (w 0x187430080610ae2 0x20542eb863101a6 0x19e2030c01916c2 0x2de40a80611696)))) (q (q (q (w 0x1eb413885c715c1 0x34e0308679102a 0x26841588ca90dd5 0x19e440a80d3059a) (w 0x34e05b829300c2 0x1a0c0e8c5db1051 0x1b5a118c7e1105a 0x17ac306887107ce)) (q (w 0xb0411888308467 0x2dc14980d30322 0x1eb403086790e8a 0x18424e867881a7) (w 0x32c1724231902a 0x12dc22085c70d62 0x32e1cd83111442 0x8cc150c42715c1))) (q (q (w 0x1eb43f0882d0196 0x183443883e70462 0x18433c85eb102a 0xb3405e82f88197) (w 0xac441886250196 0x19e42f582310bfa 0xc421840bd80c2 0x10a431a8c7d00da)) (q (w 0x31c57084410f22 0x19ac06987730fc2 0x241c0f6882d059e 0x19e42f582310bfa) (w 0x1eb4168881500c2 0x49c42483768197 0xb96506810e85c3 0x1f8441682a10a05))))) (q (q (q (q (w 0x180a150c1ed0bd6 0x160c01380ad1402 0x2aac0a986d8804f 0x5d401384411662) (w 0xa8463282a512fe 0x1834438859f0b06 0x2f452d85550196 0x17ac11885fd120e)) (q (w 0x18433c87e1105a 0x34c3b988150f5a 0x3540a788b0804f 0x3544ce8264815b) (w 0x32e59886d6817b 0x1b3a069c14904c9 0x1c42079c0f901e6 0x9c05b8723144a))) (q (q (w 0xac424e85fe81f3 0x160c36b84ac8463 0x40c3a682270b4a 0x9c13487e1105a) (w 0x8c44d1872701f2 0x18433c80b70a9e 0x1c4407988e9102a 0x3e403086790a9e)) (q (w 0x2de05b81d1004e 0x2dc4188b4b064d 0x20540308679004e 0x279c47440618e8a) (w 0x1baa05bc2b105da 0x23bc16540f3883e 0x17ec26b854d0962 0x255c2e086eb0922)))) (q (q (q (w 0x189407980c518c6 0x20c400c8835057a 0x3ce4188745064e 0xbec17e8189062d) (w 0x91407987ad0c4a 0x318c41a40f99062 0x20c431281230207 0x1eb407c8293049a)) (q (w 0x40a07cc77301e6 0x3cc3d6824d01be 0x21a06fc0f9032e 0x2d0c5f240f38bc2) (w 0x40a091c24d04e6 0x253430a824d01e6 0x40e0648c5681e7 0x52447e82cf0245))) (q (q (w 0x4f44144123829e 0xa8c52e8c12827b 0x23a45e285a51286 0x17ac45488a11656) (w 0x7400b8c5a8313 0x8c6204842483a3 0x213424e85d91045 0xa862f58a4f0bfa)) (q (w 0x18d2152c03301a1 0x24b2176c77d00d6 0xc5e2a7855712d2 0x30321c3c625128d) (w 0x1f6c38343898832 0xa1c13388448813 0x21c41be82cd0a9e 0x1e02133c369001e)))))))) (q (q (q (q (q (q (q (w 0x305401f829f027e 0xaf4133884d10ae 0x17742e785d906d2 0x12c405a801f0026) (w 0x11a43a18357177a 0x28c40074013832a 0x4c435884f10b2 0x173c2ea85d906d2)) (q (w 0x11a43a18357067a 0x153c0c44013832a 0x2f2c4c38230827f 0x28c442c426788d2) (w 0x8dc133833d06ae 0x21ac35f884f001e 0x11a455b85d906d2 0x1c5211bc0190b9e))) (q (q (w 0x3c2ee837d0a9e 0x8dc3ed85d906d2 0xfc28886f8853f 0x177415e83690542) (w 0x173c234829f046e 0x7c0098454846f 0x7c2009c409046e 0xe2203ac0750b36)) (q (w 0x174442a42378972 0x17742ea8859046e 0x8de5ae85d9108a 0xa7e2088bf50e2d) (w 0x1d611f823700e9 0x14c3474237853e 0xd5c13380b5071e 0x65411b89dd1536)))) (q (q (q (w 0x11a403a84110646 0xd6456b845e80a7 0x2d45fa810080eb 0xc8c03a81950026) (w 0x1c7203ac4690822 0x12c425f833d0ace 0x14c03a89d308be 0x2e04390407588d2)) (q (w 0x16ac1eb42378e0a 0x1de401a803b072e 0x8dc25f8b0713a6 0x2ec2ee85d50026) (w 0x11a4208832300ea 0x21d40594035832a 0x31940f486090b6a 0x9343f188851162))) (q (q (w 0x1a0c3d8403b8962 0x189c01f803b0f7a 0x106424781110cca 0x942e7801707fe) (w 0x1de426984d50baa 0xda411f89d301c2 0x4c21f85d908d2 0x12c405d803500a6)) (q (w 0x16c22f403b8bba 0x8fc08c8101130a 0x16e01a801308d2 0x2d444489850041) (w 0x189a03ac03508d2 0x135420c8567007e 0xcf42ea85cf09a6 0x1d402d84bf195a))))) (q (q (q (q (w 0x14c23483690076 0x1b4454f86be8077 0x110c19585d50026 0xd401d81190bba) (w 0x2e4247401388d2 0x4c01084b908ba 0x4e2348035047e 0xd631282451845)) (q (w 0x7c201dc03f0fa5 0x4c25284a1047e 0x14e01a8730807f 0x28cc31289b703a1) (w 0x129401f8419047e 0x4e23480130942 0x1d0438787610f89 0x106431289b6807f))) (q (q (w 0xabc5bb405b88d2 0x2e1c2c689c5076e 0xac40f685b30b76 0x124448385fd0a9a) (w 0x12c425a84b309ae 0xb343e286251396 0x1d0440e851903ba 0x106438780eb0fba)) (q (w 0x1d613b88250bd6 0x3ac40d8177077d 0x2d640928824816b 0x2e640a81a51036) (w 0x2e440080750169 0x22aa03ac817102a 0x1784312803511e2 0x30bc2588c66816b)))) (q (q (q (w 0x1f143128245016a 0x9dc41280eb102e 0x18244e540b5902a 0x3da05cc0eb03ba) (w 0x3194259860914f6 0x3dc1bf844c81ef 0x200440c8a510a9e 0x160c05c85210a2a)) (q (w 0x17d43ee881d0b0a 0x1a0c40c40f781d6 0x2e409288010a26 0x1f7434080f70ee2) (w 0x17ac135881b103a 0xd141b940b9902a 0x74c26c83fb0622 0x18941398667170e))) (q (q (w 0x9342a48961017e 0x12c425a84b30f8a 0x272c01f82d1059e 0xebc40d851b03ba) (w 0x1dc405a880108ee 0x2e44108075102e 0x20543ee881d01d6 0x205201fc5eb0bc2)) (q (w 0x64621407584ee 0x32e42ea8b61016b 0x1f6c3de40b9888a 0x20944218721106a) (w 0x2d605a8c5281ef 0x2032080c28d1939 0xf7a05ac0f7016a 0x30f442c411192e6)))))) (q (q (q (q (q (w 0x169c5d08c4e8233 0x17744828b9f0b4a 0x2e4412856107be 0x265c08c4195816a) (w 0x169c5d083bd0e5e 0x6541468b9f0b4a 0x2e43de87d70ac2 0x4440074119816a)) (q (w 0x1f5c4218119171a 0x2e605a80b90f7a 0x289a088c8c10c2d 0x1c44094119851a) (w 0x12fc22e84690342 0x3f408c87830cf2 0x210c3eb87210f7a 0x175a08cc4330cf2))) (q (q (w 0x1cb44fc82f7053a 0x6562f080190c3a 0x19c21e84290c51 0x1b14344831f0eba) (w 0x53c1de85630d82 0x6840ce85a50b4e 0x1bf44b980ff120a 0x1c4c3d7877501fa)) (q (w 0x4440ca87e5104e 0x1ebc4fc8100832b 0x278c0f841018e92 0x8de23481db1362) (w 0x27e417c82430dbd 0x40400c861d0e5a 0x40605c8119032a 0x135c37088831891)))) (q (q (q (w 0x6563e985a707fe 0x2dba11ec23d05bd 0x312435e83330216 0x1640d381ad0952) (w 0x174c14382830136 0x77c08b81130112 0x3f409981370eb2 0x1cc413d823d097e)) (q (w 0x6bc28e88e080b3 0x1e8c143828312b6 0x8f402c856d032e 0x3f425f8731032a) (w 0x14fa02cc7a304f6 0xa1c4ad87cd0196 0x169c20083bd019a 0x16460e87d30b4a))) (q (q (w 0x1f0c3e487bf0222 0x9ec07e8759032e 0x1c1c3d184330232 0x1644b9876880b3) (w 0x11a422e40598f86 0x1f2425f80fd00b2 0x40438387a304f6 0x84405c84330232)) (q (w 0x71c16882050412 0x16616682010386 0xcf41ab89950f99 0x175454f87d68113) (w 0x2e64e98a470f46 0x28ca080c4bf0e0d 0x1772085c4a50942 0x33ba05cc1010172))))) (q (q (q (q (w 0x44e00483690a7a 0x44c2ed83c50325 0x1da405c87c50202 0x2d2c2e987d68227) (w 0xcf448f87cb0bb6 0x1f143b480710226 0x1945e641138172 0x75c0b3805d031e)) (q (w 0x31745e4818d039a 0x1760c585150bb6 0x1084143859d125d 0x264c27485bf0e9e) (w 0x1f2c13480cd09ca 0x286a08cc369121e 0x1f2c08c828b0086 0x1cc4089818b00ba))) (q (q (w 0x1f4c05c87c50202 0x1efc34187d68087 0x286a02ec7d30f9e 0x176c3e5805d0bea) (w 0x256c614811880bb 0x118407081930ed2 0x13cc021835d00ba 0x9a408080b90f8a)) (q (w 0x291c22d40438fa6 0x10c3e1835708d2 0x2243e940438202 0x1761ab87cd02ee) (w 0x11a438384bf08b1 0x2d345708c1c8113 0x1c1c05584bf00ba 0x22419e8a2f0b86)))) (q (q (q (w 0x23d202ec0130f8a 0xf0c2af40ab8292 0x46603381a28227 0x4de106821111f9) (w 0x27fc5ee81510225 0x28046694113838a 0x63e06f8826831b 0x1cc2e685cf0431)) (q (w 0x177401341958ee6 0x63c0ca88271066 0x22f40c887ac804f 0x8d404a88a2831f) (w 0x1dda04ac0d1054a 0x2dc17c41918bb6 0x1b6c124841f05f6 0x2284438857b059a))) (q (q (w 0x1cac3ba87690c4a 0x5760ae8382816f 0x110c18686a106e1 0x1e0c12b815d0176) (w 0x12e44c385d5067a 0x1dbc3b5877b08f6 0x254c5a0859b0026 0x18943b440bb88c6)) (q (w 0x57620a846309a2 0x5740cac4bf0e01 0x254c5a080bb182e 0x1da205dc0e108c6) (w 0x69e23186db070e 0x69c5a0815d182d 0x12e44fb415d832a 0x2ec0ae83ad034f))))))) (q (q (q (q (q (q (w 0x6544e9801308c6 0x93463187828177 0x32b45bd80d70baa 0x1d9c25f84630e4a) (w 0x4ea06bc7010fb6 0x17742ec8777057a 0x118c06b85d50f06 0x184a05dc0bb0efe)) (q (w 0x1a0a06bc7690c4a 0x35c3bf876b0ef6 0xe2c05d87730e56 0x1cac15e85dc81af) (w 0xb4a09dc0bb0ee6 0x10ac33f844d01d6 0x14320aec8ed1132 0x22840ae80e9137a))) (q (q (w 0xcfc3bd876b0e56 0x107c5b3415d8686 0x17b428686db0efe 0xf0c248815d0962) (w 0x4ec47485eb0bfa 0x1da43bd876b0e56 0x35c236876f067e 0x2020aec0bb0ee6)) (q (w 0x1c943bf86251116 0xa2452781908103 0xb3c15387670102 0x1da43b5872b0276) (w 0x1dbc05d8773068a 0x43a040c0d708da 0x164c0c8836f018a 0x1dbc1948449149e)))) (q (q (q (w 0x35c09d85eb08da 0x6b605d87730e56 0x18940d7c41f1735 0x12c436d81ad0efe) (w 0x4ec040815d0652 0x1da405d87730e56 0x135c20f86da8103 0x57631284910962)) (q (w 0x17ac09d85fd016e 0x2ec3b9872b0ed2 0x113c3c48190816f 0x11b43b780e9149e) (w 0x1cac06b87690276 0x1dfa074c0bb0ee6 0x20604080e9016e 0x64433583450511))) (q (q (w 0x293c2ab858501d2 0x12d40ae86950efe 0x204438860d0bda 0x4ec47485fd0786) (w 0x11b43b787690bd6 0x2ec3b9872b01ae 0x2063ba876b0ef6 0x2043c082950ed1)) (q (w 0x2de0278bb28103 0x155c45f89ed10c9 0x2d2c3c140bb91d2 0x2043b885db0ba6) (w 0x3a623581a681af 0x15f42c98b0f06f5 0x5761b187688277 0x198c2de868d0ead))))) (q (q (q (q (w 0xdea0c8caa50c1a 0x3a20d3ca5d0406 0x1d9a074c009075a 0x1dc43bd80190afe) (w 0xc3c58d41ad8102 0x1104018815b084e 0x716066848b0876 0x75e47e804b1109)) (q (w 0x77e040863f0ee1 0x9e2102c33d123d 0x7b427740d581aa 0x8d612e879a8433) (w 0x8f61bc83db123d 0x8fe424812706e1 0x1b0a12ec5f70881 0x10a454b85d70ea6))) (q (q (w 0x133c5f1849b0b8e 0x6406387671626 0x1e0c0b2859b0ed6 0x1ddc0ae876f164a) (w 0x1da4040877101ae 0x65426b415d8eea 0x1dd40d6861d0922 0x77c3b983ff0802)) (q (w 0x35c3bb86830f06 0x1dfc3b4877b0ed6 0x36458b419582ba 0x1bc5f1849b1402) (w 0x1dc43bd80c71626 0xde4024877f0102 0x35c3bb819506e2 0x18742f3419582ba)))) (q (q (q (w 0x31c22087750922 0x2043b881950ede 0x1a0c3c181df0ee6 0x1dec3b580d70eee) (w 0x6560ae877f0ed2 0x76c4c789b1182d 0x5943ba861d08d2 0x1da43418783032a)) (q (w 0x77c3b9815d0efe 0x1dac04080d70eee 0x16c11b40818ef6 0x232206bc4bf0c3a) (w 0x2304030415d8952 0x18744d841658866 0x76c545419588d2 0x65630e8195035b))) (q (q (w 0x76e0ca827700c1 0x6540ed85cb1615 0x2b1427f41958baa 0x26dc1f6890c83b7) (w 0x251c36a846b097a 0x48c49941df88d6 0x77e30e81de846f 0xf40d881fd09e1)) (q (w 0x29405381b515e6 0x29e20680970486 0x9a414e871f0df2 0x6d60ef81950baa) (w 0x10344e3803313f1 0x172c3af871f0df2 0xe8c30e8087036a 0xcc2e5884c8067)))))) (q (q (q (q (q (w 0x21e12186f88067 0xbe416683c51109 0xd74043861d13f2 0x12f458e80810ebe) (w 0x2c2c0ca88111046 0x8920dac0330baa 0x6d42c8818705ba 0x2c74040871f010e)) (q (w 0x204401985d51046 0x3d408e41b5832a 0x27e404c8b57026a 0xeb430e82f90586) (w 0x2c2c0438099897a 0x2c74040875f0e3e 0x204401985d51046 0x31441fe4087832a))) (q (q (w 0xffc1bc40f5899a 0x6ec03280f509ae 0x138430e85370b2a 0xc4c0668263028e) (w 0x1d7c37282e9036a 0x5bc16e8b1d0102 0x38422d824d04de 0x1c7c04382cd110a)) (q (w 0xcc41181951022 0x3d62ea8b0b097a 0xf6460c84911169 0xcf40328374823b) (w 0x47429b80f50376 0xba4137816f02fa 0x98c0a38087059a 0x1c7c37281b510ae)))) (q (q (q (w 0x217c3af84e1049a 0xc4c0668b0b097a 0x17544118b1d0102 0xce0ca88110066) (w 0x200428b8abf0edd 0xce2e58032810f 0x3144458753181d 0x9a421f80e3103a)) (q (w 0x17540bd84dd0956 0x90c37440f5849a 0x22141668099023b 0x3d62ea874101ea) (w 0x175407a83af00c1 0x121425b40f58066 0x6d63068611026b 0x28345d386b1026e))) (q (q (w 0x23f44428a2303ae 0x2aec08e8099059a 0x1d041ec8269087e 0x3d403a8277032e) (w 0x18b208ec5d50e1e 0xd4434683310ea6 0x9a421f8a2303ae 0x6a428441df849a)) (q (w 0xd7437280990366 0xb340ef811c8133 0x206c03a82770132 0x1c3c3a083d901ea) (w 0x7dc04040998baa 0xa7204cc24d0132 0x29e30e89c7014e 0x178413082b10dd2))))) (q (q (q (q (w 0x206438780c50e82 0x9340ca82690132 0x63204cc0330baa 0x55c11a8aa3150e) (w 0x1bba07ac31309ca 0x14ec24884d7081a 0x22c426780f5108e 0x334126861d04c2)) (q (w 0x5941ec85d3097a 0x75a04cc0330132 0x201c53b8319170e 0x1b9c0188427014e) (w 0x10fc09484410876 0x1cf42f083d904d2 0x93413081e90562 0x334405870d1162))) (q (q (w 0x65401985d51002 0x6941b240338132 0x2042ea88c11002 0x166c0ca8269004e) (w 0x2662e58832804f 0x1c7c16b8be105f1 0x93430e85cb0ebe 0x11fc1568027048a)) (q (w 0x9e04c80331182 0x187425f8b510df1 0x1c7c01380331872 0x31c430040278b96) (w 0x29e30e84a90ad6 0x4765bb885d0e1d 0x5ae386816b0e29 0x6364058cb3108d)))) (q (q (q (w 0x180445b854d02d5 0x21f415881950c3a 0x6a425181d08353 0x174c35a41a98066) (w 0x5c010801d0626 0x124425184411456 0x51404181ba8367 0xa7416b80150036)) (q (w 0x16b42d782fd05f2 0xab430084d716a6 0x51c0d484bf0366 0x21f406689330562) (w 0xcc0ca861d04d2 0x4740b280270bc2 0x9c019861d014e 0x172c38f40278baa))) (q (q (w 0xcb463a81f08107 0xec2053c61d08d6 0x118404f805700f2 0x584645812d025e) (w 0x45424081171416 0x18041588bf280af 0x2c74040805700f3 0x108c5a285d3109a)) (q (w 0x135c0ca881103e2 0x208c25f861d1872 0xcc01380a70baa 0x105c37c409f8106) (w 0x29c61c84d7013e 0xcc30e8083097e 0x2ffc43e4083804e 0xa72053c0cd013f))))))))) (q (q (q (q (q (q (q (q (w 0x135c17e842300ae 0x15dc2b981f50e2a 0x128c25c8b450c02 0xcc30e826903e2) (w 0x21f415885e1004e 0x135a08ac083032a 0x18042b883c90bbe 0x111430e81150952)) (q (w 0x180208ac87d0562 0x108a08bc4a908ea 0x2d1430084d700ae 0x12fc08b81f10946) (w 0x13840b540578c3a 0x4b427380a6825b 0x13845df808100ae 0x24cc43e82b1022a))) (q (q (w 0x9c019824d019a 0x31c408b4057832a 0x15c08e870f097e 0x1754019861d0106) (w 0x23040b280988067 0x175401980750066 0xbb433540338bae 0x1f1a02bc269087e)) (q (w 0x331407a40758066 0x12ac1898bf31266 0x2ac2041c24d09ba 0x13ac01585510c72) (w 0xeec47e402b89da 0x12d41f2409985a2 0x18a2053c1270b0e 0x15d207ac0e301ce)))) (q (q (q (w 0x3d44a78b03008e 0x11e0bf864d0cae 0x45616889611905 0x45e3d580070f59) (w 0x1f1a023c24d008d 0x1d603a87ad0032 0x282c17d411d904e 0x4b62ec8816824f)) (q (w 0x1832097c2a31549 0x5862e0824d05a6 0x59626284c31769 0x15620b5c24103fd) (w 0x1645c8419587ce 0x6ce00386ce8353 0x2d820aec61902b9 0x1bc2b241d18baa))) (q (q (w 0x1ce4019805c80df 0x2b4a02ec0810da6 0x9a402e851906ae 0x12f41da405d8d1e) (w 0x189439841df8972 0x176c0608b3883e3 0x306186832503be 0x1cdc33682530955)) (q (w 0x27c460083a10162 0x1c9c26e814d086a 0x1ab45fc80c10d6a 0x5dc1b4830d05fe) (w 0x111434784570da6 0x20400986bb0612 0xcdc2528cd68163 0xc3412583ff0672))))) (q (q (q (q (w 0x1162060c6b90612 0x536231832f03be 0xcd45fc83b7080d 0xcf4060814d0d76) (w 0x1c4125837507b6 0x1ab405180b10d72 0xc24186808105fe 0x20409286b88163)) (q (w 0x1ad412f85388183 0x1ab40e085d90646 0x3ac184808105fe 0x1cc20a6c6cf0182) (w 0xda40a6875f00e6 0xc2405186cf0182 0x17405886be8183 0x2c6398830880bb))) (q (q (w 0x4c19d83cd00a5 0x1cb2029c3090d1e 0x2c402e874b03e6 0xc3405180530102) (w 0x1a3c22b86d306d2 0x14e35a8309088a 0x172c297859911b5 0xe8c029875f0c3e)) (q (w 0x111422b81d50676 0x1a3c20c80130612 0x16cc46c845880a7 0x134424889070a9a) (w 0x149435f81df03e2 0x106402985d3064a 0x754347845708d2 0x2822029c4450612)))) (q (q (q (w 0x176c35d80cd057a 0x174c35f830d0bb2 0x6401986d080bb 0x118c33e868e8163) (w 0xce419b83090e62 0x26a029c05300ba 0x1af416684b10c4a 0x1d4428d81dd1396)) (q (w 0x1a3c07583af020a 0x30436786d103aa 0xf2c1d386d10dfe 0xc8c35c85d50d7e) (w 0x1cc202ec30900a6 0x1c8a04dc6ff17d6 0x226414086611206 0x1c44908c89067e))) (q (q (w 0x29b41348145199a 0x17404d80810e62 0xc3417f86ad0146 0xcbc35c86b5076e) (w 0xc2402986cf0646 0x304368405d8d1e 0xd403987fb001e 0x176419b857906d2)) (q (w 0x28c34780b10d7e 0x1740298309039e 0x1d7a01ac3090e62 0xd435d80070b9a) (w 0x17618480530d9e 0xcec20c84710e51 0x1d7c30f805d0672 0x1b3c01a86bb000e)))))) (q (q (q (q (q (w 0x1ce4184868f00a6 0x1afc0588738806b 0x14cc04040538d7a 0x26e088856080bb) (w 0x8c2058c1110ca5 0x25ec08840c18832 0x51625f8164820b 0x4420a6c46d135d)) (q (w 0x150c476416592e2 0x7562a08aac8383 0x69a0eec98f0721 0x16141b641a7840e) (w 0x7c62a0831683bf 0x16e2053c349014d 0xc1428341f387ea 0x7de298808083eb))) (q (q (w 0x2020fec23b0101 0x90c040415f82be 0x81e122808083ff 0x202112c52b0101) (w 0x149c04042318a6a 0x8ee28a8080846b 0x202120c52d0101 0x148404042438a36)) (q (w 0x97e1488080848b 0x202133c2990101 0xa4c040426b851a 0x91e123808084e7) (w 0x20203fc07f0101 0xa2c040407780ee 0x6160c2808084ef 0x2020c3c1870101)))) (q (q (q (w 0x58c040418b8316 0x59e0b3808082c7 0x20203ec07d0101 0x6e404041b18362) (w 0x6de0db80808373 0x2020dfc1bf0101 0x65c04240818376 0x6ee0cb829c810b)) (q (w 0x140a0cbc1970535 0x2ac47442798a82 0x257435d40ab8576 0x51445985d90da2) (w 0xe9418580530bb6 0x81c0df41458e16 0x9ee0c58508837f 0x1fe02e807f1519))) (q (q (w 0x14a143c0730d79 0x9745f9428b9696 0x97606683130236 0xa360c5826b04fd) (w 0x12444ab429185b6 0x36c22180c5057a 0x1aec39c8463006a 0x14a145c0530516)) (q (w 0x36c22184910ff2 0x9ac17d4035806a 0x54416d80db840e 0x1a3c3f182650da2) (w 0xb6c5e786d08527 0xa5614586cf059a 0xbe411387a7040d 0xa5434782930562))))) (q (q (q (q (w 0x89c2ec86b4844f 0x1ae435e868f0c4a 0x314385803508da 0x89e09c89ee806b) (w 0x1c2a01ac0350e71 0x1b3c2f280e1073e 0x1b4c01a86bb0516 0xa4e05180730012)) (q (w 0xa4c3688b9710f9 0x1aec10382670c42 0xa4e35e868f006a 0xd435d828b0365) (w 0x1ad458e82868367 0x6cc3fd82930b9a 0xd605180350d76 0x1d92051c7fb0dba))) (q (q (w 0x14c38582c1164a 0x2420d9c0350d1e 0x2d440a283d3039e 0x12fc20f82490152) (w 0x2c4c38580230d6a 0x1a3c3128053093a 0xd41b48273010a 0x88c35c40538366)) (q (w 0x14e35e868f00a6 0x1c2c01186250c55 0x14c35d84630d7a 0x14e39c80238d1e) (w 0x14c36780070145 0x2465fe8406810b 0x1aea051c3d50b6d 0xd601a80850bba)))) (q (q (q (w 0x2af201fc03f1049 0x30ec0a58a2d0456 0xc0c2df8343170e 0x3bc5ba8451171e) (w 0x1b2434c865b089a 0x2a74134843f0ce6 0xa4131408581d6 0x202077c0c9021e)) (q (w 0x14a0a2c18b0486 0xde01b81b115fa 0x332a029c26b037d 0x52e26786290252) (w 0x213a0d8c229187d 0x332c31a41b38bb2 0x172c3eb41bf99ce 0x9ac14041cf80e6))) (q (q (w 0xd8402f82828447 0x17e13d899104d6 0x14605480510149 0x1a9458c844712dd) (w 0x1a6434380710206 0x2cd427a894e8153 0x1c82141c5c301d6 0xad4002428792ca)) (q (w 0xd2c45480450b8a 0xd0c31d89630312 0x17ac053857d182a 0x1c6438e870d114e) (w 0x32da002cb690e42 0x14595870d0686 0x1c44022c61d0c4a 0x1c5c30e87210afa))))))) (q (q (q (q (q (q (w 0x142c480448517 0x1c84145883110aa 0xa22022c61d0c4a 0xad400080c90f82) (w 0x27bc1278c628517 0x17ac4b1832910e2 0x1124038806e8527 0x1be2f582570702)) (q (w 0x27fc14580a902b5 0x258c0028ba3049e 0x195400386830bd6 0x23c390806f0742) (w 0x1c6438683eb0b36 0xa02002c4b30e12 0xbec022806f8316 0x25cc36a826b03fe))) (q (q (w 0x2e4438282cd0412 0x1c1c002809914ba 0x1c842f584450e26 0x22fa002c70d011e) (w 0x17ac4b18b190516 0x1142aa837c808b 0xa4a022c32907d6 0x14022839b010a)) (q (w 0x1c64384870d07d6 0x852002c08f0e42 0x6e2022c445190a 0x153c0f9408582ce) (w 0x15401c8034811f 0x2ea4289821f07e2 0x1754421403986ae 0x2a641f808f00ab)))) (q (q (q (w 0x19ec08c859f02c1 0x6a433581cb0c6a 0x1704128824f0766 0x3543b684c704ca) (w 0x1f94066894509ca 0x46641f81511076 0x46440b84650151 0x16c4025881e8153)) (q (w 0x2efc461810f04a2 0x12e4ac807102a2 0x1f94516822b018a 0x4660a8883f1076) (w 0x2a410b896d1085 0x2a641f8119100a 0x46605f825104c5 0x126024804d021d))) (q (q (w 0x13612283570261 0x4c607383e10699 0xbe018802f1161 0x331a0b0c2b505d5) (w 0x183444888a10e36 0x59e2f584dd133e 0xb1406881850f19 0x90c0c384368397)) (q (w 0x740108022830f 0x8e25484a3002e 0x1ea2104c0190f65 0x1eaa10fc0330032) (w 0xa2e3e280330032 0x109c66282191501 0x13745f9811b0882 0x174c3e5890f1326))))) (q (q (q (q (w 0x1efc2cd85f5019a 0x153403c411b8f86 0x1ea42e982590f62 0x2c4c15c81c480f3) (w 0x104c412421991d6 0x21640d287bc84b3 0x7400b80348527 0x7620580178042)) (q (w 0x5a010c955002d 0x118c63a8cbd1372 0x26e41f98020852b 0x130400b402188c6) (w 0x12c0d94299997a 0x218c3fe80c5148a 0xbf40c380d08367 0x12ba0c3c273040e))) (q (q (w 0x1284060429b891a 0x30623684d909aa 0x244c14c83f90991 0xa7633e84d906ce) (w 0x52e0bf814b0c99 0x2ce50682550165 0x52a0bfc16f13c9 0x52e43e8269087e)) (q (w 0x285214fc1e90bfd 0x1f8c45881610576 0x196403d84208543 0x285c500862d0802) (w 0x213c21e87530852 0x204c431824d1406 0x52c018809e80f7 0x204c267807b09c2)))) (q (q (q (w 0x1ee3c288b110d2 0x22c2035c17900d5 0x114c202409f8336 0x15c0f8829e8297) (w 0x10c3d14057945a 0x95421485c882f3 0x42432685ee83e3 0x17e207ac64101ea)) (q (w 0x2952084c5fd03da 0xb9433341ed856a 0x5400d803484ab 0xfec1ba4015803e) (w 0x7e506894e8037 0x1f41e387790709 0xd5c54d8393071a 0x184214fc32308ca))) (q (q (w 0x21ea151c2d1026e 0x6144fc40938126 0x5ac01e84f0830b 0x5a01ec56902c6) (w 0xf020b1c40d082e 0x99c2f4416b893a 0xa9e31081f7054b 0x34a0b5c16b102d)) (q (w 0x173c0b540d38576 0xc4190416b8b96 0xb161358a26855f 0x1eea0b5c16b1081) (w 0x1c7a16ec0330032 0x147a16fc7bb0fb6 0x17ac2ec884d0a9e 0xb74435849d1046)))))) (q (q (q (q (q (w 0xb96433816b0faa 0xd7401a8b790109 0x9ec1af8afd0a0a 0xc5446540858316) (w 0x21611d808485d3 0x21ac24e80211045 0x1f540b5862505ba 0x127438742eb85ca)) (q (w 0x1fac25f870485db 0xbde00c803308d6 0x1244311846b09a9 0xbb217fc16b05d6) (w 0x178c2e782ff097e 0x5ac175849105ee 0xe542e7822082d7 0x820b5c2eb02d6))) (q (q (w 0x2c3c10942218c4a 0x6f2105c2d10416 0x61417a41bd8b02 0x9ac07e82db04fe) (w 0x1f8c16f4185802a 0xb7443582bd018a 0x2d2c43542139082 0x208c420827f85ba)) (q (w 0x2cba109c7d50426 0x5416b42df897e 0x34600a80d085af 0x271a175c0151365) (w 0x543fb42ed802a 0xbde00a8a8485eb 0xc9a17fc0151321 0x545af4303802a)))) (q (q (q (w 0xc2600a878c860b 0x18a154c0150551 0x541604063802a 0x25600a80948583) (w 0x17a093c015024d 0x540c3405f802a 0x13600a804c830f 0xb2a00ac0150395)) (q (w 0x7ec02880a5013a 0xbec16d82ff03f2 0x146312841f05ea 0x2763ea805b0e3d) (w 0x84a052c3570d65 0x2d2c42141cb8b96 0x84c2358467102e 0x69c0d041f98396))) (q (q (w 0x5dc11b41fb82e6 0x205c3ae8b28846f 0xbd62e782128597 0xc2e1e08a5b0e05) (w 0x177c4db8c751969 0x3a400484450e2a 0xb542e68a5b0c46 0x7e40b583c10616)) (q (w 0x3a617a82130396 0x3342e68b291095 0x84c0b580e91042 0xb7c38640e985ea) (w 0x173440380870f52 0x84c07488050b9e 0x129400b408783f2 0x72e1ec8a7681d3))))) (q (q (q (q (w 0x242948bd91089 0x17ac4af842c83f3 0xda401d85cd0b9e 0x21c109816b072a) (w 0x11ac1658836810f 0x166c15380730b9e 0x173c12e87c485eb 0xbd43e187cd0f96)) (q (w 0x172c1e085cd0012 0x5ae109808702d6 0x244228b1d1035 0x211c11b881884bb) (w 0x97413481e7087e 0x20da0f3c59b00e6 0xb7c38741ef83de 0x1c5211bc46b0f56))) (q (q (w 0x8dc58e87b105be 0x1cc0f381ef08d6 0x97629185cf0b36 0x8dc17acb1d0f61) (w 0x7bc23581e715f6 0x173c2cd80730b9a 0x5ac043821304ba 0x187c010850a83cf)) (q (w 0x84c0f387c90b9a 0x1eaa0b5c16b010e 0x25743d141e785ea 0x1f1445681cf04be) (w 0x166c1b480730026 0x65c5c28706839f 0x1cc3e488ad039e 0x21c2cd816b06d2)))) (q (q (q (w 0x2a7c43540878426 0x15f40bf8a7c82d7 0xabc00d417f8686 0x1a1c6318c7704a2) (w 0x17a00dc49f0d32 0x2c28281cd0b22 0xa0202fc23b0316 0x21020e6c26b05b6)) (q (w 0x1c408741cf85ba 0x31da109c0c503df 0xe841098b21029e 0x21aa0a7c497093e) (w 0x2732109c7d5039e 0x62c122800b05b2 0x73e0e787d48017 0x3243f1816105a5))) (q (q (w 0x19ec19488711632 0x112408742378cea 0x17ac17285fc84bb 0xaf410942818426) (w 0xca44f742138502 0x1412140c4b310e2 0x2bb211dc18b0476 0x7bc13542d985de)) (q (w 0x31437c824900a2 0x5ac3dd88110426 0x5ae0e787d51082 0x36c2ec8cb11099) (w 0x210416e862510d6 0x3ac3dd82db0426 0x1f54043883302d6 0x208c082883281b7)))))))) (q (q (q (q (q (q (w 0xa7206dc08701b6 0x189420c85d908da 0x11b4580844a82d7 0x208a0e7c62513e6) (w 0x36c42081cf04fe 0x36e38f87d50426 0x32aa0e0c1c11141 0x139c2d185a90b0a)) (q (w 0x103c64341cf82aa 0x6c639781b083df 0x205a109c2310549 0x21c41385cf020a) (w 0x173c1a9423181b6 0x36c043811d106a 0xa761ca80da84ff 0x17a411289d70f61))) (q (q (w 0x188c00487b308de 0x4143d5422584ce 0x2a7c3d18225054b 0x136c2528298844b) (w 0x11bc65e816309b2 0x63c36f81050f56 0x1e8c0388623021e 0x31404387e30f52)) (q (w 0x58e15e80db04fe 0xb3417d81ff0ded 0x1f4c5e7862304ce 0xa740b182250f72) (w 0x58e118827f01b6 0x63e2e681050355 0x89606d80870b9e 0x1f12172c5cf01b5)))) (q (q (q (w 0x89413f42f5820a 0xbee2e787c4844b 0x84a0b1c22502c5 0x1e8a109c4710c46) (w 0x89606d8213153e 0x3cc3118b1f0279 0x24043882b0f8e 0x1f8c15240f381b6)) (q (w 0x3cc2e782bd018a 0xda401d80db044a 0x84c17a87c681e7 0x4f606d80870b9e) (w 0xa3c24e81f90bd1 0x243e6881b0c46 0x10b20fcc0c508e2 0xb940fc8b1f0b9a))) (q (q (w 0xda401d80f3027a 0xa7411880db02c6 0x47608e883481e7 0xd603e80770069) (w 0x1f2203bc25f08e5 0x2dcc5e7407d80e6 0x99c079820704fe 0x1dc3d7813d81b6)) (q (w 0x36c07981f706d2 0x166c03e87c9010e 0x36c17880db01e6 0x17340d5407781e6) (w 0x58c09e87aa82c7 0x187c04382a708de 0x1dc17d80f301b6 0x59413f407781b6))))) (q (q (q (q (w 0x9c3d9407780ee 0x36c00488390f9a 0x6940e8413d81e6 0x1dc13f8087027a) (w 0xa4c54f87b2827b 0x36c004827f027a 0x26d400b413d80ee 0x11bc4aa8cbd0532)) (q (w 0x1ebc31082a50e0a 0x3cc09e81a50f46 0x4f606d827f00ee 0x1f0c0cb88ad0f91) (w 0x166c06d813d00e6 0x36a03bc07701e6 0x21c13f8077031e 0x74c00f407785ca))) (q (q (w 0x7e134843f0cce 0x66461f85510dad 0x6a41518a35090a 0x9a421f82b3003e) (w 0x7a043c1e900ee 0x21c2f582b50132 0x133c131875303d2 0x31400fc24d0a92)) (q (w 0x2661ad883f1076 0x36e12681370415 0x7d204cc0990f49 0x10f420184b1084e) (w 0x9401782e9060a 0x209c0f48713008e 0x1c43e8945003e 0x20fc40b875d1076)))) (q (q (q (w 0x11e4134843f049a 0xda403b85e10132 0x2bb40f58c9e804b 0x23cc130802d017e) (w 0xb6134843f049a 0x1d4c26e85f1085d 0x100c2d28bd1117e 0x10fc334822d0802)) (q (w 0x19bc3338cc904d2 0x333c126817b0c66 0x199c4368a9f0afa 0x9340bd8269087e) (w 0x2662be8ccf1992 0x26405fc1e51811 0x15f40bd8ccf005a 0x94126883f1076))) (q (q (w 0x1a40248376804b 0x1a607e8290805b 0x17e02f826b0109 0x21610b80690e25) (w 0x20dc04286831085 0x1f9441d836900be 0x943d787c9107e 0x289c38940859072)) (q (w 0x3f60bf882701e7 0x3f442180f3042d 0x21441f87c904d6 0x49a012c0250f5e) (w 0xbb416182c905ae 0x39c081887e810b 0x1d1c3f188b101c6 0x3ce0628a45049a)))))) (q (q (q (q (q (w 0x1f0432381290185 0x291401686cb05d2 0x1c4062810f01e6 0x301a016c3690dc6) (w 0x1d6a07ec0c517fe 0x43c07980a98152 0x20ec03886e3018a 0x94421807706d2)) (q (w 0x27bc114873e8207 0xdf40b0849704f2 0x3144b68a9f0ff2 0xe044b183690dc6) (w 0x2e42093c0710bd6 0x40a09bc2290e7e 0x9441f883b024e 0x40e10a8858804b))) (q (q (w 0x4f619f8401122d 0x2e1a0a7c14f0ff1 0x2c3421589631716 0x2f3c1418b350756) (w 0x3a20b1c34301d6 0x254c3908bf51976 0x3a6231803310b2 0x187400c81dd0dbd)) (q (w 0x22c20b2c4630866 0xddc167810d039e 0x38419e837104e2 0x17644e98cad109e) (w 0x9340198721097e 0x59407b410d8172 0xffc074417f8866 0x9405c817f021a)))) (q (q (q (w 0x11c00f887c821b 0x1f3200fc28b019a 0xbc07e404782f2 0x1ea00fc28b003e) (w 0xda400f88251982 0x249407e401f804a 0xda414585d30032 0x1ef4034872080f7)) (q (w 0x7c023807b10b2 0x5e200fc10d004a 0x1ff413487dd02ca 0x7c21f87ed1676) (w 0x1d441a401f804a 0x7e012801f00d3 0x72443180330f9d 0x2e4019816480f7))) (q (q (w 0xda437180f2821b 0x1b7a079c28b0326 0x18740dd8705010a 0x43407980470032) (w 0x1d403b80250bc2 0x1d6012807b003e 0x30d448b833d130d 0x3a407b40f387fe)) (q (w 0x1bec219846301e6 0xf8406540e9906a 0xda43718917005a 0xb606680fd061e) (w 0x287a079c1b1117d 0x32c04980f3092a 0x3f4187802d0802 0xda437180cd148a))))) (q (q (q (w 0x96441284e1005b 0x1ec00f87d701d2 0x1b5a00fc075004a 0x27bc4508a5d0332) (w 0x155424b823303be 0x3141be87f902c2 0x17ac4b180758bd6 0x17645254093953e)) (q (w 0x24e2fa809301d3 0x1d2079cb3b0fb9 0x258c079810d953e 0x24e00f80930bd6) (w 0xdf20b2c16104a9 0x7c04981798a82 0x100c10e88c4803f 0x4ec02c81a90802))) (q (w 0x28ec16382648127 0x63e05f80c502ff 0x65e21985d501ed 0x9920d2c28b1049) (w 0xd5c87b142a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,7379409264752982679605),(3,8120885333),(4,2040039),(5,72544072477969444618297384),(7,8301904128510815764552),(8,8523359642333554999349),(9,123709488275657),(10,869298644212678696),(11,14631420108),(12,139103321989303),(13,170158797759884626283407747939736629035061),(14,1085491219885859020),(15,8854946118219342618677),(16,1153054010859249877),(17,1139534415615680718),(18,131956428316725),(19,9335137992515239993397),(21,18777394206493543322253938473736151046),(22,2515298597341909584470303499001897),(23,37936842579973),(25,139103321989175),(26,110510717607976),(27,64986515060305552884154408),(28,72544072604082880648913042),(29,16107044936),(30,4888635187877106481869654819446824),(31,9298122900026224705591),(32,463910897484898340),(33,8855477610603995463863),(34,139095066730549),(35,8855450583507128860726),(36,4764893191),(37,2150185503940344133162170247880724),(38,571993588077164205907767263272),(40,72846082535910472508899473),(41,72846340790326953545629736),(42,15034130556),(43,11419241678046407205862738300465335398678227206148),(44,68177841610799),(45,8892344071655152689311),(46,132506789158952),(47,72544072604074083079348264),(48,8301998720050741059670),(49,574474001664461020513143545988),(52,123709420437590),(53,463910897015136263),(55,1040435979876753448),(57,136902150586440),(58,309519165886846271480853340204),(59,983093),(60,633901772789673538462591402037),(61,123703380500566),(62,136904230961224),(63,8892235975917911023656),(64,8560081975006121230376),(65,3800484189480675631157),(66,9445872482560236576913),(67,11327897825714887876446534501207883035777821622276),(68,1013428127148851392),(71,65289853135177458309832745),(72,2271892350030365541480353340399682),(73,2515318406498379772370930876563503),(74,66800826248541567678816308),(76,279806489213073801997424361512),(77,8322211907),(78,9150670551779622068344),(79,2029380561430907093001),(80,247725470450524196),(81,633901471333153047983961800845),(82,70126220946839223790018693),(83,68726389661775),(84,76473413536653516493725737),(85,562979093499682824),(86,382836208453361669),(87,1751951388109856789),(88,8322375767),(89,982949176607111968172145795076),(90,68175492972598),(91,262464748901864310168371920935),(92,123709488275648),(93,20771479608893504033081705863133478958),(94,46733271146501),(95,62129789444141),(96,1153045214564884681),(97,50583239565331),(101,262472003489939295253937274900),(103,55528894382085),(104,106115557081140),(105,562979093499682836),(106,55531041890309),(107,9335065929424181928095),(108,52232104517700),(109,508950742049398831),(110,55531042119757),(111,8301998709599944491061),(116,138552760213571),(118,391843405895991315),(119,29140413759493),(121,14227628085),(122,247607957162475754192420134933),(123,1134975281590337590),(124,8301998709599944491048),(125,968379483672469636),(126,5704810549),(127,9334921796638550655048),(128,123710025162944),(129,126458199507046),(130,712789),(132,68727664771117),(133,1013431426489106624),(134,37783101304546663999119404),(136,8322211925),(137,110016861775403971802210345),(138,14905532219789083598901),(139,963886880704634934),(140,3557064723),(141,76473450322094308807319605),(142,14362312790),(145,32038969437732522105815077),(146,562997787076517929),(147,4612194983464296423465),(150,15369764948),(151,7382474811),(152,98530959567315437691002903),(154,1576327495920828494),(155,549501280100622344),(156,68723033874452),(157,62129319837743),(158,508954591950872617),(159,4612194985665534664770),(160,77380587498685011130130452),(161,3911173650675619242025),(162,72846303851798961427906600),(165,101553938298222804111786032),(166,1153045213960839369),(167,309517049565649646130911682601),(169,37936372719621),(172,10773132750418941878293),(173,10773348923201055662084),(174,1139543211977056444),(175,95118829191208),(176,68723436593172),(177,2535581006945671939855695095455797),(178,20771337532982007462438882750022877188),(179,2535563674878353806357027938058284),(180,138552827412532),(181,623994626140766117736364974273),(182,70125999554385140944257157),(188,8389484597),(189,56628540227631),(191,4169428064408883798036),(192,10847144907794660253702),(193,252559717282696764445979361284),(194,633901772605174573083967873064),(195,9445818460256032161832),(196,4612194985665668923458),(197,127005875298344),(198,125357748215893),(199,508967237945040941),(200,2231327530823025293630213061984300),(201,382846104058011670),(202,33854018585813373099032620),(203,117106310561846),(204,62128782958640),(210,123709286219860),(211,6912614447),(212,558513432124334127),(213,17614299395578443004388766032326721540),(214,77380587521265691564515521),(215,77380144799411766865928252),(217,76170185507183527868145705),(218,1576320348491202622),(219,6789194543930004275240),(220,8560118009300832780328),(221,1116994424627699753),(222,153825908883396691335723375040726011666476),(223,14942277077604128309252),(224,2535578529856335521600737682931758),(226,17614299412917160263215494284173475880),(228,7181353014),(229,512539216525023902267001061380),(230,869295344537821224),(232,139102583701558),(233,262474118076930293647676858374),(234,277331515718263861816842534956),(235,34088551882759),(236,262463237818372264576912883718),(237,67103352950386161659199511),(243,68916593957216383788294185),(246,68725651234869),(247,72845418502659016081268881),(248,549493036313665555),(249,65289853135174709530763305),(250,279806488881108985259024113708),(253,56628003282952),(254,106114751766568),(255,106114751537192),(258,896271856888782856),(259,132504104607784),(260,9335088452919339302966),(263,77380144848943668265959486),(267,16980377814),(268,2150163224646857262594418966593556),(269,84023517546402781887266822),(271,1139534414206214216),(272,1085491219684565185),(273,869299193969426472),(275,309517048680115848154072858644),(279,4132548085960566751276),(281,37782842978072038698663998),(282,132506789388328),(283,170158797638182740114346278467347807698997),(284,8892267504412428329105),(285,1071983720276615208),(286,3726625152293264719880),(287,68724778934340),(288,128108474212392),(289,132506789404712),(290,128108608430120),(291,132503030603816),(293,43985364615209),(299,68724644716614),(300,76170739305850545184874537),(302,427889798120898568),(309,106115288719400),(313,106115287646248),(315,101717106917416),(316,20771662158012111048373215666358403116),(317,1044962120432017448),(318,123159530381399),(320,37782842982576186873790508),(321,463925193283657781),(323,77380550627780293662736508),(324,37783101124387834624802822),(326,8523265061247782141992),(330,9445818456958974992543),(331,123159530414133),(332,77379554494590914934702239),(333,1135028616360984731),(335,574474001627558523517201195048),(336,2535563673969962174541594146013188),(340,5192893615759947253175826593030303),(341,454903698095988777),(342,1139543211641413805),(343,11953940565911115702309),(352,8892344059559383654452),(354,968380035038961704),(357,8265096163674393485365),(362,116561118470197),(363,106115691282591),(364,11145132064356276853437671543218280344612998840324),(366,1139547060267655288),(367,1013428677844066463),(368,68724778934280),(369,67102467358087024028598414),(371,11073986613),(373,9445818439364976771231),(375,549493036447866899),(379,1139543209829400759),(383,106115691372716),(384,139101174472756),(385,1085491218207924276),(386,999917878961758340),(388,869295344940531764),(392,68727664648261),(398,11953868503918762827780),(399,11953940561512800755716),(404,8389378095),(421,60480052453383),(422,12027664488512367419398),(423,1248992834102947482976666025335576338830311465),(431,1044962121572868231),(445,67627347927078),(446,8389492789),(448,4612235519709502054408),(452,8892344075504718635209),(462,7181492294),(463,1121502422369558678),(464,15053020595190753755202),(468,16980115576),(471,56630687899703),(487,56630687965263),(497,68727664902229),(500,954863184949723189),(501,62128246087753),(503,16912449656),(507,1040457422434017319),(509,1787969188669833225),(515,33853834064321745236099138),(516,1013428127954108599),(526,563017031214735445),(540,9335137992517187469517),(543,1491011),(549,9150598491986426708088),(580,539026046698370213314010316848381196312602),(581,50583239565348),(611,4612194980714175078420),(613,68727060684848),(615,40135865565191),(623,213861857525859),(626,55531981676597),(640,20771459326488736342944161313342373929),(648,8892344074404938391697),(671,62129319952422),(676,3763527634444456624148),(677,6241574965),(684,33854018585804027250196524),(687,13429734148748914294828),(695,2150098843603716500110998375833621),(704,508963389318815791),(709,13503521126143398363182),(713,67077793251375),(715,131957436039342),(720,2535578531065519573113300941553705),(747,2072628),(749,1876020),(750,1744948),(751,1026944425064693846),(754,463918596079820822),(758,68725852823612),(771,8322482228),(778,136902151184436),(781,846777894210412596),(791,1787965337157812228),(793,1751958533056086060),(794,1823994134176776196),(795,3318039),(796,1842008532686258180),(797,508963389319077961),(798,21763099903434936109023236),(801,3318029),(802,3186967),(805,3350807),(807,3219749),(808,3252517),(810,3350821),(813,3252519),(814,3285287),(817,1769972931565568044),(818,16107003984),(819,1783483730447679532),(820,34156213165235035145879592),(821,1819512527466643500),(822,1842030525603495980),(828,138552828133500),(833,563012082942648386),(834,139104327958615),(836,3318085),(840,3318087),(842,14942340130748496445506),(843,14757823148216879308818),(844,14610298737421724516418),(845,15052948535398095282194),(846,224307217989731),(847,216060880781411),(849,32039854998555396720361538),(852,1157564204669861942),(853,3318111),(875,32040039506532928642973762),(878,2039860),(881,13422321705),(889,279807395833728110513388732462),(890,56630687752199),(909,56631426015279),(913,106115288719412),(915,68726255427661),(919,307042076661112988414421516332),(921,77380107761787541589458996),(922,968380035038961716),(925,60480052248614),(931,454893802491289620),(937,454892702778163205),(938,55615199843205515028537396),(945,8302025743298309906577),(950,486444288650321940),(963,1080982120351064196),(965,454896551404675113),(967,20771337580031890126993015319470374932),(968,30239321391111),(973,454914145604149284),(987,62129320009773),(992,2150098844208105591415721020260358),(1000,47831507435527),(1005,1013428127954034847),(1009,32989040254996),(1017,8892371100951109099721),(1020,8389361717),(1047,252559716987521837668862337028),(1054,68725315878991),(1060,8389255239),(1072,144296506903556983148246651605430898327556),(1080,8389378110),(1085,46733271195701),(1086,46733271162933),(1088,68726255534125),(1089,8301967182756440096913),(1093,4026966066),(1101,722987208043732522256977526788),(1104,8389509214),(1108,563017031214809165),(1112,30240126828564),(1114,32039928803546089866297350),(1119,262470492037476332793191841836),(1121,454903698095767557),(1122,62129319952446),(1128,77380587354569826074599492),(1129,6308741171),(1139,8389361724),(1140,8389492796),(1148,309518259192499585904208871490),(1150,34088551882790),(1152,486444291267928137),(1154,454892702644117542),(1155,8389492828),(1156,54431530385428),(1157,47833655304213),(1159,1026930679088848965),(1160,6308716599),(1163,43985364631593),(1168,40136872591401),(1170,8412616117598292582454),(1176,58337607600906981700640817),(1177,46732935602212),(1178,563009333223923732),(1179,8523296573793340145704),(1180,486444291402006590),(1185,68726725271643),(1186,46732801359908),(1189,869299194035675185),(1191,30240126844950),(1192,8412201745201760739369),(1196,454903698095939622),(1197,1040437078246473768),(1200,68723168157741),(1201,563017031214342189),(1203,8302025743298780012703),(1210,508967236468842544),(1217,495452590436966473),(1220,972895730301067411),(1227,60480052568102),(1231,33551491928950896100589612),(1232,8389304380),(1234,62129320009766),(1235,47832446959624),(1236,7584145475),(1237,62129655570480),(1238,9297983259302731743356),(1243,9445746394417134698655),(1245,563017031214735420),(1262,8892371098751414640836),(1271,3910993502292410744876),(1279,68723436593188),(1280,32039670540121858879045636),(1281,9298185943824139460677),(1286,1787965339640979460),(1287,869298094524989503),(1288,508963389520142377),(1294,17249050865),(1297,4161200147),(1302,40135395975204),(1304,62129320009798),(1306,3691388975),(1307,454910296977907753),(1309,29140346839060),(1313,7584178256),(1314,29140078370836),(1317,138553766846531),(1319,68727060865084),(1321,8389484636),(1323,8389361723),(1324,68727060791341),(1325,68727060865116),(1326,8187682863),(1329,307042983687519092713074475045),(1330,46730720731144),(1331,33853833906678163944341542),(1332,1040453574210543817),(1333,1777731),(1337,56631425687559),(1340,495452588557656105),(1343,59380540940356),(1345,876638),(1353,414377896304517125),(1356,55528558764037),(1357,1040449725718405270),(1359,8389058613),(1363,8892262985418564313228),(1364,13429734148748914294845),(1365,20771479616321144268780476713712910342),(1369,9445818460806795624557),(1372,50583642480708),(1376,9445818439365111021713),(1377,1040453574143418569),(1379,1004420928095387807),(1383,486444291670548557),(1386,574473094970082798742581878982),(1388,508966138433806377),(1390,8892267488468435869836),(1392,8389304402),(1398,17614360195764928077450771906454241284),(1399,56631426162767),(1403,55531511914501),(1409,46732801130504),(1417,55531511914569),(1426,68726255427657),(1429,8389509182),(1432,52232909922324),(1435,5839020087),(1437,5704802357),(1438,696387),(1439,8388993063),(1441,30240126918697),(1445,8389304373),(1447,7248584771),(1448,9445818456959444811921),(1453,5839020054),(1454,1040455223679312073),(1457,65289853509024612403519621),(1458,55529833930793),(1460,16106971203),(1461,8707908163812835532964),(1462,348489191426497603892315798599155198771376),(1464,136353804878016),(1470,1842018981268070406),(1472,68723168157716),(1473,68727060881470),(1479,51682885484599),(1482,1085494517682479270),(1492,1071983720276877513),(1493,262463237744553761983627837444),(1497,262460819745340580137078677510),(1500,495452587550883862),(1501,56628540252207),(1503,454892702778335252),(1511,47832917008437),(1512,37480722248663321169739820),(1514,454892702644117512),(1516,3726656680787848798228),(1517,391853303446970388),(1521,454910297112125460),(1523,563012081533165641),(1526,463901001410486280),(1530,8302025743299115614367),(1533,563005484866117705),(1534,56630956449865),(1536,454917444138770437),(1539,46733808074805),(1546,68727060881502),(1550,141303419248764),(1552,56631627382820),(1557,418881500093194260),(1567,62129655119919),(1584,727939572700690847966047551493),(1585,8389042226),(1586,33539064520726),(1591,1819512527668027438),(1593,9335137992517187502272),(1595,8389042212),(1597,74960780054225078624641065),(1602,139103723774005),(1604,463918595274473513),(1607,508963389050380329),(1608,508963386433019926),(1609,6241558564),(1611,62129319927895),(1612,1842008535035191302),(1613,391853303447068713),(1619,459414994439020584),(1621,3910970979345934680104),(1623,7181492262),(1624,68726255165481),(1627,56629546967087),(1628,16980377687),(1629,8302021240249244057759),(1636,495452588758982663),(1637,50583239294995),(1639,7382458423),(1651,1824004582758588422),(1652,21441953300487)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695797 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4bc0e284010cd1 0xc5418981ab0252 0x2640cb81a501fa 0x24e03b80930afa) (w 0x2de27c80b709f5 0x15f40c780c50125 0x24e00f8b69004a 0x1d205fc0bf02fd)) (q (w 0x2da42f589630132 0x69203ac01f0126 0x29140cb804b005a 0x2fa016c3690dc6) (w 0x50c01640938afa 0x692016c3690dc6 0x33407b80998baa 0xda43718143005a))) (q (q (w 0x49c03a801f004a 0xdf403d401f80ea 0x7e012801f0a82 0x1f5c016c18b0399) (w 0x111408185490f7a 0x1dc00f8045000a 0x17040d4407586d2 0x2fe03b826103b2)) (q (w 0x3de32d8c610c5d 0x4a408f82b30911 0x3dc04d80b1017e 0x2f6c3e8810f01ca) (w 0x26c1f5807500e2 0x4bc4f74075803e 0x16f413081a90c1a 0x15f431d80930b8a)))) (q (q (q (w 0x7c0588075075e 0xfec12e407580ee 0x94434c82370036 0x23a452782610aaa) (w 0x1dc1f5800711ce 0x6e09c8281057a 0x2fe2a481610fda 0x1efa00dc1610035)) (q (w 0x6c21f8a4b00be 0x15242fa8369017e 0x17e00280768037 0x21443da802d0f9d) (w 0x15241b4805f0036 0xda4371814e8037 0x6e00d8179027a 0xe740758b5b02c5))) (q (q (w 0x32dc4f7402d8686 0x17e0b08b830272 0x6c0168343073a 0x6e062801f00ea) (w 0x1f2a00fc5d90f61 0x9842e089bb0bb2 0x643dc402d857a 0x1f6c38e40758066)) (q (w 0x2d2c54f88210f72 0x21c40ca8b2a817f 0x2fc434412793de 0x9405fc7d300ea) (w 0x73438e413d8036 0x21542a487b90316 0x4f441887d3018a 0x95c34c414f8036))))) (q (q (q (q (w 0xa0419484b50892 0x43c07280f70cce 0x1c43e8816101a6 0x216c3428869153e) (w 0x20c40a780c50fea 0x20c2069c01b027a 0x9600d8025017e 0x267c45f8cb71655)) (q (w 0x29c5fe82570272 0x2fe06281610686 0x1fd4012868510d2 0x6e069801b10b6) (w 0x17042e281a9016d 0x124415640258afa 0x2b0441b82d70596 0x210c3898a1d0ba6))) (q (q (w 0x1bb43e482b10036 0x1ebc02a881710fa 0x3e414a872080ab 0x2de2cd8625004e) (w 0x6c02a80690172 0x216401387cc81a7 0x1184032820481cb 0x3840b7884f0102)) (q (w 0xb5c13888fd007a 0xac40a382f9059a 0x1c8443e8933097e 0x18941038027034a) (w 0xf6121824d06d2 0x1f2c22084e511a1 0x174c040c1a5121e 0xac401e83690c32)))) (q (q (q (w 0x31401e87d70fc6 0x6c03480d301ca 0x14443d1403d80aa 0x34e23184a70dbe) (w 0x12442e989250881 0x34c3d580cd00f2 0xf43d687bd0d52 0x6c2cd836900aa)) (q (w 0x6e41af8036807b 0x90c103826b00a6 0x14e3e480378316 0x15601e801b1072) (w 0x20d43e3826b05ed 0x15601e80550036 0x39642c80190f99 0x6c07280370171))) (q (q (w 0x301c1588080827b 0x2060d2890f019a 0xdc1b486190ba6 0xdc09e87d70036) (w 0xf402a80e50036 0x20ea01ec05500d2 0x329c3de405580f6 0x4f602886fa81cb)) (q (w 0x1f5c0a7c20704d6 0x6c022884301ca 0x15144a8403d807a 0x7945d540e58a82) (w 0x464064810718ca 0xaac3c58bd502ea 0x1ebc4ac81510e8e 0x1c41b486e3106e)))))) (q (q (q (q (q (w 0x12a064c03d01ca 0xda437180c5148a 0x3940648269106e 0x202064c03d0ba6) (w 0x202083c619004e 0x174c08381e70032 0x32430c83690baa 0x210c040c03d0036)) (q (w 0xac443e88248193 0x30743eb82eb052a 0x17840dd87bd0e42 0x3074010410780ee) (w 0x5fe41a801b02c7 0x16ec09983d10535 0x92425f82db050e 0x307437d8721083e))) (q (q (w 0x20940c980e10fae 0x20d4083850f02fe 0x58c12c41078036 0x20d442c80c9020e) (w 0x20601e801b0102 0x19e2064cc9b0f79 0x32413484450366 0xf6040803d008a)) (q (w 0x15744744081953e 0x2043d740c98576 0x20e40298826820f 0x49a029c01b020e) (w 0x2ac0a882ab13fe 0x2cfc0d0413380e2 0x4b20b1c5eb14ba 0x49c41b82b510f6)))) (q (q (q (w 0x1c40b180ab0266 0x6c01e82690b36 0x14c08382690392 0x166c06f87c680a7) (w 0xfa401e40df8036 0x6c3d18625052a 0x14c04087ad0e0a 0xdc02886f08103)) (q (w 0xb52096c20704d6 0x6c06f812d0172 0x14e0408053007a 0x1b0426f80af0b91) (w 0x93c0b081ed0226 0x2ac2f58133024e 0x166c0e4807102c6 0x9a4029803d0036))) (q (q (w 0x58409340538102 0x6bc36f40818272 0x20419484b1057a 0x1ed43d18625018a) (w 0x6c2cd8107153e 0x1bc41c40ab807a 0x202037c2db04d6 0x1bc38940af818a)) (q (w 0x6e2083c0ab0f92 0x1bc4121818b05ce 0x146103826b00a2 0x101c03288c310c1) (w 0x127c123814503aa 0x23a43708251028e 0xaf46318c7711ce 0x58414087bf0b36))))) (q (q (q (q (w 0x12d409c82690f9e 0x1f3c13480810652 0x3142cd80510f9a 0x14c01e80ab020e) (w 0x58c05740518036 0x1440bc8a9f00e2 0xf600d859b007a 0x1d4c41b82350551)) (q (w 0x199c1668271141a 0xae415980851582 0x31413086ed0562 0x1f24134843f049a) (w 0x13cc00d8843143a 0x1c4c01e824d02f6 0x1ebc103818480a3 0x209c50e87130f92))) (q (q (w 0x20ec00d80511086 0xbe415482fc80a3 0x21f442782b1046a 0x2dc39088250106) (w 0x81c60e84f3004e 0x8c1ec821880a7 0x69406680790922 0xda400c843f01a6)) (q (w 0x1ef203cc01b183a 0x14c03c8083829e 0x37c01e807b0036 0xda408d405380a2) (w 0x14402987d70132 0x1c4a028c03d0036 0x2a7c41387af058a 0x105400e405380a2)))) (q (q (q (w 0x11ec4a1854d041e 0x21c43558587096e 0x17ac4f7866b1656 0x1714631401d8392) (w 0x742c48b2b0e36 0x81c09c81610c4a 0x6c02980c5153e 0xb5200ec051007a)) (q (w 0x1e8c3e387070fb6 0x14400e87c9153e 0x14665c8842803b 0x6942ea80830fad) (w 0xe7400380bf00a2 0x14e03b83af0686 0x2eca03cc1d10f79 0x13f40b0820d0272))) (q (q (w 0x2cdc04d890b1306 0xe74029800d060e 0xf400d801d0686 0x5dc6578142801b) (w 0x52451d8a2c803b 0x68427b81b480a7 0x31bc11789ef0d56 0xd1c3e083410566)) (q (w 0x72403881fb00a6 0x1ee1b486e3003a 0x1f0413085c514e5 0x54c0df82ae8107) (w 0x8bc3448a2d00d6 0x20c1598c6f0252 0x1b8c038810f00a6 0x248448b83b906d2))))))) (q (q (q (q (q (q (w 0x740e481fb0096 0xda4371807100a6 0xf400d859b00f6 0x242025c0c5001a) (w 0x1b8c64483b90b36 0xe7448b83cf06d2 0xf4006804b0686 0x7a4458400d8036)) (q (w 0x2cfc482401b8fc6 0x1ec201ec5eb14ba 0x1ea43d987ad1752 0x2f440a585a88097) (w 0x18144ba866880a7 0x14c1cd869b0b92 0x8b422081d311fa 0x152c0018001005e))) (q (q (w 0x93406288b102b6 0x19c4336869d0d4e 0x14e33386510cc6 0x94400080290435) (w 0x314132826102b6 0x20dc00c884e80d7 0x2f4411685a480f7 0x1842041c6630ce2)) (q (w 0x20e2042c2d3096e 0x1ec11d88590032 0xe6c042404b8096 0x12c2bd80830732) (w 0x198c35b867700a6 0x109c34b40538cda 0x1a7c35585c9096e 0x60432c865f0cba)))) (q (q (q (w 0xf9c51188fd03ae 0x93c48882cf199e 0x4bc44540858be6 0x93c042804b0af6) (w 0xef436b405380a6 0x28d406d85a50332 0x3c407740858b0a 0x56c00180010123)) (q (w 0x1abc35b864f0c96 0xf640628263096e 0x1844042804b0b2e 0x6a402c85c10be2) (w 0x166c02982010b0a 0x138c2e4404b80ee 0x93c159826080a7 0x39c674894e8137))) (q (q (w 0x33c45887e3010e 0x86a043c24d018a 0x55c06a85c50056 0xae00180010ea6) (w 0x24e41dc822d0b51 0x1adc45f86f3096e 0x26c33186710cda 0x14c13140ab818a)) (q (w 0x171412d84ec80a7 0x22c2d4812b00a6 0x121c18e8405045a 0x183c598848308fa) (w 0xac055839b0be2 0x190c33686a70d16 0x198c338866b0c6e 0x26c4f780c50136))))) (q (q (q (q (w 0x21c2c1802b818a 0x662029c00d0096 0x19c44f78611045a 0xae015809b0cc6) (w 0xaa045c1a5102d 0x12c0438053018a 0x10f405a4053801a 0x21e1ee85a309ce)) (q (w 0x2ae2a88acf0b45 0x12c13180870dad 0x184404280ab018a 0x17042de85bf0be2) (w 0x14c2c281a900b2 0x12e03b800d0096 0x1f24029c3570111 0x12c3e687c70f86))) (q (q (w 0xc048404b801a 0x1f0c01b87a88007 0x20e402d8716810b 0x2012043c8090f9a) (w 0x1bb2013c7c3004e 0x3f418689dd00fe 0x9c2ea808b06ae 0x10644db4027810e)) (q (w 0x1c8460e807f88d2 0x9e01388131086 0x21643e680ff0f65 0x1f2401b87ae8113) (w 0x81c60e8b6c806f 0x4c20c80530fe6 0x2141ab803708d2 0x47401380890486)))) (q (q (q (w 0x12c006803b00ee 0x2c0c077882e804f 0x207407081f1129e 0x182c2588ac308c2) (w 0x202c416824d06ae 0x150c2a288510392 0x340138547038e 0xd402687dc804f)) (q (w 0x1f841ab89891676 0x10fc3f68a6b0fb2 0x12e0198208806b 0x1314261829f002d) (w 0xd401340899586 0x166c0054027801a 0x329c03c800f04d6 0x111408180510fae))) (q (q (w 0x40c008800b80ee 0x340138445008a 0x1f340258838804f 0x6a025c859008b) (w 0x644024091818a 0x2443d487c30157 0x9a057c00d004e 0x1343d740918122)) (q (w 0x1194009810f00ca 0x1360628a9b01c2 0x1963d8807b0f95 0xae413281550ba6) (w 0x2de17f8222816b 0x2d4066827b0f55 0x1340258357048a 0x244013804b015e)))))) (q (q (q (q (q (w 0x20940448720809b 0x204c122801b019a 0x9ec3de4089801a 0x204c12283570112) (w 0x9c006804b009a 0x62c05b87c68097 0x24464281e10f5a 0x9e0258103004e)) (q (w 0x44013800b1069 0x2e006804b0206 0x174c3e58033106d 0x22c0668747004f) (w 0x1ea2025c00b0baa 0x1f0c006804b0156 0x174c3d8404d801a 0x1ec2044c0cd17b2))) (q (q (w 0x187424885d30282 0x3343d187af0112 0x3fc2cd80a88113 0x2b52048c0770032) (w 0x174c28c84190872 0x1f24080804308d2 0x175404580890122 0x1140268357001a)) (q (w 0x60a021c04b0016 0x67408c806d00ce 0x5240e1822b0346 0x12e0098842808b) (w 0x1d1c09183f7109d 0x12c41280cd1266 0x1c82026c8630ffa 0x2f6424886fb0ec6)))) (q (q (q (w 0x26242cd8039109e 0xd5c4218469001e 0x2094066804d0f7a 0x204c42c80770096) (w 0x10c3eb800b001a 0x40c642811c8073 0x27c4d340438072 0x314025c0eb129e)) (q (w 0x6a44f7404d906a 0x213c5df85c111a6 0x1dc26984b10bb2 0x19e04d846d10c6) (w 0xd544418b631359 0x32ec03384a5002e 0x1c8416d86fb0836 0x3c022867908da))) (q (q (w 0x20d43eb805100f2 0x44021804d0ffa 0xe400680770206 0x1c1a005c0c50016) (w 0x3fa008c70501fe 0xe621f87bf1352 0x2012021c0b10391 0x2bb2022c7c3043e)) (q (w 0x3f4094802f0186 0x33404d887d049a 0x334126801b02f6 0xbe2ea808b0037) (w 0x2f401881290915 0x1ebc06b87048063 0xee4334404d8f46 0x3342be80930106))))) (q (q (q (q (w 0x287403f87c880a3 0x13401d80ff0022 0xee43974011808a 0x30fc2de85f115de) (w 0x1440d381a90276 0x14603b80cd0126 0xac2738203187d 0x944a28051132e)) (q (w 0x3f4008857d0126 0x33404d802f088a 0x15403b85d50116 0x1c04c402b888a) (w 0x22a017c217023a 0xbc2ea802b1676 0xe6418f402b80ee 0x19ac4f786890322))) (q (q (w 0x5cc1bd81a880a3 0x44018857d00a2 0x74021844501fa 0x22c066809b148a) (w 0x1dc015802f0baa 0x5446498bd88023 0x175404580cd0022 0x16439d40118056)) (q (w 0x42015c58902e6 0x3400580770072 0x1f8400987dc8023 0xa4076863c8063) (w 0x1f8c4d386f5023e 0x1bea01cc0c51162 0x98415882f303fe 0x3c16d8093004a)))) (q (q (q (w 0x1ff401c87bd04d6 0x31404d884310c6 0x4c41a80770e42 0x963eb88431026) (w 0x11b4060814d0531 0x13e40cd825c8073 0x17042de837b04c6 0x26c4f7860d0c22)) (q (w 0x3c2be80c5148a 0x1ef401588630fae 0x20d401287fd003a 0x1dc42188130026) (w 0x44006800b104a 0x1ef416f8720803b 0x11a443187fd0036 0x210c40984330cf2))) (q (q (w 0x44006800b003a 0x460b082268017 0x43200dc24116d5 0x3401a801d8272) (w 0x5b418240258016 0x191432a806a8057 0x10e2af86c10d8e 0x14640180851011)) (q (w 0x1f1a02cc0871055 0xda033c82701f2 0x228425880510712 0x124424b82330422) (w 0x23a447380810786 0x16401a82bd153e 0x2c01280670076 0x16c3874025801a)))))))) (q (q (q (q (q (q (q (w 0x31401240358f8a 0x13fc424834c804b 0x4077869104da 0x9340bd82a1022a) (w 0x192c001815a8003 0x1a3434982630c9e 0x12438d834d0b8a 0x402f80111092)) (q (w 0x6242a78b830272 0x1c22000c9a90afa 0x10fc3f280f30fb6 0x127c0b380428007) (w 0x2e0447388e9092e 0xc0b08139057a 0xa52000c00100ce 0x200438680038c4a))) (q (q (w 0x31400040378f86 0x6005800d004a 0x1449b81cd0f51 0x1603b88090f86) (w 0x7c00d828d1089 0x206c14681168037 0xa408780e10036 0x1a64166865102b6)) (q (w 0x15340a385eb04f2 0x7e07480f28037 0x7c00d802d16e1 0x293c2e3849f107a) (w 0x318c63b88e711d2 0x11142fa85e1057a 0x4e40b085490502 0x15240028077000e)))) (q (q (q (w 0x1c4c03787ae800b 0x3c3d4401b8f92 0x3043d5401f8f86 0x134a012c00f0c4a) (w 0x2dc45ca846d0216 0x106401287cd12b6 0x12c400d8007003e 0x11142f080810652)) (q (w 0x1401d80770a92 0x4005800d018a 0xb3c07782d8800b 0x3ac1418bbb12c2) (w 0x17ac1268b37179e 0x1714077889a8037 0x19b402f871b0892 0xe8414486511932))) (q (q (w 0x22a41a5854f0d32 0x30544b18b690312 0x166c5c18c970afa 0x9600d80a70bd6) (w 0x20dc0b3849f0ff1 0x1c3f288170bb2 0x6c09c81610502 0x59c3e5402980ee)) (q (w 0x17d42ec816b0f7e 0x45a016c01f0076 0x29fa021c7c5001e 0x1f2c028c3110ab6) (w 0x10c2ec816b005a 0xa4003801f00ba 0x17d409c81610502 0x6c2f58077088a))))) (q (q (q (q (w 0x6e06280250076 0x12012c01f1009 0x2c00680010036 0x161ff86648003) (w 0x33449a849112ce 0x20b4009805b103a 0x6e3e7880b0a82 0x1244258800509a5)) (q (w 0xe43128a531506 0x6c003881d08da 0x202c3e7883b0e32 0x2c00680770002) (w 0x1f3402987c68003 0x6e01887d8800b 0x189400ec01d0075 0x6c06287110072))) (q (q (w 0x1f1c416800d0866 0x1ea2014c0130016 0xaf438687db0fc6 0x2c0148803018a) (w 0x16c00e4029801a 0x6c40e88150e1e 0x6e5a580c50f8a 0x760b2819b0245)) (q (w 0xa4005800d0035 0x2cc42c184b68037 0x19ac4388b2b0d56 0x22a4065402d93de) (w 0x8a42c284cb1142 0x202c2f58025005a 0x1dc0b081390fb2 0x2d0c00e8932804b)))) (q (q (q (w 0x940668139015a 0x202c3ec8801019a 0x400680290036 0x32c441b401b8016) (w 0x2c00082970bb2 0x156c0b3401b8036 0x7cc4ff81270502 0x760a8803d0192)) (q (w 0x17643d8800f0f95 0x762368077003a 0xbbc31a806d01ed 0x19b43338b830d3a) (w 0x1f440b080110cd6 0x1a8a008c5eb12c6 0x16142c984b51152 0x58414080110652))) (q (q (w 0x314008c5eb12c6 0x76236801d011e 0x965b285d90fd1 0x2d0c4b082cf0add) (w 0x9400e8bcf0096 0x742ec80e4803b 0x17d401f8042803b 0x962228077000e)) (q (w 0x314008c4c70021 0x17d401f881d01e6 0x740128445000e 0x12c00f401d80ee) (w 0x6c062801d00ee 0x96006800b0002 0x202c008c04b0021 0x94062801d0fb2)))))) (q (q (q (q (q (w 0x3400580010036 0x156c0b38126803b 0x58409c803d0eda 0x20dc2ec827c804b) (w 0x584140802500ee 0x31441d804b0272 0x20ec0628010804b 0x6c00e87e5004a)) (q (w 0x6000800b001a 0x9145ae83570055 0x176a005c4bf08d2 0x3ec171400d8002) (w 0x2a9c04b81ef011a 0x107c11c8cbb002e 0x465638463048e 0x299a00bc0b90f8d))) (q (q (w 0x2fb40fd8caf03c6 0x6e03881770082 0x167c02b81530495 0x250c23e82b70b3a) (w 0x2cac43882330bda 0xe0409b8269087e 0x7600080710bd6 0x7541de83110495)) (q (w 0x962f589070212 0xc0a014c0010bb9 0x2aa42fe402b8002 0x2df445a402d8bf2) (w 0xf600086dc8063 0x1c8a020c0010c29 0x42eb40438002 0x15e00083008097)))) (q (q (q (w 0x34202cc0010c0d 0x430d405f8002 0x1b6000873280d7 0xc22037c0010ea9) (w 0x40b440778002 0x1fe000873480f3 0x252040c0010581 0x413940838002)) (q (w 0x21e0008276810b 0x61a044c00102bd 0x40ac408d8002 0x560008014811f) (w 0x202000c00101e9 0x30ac21d40918082 0x94c000878e8127 0x25613782750b8e))) (q (q (w 0x1f1404280810e1d 0x2cac2a18232812f 0x26e04280808133 0x27e39080330e0d) (w 0x1c82053c04b0fad 0x2a6053803300b6 0x107c560808316a1 0x2df424c80ca8107)) (q (w 0x5c42c586cd0062 0x78c04a403182ea 0xc40d0819f146a 0x1c41708b2b10e2) (w 0x20a018cb2b0a86 0x20438f40838c4a 0x31ec4194095810a 0x124c36b81c08157))))) (q (q (q (q (w 0x126401240ad8932 0x124c01640258736 0x1b5a016c6c70742 0x2cc41f085c30126) (w 0x15f46478a7909f6 0x60bb8c910002 0x127449a87911555 0x2bb2049c0bb018e)) (q (w 0x29642e38429062a 0x339c24e8ae10882 0x132a057c66b1992 0x11440940b19262) (w 0x8ac114866a808b 0x2de0718a64816b 0x7205cc1db1771 0x24a00ec071016e))) (q (q (w 0xb842f5813717ce 0x4c427f409380e2 0x2de2be853f1772 0x2ee5fd87270465) (w 0x2140fe8089036d 0x2f601488168113 0x21c445082d10ab1 0x306341801a817f)) (q (w 0x30e3d7807f0e25 0x109c1038a0f0131 0x1a0c57082b1107e 0x20dc42187271342) (w 0x2f4042883b0fca 0x316025800d0f92 0x18d427380a10cd5 0xafc57b85f90b8e)))) (q (q (q (w 0x295c3c88ccb0882 0x31c4d0849d15c2 0x210c064c5eb0143 0x3441b883b0fca) (w 0x18e450080b2819b 0x244405a81211532 0x32c1d086990d2a 0x2ce24d84950f22)) (q (w 0x2d618d89091801 0x2f4062804b0199 0x2f641387c90186 0x844134843f069d) (w 0x3163e786828187 0x336070839f0e25 0x33e05e802904f9 0x2441c85e500f9))) (q (q (w 0x205c07580cf1082 0x179203ec0bd0052 0x20e43e48073019a 0x1ebc06788410012) (w 0xa440b80bd00fa 0x205c08885eb083a 0x3405e88370052 0x213c01380648013)) (q (w 0x16c38a4027801a 0x24414884b0f96 0x20438a4065801a 0x1f2c00d808500e7) (w 0x244258065100e 0xa5438a401b801a 0x1f600680090c4a 0xb405681090cd9))))))) (q (q (q (q (q (q (w 0xc401282d1059e 0x201c046807105c2 0x189403e881900ca 0x2400d88450f96) (w 0x17ac42588470fd2 0x6e0068829004e 0x1ec4425802b0f95 0x6e00680090036)) (q (w 0xe40428125100d 0x1c40c87150102 0x1f2c31280270036 0x6e006884b0012) (w 0x1f2c00d802b0f61 0x6e00680091096 0x212c3e5804100e5 0x3400d884d0012))) (q (q (w 0x146405280628037 0x22012c41908d2 0x4c01a40278152 0x2acc48340138012) (w 0x24312849d040e 0x109c3e78166805b 0x220424e8ae114ae 0x174016800509ba)) (q (w 0xb639380090832 0x9a421f80130192 0x1f3c02d87188027 0x6c00480270026) (w 0x3074010808a8027 0x124463940278012 0x12fc02287d71626 0x1e6c55c8a628063)))) (q (q (q (w 0x37414384911202 0x1c451b823d07fe 0x27c01880330136 0x307402280270626) (w 0x6c134843f0012 0x88438740278026 0x59a018c0090e0e 0x9a421f8099059e)) (q (w 0x137444085eb00a2 0x107c2528bf4806b 0x2404d86e10022 0x24018809b0f8a) (w 0x5c3e2401184d2 0x14606188f8802f 0x10fc24f84970132 0x83a02ec01b04d2))) (q (q (w 0x107c1248083059a 0x241c2a686e900c7 0x5c312829500ba 0xb842f58031097e) (w 0x4c01b801100e2 0x1c62008c0270012 0x4440e87cf0006 0x26c38640038012)) (q (w 0x6c0048b250f86 0x17ac001818d0142 0x10fc00d8013004e 0x1e8a001c00d04d2) (w 0x4600487c50812 0x1894010802b0f55 0x4600180090022 0x4f2009c04b0f79))))) (q (q (q (q (w 0x21410380130032 0x12542034021814e 0x28dc11e80dd1626 0x5740d6402780e2) (w 0xda400787bd00ae 0xc0538009183a 0x7c18980268063 0x240108b3d0062)) (q (w 0x4400d80030392 0x9e3df802c8043 0x9c018cb25003d 0x4400d80210012) (w 0x109c0b340278006 0x220424e8ae114ae 0x2401287cd09ba 0x1e8c3df87270392))) (q (q (w 0x7c4878500804b 0x243df8027004a 0x8439380030392 0x9600680110036) (w 0x2cf4010802d0035 0xc00480310022 0x9e008801b0042 0xda402d800f0e09)) (q (w 0x168400f400f8012 0x9459e8027001e 0x2400880210e4e 0xe00181c90036) (w 0xe4388400f8f8e 0x2400780610c4a 0x18c37540118006 0x295c2a680bf0962)))) (q (q (q (w 0x30402e89070212 0x19c388807105c2 0x4742f580111006 0x6c004800f0c4a) (w 0x46001882d0fc2 0x443d6802b001d 0xea001c0090006 0x2b2007c00306d2)) (q (w 0x1bc1688035047e 0x208405d8bfb0626 0x216c3fa80850052 0x1d4434801b101e) (w 0xc00780090fa6 0x2fec39380508023 0xb8401488210176 0x216c3fa801100e2))) (q (q (w 0x21a400d800f101e 0xc00487d300ea 0x1ee403f871c801f 0xc41887d3001e) (w 0xea401e82dc8007 0x3e004800307de 0x1c7a008c09d0011 0x2c94411401f8006)) (q (w 0x1f54312801f052a 0x6c00480111022 0x3e01e800f0006 0x2443e340118e22) (w 0x2400188330022 0xf4433400f801e 0x1e2001c00f0006 0x25a007c445005e)))))) (q (q (q (q (q (w 0xc00480070052 0x4404a87d48023 0x3c00140118012 0x7e02180808037) (w 0x2dc401f81170e1e 0x1c00d85f50052 0x6e00184450012 0x2e3c3dd40218e3e)) (q (w 0x28a012c01b0006 0x2d442258aa70b1a 0x12c437c841f0492 0x2ac42b82dd004a) (w 0x1f5401086250072 0x111400887bb0012 0x96006801b0006 0x17c2c780a315b9))) (q (q (w 0x189420f82491582 0x9416686f9001a 0x111401c80ab10ae 0x189400187bb0022) (w 0x6c3ea802105ba 0x41441140118012 0x4600d80030022 0x44010801f0fa9)) (q (w 0x4601e80090036 0x219c00380291041 0x1c72001c0110006 0x104004862300da) (w 0xe00180110fa6 0x1f2c03d80330f61 0x4d2008c00d109e 0x15f4462860d07c2)))) (q (q (q (w 0x23c087401b8006 0x6f41b5836f1842 0x15f465585a707b6 0x1604319864d1462) (w 0x4400187b709ba 0x1aac00d826d0012 0x13742c08ccf0cd6 0x265c51880550f6e)) (q (w 0xc2be80090022 0x364065401b8026 0x170c274855303ea 0x31c24a849b17c6) (w 0x114487801f9626 0x440018005002e 0x340048055087e 0x694501801e800b))) (q (q (w 0x27c00580450052 0x1a4002803310b2 0xc02a801b087e 0x1600680090022) (w 0x6e3de85d50115 0x222002c0050025 0x29c00a807700d6 0xc2cd82850f0e)) (q (w 0x26940014013810e 0x11c00c8858802b 0x4c0b7818b002a 0xc2cd800504d2) (w 0x1600480690022 0x31c24881cb0045 0x15c30e8c010c02 0x1e8c3de801b0a9a))))) (q (q (q (q (w 0x284456c8015009e 0x1a42be84dd09f2 0x44001800500aa 0x11a453440138012) (w 0x31c0598b12802b 0x24008800500aa 0x7e038823d0006 0x5c0298045121e)) (q (w 0x44009843f0f9a 0x340048069000a 0x86014808a802f 0x7a00ac4bf0029) (w 0x27c00a80451406 0x5c01988590042 0x44002843f00d2 0x4e00680130012))) (q (q (w 0x2f8c05a80491401 0x248411e8403018e 0x1144928071146e 0x4c3de801b009a) (w 0xc002806900aa 0x1600680090022 0x29c00c807f0e41 0x160048069000a)) (q (w 0x15f43e587cf027d 0x43a008c00d0006 0x5f413681bf1526 0x2bc05b849d018e) (w 0x19ac34880291032 0x62466782d10aae 0x15f45c188470f62 0x34002843f0006)))) (q (q (q (w 0x293c4a589aa8027 0x4404280130a9e 0x10fc0018b83059a 0x3143e54011800a) (w 0x34002843f0006 0x2400587148027 0x2c4555400b801a 0x268448384cf0562)) (q (w 0x214001849d018e 0x142f580291032 0x21140058807001a 0x4c008843f0f62) (w 0x1a0c001400b801a 0x46002843f0016 0x44009c0291039 0xc2a78907093a))) (q (q (w 0x2e2005c0050016 0x5dc258881908c6 0xc2be8c8f0002 0x60068009108e) (w 0x2423485df14d1 0x60068001108a 0x34008c0291031 0x24c167801c802b)) (q (w 0x1ec40008807002a 0x1421f8003108e 0x1a0a000c00d0016 0x40018005087e) (w 0x259c0c6881c8017 0x290c1ff871917ea 0x452d84910016 0x3400180050012))))))))) (q (q (w 0x1f2c03f87148003 0x1a0a004c00d0002 0x14004854f169e 0x413481c90006) (w 0x20b43f086828003 0x1400180011052 0x160078001801a 0x3400080070021)) (q (w 0x17d452586828013 0x3400180050012 0x600080070026 0xf8c411400580b2) (w 0x4426854f0052 0x3400180050bd6 0x7a 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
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
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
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
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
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
  have u127 := (R u63 Z3211 63)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2695797 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4103,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1129,Z2017,(R Z3208 u125 125)⟩,⟨(R Z188 u76 76),(R (R Z1389 u89 89) u123 123),(R u37 Z2284 37),Z3613⟩,⟨(R Z559 u76 76),(R u37 (R u1 Z1666 1) 37),Z2639,(R Z3963 u15 15)⟩,⟨Z959,Z1853,Z2813,Z4031⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4120,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1170 85),Z2058,Z3308⟩,⟨(R Z401 u80 80),Z1447,Z2356,Z3689⟩,⟨(R u16 (R u14 Z675 14) 16),Z1737,Z2683,(R Z3979 u15 15)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 (R Z1888 u5 5) 37),Z2875,Z4048⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4138 u48 48),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1223,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3359⟩,⟨(R u12 Z463 12),Z1527,Z2417,Z3810⟩,⟨(R u21 (R u1 Z849 1) 21),Z1771,(R u37 (R u21 Z2710 21) 37),Z3996⟩,⟨Z1041,(R u37 Z1911 37),(R u57 Z2925 57),(R Z4066 u32 32)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4157,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2222 u105 105) u123 123),Z3506⟩,⟨Z512,Z1596,Z2541,(R (R Z3903 u8 8) u32 32)⟩,⟨Z921,Z1813,Z2777,Z4013⟩,⟨Z1076,(R u37 Z1969 37),Z3052,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4107,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1140 21),Z2042,(R u63 Z3231 63)⟩,⟨(R Z193 u76 76),Z1421,(R Z2299 u173 173),Z3639⟩,⟨(R u12 Z567 12),(R u101 (R u65 Z1692 65) 101),(R (R Z2644 u113 113) u123 123),(R Z3967 u15 15)⟩,⟨Z970,Z1862,(R u63 Z2824 63),Z4036⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4125,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1189,(R u57 Z2074 57),Z3317⟩,⟨(R Z405 u80 80),(R u85 Z1475 85),Z2369,Z3697⟩,⟨(R u16 (R u14 Z687 14) 16),Z1752,Z2687,Z3984⟩,⟨Z1020,(R u101 Z1892 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4053⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4143,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1228,Z2188,Z3428⟩,⟨(R u12 Z473 12),Z1541,(R Z2434 u127 127),Z3820⟩,⟨Z894,Z1782,(R u101 (R u85 Z2736 85) 101),(R Z4000 u48 48)⟩,⟨(R u21 Z1057 21),(R u101 Z1934 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R Z4070 u32 32) u48 48)⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4163,(R u12 Z150 12),(R u12 Z150 12)⟩,Z1341,Z2254,Z3522⟩,⟨(R u12 Z521 12),Z1637,(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z3907 u8 8)⟩,⟨Z930,Z1818,Z2792,(R Z4019 u32 32)⟩,⟨(R u21 Z1081 21),(R u37 Z1974 37),(R Z3103 u123 123),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4111,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1144 21),Z2048,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R (R Z298 u69 69) u78 78),Z1429,Z2329,Z3649⟩,⟨Z618,Z1724,Z2675,(R Z3971 u15 15)⟩,⟨Z982,Z1867,Z2851,Z4040⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4129,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1213,Z2086,Z3322⟩,⟨(R u1 Z420 1),Z1500,Z2382,Z3753⟩,⟨(R Z772 u80 80),Z1756,Z2691,(R Z3988 u32 32)⟩,⟨Z1029,(R u101 Z1898 101),Z2903,Z4057⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4148,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u57 Z1245 57),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3491⟩,⟨(R u14 Z477 14),(R u63 Z1571 63),Z2482,Z3866⟩,⟨Z898,Z1791,Z2765,Z4004⟩,⟨(R u85 Z1062 85),(R u101 Z1939 101),(R u122 (R u121 Z2976 121) 122),(R Z4074 u32 32)⟩⟩,⟨⟨(R u12 Z161 12),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2266,Z3546⟩,⟨(R Z538 u15 15),Z1650,(R Z2590 u113 113),(R Z3911 u8 8)⟩,⟨Z941,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2796,Z4023⟩,⟨(R u85 Z1104 85),(R u101 Z1987 101),(R u63 (R u57 Z3117 57) 63),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4116,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1159 85),Z2054,Z3304⟩,⟨Z346,Z1438,Z2346,Z3665⟩,⟨Z663,Z1729,Z2679,(R Z3975 u15 15)⟩,⟨Z990,(R u37 Z1873 37),(R Z2858 u127 127),Z4044⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4134 u48 48),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1218,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3327⟩,⟨(R u65 Z443 65),(R u14 Z1517 14),Z2409,Z3765⟩,⟨Z830,Z1762,Z2695,Z3992⟩,⟨Z1037,(R u37 Z1906 37),Z2910,Z4061⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4152,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1288,(R (R Z2217 u105 105) u123 123),Z3500⟩,⟨Z505,Z1584,(R Z2486 u80 80),(R Z3899 u8 8)⟩,⟨Z904,Z1800,Z2769,Z4008⟩,⟨(R u85 Z1068 85),Z1958,(R u122 (R u121 Z2980 121) 122),Z4079⟩⟩,⟨⟨Z179,Z1373,(R Z2275 u76 76),Z3609⟩,⟨Z555,(R Z1656 u80 80),(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z3915 u8 8)⟩,⟨Z946,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2804,Z4027⟩,⟨(R u85 Z1110 85),(R u101 Z1998 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4104,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1130 21),Z2023,(R u63 Z3225 63)⟩,⟨(R Z189 u76 76),(R (R Z1390 u89 89) u123 123),(R u37 Z2287 37),Z3632⟩,⟨(R Z560 u76 76),(R u37 (R u1 Z1672 1) 37),(R (R Z2641 u113 113) u123 123),(R Z3964 u15 15)⟩,⟨Z962,Z1854,(R u63 Z2814 63),Z4032⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4121,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1171 85),Z2060,Z3309⟩,⟨Z402,(R u21 Z1449 21),Z2358,Z3690⟩,⟨(R u14 Z677 14),Z1749,Z2684,Z3981⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1889 101),(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4050 u32 32)⟩⟩,⟨⟨⟨Z87,(R Z4139 u48 48),Z87,Z87⟩,Z1225,(R Z2165 u105 105),Z3378⟩,⟨Z469,Z1530,Z2421,Z3813⟩,⟨(R u85 (R u65 Z862 65) 85),Z1773,(R u37 (R u21 Z2716 21) 37),Z3997⟩,⟨(R u21 Z1044 21),(R u37 Z1913 37),(R u57 Z2926 57),(R Z4067 u32 32)⟩⟩,⟨⟨⟨Z139,Z4158,Z139,Z139⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2250,Z3517⟩,⟨(R u12 Z515 12),(R Z1601 u127 127),Z2548,(R Z3904 u8 8)⟩,⟨Z922,Z1814,Z2778,Z4014⟩,⟨(R u21 Z1077 21),(R u37 Z1970 37),(R u122 Z3089 122),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4108,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1141 21),Z2045,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R (R Z270 u5 5) u8 8),Z1422,(R u101 Z2304 101),Z3641⟩,⟨(R u16 (R u12 Z570 12) 16),(R u101 (R u65 Z1698 65) 101),(R Z2645 u123 123),(R Z3968 u15 15)⟩,⟨Z971,Z1864,Z2829,Z4037⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4126,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1195,(R u57 Z2076 57),Z3318⟩,⟨Z406,(R u85 Z1481 85),Z2376,Z3703⟩,⟨(R (R u14 Z696 14) u142 142),Z1753,Z2688,Z3985⟩,⟨Z1022,(R u101 Z1894 101),Z2896,Z4054⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4144,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1231,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3430⟩,⟨(R u12 Z474 12),(R Z1551 u78 78),Z2463,Z3823⟩,⟨Z895,Z1785,(R u101 (R u85 Z2742 85) 101),Z4001⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1936 101),(R u122 (R u121 Z2973 121) 122),(R Z4071 u32 32)⟩⟩,⟨⟨⟨Z151,Z4165,Z151,Z151⟩,Z1352,Z2255,Z3524⟩,⟨(R u12 Z522 12),Z1641,(R (R (R Z2563 u52 52) u58 58) u178 178),(R Z3908 u8 8)⟩,⟨Z931,Z1819,Z2793,Z4020⟩,⟨(R u21 Z1083 21),(R Z1983 u167 167),(R u63 (R u57 Z3106 57) 63),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4112,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1154 u151 151),Z2049,(R (R u63 (R Z3237 u59 59) 63) u191 191)⟩,⟨Z331,Z1431,Z2335,Z3651⟩,⟨Z656,Z1726,Z2676,(R (R Z3972 u15 15) u48 48)⟩,⟨Z983,Z1868,(R Z2853 u127 127),(R Z4041 u48 48)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4130,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1214,Z2117,Z3323⟩,⟨(R Z429 u137 137),(R u14 Z1506 14),(R u63 Z2394 63),Z3755⟩,⟨(R Z773 u80 80),Z1759,Z2692,Z3989⟩,⟨Z1033,(R u101 Z1901 101),Z2906,Z4058⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4149,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u57 Z1248 57),Z2201,Z3495⟩,⟨(R u14 Z478 14),(R (R Z1574 u15 15) u32 32),(R Z2483 u80 80),Z3868⟩,⟨Z899,Z1796,Z2766,Z4005⟩,⟨(R u85 Z1064 85),(R u101 Z1940 101),(R u122 (R u121 Z2977 121) 122),(R Z4075 u32 32)⟩⟩,⟨⟨(R Z164 u8 8),(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2271 u76 76),Z3559⟩,⟨Z550,(R Z1653 u80 80),Z2594,(R Z3912 u8 8)⟩,⟨Z943,(R (R Z1840 u44 44) u164 164),Z2797,Z4024⟩,⟨(R u85 Z1105 85),(R u101 Z1995 101),(R u63 (R u57 Z3118 57) 63),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4117,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1166 85),Z2055,Z3305⟩,⟨(R Z349 u69 69),(R Z1441 u76 76),(R u14 Z2347 14),Z3666⟩,⟨(R (R Z665 u69 69) u78 78),Z1732,Z2680,(R Z3976 u15 15)⟩,⟨Z992,(R u37 Z1875 37),Z2859,Z4045⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4135 u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1219,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3328⟩,⟨Z459,Z1518,Z2412,Z3767⟩,⟨(R u21 (R u1 Z836 1) 21),Z1763,Z2698,Z3993⟩,⟨Z1038,(R u37 Z1907 37),Z2911,Z4062⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4154,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1293,(R Z2218 u105 105),Z3501⟩,⟨(R (R Z506 u76 76) u78 78),Z1585,(R Z2487 u80 80),(R Z3900 u8 8)⟩,⟨Z906,Z1801,Z2770,Z4009⟩,⟨(R u85 Z1069 85),(R u37 Z1959 37),(R u122 (R u121 Z2981 121) 122),Z4080⟩⟩,⟨⟨Z180,Z1375,Z2276,Z3610⟩,⟨Z556,(R Z1657 u80 80),(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z3916 u8 8)⟩,⟨Z954,Z1846,Z2806,Z4028⟩,⟨(R u85 Z1111 85),(R u101 Z2000 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4105 u48 48),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1131 21),(R (R Z2033 u8 8) u48 48),(R u63 Z3226 63)⟩,⟨(R Z191 u76 76),(R (R Z1391 u89 89) u123 123),(R u37 Z2290 37),Z3633⟩,⟨(R Z562 u76 76),(R u37 (R u1 Z1677 1) 37),(R (R Z2642 u113 113) u123 123),(R Z3965 u15 15)⟩,⟨Z967,Z1857,(R u63 Z2815 63),Z4034⟩⟩,⟨⟨⟨Z35,Z4122,Z35,Z35⟩,Z1180,(R u57 Z2067 57),Z3310⟩,⟨(R Z403 u80 80),(R u21 Z1452 21),Z2366,Z3691⟩,⟨(R u16 (R u14 Z683 14) 16),Z1750,Z2685,Z3982⟩,⟨Z1016,(R u101 Z1890 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4051⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4141,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1226,Z2170,Z3422⟩,⟨(R u14 (R u12 Z471 12) 14),Z1537,Z2426,Z3816⟩,⟨(R u85 (R u65 Z868 65) 85),Z1774,(R u37 (R u21 Z2719 21) 37),Z3998⟩,⟨(R u21 Z1046 21),(R u101 Z1932 101),(R u57 Z2927 57),(R Z4068 u32 32)⟩⟩,⟨⟨⟨Z141,Z4159,Z141,Z141⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2251,Z3519⟩,⟨(R u12 Z516 12),(R Z1605 u127 127),Z2551,(R Z3905 u8 8)⟩,⟨Z923,Z1815,Z2790,Z4017⟩,⟨(R u21 Z1078 21),(R u37 Z1971 37),(R u122 Z3092 122),(R Z4085 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4109,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1142 21),Z2046,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z285,Z1425,(R u101 Z2311 101),Z3644⟩,⟨(R u16 (R u12 Z576 12) 16),Z1712,(R (R Z2646 u113 113) u123 123),(R Z3969 u15 15)⟩,⟨Z972,Z1865,Z2838,Z4038⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4127,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1203 u8 8) u32 32),(R u57 Z2080 57),Z3319⟩,⟨(R u1 Z408 1),(R u85 Z1487 85),(R Z2379 u78 78),Z3706⟩,⟨Z762,Z1754,Z2689,Z3986⟩,⟨Z1023,(R u101 Z1895 101),Z2897,Z4055⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4145,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u57 Z1239 57),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3488⟩,⟨(R u12 Z475 12),Z1553,Z2472,Z3825⟩,⟨Z896,Z1787,Z2753,Z4002⟩,⟨(R u85 Z1060 85),(R u101 Z1937 101),(R u122 (R u121 Z2974 121) 122),(R Z4072 u32 32)⟩⟩,⟨⟨(R u12 Z155 12),Z1358,Z2260,Z3525⟩,⟨Z528,Z1643,(R (R (R Z2565 u52 52) u58 58) u178 178),(R (R Z3909 u8 8) u48 48)⟩,⟨Z934,Z1822,Z2794,Z4021⟩,⟨(R u21 Z1085 21),(R u101 Z1985 101),(R u57 Z3111 57),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4114,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1156 85),Z2051,Z3302⟩,⟨Z334,Z1433,(R u14 Z2336 14),Z3661⟩,⟨Z657,Z1727,Z2677,(R Z3973 u15 15)⟩,⟨Z985,Z1869,(R Z2854 u127 127),Z4042⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4131,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1216,Z2124,Z3325⟩,⟨(R u65 Z434 65),Z1507,(R u63 Z2399 63),Z3756⟩,⟨(R Z774 u80 80),Z1760,Z2693,Z3990⟩,⟨Z1035,(R u101 (R Z1904 u69 69) 101),Z2907,Z4059⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4150,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u57 Z1251 57),Z2205,Z3496⟩,⟨Z479,Z1580,(R Z2484 u80 80),(R (R Z3897 u8 8) u15 15)⟩,⟨Z901,Z1797,Z2767,Z4006⟩,⟨(R u85 Z1065 85),(R u101 Z1941 101),(R u122 (R u121 Z2978 121) 122),(R Z4076 u32 32)⟩⟩,⟨⟨Z174,(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2272 u76 76),Z3560⟩,⟨Z551,Z1654,Z2610,(R Z3913 u8 8)⟩,⟨Z944,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2799,(R Z4025 u48 48)⟩,⟨(R u85 Z1106 85),(R u101 Z1996 101),Z3158,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4118,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1167 85),Z2056,Z3306⟩,⟨(R Z352 u69 69),(R Z1444 u76 76),(R u14 Z2348 14),Z3668⟩,⟨(R (R Z669 u69 69) u78 78),Z1734,Z2681,(R Z3977 u15 15)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1880 37),Z2862,Z4046⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4136 u48 48),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1221,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3351⟩,⟨(R u14 (R u12 Z460 12) 14),(R u14 Z1519 14),Z2413,Z3773⟩,⟨(R u21 (R u1 Z842 1) 21),Z1765,Z2699,Z3994⟩,⟨Z1039,(R u37 Z1908 37),(R u57 Z2923 57),Z4063⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4155,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1305,(R (R Z2219 u105 105) u123 123),Z3503⟩,⟨(R (R Z508 u76 76) u78 78),Z1587,(R u57 Z2490 57),(R Z3901 u8 8)⟩,⟨Z908,Z1808,Z2771,Z4010⟩,⟨(R u85 Z1073 85),(R u37 Z1960 37),(R u122 (R u121 Z2982 121) 122),Z4081⟩⟩,⟨⟨Z183,Z1384,(R u37 Z2278 37),Z3611⟩,⟨Z557,(R Z1658 u80 80),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3961 u15 15)⟩,⟨Z956,Z1850,(R u63 Z2811 63),Z4029⟩,⟨(R u85 Z1112 85),Z2009,(R (R (R Z3181 u58 58) u64 64) u190 190),Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4106,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1133 21),(R (R Z2035 u8 8) u48 48),(R u63 Z3227 63)⟩,⟨(R Z192 u76 76),(R (R Z1393 u89 89) u123 123),(R u37 Z2291 37),Z3635⟩,⟨(R u16 (R u12 Z566 12) 16),(R u37 (R u1 Z1678 1) 37),(R Z2643 u113 113),(R (R Z3966 u15 15) u32 32)⟩,⟨Z969,Z1861,(R u63 Z2823 63),(R Z4035 u32 32)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4124 u48 48),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1182,(R u57 Z2070 57),(R Z3312 u127 127)⟩,⟨(R Z404 u80 80),(R u21 Z1458 21),Z2367,Z3696⟩,⟨(R u16 (R u14 Z684 14) 16),Z1751,Z2686,Z3983⟩,⟨Z1017,(R u101 Z1891 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4052⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4142,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1227,Z2181,Z3427⟩,⟨(R u14 (R u12 Z472 12) 14),Z1539,(R Z2432 u127 127),Z3817⟩,⟨Z883,Z1775,(R u37 (R u21 Z2720 21) 37),(R Z3999 u48 48)⟩,⟨(R u21 Z1052 21),(R u101 Z1933 101),(R u57 Z2928 57),(R Z4069 u32 32)⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4162,(R u12 Z149 12),(R u12 Z149 12)⟩,(R Z1335 u89 89),Z2252,Z3521⟩,⟨(R u12 Z520 12),Z1634,Z2560,(R Z3906 u8 8)⟩,⟨Z925,Z1817,Z2791,Z4018⟩,⟨(R u21 Z1080 21),(R u37 Z1972 37),(R u122 Z3094 122),(R Z4086 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4110,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1143 21),Z2047,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨(R (R Z297 u69 69) u78 78),Z1427,(R (R Z2325 u105 105) u125 125),Z3645⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1723,Z2674,(R Z3970 u15 15)⟩,⟨Z980,Z1866,Z2839,Z4039⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4128,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1206 u8 8) u32 32),(R u57 Z2083 57),Z3321⟩,⟨(R u1 Z415 1),(R (R Z1496 u89 89) u125 125),(R Z2380 u78 78),Z3752⟩,⟨Z764,Z1755,Z2690,(R Z3987 u32 32)⟩,⟨Z1024,(R u101 Z1896 101),Z2901,(R Z4056 u48 48)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4146,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u57 Z1242 57),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3489⟩,⟨(R u14 Z476 14),(R u63 Z1566 63),Z2475,Z3854⟩,⟨Z897,Z1788,Z2764,Z4003⟩,⟨(R u85 Z1061 85),(R u101 Z1938 101),(R u122 (R u121 Z2975 121) 122),(R Z4073 u32 32)⟩⟩,⟨⟨(R u12 Z156 12),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2261,Z3545⟩,⟨Z532,Z1647,(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z3910 u8 8)⟩,⟨Z936,Z1825,Z2795,Z4022⟩,⟨(R u85 Z1103 85),(R u101 Z1986 101),(R u57 Z3112 57),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4115 u48 48),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1157 85),Z2052,Z3303⟩,⟨Z335,Z1435,(R u14 Z2339 14),Z3663⟩,⟨Z660,Z1728,Z2678,(R Z3974 u15 15)⟩,⟨Z989,Z1870,(R Z2856 u127 127),Z4043⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4133 u48 48),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1217,Z2135,Z3326⟩,⟨(R u65 Z437 65),(R u14 Z1510 14),(R (R Z2404 u15 15) u48 48),Z3757⟩,⟨(R Z775 u80 80),Z1761,Z2694,Z3991⟩,⟨Z1036,Z1905,Z2909,Z4060⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4151,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1256,Z2214,Z3498⟩,⟨Z495,Z1582,(R Z2485 u80 80),(R Z3898 u8 8)⟩,⟨Z903,Z1799,Z2768,Z4007⟩,⟨(R u85 Z1066 85),Z1957,(R u122 (R u121 Z2979 121) 122),(R Z4077 u32 32)⟩⟩,⟨⟨Z177,Z1372,(R Z2273 u76 76),Z3608⟩,⟨Z554,(R Z1655 u80 80),Z2613,(R Z3914 u8 8)⟩,⟨Z945,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2802,Z4026⟩,⟨(R u85 Z1107 85),(R u101 Z1997 101),Z3178,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4119,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1168 85),Z2057,Z3307⟩,⟨(R Z400 u80 80),(R Z1446 u76 76),(R u14 Z2349 14),Z3670⟩,⟨(R u16 (R u14 Z674 14) 16),Z1735,Z2682,(R Z3978 u15 15)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1885 37),Z2863,Z4047⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4137 u48 48),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1222,(R (R Z2142 u58 58) u170 170),Z3353⟩,⟨(R u12 Z462 12),(R u14 Z1520 14),Z2415,Z3774⟩,⟨(R u21 (R u1 Z847 1) 21),Z1770,Z2700,Z3995⟩,⟨Z1040,(R u37 Z1910 37),(R u57 Z2924 57),(R Z4065 u32 32)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4156,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2220 u105 105) u123 123),Z3505⟩,⟨(R (R Z511 u76 76) u78 78),Z1591,Z2511,(R Z3902 u8 8)⟩,⟨Z920,Z1811,Z2776,Z4012⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1961 37),(R u122 Z2998 122),Z4082⟩⟩,⟨⟨Z186,(R Z1388 u89 89),(R u37 Z2281 37),Z3612⟩,⟨Z558,Z1659,(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3962 u15 15)⟩,⟨Z957,Z1852,Z2812,Z4030⟩,⟨Z1128,Z2011,(R (R Z3182 u64 64) u190 190),Z4100⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
