import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2683743 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244399) (lf 57349) (lf 57349)) (lf 29140078370853) (lf 7315529805) (lf 1135039063399170220)) (node (node (lf 112710479126669) (lf 117658213859356) (lf 112710479126669) (lf 112710479126669)) (lf 4228243471) (lf 14698586323) (lf 16980549845)) (node (node (lf 117108257235077) (lf 125358687682646) (lf 117108257235077) (lf 117108257235077)) (lf 105565197238424) (lf 105181121531399715726917660) (lf 3252619)) (node (lf 121508719763613) (lf 1581121) (lf 6913040483) (lf 3326271))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (lf 1324114368627269638) (lf 7449747535) (lf 1974385)) (node (node (lf 82209907429036952849055752) (lf 131951999451166) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 62126769446957) (lf 1098999269653364884) (lf 8389615675)) (node (node (lf 10256524826167014998022) (lf 138553901154406) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 35738222026781) (lf 139103053717661) (lf 3522833)) (node (lf 7010483411371519295630) (lf 55531042086981) (lf 1062975421309026468) (lf 3342663))) (node (node (node (lf 10134560903) (lf 86871082516496) (lf 10134560903) (lf 10134560903)) (lf 11342749833) (lf 14966972559) (lf 1085498367919390896)) (node (node (lf 14161191059) (lf 116560312827956) (lf 14161191059) (lf 14161191059)) (lf 132503030800529) (lf 1108007568553853078) (lf 141304224653501)) (node (lf 10330320810210796666888) (lf 106115557187741) (lf 6376054863) (lf 3522845)) (node (lf 53330676293663) (lf 56630687883271) (lf 9076870067985174806694) (lf 3424599))) (node (node (node (lf 9731907719) (lf 1245208) (lf 9731907719) (lf 9731907719)) (lf 7315365933) (lf 16174948557) (lf 2056439)) (node (node (lf 46730922074117) (lf 116561118134336) (lf 46730922074117) (lf 46730922074117)) (lf 12148170901) (lf 1810525) (lf 141304224751809)) (node (lf 102815008792731) (lf 9298023808194401632412) (lf 53332690051153) (lf 3326251)) (node (lf 88521357598865) (lf 14027366537) (lf 68727060930637) (lf 3440993)))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1204357) (lf 1204357)) (lf 55528894341157) (lf 14027432133) (lf 7584211023)) (node (node (lf 9961593105864873598982) (lf 131951865233436) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 12819226791) (lf 14698569875) (lf 16443416757)) (node (node (lf 117110136348821) (lf 138552827412566) (lf 117110136348821) (lf 117110136348821)) (lf 136352328122520) (lf 123709890977949) (lf 3326211)) (node (lf 8117288054694580748428) (lf 1441187619047702576) (lf 1876069) (lf 3440961))) (node (node (node (lf 13221601413) (lf 3416479) (lf 13221601413) (lf 13221601413)) (lf 127005338427527) (lf 7449862223) (lf 7584210993)) (node (node (lf 7674638247921714299016) (lf 1376296) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 91882494582086001678942224) (lf 1761367) (lf 16980598971)) (node (lf 87421443301511) (lf 35738221977629) (lf 53332690034775) (lf 3277079)) (node (lf 8191210140627843072142) (lf 14295867589) (lf 1892455) (lf 3260747))) (node (node (node (lf 13355835527) (lf 105562780467216) (lf 13355835527) (lf 13355835527)) (lf 163831125229612) (lf 62128917192783) (lf 1007715)) (node (node (lf 14161240211) (lf 126455917625396) (lf 14161240211) (lf 14161240211)) (lf 3959857203) (lf 6241869907) (lf 9445872513900345131196)) (node (lf 1261025489527668744) (lf 139100906021021) (lf 123710025195735) (lf 3178789)) (node (lf 35736342732817) (lf 13893165191) (lf 8121098343) (lf 3391835))) (node (node (node (lf 9731907717) (lf 123155503644696) (lf 9731907717) (lf 9731907717)) (lf 11879686285) (lf 16175079633) (lf 2056419)) (node (node (lf 46732801187861) (lf 126456722931776) (lf 46732801187861) (lf 46732801187861)) (lf 103915996881045) (lf 68725718605909) (lf 141303956250849)) (node (lf 120409073901723) (lf 4362592315) (lf 1585320401457250336) (lf 3227955)) (node (lf 123705863954577) (lf 13289160840) (lf 13429734148748914294828) (lf 3539297)))) (node (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (lf 125906229469349) (lf 15906480325) (lf 13503521126143398363182)) (node (node (lf 113810124972175) (lf 98966650126366) (lf 113810124972175) (lf 113810124972175)) (lf 16040583343) (lf 1531274456545771588) (lf 136356019618006)) (node (node (lf 7822230218758660702340) (lf 136354475212896) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 4228341811) (lf 123709890928845) (lf 3514795)) (node (lf 8117414157133615890572) (lf 12953575601) (lf 55531981545509) (lf 3547567))) (node (node (node (lf 7231862348606289805445) (lf 3359103) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 26940786647049) (lf 14027448519) (lf 141303419363565)) (node (node (lf 1543675923) (lf 123156577386536) (lf 1543675923) (lf 1543675923)) (lf 132504104607919) (lf 1540282755446259734) (lf 68726792364093)) (node (lf 118208171532423) (lf 68723839311901) (lf 6510338135) (lf 3408153)) (node (lf 18144022470673) (lf 15369543813) (lf 13208364209366475784230) (lf 3178833))) (node (node (node (lf 7305658333200028598407) (lf 126453501706256) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12483674284) (lf 62128917192721) (lf 811059)) (node (node (lf 29138736029715) (lf 1736788) (lf 29138736029715) (lf 29138736029715)) (lf 12148170899) (lf 16846135515) (lf 9445872510601273245884)) (node (lf 10805780629) (lf 139101174472861) (lf 123710025097375) (lf 3309863)) (node (lf 53328528744465) (lf 127008023109831) (lf 7584129065) (lf 3293533))) (node (node (node (lf 11342585993) (lf 136349643374616) (lf 11342585993) (lf 11342585993)) (lf 15906218149) (lf 8855446076609906966672) (lf 1859763)) (node (node (lf 99516071190675) (lf 117661971955796) (lf 99516071190675) (lf 99516071190675)) (lf 16711688373) (lf 53332555767837) (lf 1157563659344281792)) (node (lf 981886983952621714) (lf 4228341791) (lf 141302345474257) (lf 3391797)) (node (lf 123705863938193) (lf 745551) (lf 132507057823917) (lf 3178857)))) (node (node (node (node (lf 2483200005) (lf 3449251) (lf 2483200005) (lf 2483200005)) (lf 810742502202318980) (lf 15906480269) (lf 131407143362735)) (node (node (lf 82208726765350394861289480) (lf 117658348077086) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 35737416622097) (lf 1531274456545656852) (lf 140754200477940)) (node (node (lf 47830433718291) (lf 136354743648356) (lf 47830433718291) (lf 47830433718291)) (lf 16845856923) (lf 123709890863261) (lf 3211529)) (node (lf 86441664369572614550798358) (lf 17248559281) (lf 13134568224772871192612) (lf 3293509))) (node (node (node (lf 1543626759) (lf 3506559) (lf 1543626759) (lf 1543626759)) (lf 11879653543) (lf 14966972615) (lf 141303419347121)) (node (node (lf 5570224147) (lf 136350717116456) (lf 5570224147) (lf 5570224147)) (lf 132504104607917) (lf 1108007568553951430) (lf 1711436585126035516)) (node (lf 963857191877664902) (lf 68723570745373) (lf 6510338079) (lf 3293467)) (node (lf 35736342749209) (lf 1026937276964839556) (lf 1108016365720846502) (lf 3490133))) (node (node (node (lf 13745036271621) (lf 85772107743256) (lf 13745036271621) (lf 13745036271621)) (lf 7315267629) (lf 14027448465) (lf 2056437)) (node (node (lf 15944596496389) (lf 1884262) (lf 15944596496389) (lf 15944596496389)) (lf 1387141674136125476) (lf 14967070875) (lf 210014103650366)) (node (lf 50029859676187) (lf 139100905906333) (lf 1008928926708908190) (lf 3195179)) (node (lf 88521357631641) (lf 1035945575865442438) (lf 1941613) (lf 3318163))) (node (node (node (lf 42333143965709) (lf 98966515908636) (lf 42333143965709) (lf 42333143965709)) (lf 1433647) (lf 5704933395) (lf 16712114405)) (node (node (lf 117110136283283) (lf 131955623329876) (lf 117110136283283) (lf 117110136283283)) (lf 12953395353) (lf 68725718556749) (lf 3162371)) (node (lf 85837127663781805736230924) (lf 106115691307167) (lf 1153045214564941984) (lf 3178813)) (node (lf 123708011454609) (lf 1794255) (lf 139104127590605) (lf 3178861))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (lf 29139809902597) (lf 6241755205) (lf 1135037413527748780)) (node (node (lf 95118293049477) (lf 123155772080156) (lf 95118293049477) (lf 95118293049477)) (lf 7449600047) (lf 14295916691) (lf 16980549813)) (node (node (lf 117110136316053) (lf 126458199326806) (lf 117110136316053) (lf 117110136316053)) (lf 136352328220840) (lf 105181121517887267174711324) (lf 3260675)) (node (lf 121506572181645) (lf 35738356260913) (lf 194620404039779) (lf 3350935))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (lf 96218610196615) (lf 6375989319) (lf 7584211053)) (node (node (lf 97317584773257) (lf 136350046027806) (lf 97317584773257) (lf 97317584773257)) (lf 35737416572945) (lf 1098995421161226388) (lf 1007707)) (node (node (lf 10256777031044682629126) (lf 136355548954736) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 68723839311931) (lf 139103053652125) (lf 3277077)) (node (lf 8191075032088930599054) (lf 46734412128261) (lf 1099004218327990436) (lf 3162443))) (node (node (node (lf 11208302727) (lf 92368640737296) (lf 11208302727) (lf 11208302727)) (lf 11879653513) (lf 16040714383) (lf 9445818464107209818288)) (node (node (lf 10403111059) (lf 117659824472116) (lf 10403111059) (lf 10403111059)) (lf 132504104607889) (lf 9076798001593970114710) (lf 141304224522429)) (node (lf 1261025489527685140) (lf 139101174472891) (lf 6376054815) (lf 3359007)) (node (lf 18143888220177) (lf 1468229558850871302) (lf 7584145509) (lf 3490135))) (node (node (node (lf 92919001325703) (lf 105563317338136) (lf 92919001325703) (lf 92919001325703)) (lf 90673421238059478307602444) (lf 14027432081) (lf 2023651)) (node (node (lf 46732801155093) (lf 117660629778496) (lf 46732801155093) (lf 46732801155093)) (lf 12685058213) (lf 53332555817045) (lf 141304224686305)) (node (lf 120407194837147) (lf 9298023808193998979228) (lf 1585320401457348688) (lf 3440941)) (node (lf 106113677910169) (lf 13960265924) (lf 68727060930605) (lf 3473761)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (lf 55528894275589) (lf 14832771277) (lf 7584210991)) (node (node (lf 87420906365063) (lf 136349911810076) (lf 87420906365063) (lf 87420906365063)) (lf 11745419407) (lf 981902380739747986) (lf 16712130791)) (node (node (lf 117110136283269) (lf 125359358771296) (lf 117110136283269) (lf 117110136283269)) (lf 1531963) (lf 139103053766869) (lf 3350935)) (node (lf 8117414157133615939732) (lf 1441187619047702560) (lf 7315693667) (lf 3473729))) (node (node (node (lf 11074183301) (lf 3441021) (lf 11074183301) (lf 11074183301)) (lf 95668787273862) (lf 6375989263) (lf 62129856716849)) (node (node (lf 7674638256168252850316) (lf 105564391079976) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751783081) (lf 1540282755446358086) (lf 16846119099)) (node (lf 118208171548823) (lf 68723839311925) (lf 6510338139) (lf 3293463)) (node (lf 8191210140077751713934) (lf 15369609413) (lf 6913024071) (lf 3293515))) (node (node (node (lf 11208417415) (lf 116557896908816) (lf 11208417415) (lf 11208417415)) (lf 1433773) (lf 53331750412305) (lf 1007699)) (node (node (lf 7748434236364146507923) (lf 131953475846196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3557187603) (lf 6376087635) (lf 9445872513900345000124)) (node (lf 10268893333) (lf 139101174472885) (lf 123710025195679) (lf 3195173)) (node (lf 53328528777233) (lf 15503909063) (lf 7584145449) (lf 3178845))) (node (node (node (lf 10268778629) (lf 125354526933016) (lf 10268778629) (lf 10268778629)) (lf 15906250925) (lf 15101206673) (lf 2056403)) (node (node (lf 46732801122309) (lf 131954281152576) (lf 46732801122309) (lf 46732801122309)) (lf 9002857884217955877012) (lf 68725718605853) (lf 141303956250817)) (node (lf 837756402579759250) (lf 35738356146207) (lf 1585320401323032608) (lf 3277107)) (node (lf 123708011454623) (lf 13960265864) (lf 13429788191944442740780) (lf 3228003)))) (node (node (node (node (lf 2483101701) (lf 3375481) (lf 2483101701) (lf 2483101701)) (lf 125905424130181) (lf 13758931085) (lf 132507192058063)) (node (node (lf 96217938911367) (lf 1294366) (lf 96217938911367) (lf 96217938911367)) (lf 16040452239) (lf 1531274456545771540) (lf 2039929)) (node (node (lf 7822230220957885309060) (lf 138553498501216) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12685107355) (lf 139103322218709) (lf 3547567)) (node (lf 34636831121435) (lf 17248559295) (lf 7315693637) (lf 3178821))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (lf 2751766537) (lf 14966989007) (lf 132507192107185)) (node (node (lf 3422724115) (lf 125355600674856) (lf 3422724115) (lf 3422724115)) (lf 132503030849681) (lf 122609976631495) (lf 1711436586065690716)) (node (lf 711652314142883974) (lf 33538661785629) (lf 53332690001951) (lf 3424537)) (node (lf 35736342749213) (lf 125908377247941) (lf 127008828350631) (lf 3375445))) (node (node (node (lf 1122313) (lf 131951059927056) (lf 1122313) (lf 1122313)) (lf 1417261) (lf 12396716465226540220432) (lf 679987)) (node (node (lf 46730922074131) (lf 1753174) (lf 46730922074131) (lf 46730922074131)) (lf 12550824083) (lf 14832853147) (lf 210014909087838)) (node (lf 10268876937) (lf 103915996946589) (lf 122610245099679) (lf 3506473)) (node (lf 53330676293657) (lf 118211393151111) (lf 8120999977) (lf 3342685))) (node (node (node (lf 11342651529) (lf 138548666662936) (lf 11342651529) (lf 11342651529)) (lf 15906349229) (lf 1728595) (lf 1728691)) (node (node (lf 117108257235091) (lf 123159530176596) (lf 117108257235091) (lf 117108257235091)) (lf 12148088985) (lf 68725987057741) (lf 1157563659344150720)) (node (lf 1286173) (lf 4228243487) (lf 141302345474209) (lf 3424565)) (node (lf 123708011454621) (lf 181425459019852) (lf 139104396091597) (lf 3211625)))) (node (node (node (node (lf 4630683653) (lf 3473785) (lf 4630683653) (lf 4630683653)) (lf 1026915284316102788) (lf 1695823) (lf 131957436235982)) (node (node (lf 82209907429028706310520840) (lf 123155906297886) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 62126769446959) (lf 121510330671253) (lf 2056315)) (node (node (lf 17044108140551) (lf 138553766936676) (lf 17044108140551) (lf 17044108140551)) (lf 9224227824150620029082) (lf 139103322218653) (lf 3293449)) (node (lf 86441664369572614550798350) (lf 17248559265) (lf 130307497435301) (lf 3342661))) (node (node (node (lf 2617434119) (lf 3539327) (lf 2617434119) (lf 2617434119)) (lf 11342766217) (lf 16040714439) (lf 132507057660081)) (node (node (lf 10134659219) (lf 138549740404776) (lf 10134659219) (lf 10134659219)) (lf 132503030833297) (lf 999917328870719638) (lf 141304224768237)) (node (lf 1253401) (lf 95507501207548606221221916) (lf 6376087639) (lf 3326235)) (node (lf 53328528793625) (lf 1630279) (lf 1071983720075411622) (lf 3539285))) (node (node (node (lf 22541666164741) (lf 86871619387416) (lf 22541666164741) (lf 22541666164741)) (lf 4094009381) (lf 132506252353743) (lf 2007267)) (node (node (lf 29139004497941) (lf 1966192) (lf 29139004497941) (lf 29139004497941)) (lf 1387141674136125460) (lf 14698569883) (lf 1720442135247568958)) (node (lf 10404224882845128286226) (lf 7084401006900703232156) (lf 1008928926440472734) (lf 3244331)) (node (lf 88521357631633) (lf 14027382981) (lf 68727060930661) (lf 3342687))) (node (node (node (lf 24740957888517) (lf 1277980) (lf 24740957888517) (lf 24740957888517)) (lf 4228259887) (lf 6107619411) (lf 16712114389)) (node (node (lf 86321931657349) (lf 136353669906516) (lf 86321931657349) (lf 86321931657349)) (lf 16711688361) (lf 51132995575837) (lf 3187075)) (node (lf 88521223397525) (lf 105565935583406) (lf 9445746397716005126304) (lf 3277117)) (node (lf 7084274890716363292816) (lf 14631420108) (lf 139104127590573) (lf 3309933))))) (node (node (node (node (node (lf 141838207991812) (lf 3309935) (lf 141838207991812) (lf 141838207991812)) (lf 55528894308389) (lf 7315497029) (lf 1957999)) (node (node (lf 918828892453707908) (lf 125354795368476) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702695) (lf 14698602707) (lf 16443547861)) (node (node (lf 99516339626117) (lf 131955757547606) (lf 99516339626117) (lf 99516339626117)) (lf 136352328220824) (lf 123709890978005) (lf 3293443)) (node (lf 121508719730829) (lf 35738356260897) (lf 15504023779) (lf 3375425))) (node (node (node (lf 10000375941) (lf 3375485) (lf 10000375941) (lf 10000375941)) (lf 127005338443943) (lf 7449731143) (lf 62129856946257)) (node (node (lf 6493974569610265067656) (lf 138549069316126) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62126769446953) (lf 9003002017000365523092) (lf 1007675)) (node (node (lf 87421443301523) (lf 138554572243056) (lf 87421443301523) (lf 87421443301523)) (lf 68723570860085) (lf 9298167940976811278492) (lf 3211543)) (node (lf 8191210140627843104918) (lf 55531042021381) (lf 9003074083391570215076) (lf 3195211))) (node (node (node (lf 13355786375) (lf 98965710602256) (lf 13355786375) (lf 13355786375)) (lf 792726454291169416) (lf 8781650092566125265038) (lf 1153054011731607728)) (node (node (lf 12013723795) (lf 123157382692916) (lf 12013723795) (lf 12013723795)) (lf 7084346957107568115856) (lf 1794139) (lf 139104127525053)) (node (lf 1261021641035644936) (lf 103916399665309) (lf 6375989279) (lf 3522847)) (node (lf 35736342732825) (lf 14430101703) (lf 8121016421) (lf 3539287))) (node (node (node (lf 10268778631) (lf 116558433779736) (lf 10268778631) (lf 10268778631)) (lf 11879686309) (lf 132506252353741) (lf 2023635)) (node (node (lf 29139004465157) (lf 123158187999296) (lf 29139004465157) (lf 29139004465157)) (lf 12685058197) (lf 68725987057755) (lf 141304224686273)) (node (lf 120407060603027) (lf 1564735) (lf 1585320401457348640) (lf 3178801)) (node (lf 123705863954585) (lf 114362498449544) (lf 68726792429645) (lf 3490145)))) (node (node (node (node (lf 9798992004) (lf 3391859) (lf 9798992004) (lf 9798992004)) (lf 10773348923201055662084) (lf 15906513101) (lf 7449927759)) (node (node (lf 113809185431687) (lf 138548935098396) (lf 113809185431687) (lf 113809185431687)) (lf 16040452263) (lf 1744981) (lf 16712130775)) (node (node (lf 6641530511650192507012) (lf 126458870415456) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4228358203) (lf 121510733455517) (lf 3416479)) (node (lf 8117414157133615939724) (lf 1441187619047604256) (lf 6778806341) (lf 3506497))) (node (node (node (lf 13221666949) (lf 3506557) (lf 13221666949) (lf 13221666949)) (lf 126455515512999) (lf 7449731087) (lf 7583965233)) (node (node (lf 7674638256168252850312) (lf 116559507521576) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318524493969) (lf 1540282755446358038) (lf 138555311210682)) (node (lf 118207768879239) (lf 35738221912093) (lf 53332690034719) (lf 3326231)) (node (lf 1318945) (lf 15369674949) (lf 7449927751) (lf 3342667))) (node (node (node (lf 13355901063) (lf 117657408552976) (lf 13355901063) (lf 13355901063)) (lf 1532077) (lf 62128917192781) (lf 1007667)) (node (node (lf 1220629) (lf 138550545711156) (lf 1220629) (lf 1220629)) (lf 1378133375302656018) (lf 104576584825608357357961242) (lf 9445872513899808129212)) (node (lf 10805780631) (lf 106115557073053) (lf 123710025162959) (lf 3227941)) (node (lf 53330676293661) (lf 14430036103) (lf 8121016361) (lf 3244381))) (node (node (node (lf 11342520453) (lf 126454038577176) (lf 11342520453) (lf 11342520453)) (lf 12684992677) (lf 16174948497) (lf 2056371)) (node (node (lf 83418980840616371454885892) (lf 136352327729216) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12953493673) (lf 53332555767885) (lf 141303956119745)) (node (lf 981886983952629915) (lf 4362592303) (lf 141302345490653) (lf 3309875)) (node (lf 88521223381137) (lf 13960249480) (lf 139104396091621) (lf 3391845)))) (node (node (node (node (lf 4630585349) (lf 3408249) (lf 4630585349) (lf 4630585349)) (lf 125906229502117) (lf 15906611405) (lf 132507192058031)) (node (node (lf 927837191354310790) (lf 105563719991326) (lf 927837191354310790) (lf 927837191354310790)) (lf 1450033) (lf 1531270608053633044) (lf 3080313)) (node (node (lf 1237015) (lf 126459138850916) (lf 1237015) (lf 1237015)) (lf 12819325083) (lf 123709890928797) (lf 3383707)) (node (lf 34636831121431) (lf 12953559217) (lf 6778560549) (lf 3195205))) (node (node (node (lf 1543577607) (lf 3408255) (lf 1543577607) (lf 1543577607)) (lf 10920688686960707141640) (lf 16040730831) (lf 141303419363537)) (node (node (lf 1812127763) (lf 126455112319016) (lf 1812127763) (lf 1812127763)) (lf 97318390276241) (lf 122609976533143) (lf 1711436586065690684)) (node (lf 963857191877664914) (lf 68723570810925) (lf 6510338127) (lf 3490073)) (node (lf 53328528793629) (lf 125907840311429) (lf 131407143297191) (lf 3391829))) (node (node (node (lf 13745036271623) (lf 136349106503696) (lf 13745036271623) (lf 13745036271623)) (lf 3288703013) (lf 15101206735) (lf 1666398938913718322)) (node (node (lf 29139004465171) (lf 1835104) (lf 29139004465171) (lf 29139004465171)) (lf 102266662445202) (lf 14967070931) (lf 210014909087806)) (node (lf 720660063086346376) (lf 139100905971885) (lf 122609976598687) (lf 3522857)) (node (lf 53330676293649) (lf 127007486173319) (lf 8121098281) (lf 3211615))) (node (node (node (lf 6198790635083801870468) (lf 86871887822876) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15906218125) (lf 5839167571) (lf 9224480056518695862450)) (node (node (lf 99516339626131) (lf 125358553464916) (lf 99516339626131) (lf 99516339626131)) (lf 16711590057) (lf 53332555702301) (lf 1157563658807279808)) (node (lf 51129237069845) (lf 11732417495893935505438) (lf 1153045214564942032) (lf 3506485)) (node (lf 123705863905425) (lf 1695949) (lf 139104396091565) (lf 3228009)))) (node (node (node (node (lf 4630814725) (lf 3506553) (lf 4630814725) (lf 4630814725)) (lf 1026919682631049348) (lf 5436465223) (lf 131957436039342)) (node (node (lf 82209907429036952849072140) (lf 125354929586206) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 35737416605737) (lf 1098999269653364932) (lf 1024123)) (node (node (lf 47830836387863) (lf 131956831289446) (lf 47830836387863) (lf 47830836387863)) (lf 1548349) (lf 139103053717709) (lf 3326223)) (node (lf 86441664369572614550765582) (lf 9445602264933595480224) (lf 1099008066820260036) (lf 3227975))) (node (node (node (lf 4764917767) (lf 83572547584016) (lf 4764917767) (lf 4764917767)) (lf 11879653541) (lf 13893165199) (lf 1153054011731837136)) (node (node (lf 10403094675) (lf 1474612) (lf 10403094675) (lf 10403094675)) (lf 106114751733905) (lf 1108007568553951382) (lf 141304224768221)) (node (lf 18143619768341) (lf 95509714830349899919622172) (lf 52232909938719) (lf 3440925)) (node (lf 35736342749201) (lf 56630687948871) (lf 1108012517094375590) (lf 3359063))) (node (node (node (lf 22541666230281) (lf 92369177608216) (lf 22541666230281) (lf 22541666230281)) (lf 7315234853) (lf 132505178595473) (lf 2007251)) (node (node (lf 46731190542357) (lf 2031736) (lf 46731190542357) (lf 46731190542357)) (lf 1387137825643986964) (lf 16846119067) (lf 141304224751857)) (node (lf 10404369013426366930962) (lf 9298023808194401697964) (lf 1004422578034032798) (lf 3260715)) (node (lf 106113677910173) (lf 13356277897) (lf 62129722662989) (lf 3375457))) (node (node (node (lf 86321394720901) (lf 105563585773596) (lf 86321394720901) (lf 86321394720901)) (lf 3288719375) (lf 5839151123) (lf 16712114357)) (node (node (lf 99516339658901) (lf 138552693194836) (lf 99516339658901) (lf 99516339658901)) (lf 16711688345) (lf 68725718556701) (lf 3195139)) (node (lf 103914654638235) (lf 105565935583390) (lf 1153045214564843680) (lf 3211583)) (node (lf 8265006124671624773776) (lf 5436448837) (lf 130307497500845) (lf 3162479))))) (node (node (node (node (node (lf 1106053) (lf 3342703) (lf 1106053) (lf 1106053)) (lf 29140078338053) (lf 7315628109) (lf 7584211047)) (node (node (lf 43432789811215) (lf 126454307012636) (lf 43432789811215) (lf 43432789811215)) (lf 16040468655) (lf 14430134419) (lf 16443547829)) (node (node (lf 117108525670533) (lf 136353804124246) (lf 117108525670533) (lf 117108525670533)) (lf 136351522816152) (lf 139103322218715) (lf 3318163)) (node (lf 6936696433977169445004) (lf 11806208975238779502624) (lf 15436906723) (lf 3408193))) (node (node (node (lf 11074117765) (lf 3391869) (lf 11074117765) (lf 11074117765)) (lf 127004935774343) (lf 5302181903) (lf 62129856946225)) (node (node (lf 7674566190327676371080) (lf 98967321215016) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62126769446929) (lf 1098999269653250196) (lf 16980599003)) (node (node (lf 118207768879251) (lf 138555109113976) (lf 118207768879251) (lf 118207768879251)) (lf 35738221977645) (lf 1826911) (lf 3227927)) (node (lf 8191210140627843104910) (lf 1459221259950268420) (lf 1099008066820014244) (lf 3244363))) (node (node (node (lf 11208351879) (lf 1179664) (lf 11208351879) (lf 11208351879)) (lf 385069) (lf 1712209) (lf 1153054011597390000)) (node (node (lf 12013756563) (lf 125356405981236) (lf 12013756563) (lf 12013756563)) (lf 1466419) (lf 6376104027) (lf 9445872513900345131228)) (node (lf 1261025489527685128) (lf 139100906021045) (lf 105784551419033653416149022) (lf 3244321)) (node (lf 53328528777241) (lf 15503843527) (lf 6913040425) (lf 3359067))) (node (node (node (lf 11342520455) (lf 117657945423896) (lf 11342520455) (lf 11342520455)) (lf 12685025453) (lf 132505178579089) (lf 2023603)) (node (node (lf 46731190509573) (lf 125357211287616) (lf 46731190509573) (lf 46731190509573)) (lf 12148056213) (lf 53332555816989) (lf 141304224555201)) (node (lf 120407194820755) (lf 35738356244511) (lf 12986944728738600452128) (lf 3211569)) (node (lf 106113677910161) (lf 114362498449544) (lf 68726792429613) (lf 3514795)))) (node (node (node (node (lf 1089541) (lf 3506547) (lf 1089541) (lf 1089541)) (lf 125905692598437) (lf 14832738501) (lf 7449927727)) (node (node (lf 96217938927759) (lf 92369580261406) (lf 96217938927759) (lf 96217938927759)) (lf 12819226767) (lf 51132995510293) (lf 16577781975)) (node (node (lf 7822230220957885309074) (lf 131956428636256) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 4094124083) (lf 139103053766813) (lf 3449251)) (node (lf 8117414155484147122316) (lf 1441187618913386528) (lf 6778806309) (lf 3522881))) (node (node (node (lf 13221798021) (lf 3539325) (lf 13221798021) (lf 13221798021)) (lf 1384489) (lf 100949364644900102929432590) (lf 13577312605488510795824)) (node (node (lf 7674638256168252833928) (lf 117659019165736) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030849705) (lf 1540278906820018198) (lf 2072701)) (node (lf 118208171532435) (lf 68723839311917) (lf 53332690001999) (lf 3375385)) (node (lf 18144022470681) (lf 14295801989) (lf 61029808365639) (lf 3359055))) (node (node (node (lf 13356032135) (lf 123154966773776) (lf 13356032135) (lf 13356032135)) (lf 1532079) (lf 53331750395921) (lf 811091)) (node (node (lf 15944596496403) (lf 1572928) (lf 15944596496403) (lf 15944596496403)) (lf 12550840499) (lf 14967087323) (lf 9335178535360133824700)) (node (lf 10268893321) (lf 139101174472877) (lf 123710025162911) (lf 3309861)) (node (lf 35736342700049) (lf 15503777927) (lf 8121098341) (lf 3277149))) (node (node (node (lf 10268844169) (lf 131951596797976) (lf 10268844169) (lf 10268844169)) (lf 11611185293) (lf 132506252353681) (lf 1859795)) (node (node (lf 86321931657363) (lf 138551351017536) (lf 86321931657363) (lf 86321931657363)) (lf 12953493657) (lf 68725987057749) (lf 141303419248833)) (node (lf 981886983818403986) (lf 4362592287) (lf 123710025212065) (lf 3375413)) (node (lf 123705863938201) (lf 745549) (lf 132507057823949) (lf 3408231)))) (node (node (node (node (lf 2483134469) (lf 3424633) (lf 2483134469) (lf 2483134469)) (lf 125906229436549) (lf 14832738445) (lf 132507191861423)) (node (node (lf 1187857) (lf 116558836432926) (lf 1187857) (lf 1187857)) (lf 35737416622121) (lf 12544200348022960848916) (lf 17249018101)) (node (node (lf 17044108140563) (lf 131956697071716) (lf 17044108140563) (lf 17044108140563)) (lf 12550824091) (lf 139103322218701) (lf 3178761)) (node (lf 52229017165847) (lf 12953559201) (lf 59930162274341) (lf 3227973))) (node (node (node (lf 4764803079) (lf 3441023) (lf 4764803079) (lf 4764803079)) (lf 11342766245) (lf 14027448463) (lf 141303419347153)) (node (node (lf 3422740499) (lf 131952670539816) (lf 3422740499) (lf 3422740499)) (lf 132503030833321) (lf 135804653068439) (lf 1711436586065559612)) (node (lf 963853893275631750) (lf 68723570810909) (lf 53332689936415) (lf 3522841)) (node (lf 18144022437905) (lf 125908377182341) (lf 1108016365720846534) (lf 3424597))) (node (node (node (lf 22541666164743) (lf 138548129792016) (lf 22541666164743) (lf 22541666164743)) (lf 4094042157) (lf 16174948559) (lf 2023669)) (node (node (lf 46732801122323) (lf 1867876) (lf 46732801122323) (lf 46732801122323)) (lf 1482805) (lf 16846151899) (lf 210014908956734)) (node (lf 32437673631771) (lf 139100905971869) (lf 1008928926708973774) (lf 3162411)) (node (lf 87046201075363972919820304) (lf 127008023044231) (lf 1621357445350457384) (lf 3293535))) (node (node (node (lf 24740957921293) (lf 92369446043676) (lf 24740957921293) (lf 24740957921293)) (lf 8707709976289488437388) (lf 6107603027) (lf 16980582645)) (node (node (lf 117108525670547) (lf 126458065109076) (lf 117108525670547) (lf 117108525670547)) (lf 16711590041) (lf 68725987057693) (lf 1157561459784024256)) (node (lf 85837127663781805736280084) (lf 106115691405471) (lf 1013431976714698912) (lf 3522869)) (node (lf 123708011454617) (lf 1794253) (lf 132507057627309) (lf 3342697)))) (node (node (node (node (lf 10000343173) (lf 3539321) (lf 10000343173) (lf 10000343173)) (lf 1368103) (lf 6376005711) (lf 131407076245678)) (node (node (lf 82209907429036952849072136) (lf 126454441230366) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 35737416605713) (lf 990909030104334484) (lf 8389615707)) (node (node (lf 47830433718279) (lf 136354877866086) (lf 47830433718279) (lf 47830433718279)) (lf 35738222026805) (lf 121510330736797) (lf 3457297)) (node (lf 88521357615255) (lf 1613893) (lf 1099008066820260004) (lf 3293511))) (node (node (node (lf 9597689991) (lf 85771570872336) (lf 9597689991) (lf 9597689991)) (lf 97318121808009) (lf 16040845519) (lf 1153054011731837104)) (node (node (lf 12013707411) (lf 105565196386356) (lf 12013707411) (lf 12013707411)) (lf 132504104607913) (lf 1108003719927611542) (lf 141304224653533)) (node (lf 13745439023113) (lf 95509714816837451367415836) (lf 6376087583) (lf 3490077)) (node (lf 53328528793617) (lf 47834057990151) (lf 1108016365720617126) (lf 3408215))) (node (node (node (lf 9740061023700435124228) (lf 98966247473176) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 4094009357) (lf 15101206733) (lf 2007219)) (node (node (lf 29138736029701) (lf 2064508) (lf 29138736029701) (lf 29138736029701)) (lf 1387141674136010772) (lf 9224371956933029675162) (lf 141304224751841)) (node (lf 87421711769747) (lf 9298023808194401697948) (lf 1843297) (lf 3309867)) (node (lf 123705863954589) (lf 14027382921) (lf 62129722662957) (lf 3408225))) (node (node (node (lf 95118293082253) (lf 116558702215196) (lf 95118293082253) (lf 95118293082253)) (lf 7449485359) (lf 14430150867) (lf 16980549861)) (node (node (lf 117108525703317) (lf 123159664394326) (lf 117108525703317) (lf 117108525703317)) (lf 16711491737) (lf 105180088500219139439820828) (lf 3227907)) (node (lf 103914654638229) (lf 105565935485086) (lf 1153045214430625952) (lf 3309887)) (node (lf 1351717) (lf 6241787981) (lf 1080994217999302828) (lf 3211631))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24a61de852f0955 0x24ae46c85c911b5 0x24b639988190fc1 0x12b2497c69d0dad) (w 0x192c248493188ea 0x192c36b49338d66 0x194035800c926b 0x1fb641487ec926f)) (q (w 0x1cbc38a87bd0961 0x1b4432c86cc9273 0x1b4629984b08d9b 0x1ef249dc0e305b5) (w 0x20a4413493d9066 0x1acc4a0c7df127f 0x179427985651287 0x168432d85a6928b))) (q (q (w 0x199c33885b88b43 0x251e30386d48b4f 0xfec042808d0151 0x5ec05e816a811b) (w 0x252649e872e82f7 0x194c256494b895a 0x253e07b800c929b 0x254624e84a1005a)) (q (w 0x127e253865d093d 0x1b1c253c66b0941 0x11d424949538d02 0x255e419883092ab) (w 0x1adc36b8959904a 0x324adc69d0a86 0x1f44aec1250252 0x12ec33284c092bf)))) (q (q (q (w 0x13062a683c50977 0x42c4b0c3af0945 0x259606d82da92c7 0x1b424b3c6530652) (w 0xbfc45546d1823a 0x20c436c496991da 0x17b4463496b8e2a 0x1b1a4b6c8cb119a)) (q (w 0xbbc455496f8cc2 0xde4128497185e6 0x20cc409437786ee 0x1e124b9c6951062) (w 0x1eca4bac38712d6 0x1e1a4bbc7bd1066 0xbf44b449799052 0x25f641187a492f7))) (q (q (w 0x25a44bd82f91171 0x25a623485749173 0x20c44bdc8330fb9 0x1a624c0c56912ff) (w 0x19ec34c49838cee 0x1c5441886d6930b 0x20643b949878f0a 0x262e3ef85669313)) (q (w 0x1ed24c6c3cd00a1 0x26463ef898f9052 0x264e1d685ed0b39 0x265638788170d29) (w 0x233c4cbc2f91151 0x1ef24cdc8611333 0x2676255897b92f6 0x1f924b5c96b0fb9))))) (q (q (q (q (w 0x267e3c687e58fce 0x25e43b849a18ad2 0x26961e584be9347 0x217443182fb10e1) (w 0x1a7436948b99172 0x26a640c87b6934f 0x1cf60bc84970e7a 0x1ee4388877505b9)) (q (w 0x26b632586d29357 0x20843bc49af8956 0x26c638888388ef3 0x1f7a3f0c9950fc1) (w 0xbb443149b39052 0x12724dac97110ba 0x1a7436a49b78752 0x26ee4d0838e9373))) (q (q (w 0x1e124dec3cd0975 0x205434a49bf9066 0x1ed44e1c70d1383 0x26564ca8788938b) (w 0x171448549c7871a 0x272e23483ea9393 0x20c438a87850719 0x273e3928120939b)) (q (w 0x1dc24e8c1d90341 0xea424f49c39386 0x2756234857e93a7 0x1b324ebc64d0da5) (w 0x1c1c39549d98bda 0x1cae388873e8e0f 0x1cfe33b868111f5 0x25c445f82f9114d)))) (q (q (q (w 0x1a0c34088c092e3 0x1d7c3ec87aa9183 0x324edc24907e6 0x10b44d749dd81f2) (w 0xf340064427884e 0x1a0c1a586ca885b 0x9243858760935f 0x1dc441488148ec3)) (q (w 0x278623f84a093bf 0x278e1ab86830d95 0x15a24f2c6a904a1 0x204439349e78a62) (w 0x27a630386d88e4f 0x27ae29086810941 0x27b6286851f07f5 0x27be45e82f31151))) (q (q (w 0x27c61f4840907d5 0x1dc2396c70b0e59 0xbfc46e49f39052 0x27de32e86ca93eb) (w 0x148c4fcc5f30d99 0x27f623a849493f7 0x27fe3dc87e70ee9 0x21aa500c3cd097d)) (q (w 0x20c2501c86f0b9e 0x273436c49bf937e 0x281e3f387b8940b 0x226a504c4ef10e5) (w 0x205a505c1ef03b2 0x2052506c7891032 0x11d434a8495131e 0x28462a489bc941f)))))) (q (q (q (q (q (w 0x1b5a509c54f0975 0x193436b4a158d46 0x286635384de942f 0x18fa50dc5170ae9) (w 0x143c1fd4a1d8bda 0x28863298494943f 0x278a3afc75f0491 0x10ec30f4a238a36)) (q (w 0x289e2e4886e944b 0xfea514c4110c79 0x10e4515c4cf081e 0x137a516c57d0afe) (w 0xfb20b2c48902ca 0xadc32344898752 0x26244154a2f8bea 0xcdc35b82db1463))) (q (q (w 0x2542519c0db09ee 0x2064415495193da 0x28de51886b6946b 0x42c4ee4a3985be) (w 0x28ee27b86b693bb 0xbaa51ec41507f5 0x102c1b083ed0042 0x341d4849f0a3a)) (q (w 0x19cc240848307f6 0xb44268867486c3 0xebc1d4800d07f6 0x27741b084a30942) (w 0xea4083849e86c3 0x120c1fd800d0a3e 0x274a339c9510902 0x12041fd8a3f8a3e)))) (q (q (q (w 0xfb4205849e9483 0x120c1fd89370752 0x190437a4a438902 0xf6c1fd850b0c06) (w 0x128c25083a9075a 0x3cc0064a439486 0x290c523c101148b 0x292603781549487)) (q (w 0x1c3c34e882b0d6d 0x1a7435b4a4b8ee6 0xa540d6838e949b 0x111c02983ec949f) (w 0x294e34e86b494a3 0x291c2518a2b0941 0x93c26b86ac9457 0x11fc51584bc94ab))) (q (q (w 0x296617b88bc94af 0x3bc0064a5b90c2 0x25e44134a5d81f6 0x155a530c38b14bf) (w 0x6a40d0843909b2 0x13c1e38a4294c7 0xeb42d14a438b6a 0x299e24083fa94cb)) (q (w 0x2902534c6ab0ce9 0x93c1b089510212 0x12aa1b0c22b0496 0x1c543de8a418a62) (w 0xbc417a836094d7 0x194c16d43618cf6 0x29be0d5885a94db 0x18441f9897d0ffd))))) (q (q (q (q (w 0x29ce40c87c094e3 0x29de2558a75906e 0x1d6c53cc8110dfd 0x9c43004a7b800a) (w 0x94253ec59d0b46 0x1e9a1a3c34706aa 0x29e61f9800514f2 0x1ada4a1c9430ac5)) (q (w 0x2a062b58a7f9282 0x1eca541c8110f4d 0x143c26f4a6b94d6 0x17e42ce4a8582c6) (w 0x2a262fc859e950f 0xd261a4835904a1 0x1b5a50fc523143d 0xc541bd4a8b92fe))) (q (q (w 0x1c2218ac1a90346 0xb4406547098e16 0x20e43f285628e17 0x2a3e49e8824951b) (w 0x19d2548c7e70f85 0xe144974a9389b6 0x209441b85650d6e 0x1f0438a870f0fba)) (q (w 0x1a7423a84ab0f7a 0x1a743594a9589de 0x2a663538674952f 0x2a6e27880e90925) (w 0x1dc254ec68b0d31 0x267c1c549b39366 0x26742b2499f8aca 0x2a7e33c8698933b)))) (q (q (q (w 0x236a4d9c9b305b5 0x1ada550c8d70bb6 0x268c1c54aa394c2 0x29fc2b249a385b6) (w 0x1914135863c94ff 0x2a9e152838c954b 0x2a9631e8aa50c05 0x8e614282390455)) (q (w 0xe3c554ca5f0d69 0x178c35a4aab8656 0x1cde3898736955b 0x23e2557c115028d) (w 0x11442b44ab18ba2 0x2ad61e588d29567 0x20aa55bc0dd10f1 0x1acc24c8ab99352))) (q (q (w 0x167c2d185d9073e 0x2af632584929577 0x1c4441587b90d6e 0x1c463b987750e1e) (w 0x1dce38086ff0009 0x194c38787b70925 0x1c4435b82db1056 0x1ee633c859c8f6f)) (q (w 0x29ae23a8a6b0925 0x2afe16e86530925 0x18fc322840d0c05 0x2b0e2c986b29583) (w 0x2262562c05d028d 0x29a2563c5310a72 0xbc10c4a69890a 0x38c19587b69593))))))) (q (q (q (q (q (q (w 0x2b363b088069597 0x2b3e22385d90c81 0x1aca568c1150285 0x33424c4ad3880a) (w 0x1d56389875495ab 0x1dda56bc22504a1 0x29ec12447138e26 0x29ee2ec86b28eef)) (q (w 0x2b660ff839f0b45 0x1934388c71105b5 0x2b2c19580e315b7 0x1d6e3ad82489597) (w 0x2b763598ab90925 0x2b7e249864b0d65 0x942570c7a707e5 0x21f4571c353068a))) (q (q (w 0x2b9e32586b695cb 0x1c343da88270922 0x2026405880895d3 0x1dc43da8a2105b9) (w 0x38c16e4aeb8e1a 0x2ade0718ab695db 0x167a063c0c705a9 0x71c43e4aef8bf6)) (q (w 0x263c3984af183a6 0x1bec37c800495e7 0x1c343da849295eb 0x2be649e876e95ef) (w 0x10843e189b10da5 0x2bb42b4864d1482 0xe9c1f982050a5e 0x1bec38087930f4e)))) (q (q (q (w 0x46400286f90dfe 0x50c24a805700b6 0x1dbc3d987dd0292 0x74c07184750e5e) (w 0x29023e1c4e309da 0x13c42b249b188ea 0x2bf62e8892495f7 0x2bfe27780e314d5)) (q (w 0x22fc54ac5311529 0x124c5798142917f 0xcec3bc87fc95e7 0xa0c21086250c22) (w 0x24bc3698261061a 0x20dc2b186b70d66 0x1c5438787dd104a 0x290406e87bd0f82))) (q (q (w 0x1a742988a6b152a 0x11d427785a90776 0x237c46983bb15fe 0x293219dc8610796) (w 0x1242387c70d104e 0x1b844674779873e 0x29ac46947fd8676 0xfca57fc0e30776)) (q (w 0x1e9c3e1805f0896 0x1bfc37d87010e2e 0x47c00a80050df2 0x52424a85690232) (w 0x1cbc3d987dd0286 0x14c452087bd0e2a 0x38c0e983bb08ea 0x1be657f84e309da))))) (q (q (q (q (w 0x1e2437dc8190e65 0x234a380c1430dff 0x14c55746f98df2 0x211c0ed80ad14c6) (w 0x1f742b4844708a2 0x224c3de87150e5e 0xeec2988a4111b6 0x2a9a399c1d30abe)) (q (w 0x1e1446d88a906de 0x74c36887bd0e2a 0xa2c14482850e66 0xeec43d82f50456) (w 0x1ff437c88bd009e 0x21841e5833b0dba 0x14c44ce46f988ea 0xeec23a86f909e2))) (q (q (w 0x234c43087fd03a6 0x25e43da46f98796 0x1cce1948a9b071e 0x224a3d3c4f110f5) (w 0x1be434c47b5823a 0xcee345833b0cee 0xa0c30883691599 0x2a7237cc6d30dae)) (q (w 0xcec46847c38cee 0x1ff62988ab48677 0x1a9c35e89b707f5 0x15a235eca670cea) (w 0x1e1c3ef838f0c56 0x259c36987710e1a 0x1ef44188a410c96 0x122435e49678652)))) (q (q (q (w 0xb6c2b482c7088e 0x259c38a876f0fba 0x22f446d832901b6 0x2bc41dd88cf10f6) (w 0xf2c1e3867311a6 0x19dc2d9804f0d16 0x8ec37087fd0dba 0x1f0c370833b0602)) (q (w 0xf1c1b0448990c2 0xd862d9804f0d16 0x168a244c33b0912 0xd8419d46bd876e) (w 0x1f0e06f814886c3 0x15a435a8295159d 0x1e143ee8825071e 0x19ec02786728ffb))) (q (q (w 0x25e60af818a92cf 0x21ec2ec83370d69 0xf1c1d686730f72 0x19ec2d9804f104a) (w 0x10f44a846738676 0x28cc43d81dd14c6 0x11cc329811506ca 0x2904258892f1126)) (q (w 0xeec3de88310da2 0x14c434e867b0abe 0xf1c4b3495191a6 0x2a8435a833710f6) (w 0x254438a88250ce6 0x13c2af86210dea 0x122446f869d0676 0x19d2339c3cb10c2)))))) (q (q (q (q (q (w 0x6ac0b086ad018e 0x259c1fc843d0872 0x4541b28a3310f6 0x24bc44984730ca6) (w 0x20c43688a410962 0xcac3fe87150f7a 0x236c37588cf03a6 0x1a7446985310ce6)) (q (w 0x1a2c1dd83cb11be 0x122443085b30b6a 0x122619d867b06c2 0x2aa339c1db108d) (w 0x193435b471580fe 0x1dc4413883185b6 0x1e1c1c5470d8e1a 0x12c44bd85688ee3))) (q (q (w 0x25461db849e904f 0x259e21c84d70aad 0x25ee1b78539125d 0x22f2457c531115d) (w 0x1a2c4c283610912 0x193416d433b8676 0x20b43ba883086c3 0x28ce52c833a8913)) (q (w 0x1672553c48b0ce9 0x17e45448aaf9592 0x2ac655888f49513 0x1282567c6dd0c89) (w 0x2acc4234aff8a42 0x21ec41981ed0fba 0x11d44d887330f7a 0x234c0d6853111a2)))) (q (q (q (w 0x257c0524733854a 0x224c4238a6300de 0x257e2af81c103aa 0xc7444981630315) (w 0x257c1c6838f06de 0x2a2450f8a5d07f6 0x174454d88d710f6 0x1ef441987850f66)) (q (w 0x2ad446884751362 0x22a446d82a50e66 0xf1c16b85b30776 0x8e41258a430dba) (w 0xa2c144855f05fa 0x1a6417f804f0456 0xcec51983cb0d16 0x1cce19d82fd119e))) (q (q (w 0x257e0b780c90ce9 0x2bf2399c73311bd 0x8ac45d824b1582 0x16d402782ff0472) (w 0x19dc33c891b0676 0x1cce39986970e66 0x1c4619b80e90e21 0x5ba52ec0bd0345)) (q (w 0x234c25e8485090e 0xa240d481ab03b2 0xbfc115824f0516 0x14c4449816f809e) (w 0x2a2619d868b0a4e 0x31c38889d110f5 0x12cc52a8675058e 0xa2c144889302de))))) (q (q (q (q (w 0x13c17f822b049e 0x234c27782d70d5e 0x12ce566861082df 0x189419284210506) (w 0x158c369892f04c2 0x1f7441b86b30d6e 0x1f044198819104a 0x13bc34e89b10f7a)) (q (w 0x16a4544816f0e23 0xcec2d983bb0d16 0x257a0b7c7330d2e 0x137454947bd8d5a) (w 0x31c0ec84dd8f7a 0xa2c14481ab0352 0xbfc1158893049e 0x23420d5c2d7009e))) (q (q (w 0x28ac46847bd94ae 0x13c3de855709aa 0x8aa3dec4390abe 0x1ef40d547c185fe) (w 0x1abc19d85b30d16 0x5be0b787330d2e 0x290a0d5c47f0979 0xbf411c822b0496)) (q (w 0xcec2af804f05fe 0x1ab455347bd8d2e 0x69c16a84dd02c6 0xa24449812b024a) (w 0x534115824f0516 0xa2616b86af05fe 0xc6618c83170ce9 0xa2226ec5310e21)))) (q (q (q (w 0x16cc027868b0f7a 0x5bc34b87330676 0xbfc127822a8513 0x1354092867505aa) (w 0x10e44b385570ab6 0x5bc144804f096a 0xcec2af85b30d16 0x1ff2092c69705ae)) (q (w 0xdbc0e086d712ae 0xbf437a88cf0656 0x14e434e86af0abe 0x494399833b0b6a) (w 0x178c19a86b4824b 0xa2653984aa82df 0x12d61f9897d0fa9 0xe3a2adc31306b9))) (q (q (w 0x49451945b38546 0xd7c1268362824b 0xcec02787c086bf 0x19e45608ab086c7) (w 0x22b44c286af0d32 0x137445f4711930a 0x16a417b82fd156a 0xa1411287110776)) (q (w 0xcec09283630496 0x496399868b0b6a 0xe3a19dc54f0aed 0x7141c743638e02) (w 0xdbc36b45b58662 0x13f43db47018a86 0x2ae435b4711866e 0x1ef606e887a8e67)))))))) (q (q (q (q (q (q (q (w 0x3743e0c4fd12a9 0x1ff62a188928fab 0x124a40cc1b7108d 0x1a74399c4fd0e66) (w 0x257e04780ac917f 0x276a4b3c6070da5 0x16f20abc15702b2 0x12e20acc68b0b0a)) (q (w 0x152425c497d8a9a 0x121c25f49d1890a 0x24c44bb84929457 0xd041a6825092ef) (w 0x1e5641187948683 0x276a519c43b0c39 0x15d2521c60d0c1e 0x117c2bf4a5789c2))) (q (q (w 0x15f2549c5171513 0x153c2be4aa788b6 0x2ad628c857e9563 0x2ae62a485090af1) (w 0x205a57ec5db0d69 0x28d635b8817946a 0xc6a580c93d1025 0x18142db4b0382c2)) (q (w 0x2c1e2f686c8960b 0x128a584c0450b79 0x1a2423f8b0b8206 0x2c3e2348644961b) (w 0x12588c4190109 0x1dc0ab47098e12 0x1de0d8817702f2 0x16140abc68f0b79)))) (q (q (q (w 0x17542e9891682ef 0x2c5604580ac9627 0x25d24adc36f12b5 0xf3c1f549758c0e) (w 0x25d61528974962f 0x12b23c7c7910f1d 0x1a742a1870114ea 0x2c6e04884449633)) (q (w 0x2c7606e8475117d 0x4d609c800b0269 0x167209cc5130941 0x94258fc5ef0756) (w 0x2c12590c34f0686 0x172c48f4b058776 0x2c962c285b69647 0xa224bbc47512ed))) (q (q (w 0x1d12144c8370a86 0xf3c4e547458f22 0x2ca634e8700964f 0x21ea595c36f138d) (w 0x1e5a596c8df0662 0x2a0e1d383f31506 0x2736594836f1399 0x169636386690b49)) (q (w 0x86a597c543125d 0x2612598c02704de 0xc5c0634b338d1a 0xc5e3428a64818f) (w 0x1af2532c67f15dd 0x1a2458546bd8d0a 0x169633f85a495df 0x109a388c0e90e21))))) (q (q (q (q (w 0x1c1400244278a82 0x1bf637e80048e0b 0x922002c7030009 0x1d6412447038eae) (w 0x9263ae82488eaf 0xb32131c76304c5 0x1dac16647598ed2 0xb363b682cc8ebb)) (q (w 0xfca3b1c7a307e5 0x1ea41f947698f4a 0x1db63d583f28ed7 0x10ba1f9c7ad07e5) (w 0x1f1c266442f8f5e 0x13363e484cc8f47 0x19522c1c7eb0b05 0x203c32a47a5901a))) (q (q (w 0x1d0e41987428cab 0x1e8a217c833085d 0x20a426647a39066 0x1e9641487a4899b) (w 0x1cd238fc80b0e3d 0x1e443a047358fce 0x1c863c887208e83 0x1d8a381c8210e05)) (q (w 0x208c3a547639042 0x1bf641186fc8e97 0x1da23abc8230ead 0x20443a647699046) (w 0x1e4640887968e9b 0x1fd23cbc8110f39 0x20443ac479d9022 0x160e40885828eb3)))) (q (q (q (w 0x922002c8030009 0x200c3b542499006 0x1c6e3ec871a8ed7 0x1e6239cc7d90e71) (w 0x1f643cf47998fb2 0x1ea63ec87d08f3f 0x1c123d5c7d90fad 0x1f643b647058fb2)) (q (w 0x1e063c187808edb 0x1cea38ec7830e39 0x1c046473b8f06 0x1e0e0328b26811b) (w 0x120c3d6c3af0019 0x1a0428984a1093e 0xca4195888c8f5f 0xb2c16487768f8f))) (q (q (w 0xb7c16d82030f93 0x1f5e1d683ec8fa3 0xec41f647d988d2 0x1c343c347e788d2) (w 0x3a419484fd071e 0x1aa415b835a8fd7 0x17b436686c70c8e 0x9cc36547f58cfe)) (q (w 0x104433588038bfe 0x254c34084a1093e 0x28341c5480b8a26 0xca4406c36f0d2a) (w 0x235c2e788da901f 0x23d42e788f89023 0x17142e7891c9043 0xcac19888789047)))))) (q (q (q (q (q (w 0x200e40186c69053 0x642419c45b0ae9 0x11dc53c49539662 0x288416d4a0d88f2) (w 0x2792585c9f3131e 0x279636686cb04d6 0x28523dbcadb0f6d 0x11341f94a158a56)) (q (w 0x19b43674adb8892 0x1fc04082eb0bfe 0x2cd634181911662 0x2a12296c52d0ac9) (w 0x2a163538553090a 0xb44243812f0195 0x1ca207ac0f502be 0x32394c123000a))) (q (q (w 0x25fc2b24b378116 0x2b460d68ad09673 0x138c59dc52b0ac9 0x2cfe271852c967b) (w 0x2d0606981170285 0x263c4ab89350925 0x2d0e2b287df0fba 0x1dea5a2c6a90d95)) (q (w 0xcfe19f82498492 0x2cea002c0050e45 0x76c43e472389ce 0x424250477b9092) (w 0x2d1e34185211677 0xf241f24b4988fe 0x2d3628e89b69697 0x15545a7c55307f5)))) (q (q (q (w 0x1f403480ae96a3 0x2c560308b1496a7 0x1b5a5aac44d0ad5 0x46c0a34b5786e2) (w 0x4c44de4b5980ae 0x2d6e34e8afc937b 0x12ea500c1311401 0x1a8435b4b5d8aaa)) (q (w 0x2d4c58a800c96bf 0x2d8649f8a96962b 0x2a5a4b1c68912c5 0x4c40064b638bb6) (w 0x9fc36a4b65825e 0x9fc36c4b6784f6 0x1d8c3d84b6984f6 0xf2c25c445388a6))) (q (q (w 0x1d643ad47b18d1e 0x95c35c47598622 0x2db61918b5e96d7 0x522002c00501d9) (w 0x2832076c05b01c2 0x2dbe24984990742 0x55a5b8c737103d 0x1b9446d41578796)) (q (w 0x2dd646f8b73919e 0x1f3c06980cf0a05 0x2dde570876b0ee6 0x19b6175866d0d95) (w 0x2de61b486a50dad 0x2782336c6830cd9 0xf2c2db4b7b8d12 0x15a421086d296fb))))) (q (q (q (q (w 0xda41c54b7f8a6a 0x2e0e017800c9703 0xe2a5bdcb7b11a1 0x124a1b3c32306ce) (w 0x15925c2c0d30172 0x2e1e40e87e50a72 0x26925b5c25916d5 0xdb41c64b8988fe)) (q (w 0x23440848b7a9717 0xb0c4234b7b90f6 0x14d436b4b8d91b6 0x2e461b5838c971f) (w 0x14925c9c6a50da9 0x24ca5cac4a3081e 0x17a25cbc3fd0802 0x1dda5ccc76d0ff6))) (q (q (w 0xd9c0768b591682 0xa7414b878f0e6e 0x2e5c20f89da9737 0x15ac2b28b3f16da) (w 0x2e6c3dd87e9105e 0x2e5e277829d052e 0x2d041b5832f0eed 0xe3c1b380ed16b2)) (q (w 0x1fa43c78737071a 0x235a1b5c4ef0aca 0x24b40a347778ba6 0x12fc29381150aca) (w 0xc8c5c04b598972 0x2c560ed8b149703 0x23725cdc31d1499 0x1e3c1c54b9d8eee)))) (q (q (q (w 0x2e864c3838a973f 0xe2a5d1c4770921 0x2625d2c6fb0f12 0x2d4425d40998072) (w 0x1a9c1fd4ba796ca 0x1ec623f87b09753 0x9425d5c6050da5 0x1aa42de85b7051a)) (q (w 0x1b3436585f50cd2 0x2ebe1e583ea975b 0x1b6e32686050db5 0x2ec622b846107f5) (w 0xdae29c8b9706d5 0x1b22530ca611499 0x2ce44974b978d52 0x2ece20f85649673))) (q (q (w 0x237a5dac6150b7d 0x2ede36e836b86d6 0x2a8a5dcc69d14fd 0xe2a551c4f70662) (w 0x14ac3b64aa99552 0x14ac5704bbb8a6a 0xd5c3364bbd8a6a 0x2f0634e8aa2977f)) (q (w 0x2f0e36e835713f5 0x15aa5e2c4ef0ac9 0x2f262768bc7889e 0x9425e5c4f70ac9) (w 0x237a5e6c2b90562 0x1a744a14bcf89de 0x2f461e283fa9287 0x190417582710c05))))))) (q (q (q (q (q (q (w 0x61a0c0c1810146 0x2aa0c3c2eb1662 0x61c57181850566 0x3416880c30302) (w 0x156421f844100c2 0x2f4425c84bf07d6 0x2dec084850d0a3e 0x11fc4b1848d10f6)) (q (w 0x19f4117855f08da 0x23420c0c8470d1a 0x1b740c088cf06d6 0x2dea0c0cb9d1126) (w 0x616246887b13da 0x11fc37a8b4710f5 0x174446d41878abe 0x6045a3c8d706d7))) (q (q (w 0x237c1b78bc08303 0x2f065a386dd119e 0x6065ce81811126 0x24725e9c47f12c5) (w 0x297c1c74bd58b8e 0xf142aa84b897af 0x13641d48bd097b3 0x32c25181ab097e)) (q (w 0x11fc16880f9025e 0x2f6e500800c89b3 0x136623f8bd309b2 0x2b8c5eec2cf05d5) (w 0xaec1598b8304a2 0x1a40828b5307da 0xfaa571c46d001a 0x2b8c1e68b8380c2)))) (q (q (q (w 0x11641f54ae388da 0x148c5efc3fb078a 0xd5c0348105166a 0x27c41dc83e8966b) (w 0xf345f1c06117c3 0x1bd45428b35001a 0x2b8e0ed80f515c6 0x3b40a4805716dd)) (q (w 0x20ac29a87371352 0x1a745268a7f105e 0x37427888df165a 0x1fa42b54be590f6) (w 0x2fa636e836a97cf 0x13644688ae317ca 0x157c46788d7108e 0x2e74346867d045e))) (q (q (w 0x1a41f541818302 0xa341154ae388da 0x9425f2c5bd0b6e 0xaec0178ae517ba) (w 0x29c05783ed011e 0x11b4034810500fa 0x23e424887d0ef6 0x21f43bd8a851669)) (q (w 0x11b41f5477b9092 0x17444754ae580c2 0xfac0208074966b 0x6141e28457097e) (w 0x1a34117813b030e 0x6165e08bd308fe 0x6144688bb7168d 0x25c5ce88cf1126))))) (q (q (q (q (w 0x10cc1f540978302 0xfac01183e2830b 0x2ede1dc83e2830f 0x1366346867d09b1) (w 0x16f4003804317c1 0x19bc2e388d917ca 0x2e74346822f16b2 0x2d6646884ef11ae)) (q (w 0xf2c5e0c5c711b1 0x2e7436e88df16b2 0x235c1b588d700ba 0x2e7404b84d90302) (w 0x6062e388f6812f 0x239c1b5c5c711d1 0x2d662e88bd489b3 0x2f561b785391409))) (q (q (w 0x124a5eec0f90945 0x2fae2b289919322 0x138427889e310f5 0x19f404b869897db) (w 0x3204bcb9d0d1a 0x25fc3694bef890e 0xbc404b4bf18aca 0x2b940064097973a)) (q (w 0x2f8c0064ae395c6 0x2b8c37a8b490ef6 0x1bd2571c0f51092 0xf34006808f0ef6) (w 0x1a3433e869915c6 0x157c578889501ea 0x6ec0e981c7045e 0x2e7404b82f103a2)))) (q (q (q (w 0x25fc497408f91a6 0x1dee21a861c812f 0x1fea4bfc2991721 0x2b8e2f483a70f32) (w 0x2bc624982610036 0x263c2f283a11265 0x2ecc2b545e5927e 0x2d2614f838e9267)) (q (w 0x126229bc5370ad1 0x1ad25c8c3a501c2 0x1f9440e4b9d8656 0x2f8e1d6821a9767) (w 0x15f25f9c1cd15f5 0x2fde2a88bf588aa 0xdf61be824f06fd 0x9420b81830109))) (q (q (w 0x9605380ad04d2 0x128a0c1c43907b1 0x19400642698cf6 0x105e37186c686ff) (w 0x1b1a5fcc513093d 0x17642d04bfb8bda 0x2c260218b0897fb 0x12b25ffc5ef0b41)) (q (w 0x159a600c7dd127a 0x30042b249419282 0x2ece5d985689803 0x300e45985cf116d) (w 0xe9a5f1c3af17c5 0x276a3c9caf50f26 0x1b5c212860b0d4a 0x24f44ab84ab0db2)))))) (q (q (q (q (q (w 0x17c410a859e980b 0x16dc09285b8980f 0x70429985689813 0x30362c2859e9817) (w 0x12fa607c5850f71 0x2f8c24f4c1188fe 0x2a2e545856497c7 0x304e34585851811)) (q (w 0x10ba60ac6090da5 0xf2c1f14427884e 0x305e23f849c885f 0x191a60cc3ad0939) (w 0x11ec6004c1b88d2 0xe3a60ec4e50a52 0x1b525b5c32f16d6 0x15f260fc69d12e6))) (q (q (w 0x132c2494c2188d2 0x2c0434a44cb898e 0x308e4e284909603 0x1282612c5850ce9) (w 0x19ec613c49d005a 0x71c06d81429853 0x30b62988bf29857 0x30be08383af093d)) (q (w 0x15da618c46b0aed 0xf1c2db4c3388d2 0x2df63478b7c986b 0x1cc1814c378b0a) (w 0x1c3c40a4c3982aa 0x30ee1d684a28e1f 0x1a5261ec0e905b5 0x2e1c34a4c3f903a)))) (q (q (q (w 0x310658084ae970f 0x1b32621c2710431 0x1a3c4d24c4586a2 0x311e1a886ca934b) (w 0xfa2387c70f0d29 0x14843674c498796 0x61c5db4c4b8d02 0x306c23485f3176f)) (q (w 0x313e3a6820c989b 0xc5a5fecbfd0d71 0xeb42d04c518b0a 0x3156340813898a7) (w 0x1a62511c6df1445 0x10e425f4c578d1a 0x1a3425e4c59897a 0x29260f08a4898b7))) (q (q (w 0x317633b86df0d31 0x4e262fc4e1092d 0x103c25141398cee 0x2e542504c618942) (w 0x7fc14a8244972b 0x31963458a9e98c7 0x127a633c1f30af5 0x13425e4c698a22)) (q (w 0x10442ff4c6b8972 0xf4e1e984ba98db 0x31aa62bc67718ad 0x1872637c68d08fe) (w 0x16f42db8229087e 0x10cc24283fa98e3 0xfac4f884bf0976 0x31ce021804b0d1a))))) (q (q (q (q (w 0x1a62261c1310985 0x31c463ac68d0dd2 0x12c25f84bb0cba 0x31c634683d70b7a) (w 0x86263bc5ed0b3d 0x77c2bc45fd8bfa 0x31ee171859e98f3 0x2d3261dc6851875)) (q (w 0x31f623f8b4d8d02 0x2bfa63fc1d11565 0x2bfe23f868101fe 0x27da640c45707d9) (w 0x15544de49f78cd6 0x32160dd85649907 0x2fea643c3cf07d1 0x1b9c2bc4bfb8cfe))) (q (q (w 0x153c4de4c8983ee 0x323628a84a09917 0xf92647c45f0aed 0x30fa648c45f0756) (w 0x6e41c54c938e6a 0x325e15f8646992b 0x40c64cc3ad093d 0xb4424380ca9937)) (q (w 0xfea065c12701e2 0x1282078c4c11422 0x26541c74a118906 0x2e5e2f68b96932b) (w 0x1f9a1e9c12d07a5 0x324407847e780d6 0x3246032812d079a 0x30ea64ec2750c01)))) (q (q (q (w 0x16142d14c9f8906 0x328e2a885769943 0x2c1a50cc5491431 0x27cc16d4b078cfe) (w 0x127433586c6994b 0x329e3408409081a 0x2ab2654c1e50ab9 0x1a743884aad865e)) (q (w 0x32b6404862e9957 0x16f2657c4871349 0xf2c3468be518e6 0x26064c086d898e7) (w 0x2782658c58518e5 0x2ba659c67b01fe 0x119e2338cb58102 0x32de30b84570c89))) (q (q (w 0x32e632384350c7d 0xeb465dc5850b39 0x32fe1d683e2997b 0x1682660c3c508ae) (w 0x185c31f4cc383fe 0x19421983e4998b 0x2782663c12d0976 0xeb460b4cc98206)) (q (w 0x333624284bc9997 0x187a667c66f0b39 0x310c2ce4cd1850e 0x334e32e866f0b46) (w 0x327a66ac46907d9 0x84c2d14cd781e6 0x1cc1f64cd98b0a 0x156266ec46919b7))))))))) (q (q (q (q (q (q (q (q (w 0x6cc4074cdf87ee 0x338627086ce901f 0x264a671c26f0431 0xcac1c549938b0a) (w 0x61c20883b899cb 0xf5c5f74ce787c6 0x2fbe34784bb097a 0x33a628c80810311)) (q (w 0x18fa675c2870c39 0x1b341a48615055e 0x310623a8c4099db 0xfb421d804507b1) (w 0x126c1dc4cef87c6 0x1a3c5c44cf1805a 0x2c6e22c8b1a9713 0x33ce277869d17e1))) (q (q (w 0x33d606b80eb0e11 0x297267bc4ef15d1 0x121450c4a5d8176 0x117c1fd4a198a0e) (w 0xb8416a4cf988aa 0x1f2416d42e1817e 0x332e3428cca8f93 0x28ee34e83371475)) (q (w 0x196c4dbc511136d 0x93c1ae4cfb8cde 0x10741e1435d8496 0x12b44b9893499fb) (w 0x25ce2a1836f1602 0x2c0627b833114fd 0x5225d2cba50285 0x50a5b8c69516e2)))) (q (q (q (w 0x4744b94cff9926 0x5de1e5817692e7 0x11be23781f50159 0x5224d6c9ad0959) (w 0x8545324d0180ba 0x341623f8c3a9a07 0x1b4a683c66f062d 0x1ad2684c69d0a62)) (q (w 0x13bc4aa4d0b8bd2 0x2ed61128bb492ab 0x12c2686c1c30291 0x18146844d0f827a) (w 0x1a141d684a49a23 0x34561e785bc9a27 0x10342ce4d17844e 0x346e27087789a33))) (q (q (w 0x347620c82750bfd 0x158a68fc4ed16a9 0xab44af4d218a62 0x348e039815492bf) (w 0xe2a692c4330afd 0xffc2814d2786de 0x14c40e985649a53 0x10743258a409a57)) (q (w 0x293c2bf4d2d96fe 0xeec1f44a4f9836 0x32be0938cae9a5f 0x18fc32384350c3d) (w 0x17cc23286469a63 0x58c35686749a67 0x3272063c319018e 0x103c67843198832))))) (q (q (q (q (w 0x33c633d89e0993b 0x332262dc47f18b5 0x1a2c6044cc98d12 0x34d63428c189813) (w 0x2e5a653c40b194d 0x7c46744b978cfe 0x179627c85e499d3 0x2a8a4bfc1bd12fd)) (q (w 0x7045ea4aa3839a 0x31363718c4c97ab 0x43e08780090225 0x44e2dd86630b7d) (w 0x16ee2e685d31229 0xfca2dfc0bb1455 0x642515c4e309da 0xb7268ec6cd1a3a))) (q (q (w 0x27fc16f4d378416 0x1b24270831d0926 0x77c0b849ff8d8e 0x86c0c781910012) (w 0x143c4f141719662 0x1b744c1418f8d4e 0x2cc620886cc9307 0x15ea69cc46b0afd)) (q (w 0x25244984d3b88d2 0xd5436649498286 0x46425643558bea 0x29e61de8a789a7b) (w 0x34fe49884ab0232 0x1e4c1f984e90921 0x2b4c2484d418e12 0x350e49f898f09f2)))) (q (q (q (w 0x351642081cb10e9 0x35140da81bf107d 0x34966928578837f 0x1a5260ac64b1829) (w 0x73c5a44a35946a 0x10402284ba9693 0x1a3c1e589d09a8b 0x1a8c29d86d29a8f)) (q (w 0x4742a189ac9a93 0x47429e84ac9a97 0x35363d083c28a7b 0x353e27089c50925) (w 0x354629d854113b5 0x1b1a6a9c2c91275 0x12926aac8030bf6 0x51a6abc65b0cde))) (q (q (w 0x15926acc11d0372 0x260a1ffc56907fe 0xdbc64a49838d1a 0x356e1958a4c992b) (w 0x268a6aec68b11b1 0xdbc29c8a170382 0x235c2e288d89abf 0x358e3b587ce9ac3)) (q (w 0x6640cd80390e11 0x356072817501aa 0x5740cc80390335 0x35469480d719ea) (w 0xfcc3b1873b0f96 0x15942b483ff0842 0x1e343f287850e86 0x240462889028073)))))) (q (q (q (q (q (w 0x70401c838a81ab 0x1a9450a892f0db2 0x357c1b785390dae 0x114c14f89da8073) (w 0x5d630f864081cb 0xe40cccb9f1075 0x190201cc1c106de 0x1c5a3a1c27104ca)) (q (w 0x81438bc05f15ea 0x1d3a5cfc2dd1a6e 0x4c694c20d0e0a 0x38c5768b9f0462) (w 0x2e7e2a086d88463 0x357e29484e317d5 0x191a5e5c1cd1795 0x2cc26b2c4690bda))) (q (q (w 0x70c43a4b31881e 0x9cc0c841c3836e 0x1f2c27f4d6784ea 0x6469447cb8ec6) (w 0xe7200cc2d905b6 0x273a6b4c27304d6 0x4744a449cf8dfa 0xd6a6b6c1b91ad7)) (q (w 0x16f26b7c24b049e 0x35c6347822707ae 0x35ce297852915c1 0x20c26bac27f0c21) (w 0x24fc4f984fd01d2 0x105420685769063 0x30f61948c3c9aef 0x35e61d78101093d)))) (q (q (q (w 0xebc24f801f07c9 0x150c08e84ac9af7 0x1c4c4c78abe9afb 0xf0a55fc81f102a) (w 0x251a6bfcae10f2e 0x36064ab89478d3a 0x1b54497853f1485 0x361607181449b07)) (q (w 0x35326c3c7370289 0x2abc2cf4d4d8e12 0x3626025822a955f 0xb601680bd0019) (w 0x167a6c5c31d1329 0xc9c3b04d8d847a 0xf345724d8f863e 0x364e2778aca9b23))) (q (q (w 0xe326cac7090f41 0x1d343ad4d9783a6 0x1a7c27486b29b33 0x367608e89309b37) (w 0x290a6adc4ef1ab5 0x7fc16f4d9f89ca 0x177c2ee89da9b43 0x177e53b89668bbb)) (q (w 0x251e4a389bf0711 0xb6253bc0b90f49 0x18343694da38592 0x1c0c3fc4da58a6a) (w 0x36a607182de9b4f 0x27826d5c54107e5 0xda45c949e18d02 0x36be5c287289b5b))))) (q (q (q (q (w 0x36c608c811f0e11 0x15a24b3c69d12cd 0xe7c5074db395b6 0x33960e98ce49b6b) (w 0x1d7a6dbc46b0af5 0x350a6dcc36d06d2 0x146c6224dbb88ea 0x41c4a84dbd8dce)) (q (w 0x36fe21089da92a3 0xf925e3c4f3178d 0x1240d14dc1888e 0x15c08f81449b87) (w 0x371e3828db89b8b 0x1d7a6cacd9519f9 0xf042574dc984b6 0x2e7a6e5cdb10e12))) (q (q (w 0xc3c1c44dcd9b72 0x2efa6e7c2cd0622 0x269a5dfc6e30a36 0x15042558dd1884a) (w 0x1dac3e785009ba7 0x37462118dd08f9f 0xf0a6eac5410955 0x1e843e9850107e2)) (q (w 0x52408f8db1038a 0xeec1f48053028a 0x376667e84aa9baf 0x376e274869f1469) (w 0xb326eec5e70d69 0x36c451543118622 0x37861b28c1e9bbf 0x1b9c28d8d3b1a39)))) (q (q (q (w 0x1a6c3694d1d83e6 0x1a846854d3b8d9e 0x7cc44d46a18ff2 0x543c94d0b83ba) (w 0x379600a81489bc7 0xb7a6f3c6b105bd 0xcf26f4c2050652 0xa0c1ba42498492)) (q (w 0x34761a88d1c867b 0x36ae6d8853b1b55 0x17e4353845507f5 0xd4433f86cb0af6) (w 0x7cc373851b1b7a 0xc9c10482de9bd7 0x37be1c28a169bdb 0xf8a6eec32f1bb9))) (q (q (w 0xc0904df188d2 0x100c5158a830e5a 0x10946bf412189c6 0x80419382de9be7) (w 0x2d5e3528b569beb 0x1b5a351c6a307e5 0x27526fbc6a5061a 0xd444674df983de)) (q (w 0x101c2f54dfb90f6 0x13e42748ae09bfb 0x242c28d88849bff 0x380e2f685a09c03) (w 0x1e4a6d1c3251b45 0x381624984950806 0x1692044c2810111 0x17b44ec831d1b42))))))) (q (q (q (q (q (q (w 0x382628d8df89c0f 0x2392705c1e510e9 0x338a706c6e30dca 0xccc16f4ce3804e) (w 0x1e643a74e0f8402 0x1672709c3a71c23 0x1b8c46d4e158cd2 0x17ec10c4e1791aa)) (q (w 0x386e05889ce9c33 0x21d270ec1d91125 0x342e685888303d6 0x387e10785f10b3d) (w 0x3344628d1d156d 0x388607188609a3b 0x38c4484e23917a 0xcac35c489190b6))) (q (q (w 0x389e32682d89c4b 0x38a618f83270ebd 0x272a713ce270d6d 0x38c4654e2b80e6) (w 0x3a442f4e2d90de 0x12ba717cab710b2 0xf9a257c1151a5e 0x32697c459078e)) (q (w 0x5840af82510106 0x220a041c1910316 0x20fa505ca0b1c16 0x21020f0c1d903c2) (w 0x7860f0887503da 0x382e34382111941 0x942718c055028d 0x942719c2af056e)))) (q (q (q (w 0x6440c5807f02c2 0x7cc44a4e358692 0x7ac4494e3783be 0x15a40298dc09c73) (w 0x3ac70d4dc18292 0x88c04980509c37 0x38ee3de88608127 0x3812266c69f0999)) (q (w 0x7d441f4e3d803a 0x10741f941f583de 0x15a459e83ff1b62 0x38fe298813d01c2) (w 0x2c3a71cce3911a9 0x3472720c2bf19de 0x217c4628e2f1bd6 0x34c07087089a3b))) (q (q (w 0x390e30586d49bd7 0xe22722c25d05b1 0x5bc6dc86d50c4e 0x391e34e832b0d6a) (w 0xe22724cdb9183d 0x23ba725c6d51aea 0xe22726c6ef0dc6 0x19fc70a4e4f96ce)) (q (w 0x21ac728cbfb0bda 0x348a729c87310de 0x96c1064e5583de 0x2f341ce4e5785b6) (w 0x396e51985b89cb3 0x12aa72ec3190061 0x2a443f289311c7e 0x47458c4e3f88ea))))) (q (q (q (q (w 0x1f3e20187ce9633 0x11d461684f11321 0x1a7419887329323 0xe8403c873c8e67) (w 0xa24594473d89f6 0x29961078a648513 0xfea616c6150b71 0x185c3214e5f8aa2)) (q (w 0xd1c36282af1cc3 0x39963718bfa9cc7 0x15d2733c5fb04a1 0xfdc206857f1952) (w 0x32a640186c707ea 0x1f12675cceb0b6d 0xef44134d879b0e 0xfea297c52f0892))) (q (q (w 0x39a628488278a32 0x1aca6e1c04d1b85 0x146c63c4e6b905a 0x398e22d8e629cdb) (w 0x38ac0fb84691459 0xeac2d04e6f99ba 0x2b5c6164e718bde 0x145c1fd4e7384a2)) (q (w 0xdb47274e758a0e 0x37b410587c91c9f 0x20d43dd871305be 0x39de24a8b0b0f0e) (w 0xfa41f6843107b1 0x39ee30281129cf3 0x397410983b10b41 0x2c2a72ec2130762)))) (q (q (q (w 0x198c2d14e7d803a 0x3a44c84e7f8cae 0x3a0630489da9323 0x3a0e27c84e913b5) (w 0x17a22c8c5910929 0x18246a64da79b4e 0x34243128adc9d0b 0x158c27784750d3a)) (q (w 0x1ecc4c789570fbe 0x14c427784750926 0x744228856a9d0f 0x37666ec85629d13) (w 0x50a745c4650afd 0x339c60d4e8d8372 0x3a3e2708af699cf 0x35b2748c1630311))) (q (q (w 0xf0453c4e938a66 0x39ee1dd8e7a94f3 0xb74702801d0929 0xe3274ac9f3131e) (w 0x2a0a74bc1d5054e 0x124c0018e9989da 0x3a6e4c78e95092a 0x83274ec0910159)) (q (w 0x3a7e16d82dd064e 0x94274cc0011d31 0x3a5a156c2b5055a 0x268622881d51342) (w 0xe143b08d5f1b65 0x83274bc475064e 0xe946ef4d999b32 0x3a8623a84950926)))))) (q (q (q (q (q (w 0x140430487a91b99 0x377c2b247cf8f9e 0x263c38987df1a6e 0x74c0718ea10f76) (w 0x377e14c8a049b9b 0x378a6e0c3bb1b81 0xfea751c11f0232 0x2a4c2bc8bf70a0e)) (q (w 0x3a9e2a583fa9d4b 0x19fc732866918ed 0x3aae18e81909d53 0xe1a6b6c5431ad9) (w 0x354c6dc87610532 0x1cd44f9878d1bda 0x71419480e30e62 0x52402c8db0870f))) (q (q (w 0xfcc3b683870286 0xca407184750e7a 0xe1e29d8541038a 0x116c39ec46507f5) (w 0x1fd673287f50d4e 0x263c5858e3d05bd 0xe3c3c38e3d93e6 0xeac70a86c69d5b)) (q (w 0xb7a757c67f0bf2 0x13845f54eb18026 0xc3412d82489d67 0x3ad60ea8ab28493) (w 0x2eb275bc36d1d2d 0xee25d6cbb50692 0x9041218c771a66 0x11a44e5818707c6)))) (q (q (q (w 0x3ae654e88d8976b 0x235c3898da118ed 0xca424983870f76 0x7a443d84e1108e) (w 0x149c6108e6d0aea 0x11a46b6889308ea 0xe1e33b86990cc6 0xfb46778243159d)) (q (w 0x1efc4c78495073e 0x2ed41dd83870956 0x235423486990cc6 0x123475c85a911b6) (w 0xe1e33b84750952 0x3a845bf831d06c1 0x263c3ee88390d96 0x24f454886a70e26))) (q (q (w 0x29041fd87c50f7e 0x235c5d683bb078e 0x1a2c67685ed0be6 0x2fac27089490cee) (w 0x3a32567c4750a62 0xd243654bad823a 0x3aee5d58c089d1b 0xc524d5c9ab0925)) (q (w 0xc5630c843f0886 0xa441498a6302b1 0x3a12148c61d051a 0xc541484293807a) (w 0x298e0e88ac48523 0x24b4562c1d11a01 0x24c2496c1d11566 0x3a944494d019b0e))))) (q (q (q (q (w 0xc7416f4d879c72 0x167c1a78ac89d0b 0x3a962f68b070f72 0x38e475ecbf71125) (w 0x3afc7538d869d7f 0x6bc4a44d879126 0x361a0d7c11d0a86 0x383c3e84d879526)) (q (w 0x3afe17888bc9c1f 0x2dda760c71305bd 0x347c59e80570892 0x11d40a38c010ad2) (w 0x1f743e2873701c2 0x3b0e2988931127a 0x3b161e386130225 0x233c33b86e10d31))) (q (q (w 0x3b262ca84949d8f 0xdda765c07112bd 0x35747634ecd8bea 0x3b4617d88a89d9f) (w 0x236a767cecf0b8e 0x198433b88d71d4a 0xbec17886e10cc6 0xbec4548d5d0b96)) (q (w 0x3a964678ec71d9e 0x18f2763c6130c89 0x2c0c5e64ecf8c26 0x1afc0c84b03873a) (w 0x3ec2d1859d004e 0x44a769c67f0762 0x38642d14ed5850a 0x3a9446e4e198b3a)))) (q (q (q (w 0x386633f8e189d4b 0x3b5e1d882170b45 0xf3c76cc04b0b79 0x1a9c30983fa9db7) (w 0xae476ecb070c7e 0x16741d58ac9069e 0x19fc2c285ed0b3e 0x174c2ea886b10de)) (q (w 0x8bc4cd42b990ba 0x328468d89e49593 0x19fc1ce823d0556 0xb5c56482b8847b) (w 0x1e82155cea510da 0x11d42498dd919ea 0x195c32d85b68573 0x6b41ce86cb0c66))) (q (q (w 0x1b4c2b483650d36 0x35fc212841d173e 0x138427684e30d9a 0x24c41dd803d0572) (w 0x24f44ab87e51482 0x2054409881d131e 0x18ce23a85310d2a 0x174c43b851b1161)) (q (w 0x32e41fd49e59c02 0x16743538bcd0756 0xfec2f68ece9973 0x11a428b850711ae) (w 0x23542e981f713aa 0x3a9415586331336 0x221430a8a1c99eb 0xd4443b85d31642)))))))) (q (q (q (q (q (q (q (w 0x27164e28a9a943b 0x22c454dc5d31215 0x191431f84690bda 0x346c30a8b209a37) (w 0x33d41ca8a1d138a 0x31da1cacea508ea 0x196c6754c778cfe 0x6b4365839d0cae)) (q (w 0x1b4c2b483650d36 0x106c212841d173e 0x138427684e31afe 0x24c41dd803d0572) (w 0x24f44ab87e51482 0x2054409881d131e 0x2e7e23a85310d2a 0x2662589cb131805))) (q (q (w 0xaac46d8c038baa 0x168a1cacea5072a 0x207c1cf87131b42 0xaac17c839499d7) (w 0x2e5c3348cb8872b 0x32e62f6867f160e 0x221c60d89c51219 0x32e41a18351179a)) (q (w 0x16ec2ea891d0bda 0xe5417c89c5916a 0xaae1558ea508ea 0xe5648785cf1215) (w 0x32e467ac5d310d5 0x174c4634da190ba 0x229a4b8c2ef12e2 0x25c26ecc8c70ba6)))) (q (q (q (w 0xaac7528da11972 0x21742ea886e92e3 0x232c2ea88a69b43 0x25c46d082ef1c03) (w 0x18fa4b8c2ab1d4a 0x2c842f68bcd0c2a 0xd0c1a58dd91c02 0x25c61558ea512e2)) (q (w 0xaac4da82f910bd 0x23224b8c971045e 0xaac4b8886d05de 0x25c66018b728557) (w 0x2c4073803d1b29 0x124c52089310ac6 0x20744c7893d0fca 0x14c423a88151026))) (q (q (w 0x2472058c69509e2 0x3682073c8b50baa 0xaac3728ea512e2 0xec466c42ab9592) (w 0x2b263ef856292e3 0x22e25b9c615161d 0x32e443548b98b96 0x32e44594c0390de)) (q (w 0x32e444e4cd9916e 0x3a942e6899a9b43 0x1e403b42ab8556 0xb5c183407782f2) (w 0x263c11e4dd9845e 0x3b7e2e189189c03 0x2bb4770c2cb1c09 0x15c1198713131e))))) (q (q (q (q (w 0x34043e287bf00b6 0x38c2e984751262 0x236c65c88d680b7 0x138c6f986d28467) (w 0x124c3268a410746 0x3a5449e89571c0a 0x283c40a8813131e 0x242a1d1c4750d2a)) (q (w 0x8ca6f9c90f1972 0x3962771c5d50ba6 0x2f3450e4e5986ee 0xd441a18889110e) (w 0x2f3430a8d1a943b 0x3b9633f8ca09a37 0x3c10c8d1b122e 0x281c24a8e05073e))) (q (q (w 0x47c08c8e0f0eea 0x8bc23a805b138a 0x2c413c85d50ba6 0x346c465405b8b9a) (w 0x2c402d8e059192 0x16e2e685d5045e 0x7ac55786c50af1 0x2284487867f0b0a)) (q (w 0x11d44e28d1b122e 0x6bc5908343069e 0x28741a8834b156e 0x16c29385311c0a) (w 0xd2c5908ab7143a 0xc741a7834306a2 0x174c2ea85cd1dc6 0x38fc61f405b845e)))) (q (q (q (w 0x6be31988d88163 0x236c0d785c50465 0x16c45441af917a 0x2bb436d8b0e8c67) (w 0x12541b2859511aa 0x1c4c4c78839073a 0x1f143df8a91035a 0x38c23a89311292)) (q (w 0x28bc1bb46db857e 0x224c4e2c39d08d2 0x287615f8e3911aa 0x18cc11986db023a) (w 0x6be0d788bd11b6 0x27940f98953177d 0x22c406680dd10ee 0x1b6e08e8e388467))) (q (q (w 0x6be0d782ed0c65 0x47c08c800f0f25 0x124c4988e190806 0x283c4c7893d073e) (w 0x38c2c288151026 0x229c45980e70d2a 0x4ec711463388ea 0x22f45cf892a92a7)) (q (w 0x1e4c39b8de493cb 0x1e4e34a8a0f103e 0x279631085c913c9 0x1b6c44983770479) (w 0x263c49e8931023a 0x1a5453288151026 0x11d449588110b0a 0x205427d8af6847b)))))) (q (q (q (q (q (w 0x13ee23a86950f26 0x188431989e50479 0x22a211ec5cf0b92 0x6bc11e863385da) (w 0x38c68e41af80b6 0x353c2bd423d8276 0x22c4447846903d6 0x14c42a1852708ea)) (q (w 0x150c02d8a1d0f27 0x6bc2938531047a 0xafc0f589c4847b 0x271666c8df31b42) (w 0xbb429882330f25 0x16c4e28589047a 0x236c0d785310a86 0xddc70088148467))) (q (q (w 0x38e42c28a650d2a 0x8f649588111126 0x50c08f811909f5 0x13ee34a881f0e6e) (w 0x16c23a823d1151 0x18840d785310a86 0x16e1558ea50466 0x1a542ca8ec1103d)) (q (w 0x23620d7c8bd141e 0x6ba119c8d516e6 0x161467541af956e 0x394211eca0f0d2a) (w 0x1a541cf88151d1e 0x2faa3c9c475141e 0x2adc3c949c589e2 0x8f4495479391ae)))) (q (q (q (w 0x1e4c46b867f117a 0xd4455b831d035e 0x3a94155805b0696 0x6be2e78b7480b7) (w 0x1b4c2d683a311a9 0x47c08c8e950c9a 0x205423a89310956 0x1a544098957127a)) (q (w 0x8f429888d4847b 0x1abc0d78953117a 0x16c3738ea50556 0x8f62ea8b74835f) (w 0xaae48b85c91229 0x1abc0d7823d0c65 0x2f3202dc05b1d4a 0x2cc476e41af972e))) (q (q (w 0x2abc2ce826d04ca 0x19fc2f685850b3e 0x173447388eb11d2 0x8f611785d30baa) (w 0xb7a02dc05b119d 0x1efc3898b0b0b2a 0xeac54342658f8a 0x18ce22b8ec68747)) (q (w 0x18543c9c4570c79 0x2e5c353825107f6 0x3b524f2c5ed160e 0x185431e863f07b6) (w 0x16741d589e5068e 0x173447485851a06 0x308a31fc5ed0d06 0x115c76749e589c2))))) (q (q (q (q (w 0x2a1e2fa8250943b 0xc0a55bca9d11b9 0x2adc36e805b0702 0x2bde3098c34956f) (w 0x2ade55b867711b9 0x2cc607181d317d5 0x2dce43685c710d5 0x24325cbc5c710d9)) (q (w 0x235a5cfc90b0b8e 0x2ade55b8bbf9782 0x285a611c6170c79 0x9b42cf4c35937e) (w 0x19843318b07155e 0x1a6436e85ed0cfe 0x237455b867f0dba 0x1a9c28786ce956f))) (q (q (w 0xb6c57c89288a1f 0x2be607184751b9a 0x39dc1d282651a7d 0x9966af8af90c9a) (w 0x290a55bcab71151 0x2be636b86d306d2 0x2faa61fc669155d 0x1ecc4ab85311bde)) (q (w 0xb7c4d584750926 0x11d424987bb0e26 0x33662e589149357 0x172c4864ceb922e) (w 0x19a434d8eba9a37 0xf438987d09a3b 0x29ac4bb87bb0402 0x14c423a84931356)))) (q (q (q (w 0x29ae5ac8cea9357 0x38f25acc1df0afd 0x15442ba4ceb8232 0x15a26a7c4551a7f) (w 0x1c4c6f6444b8896 0x2d1e55b8b469b43 0x28143f48da11b71 0x28ac56d86090ad2)) (q (w 0x357c5988db10e0a 0x252408c811f08ea 0xda475b4da183a6 0x1e3c3ef8d97071e) (w 0xe9424a87bb131e 0x36860e984751b42 0x27fa5a3cb471151 0x3abc2fc840f1986))) (q (q (w 0x37363548e6693ff 0xd8c08f81191d59 0x3a6424a436388ea 0x37964c78e9b0926) (w 0x1b1a6f7c24d06f5 0x3b46e34c3f987e 0x1cdc3c782a5071a 0x47c02b8d009b8f)) (q (w 0x34062e588d880af 0x2adc33b8a9d11b6 0xdbc4494df39152 0x11242e58d7e9c03) (w 0x1f143f48a410ad2 0x13b408c83271b8e 0x15c6af894906c6 0x14c423a81d31662))))))) (q (q (q (q (q (q (w 0x37f465647c5854a 0x2fac3fc8adb0fc6 0x1c0c3b08e971abe 0x1abc23a836d070a) (w 0x16c18f83270a62 0xa461488c128fc7 0x2f544494dc792ba 0x304c76986051b8e)) (q (w 0x7b42e588d90b0a 0xe0425489a1108e 0x16c15285310dbe 0x18245158bea83db) (w 0xdb43f183850ec2 0xc74193831f03da 0xa94298858908ea 0x37f602d899110f6))) (q (q (w 0x1b041ac8585155d 0x19dc2e581ed11b2 0x211c03783e883db 0x125475a83bb073e) (w 0x24f450387e51482 0x14c423a876f0eea 0x275c585883480df 0x43cc8609074e)) (q (w 0xb6c3e88db913b6 0x13b4271806f1bea 0x7b41b4836d1356 0x14c4430887b1bfa) (w 0x162446d87c51322 0x3a8c24a406f80b6 0x11d439787b30292 0xc9c4d141ed9292)))) (q (q (q (w 0x1f164ab8c05142e 0xc9c1c18e810fc5 0x1f8e02d836d06d2 0xa843ef87611b65) (w 0xdb43f183631c7a 0x4640f687c506d2 0x357c4a484ed023e 0x16c23a81d31662)) (q (w 0x1bc45441ed8a62 0x371a037c6df11aa 0x1b7c0f088931da6 0x2f523e2c58510f6) (w 0x236460987c50c0a 0xa941c084a90b96 0x2684074831d1c46 0xa4a3e2c53100b6))) (q (q (w 0x290449886d913d2 0xe243c2893d12ae 0x35c07584750f8a 0xa4e02d82a50a62) (w 0x3b4c1d886c10f71 0x172c46c85851b8e 0x218443d889303b2 0xe04254829306de)) (q (w 0x16c07480e30dbe 0x235403788db1152 0x2adc5a38df30dbe 0x8d42e5822080df) (w 0xdb43a88db904b6 0x4fc1c6838f0e0a 0x3b0c3c68753023e 0x74c71f80d301c2))))) (q (q (q (q (w 0x14c402d82a50d5e 0x1be03788bc827f 0x15fa110c40d1005 0x3734366429383de) (w 0x1b1a360c3490d96 0xa6c71442218442 0x1d4e28d86c08ea3 0xb623e2c1d51375)) (q (w 0xac2d142018402 0x1f8e03583b102aa 0x122a4d0cc351345 0x34ca064c0c909b6) (w 0x1b8c704448b8dc6 0x26ae0388d2e89b7 0x3b5a4ddc6e91841 0x1b8c6b249d78d0e))) (q (q (w 0x14f623d853c93d3 0x397255bc0e31c35 0x19fc3604b4780da 0x1d4e33f87528d83) (w 0x398a5eac9e91899 0x18fc11e4c058dc6 0x12be0a784ae847b 0x350231fc6e31769)) (q (w 0xdc6f14bb5941a 0x20c619b88309827 0x30d633b86df1539 0x15a2626c3bb07c5) (w 0x1f9407689b11b2a 0x20dc41c873714e6 0x21ba41bc5311076 0x172c48749b18b96)))) (q (q (q (w 0x2fac5f48bec94e7 0x16c29881d308ea 0xa44496867297d3 0x2fb443d86dd11b6) (w 0x2fa446b8beb09e2 0x45408c88371a3a 0x3a4c02b89491126 0x2354430853103a6)) (q (w 0x12a42d48c3505ee 0x15e02d838108ea 0xd5c36e8eb313b1 0x19ce2e588da8523) (w 0x171c46b84750522 0xa4602d853103a6 0x74c14889c510f5 0x14c402b88d908ea))) (q (q (w 0xa4616b8a5b00b6 0x20de6a78ea70ae9 0x2c1a496c5c711ad 0x19cc4e2c5ed18f6) (w 0x24b454f86610cc6 0xa4446a86df0cee 0x242a02bc05711b2 0x1b7454e42918b8e)) (q (w 0x15d25f6c67717d3 0x1ba63dc54b0a0e 0x8c202bc8a900ae 0x255c0a486d30c9a) (w 0x1fa43ee87370e26 0xa8431686290ad2 0x4640f68da1054e 0x16c0e98949023e)))))) (q (q (q (q (q (w 0x1aa454341ed8a62 0xd24118c6cb0d9a 0x1b2c4fd8ba88c53 0x2cc4276826493f7) (w 0x74c4a4811f08ea 0x3abc5d442658a62 0xc7413288d717f6 0x18a41578cb713f6)) (q (w 0x236c36e8acf11b2 0x2cc443d84e103da 0x11d4298899103a6 0x3a9a0f6c05b0cee) (w 0x99628d8e6d1a9e 0x7a41f58a2d07d9 0xa9c423807108d6 0x21ec0e2832906c6))) (q (q (w 0x170c46b89ff04ca 0x1a6475c83870cc2 0x224c0f688d50dbe 0xbfc43088bd1ada) (w 0x15c02d867708ea 0x235c2e188da83db 0x15c17a81ec84cb 0x7b617f886080af)) (q (w 0x32a21b1c39f18bd 0x1b3a1c3c6a70a0e 0x18724c8c4e10cd2 0x24c1f58113086e) (w 0x24e1e7822700a2 0x1b3a02bc05711b9 0x27ee270839f1c2a 0x37224ffc06507d5)))) (q (q (q (w 0x80c16e4a878e0a 0x26864d0838a8407 0x2b3e0e681d310b1 0x4fe454813f11b5) (w 0x86c010802f07d9 0x2c1c36482eb0bea 0xfec330866708ae 0x1b745e1818f0d32)) (q (w 0x1ef41ab8677019a 0x1bc46a8861027e 0xbdc037402f80ae 0xf9a017c8dd005e) (w 0x9c40b8413f80a6 0x63c366866d0d52 0x1b7c28d8a2306ae 0x217406e887682e3))) (q (q (w 0x22142e38886831f 0x63c61a8b7301ba 0x15c066817105ee 0x2a7a0b8c06f005e) (w 0x1ef636f8a230cc2 0x2222511c1df0af5 0x198c4e28b318b96 0x30d454f88870cc2)) (q (w 0x2ea606e86770dbe 0x198433189c51361 0x1b7c61a8a9f10da 0x1ef40c78ba90cee) (w 0x5c4037802f00ae 0x21ea017c06f05ee 0x5c645e806f81d2 0x23720c7c60b1409))))) (q (q (q (q (w 0x254c02b402f805e 0x1ef61e089ce80af 0x15e017805703d9 0x15a4a9c5c311ad) (w 0xbe46e802f05ea 0x15e150829b0ec1 0x22724d8c2370b79 0x22d2447c88f0ba6)) (q (w 0x22ce2dd88b30b8a 0x11d450789fb0925 0xbc34a8815131e 0x22c42e6890c916b) (w 0x27162e6886c9163 0x74c6e049cf90ba 0x21724fdc5311482 0x173445b4ba999ea))) (q (q (w 0x14c471f48b78b92 0xe0434983089787 0xd8262fc02f00b6 0x1b6455b8361870a) (w 0x109460585690da6 0x255c40f8713083a 0x290401e881d0fca 0x204c49e8531095a)) (q (w 0x35fa1c2c4750d2a 0xf415c84ed09c6 0xe1415cc475095a 0x263c23a85311482) (w 0x1f94409893d102a 0xfea605c695103a 0x174c4f74c7b98f6 0x1a4c18182d711ae)))) (q (q (q (w 0x317c017805b0702 0x19fc4f286ce9953 0xf6c32049e58bda 0x30b42db82290472) (w 0x198435482510c2a 0xc0c68182e313ca 0x1614606859d073e 0x16c1c0869308ea)) (q (w 0x32a42f6867f005e 0x193455b8de48453 0x352436c86d306de 0xe14498803d0b5a) (w 0x205423a85311482 0x1a544098957127a 0x23642e689ee93cb 0x8a4181802f05ae))) (q (q (w 0xbc02d83810d26 0x2b6416f422998be 0x1c4c0748329141e 0x236a56cc695103e) (w 0x32a64548c5f8baa 0x32a2651c4551945 0x2322114c02f0452 0xae621285ad0572)) (q (w 0x1614606826d155d 0x340e1e7800c99eb 0x231e46385c51191 0x12aa4e4c9c91219) (w 0xe946eb8c411b56 0x283c249839f0806 0x207c39b847501c6 0x204c49e8815131e)))))))))) (q (q (q (q (q (w 0x302c46a4d1d8d2a 0xbc02d88bd0b52 0x12442938a569a5f 0x33741dd839f0956) (w 0x11a468e88611c56 0x22f452bc55f08ea 0x2054409898f127a 0x16c11486af0d2a)) (q (w 0x34bc37185a9005e 0x302c4864d1d91ae 0x16c68e88c70b8a 0x27944854c0b805e) (w 0x34744638c0b122a 0x295a4f2c02f00b6 0x263c11486af0b8a 0x1a54409893d102a))) (q (q (w 0x235c371802f00b6 0xbc68e88c713ca 0x17b428d8cec93cb 0x11a47674a578dc6) (w 0x1fd4283851707f6 0xe0469786e314ae 0x27942f6822900b6 0xc7401a8cea9817)) (q (w 0x74c45a81490286 0x19fc2c4847501c6 0x1a5440f8737102a 0x13ea675c02f00b6) (w 0x13ee43c885f1c5e 0x2adc24981210929 0xae436c4121807a 0xe14256812106de)))) (q (q (q (w 0x11d42988ceb1482 0x24f440a898f0b12 0x20743f2881312ae 0x486017805b0d2a) (w 0xe7c16f81ff1c05 0x11d445a8495063a 0x207c38985ed0cfe 0xbc34a8815131e)) (q (w 0xe162d684aa8573 0x27942f6812111a9 0x2182090c8bd1816 0x3a4071887b09b6) (w 0xae609089e50572 0x72421d8e2b09f5 0x1d4c3fa88791cea 0x18f416082af108a))) (q (q (w 0x1b8c15c846913d2 0x27942c485ed0242 0x8a4017805b0702 0x21ac2e2886c8243) (w 0x1f944fd88608573 0x20741cf8737127a 0x1a54507881f1026 0x8a446a82f308ea)) (q (w 0x136e017805b0242 0x1a5440e8bc310c1 0xbc090822905e6 0x3a8226dc4db11aa) (w 0x29042b48c13083a 0x263c49e87e50292 0x207408c84ed0e6e 0x2fac40f88151026))))) (q (q (q (w 0x74c34a8a0f1292 0x221227dc53108ea 0x2d1412848458b8a 0x8ca45ac683068e) (w 0x8ce45a85a9055e 0x13841aa855f0452 0x11d440a898f0926 0x1a5426d86e30242)) (q (w 0x146c71d49e5805e 0x27ec1aa823293f7 0x279411486e30abe 0xbc6b0812109b6) (w 0x8ce090822905e6 0x19a45838c0507f5 0x3aa463b85070a2e 0x136c37182330422))) (w 0x90c2290242 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,25389360799403214108672004),(12,6247229764068414440926157362839558),(18,66800826099900788803485832),(22,108312298430598),(23,139096274690133),(28,436884902009806879),(43,1842034374364053553),(45,139094060081216),(55,85767611654165),(59,47189460025184831154822283122685673489),(65,544750443219276809539840802950),(68,9961593115210722435078),(70,4422080338314117699579800034803847),(71,8412530502476195242009),(73,72544072333835562562683015),(75,194072191680574),(76,673453889661777457950715084807),(88,36573585135079031620968469),(99,5111776360372363224598542533501083),(100,117661972979867),(101,968373436022988947),(106,7896165820435117408342),(114,2271852729299684337512623165022254),(115,1080990365681393766),(118,10330559509787811454981),(120,1013428127349784711),(122,968373436358566035),(135,954862087519273109),(137,130857387475110),(144,139104394862677),(146,1121523314164293729),(154,117658348617879),(156,9335174021313602404500),(159,114362498449417),(171,127008761372838),(172,1121523316177813670),(178,9224371956933029240979),(183,14020088513050473570349),(184,98966516178965),(186,72846488530926476014780590),(187,127008962699430),(189,837758051981418645),(192,1035944469306441769),(193,1035950524204638342),(194,122609439654024),(195,13960265861),(199,34155622684767195442307104),(204,1724914395572043808),(213,1108007568553975958),(215,77380587593330981445533873),(223,711654512695975969),(225,711654505246302225),(240,725163654659670032),(246,16711491608),(250,1013398437112283152),(256,11363464594523139973161),(257,11363433067675876753413),(272,633901773896676373164203933905),(276,139099495915605),(280,77380587606848379209351342),(284,11879637126),(286,633901773564567399447560454185),(292,37479061875055253954797596),(305,126941195826498353548787724),(306,16107995239),(308,1121513419298078868),(324,4612077876679644028959),(328,1026943867255783465),(329,9445746396615687774361),(341,1080990369707925604),(342,102266461036689),(348,1035953268822319128),(358,1819486138784964626),(368,12483715221),(392,1819488887564034066),(394,72241841050086833722220694),(395,125909249728676),(396,138554573168781),(413,8302025743298779676831),(414,11732629165626513375262),(415,37478951172067865758367772),(416,106115557081245),(419,139100905971886),(420,139100905914525),(426,9445872508950931742893),(430,1135012671898681519),(431,1135012671898681500),(432,93091826302137192954470420),(433,12544781373947744239636),(435,11806479192865621934111),(437,1035933474190000169),(443,106115691282591),(446,12886466718),(447,84122438541444),(450,12618072902607129206866),(451,5192923329948036491541780325122201),(458,1080989269927862368),(465,1139544861513105613),(489,999917328669024391),(505,224306412503116),(511,1585320401457225760),(523,76473782561672966145056988),(531,8377581055865370199753447348756550),(534,118210855846020),(535,127008023118020),(549,12986944728737727643665),(553,4132476041012858945552),(563,72845344589573134576918664),(567,72846082459332233862955144),(580,15790975927630359339028),(581,1139543211977056432),(591,120960574849172),(595,1130537661654278292),(599,12618455736067071598674),(601,33854018585804027250196524),(602,192970331111500),(605,122060220711062),(608,123709488226454),(609,74357129229057803179778183),(613,1531276106215890964),(614,126035128804232467466305562),(620,1035953271506206761),(622,37782695435645196773670965),(637,36573585103552733375569940),(647,9335151509363181977757),(662,12986944727639021322271),(663,34155954870289456265691158),(667,12986944721041146249247),(670,1540281106178498585),(685,9298023808193998979227),(705,218259904036963),(712,102762421355449467036540948),(720,129757741613220),(722,77380587570812985120686244),(723,130857387319462),(729,11806208974137992675345),(730,11806479192864883712025),(733,126459139006505),(735,1108003719121903763),(750,34156176249234388490338350),(751,36876406926329292692013126),(754,1878069770868924493),(766,71637304344289428509073540),(788,77380587606848379209236637),(793,1153054011261837488),(799,626471413245747492231690371241),(810,1927607717301207090),(822,77380587498732848476881044),(825,16106971177),(848,7870515798429769397531877688434732),(849,224308627095628),(862,1031448573777313925),(864,9445872502353861918877),(870,1153060608667254972),(872,12618009843414641926169),(877,7121168344774290382871),(892,945823066384058867567972327468),(893,3449113),(894,216055242866692),(895,2629913),(896,1720442133703827487),(897,213858904293420),(898,222652312633348),(899,3318039),(900,224851335888900),(901,7748447747163028619411),(902,15385147558008749203476),(903,68727597662268),(904,563017029335293981),(905,3547445),(906,62870636653085369849487502),(907,1475820599486753849348),(909,3318025),(910,3350799),(911,3481873),(912,3547409),(913,1585320401255530525),(915,3252503),(916,3172975101312455720964),(917,3514653),(918,3350807),(921,4612068869480053448724),(922,3514649),(923,3547417),(924,3318043),(925,3350811),(926,1085491219885859022),(927,139104663568468),(928,3547421),(929,1085498366040055973),(930,3547423),(933,3219749),(934,3252517),(936,14905478154053432549425),(937,9445872502354197463197),(938,3547433),(939,216057927548972),(940,2324523968508660645906),(941,217707194990636),(942,1801471740275482642),(943,222105241501740),(944,224854020571180),(945,213861052039244),(948,216060075294796),(949,220458121805900),(950,222657145061452),(952,1873533183275270176),(953,218254266122244),(955,15301812265),(956,1531332181376016466),(957,131957436063918),(960,3350847),(961,1085494518890045575),(967,3547457),(968,3252549),(969,1153054011731837135),(970,3219781),(971,3252551),(972,3318085),(974,3252585),(975,3318087),(977,124826092304153396034289690),(978,1878068121400131634),(979,85768417288277),(980,3318109),(981,3318111),(982,117111210000518),(983,1139534415078260870),(984,127008492937429),(986,86867257270295),(987,4612100396326377136148),(988,1121526064957112516),(990,255041944848937734465030078468),(992,12544348967910376710164),(993,10330415389651463372805),(994,29319919473864323226796049),(995,1134992872366907445),(996,762589200042650530362150666244),(997,29017651170518961356374044),(999,4259611131750634587579138637105937489582194716),(1000,762589200042650530363560067078),(1002,12544348967910376710169),(1003,125908377272456),(1004,1085493419378909320),(1008,2891897),(1009,73752924623179625616556165),(1010,3514721),(1011,1085493419378417797),(1013,37782068102212808392048669),(1014,3416421),(1018,42540427911503350046291045257693175964),(1022,10603978839),(1025,633901773896676373164203933900),(1028,3481969),(1029,77380587588826834210037908),(1030,544971293066526751),(1031,544971292596756509),(1032,16107995257),(1035,3121529),(1036,79167052046361),(1040,1080989269122555988),(1041,131956831363173),(1043,1013431426824650909),(1044,810733703222796349),(1048,1878069769794920477),(1049,9445818456959444811983),(1051,9445746396615688159391),(1058,1026906485068455964),(1095,1026913084621398046),(1096,6641539518845151330325),(1111,963862685744357416),(1112,1035951070872805472),(1113,126459139391609),(1114,9445872497403442348204),(1115,131952670613607),(1116,540494084604166168),(1119,4612068869479717904404),(1120,139104663273524),(1123,1035953270701367348),(1172,12618036870511105556559),(1173,16108011641),(1174,15301664809),(1175,210015110283326),(1176,1540282755446382614),(1177,1585320401323024416),(1178,210013029818430),(1179,10268852361),(1180,1265563178176659478),(1181,11363577188362316300313),(1182,3383639),(1183,3416445),(1184,14056855885013754445856),(1185,4612172460519766851664),(1186,37783433323428041827393568),(1187,37783101291024319976538160),(1188,28412966877236173258014740),(1189,1265563178176757782),(1190,1540282755446104086),(1191,959353042293014660),(1192,1031445275242373253),(1193,15301746791),(1194,12544348973408069525524),(1195,3383679),(1196,3137917),(1197,4612100397426224365599),(1198,87421443301508),(1199,62870599741582824055120008),(1200,1098995421160833157),(1201,117112082702469),(1202,11363464594523139842073),(1203,1720443784716410974),(1204,1153054010859307228),(1205,194071185047614),(1206,8744567407048492089396),(1207,9445872512251077689564),(1208,1099005318040723589),(1209,544983388029968409),(1210,279805582186631672750512873504),(1211,3468402264857574031380),(1212,66497856775239681491239059),(1213,1720443783642357791),(1214,9076811512392852299974),(1215,1441187618040832017),(1216,4058720597062372016160),(1217,139104932995287),(1218,140754200477909),(1219,176479804309566),(1220,3449141),(1221,15348127970173423058976),(1222,7932847631706153353351),(1223,3416405),(1224,9335151509363718848605),(1225,9335151512112766689493),(1226,544971293066657824),(1227,12953264168),(1228,10268180520),(1229,4295295000),(1230,29319919527919614859722784),(1231,29319919527907518889558048),(1232,28412155116929533650141204),(1233,19647332235247982129446932),(1234,127008023134358),(1235,210015110414430),(1236,3449173),(1237,1040445326530781329),(1238,14094852763866106617878),(1239,9445872513898734166197),(1240,9076838540037124858021),(1241,1589803657367797780),(1242,99510097608728),(1243,1099002018432434381),(1244,210015110414398),(1245,1121528813467713696),(1246,122060220391559),(1247,3137857),(1248,3407993),(1249,2531449),(1250,1035911485299433496),(1251,544971293200875552),(1252,1035953273654157408),(1253,132506252263560),(1254,4612077867332318527519),(1255,1035920283473485848),(1256,1108009218089869510),(1257,120960574922900),(1258,1153054010859290784),(1259,125909249466501),(1260,9445872508951536042172),(1261,3320765255823988736044),(1262,117110136283270),(1263,3088693),(1264,1139531666433941652),(1265,9445872513898734067869),(1267,1585320400987488288),(1268,1139543212245655728),(1269,1139527817807241364),(1270,121510330744989),(1271,10268082216),(1272,13758939272),(1273,3416373),(1274,11342651512),(1275,1153060607593439420),(1276,9445872508950931939516),(1278,1531271707766587412),(1279,114362498097287),(1280,1108003719927292039),(1281,1080989265096024088),(1282,4058707070319363227680),(1283,3514709),(1284,9297843613625530097688),(1285,725163659088871452),(1286,3136320334185749331972),(1287,544983389372448788),(1288,1098999269652856979),(1289,1013428126947205270),(1290,210013231210558),(1291,210013029646387),(1292,1139534415481462938),(1293,9445872500154973159629),(1294,1153054011597578447),(1295,139103053660317),(1296,1531270607113969684),(1297,77379554490089513994674333),(1298,131407076188334),(1299,1080947481573646360),(1300,9445818464105330745541),(1301,1837521980522930254),(1302,9445746390018014355616),(1303,9445872508950126370985),(1304,3121461),(1305,131957435981998),(1306,563017031751532604),(1307,1391681012522254396),(1308,37783433282875301464145940),(1309,1711436584387518493),(1310,130306960736462),(1311,117111746961556),(1312,1540284404713799750),(1313,4095641104608263618604),(1314,959350843269759108),(1315,117108257235078),(1316,716156463458975889),(1317,169882935853116),(1318,208915598639164),(1319,6491004971315137158778943844130876),(1320,13154000905),(1321,208915598770236),(1322,138555311251631),(1323,76473450461726246408888477),(1324,16711360564),(1325,16710533144),(1326,8191075032088595030158),(1327,3121473),(1328,4612100385331395133472),(1329,10330613552982870114321),(1330,1139536614974136489),(1331,117112150016204),(1332,74357940935341591244529842),(1333,131956832239657),(1334,1387154318989631508),(1335,549702807101422341259813699608),(1336,33854018585810625662386222),(1337,1080987062784229417),(1338,3137879),(1339,15385134050507730640915),(1340,31133160660864922755940356),(1341,1711498158918287452),(1342,76171329727819428086251716),(1343,37783433305411993916112928),(1344,37783433305410893599178784),(1345,3689754181594427990020),(1346,1139531116677685405),(1347,18438258778621570254422020),(1348,1153045214430601376),(1349,4501442454832206561312),(1350,1724931989905834064),(1351,3121495),(1352,3514711),(1353,1153060607928934560),(1354,4612122915425703477313),(1355,208915598770268),(1356,76473634987712128990462130),(1357,1026943868463743017),(1358,140754200461543),(1359,140754200477925),(1360,131956697178221),(1361,4612235510912603635741),(1362,77380550699847784177729740),(1363,9445818456959444705440),(1364,37783433354935644885319712),(1365,37783433354935644281241632),(1366,14020088513050473668653),(1367,73753182891143742128226472),(1368,9445746393866908729503),(1369,12987016787982039646225),(1370,9445746390018416705693),(1371,3136185199805092503558),(1372,9445746396066401747101),(1373,4949474988139360190908788021829652),(1374,1531291499445788692),(1375,13909259409475521249300),(1376,77380550699847784177467564),(1377,14020088513049668583493),(1378,10330613552982870097937),(1379,117658348167263),(1380,1873550777609060432),(1381,4612100396326712680473),(1382,201764276387884),(1383,702645111263600673),(1384,1261096416483418132),(1385,14020088513049064480837),(1386,1531305793096949828),(1387,1040433780048076967),(1388,4949474988137773599761320382996509),(1389,1837530776884428881),(1390,37783433354950489835978772),(1391,114860497212369227316109332),(1392,217709342736460),(1393,33853944789819434383802372),(1394,132504439890055),(1395,1711436584052219964),(1396,15385147558010427047996),(1397,15384967400829044949012),(1398,11363577184513824161817),(1399,959382182505652377),(1400,56494461720635688689786308427396980797),(1401,27808430166941764950343700),(1402,213856219611140),(1403,1108018014988288207),(1404,945823066051981443245023961132),(1405,12986944728738130296861),(1406,14020088513050473963580),(1407,1139528917520195737),(1408,37783433305411992103944221),(1409,42540367064263657467487033707698839709),(1410,1108012517093662791),(1411,9445872513900143747260),(1412,1108012517093875847),(1413,15384967400829514850324),(1414,968391031027835033),(1415,1153054011731746992),(1416,1067447680156934276),(1417,131956697530489),(1418,7674638255619302375569),(1419,127007552766087),(1420,4612077876679308206105),(1421,8781650092015765151889),(1422,4612077878328240087065),(1423,1099010815599329485),(1424,139101174472878),(1425,1117019159479066665),(1426,1108016365720871110),(1427,1085494518889906311),(1428,1720443782971269151),(1429,544971292261220383),(1430,138548934615101),(1431,1720443782971244575),(1432,1080949679388434460),(1433,140754200223957),(1434,1080969470463705129),(1435,716152614832693380),(1436,4612122919274463871008),(1437,9003002017000365400221),(1438,1585320401255964704),(1439,12986944727088862855199),(1440,10330559504839942021139),(1441,29319919527918514005606420),(1442,9445872510600199241915),(1443,9298240002965606924421),(1444,11806208974138261053457),(1445,936862535100989575),(1446,139102516822221),(1447,1004420928229703839),(1448,122609976574111),(1449,7674638256169058181253),(1450,12987016787981905797152),(1451,210013029621791),(1452,9445746396615687790749),(1453,1711436585461653564),(1454,968387732626989206),(1455,1711436584052031547),(1456,229256563884124),(1457,1711436585461653596),(1458,118208171532420),(1459,210014908588079),(1460,210013029539887),(1461,114859759342597481028755488),(1462,1711436584052072507),(1463,841829755485587614731245502468),(1464,544953148775759880),(1465,1035953268821663768),(1466,141295566585920),(1467,2515249074903823188992562502352900),(1468,210013029670971),(1469,990910127668887580),(1470,130857387704535),(1471,14094897806459651350560),(1472,1441220604597854240),(1473,114362498031751),(1474,12544200348019135275027),(1475,544988887400054815),(1476,127008023158934),(1477,1441187618108071968),(1478,106114751266832),(1479,1720442134375030846),(1480,12544240884268098854917),(1481,210014103388219),(1482,623995532539951397781544075412),(1483,1035911483957256216),(1484,33853944789827131569438764),(1485,208919893876828),(1486,14020088513050138124341),(1487,1035953273653952553),(1488,4501428928088392564768),(1489,1531274456948449348),(1490,19647332235236435579551764),(1491,968386083359547524),(1492,1026913084218744856),(1493,210022760923230),(1494,10330568530181138620436),(1495,127008023117960),(1496,16175022289),(1497,1697910392141512736),(1498,6896328780477671077391603794493444),(1499,1026937277233332422),(1500,4612122919274463854624),(1501,222657614962764),(1502,217709812637772),(1503,15436906537),(1504,15435866153),(1505,15827743312241110491157),(1506,12987070831177568526368),(1507,12987070831176427241489),(1508,12986944723789791100945),(1509,12987070831177568362525),(1510,132504104681649),(1511,138544975421525),(1512,119861197504711),(1513,118211795656837),(1514,9335137992516516233392),(1515,1715907196182986784),(1516,1108003719927685279),(1517,9076766473644376473732),(1518,9002970490152766840979),(1519,981902929958150280),(1520,1026937276561686660),(1521,8117526753722108256404),(1522,9076838540037124849798),(1523,1945608371512672288),(1524,1139547611298930919),(1525,29319919527918515347783700),(1526,139104932995303),(1527,1040453574142902404),(1528,4501501003276764282912),(1529,12986944728738130567197),(1530,1153045214564835488),(1531,1153045213557817503),(1532,1139534415078654100),(1533,9445872513900143747292),(1534,114856402354971225879183420),(1535,1085493418036592804),(1536,29319919527919614859411478),(1537,633901771793495298795885068312),(1539,9003096601389706944685),(1540,1121527164602957921),(1542,1099008066954502308),(1543,1121526065091354820),(1544,1108003720128938134),(1545,3689691127350883926025),(1546,1720437186371412047),(1547,1098999269787607236),(1548,1099004217925476562),(1549,1153054011597529264),(1550,4612122917624860639254),(1551,68727597809726),(1552,1153054010859307168),(1553,9445818463005819134127),(1554,75566940623003906559590578),(1555,1098999269653364869),(1556,1121517267790217349),(1557,10330613559580208341014),(1558,9076883578784056729766),(1559,120960574529669),(1560,1013431976714305681),(1561,1085491220154384544),(1562,139104932913377),(1563,130857387729111),(1564,74960485176567217425399956),(1565,125908377288852),(1566,11363577191111095369757),(1567,5192923329947888922090038879420584),(1568,544983389372465174),(1569,1067452079008948356),(1570,9445872506202152771741),(1571,77380587633871626241056925),(1572,127008023019656),(1573,9335178530960543547549),(1574,13960249415),(1575,14647165178680061501444),(1576,127008962683044),(1577,129757741752484),(1578,1139534415078768788),(1579,140754468937943),(1580,1108003719927685270),(1581,1121518367436087446),(1582,139104933036257),(1583,16107118633),(1584,1098995421161300116),(1585,761199605617926181),(1586,140754200355045),(1587,77379554490089513994952861),(1588,1013427027905642644),(1589,1108007568553951367),(1590,1080994217999245484),(1591,1121518367436087431),(1592,9187519004481194483847),(1593,1121523315976626344),(1594,1121530463808921815),(1595,1139543212245663908),(1596,9445746397716004724893),(1597,77380587521261843408060575),(1598,139102651064525),(1599,12987016787982039588881),(1600,132505044287624),(1601,118211392823431),(1602,12986944728738600050713),(1603,127006747459719),(1604,9335065933273747693721),(1605,123709487833223),(1606,9003024534998502056084),(1607,1013431976714674336),(1608,1031448024155627655),(1609,2302073),(1610,1441187618913247257),(1611,9445818463005819019433),(1612,125908847075476),(1613,1031445275242569881),(1614,125359158239381),(1615,125908376780947),(1616,1099005318040944804),(1617,1013430876330262687),(1618,1878034033519509524),(1619,1153060607123661005),(1620,16107503737),(1621,68725181423645),(1622,15680241429891399680048),(1623,127008022667411),(1624,1121523316177952936),(1625,9187469458837173674137),(1626,62871706577752443885592712),(1627,1153054009650970799),(1628,9445872508951535820988),(1629,1099008066954502340),(1630,1099008066954502357),(1631,125908377272518),(1632,1085493418707820751),(1633,129757741613093),(1634,9445818463005751771311),(1635,7933032305682778628231),(1636,990910129817165977),(1637,125908847091925),(1638,1108007568822427798),(1639,1099008066820137156),(1640,131407076245681),(1641,8449559153044570308740),(1642,132506252247176),(1643,125908376821907),(1644,1035953266204901417),(1645,114362364010649),(1646,1085491218409136281),(1647,1008928925903593630),(1648,9335178535360133562461),(1649,98967322140813),(1650,96718677692073663508422681),(1651,633898146307475206246034358448),(1652,8301958157414907936913),(1655,1076486769141743812),(1656,1121517267924459668),(1657,4612181467719021535264),(1658,73753182900152591254454440),(1659,15385147560759206117436),(1660,15101280465),(1661,124809670992077),(1662,1468229559052197894),(1663,544953148775776276),(1664,15435964457),(1665,127006948868228),(1666,125908511531156),(1667,125908377297060),(1668,1720443784515035223),(1669,869283245211238428),(1670,10330307299411780313096),(1671,103366625956788304536084501),(1672,1720506457684451415),(1673,1031445275242807444),(1674,1108012517094113415),(1675,1108012517094137991),(1676,9003042556543770403012),(1677,1035951067181613097),(1679,12987016787981436035104),(1680,1585320401323090000),(1681,761196308224721044),(1682,1153045214430617760),(1683,1441187618913255455),(1684,30224768984008543076139012),(1685,12986944727638753157145),(1686,945892588104166460805685567520),(1687,9335092955968338321493),(1688,9445818463007295275182),(1690,125908847075538),(1691,11363649242107861958661),(1692,1153045214430232721),(1693,945862663575195233759448121438),(1694,12617996332616565071891),(1695,9445746396615688183967),(1697,15385147574503101579341),(1698,122060220211335),(1699,127008694296791),(1700,210014103625815),(1701,14094852763865636397081),(1702,3763487110841554223108),(1703,1153045214430617759),(1704,3505273228957730586668),(1705,11363577188362718978073),(1706,633901773896676373163666931885),(1707,1022438075987951764),(1708,10330568530181138620424),(1709,14020088499304699273269),(1710,16712130662),(1712,15436906617),(1713,191870819483724),(1715,8744747577974843482260),(1716,9445800424966601416864),(1717,28412966877236173660692500),(1719,864795044384989340),(1720,1040455773166313607),(1721,1783478785128718412),(1722,13503521126143398363185),(1723,1067476821644779680),(1724,120960574496901),(1725,990909029970133125),(1726,1540278906819698713),(1727,3763541157889266212870),(1728,1860055373164896318),(1729,7748189990480797316849609201778719),(1730,10330559516384411435016),(1731,77380587521253593982959646),(1732,95668787273879),(1733,851246854388973600),(1734,9003074083391570059433),(1735,1842007985816510510),(1736,132505580740743),(1737,4612122914324849532953),(1739,11806353092076257017881),(1740,30225285519868054475153412),(1741,1711436585126027349),(1742,12617996332616766447641),(1743,309518561313305554164793163820),(1745,1387177408666705956),(1746,1720442134777831503),(1747,33853944789819433645621292),(1748,11363577188362316185625),(1750,210014103412795),(1751,6896247072203837657441439016075268),(1752,1842020078028251140),(1754,887275652884635668),(1755,9445746397716004733073),(1756,222105711403052),(1757,15385147574503235821645),(1758,1139540463197888669),(1759,33551012273072582468943916),(1761,8191250673024489439367),(1762,10330568516986596392967),(1765,1012738319093439253095324467204),(1767,122113313990047287262707730),(1768,210015110160455),(1769,14094852772111974023247),(1770,1540278906820091974),(1772,136349642825769),(1773,563016479982395452),(1774,14020088513049668362285),(1775,33248928320056223494045713),(1776,105011750051950),(1779,93091900287288364071419924),(1780,93091014645392451370721300),(1781,1842018978516606982),(1782,11363649248705133256724),(1783,105565935485101),(1784,132506252263620),(1787,210013029638203),(1788,9445818456959310078105),(1789,139100905013276),(1791,1783494178157273166),(1792,10603733055),(1793,1139543212245418148),(1795,6247616059698279057990599152410644),(1797,1040457421158785193),(1798,1157564208629153856),(1800,2662693),(1801,1319609671501783044),(1803,141304223629408),(1804,76473007717332334281031812),(1806,88521223381022),(1807,9003096601389706879145),(1808,83568588398613),(1809,98966247743509),(1810,14020088505352482988085),(1811,114859316620739711664037924),(1812,1819489987679658030),(1813,1085491218543354009),(1814,8855247886883912065045),(1815,810733705034899477),(1816,10330320810210796642311),(1817,132503634845865),(1818,626464157218668824716580651153),(1819,1013398437381013534),(1820,106113677393950),(1821,85772108210197),(1822,8458012418423302845925057982775302),(1824,5192893615155299808382027172421801),(1825,1720442135448633391),(1826,11363685274753373192237),(1827,1000371018179327175831755169845),(1828,14905532228038575005740),(1829,63478060952963170955203656505872597052),(1830,1157557610485874752),(1831,14094753691269427855407),(1832,9445872508951536042180),(1833,633891798266001797567702925336),(1834,8301796027828255506580),(1835,6247705145132758223095811149037572),(1836,633898145016036473604085645471),(1837,74357793383910846921818278),(1839,1013432526336262303),(1840,77380144848943670346776751),(1842,9335178533710396661980),(1844,123709890871453),(1845,1927609368179474524),(1847,9445818456957498237081),(1848,132506520756388),(1849,74357830277398993468489897),(1850,139103322218702),(1852,1035945575193837702),(1853,127004733988935),(1854,126033652911562739270451205),(1855,135805055565988),(1857,37782363340203724858834988),(1858,1387212592636002324),(1859,4612194978517433884692),(1860,12987016787981905371153),(1861,9445818456959310471328),(1862,77380587633871626240901277),(1864,66499000473372251483439244),(1866,8458012418423302814398211323740166),(1870,62871780364728738858016904),(1871,6247705145133200958469876819853316),(1875,1013432525530955935),(1876,9335137994716412084388),(1877,8117288054694178029629),(1880,11363464594521126412293),(1882,12987016787982039916561),(1886,1153045213557817374),(1887,16711688244),(1888,1950091627557322772),(1890,132506654990502),(1892,12544240880419606929428),(1893,7674633757517434577041),(1894,9335137999112310874271),(1896,16711688232),(1900,9076838540037124710535),(1901,1108012517093990535),(1903,1117018059967438951),(1904,6896266878942124191754822730432516),(1906,1139537714687279268)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2683743,get4 s2683743 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2683743 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b2a119c8230555 0x2042155c6690cb6 0x232226dc02f0242 0x24aa411c8cb0b92) (w 0x232e090802f1a5e 0xf46dc879f0785 0x14ec49884ab142e 0xb7419387cf07e2)) (q (w 0x100c65081ff05be 0x283c249839f11b6 0x157c09084750d5e 0x263c40f87131196) (w 0x204c4ab893d102a 0x19fc56c85a90d2a 0xbc02d84db0b0a 0x12b24f2ce230f9f))) (q (q (w 0x395408a895d0ffa 0x11d44f2887b12e2 0x1a54409893d1196 0x161433f8ad90452) (w 0x1f3c066805b09b6 0x48449588bd005e 0x36d4705405b805e 0x8a426d805b005e)) (q (w 0x1ff6039886e8f9f 0xb440068ad71a29 0xbac4b88667059e 0x84433f8e3b06ae) (w 0x16c066858514ca 0xbcc3e7822909b6 0x484495805b0452 0x1b7434c405b805e)))) (q (q (q (w 0x8a636e89848243 0x1be226dc94b0285 0x232e32687cf96fe 0x63e6dc818f0ebd) (w 0x136e23e811909b5 0x252e18f8327031d 0x47c01b89390285 0xb7c10587c89273)) (q (w 0x132425549e59bda 0x27ee3cf876d19fa 0x12b24a5c7511295 0x27ec2648ad9823e) (w 0x36e41c544c98eda 0x302e36f8984980b 0x2f8a675c3810601 0x386413886bf0056))) (q (q (w 0xeb418b86990f72 0x38640158bf899db 0x33f62c283ad062e 0x1476285851d07f5) (w 0x1a6437086dd1669 0x3dc24189ea966b 0x239c3458b349a2b 0x16c39f86990dc2)) (q (w 0x279a59ac68b19d6 0x279e0a487370fd2 0x2cd42c28ced11a1 0x1a2c02d873f1152) (w 0x31162908c44966b 0x127a675c6150c89 0x33b61db86bd0056 0x2eaa59acb3511b9))))) (q (q (q (q (w 0x1c2456d4bab8c9a 0x11246a68a4108f6 0xc1a56dc5310ad2 0xe72183cb350d26) (w 0x18a61a886290562 0x1b4a59acd2d0ad1 0x4c543433d867a 0x1d441c64a87861a)) (q (w 0x6423a8cdb90716 0x6a203ec07d020e 0x279268ec5510122 0x1c4c194838f0536) (w 0x34543f4887b0f1e 0x111c46b800d0ad2 0xfa41f58c51075e 0x89c092823b046e))) (q (q (w 0xa8403d8262824b 0xda46dc89890bba 0x82c4d082df06da 0x1db443d87091296) (w 0x342628d1507e6 0xea41d783fb11ae 0xfac1f683c7075a 0x112442380710126)) (q (w 0xffc2b48ab3088e 0x3c006407b91b6 0x252c43d87051a2a 0x318c16f42638652) (w 0x14c0498263071e 0x1e3c39b87130292 0x224c092807b0fd2 0x234408a811d023e)))) (q (q (q (w 0x74c26d88db00b6 0x96c0c7407b8a62 0x18ac26482db061a 0x1594212893505ba) (w 0x253425883ff0ad2 0x255c3f489ad095a 0x1cbc39b89f3127a 0x14c403d81430e62)) (q (w 0x74c54e86dd11b6 0x237445e88d5119e 0x16c39f83070b52 0x4961b789a080f7) (w 0x23440c7c68b1815 0x1ee02d807b11ba 0x1ec131c2fb11b9 0x1f842b2407b860e))) (q (q (w 0xa861508db88993 0x17762c282130d79 0x239a315c5cf1139 0x38a44f249898b9e) (w 0xe2c150838e9567 0x152c1d483fa8543 0x11ac2bb8ca307da 0x6b40e78053108e)) (q (w 0x2eb44498143028a 0x144c34a881f0e6e 0x105a605c05b11a2 0x318e2f98b4d0cd6) (w 0x20443718469106e 0x1cdc5d688930d02 0x23442898695103e 0x91c7144d2f80b6)))))) (q (q (q (q (q (w 0x1c143a8c7510542 0x3458480929a67 0x45469a86650906 0x144c69785dd0b0a) (w 0x207c39b8bad1126 0x23444678c0b0d2a 0x295c3fa4bad80b6 0x144c6978bad0dc6)) (q (w 0x1fd6467805b11a2 0x14c43a8844913f5 0x17c14c8d9694af 0x1c1438c8ab31b72) (w 0x34da559cded0dfa 0x74c6f68ab31196 0x232c4c988d69197 0x15a41ff8a5711b6))) (q (q (w 0x1a042d48d2b0a62 0x1c4c3c7805b11a2 0x1f944098957127a 0x47c08c8149103a) (w 0x207c39b81d30286 0x233c3fa88d50d2a 0xc1c03d88bd045e 0x34e440c8d868feb)) (q (w 0x6b428986e70abe 0x1a5440f87370286 0x361a40cc05b11a2 0x1b6c08e86e70abe) (w 0x2a1a40cc55f1032 0xdc16d82dd0506 0x25344d6847d126a 0x51429884ad0962)))) (q (q (q (w 0x68407b8b369197 0xfec24081631a26 0xeb41d183771356 0x1f4408858514ca) (w 0x211c43d8dfb0a42 0x1a040d681d1038e 0x4541c0805b11a2 0x2354465811d1126)) (q (w 0x204c49e89571032 0x1a5440f87370e26 0x285c3bf833c80fb 0xb744fd8df70c9a) (w 0xffc009844905be 0x14c456d85690aca 0x255c49e881f0e26 0x1a5440e87e51026))) (q (q (w 0x311476686288343 0x1f443d86e50a42 0x234434081ad038e 0x232c08e889300b6) (w 0x24f44ab881911aa 0x207c39b87131026 0x2c845a2407d8d2a 0x1914517861504a2)) (q (w 0x68446d8b75057e 0x15a42b2844709c2 0x47c298807d0292 0x2354465811d0232) (w 0x1f943fa83811032 0x1cdc389893d12ae 0x1a5440f8813103a 0x1ec45e88d10d02))))) (q (q (q (q (w 0xc1c2d4805b0d5e 0x1f616482da80f7 0xfb203dc07b10c1 0x311c08641a188d6) (w 0x34d424f866b0906 0xc1e1d686e70a26 0x56219ec0f712f1 0x9541c747f59cb6)) (q (w 0x3a7240cc32705be 0x1a0454e48cb80e2 0x148474649798dc2 0x38dc43e49938d02) (w 0x285e15389949357 0xfea517c66b1a69 0x4f46994a578766 0x2a1e06880df023e))) (q (q (w 0x1484365866b13d5 0xe04340887b1bf6 0x47c09e8ada9567 0x204c49e80d101be) (w 0x2b6e34a881d0fca 0x33406d8ab30609 0x2ace02d88d100f6 0xc1455986e711a9)) (q (w 0x2d1606d887a966f 0x12b45d6c47313d5 0x16a45a288db15b6 0x204c49e86e5019a) (w 0x2cdc46885310d2a 0xc14559807b00b6 0x11ec229430591ba 0x298c25689ad084a)))) (q (q (q (w 0x22f2212c5310962 0x63c46a4305860a 0x12b423984a09567 0x24f433b8ab30a62) (w 0x76c7658e3495b7 0x3ad42b48847088e 0x2a1c298878d0fca 0x233c46a88db1126)) (q (w 0x21ec56d811d027a 0x63c17d80db019a 0x2a1e3d6849e831f 0x1d4438280331a2a) (w 0x21ec46788db03a6 0x3340c787851566 0x1ec06880df01b6 0x21ea0c7c30505f6))) (q (q (w 0x2fa40c74adb8a42 0x19dc03d80db15b6 0xc0402d88d1060a 0x16c468830512f2) (w 0x5941fd407b917a 0x14ec23d84ac82cb 0xc16224876c831f 0x1424bcc07b10c1)) (q (w 0xfec1ea85c10886 0x150c44a40518752 0x29a2e0c5271912 0x203c43d408b8116) (w 0x203c0498892901f 0x3fc0a988dd001a 0xc0c4bc80f30202 0x18c02840938702))))))) (q (q (q (q (q (q (w 0x144c6bc800d044e 0x120c337866517f2 0x24c4bc8c550902 0x2662028c3810606) (w 0xe1a031c979045e 0x349465383fb19fa 0x18c18186e70afe 0x144c34084a902a2)) (q (w 0x32031c05112f2 0x120c5fc81550046 0x7dc467402398aa 0x55458480228127) (w 0x24c62a866f0cca 0x22f44bc805100c6 0x237440788928047 0x40407f800d0252))) (q (q (w 0x25e43d7805181e6 0x102421a83fa80c7 0x19bc76d806282a7 0x25e40288c550cca) (w 0x322446740518046 0x204c49e84ad0a4e 0xedc4054063822a 0x1a54476800d0dce)) (q (w 0x11cc5fc851300c6 0x2372031cc550906 0x12b449e88130d2a 0x11cc03181290b82) (w 0x144c028814b18aa 0x22f4011811512f2 0x144c4ea402391aa 0x203c04940518dc6)))) (q (q (q (w 0x1440f281ef1126 0x8e46e89790046 0x1b3435485f51cb1 0x8c46a40638d96) (w 0x16c4688ab3117a 0x24e07984a08047 0x17b41d68ccf1875 0x120424e41298d02)) (q (w 0x8320a5c6810a16 0x3345d64017802e 0x24f44a682da870f 0x50c398872f13e6) (w 0x202e2f68cf48b83 0x1a0429081dd00c5 0x170606d85c080c7 0x99e2fa82670c85))) (q (q (w 0x203e467832910f5 0x2c1a559c5f907f5 0x1a9c52b4adb8cd2 0xfea59bcbfb1ca2) (w 0x202c4584b458a16 0x12940668e06975b 0x2f347304be98d02 0x8c21a1c3431642)) (q (w 0x331412842319642 0x19a43548a651c66 0x33145904bcd8bda 0x2fc3d74b21857e) (w 0x120433a82d50016 0x1a4634886810d4e 0x157424081510941 0x2f3459b4bf983ca))))) (q (q (q (q (w 0x302e22a8574979b 0x15d2623c0bb0219 0x116c69f4c5588be 0xd561aa88b49913) (w 0x21ea031c35100c5 0x13d42b548b5838e 0xa5e14b838c89eb 0xdfa06cc0d91b61)) (q (w 0x329e25081550906 0xfcc22980590e11 0x36c0a484db1272 0x14c42b483ff0e46) (w 0x25746bc8ca69273 0x174c4544ca79af2 0x36606c8ac4998b 0x2d22662ccc511ad))) (q (q (w 0x333e22989db065a 0x14846534cf59a5a 0x22744428ca781fe 0x74c0e081cd10d6) (w 0x33d267ec681035a 0x1f942b483ff0e46 0x24f440f881d0f1e 0x2de6298895716f2)) (q (w 0x30fa14bc36d052d 0x30fe4ec834f0696 0x191a67ac5ed0d02 0x72c42182c308ba) (w 0x33d4270851d0992 0x22ac62288770a62 0x1472421ccc50bda 0x6bc32143438686)))) (q (q (q (w 0x2c1c34d86d30c0a 0x233c29885ed0686 0xd0e2f68c3e835f 0x1f942b18447035d) (w 0x1a54409881d12ae 0x8f41a184e10a62 0x6be66286811086 0x265422382950c85)) (q (w 0x25740d4423d8ad2 0x10cc22e8841107a 0xacc42341a9886e 0x99c321835b0d82) (w 0x6b40e981d50352 0x1b4c1b28605047a 0x295c29886d70072 0x255c3f28be9076e))) (q (q (w 0x207c409881d0e26 0x17b41c082d70d2a 0x1a9c354869b0cd6 0x6a64ec831d17f6) (w 0x1a042d282e90949 0x17b4453823d875a 0x6a44ec8bfb0cd6 0x202c2e688c885d3)) (q (w 0xba40d489d90d02 0x2fec4ec866b047a 0x73443d41a98bda 0x20743f285310aca) (w 0x6a429084e10d2a 0x9420d4ccc5035e 0xb5c5d641af8566 0xace66281a90d02)))))) (q (q (q (q (q (w 0x19ac159823d1189 0x6a466285ed17f6 0xd1c30b8792847b 0x1a0411e851d175a) (w 0x8f60d48cc50bda 0x276428e8a1d1161 0x33142f681a9047a 0x21640e5883c8353)) (q (w 0xace06682de847b 0xfea0d4c1a91951 0x365a174c3e50792 0x22bc5bc836d16d2) (w 0x207c3c784a90c42 0xd0e0e6881312ae 0x140a21bc44d09e9 0x36422944a59ac6))) (q (q (w 0x15a469683f3084a 0x14c40e3872307fe 0x255c49e8b3481b3 0x20743f28813084b) (w 0x3622d2c6950a07 0x1e2449e89570df6 0xda41b68ccf0f0a 0x15a422982a3138e)) (q (w 0x1f840e985310e46 0xa8e29885a481b3 0x1f841ff40d981b2 0x38622d2c531039a) (w 0x185e1d68c9b1af2 0x19ae36982830c21 0x35fa34dc64b126a 0x1b0625584ad007a)))) (q (q (q (w 0x16142ce86bf0c2d 0x185e34080e7075a 0x1b942f68cbd11d1 0x17542e688db0d02) (w 0x33142af81a91152 0x118c22c83fa8df7 0x306464d8cd28f13 0x1f942b284e11af2)) (q (w 0x329a3c9c3ad103a 0x1a04450888903b2 0x1e4e3c986949017 0x33143408877039a) (w 0x1a043c948438df6 0x32f44434793998a 0x210c2e68793039a 0x33142f686fb0d02))) (q (q (w 0x148407f8c988f27 0x185a3c9ccc50f26 0x157c0d48793116e 0xd0c34a4617998a) (w 0x185c37d885d10ee 0x221c2d280d88687 0xeb42ce858510da 0x1a041a18acf0b9a)) (q (w 0x17b431086170df6 0xd6410c40d9998a 0x355c62581070212 0xeb4701859d0cd2) (w 0x1a042f680d90a42 0x6a434986f7198a 0x14c437d83810abe 0x6a61b986d881b3))))) (q (q (q (q (w 0xd0e43d8681194d 0x336a2d2c6e5192d 0x1ff43eb4617875a 0x19bc1d146fb8276) (w 0x7341a188928f27 0x3443844343835a 0x139c5bb47fd81be 0x15941ff84b1083a)) (q (w 0x113c27a44e78ad2 0x1c6402f84e71ae6 0x4406787730dfa 0x113e22c8e9c819f) (w 0x32273c3ad07cd 0x1227ac06700da 0x4401b80cf08fa 0x51c0a184ad0962))) (q (q (w 0x33e3e18704800b 0x28546a4836d0c21 0x1bf617c80d88c23 0x2c8472984611689) (w 0x300c2f683ad0b4a 0x1abc37286fd0572 0x3642e285c90b52 0x1a542238bb28dfb)) (q (w 0x16a443782330df6 0x52c1fd46fb8b92 0xeb422b84610e33 0x1bf443188e70c2e) (w 0x14c42e280d90df6 0x1bf64bc886c8df7 0x1bee37d80d905f2 0x335c1d68d0307d1)))) (q (q (q (w 0x233a3e1c5dd00e6 0x2d1459b46fb8df6 0x32e42d28b2108c2 0x1abc463896d0b4b) (w 0x210e37285c50b92 0x129432286051a91 0x15941ff8939088e 0x207c39b85030ad2)) (q (w 0x20743f2881312ae 0x1b9442185310d2a 0x36402d86af057e 0x24ac2e4813b00f6) (w 0x236437d813b00f6 0x233c37d813b00f6 0x1bee2d48d608a07 0x3642b484470c2d))) (q (q (w 0x20743f286fb0a62 0x24a421c8610d2a 0xf1c1fd800d0902 0xfac6bc83a9079e) (w 0x159422384e107da 0x236429880730ad2 0x210c37e80d90d02 0x24e34a881d0fca)) (q (w 0x11ec6a485ad1481 0xffc49c84a50dfb 0x1f9429882a31a56 0x207439b893d12ae) (w 0x1abc34a881f1026 0x1884049850300b6 0x23642e488db117a 0x24e049813b00f6)))))))) (q (q (q (q (q (q (q (w 0x358410883ad1c05 0x140e04980d90b52 0x23a2421c22f1369 0xbb4467485d85da) (w 0x221e04980d910ef 0x24c06c82f310c1 0x1a6c30886c0915f 0xffc08f89fb100a)) (q (w 0x1f9469580050ad2 0x207439b893d12ae 0x14c434a881f1026 0x140c44388af0546) (w 0x8bc02d86af0c42 0x1604982d701b2 0x21742e482ed11d5 0x140e1088c508547))) (q (q (w 0x289c43642a38546 0x24ac28188108c23 0x1606c8093000a 0x24e47485c511cd) (w 0x17b44308c451169 0x233c5ba8d6105f2 0x188400280d90d5e 0x210c4cc89788d37)) (q (w 0x201634d80d9045e 0x201409d887700f5 0x218234dc0d90d36 0x1a6c0e081d30686) (w 0x1e4c5a64343800a 0x52c1f4843107f6 0xeb434080730c2e 0x1e4e1a1892a8d37)))) (q (q (q (w 0x25e2402c3431021 0x1e4c40282a30f86 0x1842151c34301b2 0x202a308c2330d36) (w 0x7040e68cfd0b9e 0xa8c0e986110f86 0x1e4e06c8343000a 0x1e4c4bc85031405)) (q (w 0xd0c15181d30c22 0x33aa002c0d9000a 0x128206cc355055e 0x3a12151c48301f2) (w 0x1a046ab86cf019a 0x172447443438cd2 0x1724428450391d6 0xb2c08f8d288d9f))) (q (q (w 0xb6c0a1881905be 0x1cdc3c7832901b6 0x1e4e34a881f0e26 0x36c3c98eb10291) (w 0x207c38987370652 0x262447547938d2a 0x1f0c1088978900b 0x32dc2ae47c398a2)) (q (w 0x26bc15881eb0d4e 0x210e00288b09017 0x210c2898a2f082d 0x210e34088b30bda) (w 0x2176289868118c5 0xf8a43bc10119a5 0x22da443c3ed008a 0x210e42180e71086))))) (q (q (q (q (w 0x1572457c0051391 0x12a4118824f0d22 0x144c2c386930d02 0xbb4348c43f03d6) (w 0xafc4b489d5161e 0x144c0028e0d1086 0x22ce1198093115e 0x22d64b481831c55)) (q (w 0x38ac45a83c917f1 0x1b8c289868112d2 0x8cc15c88b580a2 0xae642184a9115e) (w 0x21742348d4f18f5 0x2272457c6e30a26 0x27242e288af12e6 0xae615c88b3000a))) (q (q (w 0x22be08f83c10961 0x30c2459c47d1a79 0x7143c948c783e2 0xae615c82328f27) (w 0x1b8c2898bcd1cc9 0x232434d88689193 0x341c69a48c98c22 0x210c00288c8926b)) (q (w 0x38342d248c98572 0xd0a2d2c8e50bda 0x220c40f85210e26 0x84446287930d2a) (w 0xeb42ce8e0303fe 0x172448785ed0b4a 0x162411780050d02 0xc1c10989348687)))) (q (q (q (w 0x169612083ec860f 0x13d4462ccf907d9 0xeb469a814b0906 0x23241a1851309eb) (w 0x184215cc8430572 0x210c254886d116a 0xd0e15c8005121a 0x2754587880b0d21)) (q (w 0x8cc15f823112d2 0x144c42186810952 0x1415c890d0dce 0x8c417683068463) (w 0x243428988430d02 0xd0c09d80050572 0x227c6448ea68463 0x1b8c4b4885d12e6))) (q (q (w 0x1448685130466 0xae411888e90686 0xae4486851309ea 0x8c118c0051086) (w 0x1446a4023800a 0x38ac21c8bf8800b 0x1a04371805112d2 0x199468b40518a26)) (q (w 0x93c1aa42b98cde 0x1b8c23480d8860f 0xd0e173824481b3 0x1eba06cc51301b1) (w 0x35e45898783148a 0x12a402844f58a26 0x8c4002897909ea 0x202c18440519022)))))) (q (q (q (q (q (w 0x1b8c4ea896906aa 0x144c3498b1309ea 0x14254805101b2 0x912028c8110462) (w 0x94458485a7050e 0xb44167800d15ae 0xf3c1f140d98cce 0x52c07c800d19f2)) (q (w 0x85c002851317c6 0x16743e185fb0046 0x1442c28c51075a 0x1d92002c6810462) (w 0x2aa2011c2a90e06 0x11fc25c40518656 0xd563098b248463 0x12e227ac6ef18cd))) (q (q (w 0x25645ce45a78cba 0x6e41b780508c23 0x1a46536849280a3 0x27cc4c784e1063a) (w 0x1ebe07181428ecb 0x1f0e27b833714fd 0x187c3a1480b838e 0x210e12583f508c2)) (q (w 0x2e7242ec5f10431 0x14142bb48b58bb2 0x21dc24e48c98a96 0x92c6f74877893e) (w 0x16145ce85d9155e 0x251c3c388d9127e 0xa9434e83650712 0x24d645485d111ae)))) (q (q (q (w 0x340243bc3ad10ed 0x125c1cf85a30b0a 0x30f416f865303fe 0x12244178a070e26) (w 0x21ec27e8171149a 0x168249cc5d111ae 0x29c1db80270632 0x3474048814f12ba)) (q (w 0x1e3c1c781c9108e 0x15c452683fb105e 0x21dc27085050a22 0x1f1c0f2893911a2) (w 0x174446b82a510f6 0x9e45488df11b6 0x4040798c710019 0x23642708cf10b0a))) (q (q (w 0x251c53088d311a2 0x6cc1b789cd0fd6 0x235c49a80271126 0x1ba446d82a50ba2) (w 0x22a443d88df11aa 0xbdc34b82ff05fa 0x224a013ca590f8e 0x9c52c87c70072)) (q (w 0x16dc027822a814f 0x198c53e43b78b72 0x5f40b547eb8cae 0x5ae0cf80c30626) (w 0x9d4138817b0061 0xf6c1ef800d049a 0x19fc25c8c6b0bfe 0x5ac36586cd0cae))))) (q (q (q (q (w 0x32018c0c3033e 0x11a4645822113ae 0x11a469a822082d7 0xd6a0bdc5070d4e) (w 0x198c3658d5502d6 0x59c0b48ccd0cae 0xfdc2428a190062 0x15e40f581df0d4e)) (q (w 0x5ae283857508d2 0x1cfc43bc48102f5 0x5ac483493591f6 0x141c2ba893500b6) (w 0x24d634688d282d7 0x19dc2348221153e 0x25b635385071273 0x2a7c332817b11a1))) (q (q (w 0x25b401784690442 0x15d4353816b0cee 0x362c365402f8a0e 0x2304194899482d7) (w 0x11a447c82a702d6 0x1443f88e11096 0x5ae28386a700b6 0x24120bdc68110ed)) (q (w 0x85c0064877942e 0xf6c6668e7f1183 0x21324b6cc8b0976 0x8844b688e310ee) (w 0x6b4017816b08d2 0x59c18e857503d2 0x77c0b4835b033e 0x1b1c139857903d6)))) (q (q (q (w 0x5a635385070d96 0x2134139c46910ed 0xc740b48a1911c6 0xbc0b586a70d96) (w 0x7a40d681df03d6 0x5a628385750af2 0x2134461832904e5 0x67c25e88e31102)) (q (w 0x195c32e868309be 0x7a4017816b02d2 0x15d435381df03d6 0xbe2838579035a) (w 0x5a648085cf1209 0x137c0b480311999 0xfdc40186570cba 0x21da0b4c6a700b6))) (q (q (w 0x1b2c18e817d1432 0x6b435381690cfe 0x11ac0fd846900b6 0x141c2bc83810aea) (w 0xb8c1ad402f805e 0x8846aa83130b46 0x195c33183db0d96 0x286401884bd0976)) (q (w 0x11a435383f7090a 0x141c2bc81ef0aea 0x5a62e789008063 0x16c469416b8cfe) (w 0xe04017803102fb 0x24140b586ca805f 0x15e447183970d4e 0x24aa018c05b0a0e))))))) (q (q (q (q (q (q (w 0xc46a3857508d2 0x141c2ba8469005e 0x11ac3678852805f 0x21346a3857508d2) (w 0x141c2ba846b005e 0x24e446e402f80b6 0x16c28385750d4e 0x5ec468402f805e)) (q (w 0xbe01785070aea 0xfcc08b811b0e11 0x5ae0dc880c8063 0x5ee32982cb1c79) (w 0x36da110c5d51209 0x6e4420427383d2 0x6dc424435b839e 0xba1adc35b112a))) (q (q (w 0xd3c36643db8a92 0x1734456434f8bea 0x172c47b468391ee 0x1b3e1e284b88d8f) (w 0x1c262cf826f155d 0x390a367c54d0d9d 0x15345fa480d86e6 0x213632b896e9083)) (q (w 0xfaa2d3c6570b4d 0x98c45448779a8a 0x210456884c084c7 0x24e628988d09187) (w 0x12ec25f84d50ab1 0x269c73d84aa89ab 0x51c008814292db 0xcbc1918d508023)))) (q (q (q (w 0x52401a8b6e92df 0x1b324c4cb910286 0xf1c1aa46cd8dee 0xcd410049af8d1e) (w 0x276627283f28403 0x124c01a80151419 0x27ee0a181490932 0xa6e14c829b08a5)) (q (w 0x2342506c1d3138d 0xe250cc8d300b6 0xcac01c4a1d8652 0x28be1528946944f) (w 0x269a520c1cf0b65 0x22d42d04a458a4e 0xb7c16d81ff0c9a 0x10240ba48b58656))) (q (q (w 0x14479417587ea 0x1ba454e440980b6 0x168c62187b894db 0x20a45264ad18cf2) (w 0x1f2e20387ca95af 0x323a25ac4b50a8d 0x11e42494b138a32 0x2a22590c0d708f3)) (q (w 0x2eec6dc4a898a22 0x2cd66c08784964b 0x2bec2b5841f13f5 0x205221bc4f1086e) (w 0x24fc56f4b3796c2 0x13bc34a8815131e 0x7ae0f58ab095bf 0x15e23fac68b0fe9))))) (q (q (q (q (w 0x1bc42bc4ab18a0a 0xa9c0e7838e968b 0x11ec29d8ad896c3 0x36c06884ff0e0a) (w 0x2b663d480df01c6 0x176418c8eab0d69 0x2dd6235833a96df 0x1c12509c12b1425)) (q (w 0x18725bbc0d301c2 0x2de62de85b7051a 0x29f25c8c6890939 0x193451a4bad8cf2) (w 0x2f362a68c6a9767 0x27325f1c54918d5 0x346453e49cd8372 0x269a5fac3e317d3))) (q (q (w 0x4042514bf98c12 0x22e030808a8203 0x16ca601c3c7176d 0x24fc71345b383aa) (w 0xeb46694c1993e6 0x154c6664c319876 0x310e23f8268987f 0x1872622c12f187d)) (q (w 0x10e452b4c638496 0x11fc5f784bf099e 0x3b645f24c678d1e 0x1a3c1e8897c98f7) (w 0x323e3018c1a92fb 0x3a2a5eec68917b9 0x9644ca4c978a22 0xcdc16f4c9b84c2)))) (q (q (q (w 0x120c5ee4ca781b6 0x1666324859897bb 0x38c415446498d6a 0x1d5c3828767023e) (w 0xe3c1c5827b0ebe 0x6242ad81908553 0xcc40e4838e8313 0x1d9e2a48ccc8ab7)) (q (w 0x32de22d86e90ae9 0x22d2650c6791941 0x207c40a8713127e 0x32f62a98a56916b) (w 0x402662c3cb1be1 0x14342504101875e 0x336e28a8576999f 0x2482151c6890545))) (q (q (w 0x1a746a14cf58b96 0x1f863f0856a99fb 0x340e1fa83f90a49 0x300a5dcc5311771) (w 0x16dc5bc83f5086a 0x26043168a049a0f 0x26061d98c688c5b 0x19e44db83ad1759)) (q (w 0x552634c6650cc6 0x18247414d1381f6 0x3466097800c9a2f 0x4325b2cb6517dd) (w 0xac430f4d1d800e 0x11d45f542b18c7a 0xd041ce4beb89de 0x34a633d8a9c9a4b)))))) (q (q (q (q (q (w 0x191a695c6eb0d31 0x185456042b18562 0x269a1a0c341069a 0x13c11c434d8c0a) (w 0x31ca2dbc5b70b72 0x1bb417d8a9d0cb6 0x31e06480c69583 0x3264d38b050955)) (q (w 0x2fc25e84d70ce9 0x31433a44d78176 0x128425184d118ce 0x1a3c342847f09ae) (w 0x17bc65d40c58b0a 0xf861f0849e8bdf 0x14e41b780970acd 0x1a340958ccc812f))) (q (q (w 0x319e3468230960b 0x34b62488593152d 0x2eb2494c92913b5 0x2eb661d83ad0cde) (w 0x13c457d85351311 0x14e41b786d895f7 0x6e00d8a829a5f 0x31f41d68bd107c5)) (q (w 0x29260958a489a67 0x34e629c81bb0ad1 0xf2c2c2828d0b79 0xa3630d861d0d1e) (w 0x1b5a30dc3f519bd 0xf24273466b8cd6 0x2ec00644e780ce 0x3212637cc6f18b6)))) (q (q (q (w 0xcbc1ba4c858a72 0x269c1418df713b6 0x1db43bf869d0dae 0x337e3778c968eff) (w 0x137a68ec00b1a39 0x3a42016c49d005a 0x196426f4d3d8a1a 0x350633d849c9a7f)) (q (w 0x11fc6148c6f19e1 0x1f0e34e87c29a87 0x9042de83dd1941 0x16f634585850476) (w 0x15046dc84070ed9 0x269c36a86b50d6e 0x1c4c4ab882f1a92 0x10926a7c69d0ede))) (q (q (w 0x118c04544258a62 0x219c06d88808117 0x37dc1418acc9aab 0x14ec6a4892f0cd6) (w 0x7345804acd8d3a 0x45c08d87729603 0x301e3438c06822f 0x1af646086bd0019)) (q (w 0x2a62460cb370d29 0x295c2ce4a99890a 0x143468e4b378d0a 0x357e24084a3093a) (w 0x295c59b85fd1941 0x104c60745fd8b0a 0x13a426644198832 0x131c53844cd88ee))))) (q (q (q (q (w 0x1b5413f86270852 0x207c3c783890dae 0x2e74203881312ae 0x24fc1958a4d0d3a) (w 0x14441fd4627902a 0x79446446d78a0a 0x359623083ec9ac7 0x10044ed4d6d8752)) (q (w 0xe3c1c586b904f6 0x343235ccb6b16da 0xfdc2ab4b6b81b6 0x1a146124b6d87ea) (w 0xe2412c86b4984b 0xa0c4d34389865e 0xa2c1154d0d925e 0x44c22280470517))) (q (q (w 0x69e0b081a6808f 0x2c12073c8b701cd 0x19fc1d148b78aa6 0x2c162888c548747) (w 0x2f8a62ac6ef1cdd 0x7a45ba4be3890a 0x34ae33c8d2a96eb 0x18a65cc6e51971)) (q (w 0x16143fa40638dca 0x5d620881748feb 0x18a2601c3f51805 0x6c403b46298dca) (w 0x39614d80e480ef 0x25a0d8c68b1a0d 0xeac1f640978382 0x227c2e2889c8537)))) (q (q (q (w 0x24842e2891a9a0f 0x35fe17c8ca89ae7 0x31026c0c5c91241 0x207c39b81451826) (w 0x20544c784930806 0x304e50784750d2a 0xd943b68e430ebd 0x1a742a0816f061e)) (q (w 0x236c74a8e3d034a 0x16c45e87b511be 0x149c08f893f08ea 0x304c05d80bd1b0f) (w 0x2a0c00780030222 0x123408781f30d82 0x204c4ab893d1afe 0x283c4c784930806))) (q (q (w 0x11d434a8815019a 0x2f46c38bf89b17 0xc0888c130176 0x123408781f3001e) (w 0x100c40989571afe 0x13a46c588db141e 0x263c249805b11be 0x11d40668695102a)) (q (w 0x20442c4892b0b52 0x31042118930821f 0x43c1d3879b1b62 0x237c2d484e91b16) (w 0x100c408892b0b12 0x204c4c7893d0926 0x16c34a8a0f102a 0xbb4066899b08ea))))))))) (q (q (q (q (q (q (q (q (w 0x237a087c381045e 0x108c541411180b6 0x310460989310006 0x1e6e34a8813127a) (w 0x195c00683cf1361 0x62c2d0859d02be 0x38f4326831d16de 0x47c08c87b51d2a)) (q (w 0x2d1c0f985850f36 0x21ec45e892b0b12 0x24fc087805b1022 0x125420184e1073e) (w 0xbb408884e90f82 0x218423a898f0926 0xbb46bf8e231afe 0x22d2087cca91382))) (q (q (w 0x1a54071815f9b6a 0x57e0af8694916b 0x389460c85d91985 0xcac49f839f091e) (w 0x6241368190891f 0x359c0c4426d99c6 0x13845a241898632 0x24c41cf85270922)) (q (w 0x11d46918115095e 0x204c49e8815131e 0x1a4c02d810f0d2a 0x360449249b19952) (w 0x208c119815f168b 0xe7c1f483cf0a06 0x3bc07d8a0f001a 0x43c17989b1019a)))) (q (q (q (w 0x3be654807300b6 0x1244691839f095d 0x11d43e084fd019a 0x204c49e8815131e) (w 0x21e207dcca90d2a 0xbcc46644af85e6 0x32a402d84af01f6 0x20c443d40fb81de)) (q (w 0x1a5440a80fb11be 0x27ba077c0ef00b6 0x8bc34a88151062 0x1f1c50b40fb9952) (w 0x21f444484af03ea 0x237a0fac1ef035a 0x43c07781f501f6 0x233a077cca900b6))) (q (q (w 0x3bc0888e2102be 0x47c3cd40fb821e 0x283c201859502f6 0x2b2c6ed82df05b6) (w 0x2014501832b01c6 0x205440f871301f6 0x43c07781110d2a 0x211c139889281f7)) (q (w 0x35640a381cf0de2 0x138427c8bb5006e 0x283c24880e101a6 0x263c40f873708ea) (w 0x24c42118527102a 0x310434a8813127a 0x22f20bdc05b0d26 0x16240bd839f1c16))))) (q (q (q (q (w 0x3ec6548111119e 0x43e495810f1022 0x77c06684e11acd 0x21ec50784910c02) (w 0x167c1cf83ab0f6a 0x11d434382111c16 0x4443ea892b0b0a 0x16c34a8815131e)) (q (w 0x43c45e88111952 0x3bc43040fb81f6 0x37fc46f40ef81f6 0xefc4c7849101f7) (w 0x16c34a8c41102a 0x3846f58db108ea 0x8bc2eb879d0fee 0x3bc2d485890c42))) (q (q (w 0xe7c5078e0b073e 0xc74529410f9c16 0x2054066893f05d6 0xbcc4398695141e) (w 0xe7c06c85d9021e 0x382c60389d7181a 0x3bc02d86870422 0x150407d40d98b0a)) (q (w 0x263c49e84910956 0xe7c34a88151026 0x16c7158cdd0776 0x1e7443080ef08ea) (w 0x3bc310822f0bae 0x25b207dc5a90b12 0x24f44ab8dff0a82 0x237c34a8813157e)))) (q (q (q (w 0x11d402d88bd01c6 0x8bc2eb879d021f 0x8dc2d485890c42 0x3ec06c80ef03fe) (w 0x24f46ea876882f7 0x131440a88131b76 0x237c1fd86950d3a 0x11d402d83bb078e)) (q (w 0xe7c11d83e683eb 0x7d40718469141e 0x5ec73880d9117a 0x8bc2eb87f301f6) (w 0x16a42c480ef0c42 0x36ec00e83a682f7 0x1a5434e8a0f102a 0x38c0bd810f11be))) (q (q (w 0x1e543ce805b117a 0x188411785d70fe6 0x3642d4858901de 0x7dc61040d981f6) (w 0x6c24940fb8dde 0x342c2bd401b8922 0x2242087c55f0dde 0x2a0a0bdce2f03be)) (q (w 0x57c453885f01da 0x3b64d5817b141e 0x3b20afc96901dd 0x16242af81ad1416) (w 0x1b0429385430aee 0x3642d480ef08d2 0x207c39b869d1b76 0x13a42708813127a)))))) (q (q (q (q (q (w 0x20544c7849109fa 0x32ea076c4750d2a 0x1b0432b8d9b0bb2 0x374c2c285a90192) (w 0x217465d40c988ea 0x8d20bdc6571cfe 0x9e410f876104ae 0x294c1db85b9061e)) (q (w 0x233a0fac5d90c62 0x1d0c3028c1f1b72 0x7d42d0821904a6 0x57c2eb87a502f6) (w 0x160c007801d002a 0x1db454184e10fe2 0x6c3b183f315c2 0xe7c06485270a76))) (q (q (w 0x3bc234862101da 0x3642c285a90b12 0x207c3aa869d1b76 0x374c40a893f131e) (w 0x1a54409893d12ae 0x13f4087400f88ea 0x14ec2a1801b09c2 0x1de2076c4750a4e)) (q (w 0x3b436080c909d2 0x24f44ab8dd3001e 0x204c6dd898f127e 0x11d434a869d102a) (w 0x16a42c480ef08d2 0x11a007c05b11be 0xeac2f740c9878e 0x2cc5418a0e82bf)))) (q (q (q (w 0xc3c725417b8006 0x1e940bd875d0622 0x1da43b685830ffe 0x18844678ae10ed6) (w 0x207c3c785a901de 0x24f44ab8dd3098a 0x205434e8dbb1026 0x15da0fac4750d2a)) (q (w 0x3b40fa421f9416 0x3bc23484c50d82 0x263c34e8dbb0b52 0x24f44ab8dd3102a) (w 0x7d623a86951026 0x32210fc55f043d 0x1b0429383fb0c26 0x36ec2d480ef08d2))) (q (q (w 0x255c6e988150d3a 0x11d434a8813127a 0x366c1308acc8193 0x374c0fa80c91bb6) (w 0x204c49f893d12ae 0x57c0888695102a 0x11d400782d70d0e 0x16a42c480ef0c42)) (q (w 0x2bc45d1400f81b2 0xfbc2748ddb1b36 0x205449f898f08ea 0x152c51140c98d2a) (w 0x374c00d40d98a12 0x36ec4c7893d12ae 0x13f4293821e83eb 0x6c14484ab09c2))))) (q (q (q (q (w 0x38ac6e988cf0776 0x263c49e895718aa 0x20544098dbb1152 0x236434a869d0b9a) (w 0x11d402d886111be 0x3c2c480ef08d2 0xc2c5214235898a 0xa3c60f838906f6)) (q (w 0x1a740d281a306ca 0x205449f881f0f1e 0x5ec18842738d2a 0x16b42d58c1f0f4a) (w 0x22d413981151882 0x77c0b1810f119e 0x3bc23488930a96 0x374c3b688d90b12))) (q (q (w 0x11d4409893d12ae 0x142434e8dbb098a 0x20544c787d510f6 0x8d402d88df0d2a) (w 0x150c6ce4273801e 0x1a54409893d04e6 0x2ba440a4235846a 0x138427e821e84e7)) (q (w 0x25bc350421f8a86 0x392430787631486 0x1db434a8815127e 0xa3e1c289a68513) (w 0x2d22187c2c11195 0xa2457c4311865e 0xfec18788470622 0x22f40ef82111ce2)))) (q (q (q (w 0x11a44b988b51126 0x21ec40f878f046a 0x255c6e9801b09fa 0x1a746dd8813127a) (w 0x32434a8815131e 0x11d42c480ef0c42 0xd3458742898222 0x11a437782bf01da)) (q (w 0x233c14488d8861f 0x162400788a9061e 0x263c34e8dbb01de 0x24f44ab8dd3102a) (w 0x11d408886951026 0x173446c428990c2 0xa260078289061f 0xa3e0888475051d))) (q (q (w 0x1a544098957127a 0x3bc234821e869b 0x87e29382890222 0xf6420d8cfd0035) (w 0xe7c6f88cd500ca 0x263c1a6821f0922 0x12a434a80c9102a 0x1624077862108ea)) (q (w 0x3e1448111001e 0x1a746e98dbb0035 0x16240648475043e 0x20544c780ef0c42) (w 0x1a544098957127a 0x106c360421f8222 0xeac24883fb09f2 0x12ac1dd8df1073e))))))) (q (q (q (q (q (q (w 0x204c4c7893d043e 0x11d434a80c9102a 0x8d42c480ef0c42 0x3584007c00f0222) (w 0x180c125861e843f 0x5141cf813e846b 0x1a5440f8737141e 0x2e8a09fcc410776)) (q (w 0x13a46cd80c90b26 0x1a5440a893f131e 0x395417981708193 0x31045078115019a) (w 0x38ac66e83bb073e 0x179c6dc428981de 0x205449f8627173a 0xa2443042f38d3a))) (q (q (w 0x24fc4c78d2c8513 0x138400dc01b069b 0x150c44781e50aee 0x374c6dd86c10a4e) (w 0x188423a80c90d3a 0x16a400780ef08d2 0x24f440a898f043e 0x79634a881312ae)) (q (w 0xdee48d85d31175 0x16c1448ba903ca 0x28a455241e5801e 0xe741bb855c8513) (w 0xfdc0f9834109ea 0xd0632384150bee 0x263c0f287d50221 0x237a1c2c695102a)))) (q (q (q (w 0xe766b48365183e 0xd040878a451119 0x12a41ce8603082a 0x11a4323800f00b6) (w 0xe14685821f0c66 0xafc58786051a96 0x24f40f280ef0dde 0x157c34a881312ae)) (q (w 0x43c270834c8683 0x1b04293854301da 0x1f5434e8dd31b76 0x16c1a0837b0192) (w 0x3bc234862108ea 0x79410f85a9001e 0x255c49e8815131e 0x6a076c6951026))) (q (q (w 0xc8c166401b931e 0x43e34e8a53173a 0x96412e8da91b9d 0x5ec08786b10bd2) (w 0x1db42c187f90f4a 0x1e3c4738dff0ec6 0x6c49f881f0e26 0x24f46e9869d1b76)) (q (w 0x2054064881312ae 0x4fa00dc4750d2a 0x1e3c6e780b3016e 0x224a059c695103e) (w 0xe340d6887b0106 0x25bc6ba803304f2 0x307c0668deb063a 0x1ffc6dc8a0f0c92))))) (q (q (q (q (w 0x1db42c6858f0b16 0x16a43d283f30ed2 0x1f543f6881f0f1e 0x255c49e8dd3131e) (w 0x11d41a684e10bca 0x1a746ee88130a86 0x20e34a8815127e 0x36e40598d75183d)) (q (w 0x1da43b687ff05e6 0x255c49e8dd30192 0x37742f284751026 0x1a5440a893f0d3a) (w 0x16a46e986c10106 0x255c49e88150bca 0x11d406486951026 0x3bc2348621119e))) (q (q (w 0x237c07681e5043e 0x6c48d408380b6 0x188402d80ed0106 0x87c2d4800f01de) (w 0x14ec335400f83ca 0x6e351880707e6 0xfea041c4ef1469 0x33144d78d470756)) (q (w 0x1a7c26386b68167 0x3b602d88f4816f 0x3be59489bf1929 0xf1c30c877b07c5) (w 0x3c471410f9812 0x259209fc8ed11c2 0xec42d1417b866e 0x29f41ea835483cb)))) (q (q (q (w 0x1054240800d07f6 0x161424f84a317ba 0x206040808a843f 0x23da045c0f71421) (w 0x349a166c05b000a 0xfea179c36f130e 0x269a1a0c54d0a92 0x312a1a6c421083e)) (q (w 0x152c55843498692 0x306c21f823486ab 0x272c65f8243154a 0x19ec4db8469153a) (w 0xc5a11ac9850cca 0x33b42fe437b8482 0x1ac68943858b0a 0xefe63d8314873b))) (q (q (w 0xf561f1840f176d 0x2f421f7ca2d19a9 0x142426f44219626 0x141469a442382c6) (w 0x14c405844af8902 0x131e0718d6a8163 0x343227ac54f16c9 0x297408645038a62)) (q (w 0x160e1e78b828af7 0x36b22c5c2431835 0x17644ab863d0c0a 0x1a741c58aa90f0a) (w 0x6ba2c6c3690646 0x77c55a41af8576 0x10542c58cd48577 0x19e463a458b881e)))))) (q (q (q (q (q (w 0xec403683ec8b1f 0x70429c8a8a8b27 0x16ae34e859586de 0x19bc6698021062d) (w 0xa745eb8ddc8b5b 0x26fc14b429d865e 0x179e37a8c648baf 0x30322f4cc9b14a5)) (q (w 0x377437c45ef8d0a 0x18661b687028bfb 0x336c2bb84e115ad 0x1a8635c856a8c93) (w 0x1aca351c01114f1 0x1ac627985630802 0x1b4408e88b30d45 0x12c2351c5330376))) (q (q (w 0x9d458846b9823a 0x1aac70f8e7284eb 0x3782355c5850cb2 0x19ec25046f98c0a) (w 0x15a412b8dbe8e07 0x2da450a8b5707fe 0x255c3f28d271a5e 0x207c409881d0f1e)) (q (w 0x1d561b781c1138e 0x1036206843107f5 0x22f23aec4691c81 0x100c569434b8696) (w 0x2f8c5e683fa8ec7 0x1dae3718a1a8ed3 0x2652076c00501d9 0x390c5cc477983a6)))) (q (q (q (w 0x24bc36a842913b6 0x2060ed80808f2b 0x2b744c786251591 0x1b02312c4ef0926) (w 0x171c48b46c19ba6 0x1e7627784928f37 0x12623d2c10712c1 0x344432247c19586)) (q (w 0x2b144238b8d08da 0x1ecc39b89571152 0x234c07189550f76 0x237a3eac2fb0dd6) (w 0x23443ea87f19432 0xc5c0158ad08fab 0x235c3f9c3ad1876 0x1bac4c286630cca))) (q (q (w 0x1f542e387f785ae 0x357475f88db05f6 0x236c3ea86eb130a 0x1f5617d88a91d7e) (w 0x197e32f86591605 0x23643468d2b1259 0x1bac34c865b18e6 0x1f5445482fb0d1a)) (q (w 0x34c23eac8db05f6 0xe441bb83790be2 0xbf43ea886086f3 0x17c620a82b08723) (w 0x28b40c1804519a9 0x103c62647d588d2 0x2fdc49e83fb0956 0x25dc24987b50f66))))) (q (q (q (q (w 0x103e2bf84e108ea 0x210456085f107f5 0x26ec26784690dd6 0x2344717840e8be3) (w 0x15fc16b85110a32 0x24e465f8aa4881f 0x2e340db84c711a2 0x10fc21c88930c8a)) (q (w 0x234c20783fb17ee 0x15fc29384cf0be2 0x1bac46a84691376 0x236c1c882fd10c2) (w 0x14e45a143919d7e 0x5f64c1817c881f 0x23c447a807b0301 0x1fda0c0c2d7115a))) (q (q (w 0x22a43758d291782 0x5f64c1817d0302 0x5f60be83971971 0x1ed456281e7108d) (w 0x11d43dd8af30e6e 0x6b407184ef12aa 0x150c685418191a2 0x11d44a48af309fa)) (q (w 0x234436d81ad01c6 0x22a449a81818302 0x198c33287f311be 0xe420f3c2d71a56) (w 0x5f40f341818302 0x234a0f3c2fd0722 0xbf40be88df0302 0x31cc5df417d8722)))) (q (q (q (w 0x5f434686990cb6 0x5f645481e70dd6 0x22a43758d29177d 0x2faa0bec1e702fa) (w 0xbec0be41818a62 0x5f675f82fd10c2 0x152c21141e791b6 0x1402d88f88723)) (q (w 0x10162028ae2872f 0x108e19b84fd146d 0x22f2263c51113a5 0xf241f142ef85de) (w 0x1b6e5c482328be3 0x22f23f9c9331311 0x13dc5d942ed85da 0x35323fbc17b066e))) (q (q (w 0xffc20e80370d46 0x14cc60e86d10ad2 0x20743f28813127a 0x207c39b8011028e) (w 0x324c5b540118376 0x1a544ef87f6883b 0x1b461e581868d47 0x37c23fbc4150c05)) (q (w 0x133c2bf47f9878e 0x38c55f47ff8afa 0x20c61cf8cc29047 0x2176440800f10fd) (w 0x25a2301c24b0c05 0x97416f485f8a92 0x21e619a8a5304bb 0x1a5440e87e51909)))))))) (q (q (q (q (q (q (w 0x223e5e18954911b 0x1292448c01f0019 0xb3448148a787fe 0x102620488fe859b) (w 0x367a076c0ed1201 0x1df41ba48ad89e6 0x255c684477d8eae 0x7a423580ae916b)) (q (w 0x20bc3c78b61108e 0x1fd45ce88930476 0x319437a869d00a2 0xc6446d824b03da) (w 0x167c13585d91c3e 0x237c1958679041e 0xbd445e858514ca 0x1802135c2fb119e))) (q (q (w 0x19e4650859f0766 0x353c46943b38b0a 0x29544178d43155a 0xb8416f8c250e26) (w 0x141424084a1019a 0x18140ff88db0cf2 0x1a2c2dc8a33049e 0x1bd411b81590b0a)) (q (w 0xbd445e832b18ca 0x237c34e82fb119e 0x2e7451882de85c3 0x2cdc4c085d9019a) (w 0xcac34e82e107f6 0x22f463288df0dea 0x7fc17d88cf05ea 0x8dc2dc81590876)))) (q (q (q (w 0x2cda170c5850d16 0x35c400680c51566 0x10ec170897911a6 0x1a2c11b81590b72) (w 0x177417a82ff0b0a 0x3405f8674818b 0x234c6b8847f19e2 0xecc35d86bf12f2)) (q (w 0x1a2c2ee80c50b3e 0xbfc63285850cf2 0x12e205fc26b05ea 0xf2c1468487030a) (w 0x35c4345800d0b7a 0x235460489710b0a 0x104430086df1432 0x161433c8ca10b3e))) (q (q (w 0x31605f826b18ca 0x8dc05f81571431 0x234a0c2c585018a 0x2ab44498d4f09ea) (w 0x1c4c3c3882f192a 0xcac34e82df13e6 0x18140c288df0dea 0x7fc10982370b72)) (q (w 0x2fc4688e23018a 0x31942c2868b11b6 0xbd445e81ed05fe 0x234a05fc2fb119e) (w 0x1dbc1eb89571a12 0xb1c16982d9001a 0x1aac24081590cea 0x2cdc2ee81ff046e))))) (q (q (q (q (w 0x18c430988d10b3e 0xcac6048d930c0a 0x1ba473988df11aa 0x233c13580bf0dba) (w 0xbd417d81ed117a 0x31942c286790d16 0x18742218714817f 0x2342062c24b0ef6)) (q (w 0xfdc20a84ef070a 0x176430086b307ea 0x31fc42380c5155e 0x20e443d893f0fca) (w 0x14c4684880b106a 0xe641cd88db0d3a 0x19e409d83010dd6 0x237c45e80bf18ca))) (q (q (w 0x3162c28c090c0a 0x31443082fd0bcd 0x2cda0acc8d311aa 0x234443d81e11a7a) (w 0x33427784f70b66 0x353c16f8c190f1e 0x7fc449883b106a 0x167c5138d0904a6)) (q (w 0x18c43098709155e 0xbf4467832b02b2 0x302430280c510c2 0x31942c2867911aa) (w 0x22f446980bf1152 0x9b42cf40c591be 0x7bc28a80ff0312 0x1dec4ff822a82b3)))) (q (q (q (w 0x1a2c1db87f51466 0x61663286e90b0a 0x35dc2ae80c70319 0x18041fa83f7082a) (w 0x92c1ae8aaf0632 0x9c0f78159030a 0x1ba43768301119e 0x19e434580c50abe)) (q (w 0x9e05f8c650b0a 0x328417382e30321 0xc6430084150822 0x58c65183fa818b) (w 0x77c0c8818b0832 0xf1c1df8046818f 0x1464284857107f6 0xb9c17180c70ada))) (q (q (w 0x161433c868b0b3e 0x77c17880bf18ca 0x18746c48314808f 0x31412583b70fea) (w 0x161434581df008e 0x22fa023c2f1017e 0x11c596887b1c76 0xbdc46f89cd1126)) (q (w 0xbc446788db054a 0x234423a80bf1152 0x234c01382d714b6 0x9c1788c650dea) (w 0xb9c10f8c0e808f 0x1a2c62883ad13ae 0x9c02385850cf2 0x12842408b36808f)))))) (q (q (q (q (q (w 0x167c27088d105ce 0x18c43098bf119e6 0x14c460481d30c0a 0x11c37488d50d3a) (w 0xb5c1788a5b119e 0x161433c88d3004e 0x2fc65888df18ca 0x12346588a18804f)) (q (w 0x1c62023c027017e 0x16141d683a3021e 0x9c36f88d50dba 0x9e02388d118ca) (w 0x354a023cd9310c1 0x34400c40bf863e 0x1a74555401985b6 0x31e0718954818b))) (q (q (w 0xfea087c6df07b5 0x19346524159876a 0x2e720b1caab0f0e 0x1a7402841858c9a) (w 0x62e5188b9c8313 0x1d420c6c96b0ac9 0x364c0f641919776 0xbec46782f5117a)) (q (w 0x15a20f0c8df11aa 0x1d4468f8b3d060a 0x1cd439b878d0fd2 0x12e408a85270286) (w 0x6c40e9866f134a 0xf2c0f68e23117a 0x78450c82ff05ea 0x233c46d80270d16)))) (q (q (q (w 0x6c624682fb11aa 0x33406d89eb10f5 0xfac038884683c3 0x34ba10fc44708a2) (w 0x280408988930c0a 0x309c2df800d044e 0x1fa42b384e113c2 0x11fc397873712ae)) (q (w 0xf2c10f87b10a4e 0x44c6318c6c843f 0x3418e82270a1e 0x224c62385bf0072) (w 0xfec285855313c2 0x31241f583af0866 0x78410f814100a6 0x11fc63e87b1022a))) (q (q (w 0x25e44698b890796 0x21840e988db004e 0x233c46a868b05fe 0x19ec17a88bd05f6) (w 0x2a7437a81b111a2 0xbec0d888d10cf6 0x3424183b88363 0xfb405780290826)) (q (w 0xa615c807108d6 0x257c1f58a330b6d 0x7a4038846b0052 0x224c3c78b61108e) (w 0xcac5ce8051105e 0x22f446f869d0bb6 0x2a7417a81ed0dbe 0x235c345865d0cde))))) (w 0xbec46788db004e 0x298362 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,139102516093015),(7,123703179010133),(8,933444572132099864946991611922),(11,10773348923201055662093),(12,6247229764068414440926157362896902),(13,123324527417623729115086924),(17,33852062992223840661471248),(18,66800826099900788803485832),(19,16711999717),(20,1121528264114462889),(22,5071206582755589413970745469608070),(23,1153060607929073883),(24,27203708975695270909239300),(28,436884902009806879),(35,5608373201693143736373),(40,37783433354935644281102361),(43,1842034374364053553),(45,16979255381),(49,9335137985918171078813),(55,85767611654165),(59,5760432131980570209328342092644369),(61,9335092931777203462169),(62,1387141674538803220),(64,923325345322639495),(65,4612235524108890841148),(68,9961593115210722435078),(69,1098999269652930707),(70,4422080338314117699579800034803847),(71,8412530502476195242009),(73,1035953271506673728),(75,4612122918174146961439),(76,673453889661777457950715084807),(83,77682782190736253192970305),(88,4464548962836026695701),(89,1085494519159070935),(91,1711436584253612092),(95,11363577191111498047513),(98,4612172442924828983328),(99,102763306790158905553362969),(100,4612231015561058508885),(101,968373436022988947),(103,1002816058584030047456911753222),(106,7896165820435117408342),(108,9445746396065931976861),(114,277325772619590373231521382449),(115,131956831748217),(118,1139536064412590180),(119,4612077867333123825689),(120,1013428127349784711),(122,968373436358566035),(125,1085491220154163353),(128,1098995421160874117),(135,1139547610023682263),(136,8322211925),(137,130857387475110),(139,1787946096174227460),(144,1139547611433173233),(146,28412155107918484695408660),(148,1139543212245557396),(154,117658348617879),(156,9335174021313602404500),(159,9150598488138068787264),(165,139102919499972),(169,131406270963909),(171,127008761372838),(172,1031444175261311109),(175,1099010815733571789),(177,6510963000425403027725480324497428),(178,75566055071188231870718099),(180,1026938370905743446),(181,544971293066518553),(183,14020088513050473570349),(184,98966516178965),(186,8892366584155462828206),(187,127008962699430),(189,11363757328498918924313),(190,136905372475504),(192,4612122915425703165972),(193,1035950524204638342),(194,14020088505350670950451),(195,13960265861),(196,4612172442924828844057),(197,11400650854583381794869),(198,4058720597063177322528),(199,188022595969046),(200,792315780876143723259682529312),(204,1724914395572043808),(208,123708212650120),(211,67102393593621030745907342),(212,1720435537103675423),(213,1108007568553975958),(215,132503634845841),(216,1121528264114569385),(223,711654512695975969),(225,711654505246302225),(240,9335011883469940924437),(242,1099004218327728261),(243,16711688304),(245,9445746393866908999839),(246,16711491608),(250,69294386224976933763602543537994506322),(256,11363757328498919055401),(257,11363433067675876753413),(272,1080981566433968169),(276,1139547611433148629),(280,1108007568553976006),(281,131956832239737),(282,5192920855579152075275765617836201),(284,11879637126),(286,5756068777312087449624),(292,37479061875055253954797596),(302,11363685274753373151252),(305,12952993832),(306,16107995239),(307,77380587593335930254500013),(308,1121513419298078868),(313,13909408032113662918716),(314,130302598029444),(324,77380550699847784177729733),(325,92370185085062),(326,1080995317578129614),(327,14094852760017815920725),(328,1026943867255783465),(329,9445746396615687774361),(331,1441187618040913952),(333,125908041703560),(334,37783433323410446352719904),(336,14906410425564845801504),(337,120960574726291),(340,29233155003406809704853298819714185436689856610308),(341,1153060608063275196),(342,102266461036689),(344,77380144848955765042036929),(345,1387190602873348132),(349,9445746390018416697501),(358,1139537163924217958),(372,8043717277023198052487),(374,12953395252),(375,12953264180),(377,4501428928088258117663),(387,9445872508950931792053),(391,15436029993),(392,11806479192864682352657),(395,125909249728676),(413,8302025743298779676831),(414,66498779238544706425299091),(415,37478951172067865758367772),(416,123710025162956),(417,6678514081137148731528),(419,139100905971886),(420,9335178530960543432861),(421,139101174472756),(422,210015110176847),(423,9445872508950931841197),(426,9445746396066267529375),(429,864777999537676313),(431,1135012671898681500),(432,93091826302137192954470420),(433,12544781373947744239636),(435,11806479192865621934111),(437,1035933474190000169),(443,106115691282591),(444,77380144821933616515244191),(445,1031448573777354889),(446,12886466718),(447,84122438541444),(451,1139527814249865237),(452,114859759342613973703311405),(456,9224385467181551575197),(458,1080989269927862368),(459,1139542655241158743),(462,720662262310944901),(489,999917328669024391),(490,1026942225304125638),(493,1153060607929049303),(496,990909030036832393),(503,77380144799404073908699272),(505,224306412503116),(511,1585320401457225760),(514,4132561619850535206916),(516,1139533865389334624),(518,130306759336135),(519,29319845709404375378812948),(523,76473782561672966145056988),(526,4464350772562558590984),(528,68010268689594547740868765),(529,11400650854581838192669),(530,15238595925285077114912),(531,8377581055865370199753447348756550),(534,118210855846020),(535,127008023118020),(539,58492928527082117708979893797579333652),(549,12986944728737727643665),(551,7637744768021773295752),(553,4132476041012858945552),(563,72845344589573134576918664),(567,72846082459332233862955144),(572,1531274456545263635),(580,15790975927630359339028),(581,1139543211977056432),(583,1032511208379248949119349596181),(591,120960574849172),(594,37480131907821365579317276),(595,1130537661654278292),(599,125909182669013),(601,33854018585804027250196524),(602,29017724957496355706208286),(605,122060220711062),(608,123709488226454),(609,74357129229057803179778183),(611,123709353992340),(612,544988887534764064),(613,1531276106215890964),(614,15385147559110341468186),(618,74357203016031898994720918),(619,609140252142318315476731732115),(620,1035953271506206761),(621,3468379716618840866835),(622,37782695435645196773670965),(627,8449568166842706763911),(637,36573585103552733375569940),(641,1720443783642538031),(654,139103053717710),(662,12986944727639021322271),(663,34155954870289456265691158),(667,12986944721041146249247),(670,1540281106178498585),(685,11806479192864883712017),(701,4503140638787713122860974849769604),(705,127007552839815),(709,9445818456959377580201),(710,77380144722797241517432864),(711,1121528813736173783),(712,102762421355449467036540948),(713,125908041408645),(714,549492487027695647),(716,13134635782615773773860),(720,129757741613220),(722,114362364010661),(723,134705074331846),(725,563003285909807135),(726,69218862436280206116585609),(729,11806353092076122742801),(730,11806479192864883712025),(731,1108016365720846513),(733,126459139006505),(736,232759023736076107085114449942),(747,1724914394565255200),(751,36876406926329292692013126),(754,1878069770868924493),(756,114852565094379492051623968),(759,1062976521022120100),(760,114363102429319),(766,63478344423901006757291297203062161473),(769,1135037413527748783),(776,14130768977492395434037),(779,1031441426616230041),(780,1751935993403359276),(781,123160269267102),(786,2535603291982294453978966109339668),(787,13909408037609878831157),(788,626471413245720453040263397533),(789,1026907584580165662),(790,34156213124710335550832672),(793,1153054011261837488),(799,626471413245747492231690371241),(804,7707872789508555420658668837773377),(810,1927607717301207090),(815,5192903521998979395646350595186845),(821,115465919339359775612452942),(822,77380587498732848476881044),(825,16106971177),(833,1035944473803038804),(840,102770058275970783923052564),(845,1139536614101688473),(848,517287690242321588260938783469957032673312),(849,4612231007312170688537),(856,114860939934234693262360653),(860,12617996332615759814681),(862,8449626716384896630918),(864,7748727257364504724191928285544524),(867,1035944470111748137),(870,626472622134718654160500687036),(871,1108009217821393103),(872,127008023117957),(875,123709890928846),(877,8855464094307420651641),(892,131404458336377),(893,15301812327),(894,14094852760018017280087),(895,2629913),(896,1720442133703827487),(897,1121517267790217364),(898,222652312633348),(899,3318039),(901,7748447747163028619411),(902,15385147558008749203476),(903,68727597662268),(904,563017029335293981),(905,3547445),(907,1475820599486753849348),(908,1139527817539190980),(909,3318025),(910,3350799),(911,3481873),(912,3547409),(913,1585320401255530525),(915,3252503),(916,3172975101312455720964),(917,3514653),(918,3350807),(921,4612068869480053448724),(922,3514649),(923,3547417),(924,3318043),(925,3350811),(926,1085491219885859022),(927,139104663568468),(928,3547421),(929,1085498366040055973),(930,3547423),(933,3219749),(934,3252517),(936,14906410425564845744160),(937,9445872502354197463197),(938,13909390020464536461343),(939,216057927548972),(940,2324523968508660645906),(941,217707194990636),(942,633898146381262183639578845353),(943,222105241501740),(944,224854020571180),(945,1711436586065436741),(946,15385579956900968439828),(947,1108009218089869462),(948,9076811512392852275335),(949,9335137992517187403981),(950,222657145061452),(952,1873533183275270176),(953,218254266122244),(955,15301812265),(956,4464548950739721256985),(958,2361467000100271521822),(959,945823972414286739894553780254),(960,3350847),(961,1085494518890045575),(964,14631444625),(967,3547457),(968,3252549),(969,299611715862578624195939508249),(970,63473172402020505893931246749171007532),(971,3252551),(972,3318085),(973,1080989262411522089),(974,12544348973407935283220),(975,3318087),(977,124826092304153396034289690),(978,1098995421160906885),(979,85768417288277),(980,3318109),(981,3318111),(982,117111210000518),(983,10330559516384881221654),(984,127008492937429),(986,86867257270295),(987,4612100396326377136148),(988,1121526064957112516),(990,255041944848937734465030078468),(992,940937193163791765516623454228),(993,4612122919271846379549),(994,29319919473864323226796049),(995,1134992872366907445),(996,762589200042650530362150666244),(997,32946770778245046251143196),(999,63477776509001441591300705135129624608),(1000,762589200042650530363560067078),(1002,633898146381262188588589179040),(1003,125908377272456),(1004,1085493419378909320),(1008,544988887400448032),(1009,73752924623179625616556165),(1010,3514721),(1011,1085493419378417797),(1013,9298271534214339461316),(1014,3416421),(1016,14363033724),(1017,58492928527078490931552604244706271252),(1019,1135037413527888044),(1020,1085494518890488004),(1022,1842001386330562566),(1023,1153045214363517088),(1025,633901773896676373164203933900),(1026,1080989267780378688),(1028,3481969),(1030,1720442135448510495),(1031,105563585749045),(1032,16107995257),(1035,3121529),(1036,96725429056282854917668884),(1040,1080989269122555988),(1041,13909259409475521249305),(1043,1013431426824650909),(1044,810733703222796349),(1048,129757740572709),(1049,9445818456959444811983),(1051,9445746396615688159391),(1056,1153045214095073440),(1057,1085493967792218277),(1058,1026906485068455964),(1062,1153060609405583580),(1070,8301998720048258031644),(1071,9445818456959310586071),(1083,999917328736501895),(1084,14020912673427523215380),(1091,13960249479),(1094,544988887400046617),(1095,129669838502642387056762905),(1096,81923415285894),(1107,58488547073515932024524565088693387292),(1110,37783027504065619404734508),(1111,12618036868861837647879),(1112,1035951070872805472),(1113,1540282755445891091),(1114,1860055372963520599),(1115,1121516718168203417),(1116,540494084604166168),(1119,4612068869479717904404),(1120,68727597793372),(1121,84634253119417909069946900),(1122,123709689462920),(1123,1013431976714281105),(1124,8302021238599640678559),(1172,56826586148181901351099326660969087020),(1173,16108011641),(1174,15301664809),(1175,210015110283326),(1176,1540282755446382614),(1179,10268852361),(1181,11363577188362316300313),(1182,3383639),(1183,3416445),(1184,14056855885013754445856),(1185,4612172460519766851664),(1186,37783433323428041827393568),(1187,37783101291024319976538160),(1189,122105677168612308198793248),(1190,1540282755446104086),(1191,959353042293014660),(1192,1031445275242373253),(1193,15301746791),(1194,12544348973408069525524),(1195,3383679),(1196,3137917),(1197,4612100397426224365599),(1198,87421443301508),(1199,62870599741582824055120008),(1200,1098995421160833157),(1201,117112082702469),(1203,1720443784716410974),(1204,1153054010859307228),(1210,279805582186631672750512873504),(1212,1139537711398584407),(1213,1720443783642357791),(1214,1040455223410835663),(1215,1441187618040832017),(1217,139104932995287),(1218,140754200477909),(1221,15348127970173423058976),(1222,7932847631706153353351),(1223,3416405),(1224,9335151509363718848605),(1225,9445872513898264248477),(1226,544971293066657824),(1227,12953264168),(1228,10268180520),(1229,4295295000),(1230,29319919527919614859722784),(1231,29319919527907518889558048),(1232,28412155116929533650141204),(1233,19647332235247982129446932),(1234,127008023134358),(1235,210015110414430),(1236,3449173),(1237,8301899612812734611484),(1238,14094852763866106617878),(1239,1085494519158989007),(1241,1589803657367797780),(1242,99510097608728),(1243,1099002018432434381),(1244,210015110414398),(1245,1121528813467713696),(1246,122060220391559),(1247,3137857),(1248,3407993),(1249,2531449),(1250,1035911485299433496),(1252,1035953273654157408),(1253,132506252263560),(1255,1035920283473485848),(1256,1108009218089869510),(1258,1153054010859290784),(1259,125909249466501),(1260,15053106167432971141196),(1261,3320765255823988736044),(1262,117110136283270),(1264,1139531666433941652),(1265,9445872513898734067869),(1266,762601591975086493424551100422),(1267,29319661219429147002175496),(1268,1139543212245655728),(1270,121510330744989),(1271,10268082216),(1272,13758939272),(1273,3416373),(1274,11342651512),(1275,1153060607593439420),(1276,9445872508950931939516),(1277,6896712539471997906047565113270292),(1278,1531271707766587412),(1280,1108003719927292039),(1282,4058707070319363227680),(1283,3514709),(1284,9297843613625530097688),(1285,725163659088871452),(1286,4464548950739855474713),(1289,1013428126947205273),(1292,16980295892),(1294,436884901539864605),(1295,139103053660317),(1296,1531270607113969684),(1298,131407076188334),(1299,563003284097769503),(1301,1837521980522930254),(1302,9445746390018014355616),(1303,37783101291024319976538153),(1305,131957435981998),(1306,563017031751532604),(1308,37783433282875301464145940),(1309,1711436584387518493),(1310,130306960736462),(1311,117111746961556),(1312,11806208974137992618001),(1313,4095641104608263618604),(1315,117108257235078),(1316,968361341327933585),(1317,169882935853116),(1318,208915598639164),(1319,6491004971315137158778943844130876),(1320,13154000905),(1321,208915598770236),(1322,138555311251631),(1323,1031444175731146949),(1324,16711360564),(1327,3121473),(1328,4612100385331395133472),(1329,10330613552982870114321),(1331,117112150016204),(1332,74357940935341591244529842),(1333,131956832239657),(1334,1121530463808970977),(1335,549702807101422341259813699608),(1336,33854018585810625662386222),(1337,1080987062784229417),(1338,3137879),(1339,15385134050507730640915),(1341,1711498158918287452),(1342,76171329727819428086251716),(1343,37783433305411993916112928),(1344,37783433305410893599178784),(1345,3689754181594427990020),(1346,1139531116677685405),(1347,990909025943175302),(1348,1153045213960839328),(1350,1724931989905834064),(1351,3121495),(1352,3514711),(1353,1153060607928934560),(1354,4612122915425703477313),(1355,208915598770268),(1356,76473634987712128990503090),(1357,1026943868463743017),(1358,140754200461543),(1359,140754200477925),(1360,131956697178221),(1361,4612235510912603635741),(1362,77380550699847784177729740),(1363,9445818456959444705440),(1364,37783433354935644885319712),(1371,3136185199805092503558),(1372,9445746396066401747101),(1373,4949474988139360190908788021829652),(1374,1531291499445788692),(1378,10330613552982870097937),(1379,117658348167263),(1381,4612100396326712680473),(1383,702645111263600673),(1386,1531305793096949828),(1388,8215222669483448878810430521417749),(1389,9445872508951536099516),(1391,4612231013362437890068),(1392,217709342736460),(1394,132504439890055),(1395,1711436584052219964),(1397,15384967400829044949012),(1398,11363577184513824161817),(1399,959382182505652377),(1402,213856219611140),(1403,1108018014988288207),(1405,58492928527078490931521049910055215124),(1406,14020088513050473963580),(1407,1139528917520195737),(1408,4612235510914549817373),(1410,1153045214564884685),(1411,9445872513900143747260),(1412,1108012517093875847),(1413,15384967400829514850324),(1414,968391031027835033),(1415,1153054011731746992),(1417,1013431975707672733),(1418,7674638255619302375569),(1419,127007552766087),(1420,4612077876679308206105),(1421,8781650092015765151889),(1422,4612077878328240087065),(1423,1099010815599329485),(1424,1531274456545533971),(1425,1117019159479066665),(1426,3579096234050057658412),(1427,1085494518889906311),(1428,1720443782971269151),(1429,544971292261220383),(1430,138548934615101),(1431,1720443782971244575),(1432,1080949679388434460),(1433,140754200223957),(1434,1445724207446810686),(1436,4612122919274463871008),(1437,9003002017000365400221),(1438,1585320401255964704),(1439,12986944727088862855199),(1440,10330559504839942021139),(1442,1135039062928752761),(1444,11806208974138261053457),(1445,936862535100989575),(1446,139102516822221),(1447,1004420928229703839),(1448,122609976574111),(1449,7674638256169058181253),(1450,12987016787981905797152),(1451,210013029621791),(1452,9445746396615687790749),(1453,1711436585461653564),(1454,968387732626989206),(1455,1711436584052031547),(1456,11806425149670160539665),(1457,1711436585461653596),(1458,1040453574142976132),(1459,210014908588079),(1462,123160269340877),(1464,544953148775759880),(1465,1035953268821663768),(1466,1013430876867125393),(1467,1824004580007124998),(1468,9076879075184429613254),(1469,990910127668887580),(1470,130857387704535),(1471,14094897806459651350560),(1472,1441220604597854240),(1474,12544200348019135275027),(1475,544988887400054815),(1476,127008023158934),(1477,1441187618108071968),(1479,1720442134375030846),(1480,990909030104334517),(1481,210014103388219),(1482,623995532539951397781544075412),(1483,1035911483957256216),(1484,33853944789827131569438764),(1485,208919893876828),(1486,14020088513050138124341),(1487,1035953273653952553),(1488,4501428928088392564768),(1490,19647332235236435579551764),(1491,968386083359547524),(1493,210022760693811),(1494,76171514195260164309352596),(1495,127008023117960),(1496,16175022289),(1498,6896328780477671077391603794493444),(1499,1026937277233332422),(1500,4612122918174616682528),(1501,222657614962764),(1502,217709812637772),(1505,15827743312241110491157),(1506,12987070831177568526368),(1507,12987070831176427241489),(1508,12986944723789791100945),(1509,12987070831177568362525),(1511,138544975421525),(1512,119861197504711),(1513,118211795656837),(1514,9335137992516516233392),(1516,1108003719927685279),(1517,9076766473644376473732),(1518,117111143178387),(1519,981902929958150280),(1520,1026937276561686660),(1522,9076838540037124849798),(1523,1945608371512672288),(1524,76171329727819428086292676),(1526,139104932995303),(1527,1040453574142902404),(1528,4501501003276764282912),(1529,12986944728738130567197),(1530,76171329727819428086202564),(1531,1153045213557817503),(1533,9445872513900143747292),(1534,114856402354971225879183420),(1535,1085493418036592804),(1536,29319919527919614859411478),(1537,1040456872476934351),(1538,14906410399176231059488),(1541,1153045214564942031),(1544,1108003720128938134),(1546,1720437186371412047),(1547,1098999269787607236),(1549,1153054011597529264),(1551,68727597809726),(1552,1153054010859307168),(1553,9445818463005819134127),(1555,1098999269653364869),(1556,1121517267790217349),(1557,10330613559580208341014),(1558,9076883578784056729766),(1559,120960574529669),(1560,8449568151446926557316),(1561,1085491220154384544),(1562,139104932913377),(1563,130857387729111),(1564,74960485176567217425399956),(1565,125908377288852),(1566,11363577191111095369757),(1567,1108005919286091926),(1569,1121514519011033236),(1570,1108005919286091923),(1571,6641530511650326749316),(1575,14647165178680061501444),(1576,127008962683044),(1577,129757741752484),(1579,140754468937943),(1580,1108003719927685270),(1581,1121518367436087446),(1582,139104933036257),(1583,16107118633),(1584,1098995421161300116),(1587,1121518367436087494),(1588,76171514226791410088812757),(1589,1108007568553951367),(1591,9187478466036428349572),(1592,9187519004481194483847),(1594,1121530463808921815),(1595,1139543212245663908),(1596,9445746397716004724893),(1597,9076838540037124849815),(1598,139102651064525),(1599,12987016787982039588881),(1600,132505044287624),(1601,118211392823431),(1602,1585320401322631193),(1603,127006747459719),(1604,9445818456959310487711),(1605,123709487833223),(1606,9003024534998502056084),(1607,633901471333108010338152218796),(1608,1031448024155627655),(1610,1441187618913247257),(1611,9445818456958840709280),(1612,125908847075476),(1614,125359158239381),(1615,125908376780947),(1617,1013430876330262687),(1619,11363757328497979400217),(1621,68725181423645),(1622,15680241429891399680048),(1623,127008022667411),(1625,9187469458837173674137),(1626,62871706577752443885592712),(1627,9187564039927511089359),(1628,1139543212245393596),(1630,69219231389185426411004063),(1632,1085493418707820751),(1635,7933032305682778628231),(1636,990910129817165977),(1637,125908847091925),(1638,1108007568822427798),(1639,9002997513400737833108),(1640,131407076245681),(1641,8449559153044570308740),(1642,132506252247176),(1643,125908376821907),(1644,1035953266204901417),(1647,8892344070555909496992),(1648,9335178535360133562461),(1650,96718677692073663508422681),(1651,633898146307475206246034358448),(1652,8301958157414907936913),(1653,9445818460257039810735),(1654,1031448574247477381),(1655,1076486769141743812),(1656,1121517267924459668),(1657,4612181467719021535264),(1658,1135033558256984105),(1659,15385147560759206117436),(1660,15101280465),(1661,124809670992077),(1663,544953148775776276),(1664,15435964457),(1665,1135030266232430748),(1666,125908511531156),(1667,1035953269224972318),(1668,1720443784515035223),(1669,869283245211238428),(1670,210015110283311),(1671,103366625956788304536084501),(1674,139102516387987),(1675,309519166071345247860969291820),(1676,968361341193601156),(1677,1035951067181613097),(1678,810733705035423879),(1679,12987016787981436035104),(1680,1585320401323090000),(1682,77378373754329416970010781),(1689,9335083945472898539728),(1690,125908847075538),(1691,11363649242107861958661),(1692,1585320400517324825),(1693,945862663575195233759448121438),(1695,9039904516195934159002),(1696,1121517267790217412),(1697,1121518367771648213),(1698,122060220211335),(1699,127008694296791),(1700,210014103625815),(1701,14094852763865636397081),(1703,93394131746692323263086636),(1704,3505273228957730586668),(1705,11363577188362718978073),(1706,7895909108658213396501),(1707,1022438075987951764),(1709,14020088499304699273269),(1710,16712130662),(1711,73752555629771149290963079),(1712,15436906617),(1713,8302021238599640670361),(1714,132504910069896),(1718,132505447014536),(1719,864795044384989340),(1721,1135033565236396153),(1724,120960574496901),(1725,990909029970133125),(1726,1540278906819698713),(1729,7748189990480797316849609201778719),(1730,10330559516384411435016),(1734,9003074083391570059433),(1735,1842007985816510510),(1736,132505580740743),(1737,4612122914324849532953),(1740,30225285519868054475153412),(1745,1387177408666705956),(1746,1720442134777831503),(1747,33853944789819433645621292),(1751,6896247072203837657441439016075268),(1756,222105711403052),(1758,1139540463197888669),(1761,8191250673024489439367),(1762,10330568516986596392967),(1765,1012738319093439253095324467204),(1768,210015110160455),(1769,14094852772111974023247),(1772,136349642825769),(1774,14020088513049668362285),(1775,33248928320056223494045713),(1779,93091900287288364071419924),(1780,93091014645392451370721300),(1781,1842018978516606982),(1782,11363649248705133256724),(1784,132506252263620),(1788,9445818456959310078105),(1789,139100905013276),(1792,10603733055),(1793,1139543212245418148),(1798,1157564208629153856),(1800,2662693),(1801,1319609671501783044),(1803,141304223629408),(1806,88521223381022),(1808,83568588398613),(1809,98966247743509),(1810,14020088505352482988085),(1814,8855247886883912065045),(1816,10330320810210796642311),(1820,106113677393950),(1821,85772108210197),(1825,1720442135448633391),(1826,11363685274753373192237),(1827,1000371018179327175831755169845),(1830,1157557610485874752),(1831,14094753691269427855407),(1835,6247705145132758223095811149037572),(1839,1013432526336262303),(1844,123709890871453),(1845,1927609368179474524),(1848,132506520756388),(1850,139103322218702),(1852,1035945575193837702),(1854,126033652911562739270451205),(1855,135805055565988),(1857,37782363340203724858834988),(1859,4612194978517433884692),(1860,12987016787981905371153),(1871,6247705145133200958469876819853316),(1876,9335137994716412084388),(1886,1153045213557817374),(1888,1950091627557322772),(1890,132506654990502),(1892,12544240880419606929428),(1896,16711688232),(1903,1117018059967438951),(1904,6896266878942124191754822730432516),(1906,1139537714687279268)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2683743 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x104c734808b0771 0x11ac5a980af001a 0x234406689fc815f 0xe441fd8cfb19d2) (w 0xab42db81610cd2 0xf1c2c181e9015e 0xf2c46983ed073e 0x2be038846b07d6)) (q (w 0x26dc0b0c8c907f5 0x2bc43d8b1d11a2 0xf2c51688d30d2e 0xfac1f683c71466) (w 0x7a4038846b12be 0x1e3c4d48b61108e 0x144417882b1126 0xa4345869d16b6))) (q (q (w 0x236c01388d70bb6 0x233c17a88bd0656 0x6c461a88df05f6 0x323443d402983da) (w 0x14616d817b019a 0xa4057c5d11151 0xa601388d711b6 0x6c6617808b0019)) (q (w 0x1d8210fc1bd108d 0x62c16d4237865e 0x62e19586530c96 0x20b40c2c18505b5) (w 0xcac3dd8a070e26 0x9b62708aca84d7 0x22f2152c52119e1 0x72c3e142b9811e)))) (q (q (q (w 0x1ecc31288b48397 0x14c423a80c701c6 0x292c6f440c78d3a 0x233c45e81710656) (w 0x188454e81e70cfa 0x21ec27e802711ae 0xa4374898511a2 0x31d409b41718d16)) (q (w 0x1c004867d05ee 0x18840be830085a7 0xfba170c22f05b3 0x53c0a682e388d2) (w 0x29b432d8be505c2 0x1a2c01486e905a6 0x29b2170c22f000e 0x29b401443058cee))) (q (q (w 0xdbc0dc8ba4862b 0x138463c887a8633 0x233c19587b70e22 0x4cc711854f05f6) (w 0xb4c17f88bd026e 0x237c34e88a911a2 0x1ba44c282e1060a 0x1c004868b0052)) (q (w 0xbec17882d88013 0x21ec2708b58826f 0x32ac565846905a7 0x234418a867d117a) (w 0x1a2c01486e9130a 0x5f446f88cf10c2 0x26143108a19026a 0x1a2c46a80290dd2))))) (q (q (q (q (w 0xcac18c8892826b 0x4dc00688cf025e 0x31c445e8e2311be 0x31d432d867d0cee) (w 0x2408a8861026a 0xa4374898511a2 0x31ea004c68b11aa 0x534536865b05c6)) (q (w 0x1a2c00482ff029e 0x2646a80290dd2 0x2e7427085d9149d 0x1c4c3c3882f149a) (w 0xcac34e846913e6 0x4960dc8124826b 0x4de3ff88270afd 0x22fc56582d31125))) (q (q (w 0x234c195847501de 0x233c4d288bd1c46 0x79c46f865d0cfa 0x18842348c35153a) (w 0x1ba44c288d10012 0x4ec34588d50052 0x5c473482928013 0x261401384691806)) (q (w 0xbfc454868b0dd2 0x244308bed11be 0x2182004c8d50052 0x21ea047c2f7011e) (w 0x5c607b814d9602 0x8ec454808f0601 0xea40a783fb1d8a 0x9c5d8842f175e)))) (q (q (q (w 0xa431081e70012 0x22f2047c8d31712 0xdbc5138aa316f6 0x23c26785531126) (w 0x233c004848d0f62 0x234c34e862103ce 0x111c04b408f8052 0xfdc2a98bb71126)) (q (w 0x25e46884ef0796 0x320a7c0411a31 0x12fc33784871612 0x1b446018559029e) (w 0x1a2c04b8bb1175e 0x233c004855f004e 0x234c1e5862103ce 0x2eba047c08f0052))) (q (q (w 0x31ec0ab8bb10476 0x12ec25c866f090a 0x1a2c46983cb011e 0xea4468408f8052) (w 0xeec1e38a9507f6 0x17f204bc3ed07d6 0x24f44ab882d1ba6 0x11d424887b3140e)) (q (w 0x53e298869d09de 0x111411d80430515 0xea41fd86131d8a 0xf8c1cf814f11a2) (w 0x25c01388d70b52 0x79c467808f1762 0x55e01480090c42 0x24dc2708acf1339)))))) (q (q (q (q (q (w 0x127c51f84730906 0x32145c5310946 0x19ec145801f02e2 0xf7454a83fb11a2) (w 0x55c1dd8045078e 0x18840f388cf012e 0x2404785310d3a 0x1b020abc0291762)) (q (w 0x34843ee893d12ae 0xeec1d08bb7088e 0x13bc23a8a95029e 0x53e29888d711a2) (w 0x89c1f586350225 0x3fc1e7830100ce 0x22c381800d0212 0x18840f3850d0f4a))) (q (q (w 0xa434589850cf6 0x53c0b8c14d0902 0x14c40ab84c507ee 0x233c01385a90d3a) (w 0x24014862103ce 0x5c44674157811e 0x149c004862103ce 0x5c6014869d02ae)) (q (w 0x8e411586030c81 0x3b1404b80430476 0x5c42ab8bb10c26 0x242af802716da) (w 0x18840f388cf0d5e 0x55c04784a90052 0x9c60185568087 0xa45d880090abe)))) (q (q (q (w 0x10c0ab808f0952 0x13141fb814e812f 0x233c0478043012e 0x188401385a903ce) (w 0x237a004c0090052 0x26014800917da 0x24ba013c7611455 0x2ada014cce5137e)) (q (w 0x255446f4043807a 0x3e4175408f80b6 0x19ec60b409785a2 0x55e15387c4829f) (w 0xfa4089815307d5 0x54e37a8b328227 0x250a0b8c12b16b9 0xb5c180422b8a62))) (q (q (w 0x8ee2408cce8473 0x61a145cb09162d 0x2c241f442d199f2 0x12c08942d3879e) (w 0x71c57d404b8082 0xb6618f89a28227 0x1ad2170cd9311e1 0x22f2171c3351c8a)) (q (w 0x2d8442842f185ea 0xbde039807110da 0xc064b3895916b5 0x2402182c32b05e1) (w 0xfea18ac89d0a9e 0x152c23580710536 0x224c42388d70aa2 0x24fc64a8b6116b6))))) (q (q (q (q (w 0x259c41d88350f1e 0x236c293800911b2 0x237c18281ed11be 0xc1617d88ce8537) (w 0x2d34401429b8536 0x234428983199a6a 0x199434688d300b6 0x19dc36f86990cc2)) (q (w 0x154430f429b8536 0x1c412181fb161e 0x34746b781831396 0x128436589d502fe) (w 0x17cc1dc417f8a26 0x19c20b8bfb19aa 0x1f541ec856f000e 0x19940bf863f0872))) (q (q (w 0x260c34c86610cc6 0xbd417f80090cee 0x314467417f8dd2 0x17642cd8245052a) (w 0xbd445e817f11be 0x19c4e5804f19aa 0xd7614d862103ce 0xee41ae8d8d0c8d)) (q (w 0x1ba434c866308d2 0xa6c0338cd5000e 0x191c1438a2486bb 0xd741d584110512) (w 0x240338cd51396 0x79c0bf84690dd2 0x1b4a1aec29b0c42 0x22f4293869d0c22)))) (q (q (q (w 0x79c0bf88df05ea 0x1764467829b0c42 0x90c5878c1b0c0a 0x241ae81831396) (w 0x1ba463a862103ce 0x90c587435d8536 0xe1621c843f1396 0x15fc3ff858b07f5)) (q (w 0xe14234835d035a 0x1f521aec29b0dd2 0x1ffc2c583d517a2 0x323a1ccc4690afe) (w 0x28941cdc2870496 0xe862348bb7154a 0xcac34e8e011551 0x18840f3817f11be))) (q (q (w 0xe640d682f5117a 0xa6c374835d0cf2 0x33bc2a788cf0012 0xa1c60d85d90822) (w 0xd7433c83a1144a 0x1ba431081e702fe 0xe6614d84690012 0x1914144824319a9)) (q (w 0xe64673424388d2 0x19e4121861f050e 0x1ba4004838506ba 0x18840f3817f08d2) (w 0xe6c30f435d8536 0x26dc03387d90486 0x8d433281830872 0xd7433d89851666))))))) (q (q (q (q (q (q (w 0x79c374800902fe 0xba0bfc29b0c42 0x14145e8402f8dbe 0xd8c1f642359a86) (w 0x21440f4846b0aee 0x9ac2e182f7113e 0x38c2ed8b610316 0x62e1958787192a)) (q (w 0x15d2121c00911b6 0x1ba423483a10b16 0x165c510426b8012 0x24fc16f82db0d6a) (w 0x38c12189f3131e 0x3252121c32b0d3a 0x235a14dc36f166a 0x237c33c826b0486))) (q (q (w 0x121c09784bc8487 0x7a4136857685ef 0x4c04f426d88d6 0x1d3420f842b041a) (w 0x269c16f80b707e6 0x24fc38f87610eb6 0xda41b6895713e6 0x1e1c3c585e30bc2)) (q (w 0x2d8406289470f0a 0x9b442381cf054e 0x8bc303829b1126 0x2446c832b01c6) (w 0x24fc0c5409f91b6 0x2404f88db15fa 0xcac34e81ed02fe 0x13840ff8aba813f)))) (q (q (q (w 0x2a7c2ba82df0cc6 0x1ba4234813504d6 0x1a741958243013e 0x7b4071817f11be) (w 0x1a643468a18813f 0xc1404f86770dbe 0x8d204fc8d105e2 0x19ec23f8c67136e)) (q (w 0x2eb42c9857a8317 0x236c46c89531126 0x20bc3c78c950012 0x1abc09d832b0c92) (w 0xfec21e84550a2a 0x233c45e85110a0a 0x27c17d817f03da 0x9946ae423585ea))) (q (q (w 0x8d42b9898518d2 0x211a11ac09f0d5e 0x1e3c121c8db16c2 0x233c1958a4d105e) (w 0x9ae4a988d884cb 0x994178426d91b6 0x8d427083eb00e2 0x144428283fb08aa)) (q (w 0x8d604f81ed05f6 0x342418d3504d9 0x2312132c06d00ce 0x9b2182c3ad095e) (w 0x2413283050012 0x2eaa11ac09f046a 0xa5403c8b0f1aa2 0x16d412a8179108e))))) (q (q (q (q (w 0x255c65380db03d2 0x21ec449878f0e82 0x144417882511a6 0x4d435b836d06de) (w 0x1a744148a610b1a 0x233c45e81ad08d2 0x261427085150cca 0x1ba44dd896905ea)) (q (w 0x19ec0f682fb046a 0x1460bf809f0316 0xbc5828c0b07f5 0x14446f86df0a26) (w 0x39c2017c17f013e 0x14623083ab0b4a 0x30ba03cc64d1365 0xb4250409f8a42))) (q (q (w 0x5e6353850b0d02 0x1b3a0bfcdc307b1 0x259a0c5c68d08fe 0x1b8462b4235951a) (w 0x1a5408e801084ab 0x1a54409893d1166 0x5c61e281708023 0x276a132cd190975)) (q (w 0xdcc0c9834d099a 0x15942b186b104c2 0x1a7454b892f146a 0x1f9440a893f09de) (w 0x204c4ab8b57103a 0x22f20c9c5390d2a 0x4544d2426d936a 0xbee2cb849885eb)))) (q (q (q (w 0x331a161c2c31629 0x351c168435d878a 0x193c2c88aec86c7 0x263c40f87130ca2) (w 0x1d521c2c0e3102a 0x17a46dc43998a72 0x4629980108737 0x32da084c1091179)) (q (w 0x11943b543a38a9a 0xb2413d89288767 0x1394672838f0ca6 0x24f43c682db1032) (w 0x1cbc39a89f30e1a 0xed60e9832b0e62 0x22f21dbc48f19ed 0xcac3db40fd81fa))) (q (q (w 0xfec5e88b5c8777 0xed40a443bf987e 0x139453f43b583a6 0x256451d43cf8d3e) (w 0x2d6c00c43d792ce 0x1a740b783250592 0xd3e372834e8033 0xf760e280db1031)) (q (w 0x22f21f7c12d1711 0xb5c16a435386a6 0x40e08188bc85ab 0x432175c2eb1179) (w 0x41445e410d85ae 0x3e607c88bc820b 0x22f2172c2e51179 0xb9c45e410b8216)))))) (q (q (q (q (q (w 0xfde33e88bc85cf 0x22f2209c6891179 0xb3c45e44158d0e 0xd161a288bc859f) (w 0x22f2108c2111179 0x85c45e4215842a 0xc0e16b8302842f 0x87210cc2d70431)) (q (w 0xb5c1af421d85ae 0xd5e1ab88bc86bf 0x22f220cc9e31179 0x2c3445e442b95de) (w 0xd1e1a388bc885f 0x22f207ac0f51179 0x19b445e444592c6 0x123e4ee88bc891b))) (q (q (w 0x22f2065c0cb1179 0xb5c66944918e16 0x13365e988bc8973 0x35ba27accc91179) (w 0xb5c716450f85ae 0x155e4eb88bc8aa3 0x22f203dc2d700f5 0xb5c4bc4307860e)) (q (w 0x158e16b8c468ab3 0x22f22b3c2d71871 0x2e4445e42a38546 0x15be5ee88bc8adb) (w 0x357a2b8c6bd1179 0xb5c68e457b85ae 0x162e16b85ac8b07 0x30c204bc0971179)))) (q (q (q (w 0x2cec45e42d785ae 0xd0e1a188bc8b1b 0xe961d28a211a6d 0x164624a865315d9) (w 0x23da00ac0150026 0x12d22c9c8fb0012 0x1a7436a892f0852 0x3ac73e82de8b37)) (q (w 0x169640f8713102a 0x240a101c0df0405 0x2d822d6c59300b6 0xcac0e782a702c6) (w 0xb3c1a282ea82c7 0x5b6269816c868b 0x123c2b8866f1875 0x15bc1f183ed008a))) (q (q (w 0x8de1918236891f 0x15c627b89411475 0x6164f9893f0309 0x326424185831121) (w 0x235a2dacd35060a 0x30bc4a745b79996 0x35ec4e88cf88b73 0x16fe6a388d88b7b)) (q (w 0x128405d88770019 0x1b3c1e28d7b0cae 0x11fc26084550a9a 0x11542df83fa88ab) (w 0xf94020800c88ab 0x2e241e585bd0176 0x131c4db865711b2 0x11fc22a845f0752))))) (q (q (q (q (w 0x16a41198ede88ab 0x245c2e2892288bf 0x17142db445f88be 0x11fc6a088dd08aa) (w 0x34fc1fd45bd8752 0x6ac2b1819f184e 0x67e2de847f0d9e 0x158c260802d07f5)) (q (w 0x11fc32b8661184e 0x2f4425f402d8b7a 0x6ae3b481330ece 0x15dc3778d9103f5) (w 0x12dc22f846912d2 0x1a34613800d01e2 0x332c23f81ab0cae 0x33320d5c5bd08aa))) (q (q (w 0x13041fd8549005a 0x16f400582a30176 0x195c613800c8017 0x2c0d58c8b08fe) (w 0x322c266800c805b 0x15dc234845e83f7 0x7ec086819f1852 0x2c0d5854f005a)) (q (w 0x2e22a8ccb08fe 0x3c2016c7690019 0x35e4079800d025a 0x1a3422f40f38b7a) (w 0x1044e58ccb08aa 0x342de83cd01e2 0x3cc00580f7185e 0x2c61780f7005a)))) (q (q (q (w 0x2e2de847f01e6 0x128432b8769150d 0xb62de847f0016 0x152466680c309bd) (w 0x1964367802d07f6 0x16f400584a10cae 0x1a746c1400b88fe 0xfec0c588dc805b)) (q (w 0x358400585110a0a 0x130405d8d0512fa 0x2c288850507f6 0x8cc48f40c388fe) (w 0x24641d68bf481e3 0x3ce2d389230b86 0x67e1f28d451121 0x6ae23f83ad1876))) (q (q (w 0x3ca0cfc49b033d 0x6ac07881ab0466 0x15344be86cf0cc6 0xfec67c8bd10316) (w 0x1444282851308fe 0xfaa078c0c30016 0x11a406181330082 0x3ce1e284c101e2)) (q (w 0x11fc0cf89610019 0x322c099c3c50b4e 0x11a4061800b01e6 0x4ca079c54d01e2) (w 0x2c2a680f307a6 0xfec07884690186 0x2e00585050a22 0x30e283851717a1)))))))) (q (q (q (q (q (q (q (w 0x3c623486ef03d5 0x31d2079c22f0d05 0xd2c65c413387ee 0x1dcc1ff8ae08317) (w 0x234a09ec0df027a 0x30da0cfc8d10016 0x2cc47341ab851a 0x27cc4c7869083d7)) (q (w 0x8ce73a857e83f7 0x556032812d02a9 0x8621a5c5450965 0x1ee4134802b04e2) (w 0x9a633186651cfe 0x168222acb7f13b5 0x2ec41f6445f8422 0x12de0da85708937))) (q (q (w 0x13bc1dd832b076d 0x12fe1cc8694876f 0x1f5a260c0ff1875 0x149226fccd7126e) (w 0x13dc38645078816 0x10341f44571866e 0x19bc1d686850b3a 0x137c66b89370902)) (q (w 0x144467c82e8881b 0x19469a83ad095e 0x10340808cd7001a 0x11645a542e98d0a) (w 0x1474267850689bf 0xf341ae84bb07ca 0x2121f2c065025a 0xab412280a5041e)))) (q (q (q (w 0x5440d1837d0636 0x134433882f906be 0x11c453e84cf09a6 0x141c026804f0092) (w 0x185c1f48d030816 0x30ec21580e70d36 0x341748065190e 0x34d4342810119ae)) (q (w 0x2161d6840d0982 0x2b1c25b40a593ea 0x244444589271146 0x14cc4c540e7953e) (w 0x249c4518571036a 0x23a2156c9111116 0x29c46d88ab0b96 0x68c07382ad05fa))) (q (q (w 0x134c46980cd02a2 0x14741fd87eb099e 0x10ac218804d0092 0x19464384e11876) (w 0x335c00682e907ca 0xeb426086850202 0x102c22380a5010a 0x1941f4840d1a6a)) (q (w 0x1a140808cd7001a 0x1941f683ad081a 0x4041d68cd7001a 0xfb2026c40d0d0a) (w 0x335c006408586fe 0x296342840d0202 0x5440bf80a7119d 0x5f417f82690d32))))) (q (q (q (q (w 0x188461d84c10856 0x142c26984cf190e 0x21422b840b07f6 0x34d466b86850202) (w 0x1941f483cd081a 0xab2073c3ad009a 0x234c066815102fe 0x134c28583cd01ce)) (q (w 0xfec64383e9099e 0x130421580a500ca 0x102c22384e11876 0x21422b84691a6a) (w 0x335c342840d0202 0x5fa052c04d075a 0x6fc3f040e782a2 0x30ec26080e711aa))) (q (q (w 0x11b4234844709c2 0x102c1fd84d3099e 0x1a14080808508ae 0xf342068d3519ae) (w 0x194643804d07d2 0x6fa026c0a5075a 0x22c43f081ad02fe 0x404026800c810b)) (q (w 0x1363428cd7081a 0x216441f81d10fc1 0x215c20e8872814b 0x40619b8bb881cf) (w 0x222c42a85310395 0x11b431b8985124e 0x5441208c5282a3 0x54623488d311aa)))) (q (q (q (w 0x220c427841d10d1 0x1a8c11e87e082fb 0x14c02680e7009a 0x198c0a8817d014a) (w 0x1d42b184bb06f6 0x133c2858c3b003e 0x11b422b83fb0902 0x14c223840b08d2)) (q (w 0x1341d683e907c6 0x15c443d40a589c2 0x33434a881511be 0x57c29284811876) (w 0x12a40028d0307b2 0x39e2af80a50d0a 0x1cdc3f08a510291 0x21820a8c695103e))) (q (q (w 0x1c620bec6a3009a 0x5fe66083ad18fa 0x21cc0a8c1c702a1 0x33443d817d02fe) (w 0x138402683ad1a0a 0x22040a8886682fb 0xeb4073817d1aaa 0x1022073c4e1009a)) (q (w 0x270c65341518a26 0x340c1ec8c5103fe 0x134489888310d2 0x5f60738151014a) (w 0x15cc0d1835b16e1 0x10ec32286ef0397 0x1c411f8439087a 0x158c10c80bd07f6)))))) (q (q (q (q (q (w 0x8413880cd021a 0x199473f859d1876 0x1341d686850cc6 0x14c28884af08d2) (w 0x1bbc3ae423d8fb2 0x30ec00f8074855b 0xab42be858b03f2 0x11a402683ad0306)) (q (w 0xfea0fcc6ef0fb2 0x862156c58515ee 0x2dc2120c7430482 0x1c40e5857d035a) (w 0x19120e5c05308d2 0x2aa051c57d0146 0x1d405186390ae6 0x9042d082750396))) (q (q (w 0x327c05e80bb019a 0x33bc0c1804d001a 0x10f40fc83ad08d2 0x144411e82ad07b2) (w 0x2940be87d9095e 0x7c2c58c3a80eb 0x29ba051c3ad00da 0xa641c5807706ca)) (q (w 0x1c441e855b0392 0x1c343958787139e 0xcdc0fc88630912 0x106c3fc8439087a) (w 0xfec4398859019a 0x1d464f80bd0176 0x12bc28880a3001a 0xeb40a8817d0fb2)))) (q (q (q (w 0x39c05284e1009a 0x1de00588d480eb 0x1d2055c23f0431 0x237203ac0e700ee) (w 0xfb42d086371666 0x34141d6801f0056 0x7c63788dc803f 0x14410c401f9a0a)) (q (w 0xfb40108e711086 0x133c29285071ce2 0x2c1e5817f003e 0x7e03a80a5075a) (w 0x190441785d91c49 0x864653823f0e26 0x10ec0fc874311da 0xf641ef80a31a06))) (q (q (w 0x29427083ad1cf2 0x222c0268871003e 0x8603a892703fe 0x1b5c48881c71771) (w 0x249c19b8021078e 0x13443880a509c2 0x7c03a89071116 0x1d0c05586408043)) (q (w 0x2ec4015843b1cf2 0x4a42f6851d00f6 0x2941d680210296 0x1d4483804d10e2) (w 0xa540624021803e 0x1c04451402b8bb2 0x1c3434e81a3106a 0xcdc06d84e10ae6))))) (q (q (q (q (w 0x144015864480a3 0x158c05e88ed038a 0x10ec61d800d03f2 0xf7c051843d1a06) (w 0x60c1ec89270cde 0x380c18b85a11cf2 0x222c483802118a2 0x29402683ad10e2)) (q (w 0x2612010c01f00ea 0xeb401786e904d2 0x17b436e863c8057 0xf7c21d802b1a06) (w 0x840048e7907b2 0x7e1d680a5003e 0x19c58f87d90a49 0x30ec09482d70cde))) (q (q (w 0x7c00385830af6 0x7e02683ad0d0a 0x19bc2418ced0219 0x1a1400f849d093e) (w 0xfea00fc04d075a 0x3458f80671902 0x22c33784810972 0xeb4342849d12a2)) (q (w 0x115c2734021803e 0x120c1fd84b9001a 0x115c2f8402b875a 0x253c61d402f87f6) (w 0x147c286802f0056 0xae1d6801f0042 0x143401580a30935 0x7e1d6801f0042)))) (q (q (q (w 0x19bc01785570019 0x42451f8c3b0476 0xeb400f856f0d0a 0x7c2b7800c8043) (w 0x1184443402b875a 0x19bc222402f805e 0xbc01540518aae 0xae00f8051075a)) (q (w 0x30ec03ac2e70b41 0xac24083ad003e 0x216223808480f7 0x234c493822b1221) (w 0x8403d85d9010a 0x13840a584af07f2 0x221c236844709a6 0x343318c6b0b0a))) (q (q (w 0x15b4267856f00a2 0xac24083ad003e 0x1a6431b807480f7 0x117c31d834280eb) (w 0x1d4022804f00f6 0x14400688870cc6 0xac2408c3b0ade 0x11634283ad003e)) (q (w 0x21c448881c713cd 0x1ee02688d31116 0x68c0e181bf109d 0x2f9c4584085835a) (w 0x273c04281490e6e 0x12bc010804d00f6 0x111c26984e1019a 0x133c635858508da))))))) (q (q (q (q (q (q (w 0x221c33180750ada 0x14c34284811876 0xfa401f804100ce 0x144015800d008a) (w 0x861d6801f0ade 0x30ec01082e7062d 0x7e00f802b0902 0xd1a010c93f17f9)) (q (w 0xe3a015c6c31846 0x13dc080403f81ca 0x14607b8c9e808b 0x26b203ac06109bd) (w 0xc2203dc93d12ae 0x3e40064085845e 0x123a051cd05099a 0x2961d684af19f2))) (q (q (w 0x255c29886071359 0x2ae0a1872f127a 0xffc41c8d490949 0x12b460087dd1522) (w 0x14bc298860700f6 0x205449f839a80f7 0x1a5440f878f0716 0x6c3c083748177)) (q (w 0x2f610a82ea8037 0x139412c8b8108a9 0x74c727899509e6 0x1a741958a4d173a) (w 0x204c4ab881f0f1e 0x39634a881d0fca 0x39e29584e50ac9 0x5ba080c53916ad)))) (q (q (q (w 0x1a743898d4f105e 0x2ca41b781988253 0x5f618f807c82a3 0x193418e893b06ad) (w 0xefa0bfc6d31a76 0xedc4e041838256 0x38c6f388228333 0x16420d1c81f0e26)) (q (w 0x16742cf839f03fe 0x15141f941bf81c6 0xff44fd41c38a7e 0x2b5417541c98932) (w 0x7e63468c5c8397 0x8ae0c1893713e1 0x30f211ec0eb0749 0x125c329864b0846))) (q (q (w 0x27e211fc489140e 0x150421342418a2e 0x255c49e834d0c1a 0x9a66ee8db884b3) (w 0x234213acbcf11a1 0x3c46942ad8f4e 0xbe646a82d791a2 0x5661fd815917fd)) (q (w 0x1a52178c2f11151 0x3a411f427384e6 0x1514043819a847f 0xc6e3a2883a8613) (w 0x24fc40f878f0d41 0xd0e40e87e5102a 0x2ec11b8b671715 0x2f1c073876d07e6))))) (q (q (q (q (w 0x207c3c7869d03aa 0x20743f2881312ae 0x84445440bb8d2a 0x8460048d1a81cf) (w 0x235a1a3c5d11229 0x7b4057435f809a 0x142c64e802e815f 0x7b6657800c805f)) (q (w 0x2f42186c30d1725 0xf3423f8c7d02f2 0xd9621484b282f3 0xe2c1ee827b0f91) (w 0x207c01a878f0e26 0x1a545b88cff132a 0x2a021bac0db0652 0x240a1bdc4f7038e))) (q (q (w 0x70443a437d8012 0x138438741c1839a 0x20f40e9884e86ff 0x73c0ea88688737) (w 0xe96265854683ab 0x2862120c6e30481 0x233a1dbc8d3000a 0x12fc44b43bf897e)) (q (w 0x25e209809687bb 0xe6a1efc2cd0b59 0x2a5408841d583aa 0xf9600488d88737) (w 0x16320c0c1810221 0x137408843f98826 0x107658e8110881b 0x442211c01f18d1)))) (q (q (q (w 0x2c5ea40c7818e 0x30606084d6884f 0x612064c0c90221 0x1a7472741858656) (w 0x10ae0ee865e8853 0xaa0abc45102ad 0xef412c402b8d8a 0x10c6447811084b3)) (q (w 0x8fa00ac0e10029 0xbfc45440e1866e 0xad615a88a8847f 0x22a215bc2b71151) (w 0xafc45442bd857a 0xbb617688a8857f 0x22a2160c2c11151 0x1c445442af855e))) (q (q (w 0x1ce03988a880e3 0x22a2033c0671151 0x89445442238446 0x89e11388a8844b) (w 0x22a2107c20f1151 0x1b445442138426 0x91612288a880db 0x86a116c22f0459)) (q (w 0x8bc10c421b845e 0xb1611782c48433 0xc0a11cc22f0471 0x374089422f845e) (w 0x1ee088807a8227 0xf8a17fc4e50a59 0xddc215430399f2 0x167413882188857)))))) (q (q (q (q (q (w 0x1cc1f442718b46 0x1a5440b80e48873 0x73c1888c048877 0x114643c877c887b) (w 0xd0a011cb670045 0x107c40a893f016e 0x2de40e87e50ad6 0x37c0a2801305b9)) (q (w 0x107e3298ee08687 0x115624a8403074d 0xbaa22fc469175d 0x4c76044718826) (w 0x1a541ba8b71103e 0x4e0e280db0652 0xdd65bb84790e09 0x2443682fd11d1))) (q (q (w 0xadc157825088f3 0x120603983ea856f 0x12a42ac800507bd 0xa2c0c3800c8913) (w 0x30dc2c2828d086a 0xb72145c3cb0d1e 0x51221ac0d10596 0x23ca01bc037007a)) (q (w 0x123e06680e31a0a 0x1061e680411821 0x359210cc8430431 0x32bc14543ab8756) (w 0x9c633782708937 0x914054826f0439 0x2b941608049009e 0x32024c00708da)))) (q (q (q (w 0x13e1528d15020e 0x1f2054c6070251 0x101c6d3407d864a 0xdb430789b8820f) (w 0xeb41388d408253 0x14c4457426f8cf6 0x172400f890e84e3 0x30b2152c90d1392)) (q (w 0x1534419449d844a 0x99c1628642893f 0x2b6c63b42678c3e 0x1f9c648800c858b) (w 0x12be0f98d24894b 0x12de23285f70c85 0x397a25ccc9707f5 0x141467c44c186aa))) (q (q (w 0x15fa268c57d0af2 0x134e42087ff147a 0x2a94260843f0ab9 0x135e66f857d0ffe) (w 0x83c03f82b504ed 0x17ec107859e80ff 0x15c1f9420f8cfe 0x9de04883fa80af)) (q (w 0x1d6a15ac4490a6d 0x46c08b871712fe 0x384c74f41179682 0x124c24a84ed003a) (w 0xe9c708820c89bb 0x1f46d3818489bf 0x1fe2fd807e89cf 0x7c41f585090841))))) (q (q (q (q (w 0x7c62358071118e 0x167c1cf86710395 0x17640e5c4150b42 0x24fc573879c88d7) (w 0x2412283c4ef131e 0xe7c010450d8b92 0x8634a8273102a 0x1ebc15a8b3f0061)) (q (w 0x1f9440f87370376 0x11aa018c015103a 0xec40f64273863a 0x5dc11383cb0872) (w 0x11ae76484dc844f 0x2b7a023c04711a9 0x20c424c44dd81c6 0x263c40f871305ba))) (q (q (w 0x10b42614511902a 0xd4c05e44c3801a 0xb3c53440bd882a 0xd4e2798b54859f) (w 0x2b7a28bcb1f07f5 0x2d7a17dc4ef05f6 0x13dc05b452d864a 0x20743f283311796)) (q (w 0x46c09e40b7839a 0x6ec0a4814701a2 0x11fc0818c6081a3 0x2bfc441411b8826) (w 0x4f619583291226 0x22520a3c0731ad9 0x6d60e0887d036a 0x102c1f085b90ac5)))) (q (q (q (w 0xfa41f1804b00da 0x12e1d483cb1712 0x5720e0c4bf1141 0x6740cd80b5816a) (w 0x119c13b80ac82bb 0x11741fd40ad83b6 0x66e1608467015a 0x9de36983610db1)) (q (w 0x19fc2f68585037d 0x290c0d489da8663 0xb6c12482dc86c3 0xb2616482d88493) (w 0x5fa05ac0b50339 0x2a0a0bfc71312ae 0x8fc430419d803a 0x1e3c389881885b3))) (q (q (w 0x66e0ed819a85bb 0x20ec13e874502b9 0x91c3078361140a 0xb7c6f6819c82bb) (w 0x1dc40cec9f31616 0x138c51589db1b1e 0x32b213ec2c909da 0x1fec3c582470bd6)) (q (w 0x2eec0c8827d00ae 0xb2431685350ac2 0x1e1a0c8c4ed09c6 0x276c6c78751033a) (w 0x13b42718a2b0eda 0x1fa40bf87dc848f 0x11241fd85690bf2 0x2a14123841b0a6a))))))))) (q (q (q (q (q (q (q (q (w 0xda41b7836d1126 0x170c30388d70322 0x236c46c82d91c42 0x19dc00486af047e) (w 0x5fe27088dd1306 0x23740bf81d305b1 0x64613f84b282ff 0x1a340bf873f0241)) (q (w 0x17fc1a4412191ba 0x2a6416a824d049e 0xfac21983fb0d4e 0x31f466583cd0b0e) (w 0x350c027808b0082 0x24346812111a2 0x13840bf873f11ba 0x2d440bc8ba68083))) (q (q (w 0x28744518c7d184e 0x1cfc47d847f1116 0x104270888b09e2 0x48602082ac809f) (w 0x3061fd85870181 0x43462c8c7d1996 0x30a411f847f0ac6 0x19dc090847f19e2)) (q (w 0x10402780090d1a 0x3dc5ed404189c2 0x11fc346887b1126 0x234423f8cf11852) (w 0x138427784f7144e 0x10446f804f91ba 0x4862aa8cbc8083 0x5e60aa839d0019)))) (q (q (q (w 0x8b20bfc3e511b9 0x19cc0204247850a 0x171c0bf424f82fe 0x7c48d40418082) (w 0x2374127898311fa 0x2cca020c041009e 0xe0411c404f814e 0x1044c18bce814f)) (q (w 0x2352020c8dd049e 0x93e020868d18ba 0x242c09281211135 0x9f6293832b10d2) (w 0xa1618a812510d5 0x1cf416ac6e910bd 0xa4e1d186e90526 0xc5633d8c7511a9))) (q (q (w 0xc0413e434991a2 0xcac004890d121e 0xa1213ec52711be 0x2282142c5270656) (w 0x227a1b0c86f024a 0xd84180886d024a 0x295c293832b050a 0x9f42a685490a9e)) (q (w 0x350c0a78cf1019a 0x234446f80090952 0x32cc468427d8692 0x104270824f04fa) (w 0xa164c18a7284fb 0x235203fc35900fd 0x255c3ca43018082 0x10821a4c7850bc6))))) (q (q (q (q (w 0x7bc2a78a13116e 0x236c7008a2e86b3 0x241ac88d90656 0x237c05384e10526) (w 0x2e82053c301049e 0xcac34e82939c02 0xaec2bf8527035a 0xb541fd84650aea)) (q (w 0x79215dc3a30dd2 0x19a455086790426 0x34242839102c6 0x231c6458cf9108e) (w 0xaec46d88611c42 0x153c2bb868d05ee 0x974016416383be 0x1e143c3895713e6))) (q (q (w 0xdbc0c48c950592 0x154443788a10372 0xa6c44941e58656 0x79619581e510c2) (w 0x325416485db0691 0x38c0dc836f0312 0x794436891d113e 0xcac004869d02c6)) (q (w 0xc04053823f0576 0x93c46f84e909f2 0x302053c4e104fa 0x43462c8ccb0752) (w 0x33c4614867b0ac6 0x1a34004847f029e 0x12da086c8d10183 0x1aa4128861f035e)))) (q (q (q (w 0x90420b850f04ce 0xe8c1fd85f308ca 0x43c36f86770012 0x23540fc88de821f) (w 0x62627e887a82c7 0x104270810d02c6 0x260c027410d814e 0x6cc1b78975121e)) (q (w 0x171c48581211136 0x4f44418009121a 0x350c0a7823f0a4e 0x172c2c9404f91e6) (w 0xe04087800b11f2 0x153c0d682928243 0x11942ba857f0a4e 0xe8c37482d507f6))) (q (q (w 0x152452b879a827b 0x23e46a1814f0a9a 0x58e34e813d0b96 0x15342a48a571229) (w 0x24746a1814f0ba2 0x1a7409e816311ee 0x2409088df0f8e 0x237a027c23f009e)) (q (w 0x8fc004890d050a 0x282a090c88309fa 0x15fc29381ad05e6 0x119427e869d0aea) (w 0x43c1fd88df0f8e 0x13841d186e905aa 0x2cc2087c1210702 0x4840fc88df09fa)))))) (q (q (q (q (q (w 0x13c11f83e5021e 0x10427080a7021a 0x11a419d404191ba 0xf6c24f83fa809f) (w 0x2cca053c6e30766 0x2382086c8cf0dd6 0x1884020810d03ce 0x239427788ee821b)) (q (w 0x260c08681e7021f 0x2382086c6210082 0xddc314410f821e 0x332a090c34f03ba) (w 0x954467413d89c2 0x1a3454f414f8082 0x1040a9810e82c7 0x2409e8a6a821f))) (q (q (w 0x53c0878ed1021a 0x13bc47c413d821a 0x13bc47b4153924a 0x6be00485cb1242) (w 0x3b420d9ca0910c9 0x3b420a9c153035e 0x4f40a9890f0422 0x2374086814f021e)) (q (w 0xd442158120821b 0x182c68b410f869e 0x4f613188ce8243 0x237c060818911a1) (w 0x43446e84e103f2 0x15fc55c8cf88183 0x237437680c103e6 0x104467810d09c2)))) (q (q (q (w 0x43617e88ce8183 0x10602080c111ba 0x30619283350eb5 0x1d4468f8bbb0ac9) (w 0x1cd439b878d0fd2 0x263c3ef8e88829f 0x48c0018b8500be 0x54e01a871b0e0e)) (q (w 0x27cc4c780151b5d 0xd40a987510f0e 0x74c0a781490f5e 0xdbc207414f81c6) (w 0x53e07181d3029e 0x2cf41fe85351731 0x12643598bc50ad6 0x1cdc4c7893f0fd2))) (q (q (w 0x10120a9c69d0e62 0x126435986530406 0x27cc4c7893f0926 0x38c4c78abd01c6) (w 0x122c5e884268313 0xf520d7c6e307b6 0xf2c1b140c38186 0x39c4035821883cb)) (q (w 0xf1424041f98756 0x320c006420388ae 0x2ccc76886f48423 0x86676888ce8427) (w 0x34cc5e8843318cd 0xeb4665814b0a3a 0x23644a9847f169a 0x53c46842418012))))) (q (q (q (q (w 0xb6446a8241029f 0x90625488dd0082 0x84c430814f11a9 0x237410c84a90482) (w 0x1c40d0414f8082 0x125c1cf88470343 0x2d8407182db0ca6 0x26a441787130f1e)) (q (w 0x237c1958a4d1056 0x2c43088d118ba 0x1a340208219029e 0xf920a7c8db11ba) (w 0x86646d82138b96 0x8fa0a7c14f11ba 0x53e46e814f0432 0x11e468804711bd))) (q (q (w 0x2482120cacb11a1 0x233a127c8f71b26 0x99e310825583ce 0x8e213ec8dd029e) (w 0x260c46f428583ce 0x19043fb8d408527 0x18140ba8461049a 0x16c452a8bd10d5a)) (q (w 0xec62d8c11187e 0x19d40a08115007a 0xb6c3e482c700aa 0x82c10487130046) (w 0x235c51c882f0b02 0xa5434e8a4d1702 0x20d4672838f04f6 0x1c343c387310fde)))) (q (q (q (w 0x7c2c381d30c42 0x2433d898311b2 0x1a3423f82930656 0x1494622800c8047) (w 0x33c463083af13da 0x2f6401180cd1886 0x157c4c1868d1402 0x224a011c67b08fe)) (q (w 0x11c0118293144e 0x902011c9830abe 0x260c01188df062a 0x79c020827d0472) (w 0x218446e814f0c42 0x292410282b28047 0x16cc0fc884711ae 0x22dc3c7871307f6))) (q (q (w 0x1adc449882f02e2 0x237c34e8a270656 0x260c004823f021a 0x23642c7892c8077) (w 0x2401d823f11aa 0x10446e814f0046 0xef42a085de8047 0x35f453a89668077)) (q (w 0x372a01ec4750a86 0x36e40ce82070f7e 0xb7c02b82cb128e 0xcac05480bf05b6) (w 0xfcc3b6847501c6 0x24bc686877c8083 0x14ec49e89570a7a 0x15e32c84a6808f))))))) (q (q (q (q (q (q (w 0x2a60e983290b81 0x1bbc234801f09ad 0x53e0e88e308283 0x5d63778ceb095d) (w 0x1a7452687cb0d69 0x20644f28106833b 0x27cc38681850f1a 0xcac0a487310e6a)) (q (w 0x1094391803e820f 0x1f943c3856907fe 0x27943b7877513e6 0xca44d0836d06d2) (w 0x36e43078dde807f 0x1643b987050eb6 0x3144f9825c8483 0x1d6c21e829f0f0e))) (q (q (w 0xcac02c87730e0a 0xe2c5a48db880b3 0x90602a8240818b 0x97652086ff14c5) (w 0x234a070c4fd01c1 0x172c131427b8046 0x2446c88cf04c7 0x1e45f8427d91ba)) (q (w 0x199418c40798aca 0xa4e33b89850cc2 0x3504231845914cd 0x170c46b83ad07da) (w 0x211c038807909c2 0x9f419481570b96 0x36c46c88d10c0e 0x1e646e80090222)))) (q (q (q (w 0xd7a11fc5cb047d 0x236446888610b86 0x1e446e81110012 0x1e646d827b0a62) (w 0x236a086c10d10c1 0x71c0e684791172 0xf5a03cc8dd00f2 0xbf4470427d8a62)) (q (w 0x11403c429b90ca 0x9f446d42b384f6 0xacc0e381cd08f2 0x21ec03c827b11ba) (w 0x9f62e58ed080f3 0x234203cc07911a9 0x144c14942b3883a 0x8c469805b11a2))) (q (q (w 0x1e446e88df0dbe 0xaee2e583de80b7 0xb1e46b8423153d 0xf9446786ed0b86) (w 0xcdc15942c98d5e 0x43446d82c90567 0x16c03c88dd04f6 0x1c343c38242821b)) (q (w 0x16d41d684e10342 0x36c46c89530276 0xba443041a1866e 0x240d080af11ae) (w 0x43402d88dd00f2 0x9ec15982d8815f 0x236c02d88dd015e 0x29ac1748238815f))))) (q (q (q (q (w 0xe0403c88dd0012 0xeea03cc0af021a 0x1e446880e909fa 0x16e43d810d00b6) (w 0x23a429086e10525 0xfea03cc0091242 0x238203ac14b00ea 0x1e402d40af9da2)) (q (w 0x1e609e85cb11ba 0x1e447e80090575 0x23744698111027a 0x1ea03cc8db0046) (w 0x1ee0b980ab070e 0x252c39b8241019d 0x55c3f48327063e 0x254a055c1d318fe))) (q (q (w 0x211c0408075075a 0x14c403d81190156 0x1ea03ac1d30066 0x6c40e980750f6a) (w 0x234c46a867b0a42 0x2fa203ac8dd0046 0xeb41f68d410cde 0x1d446f407b8cf6)) (q (w 0x237402d807907ca 0x1e616c88dc80eb 0x9bc1a3407580ea 0x172c2908009013e) (w 0x20603a88dd00b6 0x20446e800919e9 0x229c2b2407580ea 0x1d450c88fc8103)))) (q (q (q (w 0x236c01188d30222 0x1b7c28d829280eb 0x237403a88df00b6 0x8c469811111a2) (w 0x2ae272852c80eb 0x1b603680670019 0xfa473c83c913d9 0xeb4028806d00f6)) (q (w 0x24011826b0012 0x1d4357805b11ba 0x1ee0d3825080a3 0x2372028c05111b5) (w 0x14646d80510426 0x2182067c5cb08f1 0xb8447f40e986be 0x466127890c821b))) (q (q (w 0x14446e80c7015d 0x2436340af84f6 0x14446e80af018e 0x9f447240af84f6) (w 0x237400480af121a 0x24fc5b18bb4815f 0x20d422683c1131e 0x35c07582350bbe)) (q (w 0x3a1c298803b1a12 0x13bc23a869d0c0e 0x14414d8479018f 0x237403a802311a6) (w 0x2342057c0af11aa 0x1d40578d9300a2 0x1a7401d80408297 0x2b2c27484f908ea)))))) (q (q (q (q (q (w 0x4640a588f30077 0x23740048023021a 0x1d405780510d5e 0x23dc11f88648083) (w 0x2be02888dd0012 0x2bc46e80c707c9 0x10401188d511a6 0x1ef4255404180ea)) (q (w 0x10446d40af895a 0x23dc13188e08083 0x31e02888dd0012 0x15fc2bc854b19f1) (w 0xf44498bf71cd2 0xf9446781f30dda 0x2374063807500b6 0x4f4067827b0082))) (q (q (w 0xec1f2403d91ba 0x237413d82d911a2 0x84c03a803d00a2 0x91201dc8db11ba) (w 0x92c1578223043a 0x34544c9806d001a 0xfa01ec01f013e 0x21ec06d80a9023e)) (q (w 0x261446b8661007a 0xec3108531003e 0x4f446a81d304f6 0xf646888df11ba) (w 0x41c01fc4db00b1 0xcc02480cd108e 0x1994036800d0942 0x7c4c28c2f0116)))) (q (q (q (w 0x21ec270836d06d2 0x14c43e18bb90052 0x74c13d803b0c42 0x4f419588dd0cf6) (w 0xf646a88d1007a 0x1064c285131099 0x20dc29381251125 0x33418e846912d2)) (q (w 0x10409c86cb0be6 0x1994330813d0a26 0xec46e867b130a 0xe4464484b88083) (w 0xaa2028c51503be 0x82c38687870e62 0x37b403e84e10596 0x4d441b817b05be))) (q (q (w 0x188423482c7136e 0x224c028887b01b6 0x10446f832b01de 0x199433d813d04f6) (w 0xec46e89850cc2 0x224c028887b038a 0x10446f832b01de 0x23444c286610cca)) (q (w 0x237401d827b007a 0x364c46a403d827a 0x10613d813d0222 0x224c43d81df13a9) (w 0x3bc3998acb09c2 0xcac07184750076 0x10409e827b0222 0xfc1da403d807a))))) (q (q (q (q (w 0xdb41958bb909e6 0xa6298802906d2 0x12841f9841b14cd 0x211c01480cd0ffa) (w 0x346b680330092 0x7c617808b00da 0x21ec1e784e109e6 0x19ec02285311772)) (q (w 0xcac02088d111aa 0xf436e86e911be 0x4f446e827b0076 0x74c46a402982fe) (w 0xf4374813d0052 0xfea014c8dd0076 0x325c1aa84c1154e 0x188414288dc8067))) (q (q (w 0xa6014813b0076 0x1e201ec4290fa1 0x171c074403f8052 0xfc01488dd07ca) (w 0xa4430403f91a2 0xec13388dc8083 0x293454780ae808b 0xcac23a80390a62)) (q (w 0x13bc1dd80eb01ae 0x8c01488d30222 0x2354022817f007e 0xfec4ad8ebc8053) (w 0x37e43ff84e10a32 0xcac655887b03de 0x234c01f8111008a 0xa437484690046)))) (q (q (q (w 0x8e46e80410076 0xa61f1888707b1 0xe630485350da5 0x236201dc2cd1241) (w 0x366416f403f8d1e 0x47c00c40419aa6 0x5bc49e818f008e 0x17bc46b40198d3a)) (q (w 0x4c011404591b2 0xd341418a708027 0x1ac44d3892f09ca 0x1a7429c8c851a72) (w 0x204c4ab8815127e 0x8c34a881d0fca 0x20045de866a808f 0x191437c81748093))) (q (q (w 0x65c49740518dde 0xd944974059832a 0x21e403e877d183e 0x205449f881f0e26) (w 0x8c34a881312ae 0x24fc07288d480b7 0x1d60118695102a 0x18e449806311bd)) (q (w 0x307a03cc513014d 0xe92045c60f06e6 0x307c49787ab0c1a 0x27e011877d0ebe) (w 0x235a053c3b711bd 0x2a646c88d3186e 0x1ea057c5390351 0x7742c2820f06ee)))))))) (q (q (q (q (q (q (w 0x237c43d889311ae 0x351c67c8bae818f 0x233c031887a819f 0x35e038819a80c7) (w 0x23a448680f1113d 0x276c5dd844a81cb 0x33427089e081d3 0x2c47c40eb8aca)) (q (w 0x1cdc0e38436820f 0x1f9440a898f103e 0x38c0118695103a 0x10d405c846a821b) (w 0xd400a87290596 0x46607187af0292 0x2042075c0eb0285 0x30ac43d85211996))) (q (q (w 0x207c39b8b89022a 0x49601186210d2a 0x9a086c10d11a1 0x31c1858c85015e) (w 0x234420d843f04a2 0x83c11286050886 0x5dc61b828d119e 0x49408688110b0a)) (q (w 0x20743f2881312ae 0x8c2e786210d2a 0x6ec031402791be 0x4542938c2b01d6) (w 0x207c39b8b890f62 0x8c34a881d0fca 0x3214590872880c7 0x52401a84f1002a)))) (q (q (q (w 0x1cdc06d81c71856 0x20544c7881f0e26 0x8c34a881d0fca 0x2bc3268248818f) (w 0x14e430286d30db2 0x43c155889316fa 0x21ec6fd8633143e 0x207c38982bf0dca)) (q (w 0x2be46d881312ae 0x234406380e3119e 0x236c011869500c6 0x154c02583fa80c7) (w 0x237a025c7b10aaa 0x9e46c802700c6 0x1ec408a852701d5 0x12c45280639712))) (q (q (w 0x4360e9811881d7 0xe64075810f91a2 0x1c4c39b802703a6 0x1f9440a898f103e) (w 0x23640118695103a 0x235437388c2804f 0x204461b828d119e 0x188403b88d101c6)) (q (w 0x8c34a881f0e6e 0x109c15f88ce81d7 0xf2c07588db11aa 0x11cc17a8d8481d7) (w 0xe7c5d7849500a6 0x23441818cf901c6 0x3ac489800b1a8e 0x20544c7881f0e6e))))) (q (q (q (q (w 0x3ae1e580230d2a 0xa9c3a486190719 0x5402f841f1d3e 0x50c0a4871b006a) (w 0x263c39b878f0ea2 0x1c4c05f80e3102a 0x17e0118695103e 0x235443d81f1108d)) (q (w 0x2a430282770a4e 0x2344071805f039e 0x207c38985cf00ee 0x1a54009881312ae) (w 0x2e4764405f8046 0xd408b8729086a 0x2fc07181430292 0x2a1406b40bf847a))) (q (q (w 0x45e44d888303aa 0x1b8c54982d10771 0x6e408b8d471be2 0xcc446b80bf035a) (w 0x1dc1e588db11a2 0x3ac009805f11be 0x1cdc3c788d9004e 0x20544c7881f0e26)) (q (w 0x9e46980230d2a 0x237a02fc4a9014d 0x9e01180270912 0x894221843f00f5) (w 0x16140bb8c3716f2 0x224a03bc3cb0d1e 0x33fc46a807b8376 0x2e2408a800b0046)))) (q (q (q (w 0x11fc02581e1017f 0xe7c77288d681d7 0x7fc10488d11616 0x1c4c40a833305be) (w 0x4660118695103e 0x77431080771021 0x233c44980af06ee 0x1de43d802304a6)) (q (w 0x233c4688031015d 0x20544c7881f0e26 0x1f940dd83ff16e2 0x8c29c8695103a) (w 0x464011869500ee 0x33e4269403191b2 0x351c6de86e703e6 0xc446a88cf10f6))) (q (q (w 0x2342018c8d90232 0xc6018807781c6 0x132c28087910f99 0x18143698403074e) (w 0x193410381fb1616 0xb7c0e988d10152 0x1c4c16e8ded05b6 0x204c4ab8815131e)) (q (w 0x207c19384a90026 0xc403b80230d2a 0x237c01388d901d6 0xec2ac88d2804f) (w 0x9e46f8023004e 0x3762018c5d50045 0x18a01dc0230d26 0x146c5ba406383a6)))))) (q (q (q (q (q (w 0x9a057c90f10a6 0x172401140278076 0x1bea075c0270077 0x8c08cc8db003e) (w 0x3582092c02701d6 0x8c2d48dfb1972 0x2a14056413591b6 0x11b4160807b015b)) (q (w 0x236c0e8884900e2 0x6fc18e899080f7 0x19fc2f682db0a22 0xd42e28093083e) (w 0x1ec3d78149002a 0x38c063813510fa 0x16a407588db11a2 0x49440f87130e6e))) (q (q (w 0x9c34a8815131e 0x234203dc8d30046 0x1ec08880c7800a 0x9c01185cd0046) (w 0x21ec29085b680f7 0x1ec01180130b8a 0x12fc08740eb804e 0x207c389873701d6)) (q (w 0x12a434a8815131e 0x2412075c02300f6 0x17142e48901003e 0x23c2087c023000a) (w 0x1bf4040410d821a 0x4340888531084a 0x1cdc0878013097e 0x20544c7881f0e26)))) (q (q (q (w 0x1f944098957127a 0x1ec0e98695103a 0x1ee01180eb004e 0x8c03d85cd004d) (w 0x16a400582a480f7 0x395c57640818046 0x2fea075c0e3083e 0x6fc3348b070eca)) (q (w 0x235c706867f0bda 0x38c2e285c911b6 0x1152086c98f0046 0x2bd43cc83750172) (w 0x38c07587490e9e 0x207c389810c8173 0x2044688695102a 0x3c06340818046))) (q (q (w 0x8c040840911a6 0x31e247890a8103 0x9c03d80130101 0x43615288f281d7) (w 0x6bc087c2af0ea5 0x3ac005887f11ea 0x16a408681070dc6 0x8c2e485c500f6)) (q (w 0xd405c40eb804e 0x38c0a18149002a 0x41e08b890e8173 0x2be44480af1141) (w 0x1b8c23488c30465 0x6e40e78107015e 0x263c00980b9035a 0x207c40a87370e26))))) (q (w 0x20407580e30d2a 0x8c2e485c500f6 0x43c4f440af804e 0x1e4c1cb885d0dc6) (w 0x102407688d3000a 0x8c2e285c9015e 0x1734013807b0102 0x9e46f8023004e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,139102516093015),(4,2040039),(5,15101255893),(7,123703179010133),(8,4612231007314452406297),(9,35737684910105),(10,102770058244427991996243973),(11,10773348923201055662093),(12,562209614730481802235505721340167413104665),(13,519970067916156165710420768714525250011166),(15,16175112405),(16,69217054268010177034362940),(17,983093),(18,66800826099900788803485832),(19,83571205644313),(20,1035945575999717572),(21,76473450416678704055296052),(22,945823972746265074029241401375),(23,76473450448211048674795655),(24,7583735849),(25,9445818456958840340639),(27,1261046930004410375),(28,1720442135448920143),(29,7584145461),(30,520004632022317031388746804824172711280646),(31,16577650790),(32,419244493120696883570359454141689553387524),(33,3136266277243238670357),(34,1062966621054484580),(35,37783064393050164511891481),(36,980563968031304388031290130508),(37,69823399142050671951781928),(38,15369674905),(39,8892344074404871012511),(40,4888632710787954486007340848881785),(43,138003474981012),(44,1720443779347111959),(45,309518863507718328894718459924),(47,8322490455),(49,7140101503380469256961749458362393),(51,9195020328),(54,9799016488),(55,85767611654165),(56,9731907624),(57,10268778536),(58,1008875040370237465),(59,116551789518869),(60,9335137992517187461333),(62,1387177408666705940),(63,9335083920729994043432),(65,4612235524108890841148),(66,136352327991337),(68,9961593115210722435078),(69,563016480787390495),(70,4422080338314117699579800034803847),(71,1531277205459083284),(73,1035953271506673728),(75,959370085729984564),(76,673453889661777457950715084807),(79,285877394539457385236777142731662171700991690579099668),(81,1031442526463115316),(82,125909182619700),(83,14362312825),(84,130848729628758),(85,14020088499305101877301),(86,5132046381810245613093093396062344),(88,4464548962836026695701),(89,1085494519159070935),(90,389329884951174371177438968872876080586766),(91,1697925785505505309),(92,6896781920934264843065295506767897),(93,4612231007313848705041),(94,8449410521610939695156),(95,69823399142050115551961108),(96,1783494176009527342),(97,76472970819354333479076048),(98,122113313990051684033962001),(99,67707778448783671742898197),(100,544997133670604885),(101,968358592548855860),(103,127008694263944),(104,58491711129414101574376176176523845640),(106,7896165820435117408342),(107,8892312515668482334760),(108,9445746396065931976861),(112,4612068861783472250909),(114,72846267102385315590438942),(115,125905154768936),(116,67299306934979422710215897619965935633),(119,4612077867333123825689),(120,1085491219684401311),(121,1035944470648619049),(122,968361341596360756),(124,117107988783156),(125,1085491220154163353),(126,86321931657268),(128,210013230948383),(129,117108257234996),(130,86321663090740),(132,117108525670452),(133,117107988668468),(134,1035951067718484052),(137,871612556682206555180565241881),(140,117106109448295),(141,968391031631585332),(144,37783101327068511701778476),(148,1720443784045010991),(153,1121528813467656244),(155,9445746390018483814557),(156,9335174021313602404500),(159,9150598488138068787264),(160,76171218979792744208670880),(163,1085484621943218216),(166,5755947168027521040449),(167,10330613544186575724551),(168,4612077867333123833887),(169,46691668930474422019047491903097667604),(170,968361891083747463),(172,8892362087703264919685),(174,25760114974296013619873312450048446942979769491484),(175,1099010815733571789),(176,68009936603160277228454047),(177,140754200338647),(178,75566055071188231870718099),(180,1026938370905743446),(181,544971293066518553),(182,995397782834741403),(183,14020088513050473570349),(184,118211392823449),(188,64985666469539169401208978),(190,1387144423317872660),(192,436896998315261972),(193,1108003719524638873),(194,15385147566805177770004),(195,13960265861),(196,69288544858817991673913228401190445081),(197,1139543212245393460),(198,4058720597063177322528),(199,188022595969046),(200,33854018585804027250221100),(201,563016480385048607),(204,69215615403944834570395701),(206,940872212330932198388464582684),(207,15100198996),(209,113945870675636319288590361),(213,1080990919531618510),(215,1139543211977138352),(217,9298113859840010592280),(218,864778000343506977),(224,8855148790649679781953),(225,224306748031007),(228,6896712539471997919559463507009556),(229,841870561786871402707760619572),(242,127008694263941),(243,16711688304),(245,72846304040971588132962368),(246,1040449721691324548),(248,8302034750494611742760),(250,69294386224976933763602543537994506322),(252,72846267165492339047571497),(253,15384998935372755279892),(256,11363757328498919055401),(257,1085485721589063720),(264,968387730009636996),(265,16711032873),(266,125905692565556),(267,125905155432500),(268,16712073257),(269,1026915284114505769),(271,79169199546399),(272,1080981566433968169),(275,1040457422433624104),(276,1139547611433148629),(277,9076766467047306764434),(278,126455515504681),(279,136352327180329),(280,1108007568553976006),(283,1842040971433844782),(285,1098998719897116820),(286,12545173134338767101957),(291,126455716831273),(298,16711024704),(300,1860055372493676623),(302,29318849472622859036835857),(306,8191322751509248131204),(308,122115527869590596313686079),(310,35187862077464),(312,12618036870511105089543),(313,841868443768254523571012345908),(314,138552692973661),(324,77380550699847784177729733),(325,1080990919531618450),(327,14094852760017815920725),(328,1026943867255783465),(331,1441187618040913952),(334,37783433323410446352719904),(336,14906410425564845801504),(337,120960574447668),(342,116558702321757),(344,77380144848955765042036929),(346,12987016787981033013279),(347,132503634845736),(348,8412152194057900466201),(350,106114751537192),(351,132504104607784),(352,132503030603816),(353,72845455346598220743721105),(354,9445872508951535780004),(359,74357940935341591244529716),(360,123709689479301),(361,1108012517094359175),(363,123709421158521),(369,114859316620756203868667949),(370,12684795956),(371,11074183220),(373,9002857882567748780084),(374,12952436776),(375,12953264180),(376,16710533160),(377,4501428928088258117663),(379,1108007568553533587),(380,117661972242528),(381,841837010110488526825208455188),(383,12987070831177366765599),(386,125909182619784),(387,9445872508950931791924),(388,86441110967250403264249873),(390,210014103380027),(391,15436029993),(392,11806479192864682352657),(395,125909249728676),(397,3137823),(414,66498779238544706425299091),(415,37478951172067865758367772),(416,123710025162956),(417,93097618525725993520513029),(418,9002853371271070253108),(421,277332120254983152427275223071),(422,210015110176847),(425,12987070839973862809632),(427,139100905775156),(429,864777999537676313),(430,968387732492722311),(435,11806479192865621934111),(437,1035933474190000169),(444,77380144821933616515244191),(445,37783433305404295186980889),(446,136903559790678),(447,121504424468540),(450,13909299949570896601113),(452,114859759342613973703311405),(456,9224385467181551575197),(458,1080989269927862368),(460,1697923586482249759),(461,436896998315573313),(464,633901471333117019188083982540),(469,132506520756360),(475,16980295801),(477,4612100396326712680468),(479,105561237233695),(489,999917328669024391),(493,1153060607929049303),(494,7822131122520938152001),(495,1139537163924963430),(503,1040449725718012039),(505,224306412503116),(507,16712114228),(508,990909030104014900),(514,4132561619850535206916),(518,3763572688035064102965),(521,16443416628),(522,16443547700),(524,9445872513898733871156),(530,15238595925285077114912),(532,14094753692918695297071),(534,118210855846020),(535,968391031027605556),(536,15828837692448254369817),(540,108864805740584),(541,4612231007312976191513),(542,122113314260270412334309393),(546,117112082309172),(549,12986944728737727643665),(551,7637744768021773295752),(552,63144577091445783636431305114225197076),(553,4132476041012858945552),(559,1085494518890553480),(567,72846082459332233862955144),(568,7859159749997756579892),(582,77380587498732847335899188),(584,7748326147773932134452),(589,1080990919531618457),(590,9076883578784056729640),(594,8892362091552159506578),(601,33854018585804027250196524),(602,29017724957496355706208286),(605,122060220711062),(607,66526963572767),(608,77379554494589265062920351),(609,74357129229057800562425988),(611,123709353992340),(612,544988887534764064),(613,1531276106215890964),(614,118211795263540),(616,1153045214564884640),(617,9445800442560465469600),(618,74357203016031898994720918),(620,1035953271506206761),(622,37783396461465091195707417),(623,30225949706237499448532996),(627,567642165837541605569224058171043128639508),(634,990910129816936500),(637,36573585103552733375569940),(641,1720443783642538031),(643,15385147560759206051860),(646,1080981566434107478),(651,9003096601389707247822),(654,139103053717710),(683,125909249073204),(691,74960485086491376385949749),(711,1121528813736173783),(714,549492487027695647),(716,13134635782615773773860),(717,945823972488073720587438506014),(720,129757741613220),(722,1697903792789823493),(725,563003285909807135),(733,126459139006505),(747,1724914394565255200),(754,1878069770868924493),(781,123160269267102),(787,13909408037609878831157),(789,1026907584580165662),(810,1927607717301207090),(821,115465919339359775612452942),(825,16106971177),(856,114860939934234693262360653),(860,12617996332615759814681),(870,626472622134718654160500687036),(871,1108009217821393103),(877,8855464094307420651641),(898,222652312633348),(903,68727597662268),(905,3547445),(910,3350799),(912,3547409),(915,3252503),(916,3172975101312455720964),(918,3350807),(921,4612068869480053448724),(923,3547417),(924,3318043),(925,3350811),(933,3219749),(934,3252517),(939,216057927548972),(940,2324523968508660645906),(941,217707194990636),(943,222105241501740),(944,224854020571180),(945,1711436586065436741),(953,218254266122244),(955,15301812265),(956,4464548950739721256985),(958,2361467000100271521822),(959,945823972414286739894553780254),(961,1085494518890045575),(964,14631444625),(967,3547457),(969,299611715862578624195939508249),(971,3252551),(974,12544348973407935283220),(975,3318087),(977,124826092304153396034289690),(980,3318109),(982,117111210000518),(984,127008492937429),(992,940937193163791765516623454228),(999,63477776509001441591300705135129624608),(1009,73752924623179625616556165),(1010,3514721),(1014,3416421),(1016,14363033724),(1017,58492928527078490931552604244706271252),(1022,1842001386330562566),(1026,1080989267780378688),(1028,3481969),(1030,1720442135448510495),(1031,105563585749045),(1032,16107995257),(1040,1080989269122555988),(1041,13909259409475521249305),(1051,9445746396615688159391),(1058,1026906485068455964),(1084,14020912673427523215380),(1094,544988887400046617),(1110,37783027504065619404734508),(1113,1540282755445891091),(1120,68727597793372),(1121,84634253119417909069946900),(1173,16108011641),(1175,210015110283326),(1176,1540282755446382614),(1182,3383639),(1183,3416445),(1186,37783433323428041827393568),(1190,1540282755446104086),(1195,3383679),(1198,87421443301508),(1204,1153054010859307228),(1213,1720443783642357791),(1215,1441187618040832017),(1217,139104932995287),(1218,140754200477909),(1222,7932847631706153353351),(1223,3416405),(1227,12953264168),(1228,10268180520),(1229,4295295000),(1231,29319919527907518889558048),(1235,210015110414430),(1237,8301899612812734611484),(1239,1085494519158989007),(1243,1099002018432434381),(1244,210015110414398),(1246,122060220391559),(1250,1035911485299433496),(1253,132506252263560),(1258,1153054010859290784),(1260,15053106167432971141196),(1261,3320765255823988736044),(1264,1139531666433941652),(1270,121510330744989),(1271,10268082216),(1272,13758939272),(1275,1153060607593439420),(1277,6896712539471997906047565113270292),(1280,1108003719927292039),(1283,3514709),(1286,4464548950739855474713),(1292,16980295892),(1295,139103053660317),(1309,1711436584387518493),(1311,117111746961556),(1312,11806208974137992618001),(1313,4095641104608263618604),(1315,117108257235078),(1316,968361341327933585),(1318,208915598639164),(1321,208915598770236),(1324,16711360564),(1327,3121473),(1331,117112150016204),(1336,33854018585810625662386222),(1339,15385134050507730640915),(1341,1711498158918287452),(1345,3689754181594427990020),(1346,1139531116677685405),(1348,1153045213960839328),(1355,208915598770268),(1357,1026943868463743017),(1378,10330613552982870097937),(1388,8215222669483448878810430521417749),(1392,217709342736460),(1397,15384967400829044949012),(1408,4612235510914549817373),(1413,15384967400829514850324),(1417,1013431975707672733),(1420,4612077876679308206105),(1421,8781650092015765151889),(1423,1099010815599329485),(1425,1117019159479066665),(1426,3579096234050057658412),(1427,1085494518889906311),(1428,1720443782971269151),(1429,544971292261220383),(1430,138548934615101),(1431,1720443782971244575),(1436,4612122919274463871008),(1438,1585320401255964704),(1442,1135039062928752761),(1447,1004420928229703839),(1448,122609976574111),(1453,1711436585461653564),(1458,1040453574142976132),(1459,210014908588079),(1464,544953148775759880),(1465,1035953268821663768),(1471,14094897806459651350560),(1475,544988887400054815),(1479,1720442134375030846),(1482,623995532539951397781544075412),(1483,1035911483957256216),(1484,33853944789827131569438764),(1485,208919893876828),(1487,1035953273653952553),(1488,4501428928088392564768),(1500,4612122918174616682528),(1501,222657614962764),(1505,15827743312241110491157),(1506,12987070831177568526368),(1508,12986944723789791100945),(1512,119861197504711),(1516,1108003719927685279),(1519,981902929958150280),(1520,1026937276561686660),(1527,1040453574142902404),(1528,4501501003276764282912),(1529,12986944728738130567197),(1531,1153045213557817503),(1546,1720437186371412047),(1549,1153054011597529264),(1551,68727597809726),(1552,1153054010859307168),(1561,1085491220154384544),(1563,130857387729111),(1565,125908377288852),(1567,1108005919286091926),(1575,14647165178680061501444),(1577,129757741752484),(1583,16107118633),(1595,1139543212245663908),(1598,139102651064525),(1601,118211392823431),(1605,123709487833223),(1610,1441187618913247257),(1612,125908847075476),(1617,1013430876330262687),(1619,11363757328497979400217),(1621,68725181423645),(1623,127008022667411),(1626,62871706577752443885592712),(1640,131407076245681),(1642,132506252247176),(1644,1035953266204901417),(1648,9335178535360133562461),(1651,633898146307475206246034358448),(1657,4612181467719021535264),(1663,544953148775776276),(1664,15435964457),(1666,125908511531156),(1667,1035953269224972318),(1668,1720443784515035223),(1669,869283245211238428),(1670,210015110283311),(1671,103366625956788304536084501),(1679,12987016787981436035104),(1692,1585320400517324825),(1699,127008694296791),(1701,14094852763865636397081),(1706,7895909108658213396501),(1707,1022438075987951764),(1709,14020088499304699273269),(1712,15436906617),(1713,8302021238599640670361),(1718,132505447014536),(1721,1135033565236396153),(1724,120960574496901),(1726,1540278906819698713),(1745,1387177408666705956),(1746,1720442134777831503),(1747,33853944789819433645621292),(1756,222105711403052),(1762,10330568516986596392967),(1768,210015110160455),(1774,14020088513049668362285),(1781,1842018978516606982),(1803,141304223629408),(1806,88521223381022),(1820,106113677393950),(1821,85772108210197),(1825,1720442135448633391),(1827,1000371018179327175831755169845),(1830,1157557610485874752),(1844,123709890871453),(1845,1927609368179474524),(1848,132506520756388),(1850,139103322218702),(1857,37782363340203724858834988),(1860,12987016787981905371153),(1876,9335137994716412084388)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2683743 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1ee2688a890981 0x2262040c04b11a5 0x2be46c8081017e 0x2a0c20285351829) (w 0x126417d8763003a 0x13bc26e81a308ee 0x21e405788d10f3a 0x263c40f87130d3a)) (q (w 0x204c4ab8815127e 0x7601180270d2a 0x2364040c0811125 0x236404088d0817f) (w 0x7600e808181c6 0x5bc1a982ff13b5 0x6ec08082b5101a 0x24fc34e801d008e))) (q (q (w 0x1f944098957102a 0x8c0138695103a 0x11e03e8450803b 0x2b845ad8c4f1b45) (w 0xe400c877f0efa 0x1f9434e86b102de 0x24bc02380df103a 0x204c4ab85030a62)) (q (w 0x207c3898815127e 0x109200cc0230d2a 0x255c49e8dd11a1e 0x2ac00d40398a62) (w 0x11c00c803914e2 0x140c684892f0d62 0x1a7400e80110a62 0x205449f881f0e26)))) (q (q (q (w 0x20743f2881312ae 0x10ec01180270d2a 0x32d200cc023004e 0x6e15e80710f12) (w 0x46200ec46d0585 0x2ae00c80230076 0x126423b87631731 0x13bc26e81a305f6)) (q (w 0x21e401d88d10f3a 0x24fc40f871300ee 0x1a7440989571b4a 0x20544c780ab004e) (w 0x6601180190d2a 0xfcc06084e50e1d 0x11c06f87fd0ee6 0x44459892f0d62))) (q (q (w 0x369428185310876 0x207c389869d04e2 0x255c49e8815127e 0x1a5440e87e51026) (w 0x13cc4ec40118046 0x1e8c459815a80ef 0x24f4294847b0d3e 0x207c38988788157)) (q (w 0xd0a060c815127e 0xb445b240df929a 0x1ca41658a7681d7 0x234405c8015070a) (w 0x33fc5b88035015e 0x207c38987370d3a 0x9c34a8815131e 0x187405440358046))))) (q (q (q (q (w 0x11c25a82790836 0x13ac023cc1f134e 0x294c38786230bc2 0x207c38983370b9e) (w 0x204c4ab8815127e 0x2a631080230d2a 0x18bc04d80170345 0xa042658547069a)) (q (w 0x182c72181d7134e 0x1d5c3ed874716ce 0x1c9439687270e96 0x8f400a81450246) (w 0x30434e80030002 0x20544c787210e6e 0x206c404881312ae 0x1a5440f871300fa))) (q (q (w 0x173c01140018046 0x48427c80468007 0x205449f80c109d2 0x1c4c03e881312ae) (w 0x8c34a8003103e 0x178426f40178c42 0x5c54b88230932 0x2fc46880010006)) (q (w 0x24fc4c780c10152 0x640138695102a 0x240a000c0350046 0x30cc46a401781ca) (w 0x166c14189a70a4e 0x16c20384e109d6 0x24fc19b8a530e1e 0x1a544098957102a)))) (q (q (q (w 0x142023c02311b6 0x235423488cf057e 0x236c00b804710f6 0x9c01a81ad0002) (w 0x225a000c0230032 0x23ca00bc8e101e2 0x243444d88ff0096 0x299c1c883fa806b)) (q (w 0x14542638ca300ae 0x60408000808f 0x235400bc00b002d 0x308437788ce8097) (w 0x171405c81ad11aa 0x27c30789a70a4e 0x263c4ab807d0096 0x204c06087370e26))) (q (q (w 0x1a54469881f102a 0x12e01d88db0046 0x15e01185c90001 0x236c46980170219) (w 0x16a402580e300ae 0x6401380230002 0x7fc02282f88003 0x294c5ad80178bb2)) (q (w 0x24fc2548337194e 0x1a5440f8713102a 0x5c52940458046 0x205449f84a905be) (w 0x8c34a881f0e26 0xcf40368304802f 0x224c43d88d70a2a 0xbe46858017063a)))))) (q (q (q (q (q (w 0x11401184a90006 0x4fc378807a802f 0x11400b89ab112a 0x12a4357869311aa) (w 0x134200bc6210046 0x233c37788d11c72 0x343429388d5001e 0x1a54409895700b6)) (q (w 0x5e00b88db0046 0x21ea022ce390281 0x12e6858893008e 0x225437889ab00f5) (w 0xbe401186930096 0x8c25486af11aa 0x400b80db019a 0x12e31080270032))) (q (q (w 0x22544d5804710f9 0x235446888db008a 0x33407180db0096 0x6401386af002e) (w 0x24a00bc0010952 0x16a4357801f008a 0x12a446a82f911b6 0x400b803b0046)) (q (w 0x2f7a000c019004e 0x211c6a380710036 0x233c46988d910f6 0x263c05c81ad036e) (w 0x205400187370e26 0x67c34a8cab103e 0x64013802311aa 0x14443d40038002)))) (q (q (q (w 0xafc46c819f1956 0x236c46a8469119e 0x6401380230006 0x51402c8b708007) (w 0x191c0f984d2802f 0x11a415f86ef10f6 0x2bac2e2820c8037 0x14c00a8cd5073e)) (q (w 0x5c4c7802301c6 0x255c03e875b0e9a 0x204c04587370e26 0x1a54060881f102a) (w 0x236c46a819f01c6 0x9c01180030076 0x339a001c0010032 0x30ec46b40158796))) (q (q (w 0x19ac06685cf05f2 0x201c38283c1006e 0xb8c3b0875f1ba2 0xdc41b986b901be) (w 0x150c329847308fa 0x12a434e8d7d165e 0x205449f8713023a 0x24f440f873712ae)) (q (w 0xc01186951026 0x600c80270002 0x63c255811f0785 0xe1f8853b08f6) (w 0x13fc07185a50081 0x17843cf87a90006 0x294c723816f0f26 0x1a74214870f16b6))))) (q (q (q (q (w 0x207c389878f0656 0x24fc4098957127a 0xec0118695102a 0xde0ef8046802f) (w 0xee3138ad904d1 0x1a74409893d113a 0x24fc529840701de 0xcac3878695102a)) (q (w 0xec44240458046 0x24f464c8045006e 0x101c270869d1026 0x1a5440a893f14a6) (w 0x334011832b0e1e 0xee011800f11a2 0x1e843e9800309fd 0xec0be80c10ec2))) (q (q (w 0x10a449e8713001e 0x207c3c7881312ae 0x205449f8a53080e 0x8c195870f0d2a) (w 0x6400080750026 0x341c011403b804e 0xdc42240458b52 0x13840118c99008a)) (q (w 0x35c4254045819a 0x67456c84c5087a 0x11443f889711f2 0x3bc49e881f0f1e) (w 0x294c203881304b2 0x1c3c34a8815127e 0x36c011800f0656 0x17146d3400f802e)))) (q (q (q (w 0x4a4389817d0182 0x101c409881f12ae 0x1a5440a893f14a6 0x116011832b0e1e) (w 0x131421e80d7109d 0x243c44d819d15b2 0x38c06d800f1106 0x294c12c8407008a)) (q (w 0x1e3c19580ef0e1e 0x24fc409893d103e 0x5c0118695102a 0x9c00080190076) (w 0x14fc2a2819c801f 0xdbc3c38ba1127e 0x38c19581b9192a 0x226200bc69d01b6))) (q (q (w 0x3340058d55006e 0x3c071801711a2 0xee01380190002 0x31c00b85c50069) (w 0x8c071803b11fe 0x3c0008019004e 0xcac0b58022802f 0x11a46b68160806b)) (q (w 0x1ec651806d0de2 0x145401b81df01ee 0xee00588811132 0xb7c2cb84290081) (w 0x1c4c0c28b0b12ae 0x205440980c10f1e 0xcac34a85a5103e 0xec46840418046))))))) (q (q (q (q (q (q (w 0xd41c086af0d26 0x3c00980410046 0x23540138001002e 0x7c11040018032) (w 0x8c2e98901001f 0x139a009c0010016 0xb7c21482050baa 0x3043c7871312ae)) (q (w 0x13e440f88151026 0x8c07186950776 0x67a00bc8d10656 0x7ac47440199956) (w 0xd601185cd0ba6 0x21ec46181f3026d 0x236c23480350dde 0x1a5440f873701c6))) (q (q (w 0x234c0cf85d50046 0x8c00080170032 0x1dda009c013004e 0xc401188db003e) (w 0x6600f8a9a802f 0x342018c5d30045 0x139429c845300ba 0x2234279881f0e6e)) (q (w 0x20743f28d39069a 0x8c34a881312ae 0x3040c440358baa 0x234440a80e309de) (w 0x175401186950062 0x9c000801711aa 0x8a009c0230026 0xcac01e4031806a)))) (q (q (q (w 0x1cdc3c78dc50182 0x204c4ab881f0e26 0x8a01ac0230d2a 0x400b84a905ae) (w 0x4402d403b8026 0x255c01a88d50a06 0xd601186951026 0x8c487801911e5)) (q (w 0x1e5c001401981c6 0xe4358804914e2 0x140c68485310022 0x24f440a893f0d3a) (w 0x20743f2881312ae 0xd400c80230d2a 0x7c14884b28007 0xdcc47982011ba2))) (q (q (w 0x2534258847506e2 0x150c0188d4b11b6 0xc08e8d7d165e 0x255c49e881f0e26) (w 0x175401186951026 0x9c009803b0046 0xd02000c8610002 0xe03881f10756)) (q (w 0x2f442aa8c8304c9 0x128c285851d075e 0x46340847f13c2 0x153c6a383cb01d5) (w 0x335459387ac8027 0x121c367401980da 0x9e34781ab0516 0x1cc469845f11a9))))) (q (q (q (q (w 0xb445f040318002 0x243c1e58d470016 0x40398031120a 0xd6160846e8063) (w 0x234a018c03111b1 0xc40008039844e 0xee73481648063 0x33a018c03111b1)) (q (w 0x41ca890100e6 0xe401185cf0c42 0xc646c80010062 0x2540a88035043d) (w 0x196c24e8d631126 0xfec28284a10cae 0x6452383c70906 0x1e0c23489cb028e))) (q (q (w 0x237c195800100e6 0xc446a8023000a 0xc425482f911b6 0x266400040358046) (w 0x265c0004035806a 0xf631088108073 0x402680350046 0xd417c8022806b)) (q (w 0xc646c80310952 0xfbc21c83af03d9 0xd600088d30796 0x3fc0ec895d0acd) (w 0x28ec270887b1af2 0x224c053832b149a 0x1a5440a893f097e 0x434980350952)))) (q (q (q (w 0x8c1c085a90062 0xd6000813b1336 0x24fc4678d5b11a1 0x16a40188035102a) (w 0x8c05380230d2a 0x23c0218930806b 0x2054409898f127a 0x14c401186950326)) (q (w 0x2864468840d11be 0xd601c80348083 0x224c4cb83bf0045 0x1cc1e589f10306) (w 0x16a40188035007e 0x8c6b080318002 0x234201ac001009a 0x24f44ab88d9051e))) (q (q (w 0xc429886951026 0xd417c8023006a 0x7ea01ac8d30046 0x2054156806f101e) (w 0x12fc4498695150a 0xeac1fd804d11a2 0x24ac10180731ac2 0x401a80310046)) (q (w 0x235470b83da807f 0xeac10183fb007e 0x358449585c900e6 0x401188d911be) (w 0xfe46780350062 0x384330803b10f5 0x1524093839f097a 0x121446a84a519aa)))))) (q (q (q (q (q (w 0x80c46883fb0332 0x24ac039804d0756 0xc401a80011ac2 0xe4467803f0046) (w 0xd603581ec8063 0x60a01cc1e503d9 0x1a4c117403b93e2 0xee201fc0310046)) (q (w 0x186c21f835d186e 0x4b41f78bef09aa 0x1e1e5868f000e 0x10e011830f0061) (w 0xd41f483b111ad 0x32bc1e58007001a 0xc42e980010086 0x1e0c01c40358046))) (q (q (w 0x153426982b10073 0x7dc07d86ef08d2 0x42ea88db006a 0xd601f80230062) (w 0xde2008cc7d0021 0x340b381a50726 0x198c2a987e3137a 0x7e40c183fb0cae)) (q (w 0xfc0f1812b0062 0x16ec000803502e2 0x8c01885d511b6 0x32bc1e5822a807f) (w 0x401a803f0d1e 0x5e00b80308003 0x10201ac00111a5 0x8c00b80310b9a)))) (q (q (q (w 0x417c80350002 0xa5a000c023002e 0xc843f484b30f1e 0x6342b2841b065a) (w 0x734270851d133e 0x3e41458b44802f 0x4484801f1a0a 0x94400082ce8047)) (q (w 0x8e02f80228063 0x28c1e6806707d1 0x143201ac001075a 0x162400f80d5000a) (w 0x8c002803501ce 0x161416940358002 0x24741d680a30d1e 0x7c00085d50b9a))) (q (q (w 0x3c01a403f806a 0x160118005007e 0x2372007c00105e1 0x39c7544005800a) (w 0xbc400240238002 0x7c10c40358002 0x27ba002c005006a 0xd1412840358002)) (q (w 0x10600080a4807f 0xbb2021c23700ed 0x147c30040458002 0x1abc08480bd1aae) (w 0x11e0008671000a 0x233a024c4011731 0x21ec05b804b85da 0xeb46298317008e))))) (q (q (q (q (w 0x40738005003e 0x317a002c8d50d2a 0x160208005003e 0x8da020c53905e5) (w 0x1dc191873b02ba 0x165402084f309ca 0x10634e853906de 0x27b2002c00511b9)) (q (w 0x11fc1fc80f50422 0xbc400240478002 0x14541fc404d8002 0x7c33940518002) (w 0x14004804d11b2 0x105467081ca800b 0x9cc54b401f8002 0x27bc43040218042))) (q (q (w 0x4010404d8002 0x60c003800c8043 0x1a3c0af8caf0aae 0x1e00084150b0a) (w 0x369452480bb108d 0x16ac34e80fd1126 0x3cc27788d910f6 0x1a5440980b712ae)) (q (w 0x42af8007000a 0x14e02688df11ba 0x3f470e80f502f1 0x60a02bc0010256) (w 0x16663b8e710cc6 0xbdc0b386630a2d 0xb9c21684870922 0x149c25d8059042e)))) (q (q (q (w 0x1f9402b887b17e6 0x224c40e812b02e2 0x105446884bf0d2a 0x14c46e8001000a) (w 0xe04026808511a6 0x14c62f804c80a7 0x248c24d8b2280af 0x15c4838871009a)) (q (w 0x1734474405380a6 0x42af82ef000e 0xfec30a8030800f 0x1a3c4d78c3702be) (w 0x271400084150b0a 0x17644c781cb042a 0x1a54460831d102a 0x1c43281b30106))) (q (q (w 0x400288df0d3a 0x1c0c588628063 0x1e4cd80010062 0x443382ef11c5) (w 0x23ac2ea899a8063 0x14c018800705de 0x14c13640578002 0x15c43785d50002)) (q (w 0x1e0298031000e 0x1c43882ef11d9 0x7d2003c00100a6 0x1a5440a88130192) (w 0xedc13a84750d3a 0x142c488d1014e 0x1e00386210952 0x21840038c5f0069)))))))) (q (q (q (q (q (q (q (w 0x19a400f400791ba 0x39c2f68c7706ae 0xab413a801f8002 0x722018c00511a2) (w 0x237c29a801f1c76 0xc401085650ad6 0x1cdc4c7893f0fca 0x1a5440f8815103a)) (q (w 0x4ec0e9800511a2 0x7e00080e7000e 0xc646880b109f5 0x4ec1c08085003d) (w 0x1554261401f800e 0x19842fc810507f6 0x106436689f7091a 0x407a8a8506ae))) (q (q (w 0x94143803e80a7 0x1e2458d8091089e 0x148c03f81db17a2 0x39c20a8a85143e) (w 0x9d2012c00100e2 0x1427082ad00a6 0x94246403f8abe 0xa840668e3b063a)) (q (w 0x2eec42388df13f6 0x3a2401085270a6a 0x1bdc073803f0aca 0x224c2af88d30702) (w 0x207c39b878f097e 0x347c40a893f131e 0x236c34a881d0fca 0x4ec018801f11a2)))) (q (q (q (w 0x400381d3000a 0x7e00f88db0baa 0x15942b5852b0091 0x3d400e402196fe) (w 0x71c469884710f6 0x1f94010843103a2 0x224c130898f12ae 0x230440a8813103a)) (q (w 0x1a7434a81930e1e 0x1c2c488df04ea 0x234400f88cf0c42 0x233c0c58001000a) (w 0x12a003c001003e 0x236c2ea8001003e 0x29ec0e54007800e 0x76000898f127e))) (q (q (w 0x114c50384011cd5 0x141a00fcac50392 0x13c439881530672 0x1c46e4021838e) (w 0x9600082f1000f 0xc60008a59000d 0x344de8c83169d 0x420a8b1f0aae)) (q (w 0xc60188860807f 0x1446f89831431 0x1a44234049800e 0x18dc08a825d07da) (w 0xbac2d08c3f063a 0x85c08283b102b2 0x19bc5008bd9001a 0x105407a803f0ce2))))) (q (q (q (q (w 0x400381630d1a 0x14d4295801e807f 0x2cb4580802106f6 0x224c01f887b1c76) (w 0x4ec2c4869d0b56 0x74c01286af04ea 0x124467800511a2 0x7e018800703ce)) (q (w 0x16bc1b687590ca9 0x33cc0698bc3065e 0x6045dc839b1672 0x11d40e9869d0a62) (w 0x7c46980218002 0x234446c8275119e 0xc4004800503ce 0x236c02486af000e))) (q (q (w 0xc60008a58803f 0xfe03080690019 0x236400f85cb0049 0x422003c0070012) (w 0x407c401f8002 0x12600082e4804b 0xfda025c0010215 0x420940538002)) (q (w 0x166000842e80af 0xcfa02dc00101e9 0x4222405d8002 0x19e00082b880c3) (w 0x1332034c0010195 0x427a406b8002 0x1c6000830680df 0x25a03ac0010545)))) (q (q (q (w 0x4081407b8002 0x1fe000813280fb 0x39a015c0010055 0x417740818002) (w 0x21600084708107 0xc22000c0010235 0x70c39c8087016a 0x6f411b875f1d06)) (q (w 0x13e4197832312fe 0xc4491408789d2 0x39d422d802a8117 0x2043718023058a) (w 0xb418d80868047 0x13e40e783110716 0x24fc5cd801c805b 0x2f440c3401d8d3a))) (q (q (w 0x13c589800d0a12 0x16c2a784691916 0x2fdc1fd404f83be 0x23e059830e810f) (w 0x13446d858f11ba 0xb2048c00711aa 0xd6c423836f06ce 0x13c00188d91126)) (q (w 0x21ec40f878f0166 0x1a5440a801d09fa 0x163c46e83810122 0x236c01188df0102) (w 0x14468800711aa 0x236c2c788dd0b9a 0x2362001c00711aa 0x235446d80030166)))))) (q (q (q (q (q (w 0x1144674003800e 0x163c46e808f0006 0xe00388d511b6 0x760ef80d9010d) (w 0x8e43d8e3b0e65 0x275423485190039 0x8c46a81df0dd2 0x11d446d8b191126)) (q (w 0x2374018825510c2 0x286446982f911be 0x1c00288d10006 0x761be89068007) (w 0xc31080271255 0x1c46a800f11ba 0x18840138d008047 0x1c46a80230006))) (q (q (w 0xbe400788dc8047 0x9e00380050046 0x2446c85cb0005 0x1401182f911ba) (w 0x102001c007004e 0x2b2002c5ab09ee 0x1e236805b007e 0x8b4123824b0119)) (q (w 0x554032898d03fa 0xc4c10d807a8047 0x1bc034816d049a 0x110401140278006) (w 0x9c006812d07a6 0x403e806b08ae 0x1bc01a850b0a3a 0x173445140018b52)))) (q (q (q (w 0xc04988ec8047 0x9c2d58022804f 0x24542e9891e8047 0xa22011c0030046) (w 0x184c1e882310866 0x237c37980230d1e 0xd402c852113da 0x9e001806f09c2)) (q (w 0x138448f8b87113d 0x222a016c1b500de 0xd41b78b87002e 0x1a3c118852709c2) (w 0x5e037851d07a2 0x149c00b84c91145 0xb434783d10462 0x1bc28e81b509c2))) (q (q (w 0x23b45c38894802f 0x1bc2708001002e 0x133c3d84001836a 0x446f8b950046) (w 0x1bc01a84e1004e 0x623f805700fa 0x218c43884bf10b5 0x70449140018002)) (q (w 0x2354469800111d6 0x23ec1ee88f28003 0x224a000c00111c2 0x1a54409895712f6) (w 0xc683401791ba 0x207439b87e500c6 0x237425f8695103e 0x234c468801711be))))) (q (q (q (q (w 0x646a8001119e 0x5e03589bd0019 0xd2011c06b008d 0x2d4400b40278ba6) (w 0x460088c7d004a 0x237a00bcb8f0321 0x8c008887b016e 0x5c4dc40118d2a)) (q (w 0x4446e40178d3a 0x233c46988d10002 0x46013890a8003 0x32000c00111a9) (w 0x32011c0250096 0xc315400d80d6 0xc31086da804b 0x4c4097800c805b))) (q (q (w 0x425f802d004a 0x208447d400d91ba 0xc0008621001a 0x340b48906801b) (w 0x2442006c0030002 0x4310800d072a 0x2014476400d8006 0xc0008621001a)) (q (w 0xf2c039803a8003 0x224c6b085d30d1e 0xc25f88d710c2 0xc0088868801b) (w 0x3a4062400d801a 0xdb40e98383053e 0x2f24538401186d2 0x174352830d171e)))) (q (q (q (w 0x237c00388470532 0xa5443d88db167a 0xc8c00b400784ae 0x28341c58257000e) (w 0x74c40989570f1e 0x235c08983991126 0x207c39b8815131e 0xc34a881d0fca)) (q (w 0x27402a8088800f 0xe7c2cc40178142 0x111c2b083e70da6 0x29c41f9871d002e) (w 0x9629a844a802f 0x37ac02a8099029d 0x941f980170fe6 0x174130825b04be))) (q (q (w 0x211c5e480110ef2 0x1e3c46f8a8501ae 0x204c4ab87ed0e42 0x1b446d81d3167a) (w 0x235c089887b00b6 0x207c39b8815131e 0xe64449881d0fca 0x1c1b4836d0d2a)) (q (w 0x179459240118006 0x4434e8bc51bba 0x35842e283cb000e 0x20743f28815127e) (w 0x19c46b81d30d2a 0x400688d50006 0x1e001803c8003 0x234c46788dd0002))))))) (q (q (q (q (q (w 0x1dda006c0450003 0x3600680118006 0x5e4c7893f0f81 0x21c448880670089) (w 0xc0008083001a 0x2dca006c00f0003 0x400680670012 0x940188000804b)) (q (w 0x40048b9f0006 0x2372000c003001a 0x1f3a006c00100be 0x24fc4ab87e51bba) (w 0x1a5440a8813103a 0x233c46b81d30b8a 0x134001869d0a62 0x3c46e800d0002))) (q (q (w 0x236413a8020801b 0x86a010c6af11a2 0x2ac3ee40258bea 0x14c452188ad0aca) (w 0xee2eb8d0c805b 0xf6006801111b9 0x1b2a01fc00311ad 0x2e5a017c049005e)) (q (w 0x106004803f0062 0x212023c03d001a 0x115c01586c9004a 0xc03084a10a3a) (w 0x940178022804b 0x8a433086650cce 0xc02988df0dba 0x8e01e800d11b6)))) (q (q (q (w 0x1a7459c80431741 0x1dc0168bf0804b 0xda46dc87610e72 0xfec20d8005004a) (w 0x28fc11d8945053a 0x235c46c8173003e 0x74c01d869d029a 0x14c00480030a62)) (q (w 0xf400680470002 0x2400684d90046 0x1fc2002c003007a 0x84000400d8952) (w 0x400680470012 0x64678005007a 0x79c46e8011008a 0x173c46e40018002))) (q (q (w 0x3c002c001007e 0x600280010426 0x2352002c5c7001d 0x30c4b440018002) (w 0xc03c86e308d2 0x153473a8070801b 0x360d7800d056e 0xfa00fc01f006d)) (q (w 0x247a010c861004e 0x401885c70072 0x8e0458035007e 0x8c437807f10e1) (w 0x86000802111a6 0x237c006c6e30019 0x8e01f80010ba6 0xd9c1c4834b125d))))) (q (q (q (q (w 0xdbc5958c1f04fe 0x207c3c7869d0372 0x204c4ab8815127e 0x4c6b040258d2a) (w 0x401280031126 0xfc2e280230042 0x35cc15f80148027 0x3934234800d119e)) (q (w 0x5c40a400d8006 0x1a5406e84fd0d3a 0x67c467801b001a 0x400985d30016) (w 0x236c469803f0042 0x403f88dd0017 0x241c002801c801b 0x36005803f001a))) (q (q (w 0x248c00480051239 0x1601f800b001a 0x12a44498b29014d 0x1434a881312ae) (w 0xdfc03a400b919e 0x358400f8019165a 0x157c02f86af05f2 0xc00284a90002)) (q (w 0x2374022800b119e 0x3c005c8dd0022 0x34020800a801b 0x144c02486ca8023) (w 0x2902009c0530272 0x13844238a4d14be 0x224c019883703d2 0x4c46f8b2d01de)))) (q (q (q (w 0x19843328051136e 0x14c0028469130a 0x2c008800d0dd2 0x171c1ef40118002) (w 0x14254803f11be 0x2c008800d0012 0xa246688c1a8027 0xe841fa80290822)) (q (w 0x12a423480130d5e 0x2c3748009000a 0x600180110002 0x2401f81e706d5) (w 0x236c0058001001a 0x1646e80070003 0x33640004007801e 0x174400040038006))) (w 0x1400480070006 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h28 h44 h52 h58 h59 h63 h64 h91 h92 h100 h108
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have good : Claims4 f s2683743 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3821,(R u1 Z3 1),(R u1 Z3 1)⟩,Z894,(R u37 Z1908 37),(R Z2803 u117 117)⟩,⟨⟨Z288,Z3951,Z288,Z288⟩,(R u21 Z1143 21),(R u121 Z2096 121),(R u121 Z2978 121)⟩,⟨⟨Z500,Z4125,Z500,Z500⟩,(R u92 (R Z1441 u91 91) 92),Z2353,Z3322⟩,⟨Z713,Z1606,(R u57 Z2490 57),Z3612⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z962 u17 17) u27 27),(R u37 Z1961 37),Z2859⟩,⟨⟨Z379,Z3977,Z379,Z379⟩,Z1197,(R Z2166 u108 108),(R u57 Z3112 57)⟩,⟨⟨(R Z533 u27 27),Z4152,(R Z533 u27 27),(R Z533 u27 27)⟩,Z1503,Z2374,Z3399⟩,⟨Z771,Z1729,(R Z2590 u116 116),Z3651⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3897,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u92 Z1029 92),(R u101 Z1999 101),(R Z2908 u116 116)⟩,⟨⟨(R u65 Z441 65),Z4039,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1227,(R Z2221 u108 108),Z3199⟩,⟨(R Z586 u28 28),Z1529,(R u63 Z2399 63),Z3458⟩,⟨Z787,Z1785,Z2646,Z3719⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z3924 u27 27) u91 91),(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1085 21),(R u100 Z2049 100),(R u121 Z2935 121)⟩,⟨⟨Z474,Z4068,Z474,Z474⟩,(R u92 Z1317 92),Z2329,Z3303⟩,⟨Z647,Z1550,Z2437,Z3525⟩,⟨Z808,(R u100 Z1857 100),Z2767,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R u65 Z21 65),(R u65 Z21 65)⟩,Z901,(R u101 Z1932 101),(R u63 Z2814 63)⟩,⟨⟨(R Z326 u5 5),Z3957,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1166 85),(R u121 Z2109 121),(R u121 Z2982 121)⟩,⟨⟨Z504,Z4131,Z504,Z504⟩,(R u92 (R Z1445 u91 91) 92),Z2359,Z3327⟩,⟨Z719,(R (R Z1628 u28 28) u64 64),Z2541,Z3616⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R u65 Z68 65),(R u65 Z68 65)⟩,Z981,(R u37 Z1972 37),(R u52 Z2866 52)⟩,⟨⟨Z402,(R (R Z4018 u27 27) u91 91),Z402,Z402⟩,Z1205,Z2170,(R u121 Z3138 121)⟩,⟨Z543,Z1512,Z2383,Z3427⟩,⟨Z775,(R u100 Z1749 100),Z2594,Z3666⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3903,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2019,(R u57 Z2923 57)⟩,⟨⟨(R u65 Z450 65),Z4043,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u57 Z1242 57),(R u37 Z2281 37),Z3206⟩,⟨(R (R Z591 u28 28) u44 44),Z1536,Z2409,Z3488⟩,⟨Z791,(R u100 Z1798 100),(R u52 Z2652 52),Z3735⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3931,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1105 85),(R u100 Z2054 100),(R u121 Z2939 121)⟩,⟨⟨Z478,Z4072,Z478,Z478⟩,Z1331,Z2335,Z3307⟩,⟨Z660,(R u63 Z1557 63),(R (R Z2460 u44 44) u64 64),Z3557⟩,⟨Z812,(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z2776 u53 53),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3854,(R u1 Z37 1),(R u1 Z37 1)⟩,Z924,(R u101 Z1937 101),(R Z2829 u53 53)⟩,⟨⟨Z335,Z3964,Z335,Z335⟩,(R u85 Z1170 85),(R (R Z2138 u44 44) u58 58),(R (R Z3050 u91 91) u127 127)⟩,⟨⟨Z509,Z4138,Z509,Z509⟩,(R u21 Z1458 21),Z2366,Z3337⟩,⟨Z723,(R u92 Z1637 92),Z2551,Z3620⟩⟩,⟨⟨⟨Z87,Z3880,Z87,Z87⟩,Z1001,(R u101 Z1985 101),Z2887⟩,⟨⟨(R u1 Z408 1),Z4025,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1217,(R (R Z2195 u44 44) u59 59),Z3178⟩,⟨Z556,Z1516,(R u63 Z2388 63),Z3433⟩,⟨Z779,(R u100 Z1754 100),(R Z2620 u59 59),Z3689⟩⟩,⟨⟨⟨Z139,Z3911,Z139,Z139⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2031,(R u57 Z2927 57)⟩,⟨⟨Z462,(R (R Z4054 u27 27) u91 91),Z462,Z462⟩,(R u121 Z1271 121),(R u101 Z2310 101),Z3210⟩,⟨(R u92 Z603 92),Z1542,Z2417,Z3505⟩,⟨Z795,Z1808,(R u52 Z2660 52),Z3747⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3937,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1109 85),Z2061,(R u121 Z2943 121)⟩,⟨⟨Z488,Z4114,Z488,Z488⟩,(R u92 Z1433 92),Z2342,(R Z3312 u127 127)⟩,⟨(R Z670 u69 69),(R u63 Z1569 63),Z2475,Z3564⟩,⟨Z818,(R u37 Z1879 37),Z2792,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3861,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z930 u81 81),(R u101 Z1941 101),Z2851⟩,⟨⟨Z374,Z3971,Z374,Z374⟩,Z1190,(R (R Z2143 u44 44) u58 58),(R (R Z3099 u108 108) u116 116)⟩,⟨⟨Z516,Z4145,Z516,Z516⟩,(R u85 Z1493 85),Z2370,Z3352⟩,⟨Z747,(R u92 Z1650 92),(R Z2566 u58 58),Z3639⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3885,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u92 Z1020 92),(R u101 Z1995 101),Z2900⟩,⟨⟨(R u1 Z421 1),Z4031,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1223,(R Z2217 u108 108),(R (R Z3184 u58 58) u64 64)⟩,⟨(R Z563 u91 91),Z1520,(R u63 Z2392 63),Z3447⟩,⟨Z783,(R Z1763 u97 97),(R Z2642 u116 116),Z3713⟩⟩,⟨⟨⟨Z152,Z3918,Z152,Z152⟩,(R u21 Z1080 21),(R u100 Z2044 100),(R u121 Z2931 121)⟩,⟨⟨Z470,(R (R Z4058 u27 27) u91 91),Z470,Z470⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2317 101),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z622,Z1546,(R Z2432 u127 127),Z3519⟩,⟨Z804,(R Z1817 u97 97),Z2753,Z3756⟩⟩,⟨⟨⟨Z262,Z3944,Z262,Z262⟩,Z1129,(R u57 Z2074 57),(R u121 Z2974 121)⟩,⟨⟨Z495,Z4120,Z495,Z495⟩,(R u92 Z1437 92),Z2346,Z3317⟩,⟨Z697,Z1587,(R Z2484 u108 108),Z3598⟩,⟨Z823,(R u101 Z1895 101),Z2796,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R u1 Z5 1),(R u1 Z5 1)⟩,Z897,(R u37 Z1910 37),(R Z2804 u117 117)⟩,⟨⟨Z290,Z3952,Z290,Z290⟩,(R u21 Z1144 21),(R u121 Z2100 121),(R u121 Z2979 121)⟩,⟨⟨Z501,Z4126,Z501,Z501⟩,(R u92 (R Z1442 u91 91) 92),Z2354,Z3323⟩,⟨Z715,Z1608,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3613⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,Z968,(R u37 Z1969 37),(R u52 Z2860 52)⟩,⟨⟨Z396,Z3978,Z396,Z396⟩,Z1199,(R Z2167 u108 108),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R Z538 u27 27),Z4162,(R Z538 u27 27),(R Z538 u27 27)⟩,Z1504,Z2375,Z3417⟩,⟨Z772,Z1730,(R Z2591 u116 116),Z3661⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3900,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u92 Z1032 92),(R u101 Z2000 101),Z2909⟩,⟨⟨(R u65 Z443 65),Z4040,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1228,Z2222,Z3200⟩,⟨(R (R Z588 u28 28) u44 44),Z1530,(R u63 Z2401 63),Z3460⟩,⟨Z788,(R (R Z1788 u33 33) u36 36),(R u52 Z2648 52),Z3722⟩⟩,⟨⟨⟨Z175,Z3925,Z175,Z175⟩,Z1102,(R u100 Z2050 100),(R u121 Z2936 121)⟩,⟨⟨Z475,Z4069,Z475,Z475⟩,(R u92 Z1325 92),Z2330,Z3304⟩,⟨Z648,Z1552,(R (R Z2456 u44 44) u64 64),Z3530⟩,⟨Z809,(R (R (R u100 Z1865 100) u108 108) u116 116),Z2768,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,Z903,(R u101 Z1933 101),(R u63 Z2815 63)⟩,⟨⟨Z331,Z3958,Z331,Z331⟩,(R u85 Z1167 85),(R Z2112 u97 97),(R u121 Z3027 121)⟩,⟨⟨Z505,Z4133,Z505,Z505⟩,Z1447,Z2361,Z3328⟩,⟨Z720,(R (R Z1629 u28 28) u64 64),(R u52 Z2542 52),Z3617⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3876,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z983 u81 81) u91 91),(R u37 Z1973 37),Z2869⟩,⟨⟨Z403,Z4019,Z403,Z403⟩,Z1213,(R (R Z2191 u44 44) u59 59),(R u121 Z3150 121)⟩,⟨Z545,Z1513,(R u63 Z2385 63),Z3428⟩,⟨Z776,(R u100 Z1750 100),(R u52 Z2597 52),Z3668⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3907,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1060 85),Z2020,(R u57 Z2924 57)⟩,⟨⟨Z455,Z4046,Z455,Z455⟩,(R u57 Z1245 57),(R u37 Z2287 37),Z3207⟩,⟨(R u92 Z594 92),Z1539,Z2412,Z3489⟩,⟨Z792,(R u100 Z1799 100),(R u52 Z2654 52),Z3742⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3932,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1106 85),(R u100 Z2055 100),(R u121 Z2940 121)⟩,⟨⟨Z479,Z4075,Z479,Z479⟩,Z1339,Z2339,Z3308⟩,⟨(R Z665 u69 69),Z1561,(R (R Z2461 u44 44) u64 64),Z3559⟩,⟨Z813,(R (R (R u100 Z1869 100) u108 108) u116 116),(R Z2778 u53 53),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3858,(R u1 Z38 1),(R u1 Z38 1)⟩,Z925,(R u101 Z1938 101),Z2838⟩,⟨⟨Z343,(R (R Z3965 u27 27) u91 91),Z343,Z343⟩,(R u85 Z1171 85),(R (R Z2140 u44 44) u58 58),Z3052⟩,⟨⟨Z511,Z4139,Z511,Z511⟩,(R u85 Z1481 85),Z2367,Z3339⟩,⟨Z727,(R u92 Z1639 92),(R u52 Z2553 52),Z3632⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,(R u52 Z1005 52),(R u101 Z1986 101),Z2889⟩,⟨⟨(R u1 Z414 1),Z4026,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1218,Z2207,(R (R Z3179 u58 58) u64 64)⟩,⟨(R Z559 u91 91),Z1517,Z2389,Z3434⟩,⟨Z780,Z1755,Z2636,Z3707⟩⟩,⟨⟨⟨Z141,Z3914,Z141,Z141⟩,Z1076,(R Z2034 u36 36),(R u57 Z2928 57)⟩,⟨⟨Z463,(R (R Z4055 u27 27) u91 91),Z463,Z463⟩,(R u121 Z1280 121),(R u101 Z2311 101),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨(R u92 Z605 92),Z1543,Z2421,Z3514⟩,⟨Z796,Z1809,(R u52 Z2662 52),Z3749⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3938,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u85 Z1111 85),Z2064,(R u121 Z2944 121)⟩,⟨⟨Z489,Z4115,Z489,Z489⟩,(R u92 Z1434 92),Z2343,(R Z3313 u127 127)⟩,⟨Z671,(R u63 Z1573 63),Z2477,Z3566⟩,⟨Z819,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2793,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3862,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z932 u81 81),Z1958,(R (R Z2853 u117 117) u127 127)⟩,⟨⟨Z376,Z3972,Z376,Z376⟩,Z1191,Z2161,Z3105⟩,⟨⟨Z517,Z4146,Z517,Z517⟩,Z1496,Z2371,Z3357⟩,⟨Z748,(R u92 Z1651 92),Z2586,Z3641⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3886,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u92 Z1023 92),(R u101 Z1996 101),Z2901⟩,⟨⟨(R u65 Z434 65),Z4032,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1224,(R Z2218 u108 108),Z3186⟩,⟨Z565,Z1521,(R u63 Z2394 63),Z3449⟩,⟨Z784,Z1765,(R Z2643 u116 116),Z3715⟩⟩,⟨⟨⟨Z155,Z3919,Z155,Z155⟩,(R u21 Z1081 21),Z2045,(R u121 Z2932 121)⟩,⟨⟨Z471,(R (R Z4061 u27 27) u91 91),Z471,Z471⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2320 101),(R u63 (R Z3237 u59 59) 63)⟩,⟨(R Z639 u5 5),Z1547,(R Z2433 u127 127),Z3521⟩,⟨Z805,(R u100 Z1845 100),Z2764,Z3757⟩⟩,⟨⟨⟨Z264,(R (R Z3945 u27 27) u91 91),Z264,Z264⟩,(R u21 Z1131 21),(R u57 Z2076 57),(R u121 Z2975 121)⟩,⟨⟨Z496,Z4121,Z496,Z496⟩,(R u92 Z1438 92),Z2347,Z3318⟩,⟨Z698,(R (R Z1601 u91 91) u127 127),Z2485,Z3602⟩,⟨Z824,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2797,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3824,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z898,(R u37 Z1911 37),Z2806⟩,⟨⟨(R Z298 u69 69),Z3953,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1156 85),(R u121 Z2102 121),(R u121 Z2980 121)⟩,⟨⟨Z502,Z4129,Z502,Z502⟩,(R u92 (R Z1443 u91 91) 92),Z2356,Z3325⟩,⟨Z717,Z1609,(R u121 Z2516 121),Z3614⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3873,(R u65 Z66 65),(R u65 Z66 65)⟩,Z969,(R u37 Z1970 37),Z2862⟩,⟨⟨Z400,Z3979,Z400,Z400⟩,Z1200,Z2168,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z539,Z4163,Z539,Z539⟩,Z1507,Z2379,Z3424⟩,⟨Z773,Z1732,Z2592,Z3663⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3901,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1038 u116 116),Z2009,(R Z2910 u116 116)⟩,⟨⟨(R u65 Z446 65),Z4041,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1229,Z2276,Z3204⟩,⟨(R (R Z589 u28 28) u44 44),Z1532,(R u63 Z2402 63),Z3467⟩,⟨Z789,(R u100 Z1796 100),(R u52 Z2649 52),Z3724⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3929,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1103 85),Z2051,(R u121 Z2937 121)⟩,⟨⟨Z476,Z4070,Z476,Z476⟩,(R u92 Z1326 92),Z2332,Z3305⟩,⟨Z651,Z1553,(R (R Z2458 u44 44) u64 64),Z3545⟩,⟨Z810,(R (R u100 Z1866 100) u108 108),Z2770,Z3762⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3835,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R Z906 u17 17),(R u101 Z1934 101),(R u63 Z2823 63)⟩,⟨⟨Z333,Z3959,Z333,Z333⟩,(R u85 Z1168 85),Z2117,(R u121 Z3028 121)⟩,⟨⟨Z506,Z4134,Z506,Z506⟩,(R u21 Z1449 21),Z2362,Z3331⟩,⟨Z721,(R (R Z1631 u28 28) u64 64),(R u52 Z2544 52),Z3618⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z984 u81 81) u91 91),(R u37 Z1974 37),(R u52 Z2878 52)⟩,⟨⟨Z404,Z4023,Z404,Z404⟩,Z1214,(R (R Z2193 u44 44) u59 59),(R (R Z3155 u117 117) u127 127)⟩,⟨Z547,Z1514,Z2386,Z3430⟩,⟨Z777,(R u100 Z1752 100),(R u52 Z2600 52),Z3670⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3908,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1062 85),Z2025,(R u57 Z2925 57)⟩,⟨⟨Z459,Z4048,Z459,Z459⟩,(R (R Z1256 u17 17) u27 27),Z2299,Z3208⟩,⟨(R u92 Z597 92),Z1540,Z2413,Z3491⟩,⟨Z793,(R u100 Z1800 100),(R u52 Z2656 52),Z3745⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3933,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1107 85),(R u100 Z2056 100),(R u121 Z2941 121)⟩,⟨⟨Z484,Z4076,Z484,Z484⟩,(R u92 Z1431 92),Z2340,Z3309⟩,⟨(R Z668 u69 69),(R u63 Z1562 63),Z2464,Z3560⟩,⟨Z814,(R (R (R u100 Z1870 100) u108 108) u116 116),Z2790,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3859,(R u1 Z39 1),(R u1 Z39 1)⟩,Z927,(R u101 Z1939 101),Z2839⟩,⟨⟨(R Z352 u69 69),Z3966,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1182,(R (R Z2141 u44 44) u58 58),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z512,Z4141,Z512,Z512⟩,(R u85 Z1487 85),Z2368,Z3341⟩,⟨Z730,(R u92 Z1643 92),(R u52 Z2557 52),Z3633⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3882,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1010 u28 28),(R u101 Z1987 101),Z2893⟩,⟨⟨(R u1 Z417 1),Z4027,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1220,Z2214,(R (R Z3180 u58 58) u64 64)⟩,⟨(R Z561 u91 91),Z1518,(R u63 Z2390 63),Z3437⟩,⟨Z781,Z1757,Z2639,Z3708⟩⟩,⟨⟨⟨Z146,Z3915,Z146,Z146⟩,(R u21 Z1077 21),(R u100 Z2042 100),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z465,(R (R Z4056 u27 27) u91 91),Z465,Z465⟩,(R (R Z1282 u81 81) u91 91),(R u101 Z2313 101),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨(R Z613 u108 108),Z1544,Z2426,Z3515⟩,⟨Z797,Z1810,(R u52 Z2665 52),Z3752⟩⟩,⟨⟨⟨Z188,Z3940,Z188,Z188⟩,(R u85 Z1112 85),(R u57 Z2067 57),(R u121 Z2945 121)⟩,⟨⟨Z491,Z4116,Z491,Z491⟩,(R u92 Z1435 92),Z2344,(R Z3314 u127 127)⟩,⟨Z678,(R Z1574 u27 27),(R Z2482 u108 108),Z3569⟩,⟨Z821,(R u101 Z1889 101),Z2794,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3863,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z934 u81 81),(R u37 Z1959 37),(R (R Z2856 u117 117) u127 127)⟩,⟨⟨Z377,Z3973,Z377,Z377⟩,Z1193,(R Z2164 u108 108),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z519,Z4150,Z519,Z519⟩,Z1500,Z2372,Z3390⟩,⟨Z749,Z1656,(R Z2588 u116 116),Z3645⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3895,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u92 Z1026 92),(R u101 Z1997 101),(R Z2906 u116 116)⟩,⟨⟨(R u65 Z437 65),(R (R Z4034 u27 27) u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1225,(R Z2219 u108 108),Z3187⟩,⟨Z566,Z1524,Z2395,Z3454⟩,⟨Z785,Z1782,(R Z2644 u116 116),Z3716⟩⟩,⟨⟨⟨Z158,Z3922,Z158,Z158⟩,(R u21 Z1083 21),Z2047,(R u121 Z2933 121)⟩,⟨⟨Z472,(R (R Z4062 u27 27) u91 91),Z472,Z472⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2322 101),Z3301⟩,⟨(R Z643 u5 5),Z1548,(R Z2434 u127 127),Z3522⟩,⟨Z806,(R u100 Z1848 100),Z2765,Z3758⟩⟩,⟨⟨⟨Z284,Z3946,Z284,Z284⟩,(R u21 Z1132 21),(R u57 Z2080 57),(R u121 Z2976 121)⟩,⟨⟨Z497,Z4122,Z497,Z497⟩,(R u92 Z1439 92),Z2348,Z3319⟩,⟨Z700,(R (R Z1602 u91 91) u127 127),(R Z2486 u108 108),Z3608⟩,⟨Z827,(R u37 Z1906 37),Z2798,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3825,(R u65 Z19 65),(R u65 Z19 65)⟩,Z900,(R u37 Z1913 37),(R u63 Z2811 63)⟩,⟨⟨Z309,Z3954,Z309,Z309⟩,(R u85 Z1159 85),(R u121 Z2106 121),(R u121 Z2981 121)⟩,⟨⟨Z503,Z4130,Z503,Z503⟩,(R u92 (R Z1444 u91 91) 92),Z2358,Z3326⟩,⟨Z718,(R Z1627 u28 28),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3615⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3874,(R u65 Z67 65),(R u65 Z67 65)⟩,Z972,(R u37 Z1971 37),Z2863⟩,⟨⟨Z401,Z4017,Z401,Z401⟩,Z1202,(R Z2169 u108 108),(R u121 Z3137 121)⟩,⟨⟨Z542,Z4165,Z542,Z542⟩,Z1511,Z2382,Z3425⟩,⟨Z774,(R (R Z1735 u33 33) u36 36),(R Z2593 u116 116),Z3665⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3902 u27 27) u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1044 21),Z2011,(R Z2911 u116 116)⟩,⟨⟨(R u65 Z449 65),Z4042,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1235,(R u37 Z2278 37),Z3205⟩,⟨(R (R Z590 u28 28) u44 44),Z1533,Z2404,Z3471⟩,⟨Z790,(R u100 Z1797 100),(R u52 Z2651 52),Z3733⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3930,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1104 85),Z2053,(R u121 Z2938 121)⟩,⟨⟨Z477,Z4071,Z477,Z477⟩,(R u92 Z1328 92),Z2333,Z3306⟩,⟨Z657,Z1556,(R Z2459 u64 64),Z3546⟩,⟨Z811,(R (R u100 Z1867 100) u116 116),Z2771,Z3763⟩⟩⟩,⟨⟨⟨⟨Z35,Z3840,Z35,Z35⟩,Z922,(R u101 Z1936 101),(R u63 Z2824 63)⟩,⟨⟨Z334,Z3963,Z334,Z334⟩,(R u85 Z1169 85),Z2135,(R u121 Z3039 121)⟩,⟨⟨Z508,Z4137,Z508,Z508⟩,(R u21 Z1452 21),Z2365,Z3333⟩,⟨Z722,(R (R Z1632 u28 28) u64 64),(R u52 Z2545 52),Z3619⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,(R u65 Z71 65),(R u65 Z71 65)⟩,Z989,Z1983,(R Z2883 u64 64)⟩,⟨⟨Z405,Z4024,Z405,Z405⟩,Z1215,(R (R Z2194 u44 44) u59 59),Z3158⟩,⟨Z551,Z1515,Z2387,Z3432⟩,⟨Z778,(R u100 Z1753 100),Z2606,Z3680⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3909,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1066 85),Z2026,(R u57 Z2926 57)⟩,⟨⟨Z460,(R (R Z4050 u27 27) u91 91),Z460,Z460⟩,(R u121 Z1268 121),(R u101 Z2304 101),Z3209⟩,⟨(R u92 Z599 92),Z1541,Z2415,Z3495⟩,⟨Z794,(R u100 Z1801 100),(R u52 Z2658 52),Z3746⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3936,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u85 Z1108 85),Z2057,(R u121 Z2942 121)⟩,⟨⟨Z486,Z4077,Z486,Z486⟩,(R u92 Z1432 92),Z2341,Z3310⟩,⟨(R Z669 u69 69),(R u63 Z1563 63),Z2465,Z3563⟩,⟨Z816,(R u37 Z1875 37),Z2791,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3860,(R u1 Z41 1),(R u1 Z41 1)⟩,Z929,(R u101 Z1940 101),Z2842⟩,⟨⟨Z353,Z3970,Z353,Z353⟩,Z1187,(R Z2142 u58 58),(R u92 Z3091 92)⟩,⟨⟨Z513,Z4144,Z513,Z513⟩,(R u85 Z1490 85),Z2369,Z3351⟩,⟨Z731,(R u92 Z1644 92),Z2560,Z3635⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3883,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u92 Z1017 92),(R u101 Z1988 101),Z2899⟩,⟨⟨(R u1 Z420 1),Z4030,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1221,Z2215,(R (R Z3181 u58 58) u64 64)⟩,⟨(R Z562 u91 91),Z1519,Z2391,Z3439⟩,⟨Z782,Z1758,(R Z2641 u116 116),Z3710⟩⟩,⟨⟨⟨Z149,Z3916,Z149,Z149⟩,(R u21 Z1078 21),(R u100 Z2043 100),(R u121 Z2930 121)⟩,⟨⟨Z469,(R (R Z4057 u27 27) u91 91),Z469,Z469⟩,Z1288,(R u101 Z2316 101),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨Z621,Z1545,(R Z2429 u127 127),Z3517⟩,⟨Z801,Z1811,(R u52 (R Z2670 u36 36) 52),Z3755⟩⟩,⟨⟨⟨Z261,Z3943,Z261,Z261⟩,Z1128,(R u57 Z2070 57),(R u121 Z2973 121)⟩,⟨⟨Z492,Z4117,Z492,Z492⟩,(R u92 Z1436 92),Z2345,(R Z3315 u127 127)⟩,⟨Z694,Z1582,(R Z2483 u108 108),Z3570⟩,⟨Z822,(R u101 Z1891 101),Z2795,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3864,(R u65 Z63 65),(R u65 Z63 65)⟩,Z936,(R u37 Z1960 37),(R (R Z2858 u117 117) u127 127)⟩,⟨⟨Z378,Z3974,Z378,Z378⟩,Z1196,(R Z2165 u108 108),(R u57 Z3111 57)⟩,⟨⟨Z521,Z4151,Z521,Z521⟩,Z1501,Z2373,Z3395⟩,⟨Z751,Z1712,(R Z2589 u116 116),Z3649⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3896,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1027,(R u101 Z1998 101),(R Z2907 u116 116)⟩,⟨⟨(R u65 Z440 65),Z4035,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1226,(R Z2220 u108 108),Z3198⟩,⟨Z567,Z1525,(R u63 Z2398 63),Z3456⟩,⟨Z786,Z1783,(R Z2645 u116 116),Z3718⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3923,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1084 21),(R u100 Z2048 100),(R u121 Z2934 121)⟩,⟨⟨Z473,(R (R Z4063 u27 27) u91 91),Z473,Z473⟩,(R (R Z1314 u28 28) u58 58),Z2325,Z3302⟩,⟨Z645,Z1549,Z2435,Z3524⟩,⟨Z807,(R u100 Z1851 100),Z2766,Z3759⟩⟩,⟨⟨⟨Z287,Z3950,Z287,Z287⟩,(R u21 Z1133 21),(R u121 Z2093 121),(R u121 Z2977 121)⟩,⟨⟨Z498,Z4124,Z498,Z498⟩,(R u92 Z1440 92),Z2351,Z3321⟩,⟨Z709,(R (R Z1604 u91 91) u127 127),(R Z2487 u108 108),Z3611⟩,⟨Z883,(R u37 Z1907 37),(R Z2802 u117 117),Z3820⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
