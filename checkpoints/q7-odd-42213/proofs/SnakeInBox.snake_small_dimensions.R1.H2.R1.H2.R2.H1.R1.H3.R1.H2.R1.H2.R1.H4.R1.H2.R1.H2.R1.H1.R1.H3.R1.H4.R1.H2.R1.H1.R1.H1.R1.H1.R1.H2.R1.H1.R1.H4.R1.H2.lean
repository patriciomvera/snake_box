import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2600730 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 109961363914776) (lf 155653) (lf 155653)) (lf 1335331) (lf 1044949476249747652) (lf 1974385)) (node (node (lf 92918464454789) (lf 1335403) (lf 92918464454789) (lf 92918464454789)) (lf 15906250925) (lf 114912858284177) (lf 141304224751841)) (node (node (lf 30238247673863) (lf 15033172035) (lf 30238247673863) (lf 30238247673863)) (lf 1499191) (lf 53332555767837) (lf 3195179)) (node (lf 51129237020685) (lf 35738356162593) (lf 15839592644) (lf 3490145))) (node (node (node (lf 4630585349) (lf 10469531676) (lf 4630585349) (lf 4630585349)) (lf 12148056197) (lf 1794243) (lf 9445818464107209818288)) (node (node (lf 918828892453732493) (lf 123156577386536) (lf 918828892453732493) (lf 918828892453732493)) (lf 16040468655) (lf 8855378520966094717072) (lf 3227907)) (node (node (lf 100615582834823) (lf 131954818023496) (lf 100615582834823) (lf 100615582834823)) (lf 1532083) (lf 139103322218653) (lf 3522871)) (node (lf 8191210140627843104910) (lf 565315) (lf 66527500509225) (lf 3252619))) (node (node (node (lf 2617434119) (lf 105563719991326) (lf 2617434119) (lf 2617434119)) (lf 6715398561535624495238) (lf 8707854109071898083468) (lf 2040055)) (node (node (lf 7674638256168252850316) (lf 131953475846196) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62126769446953) (lf 1761367) (lf 3178773)) (node (node (lf 13745439023113) (lf 15033262176) (lf 13745439023113) (lf 13745439023113)) (lf 12953428125) (lf 6376087583) (lf 3227975)) (node (lf 53328528777241) (lf 117111747289221) (lf 16712016041) (lf 3506559))) (node (node (node (lf 40134925950983) (lf 12214255651) (lf 40134925950983) (lf 40134925950983)) (lf 1044931881915941000) (lf 16040714383) (lf 1135045110511911098)) (node (node (lf 15944596496389) (lf 13087801408) (lf 15944596496389) (lf 15944596496389)) (lf 106114751733905) (lf 1558297154291458074) (lf 3522847)) (node (lf 32437673631771) (lf 4362592303) (lf 12986944728738600452128) (lf 3178833)) (node (lf 106113677910161) (lf 13893165191) (lf 16175177933) (lf 123154966773776)))) (node (node (node (node (lf 1204357) (lf 10201423896) (lf 1204357) (lf 1204357)) (lf 1368227) (lf 1044949476249747592) (lf 62129454063665)) (node (node (lf 110512261111941) (lf 16643981347) (lf 110512261111941) (lf 110512261111941)) (lf 1417357) (lf 123709085556937) (lf 141304224555201)) (node (node (lf 47832446984211) (lf 1925315) (lf 47832446984211) (lf 47832446984211)) (lf 170428463505430) (lf 105181121517887267174711324) (lf 3326251)) (node (lf 14832378013) (lf 1441187619047604256) (lf 129757942939812) (lf 3309933))) (node (node (node (lf 4630814725) (lf 117658213859356) (lf 4630814725) (lf 4630814725)) (lf 30239321546759) (lf 6241787981) (lf 2023635)) (node (node (lf 96217938927759) (lf 136350717116456) (lf 96217938927759) (lf 96217938927759)) (lf 12819226767) (lf 14698602707) (lf 3326211)) (node (node (lf 118208171532435) (lf 123159530176596) (lf 118208171532435) (lf 118208171532435)) (lf 16845889723) (lf 139103053652125) (lf 3408193)) (node (lf 18144022470681) (lf 1728707) (lf 1908937) (lf 3473785))) (node (node (node (lf 10134560903) (lf 116558836432926) (lf 10134560903) (lf 10134560903)) (lf 57727112241161) (lf 7449731143) (lf 2023607)) (node (node (lf 1543675923) (lf 12214362166) (lf 1543675923) (lf 1543675923)) (lf 106114751783081) (lf 188022327394326) (lf 3211543)) (node (node (lf 1261025489527685140) (lf 138553498501216) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 16980025517) (lf 123710025195679) (lf 3408201)) (node (lf 35736342700049) (lf 1630279) (lf 1925227) (lf 86871082516496))) (node (node (node (lf 22541666230281) (lf 1597475) (lf 22541666230281) (lf 22541666230281)) (lf 1925293) (lf 62127843434569) (lf 139105067180253)) (node (node (lf 46730922074117) (lf 123158187999296) (lf 46730922074117) (lf 46730922074117)) (lf 7084346957107568115856) (lf 14832853147) (lf 3227941)) (node (lf 120407194837147) (lf 4228309039) (lf 1585320401323032608) (lf 3424599)) (node (lf 106113677893785) (lf 57729796874311) (lf 16980484301) (lf 136349106503696)))) (node (node (node (node (lf 1335431) (lf 138548666662936) (lf 1335431) (lf 1335431)) (lf 29139809902597) (lf 745551) (lf 13577312605488242360368)) (node (node (lf 110512261243017) (lf 98967321215016) (lf 110512261243017) (lf 110512261243017)) (lf 3288719399) (lf 123709085556881) (lf 141303419248833)) (node (node (lf 84022336846697872777953286) (lf 16644595832) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 855784546461073558) (lf 139103053766869) (lf 3424565)) (node (lf 86441664369572614550798358) (lf 17248559295) (lf 135255904026790) (lf 3309935))) (node (node (node (lf 11074117765) (lf 131951865233436) (lf 11074117765) (lf 11074117765)) (lf 96218610196615) (lf 14832771277) (lf 1728691)) (node (node (lf 113810124955783) (lf 12080144436) (lf 113810124955783) (lf 113810124955783)) (lf 1450033) (lf 1744981) (lf 3547567)) (node (node (lf 118209782210711) (lf 136353669906516) (lf 118209782210711) (lf 118209782210711)) (lf 12953542813) (lf 53332690034775) (lf 3522881)) (node (lf 18144022437905) (lf 11953832472922519257092) (lf 16175145129) (lf 3219847))) (node (node (node (lf 13355835527) (lf 15771877406) (lf 13355835527) (lf 13355835527)) (lf 10920940892388331929608) (lf 14966989007) (lf 140754200477928)) (node (node (lf 12013723795) (lf 117659958689846) (lf 12013723795) (lf 12013723795)) (lf 132504104607919) (lf 999917328870719638) (lf 3424537)) (node (node (lf 88520954929289) (lf 16644923512) (lf 88520954929289) (lf 88520954929289)) (lf 1135012671697354924) (lf 122610245099679) (lf 3539273)) (node (lf 87045020344130017658339344) (lf 12027664488512300269574) (lf 1958123) (lf 98965710602256))) (node (node (node (lf 79791760605864921497911300) (lf 13423108168) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1925307) (lf 62128917192781) (lf 16980484317)) (node (node (lf 83417800140907063963435012) (lf 136352327729216) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12148170899) (lf 16846119067) (lf 3326247)) (node (lf 981871590655615122) (lf 106115691372719) (lf 1013431976714698912) (lf 3440987)) (node (lf 123708011454621) (lf 12101532530700077023300) (lf 7584211023) (lf 10200834072)))) (node (node (node (node (lf 873787397950718084) (lf 92369446043676) (lf 873787397950718084) (lf 873787397950718084)) (lf 99517145063557) (lf 1794253) (lf 141303419314385)) (node (node (lf 112709673787525) (lf 13087604776) (lf 112709673787525) (lf 112709673787525)) (lf 4228243471) (lf 132505178546321) (lf 1157561459784024256)) (node (node (lf 118207768879251) (lf 117661166649416) (lf 118207768879251) (lf 118207768879251)) (lf 1107989974220062870) (lf 139103322218709) (lf 3359031)) (node (lf 122608365592727) (lf 17248559281) (lf 1908841) (lf 3457393))) (node (node (node (lf 1105927) (lf 10940039198) (lf 1105927) (lf 1105927)) (lf 11342766215) (lf 15906480325) (lf 991285)) (node (node (lf 82209907429036952849072136) (lf 117659824472116) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62125695672361) (lf 14765695186) (lf 3457297)) (node (node (lf 7896026202252887867526) (lf 15772336214) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 16980074653) (lf 53332690001951) (lf 3227973)) (node (lf 53328528793617) (lf 14295834821) (lf 16712081641) (lf 3359103))) (node (node (node (lf 7305658333200028598407) (lf 11274616867) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1044931881915957412) (lf 16040714439) (lf 17181909224)) (node (node (lf 15944596496403) (lf 131953610063926) (lf 15944596496403) (lf 15944596496403)) (lf 132503030833321) (lf 9076798001593970114710) (lf 3277083)) (node (node (lf 10268885128) (lf 138554572243056) (lf 10268885128) (lf 10268885128)) (lf 4362592315) (lf 1004422578034032798) (lf 3260747)) (node (lf 123705863954589) (lf 14430052551) (lf 68727060930605) (lf 13087408144))) (node (node (node (lf 92919001325703) (lf 14362632278) (lf 92919001325703) (lf 92919001325703)) (lf 7315267629) (lf 62128917192721) (lf 25636487230)) (node (node (lf 30238247673875) (lf 14227767363) (lf 30238247673875) (lf 30238247673875)) (lf 1482805) (lf 68725987057755) (lf 3457321)) (node (lf 1286173) (lf 105015642808479) (lf 1153045214430625952) (lf 3375457)) (node (lf 123708011454609) (lf 12101532530700077006856) (lf 16175194287) (lf 100065759117336))))) (node (node (node (node (node (lf 155655) (lf 116558433779736) (lf 155655) (lf 155655)) (lf 303139) (lf 936859236700815496) (lf 62129856913489)) (node (node (lf 110510650499205) (lf 1925283) (lf 110510650499205) (lf 110510650499205)) (lf 1417381) (lf 132506252353743) (lf 141304224751809)) (node (node (lf 47830433718279) (lf 15033983072) (lf 47830433718279) (lf 47830433718279)) (lf 34638307581975) (lf 53332555702301) (lf 3244331)) (node (lf 10478164982626875818004) (lf 1441187619047604256) (lf 15839592612) (lf 3514795))) (node (node (node (lf 1409392645) (lf 13087506460) (lf 1409392645) (lf 1409392645)) (lf 6641602578041397330052) (lf 1925339) (lf 9445818464106941382832)) (node (node (lf 918828892453707908) (lf 11275165736) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819226791) (lf 14430150867) (lf 3252619)) (node (node (lf 118207768879239) (lf 136352864600136) (lf 118207768879239) (lf 118207768879239)) (lf 1532059) (lf 139103053717709) (lf 3391803)) (node (lf 8191210140627843072142) (lf 581699) (lf 1621361844068098088) (lf 3375481))) (node (node (node (lf 4764917767) (lf 10603749406) (lf 4764917767) (lf 4764917767)) (lf 1384489) (lf 5436465223) (lf 16712130775)) (node (node (lf 7674638256168252850312) (lf 136351522422836) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62125695639569) (lf 52232641372183) (lf 3277077)) (node (node (lf 18143619768329) (lf 15772418144) (lf 18143619768329) (lf 18143619768329)) (lf 16980123821) (lf 6376054863) (lf 3293511)) (node (lf 35736342732817) (lf 13758931077) (lf 15638012073) (lf 3539327))) (node (node (node (lf 22541666164741) (lf 12215148598) (lf 22541666164741) (lf 22541666164741)) (lf 385069) (lf 8781650092566125265038) (lf 2072701)) (node (node (lf 29139004497941) (lf 109964048269376) (lf 29139004497941) (lf 29139004497941)) (lf 132504104607913) (lf 14967087323) (lf 3178785)) (node (lf 10404369013426501156891) (lf 4362592287) (lf 1585320401457348640) (lf 3391829)) (node (lf 123705863954577) (lf 14430036103) (lf 16175177901) (lf 9664552976)))) (node (node (node (node (lf 1335429) (lf 15771828248) (lf 1335429) (lf 1335429)) (lf 1466531) (lf 1044949476249731208) (lf 13577312605488510992464)) (node (node (lf 92919001391241) (lf 16644333688) (lf 92919001391241) (lf 92919001391241)) (lf 1941677) (lf 132505178579145) (lf 141303956250849)) (node (node (lf 30238650327047) (lf 16107044931) (lf 30238650327047) (lf 30238650327047)) (lf 170427993604118) (lf 123709890978005) (lf 3178801)) (node (lf 990879889489084556) (lf 1441187619047604256) (lf 15637995687) (lf 3211631))) (node (node (node (lf 9463472261) (lf 123155772080156) (lf 9463472261) (lf 9463472261)) (lf 10846892702916925472774) (lf 6241755205) (lf 2023603)) (node (node (lf 113810124972175) (lf 138549740404776) (lf 113810124972175) (lf 113810124972175)) (lf 16040583343) (lf 14430134419) (lf 3350935)) (node (node (lf 118209782145171) (lf 14227955796) (lf 118209782145171) (lf 118209782145171)) (lf 12550824091) (lf 9298167940976811278492) (lf 3440961)) (node (lf 18144022470673) (lf 1613893) (lf 1908905) (lf 3506553))) (node (node (node (lf 11208302727) (lf 117658348077086) (lf 11208302727) (lf 11208302727)) (lf 10920688686960707141640) (lf 5302181903) (lf 16577650871)) (node (node (lf 1812127763) (lf 13087719478) (lf 1812127763) (lf 1812127763)) (lf 97318524493969) (lf 1540282755446259734) (lf 3277079)) (node (node (lf 1261021641035644936) (lf 16107044971) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 16980025501) (lf 123710025162959) (lf 3424585)) (node (lf 53328528744465) (lf 47834058006599) (lf 893035) (lf 9663963152))) (node (node (node (lf 40133852274697) (lf 1335363) (lf 40133852274697) (lf 40133852274697)) (lf 1433763) (lf 62128917192783) (lf 16980599021)) (node (node (lf 46732801155093) (lf 12885778496) (lf 46732801155093) (lf 46732801155093)) (lf 8855301943827497320616) (lf 16846151899) (lf 3162407)) (node (lf 120407194820755) (lf 4228309023) (lf 141302345490641) (lf 3473751)) (node (lf 123705863938201) (lf 44535120453641) (lf 16980484269) (lf 138548129792016)))) (node (node (node (node (lf 1597575) (lf 86871887822876) (lf 1597575) (lf 1597575)) (lf 10773096719422698307588) (lf 12175328519692063703106) (lf 13577312604388730732592)) (node (node (lf 7379454313395251101828) (lf 100066832859176) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4228259887) (lf 132505178579089) (lf 1157563659344281824)) (node (node (lf 84023517546408279781031942) (lf 16912449603) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1107989974220161190) (lf 121510733455517) (lf 3473717)) (node (lf 88521357615255) (lf 141300197744817) (lf 130857454583974) (lf 3342703))) (node (node (node (lf 13221601413) (lf 136349911810076) (lf 13221601413) (lf 13221601413)) (lf 11745435815) (lf 15906513101) (lf 137455463973042)) (node (node (lf 113811198828687) (lf 13087703092) (lf 113811198828687) (lf 113811198828687)) (lf 35737416622121) (lf 51132995510293) (lf 3383707)) (node (node (lf 118209782145159) (lf 138552693194836) (lf 118209782145159) (lf 118209782145159)) (lf 16980123835) (lf 6510338139) (lf 3547567)) (node (lf 35736342749209) (lf 11953868503918561476612) (lf 16712016073) (lf 3375485))) (node (node (node (lf 11208417415) (lf 131951999451166) (lf 11208417415) (lf 11208417415)) (lf 10920940892388331913224) (lf 16040730831) (lf 140754200477928)) (node (node (lf 14161207443) (lf 123157516910646) (lf 14161207443) (lf 14161207443)) (lf 132503030849681) (lf 1108007568553951382) (lf 3473689)) (node (node (lf 87971199107208) (lf 16912449643) (lf 87971199107208) (lf 87971199107208)) (lf 1135012671697289372) (lf 122609976598687) (lf 3162443)) (node (lf 88521357631641) (lf 118211393167559) (lf 2056427) (lf 100065222246416))) (node (node (node (lf 84122371432583) (lf 14227767331) (lf 84122371432583) (lf 84122371432583)) (lf 1053944579064430754) (lf 62128917192777) (lf 1153060609606910172)) (node (node (lf 83418980732527781374738436) (lf 138551351017536) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12550856883) (lf 9224371956933029675162) (lf 3375401)) (node (lf 981886983952629915) (lf 106115691372703) (lf 1153045214564941984) (lf 3178845)) (node (lf 106113677861009) (lf 12101424440460528091144) (lf 7584210991) (lf 10939990040)))) (node (node (node (node (lf 1089541) (lf 98966515908636) (lf 1089541) (lf 1089541)) (lf 12148088997) (lf 1695939) (lf 9445818464107210014928)) (node (node (lf 95118293082253) (lf 109962437656616) (lf 95118293082253) (lf 95118293082253)) (lf 7449600047) (lf 132506252353681) (lf 3162371)) (node (node (lf 87421443301511) (lf 123158724870216) (lf 87421443301511) (lf 87421443301511)) (lf 9076653868811560468630) (lf 123709890928797) (lf 3424567)) (node (lf 7010483411371519295630) (lf 17248559265) (lf 66528037642313) (lf 3482023))) (node (node (node (lf 1543577607) (lf 92369580261406) (lf 1543577607) (lf 1543577607)) (lf 12282355879) (lf 13758931085) (lf 1024085)) (node (node (lf 82209907429036952849055752) (lf 123157382692916) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 35737416605713) (lf 14295908548) (lf 3522833)) (node (node (lf 7896026205551422750854) (lf 131955757547606) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12953493677) (lf 6510338127) (lf 3293509)) (node (lf 53330676293663) (lf 117111478853765) (lf 16175145161) (lf 3383707))) (node (node (node (lf 1122313) (lf 11275624488) (lf 1122313) (lf 1122313)) (lf 8560081976655523119240) (lf 13893165199) (lf 16980599003)) (node (node (lf 29138736029715) (lf 136351656640566) (lf 29138736029715) (lf 29138736029715)) (lf 106114751766673) (lf 1794139) (lf 3375389)) (node (node (lf 87971199107208) (lf 138555109113976) (lf 87971199107208) (lf 87971199107208)) (lf 35738356211759) (lf 1843297) (lf 3293515)) (node (lf 88521357598865) (lf 118210990497927) (lf 62129722466349) (lf 109960827043856))) (node (node (node (lf 110511187370119) (lf 15033172003) (lf 110511187370119) (lf 110511187370119)) (lf 11879686309) (lf 101553901283135817486237712) (lf 25636356158)) (node (node (lf 47830433718291) (lf 14228676692) (lf 47830433718291) (lf 47830433718291)) (lf 169328347742228) (lf 53332555816989) (lf 3506473)) (node (lf 18143888236565) (lf 864796144299327662) (lf 15906709701) (lf 3408225)) (node (lf 7084274890716363292816) (lf 114912455614661) (lf 132507191861423) (lf 105563317338136))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 117657945423896) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 319523) (lf 8560226109437932765320) (lf 62129856913457)) (node (node (lf 92919001325701) (lf 16107044899) (lf 92919001325701) (lf 92919001325701)) (lf 11611185293) (lf 123709085573265) (lf 141304224686305)) (node (node (lf 47832447000599) (lf 1925187) (lf 47832447000599) (lf 47832447000599)) (lf 1396149973036613654) (lf 68725987057693) (lf 3260715)) (node (lf 10805813403) (lf 175926223028272) (lf 15570862244) (lf 3539297))) (node (node (node (lf 2483200005) (lf 109961632350236) (lf 2483200005) (lf 2483200005)) (lf 1368103) (lf 1053962173398220994) (lf 9445818463007429755056)) (node (node (lf 9961593105864873598982) (lf 15771959336) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 11745419407) (lf 14698586323) (lf 3260675)) (node (node (lf 118209782161559) (lf 138551887888456) (lf 118209782161559) (lf 118209782161559)) (lf 2056379) (lf 121510330736797) (lf 3350935)) (node (lf 8191210140077751713934) (lf 1614019) (lf 1974505) (lf 3424633))) (node (node (node (lf 4765048839) (lf 13087522846) (lf 4765048839) (lf 4765048839)) (lf 26940786663433) (lf 6376005711) (lf 16712130743)) (node (node (lf 7674638256168252833928) (lf 138550545711156) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446929) (lf 188022797295686) (lf 3326229)) (node (node (lf 18143619751945) (lf 131956428636256) (lf 18143619751945) (lf 18143619751945)) (lf 16980123805) (lf 6376054815) (lf 3342663)) (node (lf 53328528777233) (lf 14295801989) (lf 136905372803273) (lf 83572547584016))) (node (node (node (lf 40133852209157) (lf 12885426211) (lf 40133852209157) (lf 40133852209157)) (lf 10994736881380318609442) (lf 1712209) (lf 208915598770268)) (node (node (lf 46731190542357) (lf 116561118134336) (lf 46731190542357) (lf 46731190542357)) (lf 132503030800529) (lf 14832853203) (lf 3211553)) (node (lf 87421711769747) (lf 4228341815) (lf 12986944728738600452128) (lf 3359063)) (node (lf 123708011454623) (lf 7896134315035445444742) (lf 139104396091597) (lf 15771762704)))) (node (node (node (node (lf 1597573) (lf 131951596797976) (lf 1597573) (lf 1597573)) (lf 1351717) (lf 647245) (lf 13577312605488510992432)) (node (node (lf 110511187435657) (lf 16912449571) (lf 110511187435657) (lf 110511187435657)) (lf 15906218125) (lf 114912724066449) (lf 141303956250817)) (node (node (lf 47832447049751) (lf 16107724912) (lf 47832447049751) (lf 47832447049751)) (lf 1396149973036613654) (lf 139103322218715) (lf 3375413)) (node (lf 1302559) (lf 175926222913568) (lf 16040648871) (lf 3244399))) (node (node (node (lf 11074084997) (lf 10469859356) (lf 11074084997) (lf 11074084997)) (lf 10846928735012479320070) (lf 6241755149) (lf 2056403)) (node (node (lf 113811198713999) (lf 100067638165556) (lf 113811198713999) (lf 113811198713999)) (lf 16040452239) (lf 14698569875) (lf 3449251)) (node (node (lf 100615985488007) (lf 15772319828) (lf 100615985488007) (lf 100615985488007)) (lf 16845856923) (lf 9298154428528259072156) (lf 3473729)) (node (lf 35736342749213) (lf 46734412161093) (lf 16712081641) (lf 3539321))) (node (node (node (lf 13355786375) (lf 123155906297886) (lf 13355786375) (lf 13355786375)) (lf 10920940892388331929636) (lf 100949364644900102929432590) (lf 2039929)) (node (node (lf 1234000593027235859) (lf 109963377180726) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 132503030849705) (lf 1540282755446259734) (lf 3375385)) (node (node (lf 1261025489527685128) (lf 16108052592) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 16979959965) (lf 123710025162911) (lf 3457353)) (node (lf 53330676293657) (lf 47833655336967) (lf 909419) (lf 10939924496))) (node (node (node (lf 40134926016521) (lf 1597603) (lf 40134926016521) (lf 40134926016521)) (lf 1532079) (lf 53331750395977) (lf 141304224653533)) (node (node (lf 29139004465157) (lf 15772155968) (lf 29139004465157) (lf 29139004465157)) (lf 12282405043) (lf 14967070875) (lf 3227943)) (node (lf 120409073901723) (lf 106115691405495) (lf 141302345474257) (lf 3490135)) (node (lf 106113677893777) (lf 57729259986953) (lf 9298240007368015970476) (lf 85772107743256)))) (node (node (node (node (lf 1335443) (lf 10469269532) (lf 1335443) (lf 1335443)) (lf 10773132750418740527108) (lf 1695949) (lf 141303419363565)) (node (node (lf 7379454317793297612932) (lf 105564391079976) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 7449485359) (lf 132506252353737) (lf 1157563659344281792)) (node (node (lf 87421443301523) (lf 16913031292) (lf 87421443301523) (lf 87421443301523)) (lf 1107989974220161174) (lf 139103053766813) (lf 3506485)) (node (lf 122606352326807) (lf 141300197744801) (lf 135255501095078) (lf 3375473))) (node (node (node (lf 13221798021) (lf 138548935098396) (lf 13221798021) (lf 13221798021)) (lf 100616656707719) (lf 14027432077) (lf 1024121)) (node (node (lf 927837190414786694) (lf 109963242962996) (lf 927837190414786694) (lf 927837190414786694)) (lf 62125695688745) (lf 1531274456545656852) (lf 3178761)) (node (node (lf 6715326495144419672198) (lf 123159664394326) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12550840477) (lf 53332690001999) (lf 3178821)) (node (lf 53328528793625) (lf 117111747322053) (lf 16712016041) (lf 3391869))) (node (node (node (lf 13355901063) (lf 136350046027806) (lf 13355901063) (lf 13355901063)) (lf 92919941079177) (lf 14027448463) (lf 17181909238)) (node (node (lf 14161240211) (lf 12214689846) (lf 14161240211) (lf 14161240211)) (lf 106114751766697) (lf 1108003719927611542) (lf 3490073)) (node (node (lf 87971199107208) (lf 16913358972) (lf 87971199107208) (lf 87971199107208)) (lf 1564735) (lf 1008928926708973774) (lf 3195211)) (node (lf 88521357631633) (lf 13893181639) (lf 1941613) (lf 105562780467216))) (node (node (node (lf 92918464454791) (lf 14228414548) (lf 92918464454791) (lf 92918464454791)) (lf 1417261) (lf 53331750363153) (lf 7449862207)) (node (node (lf 83418980840616371454885892) (lf 13422362691) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12282388627) (lf 1810525) (lf 3408169)) (node (lf 981886983818403986) (lf 106115691307167) (lf 9445746397716005126304) (lf 3277149)) (node (lf 123705863905425) (lf 12101532526851584983048) (lf 13503521126143666798638) (lf 92369177608216)))) (node (node (node (node (lf 1409359877) (lf 100066027552796) (lf 1409359877) (lf 1409359877)) (lf 11342749829) (lf 1794255) (lf 9445818464107210014896)) (node (node (lf 112710479126669) (lf 116559507521576) (lf 112710479126669) (lf 112710479126669)) (lf 11879702695) (lf 8855446076609906966728) (lf 3187075)) (node (node (lf 100615985504407) (lf 13422649416) (lf 100615985504407) (lf 100615985504407)) (lf 172627486793754) (lf 139103322218701) (lf 3473719)) (node (lf 8191075032088930599054) (lf 1153027620231053472) (lf 66528037642281) (lf 3506545))) (node (node (node (lf 4764803079) (lf 98966650126366) (lf 4764803079) (lf 4764803079)) (lf 11745419399) (lf 15906611405) (lf 1024053)) (node (node (lf 6493974569610265067656) (lf 12080472116) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62126769446957) (lf 120960574963908) (lf 3391763)) (node (node (lf 1253401) (lf 136353804124246) (lf 1253401) (lf 1253401)) (lf 12953493661) (lf 6510338079) (lf 3342661)) (node (lf 18143888220177) (lf 13490495621) (lf 16175145129) (lf 3441023))) (node (node (node (lf 22541666164743) (lf 12080021539) (lf 22541666164743) (lf 22541666164743)) (lf 1044928033423917192) (lf 16040845519) (lf 16980598971)) (node (node (lf 46730922074131) (lf 138550679928886) (lf 46730922074131) (lf 46730922074131)) (lf 132504104607917) (lf 6376104027) (lf 3391773)) (node (lf 10738671752) (lf 35738356211743) (lf 53332690051153) (lf 3342667)) (node (lf 106113677910169) (lf 13490512007) (lf 13429788191944845393964) (lf 116557896908816))) (node (node (node (lf 110512261111943) (lf 15033720928) (lf 110512261111943) (lf 110512261111943)) (lf 1450157) (lf 123709085573321) (lf 210014103650366)) (node (node (lf 30238650343447) (lf 14362001475) (lf 30238650343447) (lf 30238650343447)) (lf 12148170917) (lf 53332555767885) (lf 3522857)) (node (lf 51129505521691) (lf 864796144299262110) (lf 15637979301) (lf 3440993)) (node (lf 8264866511433774596240) (lf 110514274869385) (lf 16040714415) (lf 10201096216))))) (node (node (node (node (node (lf 1106053) (lf 123155503644696) (lf 1106053) (lf 1106053)) (lf 1351843) (lf 1044945627757707400) (lf 62129856716849)) (node (node (lf 110511187370117) (lf 16107462768) (lf 110511187370117) (lf 110511187370117)) (lf 15906218149) (lf 132505178595473) (lf 141304224686273)) (node (node (lf 30238650327059) (lf 1597547) (lf 30238650327059) (lf 30238650327059)) (lf 170428463505446) (lf 105180088500219139439820828) (lf 3309867)) (node (lf 10537361549) (lf 175926223028256) (lf 15839297700) (lf 3342697))) (node (node (node (lf 4630683653) (lf 116558702215196) (lf 4630683653) (lf 4630683653)) (lf 30239724216359) (lf 5436448837) (lf 2056439)) (node (node (lf 87420906365063) (lf 131952670539816) (lf 87420906365063) (lf 87420906365063)) (lf 16040452263) (lf 14295916691) (lf 3293443)) (node (node (lf 100615985488019) (lf 117661971955796) (lf 100615985488019) (lf 100615985488019)) (lf 12819325083) (lf 139103053717661) (lf 3375425)) (node (lf 1318945) (lf 1630403) (lf 2040041) (lf 3449251))) (node (node (node (lf 9597689991) (lf 109961766567966) (lf 9597689991) (lf 9597689991)) (lf 57727649128487) (lf 7449747535) (lf 2023639)) (node (node (lf 1204243) (lf 105565330604086) (lf 1204243) (lf 1204243)) (lf 91882494582086001678942224) (lf 188022797295638) (lf 3162391)) (node (node (lf 10330320810210796666888) (lf 136354475212896) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12148121757) (lf 123710025195735) (lf 3375433)) (node (lf 53330676293661) (lf 7822338331541218279556) (lf 136904835670185) (lf 85771570872336))) (node (node (node (lf 40134925950981) (lf 12886237248) (lf 40134925950981) (lf 40134925950981)) (lf 1433773) (lf 53331750412361) (lf 17249050875)) (node (node (lf 29138736029701) (lf 117660629778496) (lf 29138736029701) (lf 29138736029701)) (lf 132504104607889) (lf 16846135515) (lf 3178789)) (node (lf 102815008792731) (lf 4228341791) (lf 1585320401457250336) (lf 3408215)) (node (lf 88521223381137) (lf 1646665) (lf 139104396091565) (lf 131951059927056)))) (node (node (node (node (lf 1204359) (lf 136349643374616) (lf 1204359) (lf 1204359)) (lf 29140078370853) (lf 745549) (lf 13577312605488510795824)) (node (node (lf 110512261177481) (lf 16912769148) (lf 110512261177481) (lf 110512261177481)) (lf 1433647) (lf 132506252353741) (lf 141303956119745)) (node (node (lf 47832446984199) (lf 16643981379) (lf 47832446984199) (lf 47832446984199)) (lf 1396149973036613654) (lf 123709890977949) (lf 3391797)) (node (lf 34636831121431) (lf 12953575585) (lf 135255904026822) (lf 3285391))) (node (node (node (lf 13221568645) (lf 15771861020) (lf 13221568645) (lf 13221568645)) (lf 100617059377319) (lf 14027432133) (lf 2056371)) (node (node (lf 96217938911367) (lf 105565196386356) (lf 96217938911367) (lf 96217938911367)) (lf 8781505959783715618958) (lf 8043744303020015894674) (lf 3514795)) (node (node (lf 118208171532423) (lf 131955623329876) (lf 118208171532423) (lf 118208171532423)) (lf 12953542837) (lf 1826911) (lf 3506497)) (node (lf 53328528793629) (lf 46734143692805) (lf 16175145161) (lf 3187075))) (node (node (node (lf 11208351879) (lf 10604077086) (lf 11208351879) (lf 11208351879)) (lf 10920940888539839889416) (lf 14027448519) (lf 25233924200)) (node (node (lf 10403111059) (lf 116560447045686) (lf 10403111059) (lf 10403111059)) (lf 106114751783057) (lf 1108007568553951430) (lf 3408153)) (node (node (lf 1261025489527668744) (lf 16643981419) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 864793395117523100) (lf 123710025097375) (lf 3490121)) (node (lf 53330676293649) (lf 12027628456416746422278) (lf 1941739) (lf 92368640737296))) (node (node (node (lf 40134926082057) (lf 13422362659) (lf 40134926082057) (lf 40134926082057)) (lf 1925295) (lf 62127843418185) (lf 17249050861)) (node (node (lf 46731190509573) (lf 131954281152576) (lf 46731190509573) (lf 46731190509573)) (lf 12550840499) (lf 14698569883) (lf 3309863)) (node (lf 837756402579759250) (lf 106115691405471) (lf 1153045214564942032) (lf 3539287)) (node (lf 123705863938193) (lf 57729796874249) (lf 1957999) (lf 86871619387416)))) (node (node (node (node (lf 1597587) (lf 10940022812) (lf 1597587) (lf 1597587)) (lf 11611218085) (lf 1679555) (lf 141303419347121)) (node (node (lf 86321394720901) (lf 11274838056) (lf 86321394720901) (lf 86321394720901)) (lf 7449468967) (lf 123709085524113) (lf 1157563659344150720)) (node (node (lf 100615582834835) (lf 116561655005256) (lf 100615582834835) (lf 100615582834835)) (lf 1107986125593821334) (lf 123709890928845) (lf 3522869)) (node (lf 87421577519247) (lf 12953460897) (lf 135255903748262) (lf 3408241))) (node (node (node (lf 882795696314450053) (lf 10603487262) (lf 882795696314450053) (lf 882795696314450053)) (lf 12282306727) (lf 14832738501) (lf 991317)) (node (node (lf 1187857) (lf 116560312827956) (lf 1187857) (lf 1187857)) (lf 35737416605737) (lf 120960574963908) (lf 3293455)) (node (node (lf 7895918115861830975622) (lf 14362173526) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 16980074677) (lf 6510338135) (lf 3195205)) (node (lf 35736342749201) (lf 13758963909) (lf 15638012073) (lf 3416479))) (node (node (node (lf 13356032135) (lf 138549069316126) (lf 13356032135) (lf 13356032135)) (lf 792726454291169416) (lf 14966972615) (lf 16712122600)) (node (node (lf 945853788618670227) (lf 15772074038) (lf 945853788618670227) (lf 945853788618670227)) (lf 97318390276241) (lf 1108007568553853078) (lf 3522841)) (node (node (lf 10738671766) (lf 136355548954736) (lf 10738671766) (lf 10738671766)) (lf 35738356244535) (lf 1008928926708908190) (lf 3244363)) (node (lf 106113677910173) (lf 113812943986823) (lf 68727060930637) (lf 9664225296))) (node (node (node (lf 110510650499207) (lf 14362001443) (lf 110510650499207) (lf 110510650499207)) (lf 3288703013) (lf 62127843385361) (lf 25636487262)) (node (node (lf 1237015) (lf 13423370312) (lf 1237015) (lf 1237015)) (lf 6863008549520194945170) (lf 53332555817045) (lf 3424553)) (node (lf 981886983952621714) (lf 105015911309471) (lf 1153045214564843680) (lf 3318163)) (node (lf 123708011454617) (lf 12101532530700077023240) (lf 16175194319) (lf 98966247473176)))) (node (node (node (node (lf 2483101701) (lf 105563585773596) (lf 2483101701) (lf 2483101701)) (lf 12148121765) (lf 1925327) (lf 8892402629997261095088)) (node (node (lf 774704907479523460) (lf 117659019165736) (lf 774704907479523460) (lf 774704907479523460)) (lf 12819243183) (lf 8265082710607389065360) (lf 3195139)) (node (node (lf 118208171548823) (lf 15772221512) (lf 118208171548823) (lf 118208171548823)) (lf 1564859) (lf 123709890863261) (lf 3506487)) (node (lf 8191210140627843104918) (lf 1597507) (lf 62129453998121) (lf 3539313))) (node (node (node (lf 2617368583) (lf 100066161770526) (lf 2617368583) (lf 2617368583)) (lf 12282290311) (lf 15906480269) (lf 696373)) (node (node (lf 7674566190327676371080) (lf 15772057652) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737416572945) (lf 14765695172) (lf 3490067)) (node (node (lf 18143619768341) (lf 138552827412566) (lf 18143619768341) (lf 18143619768341)) (lf 16980123829) (lf 6376087639) (lf 3211591)) (node (lf 35736342732825) (lf 14295867589) (lf 16712016073) (lf 3473791))) (node (node (node (lf 40133852209159) (lf 12080930868) (lf 40133852209159) (lf 40133852209159)) (lf 1044931881915957384) (lf 14966972559) (lf 16846119099)) (node (node (lf 46731190509587) (lf 12885450816) (lf 46731190509587) (lf 46731190509587)) (lf 132503030833297) (lf 6241869851) (lf 3440925)) (node (lf 1269787) (lf 4362592311) (lf 1585320401457348688) (lf 3359055)) (node (lf 123705863954585) (lf 14430101703) (lf 16980517101) (lf 117657408552976))) (node (node (node (lf 84122371432581) (lf 1925155) (lf 84122371432581) (lf 84122371432581)) (lf 11879686285) (lf 132505178595529) (lf 141304224751857)) (node (node (lf 47830836387863) (lf 14362894422) (lf 47830836387863) (lf 47830836387863)) (lf 12148162724) (lf 68725987057749) (lf 3162411)) (node (lf 51129505521685) (lf 1581121) (lf 15906414757) (lf 3473761)) (node (lf 8265006124671624773776) (lf 128107132035271) (lf 1080995317913600174) (lf 13087473688))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25760d6835d070d 0xc46188862b0631 0xc6636887a70ef9 0x19ea4afc2ed0629) (w 0x1d94265496186d6 0x258e0a686cd0d66 0x1d1c4b2c7bb0ec9 0x25a63dd871892cf)) (q (w 0x25b6184896b8d9a 0x25824b7c0eb0292 0x1edc3da49718a7a 0xda411383068f6b) (w 0x1c0c109826512e7 0x1a8434e86a30dce 0x16424bac0050d36 0x4140a449778c56))) (q (q (w 0x25ee2ef867292f3 0xc8c0bb497d8cb6 0x259436641778316 0x5344c0c4c712ff) (w 0x1ab43de867a9307 0xafc45449858ed2 0x261e03980790fd2 0x26262a785490849)) (q (w 0x262e339862d0971 0x1ee24c6c10d0611 0x46c00c498f8f76 0x4342644991822a) (w 0x26564c284c69327 0x135a4cbc10d0a8a 0x12ea268c4d10c52 0x1ed43cb44d78776)))) (q (q (q (w 0xbd417981748f2f 0x23042ef88c49333 0x24bc2ef89329337 0x1a0c34088e8933b) (w 0x252434788f2933f 0x189c339499f933e 0x23cc0f288569343 0x77c0ad49a39292)) (q (w 0xdbc1ba8272934b 0x269e0ee815a86df 0x1e8a36ec7b70db9 0x23c24d4c7b90f76) (w 0x26ae4a3885503ca 0x1d524d6c7b70e51 0x1eec3bc49af8f62 0x159c4d9c7b91363))) (q (q (w 0x26de3208656936b 0x1ee433d49b98b66 0x26f639389bb8d66 0x1d8a388c7a70e21) (w 0x177c2c049bf8f6e 0x1d924e1c3b91383 0x271626289b19362 0xf6432382370b29)) (q (w 0x27261ec8594938f 0x1cbc4e5c7830f01 0xe244e7c567139b 0x274e1ec84d493a3) (w 0x12da4eac6af0f81 0x273c1c649d7876a 0x276e1ed84d093b3 0x1c9a4eec35f0cf5))))) (q (q (q (q (w 0x1c9c1c549df8f76 0x4424f0c7b90d66 0x25a439346c98d92 0x27960e9819a93c7) (w 0x9ca4f3c5c50cb1 0xed425f42d585aa 0x27ae1af838a93d3 0x15e24f6c1d30339)) (q (w 0xd541c549ef892a 0x27ce3dd879493e3 0x171c4fac6450cad 0x27de4e285668b8f) (w 0x104c38387770eb5 0x190c32a49f984ca 0x27f6322865493f7 0x1c22225c44b0989))) (q (q (w 0x195a384c2650d56 0x128c25c49ff8c86 0x280e1e484c49403 0xdcc11ac2350621) (w 0x15944d98960940b 0x282629384b8940f 0x1e94356872b13d5 0x101c21784088d5b)) (q (w 0x283613d82729417 0x2772387c7b70e1d 0x62507c78113aa 0x62488c88b1222) (w 0x8bc1884a1185ea 0x28564f0867c9427 0x22ba4f0c9e10cf5 0x239250bc8bb03ee)))) (q (q (q (w 0x97250cc92903ee 0x1e9250dc2070412 0x287639587a58f4e 0xc5a50fc5df0c35) (w 0x13ca510c6290c62 0x177c30e4a238cb6 0x1c1e3838264944b 0xc5a3dcc9f30f71)) (q (w 0x8dc32483dd1422 0x179c16c862493e7 0x1acc3b284c69423 0x159c514c779144f) (w 0x28b60f4815c9457 0x211641c88450031 0x28be08f81230232 0x21e447f89911095))) (q (q (w 0x26444244a2f945e 0xc5a4c8c8fb10ea 0x82410588630c96 0x28ce29b8a2a9463) (w 0x26da51ac9e3070d 0xd7c1c34a378b16 0x27a629289e89473 0x159251dc08d02a9)) (q (w 0xf1425d4565838a 0xc164f18304947b 0x1c6451fc35f060d 0x28d41834a418d66) (w 0x1e9c3954a4386be 0x13b42aa4a458dee 0x68c0cd8457148f 0x292e1dc85849493)))))) (q (q (q (q (q (w 0x1312526c65f0c65 0x1acc3b28a4f8a6e 0x294e0dd87ee94a3 0x17d420989af0f15) (w 0x1abc3b684c4935f 0xd7c29b83070e3e 0x1da63d3876894ab 0xd8c1c54a578f7a)) (q (w 0x1d942624a598376 0x1e9c3a54a5b8d66 0xfdc52ec77d0e97 0x1c6e3d3871a94bf) (w 0x19ec1838a618f7a 0x161414385ec94c7 0xa1c1304a658b02 0x9ca140c5ed0502))) (q (q (w 0x1e9c37b4a678692 0x299e19b8a668def 0x29a61f88a5b0e8d 0xbfa535c7a10ead) (w 0x14542794a6d85da 0x17a42c04a6f82d2 0x29ce2f4858294e3 0x29d619c834d04e5)) (q (w 0xdea53bc9b30cf5 0x29e60d1819d064e 0x35a354c6ab0d51 0xa0c13946ab85e2) (w 0xbb44af82ff06ee 0x29f6179863294f7 0x1c7c53fc7830ed9 0xc541aa867a9503)))) (q (q (q (w 0x2a1617982729507 0x18ca543c35f14c5 0x18fc4014a898cb6 0x2a3632086529517) (w 0x158c547c9cd070d 0x27164e285629523 0x158a549c4730ad1 0x2a041854a959362)) (q (w 0x1d3e3c1874e9503 0x9441fb86fb8df6 0x2a5e160859f08e6 0x53c36bc6b10dad) (w 0xe741a0836e9533 0x3dc0a641d783ae 0x2a7623c85669537 0x1a8635186a10009))) (q (q (w 0x532351c167033d 0x14f44254a9f80d2 0x12a45264aa18a6e 0x2a9638487929547) (w 0xc52553c4650c3d 0x2a16104823b150a 0x1c8237ec6b10df9 0x8cc13947218d62)) (q (w 0x11cc2cf83f69553 0x1c5a556c06f1557 0x11cc1f846b18d62 0x1c0e38182648e2f) (w 0x9ca3abc7570825 0xcd41394aaf865e 0x1bc4534ab1868e 0x1e6c3cc4ab388e6))))) (q (q (q (q (w 0x13ca3bfc77f0f33 0xdac4b74ab582d2 0x19fc329496f81fa 0x2ae63418652956f) (w 0x1b4c3a6c79b0e99 0x159a55ec14f1577 0x1cac1c54abf94ba 0x1bc03587ce9583)) (q (w 0x1bc55e8aaa9587 0x2b1618c8568957b 0x17ac2c14ac7829e 0x2b2e07e830c9593) (w 0x2b360e681c1103d 0x25ae186896b0299 0x12567c9bf0d9d 0x2b2a34dc69d0d36))) (q (q (w 0x2a04264469d86d6 0x1be63cd86f89597 0xf245274ad18da6 0x1db44ea867695a7) (w 0x275628085628edb 0x109256ac1010299 0x1e9c3684ad782d2 0x27123d3c72b0da3)) (q (w 0x18fc45c49c58a6e 0x1d8e4d6876295b3 0xa6c2fa83591549 0x2aaa4d6c6770cf6) (w 0xe32552c473157e 0x277c3b24abf8e4e 0x181c2b34765871a 0x2b6e1e2858493bf)))) (q (q (q (w 0xe3456ec7a70299 0x2b86037814c95bf 0x1e04571c5370ac5 0x1abe1c6872f0d5e) (w 0x1ace35987190615 0x159a3c0c0f71491 0x5324d8c4cb1362 0xb7c0604abb9576)) (q (w 0x2b9e1e284be95cb 0x2ba61b1853d0cf5 0x18ca575c537113d 0x35a576c4a705ea) (w 0x129c17a8aef82ca 0x2a6654c878495e3 0x20c2571c77915c5 0x27424e4af38582))) (q (q (w 0x2bd60f380bd0186 0x127257bc9cd0ad1 0x10d606180bd086a 0x127638c87bb0de5) (w 0x265a38cc4a71411 0x18fc493499786d6 0x2bee0ed815a95f3 0x18ca57ec4a309a5)) (q (w 0xd42195c32d0656 0x2440ae432d8646 0x2bfe07b84c886a3 0x2aba580c2bf0719) (w 0xa0c1a94aaf8676 0xc16182838a9607 0x68c0cf845b15ad 0x15c24c4c3a71312))))))) (q (q (q (q (q (q (w 0x10e42c14ad78a9a 0xeac25f4b058b0a 0x2c2625184ba960f 0x19ea585c1bf0719) (w 0x1872586c54506c6 0x53a587c6230866 0x1bc2cf825115a2 0x2c4e03782509623)) (q (w 0x4409b4b158b3e 0xb3c5574b17802a 0x18a425b4b19873a 0x51a58dc5190caa) (w 0x2a4061414792fe 0x1ee63dc861092ff 0x16b458ec68b0ca5 0x169c2ca4b1f8c82))) (q (q (w 0x1c09b4b218c82 0x1a3c4fd41378012 0x2c962a584ce9647 0x2c9e2548547099d) (w 0x192c09584ab09a9 0x1bc03487da9653 0xcfc4aa8aae9657 0xcc41a08272965b)) (q (w 0x1cde3d887368683 0xc5a597c5bf0cad 0x17fa598c05500ae 0x259c1fa4b3388b2) (w 0x2cd63ca861092cf 0x56a59bc4e902e9 0xb417f4b398096 0x15144b04b3b82ba)))) (q (q (q (w 0x1474244857892c3 0x2cfe3b584c4967b 0x15da5a0c4830aed 0x4945184b438a9a) (w 0x120c2a585769463 0x2d1e1e48596968b 0x195a5a4c4f5097d 0x19625a5c6410b4e)) (q (w 0xc7c5814b4d8b5a 0xa741ce4b0385fe 0x2d3e19d8aaf06de 0xb3c5a8c0a9055d) (w 0xcec5578b4f06de 0x2d4e11d8312969f 0x2d5626389650f45 0x24ca52bca57098d))) (q (q (w 0x2d6631a8b578c6e 0x2582506c29f1419 0x1342ca496194ae 0x2d76017858496b7) (w 0xfe25afc39912fd 0x11dc1fc4b618756 0x1aa6354800496c7 0x16525b2c63b1261)) (q (w 0xfe25b3c5a50c8e 0x8fc18b4b6980da 0x2db64cb885496d7 0x30a5b7c0a90345) (w 0xc7c1be4b71814e 0x2dd6136835296e7 0xc4a5bbc22105fd 0xa8c18b4b79854e))))) (q (q (q (q (w 0x9cc5bdc2ed12be 0x2d4a5bec6270cba 0x19244af4b7f8c92 0x257c5bd8b729703) (w 0x2e0e1ee840896e7 0xc425c2c28305fd 0x1cc25c3c22506aa 0xa940d147318e66)) (q (w 0xc425c4c3790622 0x295c5864b8b853a 0x29ec5b94a578a8a 0xee425d4b7396f6) (w 0x7941b7839c971b 0x28c61808a30971f 0x9ca5c8c5190971 0xe725c9c3430666))) (q (q (w 0x12ea5cac3711716 0xdcc1884b97805e 0x1b8639986e09733 0x146458d857b0ce5) (w 0x104c53587389637 0x15fc17f43b18762 0x12e425f898b0c62 0x167449047398a32)) (q (w 0xbc409d4a6b8b42 0x151433d4b9b85da 0xbde10582f6973b 0xf92330c5d30cc1) (w 0xea425743e5874e 0xf1e1d283c6895f 0x17fa120c2090481 0x173c2f645ff8ba2)))) (q (q (q (w 0x88e10382228bdb 0x194a5cfc64512bd 0x81c5064ba18c8a 0x2cce2e88b32941b) (w 0x17725d1c68b13cd 0x81411645dd8b96 0x8ae102822a845b 0xf421d9c3a10765)) (q (w 0xe8c1e743d18746 0x17d62e685f4879f 0x852109c2030425 0x4b450242158406) (w 0x2a163248a84940b 0x2622140c5cf0501 0x1a0458d498983b2 0x27ce1d389f29637))) (q (q (w 0x2d3a225c5430895 0x2dec53d4b4f83c2 0x25d6101897494f7 0x12353c6a70009) (w 0x1a94002469f8d3e 0x1a9635e80cc800b 0x992066c6bf0199 0x1c0413246bd8dfe)) (q (w 0x99638282648d7f 0x104a18ec7230639 0x1d5420946ff8ea6 0x1c163ac84128e03) (w 0x104a391c75b0825 0x1d7c22644138eba 0x13863b884e0889b 0x1a92226c7bb0899)))))) (q (q (q (q (q (w 0x1edc18e46a58f6e 0x1ae63cd86b8863b 0x33236ac7830da9 0x1ccc35d40cd8f06) (w 0x1b1e3d786c68d77 0x1af2375c7af0dd5 0x1ebc37f46bd8f5e 0x1a7e3d8869e8dff)) (q (w 0x1c0235fc7b10d7d 0x1e8437447018f62 0x1bb63d086ec8dd3 0x12399c7a10e81) (w 0x1e3c13240058f1e 0x1c163c7870484cb 0x1cea35bc7770d6d 0x1ddc3a1473b8eee))) (q (q (w 0x1a9e3bb86a68e83 0x1bc2391c7770e45 0x1c9436246f18e4a 0x1c9648480188d8b) (w 0x6220dc41b0031 0xe9400c43a98752 0x1d0e4348018874b 0x623a9c9070031)) (q (w 0xe9c00c439f873e 0x105e20b8018874f 0x62210c4210031 0x23dc00c47559132) (w 0x1d6e47d80188eb3 0x623aec8e10031 0x243400c475f922a 0x1dde47f80188ee3)))) (q (q (q (w 0x623c1c8cb0031 0x240c00c478f8ffe 0x1e8645980188f37 0x623d7c7d90031) (w 0x5c21240199046 0x1ec64368424802f 0x1092006c00d0849 0x220c3d840138026)) (q (w 0x1c964418724884b 0x1d4a3a1c2010e85 0x21ac1cf47539102 0x1d5642d8754873f) (w 0x1d6a3acc8710eb1 0x219c3ae475b90ea 0x1d7e447875e8ebb 0x1dda3b8c8870ee1))) (q (q (w 0x218c3c1477790f2 0x1e3e3f9878e8f07 0x1e823cdc87d0f35 0x1f343d747a190be) (w 0x6640b80188f5f 0xe0a3d8ca850621 0x1ede1ae898d13c6 0x129c3ddc3bb0751)) (q (w 0x1f3628c84b9097e 0x12542dd83b90815 0x4c00b89108fb3 0xe923ffc951001a) (w 0x2442411c121022e 0x2632434c121022e 0x19242ca486d86ba 0xc2244cc2371107))))) (q (q (q (q (w 0x232e3e188b38e42 0x189432e82d9069d 0x23862de85df0ce6 0x160c17785e306a5) (w 0x23de2de821b05fe 0x86c47dc2f105fd 0x240e50e838691ff 0xbb4483c21905fd)) (q (w 0x243625383a49213 0x164248ac4bf0972 0xdc41ce4a85846e 0x2e9e5c982cf174b) (w 0x2a4a5d4c3ab0979 0x11cc1fc4bab839a 0x2b3e56784b4975b 0x14040728baf829e))) (q (q (w 0xb6c16782729763 0x2ed607c86a09767 0x19ea5dbc36b1091 0x11c42094bb98a66) (w 0x181c33c4bbb88d6 0x2efe070814e977b 0x9325e0c2c10719 0x29ba5e1c2050406)) (q (w 0x29be32d85510952 0x12ac5e2c12901ad 0x25445d987e8978f 0x143654bc99116) (w 0x1e242ee41138226 0x26cc2b145dd8e46 0x13dc2998bb90f13 0x2f3607c83089797)))) (q (q (q (w 0xbb409883730629 0x1be43d44bcf8c96 0x2f4e299856297a3 0x2ac06044f789ee) (w 0x1600286c297ab 0x2f4a361c4a31411 0x10ec0514bd389f6 0x2f6607e814c97af)) (q (w 0x1ffa4ebc52313ad 0x1a9a5edc5530aa2 0x5c3ae4bdd81b2 0x19da5efc00d0026) (w 0x8a41854be18be2 0x25c04180c497c7 0x2dc603b8b7097cb 0x2f9e053809b0179))) (q (q (w 0x19ea5f4c4710ad1 0x4045da436786ce 0x2fae07a814a976b 0xc225f6c0fd0611) (w 0x276a5f7c0fd06d6 0x154c26849db825e 0x2f945b8891097e3 0xa4c14a867896e3)) (q (w 0xa4c14a867c97cb 0x11ec37f87608527 0x2fd64a5890b17e7 0x2fde32383d9099d) (w 0x238a5a8c37916a1 0xa9c5334bf988ea 0x1d7a5fdc2090ba2 0x3d25fec1330256)))))))) (q (q (q (q (q (q (q (w 0x3a40a74005800a 0xcf441a40f580c6 0x1b5c3d64bff867e 0x300e037824e9803) (w 0x11ea602c4670ead 0x236223dc411081e 0x301e46e88c70d0e 0x1dd406e80d90a11)) (q (w 0x3763ab87050d42 0x244c485868711bd 0x302e2e686769813 0x193a606c3590cf5) (w 0x303e0a68c019802 0x12f2608c3d90b1d 0x1bc1fb4c138946 0x159c2238676982b))) (q (q (w 0x119c1fb4c178a76 0x306e06480049833 0x53a60ec0350749 0x17456a4c1f80de) (w 0x308629e856295ab 0x193a611c3ab1825 0x257a612c6f90f52 0x30040a44c278c96)) (q (w 0x30ae56882529853 0x1d3c3d54c2d829e 0x2cb64478b2c985f 0x81c60e4c31867e) (w 0x287650e864e983b 0x1eb43274c33871a 0x2f7e4768bde986b 0x30de25d84370a55)))) (q (q (q (w 0x30e605584870181 0x30ee3e385270fd5 0x53261ec017074d 0x1c1a61fc5630632) (w 0x1642620c2b3056e 0x31162fc8c438476 0x5c00680130eed 0x29741fc4c479272)) (q (w 0x7545b84c498ace 0xe2c522825096e3 0x313639883869897 0xe1a52fca5f0ad1) (w 0x1f0c33d49bd937a 0x1b443958386989f 0x314e4c789dc98a3 0x1ffa62ac7a7029d))) (q (q (w 0xc2228ac5290a2a 0x31663938c5792d2 0x1d341fc4c5b8716 0x196c3ff4c5d8da6) (w 0x2fde2518bf698bf 0x1ffa630c5ef0ced 0xf642044c638bee 0xdac62b4c658b5e)) (q (w 0x29844b84c678d9a 0x14ac0ea80be98d3 0x31ae20e80ab090e 0xe2a3c4c7890cf5) (w 0xeac1fa4c6d98aa 0x31c60098c1c98df 0x25a4639c35f0611 0x1c8a63bc6cd18eb))))) (q (q (q (q (w 0x1d5a63cc53b0a66 0xc1a63dc53b0a66 0x29141c14c7d8e42 0x29164e685628707) (w 0xc5a568cad10299 0x1cac11286d11536 0x2aba625c38b1896 0x7845a78b190556)) (q (w 0x31fe2828562969f 0xb7616e82d104e5 0x136239fc73f07a1 0x159a640c0f70792) (w 0x1352641c14f0632 0x2d3c3ee4c8587c6 0x321e43a892d1092 0xf6e1e983db1879))) (q (q (w 0x1dc261ec2d30181 0x32264a680170026 0x135a645c35d18ad 0x154c2674c8d8946) (w 0xa9c1204c8f87a6 0x2b02648c5950b1e 0xbc2004ac18da2 0xd7c62d4c938812)) (q (w 0xd8c29e8a1498b7 0x325e1608c5a992b 0xea264cc4e70cc1 0x26cc33b4c9b8956) (w 0x30264ec5631367 0x32861698c9f8152 0x299a5a9c37916a5 0x19fc32a4ca396f6)))) (q (q (q (w 0x329e05380bc994b 0x1952654c49d049d 0x114c2ff4cab8d06 0x32be02f814c995b) (w 0xc22376c6ed0455 0x96a658c0fd06ba 0xac0604cb380b6 0xaec1c64cb58186)) (q (w 0x12be06984ae996f 0x28a65cc9cb0f55 0x32ee06080c30056 0x15da4eac1c713a9) (w 0x32fe2a78cbd88fa 0x67c0ce82a90169 0x1952660c41d0a92 0x21c0ae4cc38d02))) (q (q (w 0x331e3228cc2998b 0x2e92664c519097d 0x332e1998b9305ba 0x20ea5b5c64916d5) (w 0x12c5ad4b9d973a 0xc5c025815896b7 0x28a65148562999b 0x332a667ccb90acd)) (q (w 0x1fc0ae4ccb8d0e 0x334e054819a99a3 0xea266ac52f0abd 0x46c0ad4cd780f6) (w 0x336e03981db19b3 0x57266ec10d098d 0xe6c66fc1570092 0x338e25284bc99c3)))))) (q (q (q (q (q (w 0x160a672c6391121 0x229a673c5e3043e 0x28dc2c84ce98b36 0x14e42b34ceb8b1e) (w 0x1fc0a94ced8376 0x2a414e80bc99df 0x2de61558b7899e3 0x12fa679c4a309a9)) (q (w 0x8fc5904cf58772 0xcc45d981d699ef 0x19042d38cea83af 0x33e608284c68663) (w 0x33ee32085a70ca5 0x131c07d81030d51 0x112c2264cfd8826 0x112e4b285f10796))) (q (q (w 0x11362ef89a11949 0x2d8a4d0c3b9096d 0x1d1c1fb4cff80d6 0x2e9e0fc8ba69a03) (w 0x28a2679c13319e5 0x15da681c4f90a62 0x8141834d05892a 0x342608284c89a0f)) (q (w 0x2ec2685c63b1225 0x2b3c0a44bb18382 0x2b3e07281c10a02 0x2404686ccc31a15) (w 0x4d40b48821159e 0x23e407b83a1027a 0x13b426980cf0972 0x2b3e27784e90c86)))) (q (q (q (w 0x13a425c8d0d11f1 0x325c4854d0d89de 0x190c68581bb194a 0x1b841b58190992f) (w 0x343e4b8853d0f86 0x325c46f8cab1a15 0x47c4218d0d1202 0x12e447c8acf0ffa)) (q (w 0x13bc46484d301ee 0x325e32184e909da 0x4d4685c08502b9 0x4d60d3839f031a) (w 0x47c41081c10ff9 0x33c09a884302d2 0x47c6878842826b 0x57c26980f7026a))) (q (q (w 0x225c32184ed09de 0x1ff209ac8c9192e 0x240209ac135159e 0x4d632181351a1a) (w 0x522567c63f1161 0x7340a44c9781c6 0x343e1ae838a9a1b 0x34462a289850999)) (q (w 0x344e07285010969 0x345627484ef0971 0x345e29b835f1309 0xfc423985ad1215) (w 0x1d341d083a30b32 0x346e2f783309a33 0x342268ec1df0ae5 0x34743fe4d1f8746))))) (q (q (q (q (w 0x293c48086811a3e 0x1a0468e4d218746 0x275629b89d49a3b 0x1ff40df80e512f1) (w 0x1de44ea89011a3a 0x34843b789650dae 0x13a427681691042 0x240434085729a3b)) (q (w 0x1b840c881a70376 0x4342a284cd0ede 0x18ec4898d1d1086 0x13a4276815f0746) (w 0x22cc3b7419186be 0x64468a88f88dc3 0x244c19f8ace8323 0x237c68a88f90c76))) (q (q (w 0x232409a88fd0322 0x64615681a2826b 0x243a459ca510f45 0x18dc47c4a518c72) (w 0x347631a8912959f 0x12fa690c4950add 0x18e44584d238776 0xe8c2cd87169a4b)) (q (w 0x12e45674d278742 0x34ae27484ef1a53 0x25ea696c1c71471 0x34ac4874d2f8d0a) (w 0xe8c4c94135826a 0x34ae1ea858e9327 0x34c6191834b02e9 0xe8c52785371309)))) (q (q (q (w 0x232446f8d3386be 0x6ec1ae8c4c9a6b 0x210c29e835d189e 0x1342627c8df1202) (w 0xe7c00b855307be 0x2c246948437078a 0x241431b88f90946 0x34d462788fd023e)) (q (w 0x313e09a88c91202 0x344608683a31a21 0xfd269ac3a30991 0xf1448a4d37985e) (w 0x34e656784bf10d6 0x34ee00b800d073d 0x146447c4d3d8906 0x34fe31a86371226))) (q (q (w 0x3472627cc4f1a72 0x16841fa4d39867e 0x13526a0c3a10746 0xf646484d438c8e) (w 0x16642d088f50c8e 0xa1c1114d45912e 0x35260ee81569a8f 0x274a6a5c09102b1)) (q (w 0x123c69e49d38c8e 0x18e469c88b09a7b 0x193a627cc4f1a73 0x16846a08c2f985e) (w 0x9243274d4180de 0x35362bf84bc8493 0x34226a7c3df1921 0x23f46a8c7a312ca))))))) (q (q (q (q (q (q (w 0x355632384d29aa7 0x34a606a8d3f1a51 0x16226abc38711bd 0x19c46acc8f50772) (w 0x160a6adc4b91a4e 0x356c4858d5d8bbe 0x23f42cc8d450436 0x1e943a58d090c9e)) (q (w 0x355c393872b12ca 0x240431b88f906be 0xd2c41081bf1a52 0x232462787fd0746) (w 0x35468e8d3911be 0x34c445840d59a4a 0x35468e81350c72 0x4d6191817481ab))) (q (q (w 0x347a627c3c51991 0x15da370c1050dc2 0x170432c4d29890a 0x134c22b84d49a63) (w 0x35160fb81569a73 0x1e226abc64309a5 0x28ea6adc1cd06ba 0x22c0a94d5f83b6)) (q (w 0x16cc5464d6183b6 0x1ca44df8d129ac7 0x12e421b84ba9acb 0x30de61b84b89acf) (w 0x5726b4c5f90c3d 0x31641c34d6b805e 0x35be0dd85629adb 0x34f26b8c2bf0715)))) (q (q (q (w 0x2d2c4874d3d920a 0x133206ac0d51ae7 0x145c25f44cd820a 0x133c02a84d29aeb) (w 0x35e632184a31aef 0x4a6bdc5a713fd 0x4bc26c4d7d88a2 0x2c763218b1c9aff)) (q (w 0x13526c0c3c70b09 0x346459f4d8380a6 0x26dc1d185b311ea 0x16cc3294b3f8a6e) (w 0x19543138b1a8ca7 0x1ac0a64b1b8cb2 0x36161dc85809a33 0x2c226c3c53713b9))) (q (q (w 0x18dc47c8d898772 0x36363908c729b17 0x30be693859b185d 0x274a693c4a313ad) (w 0x18dc4874d8f8946 0x2cda6c9cb4b1b23 0x244c36184b90646 0x2b3c00784a30c6a)) (q (w 0x2cde5a5890f01aa 0x22c4699833f11bd 0x18d431c89131a67 0x2d2c4878b3711fa) (w 0x1e8c3274b379192 0x1e8c1248aca9b2b 0x41468f896312ca 0x304c47e42498746))))) (q (q (q (q (w 0x9262b184f50492 0x1f0a6cbc1b50ac5 0x1b0c5674c4d989a 0x4c2a78a789b33) (w 0x5d41df804704da 0x12e42778cc902aa 0x77c28c800f120a 0x35408d8b371202)) (q (w 0x344442186e10ffa 0x366e464837f06be 0x237c6cec33f1a49 0x2b3c5a5890f1b36) (w 0x35f26cdcb4b121e 0x19cc2bc85730872 0x210c08d81569afb 0x1a2446f835f1a22))) (q (q (w 0x12e4664862d1afa 0x7ac6c988f91a2a 0x148446480d5120a 0x344659b89011b36) (w 0x237a370c35f0dc1 0x34443fe86e1068a 0x5c2370c8c91b36 0x4d20b8c4ed0a9a)) (q (w 0x191c6bb4135801e 0x4d4277800f02e2 0x4d46cc88fc826b 0x2cdc48086e111fa) (w 0x35606a8b4b121e 0x4d634481f70ae5 0x2d9a0b8c54d13b5 0x166c48583e30472)))) (q (q (q (w 0x243c06a8d1c89df 0x6cc1c340d59696 0x189259bc35d0dc3 0x177c47b4d1185c6) (w 0x7dc0f5821b0b06 0x168403689669a2b 0xee447e88f51326 0x23e425c84bf0946)) (q (w 0x1f5c68a88970c6e 0xe8c0ef81f51086 0xea24b3c8c90742 0xb420084a7009a) (w 0x1f641dc89a11496 0x21ac6a088f5092a 0x177c68e47d9959e 0x1f6444b821b0b06))) (q (q (w 0x34723ecc9670ffa 0x34f24b3c5790d0a 0x177c339865b0026 0x120c31a89130d0a) (w 0x1f644828967091e 0x12ac06b47d98b4a 0x210a4b3c11905e2 0x34244c987fd03be)) (q (w 0x129c25c49938746 0x34ee0098d3a9a2b 0x34ea3eccd3f0fb1 0xa342f64d3b920a) (w 0x35f62538b8c9a7b 0x23e41dc8d3f097d 0x151c5114d3f8c6e 0x128c6a9864e9447)))))) (q (q (q (q (q (w 0xe8c31b88f91722 0x23243ec890b0b36 0x354e68e8d3f11ea 0x3dc6c9c05b02a9) (w 0x1d3c4c98d3507ea 0x193c3d187ab12ca 0xe8c5c884a311fa 0x2b3c68e859b0742)) (q (w 0x23d44648d530ffa 0x1f663ec890b1a7e 0x34924c9c35f0709 0xf5420047d98fb2) (w 0x34fe31686729a6b 0x354e2178433096e 0x31ca3ecc7d91ae5 0x11dc3084d73820a))) (q (q (w 0xa2c2f64d99858a 0x367e2548d769b37 0x2c826d0c2250b2d 0x16d432b4da3844a) (w 0x369e3a5872a9b4b 0x19da6d4c2c10c21 0x29fc3e08dab9a36 0x1f6459f89009b5b)) (q (w 0x2cfc6bd88fc967f 0x36be3218b2e967f 0x19e26d8c4ab13a5 0x3dc1844db386be) (w 0x26d64da867c9b6b 0x347a4f3c67f13cd 0x2740624db79a2e 0x2cfc6c840c58926)))) (q (q (q (w 0x225c6a088f49b23 0x244a6dcc5bd0b76 0x237c59f890f1b3a 0x367659f890f0c6a) (w 0x243a6ddc3c50b11 0x36ea6decb3f0c6a 0x1e942ef864f0b32 0x244c1af83870e56)) (q (w 0x225c10c81cd1b7a 0x23d44648d9d1a82 0x24046c888f9191a 0x36ee59f890f0fb2) (w 0x244a6dfc5990c9d 0x1c9c59b4dc19b7a 0x3dc4218c8b1192 0xe7c17880d7178a))) (q (q (w 0x367446480d51b76 0x2cde6c888f90946 0x9225e2c9d311e9 0x23d41dc89db0a5e) (w 0x364447c88c91a82 0x36740e68b3f121e 0x160a124c7d91202 0x92444b89db8436)) (q (w 0x244c42185df1b72 0x1eac4e586351962 0x367459f890f1192 0x3562124c969166e) (w 0x13be2cc821b09de 0x13bc44b8d411789 0x244c42185df025e 0x92432786351962))))) (q (q (q (q (w 0x243c6ce88c912d2 0x364447c84a3167e 0x361447a4249966e 0x177c27788971a82) (w 0x193c31a85991226 0x243c59b82490f46 0x9266c888f9167e 0x23241248db711f9)) (q (w 0x34943ec89011b3a 0x1012124cb3f121e 0x16c232859907aa 0x1e8c0a685690c9e) (w 0x1dbc4b286d70ef2 0x362c47e8d1f020a 0x148c69d88210382 0x244c27a85110a4e))) (q (q (w 0x18dc47c83b91b7a 0x9244858c2f11ea 0x243c3ec89011192 0x33d447c44ef967e) (w 0x242c61788f50c6e 0x243c3ec89010492 0x1872124c4ef167e 0x48c6a144ef8bf6)) (q (w 0x18e445889670836 0x2cfc48780d510d6 0xf141ef82490ffa 0x144469d84a31612) (w 0x22cc32740d58a46 0xe8c459c5991087 0x2cfc48787d91202 0x24041d18842966f)))) (q (q (q (w 0x210e59f890f0fb2 0x225c2c1821b1a49 0x243c2ef88430b42 0x210e4858b37167e) (w 0x2cdc42189c311e9 0x71c1c348439216 0x234240840a966f 0xee44e281c50fae)) (q (w 0x30bc47a84f50746 0x208406a88fd1086 0x148c2888d3b0a4e 0x2cfc48787d91202) (w 0x23f445982490ffa 0x1f6448083a301aa 0x55206acb3f121e 0x35468e424980f6))) (q (q (w 0x243c5678b3f121e 0x9042c840d5967e 0x34cc59f8a508faf 0x1f644808dc11192) (w 0x210e1dc8c128fb3 0x243c31b8a0111f1 0x1f6447e80d5167e 0x1f6625484d281ab)) (q (w 0x1602459c237062d 0x3332464c5851a8e 0x328c45848fd8242 0x192431a86391226) (w 0x243c06a890510d6 0xbb45bb486b9696 0x35431c88b114a3 0x21ac0908117073e))))))))) (q (q (q (q (q (q (q (q (w 0x21ae5a5890f01aa 0xc6a4f8c9f10635 0x2442054acf8c96 0x2f1628c84b6967f) (w 0x2bfa645c02f02b1 0x2440ad4aff92ca 0x32c614282229947 0x1ff2666c21b14d9)) (q (w 0x100a68ec86b1a82 0x5c3ad4d1f8106 0x34964968013001a 0x134426983e31935) (w 0xb2416a4c9b8c8e 0x17e4166861c85ab 0x19241894d3394ea 0x164c32383e49a77))) (q (q (w 0x192453e4d418b22 0xd941b489f894fb 0x356601a82229a8f 0x160c6c5c5810506) (w 0x207a6cec5df1b23 0x50c2b34db78696 0x6ec3e4414387ee 0x7345294db9839e)) (q (w 0x36ee2cd864e94a7 0x3400980170f1d 0x129c3554dbd9016 0x14342548a229b83) (w 0x370e1bc8a669447 0xc22193c32702e9 0x371e4b48dc5820a 0x32226e4c31f04e5)))) (q (q (q (w 0x325a644c94d001a 0xac12b4c978352 0xc9c0ce402b8062 0xc9e2d58898833b) (w 0x1ba40878be30425 0x84e38387030d4e 0x131a374c443079d 0x29fc2634dcb8a6e)) (q (w 0x2634086871f1b9b 0x37464c78b0c9b9f 0xfa42624dd38e4e 0x2ddc3a14dd58ace) (w 0x1d0e1768121022e 0xe1a6ebcc510291 0x11cc52f4dd99ba6 0x1a415f8c6c94bf))) (q (q (w 0x376e2d389f498db 0xbfc6eec57d0975 0x80c1028c029bbf 0x300c2d588589807) (w 0x1bf42cc85a910de 0x18d44444de18f5a 0x21ca6f2cddb1bc7 0x18dc4444de78c6e)) (q (w 0x18a45b94de99bb6 0x13d441b84bd023a 0x14dc1c3856306c6 0x1eac43b87311396) (w 0x15f43278b090f5a 0xbfc40a8865038e 0x37a4439834b067e 0x2224176887f0402))))) (q (q (q (q (w 0x379444685991bb6 0x378432748158fe2 0x16646ed8889102a 0x20de1618bc2902b) (w 0x1a466581f70fe1 0x81441b824f110a 0x1a245d387cb0406 0x223241bc87f0402)) (q (w 0x379a6f0cde5067e 0x222434287398e72 0x21ec6f2888d1bb6 0x30945e14815902a) (w 0x222440a88850582 0x378443285991bb6 0x20546668858902b 0x379631a888c902b))) (q (q (w 0x131a6f4c0ff14ad 0x125430f4deb8a5e 0x37be5bc8c429bdb 0x37c640a864905da) (w 0x1e326f7c6491bdd 0x30946014df38e66 0x30962ef8de49807 0x18dc44689c310e5)) (q (w 0x21bc40a89c38c6a 0x21642ce88850b42 0x37d66ed8889199a 0x1bf4127805b02b1) (w 0x376c444864f0f5a 0x21646fa8203040a 0x37923a1c743199a 0x14dc43d8df78d0a)))) (q (q (q (w 0x221424c8625098e 0x3dc6f088650582 0xac43d18965102a 0x1f2c601886f1786) (w 0x93c3a187f100d2 0x81432787ad0dfa 0x333442c8df50406 0x19da6fccddb1112)) (q (w 0x263c43d8dfb8a6e 0x126430f85ef0f46 0x81412780690f96 0xb0444282b10406) (w 0x21943d686fd1786 0x1fc4601886f0c9e 0x21643a188891bea 0x37dc6ed8815199a))) (q (q (w 0xb0444284990c4a 0x2f0c158881510ca 0x1a43e58c0310de 0x1bf412787430fe2) (w 0x80c102864f0f5a 0x222466688591bea 0x20dc6f248159bb6 0x19ec1aa8b80906f)) (q (w 0x193c3d18de5931e 0x14dc6fa8ddb1112 0x37e440a883710f6 0x37d432787ad0dfa) (w 0x376c4448ccd10b2 0xb046128884902b 0x2f0c40a8de110ca 0x222432787ad0dfa)))))) (q (q (q (q (q (w 0x333442c8df51bb6 0x221424c8c64902b 0x80455788650582 0x37c4666885910fe) (w 0x21bc3e5881510ee 0x1d0c3f88c0300d2 0x1bf45e1824f00b6 0x80c102864f0f5a)) (q (w 0x333442c8ddb1112 0x1a40a742019bea 0x1d0e34089fa8407 0x1f2e2ce82c11785) (w 0x35723f8c5191401 0x28fa40ac5990436 0x19046614837840a 0x300e31882fe90ff))) (q (q (w 0x1ce643f87391111 0x86c612c66f0b05 0x1f2c42c864f0b32 0x1c744b486f90f46) (w 0x1a244428865147e 0x21fc44487390d0a 0x1ce61008861040a 0x20562cd88151109)) (q (w 0x28fc632c9691b29 0x86c5258de69b2b 0x168442c4de190de 0xcfc4324815902a) (w 0x2a0654084c69bcf 0x22126f8c21f1591 0xcfc43282c10b5a 0x216438e86f91786)))) (q (q (q (w 0x2f0e32c85991a62 0x21845e188371bcd 0x36544324bc38402 0x20544e1886e9b2b) (w 0x2212437c64f0b32 0x270e327886f0b3a 0x20dc4b487a310dd 0x804430833f10ca)) (q (w 0x1f2a6f3cbc31112 0x379c44289c317a2 0xcfc4328bc31112 0x166440a8de08f97) (w 0x20dc4b487a30c9e 0xcfc43287cb10b2 0x2f0c444820110c2 0x1f0c68d86788f97))) (q (q (w 0x8044308d070e42 0x804430869906be 0x219430087cb0e72 0x36544444815867e) (w 0x2054442867f0d0e 0x1f2c1008861040a 0x22244378698902b 0x1e8c4db87cb0e72)) (q (w 0x16641028a3f12d2 0x804430837f102a 0x19e2100c33f10ca 0x1f2e1af873994c2) (w 0xbfa40ac439078d 0x195e32b88378c56 0xd4242cc4750ad1 0x2d2c6f1486f83ee))))) (q (q (q (q (w 0x806100888d110b 0x26de2c8845907c9 0xf742ca49c39132 0x222631c888894c3) (w 0xc4a219c4330b01 0x13f45f44bc385e6 0x80431f885c89fb 0x2fa629b855e97a3)) (q (w 0x146432886290971 0x22345e888730d02 0x1a0c32c4873910a 0x2216442888d17a3) (w 0x2a1a430c9f510c1 0x21ec29b8861040a 0x816442886510e6 0xe72430c98f1b55))) (q (q (w 0x169c102486583e6 0x21ce165897e840b 0x11442bc487b8116 0x22361b18386910b) (w 0x2222683c4290a11 0x816100885d040a 0x365629b81cd0ac5 0x159a621c6491885)) (q (w 0x3dc2634de188ca 0x379e29b83111bc7 0x8161028d7b10ed 0x93a43bc1191b61) (w 0xd41e34d7b80b6 0x179424786249b63 0x37de24d85769beb 0x2a9a6fcc05b07f1)))) (q (q (q (w 0x8144444aa78bde 0x1ff2100c20110ba 0x10fc69e420590d6 0x21762518d568ffb) (w 0x2d4a435c64119d5 0x10c46a948898c92 0x33ae3258cf296a7 0x271a226c67f0899)) (q (w 0x14444be49c78b56 0x33ce0d687b692fb 0x177269ec6810cb1 0x6ec64a45dd8b96) (w 0x2e9e3448ba6992b 0x31aa636c1c918d9 0x150c2254c6b882a 0x27fe2e089fe8897))) (q (q (w 0x3672699c5b11a65 0x11a42254d538b72 0x22a404787e88897 0x8040708bdc9aaf) (w 0x31c600b8c7097bb 0x1954314862b1bbd 0x2d3633f8b4c9bbf 0x36c26fec4970af1)) (q (w 0x16042c18db1886e 0x5226ffc5df089a 0x296c3d14e019302 0x3816082814a9c07) (w 0x3c2703c1090615 0x3c6100869b0d82 0x2aba704c1f702b9 0xe5c21182570466))))))) (q (q (q (q (q (q (w 0x214005815d186e 0x18c410c833d067e 0x18d43f44e0b920e 0x383e31a89509c1b) (w 0x10841d2852b0979 0x15142634e11882e 0x95a70ac10d1c27 0x18d44a44e178462)) (q (w 0x386e31a89469c33 0x1e416a8e1704e5 0xbc461b8e110846 0x86c17f820b0c62) (w 0xcec19f832f067a 0x7144094e0b9c16 0x6e43e34e118f92 0x2482708ce11035e))) (q (q (w 0x15ca70bc47908ea 0x43c0784885910a 0x1842078c1050212 0x1772148c291052e) (w 0x9e6305861104f2 0xe122eec1c9196d 0x32de1af8c5998b2 0x62c15482891b91)) (q (w 0x13426e4c19f13da 0x19f270ec049009a 0xf6459347b98f72 0xeec68f4e1f8c8e) (w 0x388629f86769a3f 0xf3a709c0ff1c25 0x12140064e238e8a 0x17ac3394e258922)))) (q (q (q (w 0x3fc0d9814c9c4f 0x159c21485629c53 0x26b610089ac9c57 0x1a7a34dc2010d35) (w 0x804354469f8402 0x1a8610086a08d53 0x1c1a353c2010d4d 0x80438447078402)) (q (w 0x1c0e10087028e13 0x1afa35ec2010d79 0x80413246bf8402 0x44e100811284cb) (w 0x31024fcc20113f1 0x80406e4c418402 0x16100800481bb 0x2ed260dc2011835))) (q (q (w 0x80467e4bb58402 0x351e1008d4699fb 0x1b82100c2010425 0x17044fa421386c6) (w 0x1a9c377822a8dc3 0x1dd6382877493eb 0x292c48c4e2d9a0e 0x30462d48c109c5f)) (q (w 0xf342fa86a10f19 0x27e23c6ca4f0892 0x16ac2c842bb8576 0x11d43f54e31846e) (w 0x31345744e33924a 0x1ad2574c1bb06c6 0x1ee2038c0710d36 0x11cc30846b588e6))))) (q (q (q (q (w 0x244403c815a989b 0x1e6a0adcd0b10d2 0x250c00b800d0026 0x38de35484129c6b) (w 0xe1c1c683571881 0x31fe0e38c7e9c73 0x12ac325812b09a5 0x38ee218840289a7)) (q (w 0x38f612f802d04b1 0x15e271fc62f0ce5 0x8245544e4183ee 0x141a721c5931553) (w 0x1312283c6ff0ee6 0x1a7c3644e458796 0x391e07f8e008d93 0x9b41a74e498366))) (q (q (w 0xf8c2ca4e4b84ce 0x393e32382391c9b 0x394629a85310ead 0x28214ac2950be9) (w 0x278c4ae428d851a 0x38da4f1c35d0612 0x192445943ad875a 0x32963228ca49167)) (q (w 0x165a729c225168d 0x18e44a84e55846e 0x396631a89549caf 0x361272dc6491c61) (w 0xf9272ec5cf0b52 0x19245424e5f809a 0x398631b8950950b 0x398e2c880570b1d)))) (q (q (q (w 0x18dc4964e658ba2 0x1d5c39983ce9ccf 0x35fe1f18d7e9cd3 0x1c92735c639117d) (w 0x3612736c1170242 0x39c67338e6f8b9e 0x18e44aa833f117d 0x39d64a88e738c6a)) (q (w 0x30c273bc5d913f1 0x170c7374e7984de 0x128c32586329cdf 0x382a73dc2ed0ba6) (w 0x1744198486f90de 0x39fe1e485929cfb 0x39d2711c6a91c45 0x39747334e759cfa))) (q (q (w 0x173c2e986729cfb 0x39f673e891e9d03 0x3a0e2c18d590b01 0x3a162e8886b1cad) (w 0x395e74285a71cad 0x942742c109098d 0x47c0ab4e8780da 0x395c45f4e8983ba)) (q (w 0x2ce60298b389d17 0x29e2746c5d110d5 0x3962747c05500a2 0x174424d861b0d0a) (w 0xbac74689510b9e 0x39d4137826905d2 0x4340dd8c5a9d23 0x6940ea81749d27)))))) (q (q (q (q (q (w 0x3a4c42881a3034b 0x15540078053009e 0x235c1bd82411272 0x163c2c986490c8e) (w 0x108c20f82710ba2 0xba474889430562 0x39d4476826f04d2 0x1440d28e8e809f)) (q (w 0xdec211800f00aa 0x316a0d2c26f04e2 0x132a62dc1cd020a 0x357a747c5371a2e) (w 0x316c4058e8f01ee 0x89442881a51a82 0x130452a8e930aaa 0xac4211841f0ba2))) (q (q (w 0x9a41748e911286 0x235c02783c911da 0x1f5a0d2ce7504de 0x69449c864707c6) (w 0x696027826f0ba2 0x49452c8afb10a1 0x94402d806f1016 0x193c3d687310dfa)) (q (w 0xac41ec891f0b42 0x25447488943114a 0x9bc13482e91d1a 0x8940278e7511da) (w 0x17440d286490b22 0x23408e8afa8faf 0x7343b284c494ab 0x23b41588a551016)))) (q (q (q (w 0x9a417485370792 0x2782174c26f1cea 0xba442883630376 0x1f5c49c83e50a6e) (w 0x107c0d286491cca 0x23b474889430562 0x15d2027c04f1cea 0x169402741a58a36)) (q (w 0x39d4137826905d6 0x276a134c5ab009f 0x174454242e98b9e 0x1d9663e87ac85d7) (w 0x1f5e31c82e9117d 0x9a44358951009e 0x19046d2404f8ba2 0x276e2518bc484d3))) (q (q (w 0x29561b181b30715 0x2a162e886491ca9 0x1c9257dc2ed0625 0x47c0a94c7d825a) (w 0x3a363508c7a9ccb 0x3a3e1aa80f70635 0x258a748c1cd0715 0x94a749c1b301fe)) (q (w 0x39ec4964e9580de 0x3a5e31c8637117e 0x15c6c14e9991ae 0x28d651a8dc49b07) (w 0x4141af88cb0cf9 0xba44524e9b8a6e 0x3a763418cfa85d3 0x5725f4c47317d1))))) (q (q (q (q (w 0x73c40587e50116 0xe3274fc1a7039a 0x2b543534a45948a 0x315662a838c9d43) (w 0x2a4a5a4c3ab1691 0x1945da4a999532 0x3a9629e88509d47 0x2544739ce7311d9)) (q (w 0x14dc2664ea79696 0x383e5a58e0e899b 0x2bf6325813115f9 0x3aa6354873d0765) (w 0x129c17a812715dd 0x250c24d87e49d57 0x187a756c1cd0392 0x13c2e785d10b76))) (q (q (w 0x372757c94d123e 0x53c01f8023085a 0x1a405c80bb04a2 0x1f9426e853b057e) (w 0x119424c85690ace 0x1bf435d89cb1d5e 0x193c3d687ab0dae 0x73445289050b92)) (q (w 0x255434289431d4e 0x2d2c4a8894d1c1e 0x39c2011c91f1016 0x254448f80230b32) (w 0x2d2c73040239696 0xfe42158568807f 0x16944a6442d88da 0x10c0138e8c9cc3)))) (q (q (q (w 0x119460a83f90ace 0x3242168e610c3e 0x1d3c4e5814d029e 0x193c3d687ab0dae) (w 0x734011806f0b42 0x17242e886851286 0x253402789050b9e 0x2d2c4a8880b1d4e)) (q (w 0x8e4528e0f12aa 0x1eb4730c7310719 0x2d2c61989509ce3 0x229424d87e5057e) (w 0x3a9c756861d0b32 0x173c2e880230c42 0x3a36405894d009e 0x272c2b484f51d01))) (q (q (w 0x3a344a1864f0f56 0x18842cc84651d5a 0x173c2e880230c3a 0x202c753894d009e) (w 0x383c4aa8b4b12a2 0x25442de87d68047 0x8e011894d1696 0x2544746c34b1cd5)) (q (w 0x202c0df882f1696 0x3abe22184c49d5b 0x1eb43988ead0719 0x2d2c4a8859d0c9e) (w 0x396401188a50582 0xfe2756cb4b12a2 0x3ab47534eb180de 0x1c0c11486a09d4f)))))))) (q (q (q (q (q (q (q (w 0x23b41a2882e8453 0xe12756c1cd0382 0x40c3544eb38582 0xf245424eb581f6) (w 0x25947538a85898a 0x2d2c4a8864f0f46 0xbaa75bc35f11ae 0xd7c46b8eb70b32)) (q (w 0x3a3441742eb9d4e 0x14647404e8d837e 0x25441af8e989d03 0x17cc3814e999696) (w 0x1f5e6df87d69d6f 0x174c5768c7d12bd 0x235c4b28a8498fb 0x3a9c3eb87a31b8e))) (q (q (w 0xbac5a589511016 0xbae5a589511ce6 0x3a9c3eb89bb0f45 0x39cc74c8b4b12a2) (w 0x2d2c4a882eb1272 0x1f5e02a83e485d7 0x24e2542cbbb0acd 0x13d425c4dbf9d2e)) (q (w 0x33e64b28cf89ce7 0xe1a73ec59b1cf9 0xf343504e8d9d1a 0x31f43148b909d2f) (w 0x395c45f82ed120e 0x15144288ea706aa 0x1a244768e8d05d6 0x255401f892d1d02)))) (q (q (q (w 0x193c3d687311286 0x22fe5a589511016 0x3a043448d7311d9 0x22fc46b803f125a) (w 0x254432787ad0e42 0x250c4aa880b1696 0xfc3f8892c917f 0x250c4aa88bf1272)) (q (w 0x22fc29b82ea917f 0x202c7568a3885d7 0x202c61888ec9017 0xbac49c8e7b11ae) (w 0x193c3d6873104de 0xfc4968b4b12a2 0x254473588bf12aa 0x2d2c4a88e7d1696))) (q (q (w 0x2d2c4a886350046 0xd841ac87068047 0x202e1b9839c85d7 0x214445fc11d1701) (w 0x28e6011835506c6 0xc5c11b8eb31149 0x1cc4011811d05da 0x254432786490f5a)) (q (w 0x37443d14c7d9696 0x21445a589510c9e 0xe1a63eca3918fa 0x188424d87e50386) (w 0x1cc463e894d0d0a 0x173c2e8864f0f5a 0x20bc5a58951009e 0x1c9251cca390696))))) (q (q (q (q (w 0xdf40ef8b3b1672 0x18cc18b895f0956 0x28e449c864b024a 0x9c413785d311da) (w 0x26921bec2ed0046 0x1f946da80230116 0xe1416082c5114a 0x39e447687310e42)) (q (w 0x28e672e891e8ba7 0x2ce65a58c3512a1 0x1c842e9898d10a1 0xdf446b835f1672) (w 0xdf673c88ed12aa 0x25343428e811ccd 0x25545a5895106fa 0x24e43f88e6686fb))) (q (q (w 0x25545a5895106fa 0x174e45f802286fb 0x944087801f0d41 0xa5c1868e07049a) (w 0x1c043c585f5052a 0x1c8448285c90eae 0x1e405a401f8dfa 0x107c1378d6102a6)) (q (w 0x2d61378a790046 0x2d2c4a8863506f9 0x2d2c4a889431cd6 0x8c4838e6c86fb) (w 0x168417448bf85da 0x2ce62cc8b4b12a2 0x13c2e785d11bd9 0x13e1be85991286)))) (q (q (q (w 0x13c4a6859d05d1 0x2d2c4a88b39123e 0x2544735837d0b32 0x314c3d1404f9696) (w 0x27841aa85d285d3 0x20bc1a58e5886fb 0xba446b837d038e 0x1cc41608a5910a2)) (q (w 0x2544027864f0f5a 0x383c4aa42e99696 0xba41bec8ed067e 0x163a174c04f0a6e) (w 0x293c1e486490b4a 0x1e8c4b2804f0ba2 0x25345a589510c9e 0x1c922e7c8a505d2))) (q (q (w 0x1f9400d80a702ca 0x1a7c53c819f105e 0x1e2c0d381c7039e 0x112400f85f51c56) (w 0x19f45dc8227149e 0x43c08488510eca 0x31d470a835f01ee 0xdfc2e788d706f6)) (q (w 0x1554482827104de 0x1304211841f0ab6 0x263c4b287ad0a6e 0x193c3d589cb0f46) (w 0xba45a58951009e 0x22ca00fc37d114a 0x7c45f826f85da 0x278415d87e484e3)))))) (q (q (q (q (q (w 0x69c0ed84491c56 0x2ee405a8297149e 0x3dc42887650cfa 0x235c63a8e1506be) (w 0x17241bf8c0d04e2 0x156c2aa8023120a 0x14dc2608423083e 0x272c3d1898f12ca)) (q (w 0x2544027864f0f56 0x399a05ac01f1696 0x7c05a88ed1c16 0x2544027855b0046) (w 0x2d2c4a88e6b1696 0x2d60e38568803f 0x982138ce9f009d 0x43c35042bb8b62))) (q (q (w 0xb0413888a485d3 0x1eb43988385070e 0x25345a589510c9e 0xdf6481864e84e3) (w 0x2d2c4a8801f1b7d 0xf2460c8294883f 0x91438485970f26 0x1d94606867d044a)) (q (w 0xd7c2e485d10c8e 0x1e8c4c7801f1272 0x254432787ab0e9e 0xacc15b804f1696) (w 0xe1408f8a3b123e 0x73c39888510fca 0x1eb430081a70376 0x8c327827106fa)))) (q (q (q (w 0x7c49c835f009e 0x2d2c4a8841f11ae 0x22c732424591da 0x6ec0e788510fca) (w 0x13c011837d034e 0x254400f893906be 0x235c12288a51696 0xf1a122c8ed083e)) (q (w 0x39d41224271805e 0x107e239855e848b 0x35c2211c1e902ad 0x128c6aa45c9839e) (w 0x7c49c803f125a 0x13a2e7c2450a5e 0x173c08f82451d4a 0x7e011801f1272))) (q (q (w 0x1e8c011c9651b95 0x24b42d08a38809f 0x7c5a58951007e 0xfc737892c848b) (w 0x3a2a01fc245114a 0x7c01f891f1672 0x174081814a803f 0x91635382ea807f)) (q (w 0x173e26284490ced 0x13122e8c2ad1665 0xcfc6db45d38dd2 0x98e131822c8dd3) (w 0x1002392c60b1295 0x1d7a3f2c5af092a 0x16ec312482f80f6 0x7c5be48518bbe))))) (q (q (q (q (w 0x22fe11f8594914b 0x9ca46bc6271505 0xc5c1b683710412 0x94a476c01f062a) (w 0xbea481c01d004a 0xd9433d4905841e 0x24b61078974923f 0x16249cc5eb0b0d)) (q (w 0xcfc3fb4943814e 0x20741a288c6929b 0xae415a870292a3 0x104c378822c92ab) (w 0xa640524a398796 0x219c53388f2814b 0x32c214cc01f115e 0x8241894a3b8062))) (q (q (w 0x4240664a838416 0x22ec34288c0819b 0x2df6090875e9673 0xc2260cc5a50b01) (w 0x841274c358212 0x31f670386a90052 0xe1a658c5eb0445 0x30644604d5582fe)) (q (w 0x7c1394d739336 0xdbe00f836e84e7 0x29ea3d8c01f0f61 0x7c53a4a7b803e) (w 0x2ac600f8ab094eb 0x2aba532c01f14c9 0x7c1a04aaf803e 0x262600f89888683)))) (q (q (q (w 0x2e3a506c01f1419 0x7c5c94b8f803e 0x299e00f8a669727 0x2c625b9c01f16e5) (w 0x7c0064b19803e 0x2ece00f8bb2801b 0x5a009c01f0025 0x7c5a74017803e)) (q (w 0xb7600f82dc969f 0xf6a665c01f1995 0x7c0eb43db803e 0x2e9e00f8ba683af) (w 0xb526dac01f1b85 0x7c69942d5803e 0x36de00f8e249a67 0x31c26dfc01f1b91))) (q (q (w 0x7c7214c71803e 0x7e00f8aa89b87 0x2aa610280c90d91 0x1e826e4c1150ebd) (w 0xb043094dd1801a 0xd6e1ad87069bdb 0x8ec16985f916a1 0x381e00b875e96a3)) (q (w 0x13226fbc1f91bed 0x16f42c24e0f8792 0x4c6e84e258436 0x81c17f4dd1802e) (w 0x3dc0ab4e438416 0x396619982d49caf 0x397600680170ea9 0x2e92732c2d50739))))))) (q (q (q (q (q (q (w 0x2e961998b9305aa 0x46c058819d0345 0x67604b80368163 0x381a733c5ab0b09) (w 0x1322703c00d0026 0x1f1a735c10f079a 0x1f22736c1d303b6 0x39b6736881303ce)) (q (w 0xc5a737c21b1ccd 0x2f258bc209162e 0x62c0cb8a750596 0x2a405e4197812e) (w 0x39e61e483269ceb 0x9ca11ac1210469 0x325a166c2cd05b2 0x218c53a4e7b81fe))) (q (q (w 0xde41bb82729cfb 0x202e72c880a86ef 0x396640c834b1121 0x3a0611880af00b1) (w 0x3400b80130031 0x36fe0b28dbe9d17 0x2372746c2f50f41 0xbd44594b7d96fa)) (q (w 0x12142488e069d33 0x39760098e5c9d3f 0x22621b6c36d04e5 0x25344084ea58b6e) (w 0x110c2094ea78ff6 0x159c27b8e2b1d6a 0xe8c29b813f01d2 0x3ae619f89489d5b)))) (q (q (q (w 0x202a75dc33f1069 0x982405c68903ca 0x86c19785c305aa 0x3afe03c8cd89d7b) (w 0x2e3a6dfc1151b7d 0x3b061a1833305aa 0x18721b6c37106d9 0x3b0e460899b0b7a)) (q (w 0xeb2762c64916f5 0x4b43cd43ad875e 0x3a943ac4ec7824e 0x36fe00a8dbe9d93) (w 0x8e4765c5ab04b9 0xc9c5998e309d9b 0x153c6e84e318c92 0x8cc73e4ecf8a92))) (q (q (w 0x1a1424185749cfb 0xddc35182729da3 0x1a4434288f28d47 0x2ccc1bc81909da7) (w 0x22620c8c8990b22 0x16f44e04ed58b62 0x27ce4f98ea49383 0xfc2752c0790eb1)) (q (w 0x77c0ab4ed78852 0x217a76dc11d1db3 0x244276ec20714da 0x165276fc12d024e) (w 0x16424dbc5b5136e 0x3944074ee19666 0x7ac0ab4ee39066 0x1dfe3bf86109dcb))))) (q (q (q (q (w 0x3b9e40989d51099 0x3ba641580e5100d 0x1312775c1030d4d 0x29fc4e584c71d5a) (w 0x131c1aa89849d5b 0x2e144768b729ddb 0x397c12f48ed85da 0x3bc63408d309ddf)) (q (w 0x1312779c2171591 0x1ef43b48e799cf2 0x1a0445d85371b56 0x230c46285c11742) (w 0x36ae31b863b199a 0x3bd608a811b1221 0x1ffa77bc5f90b21 0xfd277cc4850922))) (q (q (w 0x73c42c4efb80b6 0x3bf66628ef490b3 0x2f401584910145 0x2a416582330186) (w 0x1ffa015ca670692 0x153c7684eff8a9e 0x33060b58cc09da3 0x2442780c5fb0c41)) (q (w 0x345c2634f0380f2 0xd2c4194d178a6e 0x3c1e0828d169e0b 0x2442784cd571245) (w 0x2144884f0b8096 0x2f9a786cebf02a6 0xf2c6804be780ea 0xac3f44d018896)))) (q (q (q (w 0x160a015c1df1116 0x68a787c5df0b7a 0x77c7864f11853e 0x10dc1e34f0d91fe) (w 0xc3c1128eca9e27 0xb141c4872712d2 0x3c3c4ab802b0386 0x3c3407b8ef5010a)) (q (w 0xd7c10d834b1066 0x295a015c33f11e2 0xac42a830f821a 0xae46d833f11e2) (w 0x974130829d14cd 0x86c04885c314af 0x244403c8ecc9d97 0x3dc0d38a289e1b))) (q (q (w 0x21478ac15902ba 0x23fc10d85371e1a 0x251c1a588330a02 0xd7c6eb402b8056) (w 0x23c44198ee3037e 0x414407833f0696 0xac31b8f0d901e 0x18dc31d895b11b6)) (q (w 0x4543c1402b9b56 0x21403c875e9e2f 0x205640a85829e33 0x164278dc7310f3d) (w 0x286c52b4f1d8bde 0x29cc1e34a578436 0x1942f989f49e3f 0x6fc6eb4f218cf2)))))) (q (q (q (q (q (w 0x3c8e31d88dc9baf 0xac2e0821b0cad 0x3c9631d89488057 0x366a16bc2d717cd) (w 0x39da5f3c583076e 0x147c00b4e778bae 0x18ec4624f278a1e 0x3c6c1c54f298056)) (q (w 0x230c7788f289e37 0x3c4a795c6370056 0x11347878581043a 0x170433188c11336) (w 0x76c16287d0889b 0x11841af8a790d6a 0x1a0c2ff88af08ba 0x34c441e82330bde))) (q (q (w 0x3dc0868b210662 0x22b452784c70792 0x230c2268601116a 0x36b429b84b10c6e) (w 0x26e431b88c30a6e 0x36ac31b88c30fee 0xac79588bb1e52 0x3c4e1a288ae889b)) (q (w 0x36b42634f299036 0x22ec22681050a6e 0x22b431b88c31e56 0x532015cdab0056) (w 0x1ac162844d9582 0x317662e814c9583 0x3c3a560c1c91581 0x7c77b4dab8436)))) (q (q (q (w 0x37426d6c65d04e6 0xaa795c50d0a3a 0xb34777402b8c7e 0x3b54179897708b2) (w 0x1dc2459c2371166 0x46c6e44ed580f2 0x3bbe2f785929b93 0x3c5a796c4890ffd)) (q (w 0x14e46b74f178236 0x3cbe59883a69adf 0x15a2798c2f51221 0x2f0a799c1cb08f2) (w 0x31521c9c2d50726 0x2f0e0e4806b058a 0x38c479ac3790635 0x2db446d4f37846e))) (q (q (w 0x3cee24785789e73 0xc5a79ec1b30291 0x5a40c54f3f822e 0x81c10482589e83) (w 0x26de32089b69e87 0x3bba7a2cb331131 0xb141c54eef8792 0x73c4e78f47839e)) (q (w 0x180434c4f4988f2 0x1a2429b89469e97 0x192479b4f4d91e2 0x17bc72d88da9e6f) (w 0x1ffa7a7ce2113ba 0x1ffa7a8c50d0a3a 0x14343ff4f5388a6 0x248c59e8573197e))))) (q (q (q (q (w 0x3d5e1f285969eab 0x3d664a38b3d1245 0x3d6e65f85490ffd 0x39921abc35706b5) (w 0x7741a1833306de 0x203c0ef8f5486b7 0x3d647ad4e65928e 0x203c0ef89231cca)) (q (w 0x15147244e65928e 0x9ca7aac8551c93 0xddc18d82f31dee 0x123c6384f598c92) (w 0x23844e0865b0906 0xfda638cd2f1e1e 0x73c54e4f5b88ea 0x218c0cb8f169ebb))) (q (q (w 0x1dfc7ae41978116 0x1d723bfc479058a 0x3cf23aec1150236 0x3c3c4434f3d81fe) (w 0x31844354f0f840e 0x24b6108892c98c3 0x163c11283c91595 0x1441f24acb8b22)) (q (w 0x11742308a789ebf 0x29245904f618bfa 0xa9c1558f63855a 0x1b45b14f658bfe) (w 0x3d967b08f6496c7 0x17ac5648c1d0b01 0x11744f686a302ca 0x4742d385fd08c2)))) (q (q (q (w 0xf941538b2093db 0x27b64f68f678bfe 0x33dc18883791665 0x27b608e89ed047e) (w 0x80a54fc1cb153d 0x2a7418c82038396 0xf246d14cf78396 0xe741998bb29b47)) (q (w 0x52a7b4c37303c2 0xe841d64c2b9856 0x15140d48e00875b 0x11ac06e4f6b81fe) (w 0x159c27e84f700ba 0x1b5c074814d1452 0x131c4b287790ede 0x17dc2c944f78a6e))) (q (q (w 0x3dbe22e86a29edb 0x17fa7b1c23b1ec5 0x3d8e1bb8f631ede 0x160c1a1833f1ab1) (w 0x18fc4614d598b02 0x3dc628088329edf 0x2e027b9c29d0b25 0x32c42c24f7581ee)) (q (w 0x8842c24cb18b02 0x180c33b4f77877a 0x29fc3bc87c10abe 0x8425a460392ca) (w 0x3de60298594896b 0x35727bdc5ef0c39 0x226a6aec599040e 0x265c4694f7d94d6)))))))))) (q (q (q (q (q (q (w 0x2440a888b29eff 0x3e067a1823704be 0x3e0e50d82d504bd 0x286e43880911435) (w 0x3e16460859d1121 0x3bcc16a801f04b1 0x1fca7c3c32f0436 0x17e45124a1b9436)) (q (w 0xb8c7a18a259726 0xef410e8e669e87 0x3e267328b6c9ccf 0x3e2e0ee811d1729) (w 0x310a7c6cb4b1edd 0x3b842ca4f8f8542 0x3e4607f88549dc3 0x68c0cd85491331))) (q (q (w 0x214624a88509333 0x35762ce8d5d110d 0x5c00680130eb1 0x2a0e1b98a829f27) (w 0x2e4a405c80b1079 0x18dc7c64f958bf2 0x51e0a384c69f2f 0x23ba7cbc33f1f2d)) (q (w 0x1664121859d1b3a 0x3db61ea8f6c9f33 0xb34190831f1a75 0x29c61db8a708643) (w 0x186c30e83fb1ee5 0x238c2c08a670bf2 0x177c2cc88670b42 0x3e5c31b88f09ee7)))) (q (q (q (w 0x16bc4914f979696 0xb4c4bf45ad8b5a 0x3d6409683e492ff 0x76411d8ed10b26) (w 0x311453a4f9b94ea 0x17dc6954f9d8c92 0x3e7e14e861c9a57 0xa9c7cf4fa19dee)) (q (w 0x3e8e0df882a9f3f 0x9ee741827b0b05 0x164a777c2251ddd 0xf2451f85ef044a) (w 0x25944c78a4f0cfa 0x197462282729f4b 0xd342fc8f9a9f4f 0xddc0d14f9b94ea))) (q (q (w 0x3eae08e81549f53 0x160a7d6cd531edd 0x153c2b74faf8b4a 0xddc3d84fb188fa) (w 0x17a429486729f67 0x3ede39182ea9f6b 0x2a127dccf650661 0x1740a64a858e12)) (q (w 0x3ef6397838c9f77 0x3e5c16081cd1d5a 0x2cf47674ead8a6e 0x32fe65f8f2b0ae6) (w 0x3cae31f89b91169 0x3efe0e6806f1905 0x2af27e0c6b11209 0xf1c4644abd839a))))) (q (q (q (q (w 0x2622464c5a70016 0x17f45908f6700aa 0x3cd611d8f349f87 0xddc11d8fc31885) (w 0x3ed44648e2714ea 0x3d9a464c5a70a42 0x310c18d85fd025a 0x169c320823b06f2)) (q (w 0x81c78f8cb09f87 0x6fc62a4f1f8016 0x8fc1f24c5580de 0x3f162ff85910b1e) (w 0x18427e3c2831591 0x17c459a4fc98cea 0x32c259ac4690896 0x371c3664fcb8756))) (q (q (w 0x27544f6881a9f9b 0xd7c0ed89cb115a 0x1ad43e8883d0f3a 0x17bc3bf8c95189a) (w 0x13047df87f70662 0x3e5c160885f07ce 0x23042cf84730a6e 0x29644e68cec8eff)) (q (w 0x240c37d8bac93db 0xf3455446fb803a 0x25944818a4f098e 0x1e7c3ca835f0dfa) (w 0xcc42f78c4d0d6a 0x22f43bf8ead13da 0x11cc29b8f970582 0x3f0a35ac8c10b3e)))) (q (q (q (w 0x1dfe4648a750c5e 0x224435a8cc31175 0x38a235ac6410c7e 0x3caa3cfc0ff1302) (w 0x110235acfad0d6a 0xedc294848d013a 0x21c0aa45298bd2 0x325635a8f6e9193)) (q (w 0x37b2661c6491e69 0x1cc4884ded8f32 0x2bc1568f569d5b 0xcc5eb40af8166) (w 0xa3621f828c97af 0x3c5a21fc6471821 0x16bc7b64c11823a 0x37d63428df49e2f))) (q (q (w 0x3112428c68510a1 0x16bc6954c458c92 0x1b2610286c89a57 0x388a6b9c6631ae5) (w 0x82c58b4e238746 0x33060078cc0962f 0x29ea5b1c59f16c5 0xe841d84a7b9c86)) (q (w 0x39a61d18e688763 0x39da058c00f0161 0x16e46ff4e778b96 0x3cd62d58f869bff) (w 0x2dca057c2a5015d 0x18bc46b42a59c86 0x235e2348d008c5f 0x3e62459c5b11165)))))) (q (q (q (q (q (w 0xf3451c4b739ee6 0x340611b8e7c9473 0x26b20cbc1d5032d 0x18c425c49ad9816) (w 0x2c6e3408b1a9cfb 0x2c216bc1d505ad 0x1a2476040b1883a 0x28e61d18a389d83)) (q (w 0x358a0cbc11d032d 0x1bc7024f6d8d02 0x17162e28ab69ee7 0x37fa55bcec71f65) (w 0x1cc3ac4dff8962 0x17bc64e4f8780fe 0x207419881c70a02 0x1ee27d6c5370696))) (q (q (w 0x11cc2cf82c11a36 0x38da7e1c80d0a6e 0x159a71bc46f00ce 0x1da45274fcf9366) (w 0x1ac0a74fd18f7a 0x2d344604fd38392 0x3f5e7368fb89fab 0x3dc1128f650b21)) (q (w 0x19041bf8c73147e 0x8dc32481909ecb 0x3bfe2a48efe8323 0x10242c984550bfd) (w 0xf7411c80591d02 0x22cc22c87d69d03 0x299a3ebce5b064e 0x3f6617688b39986)))) (q (q (q (w 0x28a43bc80f71bc9 0x20cc28081c713aa 0x2d2c29b8f8d0696 0x2d2c46d89471f2e) (w 0x186c1508a669bcb 0x125442885df0b76 0x1a147c68b4b1116 0x307c4544fdb9bca)) (q (w 0x3f7e32482a49fbb 0x3ebc1108edf1fb1 0x3e5c4458e4910aa 0x203c2ef88db1f1a) (w 0x28345c54fe19696 0x161c24185fb0c42 0x147428683c70ffe 0xcdc1a488a512f6))) (q (q (w 0x3f84528886914ce 0x12c43428fdb0bbe 0x2d2c46d8f8d1116 0x17c471148a59bca) (w 0xddc5b786a29717 0x3f647bb8ede8d47 0x222c72488550b52 0x203c46d8f8d1f2e)) (q (w 0x8944f84b6f9696 0x1b5458880f70e5e 0x22a47ee82c11c02 0x248c1768649199a) (w 0xb0436a8fbc93e3 0x299a6f2c8a91fba 0x27c42a288551112 0x236c1768f971116))))) (q (q (q (w 0x203c45289571f1a 0x3c12452cb4b16de 0x3e347cb88a5037e 0xa92452cb4b101e) (w 0x27c63248a5110d2 0x236c4528f9706fe 0x3e32452cb4b1f1a 0x2dbe5a588a51e1a)) (q (w 0x3e326f9cdf30be9 0x283c4ea4f0d8696 0x3e5c29b8f0d1066 0x3e22507c8a51696) (w 0xf9c50789470d0a 0x22945a58b6f027a 0x272c4ea8f04941f 0x3c1629b89dd0f82))) (w 0x22947cb8f8d128e 0xf0d9696 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,207993875794555023565875363844),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(15,102266125492391),(17,227055661408278),(21,92915712581717),(31,10330568516986596392967),(39,207264452108310),(56,178283314408939000453610389508),(82,9961593115210722435078),(87,9076761964548264812687),(88,67103020661321796974485639),(90,12986944727638283395101),(98,72845344589573134576918664),(102,15827698258648691277843),(106,1491011),(110,168797668150216573936684183442075429158916),(120,215421516141055859897210675204),(122,10330559509787811454981),(137,212945636025492529259076435972),(154,9335065933273747693721),(155,963857191877664901),(161,58492684702407144246499531251719020567),(163,28412966638541544515338248),(173,74960153085634294752362616),(184,1013428127148531847),(187,66498963579883554308505740),(200,594281344745698800822033571990),(203,5131994374424140835062396730089526),(206,7231862353554427674757),(210,77379554490085665703985309),(235,9445602249538486378641),(256,421967749017640905964235219188644524998660),(257,10330613552982870097937),(258,548888),(265,175926222774297),(266,1315079681447600132),(273,810742502202318980),(276,17613609726801645310645872814238875652),(277,1324083581899038726),(278,1324087980348203014),(282,855784545856987271),(288,819750800968704134),(290,262463238002884740209226858500),(292,905311496300576903),(305,1324087980281094150),(306,1806001728584532012),(308,2039977),(311,100617462030486),(312,954875284611965065),(313,102266259734690),(316,61147003104704681136571173945312116802),(317,1062977067489304744),(320,76171182140357687318487176),(326,130302598054029),(328,13577312602188096593959),(329,210013029539887),(330,1648379043718479921),(332,864786794288775220),(338,1107991073731813526),(349,1085464278562275464),(358,1085469776657326242),(362,869296994543542434),(363,6383334645262242160775),(366,1085473625552068770),(372,119989097627488584571437060),(373,1819512527936544812),(379,837769598330101906),(386,19647332212727234408218646),(391,47833118335007),(392,104465886920854),(396,2892057),(398,229252335624218),(400,8892154899577934495906),(403,13289054377),(405,135254024609947),(406,1135012671294636187),(408,2040046),(416,106114550349981),(424,110512261300377),(427,14905446628856175190060),(429,77380587377125211902304409),(435,210013029621791),(438,869299743725289634),(439,869299742987010207),(443,860288145685758111),(446,544992733879058464),(449,1337604827618082848),(457,636375536251859229494211821730),(463,80273342496835),(466,887298196832829572),(467,896305396087570564),(468,950348591616016516),(470,262470492295739760873408970758),(472,32039854985043498058162180),(473,1459212463857246212),(483,954875284611965060),(487,1468216364308684806),(488,1468220762757849094),(493,65894390187793823386845316),(498,963883583378350214),(521,15053020595190753755202),(523,923326993851793540),(525,932334193106534532),(527,12987016787982040137801),(528,986377388634980484),(529,106113409425558),(530,119860593524899),(534,871608923411475771952847912968),(537,127557376254148),(538,4868332964281059952614886513688712),(543,15973671113),(549,1860048774350102601),(550,19647332181193240051105800),(573,12396716470724299653136),(590,2548009),(599,981902380739747991),(602,12544200348018799616005),(614,12618009843414642122777),(616,122060220711062),(617,122060220588179),(619,117112082866309),(624,1891563526716874778),(631,77380144848956864486310063),(635,1382800027552985452269648450711185615348744213),(638,12987016787981436035104),(643,2150173130585465956269840052797468),(650,9335169515514481582200),(660,1139523419156750481),(690,106389051217826614903808017),(726,132506788495432),(738,1139547611433148617),(739,136902688039081),(740,11806353092076256960529),(743,1720563080452825167),(744,131957435981967),(745,103375185277573052230074374),(750,1441187617906565137),(758,1135039063399170220),(762,1648379043718479918),(767,131957436039342),(769,12654975399053516062812),(791,1720513058646966366),(809,140754200477897),(811,136904768397476),(816,138555311210682),(845,1751936540138848260),(846,1396146123605008409),(847,1769950938648330244),(848,1787965337157812228),(849,4503148070054836992469201363058833),(850,1878015339741216787),(851,1823994134176776196),(852,1842008532686258180),(853,945855437886111891),(854,1697892797337960480),(855,3579082729298489376800),(856,3547445),(857,227052842434582),(858,76473745379914302614069333),(859,3318031),(860,3481873),(861,3547409),(862,1751958533056086060),(863,1769972931565568044),(865,139102651064477),(866,3350805),(867,3186967),(868,16321605477540953080250372),(872,3449113),(874,3514649),(875,3547417),(878,3416349),(880,16711606441),(884,139100368142364),(885,3186983),(886,1787954343518199814),(888,3350823),(891,3449129),(892,3481897),(893,2292169806059954773563903186214917),(894,3547433),(895,14352044320389790793794),(896,14499618272979467206722),(897,1783483730447679532),(898,14794766178158820032578),(899,1819512527466643500),(900,1842030525603495980),(903,3416373),(904,3449141),(907,99136086640987943144570948),(908,139102516387987),(909,3449143),(912,3547447),(913,14942340130748496445506),(914,111230030337156604477898832),(920,3547457),(921,3252551),(923,3219781),(924,20871757886),(925,3318085),(927,1765458338164301830),(928,3318087),(929,139104932864215),(933,3449161),(934,3481929),(935,3514697),(937,80273342496875),(938,756685010740740136),(939,14610298737421724516418),(940,900800198816596040),(941,954843394345042004),(942,7084265880767993774144),(943,1134987379439861884),(945,2793793),(946,207262103035942),(948,3449175),(950,23019241566),(952,1080944183911415920),(954,12876304794493026664514),(955,963850593599782998),(959,191585055379645887875372498259297821936783783279976605),(960,554661822473859659052858064919),(961,819735405523927094),(964,436900847075967008),(966,56826768724532770936267577589451866116),(967,684627416702812184),(971,3121521),(972,3481969),(973,1008886589873487968),(975,3468379734761185419272),(976,810728206269186100),(978,3449209),(979,2629913),(983,657604719426961424),(984,104465886970006),(986,3416445),(987,3210026233041032314911),(988,34156213156235533949059120),(989,64383085325809946853523590),(997,170981440626743),(998,9335065928324670046342),(1003,8892294523811706249378),(1004,1108007568822427798),(1010,1085491218744918212),(1016,139103322169557),(1022,138554573168781),(1023,1117012568181407864),(1029,5132006761078974153860047088025630),(1034,8560244123286619062404),(1041,7268841412844082880644),(1047,76169742915970285777748092),(1051,16577372324),(1057,120960709206217),(1058,711649014467035166),(1064,1139543211977023664),(1068,12986944727637813633041),(1070,1121518367436087446),(1072,27718000734),(1074,9445602264932789985425),(1076,9150409303414520447096),(1077,16712057064),(1078,1396163717603188767),(1079,7859218305040390627481),(1081,62870599741582824055120008),(1083,118210990121107),(1085,62870599741582824055185553),(1087,16980582625),(1089,127556637876390),(1090,1153045214430617760),(1092,100617260753055),(1094,175926222782495),(1100,127556637876393),(1106,9334592981086778081300),(1113,76471310414205672957927574),(1119,1108013064971018375),(1124,905311496300576901),(1125,210560637919254),(1131,4169432582853663203336),(1136,5192923329040604166977722955145372),(1142,1107986125795115158),(1147,9298244486225074659484),(1149,12148048019),(1150,1107986125593714823),(1151,12148088979),(1153,10920940892388331790341),(1154,1387137825308483604),(1155,99517749076101),(1156,100617462030469),(1158,7859263343234412232836),(1160,1116972980930379896),(1162,990909026882601092),(1167,210013029621815),(1174,51509734935509093791522631834990166022),(1180,139101375668388),(1185,59847953106111429574983815),(1190,1139516818797789208),(1192,1139510765578272796),(1194,14610330271413866733609),(1198,1441187618577702941),(1199,1107989974220185750),(1200,423386197419876374),(1201,28412966809682178847457288),(1202,3383639),(1203,968373436022988947),(1204,3383607),(1205,18740379517029239962648584),(1206,154485544902678),(1207,3136194219649335025689),(1208,210013230915615),(1209,170427993677865),(1210,51509734935509093791482097238045409284),(1211,130857454428326),(1212,10330568524683647590420),(1213,1153060609606951132),(1214,1153060609002791125),(1215,72845455265533977341075592),(1216,154487692648470),(1217,3468379716618840883208),(1218,23019110462),(1219,74959046136860937992806449),(1220,68009604521225754697244822),(1221,1153060608667254997),(1222,1396163717401862175),(1223,3383679),(1224,7822108621017824526366),(1225,175926222970928),(1226,51682885484566),(1227,5838921759),(1228,4564012633351515192303627992744078),(1229,1067452076055724084),(1230,1067469668241768532),(1231,1157562001754161216),(1232,120960574963913),(1233,9297884160865784561694),(1234,1013397337601654920),(1235,869282149525799048),(1236,3137913),(1237,9150310206077084893214),(1238,14093816927154644459564),(1239,277332120402534598015944507438),(1240,29319919505397767626555414),(1241,23690330206),(1242,4058720597062372016160),(1243,9187442428990119526534),(1244,2040009),(1245,27716730942),(1246,51681409089568),(1247,3416405),(1248,139104395755689),(1249,609136624922052027832320966790),(1250,436899747228860448),(1251,118210990366889),(1252,1108013066112016550),(1253,3514721),(1254,2892097),(1255,1445708813008764960),(1256,29319919473864323361013792),(1257,118211594494102),(1258,12986944724889839869981),(1259,1139527817807634633),(1260,3579091732649453420576),(1261,1139534415213011140),(1262,210013029670967),(1263,106389641590200916993515552),(1264,423374103261872160),(1265,292764214429458454),(1266,57429843203460139597349006),(1267,139104932995273),(1268,117111747322013),(1269,1441187618577842208),(1270,3579060207452061827103),(1271,9445818456959310438560),(1272,9150449852305854636152),(1273,7416415369282653962372),(1274,19948973304261589440970756),(1275,3579091736498750930976),(1276,262470492037476332793191841836),(1277,17181909207),(1278,17181909175),(1279,16711868585),(1280,14765711573),(1281,188029843783767),(1282,869295344739147911),(1283,29319919527915764756774943),(1284,139102516822173),(1285,1044947826982305928),(1286,105015844151461),(1287,76473450326558324942348308),(1288,77380587593332631719485609),(1289,855784546259771542),(1290,4058707070319363227680),(1291,6641553030194527731764),(1292,7822144650911939199040),(1293,1044928033221836824),(1294,21542936680),(1295,9445872508952140120272),(1296,116010759012502),(1297,1139534415481462938),(1298,77380587593332630712877218),(1299,227055460081686),(1300,3579091739247999451158),(1301,3579091736498750619670),(1302,106113409425544),(1303,689133764974657566),(1304,118209782243481),(1305,436896997979717654),(1306,3210026236889792774169),(1307,16711737511),(1308,2150158273491089243907087965470759),(1309,98967322140813),(1310,14295908485),(1311,170428664832038),(1312,227053513662502),(1313,35737819201568),(1314,3579091739246523187232),(1315,1008928926440472731),(1316,554661822473859659052858130574),(1317,127557644656804),(1318,1108005918950777010),(1319,188022998622278),(1320,12282404997),(1321,711652310518341665),(1322,1441187618107940889),(1323,1139538261221646472),(1324,1441205211434975263),(1325,227055460081734),(1326,2892105),(1327,279805884528888644087987830792),(1328,1108013065172205703),(1329,51681207705638),(1330,1135039063063625924),(1331,139100369043618),(1332,31435539689723368883929156),(1333,1080973869852729385),(1334,12282405028),(1335,1139531116677685405),(1336,139103791849673),(1337,139103791849636),(1338,139099899183261),(1339,23690199102),(1340,549703412597448901392638066830),(1341,1107986125795090582),(1342,137453047865527),(1343,3514711),(1344,423386197419933718),(1345,1107991623487479967),(1346,479136350120297425260912114396912823926816),(1347,51681409032230),(1348,1139545960353513650),(1349,116558433525784),(1350,17181909224),(1351,194068164886560),(1352,3579091739246523301920),(1353,12987016787981905764384),(1354,1544788004811014176),(1355,279803768023161519357078847496),(1356,279803768724151286813908172808),(1357,1261090910939324424),(1358,12987016787982039646225),(1359,10330613552982870114321),(1360,117658348167263),(1361,1108005919286321330),(1362,279803768797938284000541147144),(1363,8892393620595224207441),(1364,16321605477540953281576964),(1365,99136086609449551411879944),(1366,99136086609449551411879961),(1367,106115020210338),(1368,99517480583325),(1369,72541747719780215866728457),(1370,75566055071195379098968221),(1371,67706598181458418500403296),(1372,1139547611433074881),(1373,1481701871268839432),(1374,279803768023161519357078741012),(1375,226503757791264),(1376,34154847921516098097430545),(1377,756683907134595081),(1378,1265564827779727392),(1379,29319845686869884097691656),(1380,139103791587492),(1381,9076870068525601316886),(1382,864776896871931929),(1383,7932955736241568268438),(1384,1337586683192983560),(1385,188029843808343),(1386,10330424401798990340103),(1387,8302025743298779676831),(1388,117659824472149),(1389,127557644353669),(1390,1445673074249875464),(1391,2398292919958219440136),(1392,10330505466592283009046),(1393,1855536378965319712),(1394,72845455256526777146785932),(1395,14765695109),(1396,6510092319),(1397,963862685744357416),(1398,1126035161068527763),(1399,7748434239113395355795),(1400,7859137221553789517971),(1401,8855139752659871146012),(1402,39881383643390443131807643919503704200),(1403,1445708812874547232),(1404,117661971955765),(1405,1107989974220185766),(1406,999917329071923359),(1407,227059285286982),(1408,1441187617638187025),(1409,9298023809293577765020),(1410,15570935972),(1411,14765695045),(1412,14430150852),(1413,1441187618107924505),(1414,210012559908895),(1415,9445818464106941358256),(1416,279796513545776008663348224020),(1417,89464347903039054343880729),(1418,89464679944432381115809817),(1419,9076761955201610662040),(1420,77378373754332164943773841),(1421,139104932864213),(1422,1121528813937500375),(1423,16712081633),(1424,16711729318),(1425,136904298913985),(1426,9076811512392852299974),(1427,1108009218089869510),(1428,118210789040275),(1429,900799093062967305),(1430,1135013221117575292),(1431,16712122569),(1432,1107994922022486151),(1433,131957435981998),(1434,4169432582853663203376),(1435,1441205211435089949),(1436,9482765963555997745204),(1437,815249399827603589),(1438,9445872500153832251552),(1439,8560226109437798326425),(1440,9445818456959444705440),(1441,9445746393866908729503),(1442,9445818456958974943392),(1443,135255903486023),(1444,14294949957),(1445,249),(1446,16980582641),(1447,9445602259984048185489),(1448,1085468127255584913),(1449,1153060607123661005),(1450,207264250781718),(1451,138552693194873),(1452,16913170553),(1453,135255500595335),(1454,127554355798149),(1455,636364051456536852373513052296),(1456,12101951378660031799304),(1457,12101573059248096878609),(1458,136353669947512),(1459,132505581174950),(1460,99135754491495030840434705),(1461,100617260548231),(1462,1116979577060253751),(1463,9334737114416930267156),(1464,5030552625516973389041000359534712),(1465,633901773564400727227611217961),(1466,1135012670959091868),(1467,12148162693),(1468,1108016912255041711),(1469,1107986125795221654),(1470,76167972019532010070442038),(1471,104465887019183),(1472,104465887043734),(1473,1044949476249239687),(1474,12148162733),(1475,100615380787239),(1476,8191178623676855869590),(1477,34156249905595844747378692),(1478,14295908553),(1479,77379554359460933129224351),(1480,139103322153170),(1481,139101174349986),(1482,9445602261084432236694),(1483,117112082342021),(1484,869295344537821334),(1485,7896021713497137275014),(1486,14094069163918753251368),(1487,1121500773102297238),(1488,140754200363191),(1489,136905372737737),(1490,77380587377132908953485472),(1491,9335065917328345809041),(1492,120960574963781),(1493,106389641527147772022104089),(1494,99136086640987943144554504),(1495,27808430103891370167140360),(1496,3579051193653321211912),(1497,869296994543485073),(1498,14647012062339038109700),(1499,954849988058800183),(1500,210013231210558),(1501,123314603042287727034376258),(1502,1720437185498824753),(1503,10330320812410021150725),(1504,1441214007527940128),(1505,4169292959166962499601),(1506,1139534415078768836),(1507,968371787091099795),(1508,9150454357554480742416),(1509,436899197338763296),(1510,1396149973036507155),(1511,968380035039142047),(1512,139104932921537),(1513,1585320401255530525),(1514,62871780364728738858016908),(1515,108313439338637),(1516,10330424396851120906248),(1517,9150589481488032718968),(1518,14942159953224739758086),(1519,981897982156210240),(1520,210014304976975),(1521,1396146123806261255),(1522,25635987503),(1523,9298240004617022251172),(1524,12987016787981905879113),(1525,46528578005512307081399403127746134020),(1526,1396149973036556313),(1527,170427993546777),(1528,968387732626989206),(1529,2271892346101135253292025345753104),(1530,594245072100710509292062048272),(1531,122060220833993),(1532,7379562373944026071057),(1533,139104261415079),(1534,9298127387684947132540),(1535,106115019800604),(1536,18858582120),(1537,14161453220),(1538,980480551227314684194674253890),(1539,9482446177196128600118),(1540,1157493281471881280),(1541,25636462686),(1542,210013029670971),(1543,4464580457792821968904),(1544,716156463525953590),(1545,120960709206212),(1546,99135754491495030974652441),(1547,1720568578212225056),(1548,16175169732),(1549,207993875794555024665588318212),(1550,108312969494662),(1551,10330505466592283009044),(1552,1585320401322639391),(1553,120960709206085),(1554,141304224612516),(1555,968378385771700374),(1556,4464580457792821968916),(1557,257506036793989630105254789128),(1558,257506036793989633953746812936),(1559,544997683828957251),(1560,106115020210300),(1561,544992733878943776),(1562,1396163717401862163),(1563,9298167939327208341660),(1564,72845418376549429549342860),(1565,8154420226473410658320),(1566,72845455265533976401526924),(1567,29319919527889374464360456),(1568,14905446628855839596585),(1569,130857454461103),(1570,132506721902767),(1571,981902380337037398),(1572,257520848090832965900827885576),(1573,334868258751133448624054164057341902921736),(1574,111225344864159682557190192),(1575,139103322153093),(1576,154485746286624),(1577,227055459901495),(1578,22065294500891888728612884),(1579,227053312335894),(1580,292768064330924054),(1581,3579060199205053530137),(1582,257515709381282286892631638024),(1583,9335183041156771053688),(1584,210023432912990),(1585,9150670559476404813944),(1586,20871848040),(1587,154485074944022),(1588,170980568129567),(1589,5111763974927156791759565879345288),(1590,2398355975300804935697),(1591,12101951378659562012680),(1592,5192923329040788688461655579107484),(1593,170428664832022),(1594,227053513662486),(1595,154485746229270),(1596,14942340134597927993410),(1597,14610298741271156064322),(1598,556753465871342752221904209435695251767302),(1599,12987070831177568362525),(1600,9076798001593969074199),(1601,29319919473846178935898120),(1602,1108003719927218311),(1603,77379074744117759553290256),(1604,1080983771162443888),(1605,108312164221061),(1606,118211795820677),(1607,9076766473647598149791),(1608,9076843028242515689606),(1609,1044949476249747589),(1610,9334863241596990316629),(1611,10330415389101976133654),(1612,138555311235258),(1613,999917325649100932),(1614,495449291633688608),(1615,62870636662092569238446220),(1616,72845455265533977341075596),(1617,905316444572688534),(1618,139104932995255),(1619,53198639737299335484866695),(1620,11474343210751126437896),(1621,139104933036225),(1622,131957436063918),(1623,10330505461644010897415),(1624,9335097444174803566724),(1625,8560081976655523119113),(1626,7674638256168252850309),(1627,35737819283478),(1628,3088737),(1629,515044718053547161499015979150),(1630,9445746397715132653728),(1631,633901772974145481704836685876),(1632,68010157747890537482051728),(1633,824256600089026710),(1634,110511657263237),(1635,139104932864183),(1636,139103322153156),(1637,9335137974922383736992),(1638,12282405033),(1639,1697910392141512736),(1640,87971199066245),(1641,57430433512784046031290513),(1642,1585389670891225168),(1643,63778253305456582278062212),(1644,720663361822457991),(1645,87421443252359),(1646,1540282755446136863),(1647,10738671751),(1648,141300197433479),(1649,120960977641668),(1650,98967321780264),(1651,132506721886381),(1652,8855193826645483528232),(1653,968391031162069127),(1654,12986944724889504325663),(1655,720660063086321797),(1656,52896666541324006669254792),(1657,3210026233041032306717),(1658,14765695177),(1659,34155733495824480477544465),(1660,1860038328989442073),(1661,2097401),(1662,56826646987983072070380302455355416580),(1663,99136086640974748669124625),(1664,1139503625665749046),(1665,4612122917624860639254),(1666,9445818456959444656288),(1667,105181121517887267174752284),(1668,1540278906014588953),(1669,92919471218821),(1670,10330613566177009647636),(1671,11806208971389683367967),(1672,77380144848956864553558185),(1673,12544222866020157857817),(1674,14765695123),(1675,436896996973273110),(1676,10330505461644010897425),(1677,2039919),(1678,66525352976425),(1679,7859249834636969386117),(1680,9445818456959444811977),(1681,120960574890117),(1682,981901280825409620),(1683,1139528917520589001),(1684,9445746397715132317841),(1685,135256105148617),(1686,1441205211435032605),(1687,1139548160853287132),(1688,17181909161),(1689,77380587593334828125405341),(1690,1044949476652425412),(1691,13909313446075121041416),(1692,1108003719927685270),(1693,104465887019174),(1694,139104932921569),(1695,1153060608667254995),(1696,8781695127462417318022),(1697,118211594469526),(1698,123708011389078),(1699,262470492037476332793527459884),(1700,106113543643286),(1701,110512261243030),(1702,1067474072261771429),(1703,74357498163937627029700742),(1704,1697904892972556313),(1705,1139547611097104552),(1706,11806335077677747380245),(1707,9150490359409638965264),(1708,1139540463667650728),(1709,29319919527907518419558425),(1710,1139500324043431977),(1711,905310946544763025),(1712,761195758468907153),(1713,17181909193),(1714,11843246591219194896409),(1715,14295908557),(1716,8892393620597372223663),(1717,108312634007685),(1718,292768064330792982),(1719,12986944727638753157151),(1720,11806208975237504303121),(1721,1139518469944770612),(1722,123709353992388),(1723,1108007568553951367),(1724,1121518367436087431),(1725,10921089541962360733732),(1726,14295834771),(1727,9076798001593969795207),(1728,8560244125485843644548),(1729,1108003719927357575),(1730,129757943079113),(1731,1720428389808480311),(1732,14430150857),(1733,1062977067489231013),(1734,238048629940246),(1735,118211795820694),(1736,129757942808744),(1737,87971199107081),(1738,12986944727638753157145),(1739,12986944728738600050713),(1740,111225344864159680946511889),(1741,138554573168844),(1742,1139543212446613672),(1743,1108007568822427783),(1744,135255903748135),(1745,16710688807),(1746,16712122537),(1747,2695489),(1748,111225344864159681416273961),(1749,139104395632809),(1750,626473529050466816409858285730),(1751,16711868617),(1752,995412079304810661),(1753,210014103412791),(1754,9334912789443322855583),(1755,1013429776952729733),(1756,711647912471830561),(1757,206716307120201),(1758,981897982155882520),(1759,67103500276667713489936531),(1760,959366236768223379),(1761,8781695123063431332009),(1762,1396163717401862169),(1763,1860034479021023257),(1764,9297875169613139968124),(1765,188022998622230),(1766,235851553103894),(1767,423386197889835039),(1768,981897982156111924),(1769,176477455261727),(1770,871613154688737920649167183904),(1771,2398355968703735185428),(1772,391848905870147615),(1773,2039991),(1774,128107400544421),(1775,1153058409442615477),(1776,1585381974309847072),(1777,188026622558295),(1778,5030453565830758034309327098159124),(1779,12618428730962988507223),(1780,47833118138393),(1781,188031454339094),(1782,128452537784660947901095977),(1783,127555631202479),(1784,139103791653037),(1785,1472738658251030574),(1786,9335137996365679403184),(1787,9445818456959444590737),(1788,12101681162682389569604),(1789,210014103674967),(1790,9445746396615218036881),(1791,1139547611097268309),(1792,3468379716618840883220),(1793,207264250781766),(1794,10330568524683177787400),(1795,1135026966690889852),(1796,123708011389064),(1797,8265100717857529208985),(1798,136349106544656),(1799,188029843726358),(1800,711654512695975969),(1801,188022327074841),(1802,188022327271455),(1803,1080973868241920017),(1804,138553498476640),(1805,136354475253856),(1806,122060220211335),(1807,123709756727497),(1808,210014103625815),(1809,2878016373705731522564),(1810,132504305967273),(1811,1153060609606779053),(1812,10330568530181138620424),(1813,1585320401457225760),(1814,20605184100368234344513846969725632540),(1815,8560253137630484152392),(1816,131953677680809),(1817,9298059812248247607377),(1818,1008926177124515936),(1819,153825243944825769812522872142641324171270),(1820,122113314174702019078856736),(1821,8154384229017440518280),(1822,1044931881915957381),(1823,1153060608667254963),(1824,9445746396615688069273),(1825,1482915),(1826,1540282755446333513),(1827,3468379716619243560980),(1828,391848903789715476),(1829,105565197295772),(1830,1108013066111729799),(1831,127557778612359),(1832,119687567288493311217205314),(1833,135255902707751),(1834,1108016363505901737),(1835,10738671639),(1836,1139503068191457308),(1837,15973408937),(1838,981897982156013608),(1839,963883583378350217),(1840,238048629882912),(1841,135255904026759),(1842,633901773822506524921481986072),(1843,13490266245),(1844,32039854985043498058178566),(1845,1540278906215915527),(1846,725163654659670032),(1847,13154820265),(1848,207262304305184),(1849,14295908445),(1850,53199193144132843315757192),(1851,309519165997544756919495245870),(1852,1540331689216819287),(1853,10330568523584068886553),(1854,14765695155),(1855,130857454321735),(1856,594281343970872493833219801223),(1857,1062977067489263784),(1858,1540282755446136851),(1859,89464347903039054343880721),(1860,118210453299353),(1861,981897982155915292),(1862,6752319077325906935860),(1863,9076622340864583655447),(1864,11806353092076257017881),(1865,28412966809700321191993352),(1866,89464347903039054343864345),(1867,119989097659022580941733892),(1868,100616656568467),(1869,4058720593213074628633),(1870,16980582593),(1871,9298172442926566744188),(1872,8215069155850231684807248299835396),(1873,119988581118654520838250505),(1874,60452526669359389095264328),(1875,684615317376630808),(1876,25390246427791075900964868),(1877,959367336615452819),(1878,74959046177398833338679416),(1879,1540282755446349903),(1880,99135754491495030840434713),(1881,1441214007528112169),(1882,15089828501747556081668),(1883,14610330274165867102252),(1884,1008912431550791776),(1885,869294244354818076),(1886,7416460411876467294344),(1887,761196308627398791),(1888,9335065917327406284959),(1889,633897237842002364171157372980),(1890,100617462079638),(1891,8264965591174996852832),(1892,59848580340443732211957832),(1893,9334957824339279626393),(1894,92919739515015),(1895,8302039248048468779060),(1896,76473450434699699634307231),(1897,1157557610485874752),(1898,72541784865505680842326128),(1899,99135754550044025355288644),(1900,123705729687702),(1901,123707340349593),(1902,12282257460),(1903,9150409306713055330424),(1904,1108017465299157158),(1905,9150287705672744869909),(1906,123705595469974),(1907,871577493332679869431315701790),(1908,8264843990133075779605),(1909,122406949266701350246432772),(1910,105009669398550),(1911,127550798487591),(1912,139104932864169),(1913,139103791587497),(1914,9150301217023463555192),(1915,1108018015054979238),(1916,9150598490336890331256),(1917,12101681162681919782980),(1918,74960817127888001894113400),(1919,9150598493085333971064),(1920,77380144848943670346776751),(1921,74959636504734939191738488),(1922,5132063702691679158911663304351799),(1923,436896996973273113),(1924,9150202119684417191952),(1925,9150337241971252297848),(1926,9335061373590100942868),(1927,139099563647088),(1928,67101913924231918769062030),(1929,1139509672307851316),(1930,5645316229437068116055),(1931,132505044328614),(1932,9297920205609078169724),(1933,1661864000788758560),(1934,135255500832879),(1935,76473118334748580778410147),(1936,519970233481413762000324896781683858153478),(1937,138550679609398),(1938,138553498271829),(1939,1013431426018943123),(1940,1139509666066628636),(1941,136901277950024),(1942,74961702832839809687953528),(1943,74356280534697629862477956),(1944,9150409317707030757496),(1945,12987016787981905371153),(1946,1139516820744904866),(1947,8855261411980271149206),(1948,1116992773750194263),(1949,9445818456959310471328),(1950,10330568530181138620436),(1951,9076622340864584392851),(1952,8117553768722198667404),(1953,9445872508951737147561),(1954,8855513643247157493929),(1955,11806425167262682431505),(1956,4169401061503622692881),(1957,1157561458710020209),(1958,77682819079699906169593920),(1959,945861149650386617584029720641),(1960,9335169517714511872120),(1961,9150661540731674001528),(1962,74959230527714089452642324),(1963,74357719520362363369078918),(1964,596757223385373982377452494998),(1965,99135754568056224639754248),(1966,12987016787982039916561),(1967,963883583378350223),(1968,72240955538811803695046806),(1969,2776769488004536845765352958543815024030490774),(1970,421991512071685276963499887030922564345911),(1971,75264487784644019222020230),(1972,77380587377132908483698833),(1973,391830211957825556),(1974,139104932864201),(1975,136351522422869),(1976,9150287688079015387221),(1977,84628017435285879810891796),(1978,104465887043607),(1979,127556839186565),(1980,1108013064970756231),(1981,9445818463007429492847),(1982,8855337967673156640840),(1983,1008906378532282399),(1984,596757224529121660041373687961),(1985,8560158547195238596744),(1986,8855247895680609230900),(1987,7379386760500889067592),(1989,9445602261084432228505),(1990,12080578645),(1991,127555631194287),(1992,9150296695277598482455),(1993,981897982156275784),(1994,1139543212916482210),(1995,16979238976),(1996,76471642451064060195110953),(1997,344405803023438913179288475476801237541021),(1998,9335137996362860478621),(1999,9445818463007429484711),(2000,77380329338918900200177839),(2001,8264843959344669401113),(2002,8377402759253773450245642115334199),(2003,626473529050466816410596507810),(2004,549700692145365843807275499662),(2005,824246703410585736),(2006,5132066178876239687352862961573942),(2007,16175169700),(2008,9445746396615621025951),(2009,824253300681728150),(2010,1153060609606656157),(2011,262470492037476332793661743148),(2012,5050914270235864887768793373466774),(2013,10330361346455935041543),(2015,240188780329932567419241570324),(2016,1950087778729795604),(2017,41377089523473474548976267754903773208),(2018,609139043437837106785461657774),(2019,16980443309),(2020,111225344837133135849709616),(2021,9335097435377904943173),(2022,1265559328208117785),(2023,495449291633590304),(2024,210562986991686),(2025,10330505479785952739345),(2026,1139547607002906676),(2027,2776769485512031475102934740477417741325926416),(2030,693321381599275541808357253140),(2031,105565398671510)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2600730,get4 s2600730 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2600730 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xedc28e84890881 0x244466080170bd2 0x23241ea83dd013e 0x17bc2d485931be2) (w 0x263c1838679044a 0x70c1c5872712d2 0xb041af8d5f0fd2 0x222c76588a912ae)) (q (w 0x3bf41a5883303be 0x265c42a8f0d03be 0x22947c68b6f141e 0x9c204fcb4b1f2e) (w 0x9c67378a5714e6 0x123c30d85f914cd 0x3ebc2c08221078e 0x23262ef86850b4a))) (q (q (w 0x3e3444584b112ae 0x283e7868b4b013e 0x1f0c539c7310709 0xb04452835f13ba) (w 0xfd25b7ca0f1f2e 0x38de2cf83f11c6e 0xeb471b8a730ea1 0xb04084810f0986)) (q (w 0x2cd45b7853f18b2 0x243c4a7859f0582 0x22947cb8a0f06be 0x22965a5809f1246) (w 0x9c610d859904e1 0x12c445288a90056 0x27e5a5809f1f1a 0x9c2452c1bf0291)))) (q (q (q (w 0x13dc40c427187ce 0x3944188821105a 0x28a227bc34b0cc6 0x13dc3f685370a02) (w 0x7343f644f78696 0x3ba427b8821838e 0x17141a584f781ee 0x27c76e864511da)) (q (w 0xf9c79582f91f2e 0x20740788d168b8b 0x3c607280e901aa 0x2854507c1a71f71) (w 0xb041bf84c11a36 0x3dc1af8537101a 0x1fe44cb87ef1a2e 0xbe41a580f096df))) (q (q (w 0x279c5b740f19f2e 0x279e7cb80f10fea 0x113603481c90899 0x279c5b7c34b1dd1) (w 0x27c1f38f2b0b8a 0xd2c27b82a48b8b 0xdfc32289fd0cfe 0x2d347e144f79f2e)) (q (w 0x20043fa87f906be 0x2dbc27b8f9701e2 0x3c604f85c50d6a 0x33b441284731061) (w 0x25943bc89d51dce 0x13045508ca5098e 0xa9408e80f70696 0x13de3228f9706fe))))) (q (q (q (q (w 0x48427b8a510f35 0x1ad41bf82a5022e 0x3c432289b91f2e 0x17167d68f9689ef) (w 0x17244ea8fd71dcd 0x1f0c3e087311396 0xd2c19885ef0cfa 0xd7c4ca899701ee)) (q (w 0x14dc1bf84c10b8a 0x76c3e745c59f2e 0x20ec07b8f491f72 0x224c4cb8d1706be) (w 0x14dc6ff85c5114e 0x17167cb837f0982 0xaac0ed87810991 0x1f841e48b33055a))) (q (q (w 0x8940368b210b22 0x3094106824d04a6 0x130432085a719f6 0x259437b89450b3e) (w 0x21341c287270e56 0x37fc4a282c1132e 0x246c45088d306be 0x3e5c35a84f70b8a)) (q (w 0xe1a078c0f11372 0xd2c46144f7839a 0x27c4078ee301d6 0xd9c62083888b8b) (w 0x10c36486a706c6 0x27145148731131e 0x71c28087850ef2 0x20cc07780df13aa)))) (q (q (q (w 0x253c04f83010696 0x4f47cb8537121e 0x3bc78288da81df 0x251c7cb85c5192a) (w 0x3d1a077c0f11152 0x3c60e7847915ee 0x3ba1b3c3ad1c6d 0x3c4453c438990fe)) (q (w 0x3d4477f8b40875b 0x123c77f46b58a3a 0x77c35a85790ae6 0x17161c485c48d6b) (w 0x17141c486b501dd 0x4745c28fb28d6b 0x1e0644586c985da 0x19ec29f84c306cd))) (q (q (w 0x263c3a58e6b0612 0x1c9c395896912ca 0x1e0446d835f070a 0xd2c41980df06cf) (w 0xb042cf8c95166a 0x39947cb86b512ae 0x253c077855b013e 0x4f41c488a9121e)) (q (w 0x3b1453344c38b8a 0x236c52888690d6b 0x21542e2888b132e 0x130e64a83890986) (w 0x32523c0c7990e39 0x2cc12049958696 0x3d841ea84630b26 0x2444660801708fa)))))) (q (q (q (q (q (w 0x3bd477f8d5f0492 0x77c2d48f7714e2 0x2cd41b342499db6 0x253c12489230b3e) (w 0x1a2447882c1121e 0x130c34289571152 0x37c2e28c9501de 0x27c1c489951066)) (q (w 0x265c4f888da81bf 0x1a242e280df10aa 0x32541c480ef0986 0x3dbc077c26901bf) (w 0xd9e2fe83e48493 0x248a1c4c34b0491 0xe2477182711d96 0x27c258802b0492))) (q (q (w 0xae077888b01be 0x27e450859d1289 0x37e5358ce91ef9 0x19f2077cd5d10b5) (w 0x14dc52787651dde 0x9263d1898f12ca 0x9c61fd842f078d 0xe26451859d1295)) (q (w 0x10be28685490ae5 0x922015c6370055 0x362c7d744c386be 0x26561ee83a68b8b) (w 0x259452783c90b29 0x27cc3eb49d58c92 0x177c69949e79046 0x1a143008f0f13e7)))) (q (q (q (w 0x2cd61558e3095ef 0x2d0640680911241 0x14dc1f683ef13ed 0x25943c28dd487df) (w 0xfbc0a786cd0dae 0x194449149f78a6e 0x20ac5a88a7496df 0x38025a8c84d0fc2)) (q (w 0x129c5774c2581f6 0x174e3a085d295df 0x174e2e98103098d 0x28543938b8b14b5) (w 0x1d0629b81cd1d22 0x159c2358e230989 0x24c47b6892894b7 0x316634086509717))) (q (q (w 0x2dba64ac957128a 0x2152652c91b0d02 0x31644504cc18366 0x1bc48b4ce99152) (w 0x16043368cf49a67 0x362e1dc86511abb 0x19dc1758fc10f85 0x14dc6128a150d4e)) (q (w 0x18c02e82c1039a 0x24147108a84984b 0x1b5c387898f0f0a 0xd641b086cf0d9a) (w 0x14dc6128a15029e 0x24ac49782c1150b 0xac5a68d8b11f2 0x17bc0e685a70c82))))) (q (q (q (q (w 0x119c7db4c258662 0x38847df867d1c56 0x1e14366898f0a6e 0x734037814f0dae) (w 0x1b3c38789051bab 0x242c4a5806f029e 0xcc42f781cd1242 0x2af46d18b109bff)) (q (w 0x2a1271bc2c1039a 0x2474542c2c1039a 0x2d346ff8e3711ea 0x309619885ef184a) (w 0x169c3208d8b1715 0x16141e48c6e9bff 0x894106874d1642 0x53c5888c2d0da6))) (q (q (w 0x31be2cf806f0b4e 0x1a04424877f104d 0x169c46789291e3e 0x16445648f628eff) (w 0x94c07b8225041a 0x1b3c37a814b162a 0x167c03785a70c82 0x2b2456d8ab68deb)) (q (w 0x1bd438782fb041a 0x234c43e884d1056 0x6fc3bf81a70b4e 0xac1608c6f0366) (w 0x2d3464a8c590982 0xac6128dff194a 0x1ffa37ac5a70c82 0xf5432e8a7d094a)))) (q (q (q (w 0x222c621858f04e6 0x292c1438a710c92 0x29f62d483b90b02 0x255c53e85ef1509) (w 0x16a41dc85810bbe 0xac498890f129e 0x37545538fbe950b 0x16942ef827b0a6e)) (q (w 0x28e2553c90f129e 0x10b47df829109ba 0x2af42398b111756 0x2a9c4ab82c10b3e) (w 0x1d343cc8785120a 0x1b3c36986d70e1e 0x2a14491806f029e 0xa4646d894f039a))) (q (q (w 0x367226ec3b91991 0x18c444449058b4a 0x3b7c1e284bd14ea 0x15c251cc88b1f66) (w 0xd3451c4a85890a 0x6cc0df88551066 0x248c48289571bca 0xa444a3851909ba)) (q (w 0x1bd446d802b1262 0x13045758fce8523 0x148c72e46f5839a 0x11cc37a4aa78a22) (w 0x226c5a685ef114e 0x169c6748d8b10d6 0xa44454889d0c82 0x38dc46042918056))))))) (q (q (q (q (q (q (w 0x316445a8b4d1176 0x224432085a71b16 0xac14888c3116e 0x201c29b8c608523) (w 0x1bd632085a718b2 0x18443ca8ab7931e 0xb042cf84730bde 0x2d34403880d0662)) (q (w 0x169c6c58c591002 0x203c3fa88030c82 0x2392148c02b0522 0x129425c4abd97a2) (w 0x114c2468bdf1623 0x19042d986510d06 0x198c4cf8a8c97a3 0x22dc58d88ba933f))) (q (q (w 0x318618c8148984b 0x31be29c80ff0ace 0x1ac6cecf690f9d 0x216c6378c831076) (w 0x20ea637c4c115d6 0x31bc0da81cb1b3a 0x16cc450889b08e6 0x2d345468b1b114e)) (q (w 0x227444988950d06 0x2f52546c02b10b6 0x26c7e28cad04f6 0x3d9a5eac2670bd6) (w 0x3d8c0968a750bfa 0x6d4566884117aa 0x33dc64187d5034e 0x231c03784730a6e)))) (q (q (q (w 0x130447188ef10ce 0x2af46c58c59151a 0x169c4cf83310c82 0x169c5a68ab90056) (w 0x1fea4cfc6410522 0x19044cf8a8d9956 0x17e4311499f8522 0x25f41df8c629573)) (q (w 0x177c2c0827b0c3a 0xac49889570b4a 0x10142e880be957b 0xc44d9856708ca) (w 0x292c65885ef005a 0xc62d483b914fa 0x174603784731905 0x4dc4d9c36d0f61))) (q (q (w 0x32c42c0828703c2 0x16a41dc8a4b0062 0x33dc3f485d11246 0xac498888b0982) (w 0x180429b880f1152 0xd144194a7d957a 0x29f45eac1c1157b 0x4dc3d84a7d901e)) (q (w 0xe546588581050e 0x16a41dc8a4b03c2 0x13042e889230062 0x33dc3f4802b1262) (w 0x1a1c4ab88a91e9a 0xa4447888db14fa 0x203c5ea899f101e 0xc64cf829111e2))))) (q (q (q (q (w 0x3fc3f489ab1bf9 0x53c0a4892300d2 0x4de4a388a91fba 0x215459e8eff0ae5) (w 0x23c44a386891356 0x24c428c8136850f 0x23c44a386890056 0x8342ea8586826f)) (q (w 0x30b430983958756 0x1bc161847716c6 0x2e9c4a345d18b3e 0x1fa453ec88b11e2) (w 0x1b4c3cc874d0ba2 0x255c09b84dd1246 0xac49888a9120a 0x125c3f44137928e))) (q (q (w 0x146414385790362 0x69c47889470d12 0x1fa40de8abc8363 0x2af253ec8f114fa) (w 0x29f446d4c2d8352 0x203c46d8031026e 0x18ba018c291133e 0x30040a741378a6e)) (q (w 0x18be03785a10523 0x22d24cfc6391159 0x18e46b988b70772 0x3006317802b14fb) (w 0x296a631c639115d 0x18c07d8a5b8a6e 0x272c01f814f0292 0x1e8c3d586d712ca)))) (q (q (q (w 0x30042ce864f0f5a 0x293a01fc0310c5e 0xfc6724c0187d6 0xde46f3403f8062) (w 0x1e8c4b28a750476 0x3e644208acd0c9e 0x31be0da81cd10ce 0x4440b85270eb5)) (q (w 0x20c2658c0150016 0x18e440d4cf7868a 0x31be0e08c6f068a 0x22546cec3451031) (w 0x25440e081cd18de 0xc401f81cd0382 0x193c2ce8a7c807f 0x375631c88b698df))) (q (q (w 0x82418b4de58056 0x16846374e378416 0x18e44604c6f8c9e 0x2c1e5838bac9ccb) (w 0x1fda735c23b04e5 0xc401f8ec58c72 0x3b7631c8030807f 0x32fc1c582c11671)) (q (w 0x1f4435381e305d6 0x1b5c0a7806900c6 0x1eb445a82750e62 0x20f4637862f1f66) (w 0x22f445888af1176 0x40c71b8edd1122 0xac07b80ff01f6 0x3b9e3248031007e)))))) (q (q (q (q (q (w 0x267a637cc6f19c9 0x1eb436b81491dce 0x3b9e015803118de 0x6fc7d9834d1035) (w 0x38dc76e88af107a 0x192477380f701fe 0x192471b8fb29dd3 0x125c6f585709c6f)) (q (w 0x22ec45a87d10a32 0x1bc0348edd116e 0x1b5c01f8ee90296 0x31bc3d189650f5a) (w 0x3b9c0d3802b0062 0xc44cf803119ca 0x153c05581a29bd7 0x143428e8d249dbb))) (q (q (w 0x3b9e2d48a4a8a3b 0x2ac0d184510185 0x17a41df85869dd3 0x3bf61068ee69ddf) (w 0xfc782c6391175 0x32fc057403f8062 0xd145c98cc31332 0x3dc07f883d06e6)) (q (w 0x217c34486490982 0x22d46fe87d09333 0x26640a5806f00d2 0x339434485190c72) (w 0xac63787ad0dae 0x20ec03487c89e1b 0x7e40a7814901fe 0xfc78681a703ca)))) (q (q (q (w 0x31bc3d686d71bca 0x267c6f5802b0062 0xc60188ec50062 0x17bc01fc76d0989) (w 0x14dc1938e5b0792 0x144429187fe8edb 0x37ae3b680309bcb 0xc46f586e1128d)) (q (w 0x3c3601186cc9bd7 0xc46f5826911b5 0x3d6424a8a109bd7 0x275c3ff4f11846e) (w 0xd3a78fc62d0cb6 0xbcc44c89d71312 0xa2c1bb831b0c62 0x19247d88f1f0ce6))) (q (q (w 0x1464778888b046e 0x37d42418c5e93af 0xa2c16c8a110ce6 0x3bc444582371eb2) (w 0x3bbc77f819085b3 0x3dc49882fb041a 0xac77880ff10aa 0x19415e824498bf)) (q (w 0x1ca40a7838d070e 0x91638a870f0daa 0x317a777c1e30321 0x3ec487894f048a) (w 0x2f0c3f481e30206 0x3bc407f885512ae 0x2741658c9e848b 0x317e0df883314ea))))) (q (q (q (q (w 0x3bbc77f8491048a 0x255c5e187e903c6 0x222c4eb892305b2 0x230c47889310a32) (w 0x3bc407f885501ee 0x348264fc5ab0056 0x31c20cac9ef032a 0x130416c81951f36)) (q (w 0x3bc449885191116 0x399c76f42d98056 0x38024ebcef113ae 0x14bc77f849118be) (w 0x2f0c3f481e31dde 0x317e77889571116 0x270e11b86491385 0x248c62f8eef825a))) (q (q (w 0x23c426082d913ae 0x327c0158ef11262 0x23c472488550b56 0x39f479b42d99de2) (w 0xf5479649d78a32 0x12e4203840b094a 0x275c76f83bb0112 0xac77889310a32)) (q (w 0x275e00389c28113 0x3b742b588731f89 0xb5c03a83770d46 0x192457889d71222) (w 0xb5e0f186851116 0xb5c41981bf0489 0x130407b8bc30fd2 0x22449189571262)))) (q (q (q (w 0xac77888c30d0a 0x38042978190848b 0x130416b8833037e 0x2f0c3f481e31262) (w 0x3bc4491868512ae 0x2241228eef0056 0x38c2044c6850982 0x22447842459c96)) (q (w 0xb647aa85ab1de2 0x236a044cef111e2 0xc46f580891de2 0xb5e3418d308113) (w 0x12ec0178c1d04ad 0x3b7c31882f305aa 0xdcc5cc8313024e 0x222c11b8649140a))) (q (q (w 0x23c03a89c285b3 0xd1419981fd1f06 0xb644458237174a 0x130401582d71262) (w 0x11cc23c8f0893af 0xe4c4ab8a3304be 0x192412189d70d0e 0xb5c4a3888b046e)) (q (w 0x215407f81b50b56 0xb5c498894705b2 0x12479842d98056 0x3e0c50983131c7a) (w 0xccc5c9838f072e 0x1a245d282370c92 0x51a024c2d71116 0x1242db892300d6)))))))) (q (q (q (q (q (q (q (w 0x1fa407f85450352 0x3b045d3883310aa 0xb5c44582d9068a 0x12416b88da8093) (w 0x3a2a024c0310112 0x1de2044c5110a46 0x3a3c1c3414793aa 0x32ca16cc1bf114a)) (q (w 0xe4e1c6814f0562 0x25ea4ebc87d16a1 0x13d42328a111f4e 0x14dc0a38d950ace) (w 0x18e442f88bb039a 0x281663182370c92 0x193c30489d5157d 0x18260a385370ace))) (q (q (w 0x174c55fc2bd05d5 0x1cc44b2838d070e 0x11cc30487ad0f46 0x73429b81470ace) (w 0x22f445d88c1028f 0x318c50282370c72 0x193c4fb8a7c8c13 0x27543d14a058056)) (q (w 0x18e445d81cd140a 0x2b6a502c2370c02 0x49c3d08b51843a 0x281434c4b99825a) (w 0xc402486090c9a 0x209a304c04918c6 0x1642290c5190a42 0xe9c44c4a059e8a)))) (q (q (q (w 0x19241358a04974f 0x2cd472d426b846e 0x3f4c24d87d0940b 0x3c447ac88b51422) (w 0x2846342885f046e 0x6544528f9b1035 0x217c3428a1101ee 0x10e425e41958a32)) (q (w 0x18c471f88991312 0xd3453a83771986 0xa0c13949898a32 0x6fc16c839305e6) (w 0x19244c4881b1c96 0x64216cc85f046e 0x78c43982d90ad6 0x3f4c3d687d10e62))) (q (q (w 0x268445a8e5f1b76 0x23047188f370c62 0x116428c81951732 0x22d20cace5b064e) (w 0x23043188dbb1342 0x132407b8f591e6e 0x1b3436a89650f56 0xc9c77983c9032a)) (q (w 0x146442f82370982 0x6560158639116e 0x1b344b28e0f064d 0x65441e80ff1e7a) (w 0x126c55c41958c72 0xb663428a7505ca 0xc4024819518c5 0x2afc1c641958c12))))) (q (q (q (q (w 0x14fc2704393870e 0xc42d5819489c3 0x15ae5418b16832b 0x1b34304c545144d) (w 0x18e441e80ff0292 0x1a245d281a71d82 0x18e43b688ba9423 0x154746476d9422)) (q (w 0x2d441b683111a76 0x284611b83271de6 0x19240ca856b0ed9 0x65602480310982) (w 0x267a2b5c6a70725 0x3a02024c049032a 0x1f62db812d00fa 0xc4a0cac0751285))) (q (q (w 0x14645d28e7d071e 0x1db611b86490d12 0x19f42f78b470989 0x2ae60248ec49507) (w 0x1fe455c86e1101d 0x3812018c0310092 0xf341868c351e42 0x354439086d7131e)) (q (w 0x3546dd87ad0f46 0x1f42024c1050602 0x22947e9881b05b2 0x343445d85b110be) (w 0x1244608dc70d9a 0x41431c88af06be 0x125c20540498486 0x72445d87d10772)))) (q (q (q (w 0x38140a48d0d00b6 0xd7c2db8dc70d9a 0x18e445b88af116a 0xc40158049020a) (w 0x2400381388093 0x124476780a30346 0x2e4c0548873017a 0xb8442f83450686)) (q (w 0xb666e588ba8273 0x1f446e383550272 0x16c03581a7107a 0x259470281491c2a) (w 0x13043d687a30dae 0x18e402481050602 0x3e5476141398062 0x36ec460868705c6))) (q (q (w 0x4e455cc85f0cc6 0x32fa09cc0490c72 0x20f416c8abf8d12 0x25940a48e15034e) (w 0x4143d687a30dae 0x2b2c31489a085b3 0x1f0427a86770bde 0x14dc2638a7f0c06)) (q (w 0x193c53e84dd1176 0x22dc024810505b2 0x18e445a85b70056 0x31d2024c1390062) (w 0xb6445a4139820a 0x3dcc09c8639115e 0x1e8c36b86391122 0xac0248c6f0f5a)))))) (q (q (q (q (q (w 0x8cc53a40498062 0x13242f783c90b26 0x20cc69e888b0cf2 0x29fc3e185ab1a7a) (w 0x22941af871f0e42 0xc4082804918e6 0x2c5e77888f085b3 0x2c5a16cc04905b2)) (q (w 0xb64366896918e6 0xb660248031020a 0x16d433c85ef1595 0x1c844a387c30c82) (w 0x4146398d0d06be 0x1540288a48966b 0x8945908355136e 0x21042638a81130a))) (q (q (w 0x23c44748537036a 0x5240d384c1166a 0x23a2028c3e7020a 0x25a44b28c731b96) (w 0x41416c80510d9a 0xe32028c0310092 0x3bfa16cc2fb04ee 0x125c2b8840b076a)) (q (w 0x215449187e90b56 0x32925a3c5211262 0x2d1c32085b51eda 0x144024802b166a) (w 0x16c68688a51e7a 0x5240e481a70296 0x41463b8031020a 0x26545904b358062)))) (q (q (q (w 0x219c54082251cce 0x2e6629b8cf8968f 0x5245668719168d 0x23a429b8b990d9a) (w 0x23c44728b1711c6 0x1240828051166a 0x96a028c0310056 0xbec00f820d0b56)) (q (w 0x33258bc3430666 0x2a44fa81a102be 0x2154185852f06de 0x1c5473d896919f2) (w 0x2c5c419828f0e1a 0xb841a283431726 0xc0406a888b0fd2 0x69c0a5805b0486))) (q (q (w 0x19403581050292 0x34c4082814b00be 0x3b0442a40cd8d12 0x33436689651c2a) (w 0x3363448d311116 0xa1c366836b1b8d 0x33449181b10292 0x1a2469889310a32)) (q (w 0xdfc01581050ab6 0xa1e5ea8148819b 0x1c560668947020a 0x1c5458bcb990d99) (w 0x14416b80cd128e 0x3432028c0310092 0x316445788bb162e 0x230c32085b505ae))))) (q (q (q (q (w 0x124018810500a2 0x3dcc26e892280a3 0xac498871f0daa 0x41463980cd9152) (w 0x2cd663b8d0c8e2b 0x4144788715128e 0x2d1e0828c768e2b 0x3dcc5e1cb2f1235)) (q (w 0x2cd432088a1168e 0xc438a887f020a 0x2c8259ac04900a2 0x368c5564b478792) (w 0x1b4c4b4874d0616 0x2f560828f730d9a 0x23bc5ea8b2f11c5 0x21fc59a889511d2))) (q (q (w 0xc438a8641169a 0x248a38ac0510092 0x1d343cc84dd0ba2 0x6f44ab814b0da6) (w 0x20cc5e482dd00d2 0x26ac1ce83450666 0x3346e2835506d6 0x156c454837f020a)) (q (w 0x222c01589310d12 0x251c58b8286819b 0x1440248105019a 0x33a2066c7150062) (w 0x156c3208f730b4e 0x17461e48d08850f 0x8944b280cd1642 0x41436689690616)))) (q (q (q (w 0x169c5b74b358062 0x1240188b35050e 0x1c54341864100a2 0x3672143c0cd1eda) (w 0x4140a48b358382 0x3f2a5b7c8a1162e 0xf942cf83f5000e 0x32542c883c908b2)) (q (w 0x19042d38b4d1642 0x8946e58bd587ce 0x25a44b2874d0616 0x3dcc03786cd0da6) (w 0x12408284c116de 0x33438a803100a2 0x194c44d4049850e 0x358c48d4b6f8c82))) (q (q (w 0x20940eb8846986b 0x1a0c6b188711656 0x52c0a481c1036a 0x30d40828f0d020a) (w 0xc4028804916de 0xa1c38a80cd0d06 0x1a642d884c28093 0xc2c02284ca80a3)) (q (w 0x18e44074045821e 0xa1e02480cd8fee 0x1ef43b48ad31641 0x1f0c3908a3f044a) (w 0x21fc40387fb1b0e 0xc60188049050e 0x1bd602486f5050d 0x182c2ea8fc71d05))))))) (q (q (q (q (q (q (w 0x17bc40684730b3e 0x1e642d38331169a 0x358c40086f50f7e 0xc416b86830fea) (w 0x124143887f100e 0x1262fe85968063 0x2072143c01307c9 0x3b7c4c44245848a)) (q (w 0x215444585ab16a2 0x1540c8433191b6 0x6462d583271386 0xcc237ac59b0c15) (w 0x116414343318c72 0x7c1df85950b22 0x18b432e865b097a 0x642143c5ab0c4e))) (q (q (w 0x16c47ce471583b2 0x262631c89468f7f 0xc407183310489 0x18b44d082868663) (w 0x12946a64b218a32 0xa845ad801304b6 0x396c71889c308b2 0x2cae2d58649064e)) (q (w 0xcc45958de9118d 0x3ed419c801f19ea 0x3f1c1228b210ce6 0xc407184c10b56) (w 0x18e441942458a32 0x76425285588663 0x34844f78f171412 0x2bdc19843398a32)))) (q (q (q (w 0x262401880e3048a 0x2cae0718330848b 0x215453a82671471 0x2cac31c88db1116) (w 0x2cae01885450a32 0x1cc4513813f0719 0x31bc16087ad0f46 0x2064419881f1062)) (q (w 0xe925b7c0e30056 0xefc2128013002e 0x146451c4c35878a 0x1e7e3cf88549473) (w 0x29d403782671472 0x222c47889231152 0x2dbc26e863911b6 0x2dbe11d8a749473))) (q (q (w 0x38dc768812d1ead 0x8ec133864903b2 0x1bc3cf8c598bf2 0x29d411d83391246) (w 0x236c44588f11152 0xcc428c84c10c72 0xc40718b2b1472 0x8947638a208673)) (q (w 0x246c5898a0915ce 0x28864a282c10a4e 0x39c0a2805d0ad5 0x3bf41294a3981b6) (w 0x27c1608a211472 0x24044508947128a 0x2886071882b1282 0x1a40e48a9b1c6d))))) (q (q (q (q (w 0x288453a89d704ce 0x213439886d70dfa 0x23a46378de90f5a 0x251c450887d1056) (w 0xac122833911a6 0x24c2122c03101c6 0xac12283398c72 0x8dc2d589d4848b)) (q (w 0x29fc3e08f4e93af 0x11cc23587230ba6 0x1de471585670726 0x255c4eb81cd0e4e) (w 0x236c4a7890f11e2 0x27522e9c5370c72 0x27cc40e49d7846e 0x1efc41949f390c6))) (q (q (w 0x27cc510c6391116 0x91401880e30ba6 0x27541048a748ba7 0x262c318857b1112) (w 0x262e2938a09097e 0x3dc4f9c34d1c6d 0x3bac0a64a9b944e 0x1c9c3668a390726)) (q (w 0x2152595c0db01ce 0x2cac4c7898b161a 0x23c44ab88a9039a 0x18e446d894f121e) (w 0x2dba4c5c0e30662 0x7341be4c5f8412 0x289c54d8f9098ef 0x188c03785ac992b)))) (q (q (q (w 0x34ec42a829f1c52 0x159c2328e7d1112 0x17e464a86cd0ef2 0x149c0e68c5f14ea) (w 0x222c41988f11152 0x174c4c5863911b6 0x91429b803101c6 0xa7e2d889d6848b)) (q (w 0x91601582450671 0x16b61fb83c91131 0x104c35480391385 0x16b626085ad08de) (w 0x15aa03ec07d0f99 0x36c0738103027e 0x16dc135807c8ad7 0x9ae1d184c480fb))) (q (q (w 0x16dc3e683dd1131 0x151438a88548ba7 0x222c2e984c10a5e 0x12fa44cc0e31066) (w 0xf844c5c549186a 0x16ac19381911386 0xac29084c103b2 0x38c419888b0ba6)) (q (w 0x17c1e68962992b 0x1a9c6e9839292c7 0x215407f81b312c6 0x174c4918899192a) (w 0x243c44588f112ae 0x39c31c88db129e 0x91434c803101b6 0x4b41b385949133)))))) (q (q (q (q (q (w 0x8ec4448b8912ee 0xf141d243678c92 0x18c417a812d097a 0x76453a88891712) (w 0x2e242a7898a9713 0x6cc5138b2a9317 0x262c42a80ff0a8a 0x243c4a7802b0a42)) (q (w 0x22a407188331116 0x18e446d88f112ae 0xc412286991132 0x262244cc02b0672) (w 0x226612288990d0a 0x288464ac63911b5 0x28862ad869901c6 0x38845dc83610f19))) (q (q (w 0x29d23c6c46719fa 0x18c43cf888b1112 0x149c49184b900de 0x1dcc23d8d068f3f) (w 0x159c02e869b0ec2 0x1de40a68a9f0ac6 0xac33180230d9a 0x156c34c86010a6e)) (q (w 0x17647881cd121e 0x17407b89f31f21 0x23c4454879f07ce 0x39c07186391066) (w 0x288464a853701b6 0x11ee29b878c80bb 0x91444c805d0671 0x2af202ec0310056)))) (q (q (q (w 0xc407182458c72 0x1cd41d9405d80ba 0x1bc2cf8b068ec3 0x1f440f181908ee7) (w 0x16b20c8c8b500d6 0x14bc29f81910b56 0x36445888bd0982 0x1d3c45a88c101c2)) (q (w 0x1eac4b2844b1cf2 0x22d46dd859b0f46 0x1f66f4883d00fa 0x206c01588b7115e) (w 0x3dc5c341919182 0x1bf40a6838b1626 0x1eb403787310dae 0x31bc7c288b50582))) (q (q (w 0x23040c884dd1122 0x22b401588b70062 0x22bc40d81bf1186 0x1464638419180ba) (w 0x17445b8191120a 0x14bc73c41918056 0x36ec3d189650e2a 0x217c26085d3116a)) (q (w 0x16b6460802b116e 0x2e243d1852f1535 0x22b442f85ad18de 0x230c4578de9107a) (w 0xac02e88b70a32 0x27bc62c45ad8322 0x6440ec85ad14ea 0x217c45b84c10a32))))) (q (q (q (q (w 0x37a441e88ad0056 0x333a0c8c05d115e 0x51a2d6cdbb08e6 0x30ca0a3c2370b6e) (w 0x51c4488f850582 0x22f446085ad116a 0x23820a3c1cd0a6e 0x159c6ca846509ea)) (q (w 0x73429b829f0ef2 0x4dc2f386728ba7 0x365407b84f51c6e 0x25944c789cb098e) (w 0x174c63787a30f56 0x20f4456802b028e 0x22ec29b88c31bd2 0x4de02e88af0322))) (q (q (w 0x317c1bc8e7d1a75 0x22dc09b852714ea 0x20f4456802b10be 0x4de02e88af1bd2) (w 0xac45b807d1181 0x51e0818fba80fb 0x224463782c11ce1 0x230401581bf00fa)) (q (w 0x1f44c5881a80fb 0x22dc01886990a32 0x20f4456885f0056 0x17446188af1bd2) (w 0x40c4b1407d826e 0x2f4c53e846701ba 0x1de42b38d951c56 0x73429b802b0cc6)))) (q (q (q (w 0x9d4175419181c2 0x40c6aa8e3717ba 0x272c2638d9501ee 0x31bc3d687ab0e62) (w 0xac0c88965053e 0x22b445888bd0062 0x14dc4618de9107a 0x4dc03e86011672)) (q (w 0x379a0c8c05d115e 0x259427b835516de 0x31bc3d687a30e62 0x2ce40c8881b0f7e) (w 0x22bc09b807d0c02 0x230c456802b10be 0x202c45d407d80ba 0x4de42f85370a8a))) (q (q (w 0xac42f876d116d 0x22d42db8a108323 0x22dc0c888bb0b5a 0x4de09b885f0056) (w 0x4dc0e081911175 0x12f42528dd0826f 0x1f441d584850922 0x53423281bd1d62)) (q (w 0x20f40f289990aea 0x1464344852f0a8a 0x646037802b116e 0x3fc4cc81e51079) (w 0x137445a8191098e 0x646448802b116e 0x16b4263810314b5 0x64445d85370382))))))))) (q (q (q (q (q (q (q (q (w 0x1b5c4b2874f1396 0x3e143d687a30f56 0x364070813718de 0x230c45680310056) (w 0x4de02e88c100fa 0x17409b83451035 0x16c4508413780fa 0x2414015885f116e)) (q (w 0x174456807d026e 0x196c2528ab480bb 0x39fc684407d8a4e 0x30404e87ff0bfa) (w 0x16ac53a82cb0152 0x1f477c81d91116 0x29fc58688550a5e 0x31cc39087c30e3e))) (q (q (w 0x1fa401589311066 0x255c49181051582 0x29d4119894706be 0x33d4263888b1066) (w 0xac49888330a4e 0x414639871f14fe 0x31cc38f8a7f1b96 0x4de082863911e2)) (q (w 0x22a40c8c2c1196d 0x4dc31c88f112ae 0x372a09bc0e3020a 0x2bdc4824275820a) (w 0x1c7c53f8275128e 0x18e441988f118e6 0x4de08280e3026e 0x36ec14fcc750f45)))) (q (q (q (w 0x181432744f7820a 0xd7c1248e9b18b6 0x174c26e88ba8ba7 0x22dc27b88b50b6e) (w 0x29cc3d644f78056 0x31bc2f3c2c10ba7 0xac46084f71122 0x2c8469744f786be)) (q (w 0x29fc13a88bb0a32 0x16c41848ef30e3e 0xac45b81050982 0xa7c637471586be) (w 0x230c45784f70e2a 0x414018802b026e 0x83c100413780ba 0x38c12281368403))) (q (q (w 0x371c3d142458062 0x36ec67a88b4853f 0x1754143867289ef 0x19d42ba84650dea) (w 0x22dc28c84c10a5e 0xd0c14f88b50056 0x20f467c81e5157e 0x1ea44b287991c2a)) (q (w 0x1a2428c84f70f46 0xa1e460802b116e 0x18a42538a610f41 0x2a044d08e67044a) (w 0x36ec32788b50b32 0x19d65cc87a2853f 0xa7c27a8603098d 0x22ec29b86750c9e))))) (q (q (q (q (w 0x22dc08288c1050e 0x196c69742878056 0x20f40f28ed11ba2 0x22dc28c89651c2a) (w 0x16c41718df50056 0x180e55c8a7c853f 0x1e8c5cc829f1175 0xac14386010c06)) (q (w 0x2ecc0de87d0850f 0xd0c199814d171e 0xd1445a881b00de 0x224442f868909ba) (w 0x385441e8b991176 0x1eb43d186d712ca 0x230c45b828718de 0x1740828137048a))) (q (q (w 0x275c415405d8056 0x1b844694137903a 0x372c122c5b51a7a 0x23c466428792ca) (w 0x11cc0ea8a7510e6 0x3d742b387d308ca 0x15ac29b872f1396 0x231c46988d9107e)) (q (w 0x1b8406a886311aa 0x4dc14380ff027e 0x16d469e82d701c6 0x1c643dd84be850f) (w 0x1a9c46680391412 0x7342b3839308e6 0x235440e88c711b2 0x14dc37080d510c6)))) (q (q (q (w 0xa1c3938779048a 0xc406d80e701c6 0x2b8a122c05d05ae 0x149c4158acd026e) (w 0x2d34122413789ea 0xc40718d3d026e 0x4de02e82d70b6a 0xac09b86e1119d)) (q (w 0xd9c53a413780ba 0x246c0378adf034e 0x38c415887d0982 0x91643f89450582) (w 0x13243cd80391c45 0xf9c38c84bf0776 0x169c2978543048a 0x21fc071882b0a4e))) (q (q (w 0x213426380e701b6 0x263c4b2887f161a 0x2c541128bd4848b 0x3292143c8a10c9a) (w 0xa7e2d382871bfe 0x15ac395874b0dee 0xc401584c10282 0x240402e86410c9a)) (q (w 0xd9e45082c11282 0x1bcc3a38a39053d 0xb041b382450e4e 0x25044a288e91142) (w 0x130443f88d31202 0x190432680310056 0x1745a6813700ba 0x1e14398856a848b)))))) (q (q (q (q (q (w 0x11cc62485670742 0x167c09f81410a6e 0xd9e29b8860853f 0x226c48e88f51471) (w 0x129421283a68743 0xf741dd83b5094e 0x102420584b907aa 0xe8449046038b66)) (q (w 0x2acc27a84650c06 0x5342b1856700b6 0x1de43668727039a 0xf342158ea88743) (w 0x167c5568bad17d2 0x19d63bc874700de 0xea45e88b5b0c05 0x12fc38c83bb10d6))) (q (q (w 0x19d447185b30972 0x22542938a9f0faa 0x237c433881f11de 0x38c320802b0742) (w 0x1b3429b80db01ce 0x23d42b543a186ce 0x8241d44675923a 0xff4253859516b6)) (q (w 0x180c25c84bf005e 0x19d21fec6410b66 0x99c71b460388e6 0x221c418885314ea) (w 0x11cc30188e28ceb 0x13d423283fd0cea 0x3fc09f85630ace 0x1c9c3bc83a101ee)))) (q (q (q (w 0x4fe29b80e306ce 0x8c14f8b2f1199 0x236444981cd1656 0x4fc06a88d5118e) (w 0x4dc02e86410062 0x3a7402e8b4d048a 0x3fc3bf413f80ba 0x19345c580e30982)) (q (w 0x6cc3bf42458056 0x245c037824515be 0x38c32684c11716 0xac497889d0582) (w 0xa7e14f8022848b 0xbac37b820f0495 0x15ac35387410e56 0x89401181030282))) (q (q (w 0xa7c48b85b313aa 0xb0412281cd1656 0x23e446780db01ce 0xac497889d1256) (w 0x190465588e4848b 0x9145a6805c8497 0x174015813f0496 0xfda09bc1370062)) (q (w 0x181433c413f968e 0x9145de813e848b 0x8cc65b8a35028a 0x38c415887d14ea) (w 0x1c843e1871d0e9a 0xb5c474835f18e6 0x114c71a413f820a 0xff425f83b51596))))) (q (q (q (q (w 0x14bc03e813f1236 0x29fc70a884d098e 0xb5c4748c730e3e 0x149c08286410b6a) (w 0xa1a03ec0e31056 0xb0438e86f90e9a 0x4fe450806f18e6 0x130409f834511d1)) (q (w 0x1f4071882b020a 0x2f0c018805d026e 0x17443f8641128a 0x27d401c89b680fb) (w 0x9d43b787210616 0x219c53a828f0466 0x11cc2b38acd039a 0xc0406a81050982))) (q (q (w 0x2e643bc83e705ae 0x23ba09fc5370486 0x36c073813f1a2e 0x277a09fc2d7020a) (w 0x14dc74d8c5b039a 0x2f7c2fe8cac848b 0xfec25283b50b1e 0x149c1fe8a09097e)) (q (w 0xa1e320881f11c6 0x38c2da82d7027e 0x94a09fc1051a2e 0x1c841b2892d12aa) (w 0x131c350876f130a 0x167c14fcaad079a 0x2254379874700de 0x39c47588ef0046)))) (q (q (q (w 0x14dc18080d501b6 0xd9e09f81051a2e 0x4143798747053d 0x167c29b830101aa) (w 0x14dc0828a2700de 0x38c1a28819105a 0xd9c09f80db01ce 0x4fe071836719ee)) (q (w 0xa1e14385b311c5 0x1a0c6b183451049 0x1f468b813f050e 0x41401880e300ba) (w 0x1f602e8b4d026e 0xac02e887f1251 0x345c125413f80fa 0x4dc082805d027e))) (q (q (w 0x28aa03ec02b00fa 0x3ac209bc53708e6 0x2244013813f8b3e 0x4dc08186e11836) (w 0x11cc2b3877d0e96 0x3742125c5371162 0x12941da886b08a6 0x282425f85b307fa)) (q (w 0xa1e45b8527116a 0x92c14fc1cd1e25 0x21fc45d881b050e 0xb0c58a424b8056) (w 0x3da418887d1044a 0xe4c457868306e6 0x1b8441e8bdd1122 0x8c07b80ff0206))))))) (q (q (q (q (q (q (w 0x1e143bc87310dfa 0x22c445e84730ace 0x92c0e0853710be 0xea21b3c87f1176) (w 0xeec25383fb117e 0x190425f84b907fa 0x13d452243a18b66 0x224445782c10742)) (q (w 0x16cc32885c70d06 0x92c0e08367116a 0x22ec29b885f0c82 0x92e01588b710fe) (w 0x206c143829f026d 0x414015887f1176 0x912143c24b115a 0x1a0c4578b990ef2))) (q (q (w 0x4dc45a85b30ca2 0x22b408282870382 0x21fc45d86410496 0x1f402e80311faa) (w 0x1f62528c3480bb 0x4de18080d50401 0x131a100cba907e9 0x1b0407942458a7e)) (q (w 0x3ada079c2050d36 0x11bc30986110bb6 0x3012125c75712aa 0xa1e715856717a6) (w 0x2a5a066c05d0199 0xf3403084cb0082 0xa7e55484c680c3 0x9e2cf80270df5)))) (q (q (q (w 0x14dc4b28061053d 0xb04013847313da 0x1e5468d8da880c3 0x20342cf847300c2) (w 0x190437087f5151a 0x334180887f100e 0x3e92030c05d0062 0xa7e1af853712d2)) (q (w 0xa7c3bc8a0f0acd 0x345c07b810d0fde 0x13042da82d70ff6 0x21fc40384730a6e) (w 0x274216bc7f9101a 0x3240798367838e 0xd7c68b8027021e 0x9e23985370582))) (q (q (w 0x5fc064c3450fd9 0x2adc3bc8be90ace 0xb5c3fa80270ff6 0x21fc40384730a6e) (w 0x1843fc880d0056 0x9e066805d0062 0x19040138b2f1001 0x3345a6805d019a)) (q (w 0x11cc16089d8804f 0x18631c89568063 0x3360f5863902b5 0x119461a845d0ae1) (w 0x16c02683f90b2e 0x1924090823f02aa 0x5da079c4bf0756 0x56e019802f1f56))))) (q (q (q (q (w 0x11dc2f7879d1b51 0x3cc3f485970e9e 0x8fc2cf8073009a 0x21a448888a902aa) (w 0x56c06686490c72 0x129c252833103d6 0x18428c84bf0972 0x574042884480c3)) (q (w 0x1c9a066c1a7035a 0xdf41c388550c12 0xd544e18599019a 0x34ec76d88fd01ee) (w 0x19242608237062e 0x3cc0fa87e8819b 0xe14395874b16c6 0x244411f831b06aa))) (q (q (w 0x12fc1d5864910d2 0x255c45482c10b3e 0x1840668639078a 0x12fc31884a7094a) (w 0x1861f385190972 0x1552066c1171d31 0x68c2cb816908ba 0xddc0578a4913ca)) (q (w 0x2be324834d14ea 0x18601380611311 0x165c009846100b1 0xed403d8121047e) (w 0x222c49187cd07ba 0x2e4466484a50c72 0x262401380610c92 0x18e46a288f080b3)))) (q (q (q (w 0x4d42a2884080c3 0x7dc6b540f38a5e 0x18431c88f110d2 0x16602c80271992) (w 0x2622030c2c31d0d 0x6b44f0405980b2 0x1e820adc54506c6 0x33245c884a71916)) (q (w 0x2e4431888fd004e 0x16445d80270c92 0x13dc2a28b5482ef 0x5dc07b811d107a) (w 0x22ec46188c10a32 0x2fa02cc02700b2 0xd8c1be4177814e 0xcc60428f0285af))) (q (q (w 0x20cc4c38cf310a9 0x7ac31c88db1222 0x5642538c8b03be 0x1645c88cc902ae) (w 0xdac6e7434d804e 0x14bc77f88550743 0x1a2409a857916a6 0x18e447888db03ee)) (q (w 0xd34013851900b2 0x385476c883c869b 0x22b427b87a312ca 0x1641a688c31182) (w 0x24421a6c0270a32 0xf1448843bb8c72 0x2e442538cc90c72 0x1c7c2a28dcc87fb)))))) (q (q (q (q (q (w 0x18e446d8c7310aa 0x9c02c83fd0236 0x2152230c34d01ee 0x3cc31c88db12c2) (w 0x16423083fd0236 0xd3407b80270a32 0x46c62787a081e7 0xff6187883d022a)) (q (w 0x3744230c4a51721 0x1a242bc888516a6 0x22b41fe88af142e 0x9c28c834d01e6) (w 0x43c5f1405980b2 0xd364c488ba81e7 0x345d3405980b2 0x25f424784250026))) (q (q (w 0x1a1428c8579110a 0x3e02066c0cd0b62 0x16c411b80cd0642 0xea41d28bc4819b) (w 0x4c0068017084a 0x15e4442897d091e 0x3762190c6850a32 0x23c442a83fd86c6)) (q (w 0x77c0fb81a70c72 0x262401380590642 0xafc0668890891f 0x1304187815b115a) (w 0x20f40fa87d110be 0xc840f5881b03be 0x22ec1908a17004e 0x1660138059091e)))) (q (q (q (w 0x21344b485a71ec9 0x32dc1c2810d0e4e 0x13046ed88d306be 0x23a413488a10582) (w 0x2d344a286411956 0x17bc2cf8d98819b 0x169c6c585911236 0x213411281db0fc2)) (q (w 0x25a43cc898d147e 0xd7c1c587270e5a 0x3340d38ddb11a6 0x23a413488a10582) (w 0x2d346558b1b128a 0x16601380590c82 0xac02c8339116d 0xac02c892910fe))) (q (q (w 0xce62d48406819b 0x123e1dc85bb0b01 0x377c32c44f78bbe 0x16ce2888ce28ad7) (w 0x67c0cd845f0aa9 0x3fc4c08c96833f 0x68a2e3c80f08bf 0x2a4774819b148e)) (q (w 0x180e0828a9e8bb7 0x248a304c96910d9 0x12f2035c7e900d6 0x5c00680130752) (w 0x18462f48c35084a 0x30d2328cabb07ed 0x19d64bd89c10cb6 0x3c0222fc54508bd))))) (q (q (q (q (w 0x1a0e1998b9305ba 0xafc31084870fc1 0x148c71a46c18562 0x13bc13946f38a22) (w 0x177c32e8ef3059a 0x2212277c6750b7a 0xf842cb465d83ee 0x1ffa11ec5fd047a)) (q (w 0x19742bc8b531622 0x20ca33ac51903ee 0x1b3471445c78b8e 0x351c18446f59b8e) (w 0x184469f8bc48df7 0xea2308c519186a 0xd7c37a4715884a 0x164c4b285d08deb))) (q (q (w 0x25ac0a682250d9a 0x151474945d1820a 0x1d061688b928e3b 0x1db613382d31975) (w 0x1d9414382970dd9 0xd7c0e3810f0cfa 0x228c575881918ea 0x272c3d1898f0982)) (q (w 0x140c2b446ed8f56 0xe2a3bfc46d0ecb 0x38475a42b38566 0x5542538cd68f1b) (w 0x32ea3cacd230972 0x4541d2479f8156 0x348c3ca84bf0236 0x80e3c682028f77)))) (q (q (q (w 0xf3a3c6c1d30f75 0x293c14b84491be6 0xd7c087867d060e 0x27e2183c5371b96) (w 0x305c1e7cbf30bba 0x177629387ba8893 0x25a44b2898f060d 0x193c1238a628f7f)) (q (w 0xd7c4f087bf0f46 0x2f4c22447cd8a6e 0x1cc44e585671c56 0x263c60687ad0f56) (w 0xd8415944498a6e 0x225419f8ce48567 0x20b619f89049017 0x12f431084871869))) (q (q (w 0x21860e287d505a6 0xb4c2dd8bf90fa9 0x159c23286210c36 0x22bc53386e910c2) (w 0x17bc31c882d10ce 0x25ec316865b0cee 0x1e8c4c785370bbe 0x20b632787ab1396)) (q (w 0xa2606082891975 0xcfc42f86831ba1 0x1a0e29185110bbe 0x2104055876d14cd) (w 0x2f7c0e281af0faa 0x1a0c43388af103e 0x157c0d384650c72 0x149c28885230ac6)))))))) (q (q (q (q (q (w 0x1eac4e5882d09ea 0x3562341c5370c9e 0x1a0c2cc8b730bbe 0x30440d146839016) (w 0x114424387c90f8a 0x3784310445588aa 0x30cc3d582b11396 0x2dec53346218c9e)) (q (w 0x204c40b87ed1822 0x18840e681c7103a 0x2c3433b89dd0bde 0x14dc32787a3131e) (w 0x299c2fb8fa08c43 0x30d4310859901de 0x24141a584bd078a 0x25ec313862d0cb6))) (q (q (w 0x3dec33b46218bbe 0x263c3d2864f0b32 0x29143bc877d0562 0x1db2416c5370ac6) (w 0x299c0598861890e 0x32c404488131876 0x6ec0e381cf1036 0xac331882d034e)) (q (w 0x20b6291852709ea 0x16644e283c90b1d 0x1df42f787a50c9e 0x21a629b8563193a) (w 0x1a0c31086391059 0xcfc1a646218bbe 0x1a0e310834d8c9a 0x1f82416c2d304e5)))) (q (q (q (w 0x6fc1aa84551942 0x264c1c281a70386 0x2c3442686c1071a 0x1eb43d18731131e) (w 0x246c2fd85a10c9e 0x2f5c1dc83c5186a 0xd2453384bd1056 0x196c31c88bb0696)) (q (w 0x21f42ef897b0c5a 0x188434188e91142 0x186c23f891a88ab 0x1f8230dc5990b42) (w 0xe340d381c310c2 0x186c32787ad0e62 0x1b040ad884d0166 0x20ac7828a670bf6))) (q (q (w 0x115429385230de6 0x23a4450887d0bbe 0x372059c6210d06 0x41456a814901c2) (w 0x17ee0e0897888ab 0x186e0468a030805 0xe4c3038e210e45 0xd2c4184607871a)) (q (w 0x20641a58ce48c43 0x188631088c08d07 0x100a360c6e91e51 0x88c2c346f3811a) (w 0x7841448cb50bd2 0x384c3fb48618152 0xe84456837110ca 0x218441e486b859e))))) (q (q (w 0x11943e882cf10d6 0x25944e58567153a 0x22d43d187ab0772 0x3e142d68b930c9e) (w 0x14dc31c88c110be 0x218619f8343068a 0x379a432c2cf10c9 0xdb4432486b8476)) (w 0x38444a887ed10cb 0xd140c681af036a 0x436cb930686 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,207993875794555023565875363844),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(15,102266125492391),(17,227055661408278),(19,139100301754455),(21,16979255381),(24,34155733495842075348115488),(31,60479448473670),(34,12618969113984703586311),(36,1107999321075605670),(39,207264452108310),(40,62645082494718265405648783716687290423),(44,1139527815793475671),(46,1139509671972495385),(48,89464680084057713459642385),(53,9150485859658302169097),(56,178283314408939000453610389508),(62,117112150016197),(68,9335047913926496059420),(79,8855446054064213532768),(82,9961593115210722435078),(87,2821349196175790810570992256828835875395936406),(88,67103020661321796974485639),(89,633901773564544892997450276951),(90,12986944727638283395101),(98,72845344589573134576918664),(100,1139516818797592600),(102,139100301295703),(106,1491011),(110,168797668150216573936684183442075429158916),(111,1080973873006977129),(119,1139503075641204841),(120,4169401060404111065105),(121,1396163716931985415),(122,10330559509787811454981),(137,212945636025492529259076435972),(154,9335065933273747693721),(155,421967749017621098016838501415330152333316),(156,1860034479222349849),(159,99136086532888357612363801),(161,58492684702407144246499531251719020567),(163,10330568516987066195975),(173,391848904930615325),(184,1013428127148531847),(187,62870046294216368882516103),(200,508942495712092182),(202,59848063818106017361830023),(203,5131994374424140835062396730089526),(206,7231862353554427674757),(207,554663031953081595893319418006),(210,77379554490085665703985309),(216,5132063712366074191956375471661081),(235,9445602249538486378641),(256,812155164550547053439955288072),(257,67962460599379510663021113961152176145),(258,548888),(265,175926222774297),(266,1315079681447600132),(273,810742502202318980),(276,17613609726801645310645872814238875652),(277,1324083581899038726),(278,1324087980348203014),(282,855784545856987271),(286,135253823185031),(288,819750800968704134),(290,188022595969046),(292,13909889920022704799799),(293,539068415982747392192498287055545553076265),(305,1324087980281094150),(306,1806001728584532012),(308,2039977),(309,188022797295683),(311,100617462030486),(312,954878033323925636),(313,102266259734690),(314,1540284404713578521),(316,61147003104704681136571173945312116802),(317,1062977067489304744),(320,76171182140357687318487176),(323,8032705744873831707113114852130845),(324,62871669684264296399380622),(326,130302598054029),(328,4464580457792821952520),(329,210013029539887),(330,1648379043718479921),(332,864786794288775220),(335,15238055493329792540727),(338,1107991073731813526),(345,1441187618040913952),(349,1085464278562275464),(358,1085469776657326242),(362,869296994543542434),(363,544992733878812703),(364,96725429056282854917668884),(366,1085473625552068770),(372,119989097627488584571437060),(373,1819512527936544812),(379,837769598330101906),(386,19647332212727234408218646),(387,7748727313277692829759150414635063),(391,47833118335007),(392,104465886920854),(396,2892057),(398,229252335624218),(400,1139543211977121952),(403,13289054377),(405,135254024609947),(406,1135012671294636187),(408,9150346253019401756792),(412,110514207752328),(416,106114550349981),(422,1139533863980048480),(424,110512261300377),(427,14905446628856175190060),(429,77380587377125211902304409),(435,29319919473864323361013789),(438,869299743725289634),(439,869299742987010207),(443,860288145685758111),(446,544992733879058464),(449,1337604827618082848),(452,1080956277666701417),(457,14906410425567597305888),(458,7315431461),(463,80273342496835),(464,51682885427231),(466,887298196832829572),(467,896305396087570564),(468,950348591616016516),(470,549703412597462412191520178318),(472,32039854985043498058162180),(473,1459212463857246212),(477,1116972980930379829),(483,954875284611965060),(487,29231281732643855111468430980750954842354400739353),(488,1468220762757849094),(493,65894390187793823386845316),(498,963883583378350214),(503,3874253152476515794953),(510,47833118146591),(521,15053020595190753755202),(523,923326993851793540),(525,932334193106534532),(527,12987016787982040137801),(528,986377388634980484),(529,106113409425558),(530,119860593524899),(534,871608923411475771952847912968),(535,9445872500154771439775),(537,127557376254148),(538,4868332964281059952614886513688712),(543,15973671113),(548,37729214856537969217728530878438952565030831497241),(549,1860048774350102601),(550,19647332181198187853430801),(554,209532202547513652369493667142900748500256529330708505),(559,391842306719981593),(560,139103322202325),(573,285877577082211291363769691016670805379524947645448196),(583,132506990584009),(590,2548009),(599,981902380739747991),(602,12544200348018799616005),(609,13909889920022704824375),(614,12618009843414642122777),(616,122060220711062),(617,122060220588179),(619,117112082866309),(622,139103322153161),(624,1891562427138105370),(631,633901773933556339516617597090),(635,139104395894985),(638,12987016787981436035104),(643,2150173130585465956269840052797468),(650,9335169515514481582200),(654,9335065932723455115348),(656,1139534415614607388),(660,1139523419156750481),(690,106389051217826614903808017),(693,140754200207541),(726,4464621025928227135520),(729,139102919499972),(738,1085497268139098280),(739,614065413200864268933652717599),(740,11806353092076256960529),(743,1720563080452825167),(744,589329579607391381585192493064),(745,207262304419888),(749,37222724788103240020365959704943403144),(750,626462042594617686844985548953),(755,1697919186288230441),(758,1135039063399170220),(762,1648379043718479918),(765,84628386433217747979804692),(767,131957436039342),(769,84628386433217748785111057),(771,520004628067200123605045111443153354235936),(772,1860034479222349855),(776,9445872500154704765134),(781,846813858430293976028661137495),(784,1139542654636687388),(791,4464440851152645595156),(808,257515709381291294091886379016),(809,140754200477897),(811,136904768397476),(814,9445746396615620960409),(816,138555311210682),(826,633901773822803813630689353848),(833,1139503072821968924),(845,1751936540138848260),(846,1396146123605008409),(847,1769950938648330244),(848,1787965337157812228),(849,4503148070054836992469201363058833),(850,1878015339741216787),(851,1823994134176776196),(852,1842008532686258180),(853,945855437886111891),(854,1697892797337960480),(855,3579082729298489376800),(856,3547445),(857,227052842434582),(858,1139511323186708630),(859,3318031),(860,3481873),(861,3547409),(862,1751958533056086060),(863,1769972931565568044),(864,139092516306972),(865,139102651064477),(866,3350805),(867,3186967),(868,824258248484053145),(872,3449113),(874,3514649),(875,3547417),(878,3416349),(880,16711606441),(884,139100368142364),(885,3186983),(886,62643277132444185909449699266446942248),(888,3350823),(889,7674750867053080682641),(890,3210026233039891406856),(891,3449129),(892,3481897),(893,6287809447624055307756440889163798),(894,3547433),(895,14352044320389790793794),(896,14499618272979467206722),(897,1783483730447679532),(898,14794766178158820032578),(899,1819512527466643500),(900,1842030525603495980),(903,3416373),(904,3449141),(906,65894242622850078675615876),(907,99136086640987943144570948),(908,139102516387987),(909,3449143),(910,3210048756535586398216),(912,3547447),(913,14942340130748496445506),(914,111230030337156604477898832),(920,3547457),(921,3252551),(923,3219781),(924,20871757886),(925,3318085),(927,1765458338164301830),(928,1139543209829343394),(929,139104932864215),(933,3449161),(934,3481929),(935,3514697),(937,80273342496875),(938,756685010740740136),(939,14610298737421724516418),(940,900800198816596040),(941,954843394345042004),(942,7084265880767993774144),(943,1134987379439861884),(944,1747442840008957956),(945,2793793),(946,12986944721041012031517),(948,3449175),(950,596749970605233053198149886094),(952,1080944183911415920),(953,812155164550110200427809415193),(954,12876304794493026664514),(955,963850593599782998),(959,12986944719391476154397),(960,3023159),(961,819735405523927094),(964,436900847075967008),(966,66498779297092601092743321),(967,684627416702812184),(970,66498779297092601159819414),(971,3121521),(972,3481969),(973,1008886589873487968),(975,4219253766397522424581977686638737),(976,810728206269186100),(978,3449209),(979,2629913),(983,657604719426961424),(984,104465886970006),(986,3416445),(987,3210026233041032314911),(988,34156213156235533949059120),(989,66498779297092601159868569),(991,124825723382779970671091767),(997,170981440626743),(998,2454448889930313229897688747941920),(1003,8892294523811706249378),(1004,1108007568822427798),(1010,1085491218744918212),(1016,139103322169557),(1022,138554573168781),(1023,1117012568181407864),(1029,1139503072822165544),(1034,8560244123286619062404),(1040,702645111263600673),(1041,7268841412844082880644),(1046,8892168410377017901201),(1047,76169742915970285777748092),(1051,16577372324),(1057,120960709206217),(1058,711649014467035166),(1064,1139543211977023664),(1068,12986944727637813633041),(1070,1121518367436087446),(1072,42540427909022633083615979254928039968),(1074,633883637537207662087389782161),(1076,9076343073152499900448),(1077,12618428730963592486999),(1078,5192923314531354009319686711549983),(1079,7859218305040390627481),(1081,62870599741582824055120008),(1083,118210990121107),(1085,62870599741582824055185553),(1087,16980582625),(1089,127556637876390),(1090,1153045214430617760),(1092,100617260753055),(1094,175926222782495),(1106,10330469431197724491796),(1113,76471310414205672957927574),(1119,1108013064971018375),(1124,76473450434695301118206114),(1125,210560637919254),(1131,4169432582853663203336),(1136,5192923329040604166977722955145372),(1142,1107986125795115158),(1147,9298244486225074659484),(1149,12148048019),(1150,1107986125593714823),(1151,12148088979),(1153,10920940892388331790341),(1154,139104395624616),(1155,99517749076101),(1156,100617462030469),(1158,7859263343234412232836),(1160,1116972980930379896),(1162,990909026882601092),(1167,210013029621815),(1180,139101375668388),(1185,59847953106111429574983815),(1190,1139516818797789208),(1198,1441187618577702941),(1199,1107989974220185750),(1202,3383639),(1203,968373436022988947),(1204,3383607),(1206,154485544902678),(1207,3136194219649335025689),(1208,210013230915615),(1209,170427993677865),(1210,51509734935509093791482097238045409284),(1211,130857454428326),(1213,1153060609606951132),(1214,1153060609002791125),(1215,72845455265533977341075592),(1217,3468379716618840883208),(1218,23019110462),(1223,3383679),(1224,7822108621017824526366),(1225,175926222970928),(1226,905332937381265540),(1227,5838921759),(1229,1067452076055724084),(1230,1067469668241768532),(1231,100067638714422),(1232,120960574963913),(1233,9297884160865784561694),(1234,1013397337601654920),(1235,869282149525799048),(1236,3137913),(1237,9150310206077084893214),(1238,14093816927154644459564),(1239,277332120402534598015944507438),(1240,29319919505397767626555414),(1241,869295344940499094),(1242,4058720597062372016160),(1244,2040009),(1245,27716730942),(1246,51681409089568),(1247,3416405),(1251,118210990366889),(1252,1108013066112016550),(1253,3514721),(1254,2892097),(1255,1445708813008764960),(1257,118211594494102),(1258,15238055540614094397527),(1261,1139534415213011140),(1262,210013029670967),(1263,106389641590200916993515552),(1264,423374103261872160),(1265,292764214429458454),(1266,57429843203460139597349006),(1267,596751783735744091855202230404),(1268,117111747322013),(1269,1441187618577842208),(1271,9445818456959310438560),(1272,9150449852305854636152),(1275,31737881825087617392386068),(1277,17181909207),(1278,17181909175),(1279,16711868585),(1280,14765711573),(1282,131954214625449),(1283,29319919527915764756774943),(1285,1044947826982305928),(1286,105015844151461),(1289,855784546259771542),(1290,4058707070319363227680),(1292,7822144650911939199040),(1293,1044928033221836824),(1294,21542936680),(1295,9445872508952140120272),(1297,1139534415481462938),(1298,77380587593332630712877218),(1299,227055460081686),(1300,3579091739247999451158),(1302,106113409425544),(1303,689133764974657566),(1304,118209782243481),(1305,436896997979717654),(1306,3210026236889792774169),(1307,16711737511),(1309,98967322140813),(1310,14295908485),(1312,227053513662502),(1313,35737819201568),(1316,554661822473859659052858130574),(1317,127557644656804),(1318,1108005918950777010),(1319,188022998622278),(1320,12282404997),(1321,711652310518341665),(1322,1441187618107940889),(1323,1139538261221646472),(1324,1441205211434975263),(1326,2892105),(1327,279805884528888644087987830792),(1329,51681207705638),(1330,1135039063063625924),(1331,139100369043618),(1332,31435539689723368883929156),(1333,1080973869852729385),(1334,12282405028),(1335,1139531116677685405),(1336,139103791849673),(1338,139099899183261),(1339,23690199102),(1340,549703412597448901392638066830),(1341,1107986125795090582),(1342,9334863215757930168392),(1343,3514711),(1345,115465034454120277624938558),(1346,8302034753246746378385),(1347,51681409032230),(1348,1139545960353513650),(1349,116558433525784),(1351,194068164886560),(1352,3579091739246523301920),(1353,12987016787981905764384),(1354,1544788004811014176),(1356,279803768724151286813908172808),(1358,12987016787982039646225),(1359,10330613552982870114321),(1360,117658348167263),(1361,1108005919286321330),(1362,279803768797938284000541147144),(1363,9335047913926496157736),(1365,99136086609449551411879944),(1367,106115020210338),(1368,99517480583325),(1374,1139547058119573532),(1377,756683907134595081),(1378,1265564827779727392),(1379,29319845686869884097691656),(1380,139103791587492),(1382,864776896871931929),(1383,7932955736241568268438),(1384,1337586683192983560),(1385,188029843808343),(1386,10330424401798990340103),(1387,8302025743298779676831),(1388,117659824472149),(1389,127557644353669),(1390,1445673074249875464),(1392,10330505466592283009046),(1393,1855536378965319712),(1394,72845455256526777146785932),(1395,14765695109),(1396,6510092319),(1397,963862685744357416),(1398,1126035161068527763),(1399,7859114703555652665491),(1400,7859137221553789517971),(1401,8855139752659871146012),(1402,39881383643390443131807643919503704200),(1404,117661971955765),(1405,1107989974220185766),(1406,999917329071923359),(1407,227059285286982),(1408,1441187617638187025),(1409,9298023809293577765020),(1410,15570935972),(1412,14430150852),(1413,1441187618107924505),(1415,9445818464106941358256),(1417,89464347903039054343880729),(1418,89464679944432381115809817),(1419,1265564827443978265),(1420,77378373754332164943773841),(1421,139104932864213),(1422,1121528813937500375),(1423,16712081633),(1425,136904298913985),(1426,9076811512392852299974),(1427,1108009218089869510),(1428,118210789040275),(1430,1135013221117575292),(1432,1107994922022486151),(1433,131957435981998),(1434,76471679290495813583904793),(1435,1441205211435089949),(1437,815249399827603589),(1438,9445872500153832251552),(1439,8560226109437798326425),(1440,8855198339041673674776),(1441,9445746393866908729503),(1442,9445818456958974943392),(1444,14294949957),(1445,249),(1447,9445602259984048185489),(1448,127557644394629),(1449,1153060607123661005),(1451,138552693194873),(1452,16913170553),(1453,135255500595335),(1454,127554355798149),(1455,636364051456536852373513052296),(1456,12101951378660031799304),(1458,136353669947512),(1459,132505581174950),(1460,99135754491495030840434705),(1461,100617260548231),(1462,1116979577060253751),(1464,5030552625516973389041000359534712),(1466,1135012670959091868),(1467,12148162693),(1468,1108016912255041711),(1469,1107986125795221654),(1470,76167972019532010070442038),(1471,104465887019183),(1472,104465887043734),(1473,1044949476249239687),(1474,12148162733),(1478,14295908553),(1479,77379554359460933129224351),(1480,139103322153170),(1481,139101174349986),(1482,9445602261084432236694),(1483,117112082342021),(1484,1860039978256883737),(1485,7896021713497137275014),(1486,14094069163918753251368),(1487,1121500773102297238),(1488,140754200363191),(1489,136905372737737),(1490,77380587377132908953485472),(1493,106389641527147772022104089),(1494,99136086640987943144554504),(1495,27808430103891370167140360),(1496,3579051193653321211912),(1497,869296994543485073),(1498,14647012062339038109700),(1499,954849988058800183),(1500,210013231210558),(1501,123314603042287727034376258),(1503,10330320812410021150725),(1504,1441214007527940128),(1506,1139534415078768836),(1507,968371787091099795),(1508,9150454357554480742416),(1509,436899197338763296),(1510,1396149973036507155),(1511,968380035039142047),(1513,1585320401255530525),(1515,108313439338637),(1516,10330424396851120906248),(1517,9150589481488032718968),(1519,981897982156210240),(1520,210014304976975),(1522,25635987503),(1523,9298240004617022251172),(1524,12987016787981905879113),(1525,46528578005512307081399403127746134020),(1526,1396149973036556313),(1527,170427993546777),(1528,968387732626989206),(1529,2271892346101135253292025345753104),(1530,594245072100710509292062048272),(1531,122060220833993),(1533,139104261415079),(1534,9298127387684947132540),(1535,106115019800604),(1536,12618009843415380467721),(1537,14161453220),(1539,9482446177196128600118),(1540,1157493281471881280),(1541,25636462686),(1542,210013029670971),(1543,4464580457792821968904),(1544,716156463525953590),(1545,120960709206212),(1546,99135754491495030974652441),(1547,1720568578212225056),(1548,16175169732),(1550,108312969494662),(1551,10330505466592283009044),(1552,1585320401322639391),(1553,120960709206085),(1554,9335173996566738010164),(1555,968378385771700374),(1556,4464580457792821968916),(1557,257506036793989630105254789128),(1558,76473708544946556232785945),(1559,544997683828957251),(1560,106115020210300),(1561,544992733878943776),(1562,119861063303365),(1563,9298167939327208341660),(1564,72845418376549429549342860),(1565,8154420226473410658320),(1566,72845455265533976401526924),(1567,29319919527889374464360456),(1568,14905446628855839596585),(1569,130857454461103),(1570,132506721902767),(1571,981902380337037398),(1573,334868258751133448624054164057341902921736),(1574,111225344864159682557190192),(1576,154485746286624),(1577,227055459901495),(1578,22065294500891888728612884),(1579,227053312335894),(1582,257515709381282286892631638024),(1584,1589788262325731348),(1585,105565196853312),(1586,20871848040),(1587,154485074944022),(1588,170980568129567),(1589,5111763974927156791759565879345288),(1590,2398355975300804935697),(1591,13873091053102629331028),(1593,170428664832022),(1594,227053513662486),(1595,4464580493529634553881),(1596,14942340134597927993410),(1597,14610298741271156064322),(1598,556753465871342752221904209435695251767302),(1599,12987070831177568362525),(1600,9076798001593969074199),(1601,29319919473846178935898120),(1602,1108003719927218311),(1603,77379074744117759553290256),(1604,1080983771162443888),(1605,108312164221061),(1606,118211795820677),(1607,9076766473647598149791),(1608,9076843028242515689606),(1609,1044949476249747589),(1612,138555311235258),(1613,999917325649100932),(1616,72845455265533977341075596),(1617,905316444572688534),(1619,53198639737299335484866695),(1620,11474343210751126437896),(1622,131957436063918),(1623,10330505461644010897415),(1626,7674638256168252850309),(1628,3088737),(1629,515044718053547161499015979150),(1630,9445746397715132653728),(1632,9150296695276122152985),(1633,824256600089026710),(1634,110511657263237),(1635,139104932864183),(1636,139103322153156),(1637,9335137974922383736992),(1638,12282405033),(1640,87971199066245),(1641,57430433512784046031290513),(1642,1585389670891225168),(1643,63778253305456582278062212),(1644,720663361822457991),(1645,87421443252359),(1646,1540282755446136863),(1647,10738671751),(1648,141300197433479),(1649,120960977641668),(1651,132506721886381),(1653,968391031162069127),(1654,12986944724889504325663),(1655,720660063086321797),(1656,52896666541324006669254792),(1657,3210026233041032306717),(1658,14765695177),(1659,1139542660072996892),(1661,2097401),(1662,56826646987983072070380302455355416580),(1663,99136086640974748669124625),(1664,1139503625665749046),(1665,4612122917624860639254),(1666,9445818456959444656288),(1668,1540278906014588953),(1669,92919471218821),(1671,11806208971389683367967),(1672,77380144848956864553558185),(1673,12544222866020157857817),(1674,14765695123),(1675,436896996973273110),(1676,10330505461644010897425),(1678,66525352976425),(1679,7859249834636969386117),(1681,120960574890117),(1682,981901280825409620),(1683,1139528917520589001),(1684,9445746397715132317841),(1685,135256105148617),(1686,1441205211435032605),(1687,1139548160853287132),(1689,7822320253360564019209),(1690,1044949476652425412),(1691,13909313446075121041416),(1692,1108003719927685270),(1693,104465887019174),(1696,8781695127462417318022),(1697,118211594469526),(1698,123708011389078),(1699,262470492037476332793527459884),(1700,106113543643286),(1701,110512261243030),(1703,74357498163937627029700742),(1705,1139547611097104552),(1707,9150490359409638965264),(1709,29319919527907518419558425),(1710,9482765992150078922948),(1711,905310946544763025),(1712,761195758468907153),(1713,17181909193),(1714,11843246591219194896409),(1715,14295908557),(1716,8892393620597372223663),(1718,292768064330792982),(1719,12986944727638753157151),(1720,11806208975237504303121),(1721,1139518469944770612),(1722,123709353992388),(1723,1108007568553951367),(1724,1121518367436087431),(1725,10921089541962360733732),(1726,14295834771),(1727,9076798001593969795207),(1728,8560244125485843644548),(1729,1108003719927357575),(1730,129757943079113),(1731,1720428389808480311),(1732,14430150857),(1734,238048629940246),(1735,118211795820694),(1736,129757942808744),(1737,87971199107081),(1739,12986944728738600050713),(1741,138554573168844),(1742,1139516819871432732),(1743,1108007568822427783),(1744,135255903748135),(1746,16712122537),(1747,2695489),(1748,111225344864159681416273961),(1749,139104395632809),(1750,626473529050466816409858285730),(1751,16711868617),(1752,995412079304810661),(1753,210014103412791),(1754,9334912789443322855583),(1755,1013429776952729733),(1756,711647912471830561),(1757,206716307120201),(1758,981897982155882520),(1759,67103500276667713489936531),(1760,959366236768223379),(1761,8781695123063431332009),(1764,9297875169613139968124),(1765,188022998622230),(1768,981897982156111924),(1769,176477455261727),(1770,116560313131092),(1771,2398355968703735185428),(1774,128107400544421),(1777,188026622558295),(1778,9335169515514951745656),(1780,47833118138393),(1782,128452537784660947901095977),(1783,127555631202479),(1784,139103791653037),(1787,9445818456959444590737),(1788,12101681162682389569604),(1789,210014103674967),(1790,9445746396615218036881),(1793,207264250781766),(1795,1135026966690889852),(1796,123708011389064),(1797,8265100717857529208985),(1798,136349106544656),(1800,711654512695975969),(1802,188022327271455),(1803,1080973868241920017),(1804,138553498476640),(1805,136354475253856),(1806,122060220211335),(1807,123709756727497),(1808,210014103625815),(1810,132504305967273),(1811,1153060609606779053),(1812,10330568530181138620424),(1813,1585320401457225760),(1814,20605184100368234344513846969725632540),(1815,8560253137630484152392),(1817,9298059812248247607377),(1818,1008926177124515936),(1820,122113314174702019078856736),(1821,8154384229017440518280),(1823,1153060608667254963),(1824,9445746396615688069273),(1825,1482915),(1826,1540282755446333513),(1827,3468379716619243560980),(1829,105565197295772),(1830,1108013066111729799),(1831,127557778612359),(1832,119687567288493311217205314),(1833,135255902707751),(1834,1108016363505901737),(1835,10738671639),(1836,1139503068191457308),(1837,15973408937),(1838,981897982156013608),(1840,238048629882912),(1841,135255904026759),(1842,131953475919984),(1844,32039854985043498058178566),(1845,837770147548946594),(1846,725163654659670032),(1847,13154820265),(1849,14295908445),(1850,53199193144132843315757192),(1851,309519165997544756919495245870),(1852,1540331689216819287),(1857,1062977067489263784),(1858,1540282755446136851),(1860,118210453299353),(1861,981897982155915292),(1864,11806353092076257017881),(1866,89464347903039054343864345),(1867,119989097659022580941733892),(1871,9298172442926566744188),(1872,8215069155850231684807248299835396),(1873,119988581118654520838250505),(1874,60452526669359389095264328),(1875,684615317376630808),(1877,959367336615452819),(1878,74959046177398833338679416),(1879,1540282755446349903),(1880,99135754491495030840434713),(1881,1441214007528112169),(1882,15089828501747556081668),(1884,1008912431550791776),(1885,869294244354818076),(1886,7416460411876467294344),(1887,761196308627398791),(1891,8264965591174996852832),(1892,59848580340443732211957832),(1893,9334957824339279626393),(1894,92919739515015),(1897,1157557610485874752),(1898,72541784865505680842326128),(1899,99135754550044025355288644),(1901,123707340349593),(1903,9150409306713055330424),(1904,1108017465299157158),(1905,9150287705672744869909),(1906,123705595469974),(1907,14295834788),(1910,105009669398550),(1913,139103791587497),(1914,9150301217023463555192),(1915,1108018015054979238),(1916,9150598490336890331256),(1917,12101681162681919782980),(1919,9150598493085333971064),(1922,123157382897760),(1923,436896996973273113),(1925,9150337241971252297848),(1927,139099563647088),(1930,5645316229437068116055),(1931,132505044328614),(1932,9297920205609078169724),(1933,1661864000788758560),(1934,135255500832879),(1937,138550679609398),(1938,138553498271829),(1939,1013431426018943123),(1943,74356280534697629862477956),(1945,12987016787981905371153),(1946,1139516820744904866),(1948,1116992773750194263),(1949,9445818456959310471328),(1951,9076622340864584392851),(1952,8117553768722198667404),(1953,9445872508951737147561),(1956,4169401061503622692881),(1957,1157561458710020209),(1961,9150661540731674001528),(1965,99135754568056224639754248),(1966,12987016787982039916561),(1967,963883583378350223),(1973,391830211957825556),(1975,136351522422869),(1976,9150287688079015387221),(1977,84628017435285879810891796),(1978,104465887043607),(1979,127556839186565),(1980,1108013064970756231),(1983,1008906378532282399),(1987,7379386760500889067592),(1989,9445602261084432228505),(1991,127555631194287),(1993,981897982156275784),(1998,9335137996362860478621),(1999,9445818463007429484711),(2001,8264843959344669401113),(2004,549700692145365843807275499662),(2007,16175169700),(2009,824253300681728150),(2020,111225344837133135849709616),(2022,1265559328208117785),(2024,210562986991686),(2025,10330505479785952739345),(2031,105565398671510)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2600730 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20f416783750739 0x7140d78b930fa2 0xcfc31c86c110be 0x21860598861034e) (w 0x238c30dc3b90c35 0x8ec2d489d49133 0x2f4c22a8a67118e 0x1fec31c86c1115e)) (q (w 0x119423587d51132 0x158c2b38e2b153a 0x238c36b89651396 0x16b43d687a30f56) (w 0x237c29b86630c9e 0x11562ce88eb10ce 0x165a057c23b015d 0x31f425e82250c52))) (q (q (w 0x1a8403383f90756 0x104c1e483cd0bde 0x112c70182790eae 0x140c27d8cf511c6) (w 0x23ac46f855f09ea 0x1d3c3d686fd0e42 0x1ea43cc87ab1396 0x1e8c4b285371d0a)) (q (w 0x238c6f18d5e84f3 0x231c17688889163 0x2104458847304f2 0x6bc53387fb0faa) (w 0x1b0445781c1038a 0x193c3d189650c72 0x167443385370cc6 0x202c43088ef08aa)))) (q (q (q (w 0x2b4c20142798166 0x1f54458884088ab 0x22c61a5802690c3 0x1f3446fc5a106f9) (w 0x305c391490186be 0x263c4e58e2b17a6 0xadc17587a30f56 0x14dc619837d0c9e)) (q (w 0x24b42cc8dee925b 0xd2c53382ed1062 0x240446c86391182 0x229c443894b1216) (w 0x20c41a58e649203 0x9e40598901038e 0x226c232861a9203 0x164230dc5ad0ace))) (q (q (w 0x1674619490b8546 0x18a443449518582 0xee467a84bb09ea 0x254429b85ad1136) (w 0x2ba4a8c90104f2 0x29d4293811d0f76 0x20f442f881b115a 0x1cc44c984c10c72)) (q (w 0xb042ce864f0f5a 0x69c0dd81c70d06 0x2be13c890112a2 0x2556176811d1985) (w 0x205c409881d14ce 0x1cc44c980af0696 0xb042ce864f0f5a 0x25440dd81c70d06))))) (q (q (q (q (w 0x1fb2057c2791202 0x7340e380af1162 0x552057c27912a2 0x2bc1a642799bc6) (w 0x1a0e0578f04869b 0x6fc4268955100d 0xe141c688d306c6 0x1a0c5338a1d1326)) (q (w 0x23a4160809f10fa 0x22840598945069a 0xd2c782409f815e 0x27e057809f1056) (w 0xe445c9896510d5 0xe1c15e8356815f 0x71c61940b3871a 0x30045df8cfc857b))) (q (q (w 0xd841498e90869b 0x159c60b834d0892 0x18045758bd31c56 0x1cc445188970982) (w 0x263c4b287ad0dae 0x71c3d589cb0f46 0xe46238876486af 0x2fca284c7750a11)) (q (w 0xd342098dcb0406 0x2f4c7158567182e 0x1e52101c5370382 0x2bc45646839bc6) (w 0x1d960398152815f 0x1dd64a582031019 0x1eb439080450d51 0x1e8c4b28e8504d6)))) (q (q (q (w 0x11c4281855e808b 0x18e0318bbe88e3 0x272c3d1898f182d 0x1e3445a47958f56) (w 0x1e3641e881b10be 0x35a23b6c0a90ed9 0x71c496481785a6 0x263c368820290d7)) (q (w 0xf3c393872b12ca 0xafc4f0835906c2 0x14dc5e9856717e6 0x3ad43c94203839a) (w 0x18c33b84c70bea 0x1b5c4b2898f0566 0x80c3c287790e62 0x3f42101c1cd0a6e))) (q (q (w 0x14dc2b38c170886 0x25944c785ce879f 0xf3e29b83cf0ef2 0x11ec48182b71359) (w 0x1eb437e83cf0c5e 0x1eac4e58567131e 0x14dc26380fb039a 0x11ee32787a312ca)) (q (w 0x26b42e7c2b70719 0x1e143bc8731131e 0x103429b81c71c56 0x240619f8026881b) (w 0x272c54e87cf0c36 0x193c3d187ab12ca 0x1a1c45384c115d6 0x186e2ad809f112a)))))) (q (q (q (q (q (w 0xee430d85991ab9 0x130457585ad1136 0x27c44a8687114e 0x17bc30f461b8ab6) (w 0x177c2d2827b0cee 0x27c3438c6284f7 0xc0c26349038ab6 0x9240228067049e)) (q (w 0x1e8c4b287ad0dfa 0x299a496c5370c9e 0x8344968c07188a 0x33d447185a51f5e) (w 0x186c5e984131206 0x23ac4338c090bbe 0x158c27a87950d0e 0x27c33186010a6e))) (q (q (w 0x193c3d589cb0ab6 0x24b627b88e29207 0x169430f82d314e9 0x17bc49684750faa) (w 0x240c40f8e2d1c42 0x177c3d1898f0056 0x1a1c47588671812 0x159c23285630f2a)) (q (w 0x27c33186010a6e 0x193c3d589cb0ab6 0x19dc14d85f49207 0x18e419f88c0925b) (w 0x1f524aac8ef12a3 0x10c73448999132 0x302c4b0c4c5098e 0x13ec4aa85ad08d6)))) (q (q (q (w 0x263c4b285630ace 0x193c3d589cb0f46 0xfc403383b292ab 0x25524b1c4731556) (w 0x11cc67b49558a6e 0x272c2b3864d0d32 0x27c48189550f56 0x22d24b5c64f0ab6)) (q (w 0x20941a589798c72 0xee42d484009303 0xcf401349879302 0xf244b589869313) (w 0x25942b38465098a 0x193c3d589cb0f46 0x240e29b890312aa 0x272c48185371c55))) (q (q (w 0x3572481c64f0f56 0x25562cc80df0772 0x1a1c2ef8d8511c5 0x16642d0895512d7) (w 0x156c04f861b1206 0x240e34389508c37 0x2eb463e83031375 0x104c390804500ce)) (q (w 0x1eac3a7844b098e 0x1e8c4b287ad0dfa 0x217c05740458c9e 0x25466c98bac815f) (w 0x608880010766 0xf3426380f7008a 0x1c1439a86cb12c6 0x11c40d784fb0dfe))))) (q (q (q (q (w 0x1d3c4b281a70056 0x263c605813d040a 0x1eac4e584730abe 0x44632787a30896) (w 0x1afc03382b904a1 0x1840e846bf8d3e 0xc0c1b286bf0dca 0x1860c782051d0a)) (q (w 0x1b8c39b86c70001 0x69c01581d10dca 0x60c780f7027a 0x2da4309839504a5) (w 0x25420e8c2c300da 0x8140d385090856 0x157c22584c701ee 0x4f460589cb08e6))) (q (q (w 0xac4c787ab0e9e 0x193c3d189650cc6 0xa6c0308000872b 0xe542078bb91c42) (w 0x131426383cd03a2 0x302c48184730222 0x25943d686fd0c36 0x1eac3a787a3131e)) (q (w 0x4f432787a90f32 0x14dc2ad809f1016 0x69c6c983f88003 0x18632787ab0e9e) (w 0x275446383030491 0x1841f5824f044a 0x3ebc2c0820d0756 0x131426380f70b4a)))) (q (q (q (w 0x1e8c4b287ad0dfa 0x23bc2ef88ef0c9e 0x3d2c000880b0c36 0x42ad809f0c9a) (w 0x262441840018a6e 0x198c4538c090eea 0x263c4b287ad0dae 0x193c3d589cb0f46)) (q (w 0x156c04f86870002 0x7044c4881880c3 0xdcc7ba41118fea 0xf3402287f9098e) (w 0x1fdc37f873512c6 0x112c238863909f6 0x20243f7853717d2 0x1e8c4b281c1035e))) (q (q (w 0x193c3d589cb0e9e 0x1dcc0644045985e 0x272c3a7855f09ea 0x14dc08884730f56) (w 0xac0308111008a 0x116000864f0c36 0x16945cc8f9d180d 0x1fec433866311de)) (q (w 0x1fec56685270ee6 0x27c0008045112a 0x1d3c3d1861b0ab6 0x229a000c64f0f56) (w 0x572022c8950d0e 0x69c0e287e7011a 0x149c34140618d0e 0x248444380611062))))))) (q (q (q (q (q (q (w 0x1e8c4b281a70d0e 0x23ba030c5370c9e 0x27c03088e309ee 0x186000861b0ab6) (w 0x259427d8be112c1 0x272c23887a3131e 0x67a064c64f0f56 0x2ee4270835502be)) (q (w 0x157c235896109b6 0x3dc605855b0982 0x211c0648111898e 0x6bc4b287a5034e) (w 0x11c43d1898f1816 0x32632787ab1396 0x44423286f30f91 0xf2467a84f50abe))) (q (q (w 0x11c406483b9098a 0x272c4c787a5034e 0x259400080610f56 0x6bc0e2864f0f46) (w 0x1152064c5370c36 0x30ec044808d0902 0x25943318cf50a4e 0x13d467a40898772)) (q (w 0x22423c855f0223 0x1843d589cb1302 0x4064864f0f46 0xbe475340018a6e) (w 0x18633181c1004e 0xd143318ebb004d 0x18630d800100c2 0x1fec566834b18c5)))) (q (q (q (w 0x630d800100c2 0x156c04f868712a9 0x16844b588ee80c3 0x166403088950b3a) (w 0x62ad809f0002 0xd8c0ad82950cf9 0x8347d74061931e 0x1c8c3c880608113)) (q (w 0x16b427d84671816 0x263c29c8d6f19da 0x1dfc09e82050f46 0x18632787ab1396) (w 0x20ec44986c904f5 0x1e8c4c7885b0dda 0x302c435813d040a 0x19342b384650d32))) (q (q (w 0x41bf855b013e 0x4f410287a3131e 0x193c3d589cb02f2 0x18600080610a6e) (w 0x32629884fb0ac5 0x18444d891d10d5 0x186000813d040a 0x1eac4e581110ac5)) (q (w 0x193c03081118a6e 0x9ec17c8e5880c3 0x26b415b8c3282b7 0x1a64030846702b6) (w 0x156c04f864d06fe 0x119400087a3131e 0x193c3d589cb0ace 0x3d2c29b80611302))))) (q (q (q (q (w 0xdfc2ad809f0c9a 0x18632781110002 0x2034233806319f9 0x1b5c49088a71296) (w 0x1e8c4b2826b0f5a 0x21ac1ab87f48223 0x263c088815b9816 0x272c71585670192)) (q (w 0x1e8c4b2826b0f56 0x3ad454f41118c9e 0x3abc4a5841317ea 0x1b5c453880d00c6) (w 0x38ac2b380c90f5a 0x272c3d1896504d6 0x56c1f3864f0f56 0x263c4b2826b0222))) (q (q (w 0x432780610f46 0x27c3268f4b0a6e 0x446000837f0ab6 0x56e2d2823f0b25) (w 0xf245788ae70eaa 0x131c26285ef01ee 0x38b441d88931c42 0x20641e78de904ea)) (q (w 0x198c45187f5114e 0x9ac4c780010056 0x14220afc4f512ca 0x38ac01586630f2a) (w 0x259413587ab1396 0x193c3d1898f1816 0x1fe40ad878e833f 0x277438c8ae70bde)))) (q (q (q (w 0x56e4c787ed1c42 0x272c1358e2b08f5 0x25944c78c0b0f56 0x56c4c0864f0f46) (w 0x67c26283c909ea 0x25943d589cb0ac6 0x177c247864f0f46 0x27c326815f0d32)) (q (w 0x444030837f0ab6 0x42b187a31c56 0x193c3d589cb0ace 0x156c04f864d1e96) (w 0x18629b800106fe 0x71c40c834b1209 0x193434c800100c2 0x41bf855b013e))) (q (q (w 0x56e72285088223 0x9e20afc2d30bb5 0x56c21583f900b6 0x259401586630abe) (w 0x69c3d589cb0e9e 0x1840e68205038e 0x1e8c4c78c0b0002 0x224129415b8c9e)) (q (w 0x303462084c507d6 0x302c4b287ad0dfa 0x1c8c32787a3131e 0x8140ad846708da) (w 0x4440008061039a 0x1e8c4c78c0b0bbe 0x224126415b8c9e 0x17d43c986f1045a)))))) (q (q (q (q (q (w 0x19dc4ee83610702 0x263c3d686fd0cf6 0x131c02184110bbe 0x193c3d18965098a) (w 0x444000806102b6 0xddc7c385da8113 0x99c169811d15e2 0x1f6c3df8a75119a)) (q (w 0x2244128871108e 0x69c32787a30982 0x1840e781c70376 0x1a6427b855b0002) (w 0xdfc2ad809f0c9a 0x27c3268f4b0002 0x226000837f0ab6 0x18a4252823d1b79))) (q (q (w 0x29d425f84b9077e 0x149c573878f0fe6 0x7340e387ed0e32 0x14dc00080610112) (w 0x224c41186b480c3 0x20ec31c830f1122 0x1cc1128d408113 0x121c44980bd1486)) (q (w 0x222405482d30bf2 0x2f5c17e8a671942 0x16047d782830b8a 0x3eca088c1db0bbe) (w 0x37c414f88931822 0x1de43be87a518de 0x4443e7415b8056 0x2240ad856708ea)))) (q (q (q (w 0x16641f38581078a 0x71c2ef806101de 0x226a044c0011032 0x3f7a044c08909ee) (w 0x22d446683c51046 0xdfc31c87cd0b02 0x427b85a10b32 0x2242ef860101de)) (q (w 0x3614412411180c2 0x2242d08111038e 0x177c03085990002 0x99c1a58e828113) (w 0x177c04480ef14ea 0x27c4aa80610b32 0x372044c0610ab6 0x192443484fb0a06))) (q (q (w 0x260c08181051126 0x225c4fb83ef01c2 0x3be0e683cf1146 0x20640778d851135) (w 0x166400086630fea 0x3be2ef808900c2 0x247420683cf0405 0x361447a8801104a)) (q (w 0x3bc41085a10b32 0x180404480610002 0x1a6404488b10bbe 0xdfc2ad809f0c9a) (w 0x95a000c5370002 0x11e404887af05c2 0x81c104888710e2 0x4600a800b0022))))) (q (q (q (q (w 0x159c2b184fb1775 0x2261ad883c80c3 0x20fa077c11b0031 0xdfc436835b174a) (w 0x21ec53a4103834e 0x1f543ae8d608223 0xd44471415b9082 0x211c41c8682833f)) (q (w 0x20742ee88cc8407 0x35843ed424d90c6 0x936126811d1946 0x18e44438a671181) (w 0x22c42981db10e6 0x1f6c088882484f7 0x1c8c059411190e2 0x214c427846b0507))) (q (q (w 0x248214ac13d040a 0x299a169c8870f76 0x1f6c45a808b10e6 0xb4c23c835110e2) (w 0x46c0ac42d388ca 0x2d044908d23122a 0xa0a1abc13d110e 0xd5c23584790fc6)) (q (w 0x32414a82d303b6 0x159c09e82050002 0xa562b184f51c56 0x9e641881e704f1) (w 0xb4e0488de302b1 0x211c1abc11d1ac1 0xb4e16988cd0fb6 0x20743e383571025)))) (q (q (q (w 0xd6e0cb8d6086af 0x71c0d781c510c1 0xd8632787a312ca 0x238c42085dd103d) (w 0x1a1c688438190ce 0x177c6d58c63072b 0x272c2b384650b7a 0x382c73243eb8f56)) (q (w 0x16b42ad83eb11de 0x23821f5c64f0002 0x156c3268dab00a2 0x1461bf81790c9e) (w 0xfac028827b0fcd 0x119423a84f50742 0x42b385630b5a 0x14632787ab1396))) (q (q (w 0x36ac34386390111 0x22600086011e1e 0x71c0008dab18c6 0xfae028827b835e) (w 0x16ac12f82331725 0x1f441f7c2e10116 0x156c705863910be 0x103602881c50002)) (q (w 0xf1448386310979 0x157c457815b09ea 0x103447784730c72 0x71c0d781c507d6) (w 0x1eac4e5800100a2 0x18e436040518c9e 0x16ac261405180a2 0x146327800100a2)))))))) (q (q (q (q (q (q (q (w 0x130431c87d71159 0x18047878dab07ce 0x23620adc0510002 0x1e8c4b285ad1cf2) (w 0x2bc08143eb8c9e 0x42ad8e0b10be 0x231c66688ae815f 0xfac0e38639015e)) (q (w 0x193c3d1800102b6 0x22c13c40af80a2 0x159c2d684750fce 0x9e673c881c8207) (w 0xf241a28327118d 0x14405782791c06 0x432787a312ca 0x1f9c293835a84f3))) (q (q (w 0x176a1adc83110a6 0x65c2c982cb0556 0x16ac680808b14ea 0xc9c431883f0fa6) (w 0x13d41ab8e030792 0x73c1ad84730abe 0x40c0d382790376 0x130402880af02b6)) (q (w 0x1e8c4b280010ab6 0x14632787ab1396 0xe5447183b9167d 0x102a057c5bd0bbe) (w 0x24841dc81038b86 0x25e20adc13d1682 0x259444c855b1c16 0x272c2b384650f46)))) (q (q (q (w 0x4028864f0f56 0xee40488102832f 0x56c23c81968207 0x11940818051015e) (w 0x193c3d589cb0ace 0x1804183415b8002 0x65c31c8294832f 0x1c84398815b0c12)) (q (w 0x1e8c4c789650f5a 0x14432787ab1396 0x1e8213cc27b02b7 0x1f446be8d2319b6) (w 0x13d431c88b5107a 0x22c4398b9284f7 0x4408188470fb6 0x382c13d855f08ca))) (q (q (w 0x6bc0e2827906c2 0x42ad815b034e 0x14432787ab1396 0x40cb80ae8023) (w 0x44466e8846815f 0x2bc70b87db03ce 0x159c2328103104a 0xc1c1c040af8002)) (q (w 0x69c30083a10112 0x272c0288011015e 0x1e8c4b2898f0f56 0x22632787ad0e42) (w 0x24469180ef134d 0x80c1a288251afa 0x2094232810281df 0x56e27a85270abe))))) (q (q (q (q (w 0x12342d984811d15 0x20943e383b90206 0x46c1188194832f 0x113c04b8dbf0836) (w 0xb2c57a80bd08a2 0x1f6c0458a750152 0x65c67a88710222 0x80c0778381039e)) (q (w 0x69c04483a102b6 0x42ad8011015e 0x263c4b287ad0e42 0x193c3d589cb0f46) (w 0x33344bc401180a2 0x442328103119a 0x1443d589cb0ace 0xb4a044c0010c9e))) (q (q (w 0x65a057c1af038a 0x56c07781b9068a 0x2be0d3819f015e 0x73c0ad824d0405) (w 0x69c05781bb038e 0x272c02880110112 0x193c3d187ab12ca 0x382c47140118002)) (q (w 0x4241744051916a 0x172c2e687248113 0x3be65c864e815f 0x2532008c5370021) (w 0x40e00887fb0c72 0x13e082804f0c9d 0x263c6c341038206 0x40e081864f0f46)))) (q (q (q (w 0x3bb2088c5c314ad 0x9bc11b8d3b01ee 0x1fe40adc2ed0002 0x4431c87f70206) (w 0xa4c15e41958a6e 0x2594135898f0892 0x9a0cbc64f0f46 0x3cd400040118022)) (q (w 0x67e08188630022 0xf3c064834d032d 0x1e8c4b287ad0dae 0x1eac4e58e2b0ace) (w 0xd2c40e40c98c9e 0x231c46a80110192 0x181c0ca8103033e 0x263c4e585671c56))) (q (q (w 0x1eb43d187ab0e62 0x67c46383cf0c9e 0x32629b810311aa 0x14dc064815b0021) (w 0x9bc57f87a28193 0x3241d180d50c9e 0x42064c0010022 0x3240e681c10dd2)) (q (w 0x16647a14011832a 0x399400080110d0e 0xee44ca84068193 0x40e5a880911afa) (w 0x156c081863900a1 0x442cd80010b32 0x4064859b1436 0x14601380110b32)))))) (q (q (q (q (q (w 0x16642cd810311c5 0x14463140c990ce 0x14409e805c80a3 0x3b9c103810280a3) (w 0x40c2cd88b482b7 0x293a081c85f1182 0x1ef42b3876907d2 0x29f414f89dd0ef2)) (q (w 0x180431c88ad0a6e 0x14400885990056 0x14431c810280a3 0x442cc8001004e) (w 0x1446d5800080a3 0x32606488ee8207 0x65647788871e69 0x166c47188711e69))) (q (q (w 0x65610d8ee7032a 0x40c02880110002 0x23fc76a8a56832f 0x3a9452b419f901a) (w 0x67c2cd880111fe 0x3b9c783819f8b32 0x1664000821b16a2 0xee446641b98022)) (q (w 0x6e446c8e6f0b36 0x40288103032e 0x1a1c7a140518022 0x446d5859918c6) (w 0x3f444ee41038002 0x9b42fc8dc30792 0x18e440d853714ea 0x16640008f0f1de6)))) (q (q (q (w 0x267c0e386010022 0x46d580510206 0x221c1f787e68207 0x21c41f787da832f) (w 0x65e0e281970b36 0x6e6412859b1061 0x56c0648197068a 0x16640008195004e)) (q (w 0x32608180510022 0x18e4310859b0f19 0x56c0cf81b90a4e 0x6ec0e3859916a2) (w 0x40c02880c9039a 0x67a0cac0010022 0x9c10d8b511dce 0x40c06481cd032a))) (q (q (w 0x442cc800100a2 0x16044f3802680a3 0x177c5a88dab1e1e 0x166400084c10c02) (w 0x9a064c0510022 0x40e773815b0436 0x9bc0138a050469 0x116408183e500aa)) (q (w 0x1440648e5b064e 0x130400080110b32 0x460f185748003 0x136205804d0801) (w 0x24247638a1314cd 0x14643e8db510fa 0x3c3c28c84ef1a5d 0x234a064c6850c02))))) (q (q (q (q (w 0x532028c84d00a2 0xf9207fc0ff0352 0x56e2c7859100ae 0x299a0cac0010199) (w 0x1e8a0cbc66f1ad2 0x6e6327819f8272 0x3642101c64915f5 0xcfc47442358cde)) (q (w 0x2f2126c001032a 0x65c05484651bf2 0xafc3f081db14ce 0xe14450887d0562) (w 0x160442683ab17ae 0x177c70a835f1be2 0x1cc40ca809f0b4a 0x1d3c3d189650f5a))) (q (q (w 0x22842d0864f0f56 0x193434c81790002 0x246c126837f013e 0x4841d440bd8002) (w 0x299c3198aed16f6 0x294432482ed0cce 0x20aa0cbc87d11a6 0x2f4000826b8696)) (q (w 0x404f8195032e 0x5341a58fa2817b 0x65e0008807020a 0x6fc0a680f71165) (w 0x168432787ad0dae 0x234c13582ed00de 0x1bc714884d032e 0x65443e80bd100e)))) (q (q (q (w 0x93432787ad0dae 0x448d88a10b42 0x23a479a8058817b 0x1e6a02cc00110fa) (w 0x65e47f8a5700f2 0x1e8c6f4813900a1 0x166c0cb88070c9e 0x1640ca8dab128a)) (q (w 0x246c05e85ab16a2 0xf142c340018002 0xe9411e8a6680a3 0x12941e28c351c86) (w 0x12e46648629094e 0x600081950a32 0x1ab2028c22100a1 0x27a02cc64f0582))) (q (q (w 0x160426e8cf50cda 0x42d481030772 0x19fc34388f08003 0xb1c35e870a813f) (w 0x40e5cc88da817b 0xd8c46d86c910a9 0x224a0cac88b06be 0x8ec533419786be)) (q (w 0x312c1aa8d3b047b 0x222c1a58833037e 0x2472126c2ed0c92 0x252c1c4859b138e) (w 0xf642db859484d7 0x252c23980ae84df 0x9e631a8952815f 0x257c13dc6391179))))))) (q (q (q (q (q (q (w 0x9ea149c1250c96 0xa56325831705da 0x12a43a98d2b0019 0x24744e9887714e2) (w 0x192c2cc85a104d6 0x8fc451864f024a 0x1ef43d28295046e 0x173414983550cf2)) (q (w 0x253c46a8279024a 0x18dc495426b9696 0xa562fb858e8527 0x35e41768b770ea5) (w 0x18ec31e892b117a 0x254c13c894f09a6 0xa7e31a894e84f3 0x9e646a8279126d))) (q (q (w 0x9e449b87f10525 0xaf63a1894e8527 0x9e649b82790526 0x18dc4958c3513b5) (w 0x1cc41094293857a 0x23ac1b1867d0f86 0x20244fe85cd0d1e 0x213c1498953053e)) (q (w 0x14bc2a6854b0a8e 0x235449b826b04f2 0x4ac09987528427 0x213c098831484f3) (w 0x302c33c853d06aa 0x29ea149c64b0b9a 0x23b214fc64b0262 0x213c0da814d01ee)))) (q (q (q (w 0xa4c3e186d7053e 0x228c6d7891d00de 0x24dc325888104d2 0x36ac4a5429f85da) (w 0xaf62d0859b1146 0x144413c83db09a9 0x22044218c8d1a4e 0xa4a13cc4a30c96)) (q (w 0xaf432787a3131e 0x254c4958279123a 0xa7c4a786350c6e 0x20244a082ed126e) (w 0x9ac109827b04f3 0x30fa13dc8d5126e 0x12e442784f5036a 0x133c07b81310a5e))) (q (q (w 0xa4e32584a309aa 0xa4c14fc63f1255 0x27fc45e88a300de 0x217414f4293929e) (w 0x14bc29e884f0262 0x2a944a5429f917a 0x1b844518d5300de 0x18f44a942bd8792)) (q (w 0x247414f88bd057a 0xdcc51b8310853f 0x73442788eb0262 0x2474149829f036a) (w 0x9ec4a78daf129e 0x2024109894104f2 0x84e46a893704d6 0x15c2114c2270451))))) (q (q (q (q (w 0x2a12135c5490a16 0x167c62642798a9e 0xa4e0e7856684f7 0x16442c780570481) (w 0x2e3c19782dc80af 0x6140b7429f8676 0x33e0c980cf0646 0x5c41ff8f771221)) (q (w 0x10744be84a082df 0x5c628689a10832 0x1344713816f069d 0x288c067816b02da) (w 0x15cc0f281d90cb6 0x5c20b6c50d0ade 0x5c6498816f894a 0x5b40c9cd2f0941))) (q (q (w 0x10740b8802b127a 0x78c2b7865b0832 0x64a0b6c50d0ae6 0x143415ec419083a) (w 0x5b46b182c78cb6 0x14342b981e30ade 0x370c1fd8e6e82db 0x16642ce85ef113a)) (q (w 0x1e6419b864f0c1e 0x1cac39688b70f4a 0x1194713838d0c72 0xb1433985d5125e) (w 0x1f740c98495125e 0x1074015800111ca 0xb4e286865b0832 0x15cc0f1865b0579)))) (q (q (q (w 0x249a15ec50d0ade 0x78c0b682d31c3e 0xaf42b981a703ca 0x5b215ec50d0ade) (w 0x78c0b782bd0c6e 0x5b628685730ade 0x15cc32380cf0fb1 0x24f215eca230a1a)) (q (w 0x18dc01582bd19f6 0x10740fa819285a7 0x15bc2b9865b0832 0x447341938a1a) (w 0x37a449342dd91ca 0xb7423088491006 0x5b40c982c703f2 0xaf428685730ade))) (q (q (w 0x21fc498419385a6 0x64e169819308c2 0xaf624b8d6302e1 0x2274396859d1bd9) (w 0xba676582c7871a 0x23946a582c5058d 0xb1e3ee81a703f6 0xaf4163833f1ba9)) (q (w 0x15cc27980cf030a 0x5bc497816d08ca 0x64c24a82d3092e 0x143433985d50ade) (w 0x117c45b40cf8cb6 0x212441381fb067e 0xd2c6ea41859006 0x396c44e4185830a)))))) (q (q (q (q (q (w 0x33cc2ce88cf195a 0x209c4978e4b1866 0x7ac50c82c505d2 0x249c0b88185026a) (w 0x33c31484a90ca6 0x156c32d86730baa 0x1f742328573034e 0x24bc43a816d1092)) (q (w 0x64c24a849702de 0x33e169850d0ade 0x1d3c0a68c8107ed 0x4d63d687ab0dae) (w 0x1c9a0b6c6391171 0x6b41be416f8272 0x64e155837a830b 0x7ee0e481b30f91))) (q (q (w 0x1a24067c547019d 0x22dc01588b8857b 0xb4e0008639058f 0x24f4174cb1b15f1) (w 0xc1e19f88b90c72 0x2c6c4134315857a 0x2c6c42443279066 0x38c723434d90aa)) (q (w 0x203c58d8802869f 0xd3c61288c286af 0xc9c1a6854506ae 0x7940d3833f0ab6) (w 0xb4c18a802b03ee 0xc9e15e833f062a 0xd36000802b0eb5 0x14bc46185c710a9)))) (q (q (q (w 0xcfc2b989fd085e 0x14343448315064e 0x21945c9434f827a 0x15e4445880f02e2) (w 0xac1a1832713fa 0xd3c2868689062a 0x203c33a893082e3 0xb4c0b843278d12)) (q (w 0xd1415e833f062a 0xaf61e984ce82e3 0xb4e6ea89fb1261 0x240419f8689124e) (w 0x5b43f8893c862b 0xcfc18a87f11636 0x18dc488416d9202 0xd3e31b893c862b))) (q (q (w 0x5b4015833f15b1 0xaf62a582bc86af 0x1a244fd833f1edd 0x27ea1abc35702da) (w 0x824735435b8d12 0x152c65e43618b2e 0xe941ed87e486e7 0x4c00b800d1912)) (q (w 0x5b431b835686f7 0xd5e518887882db 0x21d21a7c02b069d 0x15621c0c8790056) (w 0x2e4c7c58b95024a 0x5c43448573110a 0xe020b8c16d03ee 0xe060b681711462))))) (q (q (q (q (w 0xc9c0b8800106ad 0x331c09e83810962 0x331c1a7417182da 0x146419f80cd124e) (w 0x55a0b8c55b02e2 0x5b40fb8171024a 0x5c6049815c82db 0x236a193c9a90cf1)) (q (w 0x18dc461434f8c6e 0xb4e34482d286af 0x27ec16983570c7e 0xe2625883818d12) (w 0x276a1c0c5190701 0x4c00b8425074a 0xe562488db71a4a 0xb4c1908b530941))) (q (q (w 0x15cc4428547072a 0x1a241c483811c82 0x152c69442d383ee 0xb4e19f82d28703) (w 0x1e821c4c63f1261 0x18dc69243a18c72 0x27ec3ff83a5178a 0x4c00b84250752)) (q (w 0xdcc0678b3d001a 0xb4e34481f705a6 0x19f21b9c6371ba9 0x53a1d1c53b0be2) (w 0x1e1436b80e9096a 0x35b2074c77b137e 0x169c2c743cf86be 0x139429543db8c82)))) (q (q (q (w 0xdba1f4c4bf0976 0x145c25b43eb8686 0x16c46d643ef986a 0xffe1108ada87f7) (w 0x10361d383a9099d 0x1dc43af8dab0ea9 0x36ec31a87a10b42 0x1d7a207c6390c9e)) (q (w 0x18dc3ad44118c6a 0x234401588ce885f 0x112e31b82dc8893 0x27f20e8c47703a1) (w 0x24c0a944558d16 0x1b41c1825288b3 0x7245804383857e 0xac000892888bf))) (q (q (w 0x826104859488c3 0xb1e45c8001058d 0x222a238c4f51e29 0x177c7d744779696) (w 0x123e1af878288f7 0xdf2215c42b1dad 0xc9c32744b58376 0x18e417f885e864f)) (q (w 0x82e23b82070416 0x133a261c5e90b0d 0x182a262c55f0a5e 0x390c42f44d19cee) (w 0x136e1038b0489a7 0xbaa26ecf1b1899 0x18d448844e598f2 0x5145b08c1289df))))))))) (q (q (q (q (q (q (q (q (w 0x13ce1b28678828b 0x15ca286c51b097d 0x142c2b945458862 0x146c50045498a8e) (w 0x15d632184ce8adf 0xc342d8c5ef1b41 0x3dc09887830cf2 0x82c1d483a709b2)) (q (w 0x18dc3a187fe8b67 0x1d6c20b841b0842 0x16de10583a513b6 0xea41d3857509dd) (w 0x17162db875f0416 0x1d6a2e3c64309dd 0x36343e145cb8c76 0x3dc092878313ba))) (q (q (w 0x6cc6de85c709aa 0x1714297854d108a 0xe9c21085b70ebe 0x82c1d484170836) (w 0xea41d384d48b8b 0x1b0c21745c78416 0x190c48886350ebe 0x36f47458a2f0b8e)) (q (w 0x38d40e681bb038e 0x105c20d84210b8a 0x123a2e2c4c10416 0x330c53a448f8c96) (w 0x95420345dd9c7e 0x3e4c3aa8a4b04de 0x193c6dd85990b3a 0x106c1d383a50842)))) (q (q (q (w 0xf6a137c20b082e 0xe9c1608a150bde 0x36943aa43db8416 0xd8c2ba852f07b6) (w 0x82c1d483a7108a 0x13521edc6430b8a 0xe9c1ed84078262 0xf6e321820b0752)) (q (w 0xe9c50a85b11481 0xd7c1c587270416 0x17d6297840c8b63 0x171410582c10b62) (w 0x16c61ed87830c86 0x17d2303c71b0611 0x183e32185f58416 0x19f42f785b50b1d))) (q (q (w 0x181a2dac20b074e 0x1ef432184d501ee 0x16c43aa860f0b6a 0x190c1ed878306be) (w 0xf6e10583a9074e 0xf6c488826f085d 0x277c71a426f8c8e 0x10be297854d0cfa)) (q (w 0x2114217864709b1 0xe2c18480f701fa 0x1cc4390898f1396 0x9bc3d687a30f56) (w 0x106c1d3842106be 0x171410583a9082e 0x19f42f78e5484df 0x3b22217c20b074e))))) (q (q (q (q (w 0x10bc3de87a51b76 0xe9c4f082c10eaa 0x192c2fa442f8416 0x171a2d8c26f0f06) (w 0x10bc1b188450262 0xf6c48885c50b62 0x9be13787830c96 0xf6e04581f502b9)) (q (w 0xb1416087af0eaa 0x1e0c63a87270716 0x3dc08f81250aae 0x17141d483a709aa) (w 0x106c20b826f1b7a 0x10be323820b0842 0x82c21786470819 0xd8c51784d4885f))) (q (q (w 0x9bc6de842f091e 0x105c20d83a70842 0x9be260820b0752 0x494517836b0f05) (w 0xe9c6a1442f8982 0x10be217820b0752 0x1042247c4b30989 0x123c3ad81450a4e)) (q (w 0x52c0a681c11d16 0x105c20d83a70842 0x1b5c323820b0752 0x2eb423989cb0f5a) (w 0x1e3c20787ab0e9e 0x12ce4888759085e 0x93c15c802912e9 0xc0c08080f9162a)))) (q (q (q (w 0xe7c3a983650966 0x2eb43d686fd0e42 0x103c3d5874f00de 0x2444217878f0eb2) (w 0x3dc4af83a0873f 0x13621d0c7831222 0x51409884f519aa 0x123c0da875b108a)) (q (w 0x1e0c1d0814b029a 0xe9c2398bad073e 0x191c1aa820b0752 0x1d3c3d686d700de) (w 0x1d6420787ab1396 0x516488842f0f1e 0x3943d0833d1d15 0xe7e25d875b01d6))) (q (q (w 0x63c26c854d1089 0xe7c0a5862f01ee 0x1eb436b81451c6a 0x24443aa806f081e) (w 0x16a42d385ab0eb2 0xea41d383a50b32 0x108420d826f17be 0x10bc3c7820b082e)) (q (w 0xa9c2ff41458c8e 0x5140c7c5950b1e 0x106c3238601074e 0x101c2ab41458416) (w 0x2c8c1d483a7081a 0x105c20d826f17be 0x9be323820b0842 0x3dc1cfc8cb0cf5)))))) (q (q (q (q (q (w 0xe9c2ba852f09aa 0x190c0a2820b0752 0x1d7a137c26f0f06 0x9bc27743a18c76) (w 0x104448844078ebe 0x101e2db8406881f 0x163c2d9859918c9 0x14f42f788450c8e)) (q (w 0xe9c33d86790a5e 0x24442038e35028a 0x108420d841704de 0x16640c741458416) (w 0x82c20d83a70c02 0x263c0a244078c8e 0x9bc488864f0f46 0x172c3af4145880e))) (q (q (w 0xd361a6841084df 0x63a203cb7906c1 0xe9c30086410b4e 0x311a0c7c20b0836) (w 0x105c20d8145069a 0x63c488820b0842 0x153c0ef80b0831f 0xd362a58d768163)) (q (w 0x5a208c5471aed 0x10be1ef863309e2 0x123e6e084a70655 0xac259c63b12b5) (w 0x151e037871c898b 0x10ce200843314c9 0x1b9c37782630429 0x41407d869b0d4e)))) (q (q (q (w 0x53c0a68041004a 0x167c0378b1304a6 0x18d440840258582 0x1dda10ac00101f7) (w 0x1dda131c1170242 0x5da2a5c079010a 0x1ed4332417780ee 0x73c580454f8e52)) (q (w 0x15d656882528aaf 0xc2a14ac3df0529 0xd425f430b9952 0x16c62f08580806b) (w 0x13722d9c5510fb1 0x26c226ec2c10b3e 0x30d22dac53508ce 0x326c26a84e308ae))) (q (q (w 0x133a2dbc6470946 0x1716323858f08ba 0x4d6297806f0269 0x322e3cf791921) (w 0x2c922e5c5250a26 0x3cea2fac64707be 0x129c25d46078a2e 0x186e2858ce28c1f)) (q (w 0x12641ee80770809 0x190e2d08e948c83 0x36fa142c28517ad 0xcb40c5465383a6) (w 0x199e21383b2865b 0x30d2336c1c30719 0xf643f246738aa2 0x19f628984b88ceb))))) (q (q (q (q (w 0x366a0cec3c50339 0xbc4864683867e 0x143466f815d0972 0x35c2345c1eb0a36) (w 0x46426a46ad836e 0x11442188dd089ab 0xc6457046b589c6 0xefc6ba43198ace)) (q (w 0x153e2a7866c8d7b 0x19b609181190f41 0x3f4a35fcc530e4d 0x1032363c475158a) (w 0x4be64d812f0252 0x2312206c1a917b1 0x29745b446c98c6a 0xc0c33d46cb8ac2))) (q (q (w 0x154c33946e1849e 0x1b8e5a588c28ce7 0x184e2cf82b90c25 0x3742163c2c70d91) (w 0x34431943ef87de 0x12e425d84e70b6e 0xa52068c6470946 0x178460c42958c8e)) (q (w 0x37442f0cc350b6f 0x2d443d080d1052a 0x166c44888c11c9e 0x166442f88b50b42) (w 0xf6435a84008dcb 0x31842b446b597ee 0xee435a88428dcf 0x1b2235ac5990dca)))) (q (q (q (w 0x142c25c46c99ae6 0x128c2fa83ef0dcb 0x1ba600480d087df 0x18cc2ff826d05ed) (w 0xf8c275859719d6 0x191c2518d831aee 0xbdc51e87a085ef 0xbde251885f0dd2)) (q (w 0x128c17b8d671ba1 0x1fdc0da831885ef 0x28f433644eb9122 0x20f445a847309d6) (w 0x14bc2a985ab0b52 0xf7c07b84cf0b8a 0xfbc45d82f71a72 0xbde46086470946))) (q (q (w 0x1b221f7c53d0b59 0xa5430080d1186a 0x16947278b510f42 0x12ea267c85f05ee) (w 0x34625180d1186a 0x180474186351335 0x13ae26782f70b4a 0x178c2c086e91869)) (q (w 0x169414a885f09d6 0x180436444eb85ee 0x9dc5f287028b8b 0x93c45684f30e66) (w 0x8fc2f783d104a2 0x2d9c2c78443044a 0xf8c03783f51d62 0xee43d088b50072))))))) (q (q (q (q (q (q (w 0x1d3c2e283ab078a 0x1e8c3d586fd131e 0x130445e864f0f5a 0x224427585a50c8e) (w 0x9de35a82f7099e 0x19b40688c850841 0x128c42f83c5186a 0x9dc3fb8b090c8e)) (q (w 0x34617b85a5052a 0x9de098864b09b1 0xbde032805f0d41 0x2c22077c0ef0ad1) (w 0x14f45034421878a 0x133e2f18c188887 0xa22275c4790ac9 0x159616781e10152))) (q (q (w 0x171629e81b50acd 0xf642d482a70b29 0x335a153c5ff0c8e 0x169414a45e3810e) (w 0x19b6496867a852b 0xfc41fc803d07a1 0x1ad61f18d4287a3 0x192c17a812b062d)) (q (w 0x14f41b587888d93 0x11d407746ed835e 0x34606886e28ddf 0x31da371c53d1b2d) (w 0x144c7a046f386be 0x1c160e58d188e07 0x2f1a385cc7b050d 0xb3c1a0471982d6)))) (q (q (q (w 0x1c761e28c128e37 0x17fa392c35f0b91 0x16ac77945ff8556 0xcc21d83c68e67) (w 0x48408b875a8067 0x1cde31a89328877 0x193a0bbc48d02ed 0x89478e448d8b42)) (q (w 0x201407188288ea7 0x201410a880e8eb3 0xf0404c8440842b 0x7bc28d8dfc8133) (w 0x19241ee88be83df 0x1d7631b895a8783 0x1dce10f828b0b05 0x12b452647758b52))) (q (q (w 0x34ac6228e0704e6 0x12b6324888f0bda 0x18cc069831f0f61 0x9cc19282ed0c92) (w 0x18cc069831a8f07 0x8ec62186610556 0x12b420c878304da 0x1d7c1768649111e)) (q (w 0x1dd42d483c11eee 0x1dd6155831a895b 0x1e0e324823b1886 0x1e3618f80d31701) (w 0x19243c683250c65 0x1dcc139478d85da 0x1e463c680150476 0x9ca3cac63516c9))))) (q (q (q (q (w 0x1e442c8877316f2 0xbb432480150f1a 0x1543c18a668f1b 0x1e46176823f1106) (w 0x1e443ad802b0eed 0x18d449f47918f1a 0x17f41f288828f43 0x3ddc533823b1886)) (q (w 0x220a3c8c791000e 0xbb4324823f1662 0x2ddc3c8878d04de 0x4a137c20b05da) (w 0x18cc2528c350b62 0xf9402a831b0652 0x339c13982ed0b1a 0x1924137820b188a))) (q (q (w 0x884207458d8bee 0x2b6c1d2440f847e 0x2e8420745b18b0a 0x8fc2d885df0c2a) (w 0x82c3c6858d0b2a 0x30742c0864904de 0x16342ca823f0b62 0x1924137820b0f1a)) (q (w 0xe9c11085b0881f 0x1e342c8858f047e 0x1636324826f0416 0x8843c8c18f0ee1) (w 0x1e0c59947a58b62 0x1e9411f888300aa 0x9bc105878d05da 0x2e8427747838b1a)))) (q (q (q (w 0x16042ef8615095a 0x103c1e08f770772 0x1e34137858d0f06 0x16c460e8b0884df) (w 0x12321e0c26f0f1a 0x103e03785a11a6e 0x22fa1e0c20b0781 0x17b2256c64907c6)) (q (w 0x160c00683370bee 0x13be1d28c1d0786 0x1d6c3b885df0741 0x16142c08221028a) (w 0x1dcc1398aa309de 0x16542c782090476 0xf043c682ed0c92 0x17b2104c26f095a))) (q (q (w 0x18cc11d8ef70cd6 0x3455184a904e6 0x8842c285830786 0xbb43248773074e) (w 0x8241ef84ad0f1a 0x136c6c043a184de 0xf641d0800b040e 0x9bc25683c10412)) (q (w 0x81e31a89588017 0x106419485e90cc1 0x9be31b89568413 0x130a1d0c4a91511) (w 0xf06110800d0786 0xbb43648b771e5d 0x136e31a88f28987 0x162c10586490985)))))) (q (q (q (q (q (w 0x162c10144c38016 0xf0c2c342038016 0xb0462a43c38442 0x248c47888331dc6) (w 0x2f02277c80f1152 0x13222c6c06f15ba 0xa4333873d1d6a 0x25943a78643182a)) (q (w 0x1eb43d187ab0dfa 0x1326160840f0c9e 0x165669d8b8506d9 0xbb440184c911ca) (w 0x132649388f90792 0x1324528843b062d 0x192444e89171262 0x169c2d4859905da))) (q (q (w 0x2c2c5820b0b56 0x3cfc79744c98986 0x375a2d8c2ed14a2 0x20a440288e701ca) (w 0xdb4330834b0056 0xd5410582ed170a 0x107425786330652 0x2cc418b83e501ee)) (q (w 0x16c42d482ed1a76 0x1924005820b0b16 0x18dc27743298986 0x24f4207891886db) (w 0x13221f2c89f100a 0x9bc49743298652 0x2c2d385a50652 0x15409383a68653)))) (q (q (q (w 0x88410f83770636 0x4103431b85da 0x16942d389570652 0xdc455742078016) (w 0x130e1768594895f 0x2c2d282071275 0x248c2a38854840f 0x2e72264c80f1152)) (q (w 0x1cc44c783850582 0x132432787ad0f46 0xbb4189835506f2 0x16ac2d385a90b32) (w 0x162c32485b10792 0x1326103800b0416 0xfd2277c5d30c9d 0x248c03783851b4e))) (q (q (w 0x13be277880f1152 0x20641bec1bf06f9 0x13bc16088a90fea 0x87c14585870756) (w 0x80c1aa831f04e6 0x16a42cc84c91562 0x16c41e485ab0b4e 0x2c105858b0c92)) (q (w 0x18d44554203840e 0x1040df8bea863f 0xa5c11683930006 0x175437586c50c1a) (w 0x161c39a873d0e76 0x305410680290cce 0x1d3c3cc8b151d2a 0x1ea439886d70dfa))))) (q (q (q (q (w 0xeac32787ad0f56 0x24641f282c100de 0x227c4028937127a 0x166417c83010406) (w 0xf242d585a70b52 0x19242d883290962 0x81c005820b0b16 0x23c416e84da8007)) (q (w 0x162c2d384c30006 0xca4258800b0416 0x139c21e800c8007 0x5ca020c71d00a2) (w 0x12f42c385250636 0x10bc27883bf0412 0x4ac6e0848f159e 0x128c3198041074e))) (q (q (w 0xca400183e307be 0x82c17686490b16 0x10659480038016 0x366a0a2c1450ee1) (w 0x1443348203887a 0x11742ff42078e3a 0x8fc26c8597159e 0x512104c6490266)) (q (w 0x18cc10482070082 0x169417686490946 0x1dd2020c0030016 0x192413983610476) (w 0x516001820b05da 0x2e141978407155d 0xc10582ed0c92 0xc942038272840f)))) (q (q (q (w 0xc10582ed170a 0x136a104c64915da 0x932116c8f10896 0x16a4491806f0b32) (w 0x22a42d289570582 0x93600585a70b56 0x69c4a381a51065 0x1cc41c58e911616)) (q (w 0x93434a86790f86 0xc9c45489570582 0x8b42ff845d08a6 0x16641aa82ab155e) (w 0x17bc2d2820b0b56 0xc324823f0b2e 0x69600585a70082 0xc4a116c1b31025))) (q (q (w 0x192411f82ed034a 0x10400585a7042a 0x6960908b6a8083 0x1e42020c2ed0082) (w 0x2c2d2804114a2 0x18dc49740418412 0x2c2d280410413 0x29440d28790842b)) (q (w 0x69600585a505da 0x93619a83470289 0x227214bc04116b1 0x4c448c42ab8c6e) (w 0x52c0d9806f108e 0x1eb436b80f71852 0x18dc472431b8c9e 0x2c2d389f0864b)))))))) (q (q (q (q (q (q (w 0xdb44984327840e 0x1042d4824d12ae 0x169c14b85ab064e 0x93600585a5040e) (w 0xca652a81b315b9 0x8842ba8edf1981 0x93407b8a6d041a 0x16944ab82c10b32)) (q (w 0x203c037820711e2 0x248c2d588a9064e 0x2c2d485a7052e 0xd2419b8144849b) (w 0xca442a4145849a 0x1bc0a280f70262 0xac160880f127a 0x248c4ab88f1064e))) (q (q (w 0x16942d489311152 0x10400585ab0b4e 0x299a14bc24d040e 0xf0411e85970bfa) (w 0x19241d081330f22 0x2c2d2820b05da 0x34ca001c24d0006 0x3dc18d814b0056)) (q (w 0x4ce32787ad0dae 0x8f6401802b1009 0xac072834b1051 0xc6e1a5882681cb) (w 0x24bc4938025037e 0x4cc07288f9122e 0x1eb437e86d705f2 0x227a012c23d0c9e)))) (q (q (q (w 0x112c012889d0056 0x16640d28003004b 0x2c2d585a50b52 0xa5c12682070082) (w 0x4ac08b80248007 0x16942d485990006 0x81c020800b0b56 0xe0a28297049a)) (q (w 0x2132005c21f1271 0x1602012c7e1036e 0x18f449f4041986a 0x4ae31e895a81cb) (w 0x4ce498802b1279 0x133a0a2c2f31419 0x214446441a58772 0xc6c0df89eb0562))) (q (q (w 0xac000887502de 0x24020b7c13d004e 0x265c4244207827a 0x81c0b788e4843f) (w 0xe020b7c0010056 0x10642aa424d83f2 0x36c423d4297882a 0x1d9218dc5df1832)) (q (w 0x16ec2c1411b8236 0xa6c33b43278bbe 0x145c3ff429b8cf6 0x59c0d043298a16) (w 0xd8631b84c48693 0x98a1b6c5190a39 0x153457e4263824a 0xe860ee8ebe8703))))) (q (q (q (q (w 0x19021f2c4a90821 0x12ac26a44078b5e 0xe5624283948823 0x4ba1fdc62707f5) (w 0x390c476412f8c8e 0x10be0ea86a28833 0xdea14fc691053d 0xf2c2da437b884a)) (q (w 0x113615f844c884b 0x92a22ec1cb0d8d 0x16744ac424b8b3e 0x7dc682448f9156) (w 0xedc2db44a98d22 0x164414e80568987 0x138c4f740578c3e 0x2562262c1f70952))) (q (q (w 0x1e42264c9250b36 0x5a40b284cf801a 0x39bc10d881482d3 0x24942d088aa89ab) (w 0x233400188b489b7 0x387c1db837a89cf 0xdee3008675052a 0x2521dbc26716e9)) (q (w 0x2722004c009001e 0x5da007c6470b52 0x9c402b4177813a 0x191c2c782210436) (w 0x15e2d28c191f5e 0x35c2138c5b91639 0x15145a144ef8386 0x126c61e44f18a9a)))) (q (q (q (w 0x111c22286768a3b 0x22ac000889c888b 0x14c429a8508888f 0x72416289ea8a13) (w 0x2c5424e830c8a8b 0x127600188dc861b 0x348a034c0690fd5 0x142c4d045478a36)) (q (w 0x18e44624575894a 0xcbc16a82588b17 0x23fc78c42d58436 0x165e39887248b2b) (w 0x24fa2d3c1df02b9 0x54c07b811f1b96 0x22ac2ab87eb03b6 0x1e8c4b287ad0e62))) (q (q (w 0x1fc2ab87ea8b5f 0x1eb439888ab0b5e 0x16c65a5875c8b5f 0x119424c80691905) (w 0x16d6043882e80d3 0x24242dbc11716f9 0x140c39882828ba7 0x3bc29a85310f5a)) (q (w 0x71c23985ad0c9e 0x23744848b7c8a63 0x215c47982c50f6e 0x5742d38e09034e) (w 0x23fc3f58f1902b2 0x2372162c95907b6 0x382c4798531199a 0x249426482c51292)))))) (q (q (q (q (w 0x16c4499891312a6 0x2372162c95912b6 0x18c426b43db8ba6 0x374c4ae44d7920e) (w 0x135c6e488570a63 0x21bc6a588f307b6 0xb162d88933058a 0x20d41ed853111e5)) (q (w 0x165470443db90ae 0xb3415d44d79c16 0x21410c890705de 0x223c26b83db1b92) (w 0x9a416285b11266 0x23dc16242bb906a 0x9ca134c83504d2 0x1aac5c28323076e))) (q (q (w 0x382a162c4a705e2 0x24cc15d82691a8a 0x17e44ac42698b62 0x11c49282af0b5a) (w 0x215c29c804b00f6 0x1d7c6be8092808f 0x30c41cb838f008e 0x25242d8893316ee)) (q (w 0x7cc0d381591a8a 0x1b2a023c15703ba 0x1ec49284db1c66 0x12e43af83ab09ea) (w 0x18c41788b970976 0x1fac42b8539008e 0x5640d381f303ba 0x22ac2d8893302ae)))) (q (q (w 0x12f2023cd451292 0xfe42af83ab09ea 0x193c3d5874f1396 0x11e13480468577) (w 0x256c2b5839b02ad 0x11e2d88933008e 0xb364ad839b0ad5 0x5441dc8471097d)) (w 0x11c0ee88570a72 0x7dc4a485b11266 0x71f 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139102516093015),(1,1499317),(2,207993875794555023565875363844),(4,900812294652584073),(5,139101375733933),(6,119860593524869),(7,14430052518),(8,77379554490089513994674321),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(15,102266125492391),(17,227055661408278),(18,8264852992934283845665),(19,139100301754455),(21,16979255381),(24,34155733495842075348115488),(25,116561655931021),(26,120960574595205),(31,60479448473670),(32,1062977070039736526),(34,9482765956958927716392),(35,623980117149052064754272534615),(36,1107999321075605670),(38,1044949476249731207),(39,4464580493531110891545),(40,129756667748485),(43,72846562344928217310609589),(44,36574175475913289959284768),(46,1139509671972495385),(48,8276094662233603991441753449431069),(49,10330361346456203501573),(52,343044673089200288301024172719109447032852),(53,9150485859658302169097),(56,178283314408939000453610389508),(62,117112150016197),(68,14647106643980540108804),(76,71334740884036637108084869),(79,1157564208629350464),(82,9961593115210722435078),(87,13577884560991651110985),(88,8301967165713808564359),(89,122113314206249757130022944),(90,12986944727638283395101),(94,277330607474187983474303238160),(98,72845344589573134576918664),(100,1139543211977121961),(102,139100301295703),(103,1153060607929049303),(104,118211795648564),(106,1491011),(110,168797668150216573936684183442075429158916),(111,1080973873006977129),(114,138552827101237),(116,13023815693936053395461),(119,4464580493531446640672),(120,4169401060404111065105),(121,1396163716931985415),(122,10330559509787811454981),(125,138548666638360),(127,10330568511489306730504),(129,124830741279992131615383577),(136,1139521218791415944),(137,212945636025492529259076435972),(141,720663361822531719),(149,138555109081141),(151,999917325649174660),(153,1139547059529613432),(154,513186687438883620103046252620795215085593),(155,421967749017621098016838501415330152333316),(156,1860034479222349849),(159,99136086532888357612363801),(161,58492684702407144246499531251719020567),(162,860288146155643045),(163,10330568516987066195975),(173,9076870068534125379784),(175,40047537162667575893057693577821429896),(180,72543150154257864512987270),(182,139103321989303),(183,76473450434645265754808345),(184,60452489807400287828230276),(187,61964864567030738534408327),(194,4464580475937246928925),(199,80273342496881),(200,508942495712092182),(201,1076465876877131958),(202,9150400296213184782399),(203,819747495520755752),(206,7859051652060552429701),(207,1697904892637011993),(210,132505446981805),(216,5132063712366074191956375471661081),(220,4464580488032076357657),(232,911223011752229737491532685329),(235,9445602249538486378641),(247,9445746392766927315089),(253,711647910324084761),(256,812155164550547053439955288072),(257,138554573168861),(258,548888),(259,139101173637145),(260,131955623403632),(261,163),(265,7181353014),(266,100617461637232),(271,954849988260298807),(273,810742502202318980),(276,2150098843603716459575852614696964),(277,1324083581899038726),(278,5829873724570430832665),(282,1157564208025862312),(286,1139528367697231896),(288,819750800968704134),(290,188022595969046),(292,13909889920022704799799),(293,65804249997893968256935446047940362281),(294,9445746393866841890961),(305,824242854582845526),(306,1806001728584532012),(308,76169005118270430065426519),(309,8302021238599640678559),(311,136355548889173),(312,136905372737751),(313,102266259734690),(314,1540284404713578521),(315,8191322758108935544991),(316,8302025738897511932049),(317,111225344864155832655675433),(320,76171182140357687318487176),(321,53171412006152339592386521244270780448),(322,108312969576589),(323,8032705744873831707113114852130845),(324,62871669684264296399380622),(326,130302598054029),(328,4464580457792821952520),(329,12986944728737795022865),(330,16174997711),(331,123160269340877),(332,864786794288775220),(333,25636356143),(335,8892344059559182352543),(338,1107991073731813526),(339,1080995316638531785),(341,116559507824680),(345,1441187618040913952),(349,4320673216968149063026932548444168),(350,9076811512392852299977),(354,623986162184091102460645654675),(355,117659824758836),(358,76170185817991282965839992),(361,1139534415212847257),(362,8560158544446459527330),(363,544992733878812703),(364,96725429056282854917668884),(366,9335016377178527531072),(372,9335174021313668497461),(373,1819512527936544812),(379,14647043593583743614985),(386,19647332212727234408218646),(387,1139534415145738326),(389,31434100636496944452255752),(390,2292093043198753985496359578574870),(391,47833118335007),(392,104465886920854),(394,1116972980930379861),(396,240188780329932554224498057238),(397,1139543211708678344),(398,229252335624218),(399,138549740380200),(400,1139543211977121952),(402,116561118437440),(403,139104395796644),(404,9150598491986426708088),(405,135254024609947),(406,623988277804270929959900651660),(408,9150346253019401756792),(412,110514207752328),(416,106114550349981),(420,67102393593621030745907342),(422,9076811512392852299911),(423,136351656353846),(424,110512261300377),(427,136351522136116),(429,1139547610023649473),(432,16643711061),(435,29319919473864323361013789),(438,1139534415615606868),(439,869299742987010207),(441,14228553849),(443,860288145685758111),(445,132506252402889),(446,4464580475937246912537),(448,1013428127954034847),(449,257513593465923039462999457809),(452,136353669906485),(455,5111664930353362912631069491560535),(456,12987016787980898795549),(457,14906410425567597305888),(458,76472860107361394892087380),(463,51681207705622),(464,869287647486615687),(465,1720437186572705854),(466,887298196832829572),(467,896305396087570564),(468,950348591616016516),(470,549703412597462412191520178318),(472,32039854985043498058162180),(473,1459212463857246212),(477,1116972980930379829),(480,1139530566318071941),(481,129756130877573),(483,954875284611965060),(487,35737819152406),(488,812187197062818173496804843588),(498,1108009218089869447),(500,9298167936577825177756),(501,1139516821415936159),(503,4464621025926817513503),(509,9335183037306198368418),(510,47833118146591),(511,127557644492933),(515,1085478024269406343),(518,10330424396301230874632),(519,4464440867097980248089),(520,1108003719121936531),(521,15053020595190753755202),(523,923326993851793540),(524,135252212621462),(525,932334193106534532),(527,12987016787982040137801),(528,14430150789),(529,106113409425558),(530,3579060206902842753046),(533,12101532537847171063878),(534,871608923411475771952847912968),(535,549700692145365843257385468049),(537,9298240004617022259396),(538,4868332964281059952614886513688712),(541,7822243730107432730708),(543,15973671113),(545,3579082725449527459871),(546,25636249679),(547,6198664521646495924264),(548,1139528367697477686),(549,1139528366354800704),(550,2398355975300804952081),(554,136905372737719),(556,495226796502223161188068409476),(558,29319845655362828647956497),(559,1441187617638129681),(560,1139533859148005463),(571,1335416),(573,16980517028),(582,206716306792489),(583,9298239969427482157161),(590,138550612820022),(596,8892344075503443386521),(598,127557778727047),(599,869299743725363362),(601,138555109081173),(602,4464580493529634553887),(609,16174915785),(610,77380144799410121357140121),(612,9298239987019668201577),(614,12618009843414642122777),(615,8855419053362740609158),(616,500916415587240220985275169935878724730926),(617,1335348),(618,8560244123285545361540),(621,9298059825442387337321),(622,279807697917532493240246542368),(624,1891562427138105370),(626,262472608284849956900842233900),(627,109955995058228),(629,106389641527148872808505361),(631,11806208975237504278545),(632,9445746393866707402911),(633,210014103363639),(635,139104395894985),(638,12987016787981436035104),(643,2150173130585465956269840052797468),(644,20605184110273266148139825678458044444),(646,123709353918621),(650,9335169515514481582200),(654,72846082454832482526281868),(656,1139534415614607388),(660,1139523419156750481),(674,11806425149669824995345),(675,1013427027636887685),(676,9445746396066402181280),(677,7895967656007152246870),(679,37782916774043986040168465),(683,1441205211434917905),(690,62871669760833736603304081),(693,140754200207541),(695,123709488275613),(698,123709756711113),(709,138550545711225),(710,34154847921504553695125526),(714,9297974257601169399932),(715,15975317252734145863697),(723,123705729687688),(726,4464621025928227135520),(727,7647092393137230759040396701737025),(728,16912449621),(729,1108005919286091926),(730,9298064320797154025596),(731,76169078833186380677349430),(738,1585320400517324825),(739,9076843028242515689623),(740,11806353092076256960529),(741,995412629462950021),(743,1441187617906696224),(744,589329579607391381585192493064),(749,37222724788103240020365959704943403144),(750,5192923327529446779852951718699158),(752,1085487371259592909),(753,7785431311701242953865),(755,1697919186288230441),(758,1135039063399170220),(762,123709488251087),(765,84628386433217747979804692),(769,84628386433217748785111057),(771,9445818456958840709280),(772,1860034479222349855),(775,14295793811),(776,9445872500154704765134),(777,111225344855139287552073769),(781,123709756711108),(784,1139542654636687388),(791,4464440851152645595156),(808,257515709381291294091886379016),(809,8191345248066774179987),(811,136904768397476),(814,9445746396615620960409),(822,1720576275800375374),(825,1004420928699408543),(830,120410819149981),(833,1080994216388599989),(837,1013427025019642009),(845,1751936540138848260),(846,1396146123605008409),(847,1769950938648330244),(848,1787965337157812228),(850,1878015339741216787),(851,1823994134176776196),(852,1842008532686258180),(853,945855437886111891),(854,11806208975237504294929),(855,3579082729298489376800),(856,3547445),(857,227052842434582),(858,118211594076295),(859,3318031),(860,3481873),(861,3547409),(862,15101239501),(863,176477925023799),(864,139092516306972),(865,139102651064477),(868,118209782268051),(872,3449113),(874,3514649),(875,3547417),(878,3416349),(880,7748613360533734592657328120717320),(881,1585320401322631193),(882,123709756711122),(883,29319845686869884097708052),(884,986406530189639827),(886,436899745081057309),(887,36573843403009610410622993),(888,3350823),(889,4464580493529634496537),(890,3210026233039891406856),(891,3449129),(892,3481897),(893,6287809447624055307756440889163798),(894,3547433),(895,14352044320389790793794),(896,14499618272979467206722),(897,8080633258977015341196),(898,10330613570575056158737),(899,1819512527466643500),(900,1842030525603495980),(901,8032705744873831626048321559461917),(903,3416373),(904,3449141),(906,65894242622850078675615876),(907,99136086640987943144570948),(908,986406527840805011),(909,869292045734486161),(910,120960709206149),(912,3547447),(913,14942340130748496445506),(920,3547457),(921,16979959977),(923,138552693170260),(924,20871757886),(927,1765458338164301830),(928,1139543209829343394),(929,139104932864215),(933,3449161),(934,3481929),(935,3514697),(937,135255500382247),(938,756685010740740136),(939,14610298737421724516418),(940,7895909108658213396501),(941,954843394345042004),(943,1134987379439861884),(944,1747442840008957956),(945,2793793),(948,3449175),(950,596749970605233053198351302801),(955,963850593599782998),(959,12986944719391476154397),(960,3023159),(964,436900847075967008),(967,684627416702812184),(968,131951194325124),(970,16644735101),(971,3121521),(972,3481969),(973,1008886589873487968),(975,4219253766397522424581977686638737),(976,138552827387990),(978,72544109425494189019381894),(979,2629913),(983,657604719426961424),(986,3416445),(988,34156213156235533949059120),(997,170981440626743),(1016,139103322169557),(1022,138554573168781),(1023,1117012568181407864),(1035,8892393620597372215441),(1040,702645111263600673),(1041,7268841412844082880644),(1046,8892168410377017901201),(1051,16577372324),(1057,120960709206217),(1058,711649014467035166),(1068,12986944727637813633041),(1083,118210990121107),(1090,1153045214430617760),(1092,100617260753055),(1094,175926222782495),(1106,10330469431197724491796),(1131,4169432582853663203336),(1135,4464440864348798525472),(1149,12148048019),(1150,1107986125593714823),(1151,12148088979),(1157,1108016365787668655),(1160,1116972980930379896),(1162,990909026882601092),(1167,210013029621815),(1185,59847953106111429574983815),(1199,1107989974220185750),(1202,3383639),(1203,968373436022988947),(1204,3383607),(1206,154485544902678),(1207,3136194219649335025689),(1208,210013230915615),(1209,170427993677865),(1211,130857454428326),(1213,1153060609606951132),(1214,1153060609002791125),(1215,72845455265533977341075592),(1218,23019110462),(1223,3383679),(1224,7822108621017824526366),(1225,175926222970928),(1227,5838921759),(1230,1067469668241768532),(1232,120960574963913),(1233,9297884160865784561694),(1234,1013397337601654920),(1237,9150310206077084893214),(1239,277332120402534598015944507438),(1240,29319919505397767626555414),(1241,869295344940499094),(1242,4058720597062372016160),(1244,2040009),(1246,51681409089568),(1247,3416405),(1253,3514721),(1254,2892097),(1255,1445708813008764960),(1261,1139534415213011140),(1262,210013029670967),(1265,292764214429458454),(1266,57429843203460139597349006),(1268,117111747322013),(1269,1441187618577842208),(1279,16711868585),(1280,14765711573),(1285,1044947826982305928),(1294,21542936680),(1295,9445872508952140120272),(1298,77380587593332630712877218),(1299,227055460081686),(1300,3579091739247999451158),(1302,106113409425544),(1303,689133764974657566),(1305,436896997979717654),(1306,3210026236889792774169),(1309,98967322140813),(1312,227053513662502),(1316,554661822473859659052858130574),(1319,188022998622278),(1320,12282404997),(1321,711652310518341665),(1324,1441205211434975263),(1327,279805884528888644087987830792),(1329,51681207705638),(1330,1135039063063625924),(1331,139100369043618),(1332,31435539689723368883929156),(1333,1080973869852729385),(1334,12282405028),(1335,1139531116677685405),(1338,139099899183261),(1339,23690199102),(1340,549703412597448901392638066830),(1343,3514711),(1345,115465034454120277624938558),(1347,51681409032230),(1349,116558433525784),(1351,194068164886560),(1352,3579091739246523301920),(1353,12987016787981905764384),(1354,1544788004811014176),(1356,279803768724151286813908172808),(1360,117658348167263),(1361,1108005919286321330),(1363,9335047913926496157736),(1367,106115020210338),(1368,99517480583325),(1374,1139547058119573532),(1377,756683907134595081),(1379,29319845686869884097691656),(1380,139103791587492),(1382,864776896871931929),(1386,10330424401798990340103),(1387,8302025743298779676831),(1389,127557644353669),(1392,10330505466592283009046),(1393,1855536378965319712),(1394,72845455256526777146785932),(1395,14765695109),(1396,6510092319),(1397,963862685744357416),(1399,7859114703555652665491),(1401,8855139752659871146012),(1409,9298023809293577765020),(1412,14430150852),(1415,9445818464106941358256),(1419,1265564827443978265),(1420,77378373754332164943773841),(1421,139104932864213),(1423,16712081633),(1425,136904298913985),(1427,1108009218089869510),(1430,1135013221117575292),(1434,76471679290495813583904793),(1435,1441205211435089949),(1437,815249399827603589),(1442,9445818456958974943392),(1444,14294949957),(1445,249),(1447,9445602259984048185489),(1449,1153060607123661005),(1451,138552693194873),(1452,16913170553),(1453,135255500595335),(1454,127554355798149),(1455,636364051456536852373513052296),(1458,136353669947512),(1459,132505581174950),(1460,99135754491495030840434705),(1462,1116979577060253751),(1464,5030552625516973389041000359534712),(1467,12148162693),(1469,1107986125795221654),(1471,104465887019183),(1472,104465887043734),(1473,1044949476249239687),(1474,12148162733),(1478,14295908553),(1480,139103322153170),(1481,139101174349986),(1483,117112082342021),(1484,1860039978256883737),(1485,7896021713497137275014),(1487,1121500773102297238),(1489,136905372737737),(1493,106389641527147772022104089),(1495,27808430103891370167140360),(1496,3579051193653321211912),(1497,869296994543485073),(1498,14647012062339038109700),(1499,954849988058800183),(1500,210013231210558),(1508,9150454357554480742416),(1509,436899197338763296),(1510,1396149973036507155),(1511,968380035039142047),(1513,1585320401255530525),(1515,108313439338637),(1517,9150589481488032718968),(1519,981897982156210240),(1522,25635987503),(1523,9298240004617022251172),(1524,12987016787981905879113),(1526,1396149973036556313),(1527,170427993546777),(1528,968387732626989206),(1529,2271892346101135253292025345753104),(1531,122060220833993),(1533,139104261415079),(1534,9298127387684947132540),(1535,106115019800604),(1537,14161453220),(1543,4464580457792821968904),(1545,120960709206212),(1546,99135754491495030974652441),(1548,16175169732),(1550,108312969494662),(1551,10330505466592283009044),(1552,1585320401322639391),(1553,120960709206085),(1555,968378385771700374),(1556,4464580457792821968916),(1557,257506036793989630105254789128),(1558,76473708544946556232785945),(1560,106115020210300),(1562,119861063303365),(1563,9298167939327208341660),(1564,72845418376549429549342860),(1570,132506721902767),(1576,154485746286624),(1579,227053312335894),(1582,257515709381282286892631638024),(1586,20871848040),(1587,154485074944022),(1588,170980568129567),(1589,5111763974927156791759565879345288),(1590,2398355975300804935697),(1593,170428664832022),(1595,4464580493529634553881),(1596,14942340134597927993410),(1597,14610298741271156064322),(1599,12987070831177568362525),(1603,77379074744117759553290256),(1605,108312164221061),(1607,9076766473647598149791),(1609,1044949476249747589),(1612,138555311235258),(1613,999917325649100932),(1619,53198639737299335484866695),(1623,10330505461644010897415),(1626,7674638256168252850309),(1629,515044718053547161499015979150),(1634,110511657263237),(1636,139103322153156),(1637,9335137974922383736992),(1640,87971199066245),(1641,57430433512784046031290513),(1644,720663361822457991),(1645,87421443252359),(1647,10738671751),(1648,141300197433479),(1649,120960977641668),(1651,132506721886381),(1654,12986944724889504325663),(1655,720660063086321797),(1656,52896666541324006669254792),(1658,14765695177),(1663,99136086640974748669124625),(1665,4612122917624860639254),(1668,1540278906014588953),(1669,92919471218821),(1671,11806208971389683367967),(1673,12544222866020157857817),(1674,14765695123),(1675,436896996973273110),(1678,66525352976425),(1679,7859249834636969386117),(1681,120960574890117),(1685,135256105148617),(1686,1441205211435032605),(1687,1139548160853287132),(1690,1044949476652425412),(1692,1108003719927685270),(1699,262470492037476332793527459884),(1700,106113543643286),(1703,74357498163937627029700742),(1707,9150490359409638965264),(1709,29319919527907518419558425),(1711,905310946544763025),(1714,11843246591219194896409),(1715,14295908557),(1716,8892393620597372223663),(1718,292768064330792982),(1725,10921089541962360733732),(1726,14295834771),(1727,9076798001593969795207),(1731,1720428389808480311),(1732,14430150857),(1735,118211795820694),(1741,138554573168844),(1742,1139516819871432732),(1743,1108007568822427783),(1746,16712122537),(1748,111225344864159681416273961),(1749,139104395632809),(1753,210014103412791),(1756,711647912471830561),(1757,206716307120201),(1760,959366236768223379),(1764,9297875169613139968124),(1765,188022998622230),(1769,176477455261727),(1774,128107400544421),(1778,9335169515514951745656),(1787,9445818456959444590737),(1789,210014103674967),(1795,1135026966690889852),(1796,123708011389064),(1797,8265100717857529208985),(1798,136349106544656),(1800,711654512695975969),(1804,138553498476640),(1805,136354475253856),(1806,122060220211335),(1810,132504305967273),(1815,8560253137630484152392),(1817,9298059812248247607377),(1820,122113314174702019078856736),(1821,8154384229017440518280),(1823,1153060608667254963),(1830,1108013066111729799),(1832,119687567288493311217205314),(1833,135255902707751),(1835,10738671639),(1838,981897982156013608),(1840,238048629882912),(1841,135255904026759),(1846,725163654659670032),(1847,13154820265),(1849,14295908445),(1850,53199193144132843315757192),(1858,1540282755446136851),(1860,118210453299353),(1867,119989097659022580941733892),(1871,9298172442926566744188),(1872,8215069155850231684807248299835396),(1873,119988581118654520838250505),(1877,959367336615452819),(1878,74959046177398833338679416),(1881,1441214007528112169),(1884,1008912431550791776),(1886,7416460411876467294344),(1891,8264965591174996852832),(1894,92919739515015),(1897,1157557610485874752),(1901,123707340349593),(1903,9150409306713055330424),(1904,1108017465299157158),(1905,9150287705672744869909),(1906,123705595469974),(1907,14295834788),(1914,9150301217023463555192),(1915,1108018015054979238),(1916,9150598490336890331256),(1917,12101681162681919782980),(1919,9150598493085333971064),(1923,436896996973273113),(1925,9150337241971252297848),(1931,132505044328614),(1932,9297920205609078169724),(1937,138550679609398),(1938,138553498271829),(1939,1013431426018943123),(1945,12987016787981905371153),(1948,1116992773750194263),(1956,4169401061503622692881),(1961,9150661540731674001528),(1965,99135754568056224639754248),(1966,12987016787982039916561),(1967,963883583378350223),(1973,391830211957825556),(1976,9150287688079015387221),(1977,84628017435285879810891796),(1979,127556839186565),(1983,1008906378532282399),(1991,127555631194287),(1999,9445818463007429484711),(2001,8264843959344669401113),(2004,549700692145365843807275499662),(2007,16175169700),(2020,111225344837133135849709616),(2022,1265559328208117785),(2025,10330505479785952739345)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2600730 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1de45b48b490ac1 0x131c3b589650e9a 0xe3c49284db1c66 0x1fac42b8539059a) (w 0x7dc0f981dd1292 0x22ac2d88933034e 0xb3602380f704d2 0x16b42328d6912b1)) (q (w 0xaee16781af0576 0x30d424280ad0181 0x14e415d40c18a16 0x2f5c2bf80c11292) (w 0x129c30782cf1bba 0x2cec3af8093122a 0x223c0c68b9b05fe 0x136c02388350982))) (q (q (w 0x30c466f892504d2 0x16c2d889330676 0x2cea060c2cd02ba 0x372415dcb970c62) (w 0x5740608857059f 0xb3402385b11266 0xe3e2db88dc8183 0x35f46628cdf0ebd)) (q (w 0xede5a5895a872f 0x24cc16683970182 0xd740c240c18b62 0x55c6e4838f10ae) (w 0x2d2c4ad84db106a 0x1cc42ab418584d2 0x193c03987ad0fd6 0xb1445584db0ebe)))) (q (q (q (w 0xb36479888f04d2 0x159c077842d0a11 0x254c3f58e33039e 0x272c3a789251226) (w 0xf6e26d864f0f56 0x215c238c3630969 0x1d7c25386ab02ca 0x12c426d83db00e6)) (q (w 0xb340bc88f300b6 0x1cc3af42cd8b2a 0x35f43af43db80fe 0x136c1dc84070106) (w 0x2a542664407891e 0x144c41a81c10a6e 0xc67188dd09ea 0x102a266c3c90772))) (q (q (w 0x12642cc83b9080e 0x101e5ab848f09b6 0x381c24cc4a51719 0x35f42da840b08fe) (w 0x1a226bc4c30772 0x144c41a853701c6 0x3b9c11089a1118a 0x381c25284951292)) (q (w 0x16c449984c308fe 0x142658b860280d3 0x1a4111800311ba 0x3b9c24a89490396) (w 0x204420387eb034a 0x22ac2d8893309ae 0x1a62cc848f09b6 0xbcc32f84a50c65))))) (q (q (q (q (w 0x311469582731c0e 0x130c0d2888f0c92 0x101c28487ea834b 0x69446e84d71022) (w 0x136c45585b11266 0x381a179c599091e 0xbcc4a485751a6a 0x24cc1dc84c300d2)) (q (w 0x136c24785990b62 0x363c0d285c680d3 0xbce5ab864707b2 0x123c034893f0b32) (w 0x6941b9406989b6 0xc2a0d2c601042a 0x11fc112840500b6 0x13c4a442159e2e))) (q (q (w 0x8547038575009f 0x130c1068811020a 0x24cc77383b909ae 0x2374179893f0b62) (w 0x69603488ab034a 0x15d44a484cd0b15 0x135c26188111c0e 0xf5449f85b11266)) (q (w 0x162a0d2c1a507b2 0x10f44d084a70f4a 0x24cc1dc858114ca 0x69444783dd0b62) (w 0x24cc1dc8432842b 0x6960d282150c6e 0x1a843548e5100c1 0x4643af4005800a)))) (q (q (q (w 0x287427740618246 0xbce25286e4842b 0x215c3f5835d0705 0x24940d381f511ba) (w 0x1a40c288fd0162 0xd460e83b91156 0xbfc13488f3041a 0x256c447868b0182)) (q (w 0xbcc35e8e071696 0x18c431484bf1a2a 0x2524500893f0972 0x169c16781568617) (w 0x23ca167c94903be 0x18449f80c1030a 0x55c0ae83970576 0x6164a4830b0a36))) (q (q (w 0x374c49f84a30be9 0x23cc3f583630d5a 0x22ac0c281f703ea 0x252417986bd1c0e) (w 0x24fa0c2c2cf10ae 0x24fc25182690bea 0xc2c28d818504d2 0x252417986bd1c0e)) (q (w 0xb3e2ca815c830b 0x302185c35d0969 0x1a418588f3067a 0x24fc42b8b4b12b6) (w 0xaec030838f1b92 0xb3c0c2815702ba 0x5646be85b4859f 0x34540c482c48617)))))) (q (q (q (q (q (w 0x24fc0c48a00858b 0xb141ed81ff0c12 0xdfc1ae83870e4e 0x69c0c2855b111e) (w 0x7fe0ac8857059e 0x30dc04984e31c39 0x280458484a3005e 0x7cc0f48047127e)) (q (w 0x56416781850ab6 0x11c0ff88f2808f 0x3c640ac40478616 0x11c24e41ff91fe) (w 0x29441c7404783fe 0x35b20ffc04711ba 0x69c479835d01ee 0x7fc167804710ae))) (q (q (w 0x2c241e2806083ff 0x7fc51680c1127e 0x11e167804702a2 0x38e405c86b70149) (w 0x1e1439886bb0b92 0xafc4d88567079a 0x38cc29b806d084a 0x1fac4798953124a)) (q (w 0x6340d381851372 0x47446e80f703b6 0x47c49f82691156 0xb3c02381dd03a6) (w 0x1a42d7864e80c3 0x24fc134806112b6 0x74c0c28dc9023e 0xb3c02381dd11e6)))) (q (q (q (w 0x12342d782cc80c3 0x9a445581dd11e6 0x564167804703a6 0x614030830b124a) (w 0x2e5c0168c0280db 0x1b603683b6814b 0x1844478c8b1935 0x128c61b84e31612)) (q (w 0x11c0e981850ab6 0x1b449f8a01059e 0x18639885c8808f 0x11e1db804716ad) (w 0x16c2036c5271825 0x14dc14d40b98c76 0x61616f882c8183 0x1e120ffc5970f85))) (q (q (w 0x7fc6c3406180c2 0x9a62d08c1483ff 0x159a14dc09b15c9 0x2d2c1ab42c588ce) (w 0x22dc06882c6859b 0x3465a588c3059a 0x2aba163c5d90c25 0x18dc49342cd96be)) (q (w 0x6bc22188d0859f 0xd5e3428a1e8617 0x6ec3d687311119 0xe3e55780d086e7) (w 0x3421cbc32f01a1 0x16ac16a43d5867e 0x2cb21edc001111e 0xf6e00083db0466))))) (q (q (q (q (w 0x23741b882ed16fd 0xdc45bf4405965a 0x223c1ba8aae86e3 0x11c4088bed10ae) (w 0x10140348c6506aa 0x12f42d28202880f 0x1d7c1e283ff00a2 0x2ddc101c63105e2)) (q (w 0x6962d481a48867 0xcbc3238c990c65 0x2c642b682cc891f 0x6a44a487eb10ae) (w 0x223c0d381c1037a 0x303c5ff80471022 0x1bc247893f020a 0x129c6be89250012))) (q (q (w 0x11c40884330ebe 0x101403484070406 0x2ecc73a42cd9156 0x6f40d487eb10ae) (w 0x30d2203c88f034e 0x215c0b586471a9e 0x41407e8dc1127e 0xa142038c0f01ee)) (q (w 0x35f425e80090afa 0xc045bb875f094e 0xcbc5ff80471022 0x80c61882ff067a) (w 0x26166840500d2 0x12f42538b770751 0x2403789250772 0x80c0238811111e)))) (q (q (q (w 0x4a004c2cd1156 0x191c6b383e5069a 0x30a2101c4a30012 0x18bc40842858382) (w 0x10b438542cd808e 0x193c3d5874f1396 0xb340708bb5065f 0x1bc48989530382)) (q (w 0x20444a48d89124a 0xcba166cbff008e 0xa1406c80e10d42 0x1bc1668bff0382) (w 0x80c4a48d89124a 0x2044455891312a6 0xe42028069008e 0x1a402742038012))) (q (q (w 0x92a027c0471022 0x364070853f0d42 0xc247b984c706ca 0x1c8436b89650f32) (w 0x235c3d687a30f52 0x215c14f89590c9e 0x414447891312a6 0xa16023881100de)) (q (w 0x1bc1428c6701fd 0x22ac02781a5124a 0x414004803900d2 0x20442028203127e) (w 0x339a004cbff008e 0xd9418e404f8b4a 0x1b5c5da8ae080d3 0x123431787ad01c2))))))) (q (q (q (q (q (q (w 0x3fe03781c1065e 0x24ca0d2c1b507dd 0x18a415242038a02 0xd0438d8e74850b) (w 0x61c6698340859b 0xdd41a0418783aa 0x124c2f28440863b 0xb6c1b78348865f)) (q (w 0x48c35a42db9766 0x5460a882ba8683 0x336205cc02b0171 0x4543c8407b80f6) (w 0x24ca03dc07b022b 0xac79242bb8b62 0x31a45f743499252 0x1b344b48bee869b))) (q (q (w 0x4015892e87cb 0xf5e1eb840087df 0x200a202c63901a1 0x18dc41344078c6e) (w 0x177c3a08624885b 0x1012219c6870b4a 0xf6c0044441979e 0x2042004c93f0576)) (q (w 0x141441343db808e 0x18dc494448f89fe 0x11862308934893b 0x1ccc1fd831b12f5) (w 0xfee34080ce8637 0x63e6918d15031d 0x12d6413802b1051 0x2962263c55309b1)))) (q (q (q (w 0x13360dd853d139e 0x164a1b1c3630705 0x34226bc5f707be 0x6fc2c6433d867a) (w 0x18243bc8cec89b7 0x142608a815689ff 0x36ca298c69f0e7d 0x48c3c84539931e)) (q (w 0x46464d455f9936 0x47c5f8455f8abe 0x15f6252867c8ac3 0x14222c5cb5b1705) (w 0x14260ed8cdb19a2 0x18ca27fc47309fd 0x163632d84a505fa 0x2b8a2cac00d0e29))) (q (q (w 0x9fc05145979732 0x133a13fc0c3017e 0x3c9c28784cf8026 0x5c267450f8a3e) (w 0x62c04b84a0899f 0x26d20b4c00702d2 0xac473418b8be2 0x4c2ca44a191ca)) (q (w 0x144429184ce8a3f 0x169e53b85c48b2b 0x9341ca836d0af1 0x794278424d83f2) (w 0xe5624484ce83cb 0x1d821f2c3e50291 0x146c68a44898dfe 0x16be2eb8d4689e3))))) (q (q (q (q (w 0x3d6a0c2c1851969 0x12da2dac7cf1586 0x15ac06845b7986a 0xdac53b84ea8ad7) (w 0x2d2c31a88a889d7 0x18d431b84468b8f 0x2d2c31b88a88b93 0x176631a84468ba7)) (q (w 0x1d522f4c5c9113d 0x1d041ce45ff8252 0x111c6c4889e8c07 0x171c2588b4b1152) (w 0x184e27a8a008c1b 0x38406e8bb5195d 0xa447518c2881bb 0x110444940dd81ba))) (q (q (w 0x3bc63d850501ba 0x228c44b81c10722 0x20ec239860101be 0x272c3d686d7034a) (w 0x183444d8dbb0f56 0x14cc29d8b4b1152 0xd2c20240dd95d6 0x154c1ef82768523)) (q (w 0x32d404a44418946 0x183415545338186 0x2a4a30fcb4b1152 0xdd43014627966a) (w 0x114301cb9306eb 0x171c4558627114e 0x216c371883b03c2 0x226c2da89cb06fe)))) (q (q (q (w 0x193c3d5874f0c3e 0x171e5a588a90792 0x10ca1bac1e106e9 0xdd441d85c508ca) (w 0x216c45380451726 0x1d3c2da89cb06fe 0x2d2c454864f0f56 0x3742b340459156)) (q (w 0x1142398d9d0382 0x187c44d89cb1156 0x22a41e4864f0f56 0x1162e9889d1696) (w 0x69434981d71075 0x16d42ad885b0c02 0x193c3d5874f0792 0x2d2c454861f1136))) (q (q (w 0x11428288190cc6 0x11140a140dd8b8e 0x37ec06084cb135e 0x228c44b889f15d6) (w 0x1d3c3d1898f12ca 0x30632787ab1396 0x50e380878b0cd9 0x61a0ebc4670aba)) (q (w 0xb3418e80970bfe 0x20ea0c3c1ed10b6 0xfdc02d81870b8a 0x37406083e303ae) (w 0x11428284f91032 0x226c2da85c70856 0x263c3a789cb0c3e 0x22a432787a30f56)))))) (q (q (q (q (q (w 0xf2445188971696 0x3062e5871c808b 0x34463b8003032d 0x22545a588a90c72) (w 0x176444f4045808a 0x61e15588a881bb 0x3720cbc5390f45 0xc7a06ec4b11b12)) (q (w 0x30620ebc4a31722 0xb120f6c5df186a 0x2e7c06842ab8a6a 0xc762a98e5c859b) (w 0xe2a178c2f101a1 0x1e643d687311f92 0x4495431f8f52 0xcfc066437592a6))) (q (q (w 0xcfe19f840487c7 0x6fc1198a750969 0x16743028305088e 0x5bc2c9892f044a) (w 0x36cc23083c90bde 0x29fc3e182751a12 0xd7c184871f0e42 0x198c2cc82070942)) (q (w 0xac08288750982 0x112c5cc83e282df 0x5bc32787a30372 0x924327416f8982) (w 0x6fc07182d88373 0x249c1a580cc840f 0x342124c55b0a9a 0xa4449842758696)))) (q (q (q (w 0x148412485730d02 0x30a2124c17903c6 0xbfc06842d9959a 0xd2e4af80d085ff) (w 0x34219dc33b01a1 0xbb406842198432 0xbf617e80d085db 0x342177c2ef01a1)) (q (w 0xcdc0684335866a 0x86e10d80d0866f 0x88a110c22101a1 0x2ac4068422385f2) (w 0x101653680d087c7 0x342215cb8501a1 0x299c06844339606 0xa9615280d0888b))) (q (q (w 0x342223cb7b01a1 0x2ddc068444b9676 0x128658c80d088cf 0x34225ac8ff01a1) (w 0x2ffc06844f9984e 0x14d65fd80d08a43 0x3422aecc8701a1 0xd1c0684573969e)) (q (w 0x16d64b380d0868f 0x3422e2c6ab01a1 0x382c06845c78cae 0x106620c80d08b97) (w 0x3422e9ceb901a1 0x3af406845d99702 0x181673780d08bff 0x34230fce2501a1))))) (q (q (q (q (w 0x36ac0684627906e 0x19067bb80d08c5f 0x33202ec2f900b9 0x44406840cd85f2) (w 0x8d617c82348223 0x342028c05101a1 0xffc0684195832a 0xa7e14f80d087ff)) (q (w 0xcb2013c2f9004d 0x1a0c068432d85f2 0xbe617c8a3a8c87 0x342257c4af01a1) (w 0x1e9406843c38786 0xf061e080d08caf 0x34226ac4d501a1 0xc068400b8016))) (q (q (w 0x15e02b80d08007 0x34216ac2d501a1 0x300c0684047808e 0x29605280d08cbf) (w 0x3421edc3db01a1 0xa1406840098012 0x5460a880d0850b 0x342027c04f01a1)) (q (w 0x23ec068458d8b1a 0x19865a5893081a3 0xfda333cf391279 0x133a128c2511ca6) (w 0x2a621fbc5130a4a 0x198c072466980de 0x394174893e81cb 0xba666f877681cb)))) (q (q (q (w 0x19d603b8d1f1221 0x5ca1cac47d0729 0xf7432b417389d2 0xe5430785a90802) (w 0xee4300847d8aea 0x222c31e863b1262 0x19f63fe858689d3 0x183c4888221006e)) (q (w 0x15962b2838e8d07 0xbf425e843d0b0d 0x11621dfc3bf0c62 0x1ffc16881dd1872) (w 0x5ac13980a306a6 0x3bd42e2832302ca 0x248a051c9111116 0x10c43ff416b983e))) (q (q (w 0x7dc662432389c6 0x161e31c812a88b3 0x24c22e2c16f0e6d 0xcfc472469f963e) (w 0xcfc33046a386be 0x1aae31a8660867f 0x774662807b02ad 0xa341e180a08d5b)) (q (w 0xdc0f481f30676 0x8846628087077a 0x21e01585b0806f 0x12e428b850b17bd) (w 0x10fa050c4a30bea 0xc46d41e9854e 0xef60d78c20851b 0x22121e1c49b0a65)))))))) (q (q (q (q (q (q (q (w 0x107620a841d0a5a 0x142e2e1821b0b11 0x12d42e5854b1c11 0x98c1858a2e8a5b) (w 0x98e0f9815719a2 0xf141cd8cdf02e1 0x24d449d847304c6 0x12ec2b5868f0d1a)) (q (w 0x14b47398635127a 0xf5449f833d1052 0x33842b541719232 0x119c3bb8635127a) (w 0x24fc0b88631094e 0xfa20b8c8e707aa 0x56470480551c76 0xdc5c687770bc6))) (q (q (w 0x5c41dc8cf51afa 0x239c43c833d07aa 0x1565a5893c806f 0x19520b8c6870c05) (w 0x6dc1b142638c4e 0xd8e0e388288617 0x98c01685bf0125 0x98e32c815d19be)) (q (w 0x146466f8ae71229 0x14ce1788aee8a5b 0x16264258777145e 0x1624110807f0339) (w 0x6ec3ef884b0236 0x1a2c49a8037039e 0x152c0ae419d90f2 0x6744144589896a)))) (q (q (q (w 0x24620cec037035a 0x23445c6835d11be 0x15401b84050cbe 0xba66be82e886bb) (w 0x1e82238c47100a9 0x168423889350a5a 0x15443c82e91232 0xba62c4889f006e)) (q (w 0x227c174822106b9 0xfa20cec19d0b12 0x24641dc84f70986 0x94c2ce85a11276) (w 0x155c15f872b0dee 0x76c02d89350fbe 0x55c0ac81df03a6 0x8845178055006e))) (q (q (w 0x24d2129c84b041a 0x69c0ef84f50dde 0x336c3ef81570972 0x16844258a2f0eee) (w 0x1e82174c0551232 0xf1402884bd0ce2 0xbfc5c682f105d2 0x94e02a82530cbe)) (q (w 0x187c14586710bd9 0x197c1e28051097a 0xba610d82ff077e 0x152c1748a2f02b1) (w 0x94e129889f096a 0xba42a58ecd0eed 0xd72174c21b096a 0x227c129819d034e))))) (q (q (q (q (w 0xc2c3ef435d85d2 0x1684238893503ea 0x94c0ce8055006e 0xd7410682e9113e) (w 0x23f44f188d083eb 0x1dda174c15901ee 0x178c41482e90442 0x33d45c681890c52)) (q (w 0xbf40fa89191afa 0x67401b887906ba 0xde02a82cf04a6 0x102a07fc5a101fd) (w 0x35f410585e30b52 0x113c19c41898772 0x62467a84310a3e 0xee410584a50bc6))) (q (q (w 0x1020c4cb8d1afa 0x161a0cec52b0bbe 0xf5a0facb4b09ee 0x106a110c01308fe) (w 0x15f428f82210c82 0x16ec10589e9171a 0x94e1dc81f50c1e 0x100425b84950339)) (q (w 0xe9c20b841b0752 0xee430785bb0416 0x122c026419d84a6 0x19041dc819d0442) (w 0x67624c85bb03ea 0x7d625384a50a3d 0x1a52110c4611c31 0x7bc13c84cf0a52)))) (q (q (q (w 0x1fa442a85750a36 0x7240d989471066 0x67447881cd037e 0x7be0d38189101e) (w 0x13c448885a90099 0x15d41ca83b90a8e 0x19f2026c19d128e 0x1a0c05f82e105f2)) (q (w 0xee40038083196a 0x7bc1bf81b1034e 0x2ac0ce8575072a 0x1fa44a38cf50652) (w 0x20cc0d48855037a 0x1e0c4880f009a 0x9fc03b8d7d0f21 0x145c19480ab000e))) (q (q (w 0x6f442a87e919ea 0xe5402688330352 0x203c0ce89470aea 0x100a003c1a70312) (w 0x2dc416d84570cea 0x7d2026c4810156 0xfdc25b818f02ee 0xee41058d7d009a)) (q (w 0x7bc0d3819d12ae 0x6d442a81cb0fd2 0x203c00381c11066 0x16a453240078312) (w 0xee425f89e90a4e 0x1744ad404d833a 0x1de0c4880f0c7a 0xb0c05d81811e65)))))) (q (q (q (q (q (w 0x1e4404187e908f2 0x51c36986b91afa 0x12c41c880050072 0x16c003894f121e) (w 0x36403b819d12ae 0x203c026883301c2 0x414146404d8312 0x1e1436b814d0107)) (q (w 0x203c02d8007009a 0x1b32026c0770312 0x16c026814f0206 0xc0038189101e) (w 0x86c2c2404d80ee 0x1dc026860d0b86 0x362449e404d8772 0x256a026c04d00ef))) (q (q (w 0x255c1dc8cc909d2 0x1360268947033a 0x18c1c880d90009 0x1636687790bf6) (w 0x129c4d0843d0c85 0x2e640024063833a 0x282c53282751066 0x18c488803907ba)) (q (w 0x12c42d486410b02 0x253c407890f0772 0x62400188db000e 0x13410585ff1152) (w 0x1603b819d12ae 0x82c002847d128d 0x11f2002c19d0772 0xe60ce83b90416)))) (q (q (q (w 0x33d427a80070d5d 0x255c00288f10582 0x1dc01c8947033a 0x44421e8280800b) (w 0x1445485c30a16 0x1340ce83b919ea 0x1e4ad863d000b 0x210c6f283d30671)) (q (w 0xe6003804d0772 0x1c01c805d1279 0x1e0c4880f000a 0xe614a85e11cb9) (w 0x1aa2026c1d70bd1 0x11d4149403d807a 0xe601c80de80bb 0x227a031c5510639))) (q (q (w 0x22aa01cc5c90072 0x22aa03bc6350522 0x2ee31c863507aa 0x11429782771125) (w 0x166c2d6883b0de6 0xa1a05fc1c1034a 0x53413b82f70a5e 0x224c36b89cb1076)) (q (w 0x1143d687ab06e6 0x225c451864f0de6 0x163423d41038382 0x22ac01c86470223) (w 0x2fc45386390c6a 0x1dc40c80bb112a 0x172444f84a31136 0x8020a3c04d1142))))) (q (q (q (q (w 0x40c0a081130086 0x1eac3a780e101b2 0x1bcc4498441154e 0x227c25180771032) (w 0x193c1b9883b0b92 0x226c05d8895028e 0x22ac44b804d1142 0x8fc4a141038c6a)) (q (w 0x179406380990eaa 0x17c03181130926 0xb6402d80651586 0x40c0a782770262) (w 0x1b5c41d8441154e 0x1143d683731126 0x229c0a3864f0de6 0x70405d8895017e))) (q (q (w 0x172444f84a3112e 0x228444d86351156 0x11603b8819009a 0x2a9c031c6471a71) (w 0x18d445584a31402 0x193c1b9883b023e 0x1143fa804d1142 0x163204cc5c9113e)) (q (w 0x191c23d897d046a 0x22ac2cc80df0072 0xe62e4889f0c6a 0x2ee2e48a01113d) (w 0x15840aa83c91df5 0xef441d811f03ba 0x13d45538b090756 0x22543a789cb0176)))) (q (q (q (w 0xe432780990f56 0x1dc40c80450fea 0x227c02688a11136 0x37431a88ab0b92) (w 0x1160d683fc8073 0x61c01c8b4b1151 0x4624d80108073 0x34b201ccb4b0071)) (q (w 0xac167404d9aca 0xac02a80778962 0x2ee5a5880e8133 0x26aa05fcb4b0265) (w 0x18e449e88331ed6 0x1d640008832818f 0x128c58d80c701c6 0x156c44281f10972))) (q (q (w 0x1a2428c865d06fe 0x45008804818f 0x19740638b1b101e 0x1982063c6890a32) (w 0x31e31c80c70c7e 0x1ffa06ec0cf0c21 0xac34f40df9696 0x18b432d85b68207)) (q (w 0xac1b681031a5e 0x396072893c8207 0xe22081c0c70206 0x1d0c08181418fe2) (w 0x24f2081c6390206 0x37431c80271636 0x24c206ec0c70d12 0x37442a8c2d12de))))))) (q (q (q (q (q (q (w 0x794267414786b6 0x3741c4868907f6 0x2a2c0818147018e 0x392081c63901ba) (w 0xcfc081802b00ee 0x26419f407781ba 0x2e4206ec07705a6 0x3742bc8b5303ea)) (q (w 0xb4c0fb809906da 0xf5434480c700ee 0x32ec056827280ef 0x77c1904099882a) (w 0x126c2d28624815b 0xfbc4ce87dd0d0a 0x198c15882c1057e 0x1dc01582dd0002))) (q (q (w 0xac1af82dc818f 0x1cc4063838500ee 0xac16e848d0f5a 0x1a8c1c240c780ee) (w 0x193c3d687310002 0x37603b802b05ba 0x166c1f786850635 0xac000887507ce)) (q (w 0x1814017826081cb 0x16ac06684d50436 0xf9c2ad80dd0562 0x31c01c80e50002) (w 0x12fc4118284818f 0xd620284b9006a 0x3760da80fd07c9 0xe404080751221)))) (q (q (q (w 0x3ec000823c8103 0x18d440740e58982 0x40e203880e81f7 0xfe41f8801d0079) (w 0xe5c00f82d4803b 0x80c41a401f8b56 0x3dc4330403d891e 0x18dc46741479696)) (q (w 0x1f7401587de82ef 0x10e02181128303 0x1dfc0328bb50e15 0x1b544e5814f0292) (w 0x61e39c83088293 0x20143ef8a1d08bd 0xb5c42580ad03c6 0x69c0ce89190b42))) (q (q (w 0x63e167893c815b 0xe20d2c3211696 0xc1c47380c9015a 0x6941678b4b127a) (w 0x16d2056cb4b127a 0xe9419e839702e6 0x3a245848a0109a6 0x138c1ea852a8193)) (q (w 0x56421181f71c3a 0x2c2421b812319be 0xf1406441739402 0x32601b8b0902e6) (w 0x11a0b9c2610071 0x24a40d2c3d50c76 0x6c631b89468353 0x24c20d4c0c90351))))) (q (q (q (q (w 0x1e5402341b58c6a 0x6a459181cb87aa 0xe2064c0c9006e 0x2d2c0d841a9896a) (w 0xf5431a80468363 0x79610d803883af 0x236441886ed10a5 0x7c625784f883df)) (q (w 0x86c2de833104c1 0x4940f84201896a 0x7c666887e8824b 0x141474486ed10a9) (w 0xf5419e80471066 0x32401b812511b6 0x2442064c1d71116 0x32208cc1190246))) (q (q (w 0x3bd40d140c99696 0x13042b28185052e 0x2a41cb833d0192 0x222c2508693071e) (w 0x28a092c3d503ba 0x124c30c81f507fe 0x62408d8125090e 0x1a4c100863b1262)) (q (w 0x156c3f48bc90942 0x222c1cb836f03ba 0x28a2051c3d512b6 0x71428285371cae) (w 0xcf406481dd1066 0xcec05183d512b6 0x20c428281ee8147 0x369401c411b928a)))) (q (q (q (w 0x6165a58946824b 0x21320f7c21f119d 0x141437641f59efe 0x80646d88551066) (w 0x18dc33342038c6a 0x87e10089468437 0xf6550803d0f11 0x15620fac1f50191)) (q (w 0x130409d8d7d083a 0x7dc19e83d50192 0x8d634884c50952 0x8d411ec4d3053d) (w 0x1e446be81ca846b 0x337c22c8157046a 0x1a3c13141cb83ee 0xd440ae808d0396))) (q (q (w 0x1214144408d83ee 0xbcc25d8d67186a 0x86c0f780c88397 0x2ecc25082a90396) (w 0x4ec00a80d3071e 0xe5c19e80c90982 0x7dc0ab8cdf1696 0xb9c0cc839c802b)) (q (w 0x55c00a85091bee 0x130410d401583ee 0x29466f809281a7 0x6d209dc1f71c12) (w 0x5409dc13b06c2 0x2d2c04683d5008e 0x4ec06440158192 0x2345a583d5008e)))))) (q (q (q (q (q (w 0x4ee3488508811b 0x1af42b68099099d 0xbcc03f8073122a 0x4ec06981ef1c12) (w 0xe64348820b011a 0xcf40648b4b002a 0x560fb83970676 0x5419d820b003d)) (q (w 0x20ac0d587e0802b 0x215200fce11109a 0x18d446d80a30886 0x11c2828479038a) (w 0xf540238e0d07aa 0x1cc31a883280e7 0x11c19e86ab0ad6 0x15ac70d407387aa))) (q (q (w 0xf5402380731252 0xf5402380150c76 0xcf45a5820280e7 0x82c2b983d5008e) (w 0x15740d7803c811b 0x2340fa4099904e 0x5410580730ae6 0x236260809880e7)) (q (w 0xd54046856b0405 0x134c2b984a103ea 0xf54023833d0192 0x6940f980b7002a) (w 0x2660518946811b 0xb44497856b0c6a 0x134c1c7836f073a 0x11c19d81dd034a)))) (q (q (q (w 0x1ce039801507aa 0x11c19e81d7043d 0x28e039801507aa 0x18ec01e8bb7119d) (w 0x28c2b583490982 0x3240468073003e 0x541ea8047067a 0xf600a81f4803f)) (q (w 0x543008b4b0d25 0x802039c3d5003e 0xcf4039811b0d1a 0x7c00a83d5008e) (w 0xf540238635007a 0x5740528092807b 0xe6c356850919be 0x1ce00f868d007a))) (q (q (w 0xf54023863b0d55 0xf40eb809900e6 0x342c08a4073802a 0xe8400f839b1a92) (w 0x2643468073007a 0xf400f801503ae 0x7e662807a802b 0xbb42698371071d)) (q (w 0x1e401c4015802a 0x1ce4ff8038807b 0x1c2203cc25d0071 0xe1c1c68359056e) (w 0x7c4488407b8566 0x208c286843a811b 0x26608b81210032 0x28e0df81ad0fdd))))) (q (q (q (q (w 0x28e051822d0fd9 0x294c42681b3100d 0x20847d18806814b 0x34e31b88488193) (w 0x21140e1807f0f91 0x1fc3e341159026 0x4540d681b70032 0x55c66f815d022e)) (q (w 0x18dc3ee4019834e 0x3b6c00c41158fd2 0x6408e8ee48033 0x4ee0d381568237) (w 0x69c42a81b70119 0x11542258790811b 0x18dc04c415785da 0x4540db80d28133))) (q (q (w 0x23404c807f02a2 0x4ec090811702ae 0x640bc820b034e 0x660d3815d0236) (w 0x2363cd81bb1089 0x2346688db90049 0x69c08e8121022e 0x191420c40198032)) (q (w 0x6409d4025928e 0x20142b784068033 0x640c680a501ca 0x9d442b408d8366) (w 0x2012046c08d0c6a 0x22241f1409981ca 0x23604682ed09a6 0x1f82069c34706ed)))) (q (q (q (w 0x201a08bc7c5039a 0xb3208dc1c9039e 0x734105880f01a6 0x64052808d004a) (w 0xb46788312804b 0xbfc04b837707c6 0x1e3c090c6450856 0x4ee176820b101e)) (q (w 0x21f44a381211d8d 0x4b4093813b039a 0x29408d8117004a 0x23400c81a705da) (w 0x125c2878168804b 0x32d428e84850922 0xf0a052c0a9012e 0x29476f87911746))) (q (q (w 0x49c096822f053a 0x119c76f40a58152 0xde405283130c8a 0x11dc1f140a585da) (w 0x6cc40740a5814a 0x940528b4b10aa 0x9600c808d034e 0x4b409384670f1d)) (q (w 0xbb43e281b70fde 0x1eba052c0250032 0x7ec096812708ce 0xbb401280a50392) (w 0x23400c80ba804b 0x176444580d2814b 0x2940d98b4b10aa 0x203a012c08d004a))))))))) (q (q (q (q (q (q (q (q (w 0x10b2046c833037e 0xd2a052c8290002 0x20d4052864b0262 0x6401280a30c6a) (w 0xe0421640d3837e 0x45c0528432822f 0xdfc17681bf01a6 0x6401280c90146)) (q (w 0x18d422283da81a7 0x2643258131088e 0x9405180d30416 0x2d2c04640998032) (w 0x6600c80250132 0x9624a85bb06ad 0x245a04ccd1d11e9 0x422440a38c6e))) (q (q (w 0x79c67740d391a2 0x46e2148506822f 0xeea090c20b0749 0x48425d41279696) (w 0xe2096c20b0752 0x21c1ba413b8c5e 0x55e228832282a3 0x5ba0b4c4150bc1)) (q (w 0x82c2af41998002 0x6ae0d98d0e834b 0x195a0cacb4b0329 0x33c12641b38416) (w 0x6d619e8564819f 0x4da01ac0150069 0xb2401c41378422 0x6ee1708038836f)))) (q (q (q (w 0xe20e5c2e30071 0x16f401c41d78b82 0x7be2d5803883cf 0xe20f8c5c30071) (w 0xb2c01c41f385ca 0x22e045803883eb 0xe2047c08f0071 0x21401c40918122)) (q (w 0x1d603a8038810b 0xe20fbc2190071 0x8cc01c41fb8462 0x86611c80388407) (w 0xe210dc2370071 0x87401c4217842e 0x87e12a8038843b 0xe2116c2590071))) (q (q (w 0x97c01c422f84ae 0xe612d80388463 0x88a119c2430481 0x90c04942238486) (w 0x25612180948127 0x177c2c085b90629 0x4b43ad87910242 0x12bc1a541218ebe)) (q (w 0x48631a8120825b 0x239211ac1e50b09 0x161211bc8e30312 0x79c11a423983ce) (w 0x9065a58910847f 0x2f9405e41218242 0x1a4270824a817b 0x3840bd80d90d42))))) (q (q (q (q (w 0x1182121c30101aa 0x482126c4c1018e 0x356a016c02d0d92 0xd1447842538a7a) (w 0x7160e281cf1066 0x2a0a121c17f0485 0x289c07b831106aa 0x263c4b286490436)) (q (w 0x95e000891684ab 0x114c2c58c930241 0x191c21f85a9054e 0x87456d425987b2) (w 0x3f40c3425b83de 0x21dc12c40fd86d6 0x75c0f285c6830f 0xc5c0a2823083af))) (q (q (w 0x79420241458622 0x251c260822084bb 0x79c11842219696 0x1d465342318436) (w 0x5160a2807884bf 0x9863a085a51449 0x98e0f382031ded 0x3400980170241)) (q (w 0x1dc0b688ce801b 0xc02b401391ca 0x181c00640178bbe 0x160a13bcb450a92) (w 0x49a10bc5eb042e 0x49e17a803d010a 0x24d2057c0af1239 0x643fc42798442)))) (q (q (q (w 0x22c0ae4019839a 0xa06055800c84ff 0xa163ab85d70cc9 0x57604881eb02b9) (w 0x7e0ef801f1349 0x23e0dd808f02e5 0x190a0ddc1c10721 0x7942c185850872)) (q (w 0x10e46cd428783de 0xa461778aa28513 0x320d5c2c10355 0x27412f42938a22) (w 0x306060800d0242 0x97e0f281e70071 0x3932060c1d50181 0x7dc5fe42198432))) (q (q (w 0x7de17682a505fe 0x12e214bc4a31acd 0x128c1ec84010862 0xa04061429d876a) (w 0x32140c1d5018a 0x7cc0628281090e 0xa7e10581708503 0x3ea2152c20b0bb9)) (q (w 0x121c055829b0aa6 0xa6e10581d50262 0x9ee2f982b504f5 0xa020c5c53b0315) (w 0x1fa402d82a783aa 0x24c2154cfd3029e 0x302159c63f0d86 0x30675581f30536)))))) (q (q (q (q (q (w 0x1ffa15bc53d0b4d 0x524397416982d2 0x24c2161c1c71a5a 0x1afc69642c99402) (w 0xb360f785828597 0x1e120b4c29502d1 0x11cc26642d19cc2 0x184c1c442d38582)) (q (w 0xb5e018895685ab 0x5aa16acb4b05a9 0xe20b5c38b0f4e 0x9047c7821d16ba) (w 0x192c0f784ad1dc2 0x28041c4421d8436 0xb6e0fa8e7485b3 0x236c10e821b0d91))) (q (q (w 0x35fc12d8120843b 0x35fa170c4a30c8e 0x1d3412842e38c8e 0x3dc26342518df2) (w 0x11cc06e86e710aa 0x38c0e082d51246 0x21542758d5685cb 0x323c29781570812)) (q (w 0xb541728bf703e2 0x8741ef84a30c8e 0x251c1c489570b2a 0x4ac16c880f1066) (w 0x4a426c41578566 0x7c414e8bda843b 0x55c095429d97ee 0xace10583ea82af)))) (q (q (q (w 0xb661d780651761 0x188c15780a9093d 0x80c2fc84d7161e 0x27c1598b9303ce) (w 0xabe10581cb06fe 0x55c157829d0711 0x7f403a802c853b 0x86c1188ccb045a)) (q (w 0xb610581e70396 0x215401680dd11b5 0x20cc0718947053a 0xd140958157101e) (w 0x1494289800c805b 0xb6016812a80eb 0x1fa40358475158d 0x30e43ff40dd9246))) (q (q (w 0x8c6003838883fb 0xb0a14ec6c30255 0x38c478890f129e 0x1392157c80f1066) (w 0x81c59b85630efe 0x1b5c387872f0f0a 0xace0e686cf0daa 0x2cdc1c683590179)) (q (w 0x263c3888729040e 0x60c36d86df0dba 0xec03281130196 0x2ba415988a5029e) (w 0x1304071845d039a 0x1804487894f05aa 0xb44788833055e 0x248c0ab8947101e))))) (q (q (q (q (w 0xd7c0e68c508077 0x272c236856880cb 0x2a445da872f18f6 0xd7c0e68d6d070e) (w 0x256c53782a901ce 0x94c42a80650c7a 0x734487894f05aa 0x196491894711e2)) (q (w 0x4ac05eca6f0181 0xb5406e8ae910aa 0x10c1f940c1839a 0x1df436b874b0e0a) (w 0x1ac42c84750f0a 0x13040c680bd0fd2 0x308c46d8923121e 0x2ba442a812b0a4e))) (q (q (w 0xb5406080e701b6 0x19446d894711e2 0x2ebc1d5832e8087 0x14543ff805b013a) (w 0x16cc0ea829b0502 0x256c57488550262 0x24c4075863b01ba 0x23c40e682d50086)) (q (w 0x19446d864b128e 0x203c01681570076 0xb40ce8388805b 0x19a4491402d82ae) (w 0x20cc0e080e3000e 0xb44a3880f05aa 0xd14095403b92ae 0xee47883890076)))) (q (q (q (w 0x73449182d11755 0x255c01d80070582 0xb544078947005a 0x7840b8403b8712) (w 0x1b8c159885511e2 0x1b5c31e878512b6 0x248c06e806f029e 0xb4487894f05aa)) (q (w 0x38c4a381c10076 0x20cc003820b101e 0x9ca016c389053a 0x82c1b7403b8416) (w 0x1961058a748087 0x2e4a04ec20b07c5 0x82c22240bd8416 0x32e105841a8183))) (q (q (w 0x10ba06dc20b06ed 0x82c4d940dd8416 0x39e105812e81c7 0x1d02075c20b0dd1) (w 0x82c48a41138416 0x4c6105868a825f 0x4b20abc20b0369 0x82c01a412d8416)) (q (w 0x5c61058260806b 0xb609581410059 0x128c210811900c5 0xb449882c90b2a) (w 0x3ac12040638c7e 0x25cc3c0827a8233 0x18e031812a8283 0xd040b484210231))))))) (q (q (q (q (q (q (w 0xb431f89310946 0x45c488402d80c6 0x41c350406399b6 0xb6c03241078216) (w 0x17bc128410b812e 0xb65a5802c8233 0x34e20c1c5170019 0x24c2065c0cb0246)) (q (w 0x9c4ad41238172 0xc32013c02d127a 0xad40828369044e 0x9e31e8026836b) (w 0x3d4a0eac1231279 0x25f430e862516a6 0xb4519893c83c3 0xea103c92308e6))) (q (q (w 0x164c56482030666 0x87c0a9420b83de 0x96c10585931dea 0x255a105c1dd03de) (w 0x7143f44207840e 0x96c77a81530116 0x69c4ad8133004e 0x6bc55e41c5805a)) (q (w 0x256c0e281af90aa 0x5f426f8162838b 0x1c1c36c86a70d4a 0x116c7af416384ca) (w 0x714103417d9492 0x247c11441c591e2 0x25944c786b31d0a 0x26141b28162843f)))) (q (q (q (w 0x1de45f48dcb0ece 0x14dc1078211043e 0x289c38641638282 0x14dc1e6816305f6) (w 0x3cc0b182fa841f 0x132c3b787210d62 0x2af20b1c537041e 0x8c3bc8be902fe)) (q (w 0x24f44ad818d02c6 0x248c487894f005a 0x71410388f112ae 0x38e1a180e28047) (w 0x9c01188db023a 0x81c0d7895b11e2 0x4cc003895b11e2 0x782011c02d12b6))) (q (q (w 0x4cc08985df0b4a 0x256c011809f005a 0x2f2011c63d11e2 0x10204fc39d036e) (w 0x17f40d1819b09da 0x27c05e866f055a 0x85c021817d0416 0x21540ee813303de)) (q (w 0x3dc4ad893d021a 0x10601680270ab6 0x3dc02080e311b5 0x18f401188f112b6) (w 0x176c03240418462 0x263c37c86e0813f 0x3b417d870d0e26 0x1d5c04480670422))))) (q (q (q (q (w 0x19e29b850309f6 0xfe2f883cb007d 0x226478834512b5 0x14dc2cf803f00cd) (w 0x253c48780891066 0x104016893d0046 0xc0c6bd403f9246 0x247c09b867b02a6)) (q (w 0x1de439086fd131e 0x50401f841f0f0a 0x167c07b894f0a6e 0x77408480411246) (w 0x24f4011810d10aa 0x255c01388f1005a 0x236c07b80e2807f 0x8c478895b007e))) (q (q (w 0xa7c095403f8c7a 0x43442a802703ba 0x256a020c02d127a 0x3dc31e88f101c6) (w 0x8c01f804111b6 0x34b2011c23111e2 0x1e4201fc1c7139e 0x113c22889430ca6)) (q (w 0x7d410180c3086a 0x2a40ed808b0216 0x15ec485404180ca 0x12f44f2862b1c7e) (w 0x17bc253816501ae 0xb042cf87b900c6 0x149c03280a90082 0x3dc3f4803f1066)))) (q (q (q (w 0x13fc68b8f4910aa 0x14dc013892308e6 0x24f44ad813306be 0xdfc34c8957005a) (w 0x4cc003855b0046 0xb2a01fc02d12b6 0x2a3c02e40418a6e 0x168c5344067839e)) (q (w 0x2a1c11586f10f0e 0xeac0f385930792 0xa8c23284a5097a 0xa3c4bf82a70326) (w 0x194045809f04da 0x14dc03387e903e6 0xfc300835f0602 0x149c68b810f01ee))) (q (q (w 0x20cc0e9895b0266 0x265c42a89230082 0xdfc016893d0ab6 0x11ea033c0270046) (w 0x19408b82670446 0x1fa4030805c8113 0x10441980670112 0x9c4918d1701ee)) (q (w 0x8c1af893d0a6e 0x1c01f802d12b6 0x18f4016895b0266 0x1de40188254800f) (w 0x11cc29b81c70ace 0x1fa4736827e8063 0x9543bc8f5d19da 0x248c49e84730a6e)))))) (q (q (q (q (q (w 0x13b40248554807f 0x8ec05480dd13ca 0x36c03287e902fa 0xa9416b828b039e) (w 0xdfc34c85370a4e 0x21540e9811d0c92 0x156c49e895705a6 0x18f44ad81331246)) (q (w 0x255c0188833007e 0x1c46d8023004e 0xc6016893d1246 0x86c18b81270289) (w 0x215408e864903ce 0x236c018802315d2 0x104a01fc027000e 0x1ec3bf8bd30556))) (q (q (w 0x1260e387270ef2 0x17602e89cd0aad 0x1dfc5e982ab0285 0x1244c781c70a6e) (w 0x19b41e58a4e80c3 0x263c03d87930a6e 0x1843c2873112ca 0x253c01886010092)) (q (w 0x71c491803f121e 0x126016893d0046 0x1d2030c07f1d59 0x3140fe406798d6) (w 0x1ee381832d05be 0x1ea03fc37902bd 0x8c1bf855b00ce 0x29c0b389e480cf)))) (q (q (q (w 0x26c48880db0076 0x1fc0328067012e 0x2e44988eab00c2 0x21543f48e6d023a) (w 0x14dc0138ae900ba 0x24f4491800711b6 0xfc018855b005a 0x8c402488330046)) (q (w 0x8e243879e800f 0xb449e80070199 0x522003cb4b0256 0x9e18080d50382) (w 0x19da003c639000d 0x16b2016c5f10a76 0x11cc24685a1026a 0xf4400e87448063))) (q (q (w 0x20d40008828803b 0x2b5c1358182807f 0x33c3e9404990ae 0x176258868902da) (w 0x276c02e83ab19fd 0x212412487dc80bb 0x1dc4754061904e 0x173410989531b66)) (q (w 0x19e18388e680cb 0x3a7c13483c9164d 0x4c499407b88ca 0x19e033893e8027) (w 0x12243ab8e9707e9 0x1dc0b688d880ff 0x22e17181208113 0x103c11283c916cd))))) (q (q (q (q (w 0x306410683ab049e 0x1bc2d085df08f6 0x25e24687ad0dfa 0x1c8a04dc0d311b9) (w 0x1dfc5e98c79058a 0xa540f6409f838e 0x2a62918292814f 0x24a2033c0671269)) (q (w 0x54410940b98026 0x24640438916817b 0x3160a889368187 0x24ea032c0651281) (w 0x95c48c40cd815a 0x96425582bc819f 0x1582069c64703d2 0x1f45c840d787be))) (q (q (w 0x1c09d407d9992 0x6a431380ca81b7 0x1c21084a303ca 0xf7c20881208197) (w 0x2a406ec6470682 0x128c21080471402 0x9d41b140e3800e 0x3b6003835f0716)) (q (w 0xda084c00704e9 0x1c07180470002 0x43e09289228217 0x25da089c00703ad) (w 0x26d42f781ef0406 0x71c239853706be 0x1c13a88330182 0x45c5c88946822f)))) (q (q (q (w 0x43c089895711b6 0x101432f82ff0c4e 0x1c0c481e501b6 0x44e33f856a821f) (w 0x10608480411065 0xa089c0070225 0x10446d8117800e 0x6541b340418226)) (q (w 0xb0423982751066 0x43c0c4892312ae 0x2d2c00380410a6e 0x43e0288ef48083) (w 0x2db2020c04100a9 0xd408488db0162 0x2c6c03e8ae7025e 0x15402082790a32))) (q (q (w 0x2d2c4784035800e 0x11c071810b006a 0x24fa01ac007002a 0x1c14840419b12) (w 0x30d403ec03b008f 0x13c14a8263047e 0x24fc071c0070c8e 0x20440e6835f11be)) (q (w 0x42e0208925006a 0x42c089c00311b9 0x192c0fb410b800e 0xc7c16086f311ba) (w 0x256432784730b5a 0x104492810b0992 0x20440e6837f127e 0x26a020c007006a)))))))) (q (q (q (q (q (q (w 0x2044783810b8006 0x1c02084c1006a 0x4761af837c8083 0x249426485a101c5) (w 0x49408e8112824b 0x24fc2b78d89106a 0x1044a480351022 0xcd401f4041800e)) (q (w 0x53410181bf0076 0x34241e483ed0b26 0x1c7c3e58a7f0bde 0x4e43d183090c9e) (w 0x6740f38925009e 0x4141af896d0982 0x1c01a88110082 0x24943d18dba807f))) (q (q (w 0xfc4ac8ee70272 0x79401a88110082 0x67c246403f800e 0x2044020819d124a) (w 0x264a089c03f006a 0x1eb416081258e62 0x2564093c59d0c9e 0x1304085803f0226)) (q (w 0x48201fc0070082 0x8b40b9804b01a2 0x7940f381cb07fe 0xa2411a4041800e) (w 0x1c0f281ef059a 0xfc47980410227 0x244c07f85208083 0x268a095c00712a6)))) (q (q (q (w 0x15bc13b8835081a 0x1b5c09589491da6 0x2494037848d0f5a 0xfc4798811033a) (w 0x4ce0208035127e 0x7e441a840d0091 0x25242b785f500f6 0x1bc0e887eb0256)) (q (w 0x1e643238d89124a 0x1ea436b86fd0e9e 0x167432787ad0f56 0x23cc408813312b2) (w 0xd449f84a3007e 0x119c5fe40418082 0x237432582ed025a 0xfc479893f0082))) (q (q (w 0x13040044041800e 0x1c020803f11e6 0x407188048013 0x3243bf8282807f) (w 0xe8c5dc82750fda 0x20344048205100e 0x1fc400387fb06be 0x1eb43988001100a)) (q (w 0x1eac4e587a3131e 0xf54020c80d1b76 0x20146c48801007e 0x1c01a80090002) (w 0xfc12e87f8807f 0x18ca01fc007006a 0xb84024c2f10cd6 0x1ee16685850ce6))))) (q (q (q (q (w 0x211c37985990c8e 0x128c0f2891b069a 0x3263f880071b12 0x2406483d511c5) (w 0x3260038d89007e 0x1c095c2751055 0x4b608e86f30fe2 0x6ca024c0070091)) (q (w 0x191c16680490432 0x1c25181e50b32 0x2406d812d0093 0x122400e412d807e) (w 0x16b407080d90a76 0x2b340dd802717a6 0x23bc2398275103e 0xc0406a80010962))) (q (q (w 0x193c3d589cb0e9e 0x362405783d5000e 0x12432787a90f32 0xf54474401d800e) (w 0x1dc0504027800e 0x2406d801d004e 0x76096803f0192 0xe4a013c00704b9)) (q (w 0x6413a881d013e 0x1eb439888d901aa 0x6600387ab1396 0x36ec00c87f111a5) (w 0xf54463401991b2 0x38c01388cd0032 0xd46c4801d017a 0x38ba00ec0070012)))) (q (q (q (w 0x79425880cf03e2 0x1c0048001003a 0x1c09d80088093 0x47408480a4817b) (w 0x296000893b0b36 0x294064c3d505b9 0x242588049017a 0x42c003801d007e)) (q (w 0x200200ec007003a 0x29a01fc0351b12 0x12600386470222 0x22a052cd8914d5) (w 0x22e25183c50ce6 0x238c053c00707a9 0x12405286f31b12 0x36243f8891a814b))) (q (q (w 0x74004803f014a 0xfc6c484e6807f 0x19cc10e403f800e 0xf244b887ef0116) (w 0x191c25183ab0e2e 0x4a419581748117 0x136402180ab0342 0xf7c29787ef034e)) (q (w 0x2a420f83bd01de 0x272c25184f50a22 0x191c239864f0f56 0x1b40058c130fda) (w 0x1040e887c50116 0x1eb437e8049101a 0x1eac3a787a3131e 0x168432787a90f32)))))) (q (q (q (q (q (w 0xc3fc400b800e 0x7401f80090016 0x201a005c007006a 0x2401a800b0fe2) (w 0x173c1758c768017 0x272c1f38099013e 0x1eb439881cd0f56 0x2a020c5a10c9e)) (q (w 0x2401f801d012e 0x27ac13a8af28087 0x3fc3608007039a 0x2bc3d687310132) (w 0x193c3d4879907ce 0x1882036c0070b42 0x734020864b0062 0xf9c05784a30032))) (q (q (w 0x168432787a90f32 0xc2045c00700da 0x231c13a864b159a 0xf5400384a311de) (w 0x10c003806d0116 0xfc0058009006a 0x4740954031803a 0x1b63f880070b42)) (q (w 0x1b41ea80a111d1 0x7401f800b0012 0x62036c0070062 0x23a200cc0070006) (w 0x174a00cc0190fe2 0x174044408b800e 0xd403680190116 0xc403287ab0e9e)))) (q (q (q (w 0x2c32787a3131e 0x400e803f0b42 0x20a2005c0430012 0x32400080410212) (w 0x3140008805003a 0x67400484b1019e 0x6600380350016 0x12c416e82c101d9)) (q (w 0x1cc41ea80011276 0x24ec2ce864f0f5a 0x4005801d0032 0x45c04d80070012) (w 0x167408e40198016 0x7413a8829019a 0x201400c8067126a 0xd400480010016))) (q (q (w 0x1c005810b000e 0x203a004c3b70003 0x2e000803500e6 0x1cc00cc0e312ad) (w 0x191c0f7807a803b 0x128c1af82b710aa 0x23c401388db03ca 0x24005801d08e6)) (q (w 0x46c480731246 0x1c00483d5000e 0x763f889468017 0x2400080730016) (w 0x401a80ba8017 0xc60248008804f 0x27ac26e81190e59 0xc46d803f86be))))) (q (q (q (q (w 0xb040e6806f0c8e 0x255c239859f11e2 0xc400380051246 0x74013800b0002) (w 0x29c5a580090002 0xf3c46d40098012 0x232005c0070006 0x236c082800b0212)) (q (w 0x24f401a880f0006 0x1c000895b0012 0xc62001c00111e2 0x1c23985370106) (w 0x29c00140098382 0x65a5800112b6 0x367a001c007066d 0x344006812109c6))) (q (q (w 0x32c50084210c4e 0x1c01b88048017 0x1c0f2800a803b 0x400e80fb052e) (w 0x54c04087e88017 0x26f407b81a7039e 0x14dc1af8635073e 0x9e31a88f0803b)) (q (w 0x79400080d1003a 0x2c00080fb000e 0x8bc0298158803b 0xf1413e8121007a) (w 0x34425d82ef06a6 0x198c32f82ff0262 0x3ec00381e50002 0x1304000801d04f2)))) (q (q (q (w 0x5407d400b8016 0x1c000800b003b 0xc631a80008017 0x30d201ac63500a9) (w 0xd0409080eb01ba 0xd42108b090946 0x1c29940358002 0x272c63f883300c6)) (q (w 0x1f0442a87e901ee 0x361c31a81ff073e 0x44cb853706be 0x398a013c001004e) (w 0x2b9c25c812f0c52 0x17547d740378a36 0xafc1c1854f041a 0x185c08740418386))) (q (q (w 0x2ac011876d14f2 0x15c427a80410fd2 0x21540ef8eff0aee 0x169401b8833008a) (w 0x418085f7009e 0x624018892306be 0x1af4179800d0906 0x10600380270442)) (w 0x17540aa80510125 0xafc1e7854f01ee 0x40c480b70386 0x43800e))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1745020),(1,2072763),(2,1117009819066105908),(3,53),(4,5030334721470776220721770454556697),(5,1117009809267556376),(6,14631420108),(7,14430052518),(8,77380144799411771899371665),(9,1013426472713093184),(10,12953264180),(11,9335137999663543255092),(12,9150553451585864597544),(14,1116998818848997400),(15,8855450575808333291656),(17,4888573283318027548572236979077265),(18,1139543212849635529),(19,614082641869681923733127094313),(21,16979255381),(22,210014305001551),(24,1745017),(25,116561655931021),(26,14295441494),(27,1071984269764239517),(28,8560081975006121230376),(29,12483674284),(30,84121834545192),(31,2743145484331046447622310932832187210562535432),(32,41210956457467362932675798213151088681),(33,35393940952160123814108822514312650769),(34,47833118138397),(35,135254628819131),(38,29319587378427800590721049),(39,16174653492),(43,72846562344928217310609460),(44,36574175475913289959284768),(48,76472860080267767102799888),(52,229252134264858),(53,9150485859658302169097),(56,178283314408939000453610389508),(57,16711868456),(58,121510330744989),(59,139103321989175),(60,1044926384022028328),(62,1108005919286214828),(63,29961965646351452165042654589239243940274727092228),(66,84121834528808),(67,8322211925),(70,9150287705672744706081),(71,8560194579840212541480),(72,110511187370024),(74,7379382251952721133609),(75,76473450389609268541464601),(78,11678228532),(81,116561655308360),(83,2072769),(86,1139543211977130070),(88,8301967165713808564359),(89,122113314206249757130022944),(90,12986944727638283395101),(92,954831297166606400),(95,139102583947384),(96,16979968052),(97,963886881912619080),(99,76472860089295311148228663),(104,11007057972),(105,131956496589001),(106,1491011),(107,118211392823449),(109,16980516904),(111,119860593524856),(114,83571004596248),(115,122060220391556),(116,13023815693936053395461),(120,4169401060404111065105),(121,1396163716931985415),(122,10330559509787811454981),(125,136349643415576),(126,60476830769177),(127,2454434034649325269473229829021721),(129,136353670168600),(131,14647012062339440762884),(132,2072733),(135,614089593967935011335068123188),(137,16913399848),(138,136353670103056),(139,183),(141,2150173130585465956271489454456860),(142,4464580475936777150489),(144,9798992004),(145,136353669906519),(146,238048629940272),(147,544997681681326121),(159,99136086532888357612363801),(163,954848890963370077),(171,7674764375100700631092),(173,9076870068534125379784),(174,1013420427614298152),(180,9150670547931331469432),(181,41210124648378379154775272483060916244),(183,9335007330944328065049),(184,140754468872385),(185,1044931881580167208),(187,116560447348790),(192,1139528367697166352),(194,15033368672),(195,131955825385625),(197,4169401053807980822560),(199,136353804877910),(200,508942495712092182),(203,207265324343351),(204,1139477232017137689),(210,1080985970789261444),(213,96718234826095207435722777),(216,15033172053),(218,34155364466375112169693209),(220,70122162118142023243907127),(229,132504104607784),(232,911223011752229737491532685329),(234,136353804877944),(242,11073388584),(243,16175145000),(247,1908776),(248,15638011944),(249,132503030603816),(253,96218475716648),(256,74960116142604350529667169),(257,11745419304),(260,131955623403632),(266,36573843258877927512842257),(267,139103791587368),(272,15033172055),(278,1044931881714614312),(281,819750800901324841),(282,127556502585384),(283,864775246732394560),(284,132504305827880),(286,1085491218207727668),(289,2574904578716067774147335775172066029723646820800421601286),(290,188022595969046),(293,65804249997893968256935446047940362281),(294,9334597489634342150199),(303,8892123368331013423144),(311,136355548889173),(312,136905372737751),(314,16979828788),(321,53171412006152339592386521244270780448),(322,8032775075259019681441998988492866),(323,131954347769896),(324,138554573168837),(326,136347495350324),(330,16174997711),(332,864786794288775220),(349,16913170556),(353,2150175600420029899660665460826132),(355,111225787599515054718165033),(358,15839035432),(359,117661972242518),(364,3579051196402100281349),(365,52896408282395678191190056),(376,12013690932),(377,15101288661),(379,14647043593583743614985),(386,19647332212727234408218646),(391,47833118335007),(402,116561118437440),(403,139104395796644),(404,9150598491986426708088),(414,12953296948),(423,136351656353846),(445,132506252402889),(456,12987016787980898795549),(463,51681207705622),(465,1720437186572705854),(470,549703412597462412191520178318),(472,32039854985043498058162180),(473,1459212463857246212),(475,16912449656),(480,1139530566317678644),(483,954875284611965060),(490,16980123700),(493,138546787024920),(503,1139542655241158743),(511,127557644099636),(515,116558434082840),(518,10330424396301230874632),(530,3579060206902842753046),(534,116558702518300),(543,15973671113),(548,1139528367697477686),(550,2398355975300804952081),(580,262470492258846274375257702404),(582,206716306792489),(590,123159530381408),(601,138555109081173),(616,500916415587240220985275169935878724730926),(621,34154847921504553493798934),(624,1891562427138105370),(631,11806208975237504278545),(633,210014103363639),(638,12987016787981436035104),(664,25994783133581884581265412),(666,139104261300276),(668,227056533643319),(674,11806425149669824995345),(695,123709488275613),(715,3579082729297818157081),(727,20771479616327491572077829284180713516),(729,1108005919286091926),(738,7821964470642155118617),(744,589329579607391381585192493064),(755,1697919186288230441),(762,123709488251087),(772,1860034479222349855),(781,123709756711108),(787,16577232948),(800,127556838793268),(808,257515709381291294091886379016),(816,14228062292),(845,1751936540138848260),(846,1396146123605008409),(851,1823994134176776196),(862,15101239501),(872,3449113),(874,3514649),(875,3547417),(883,29319845686869884097708052),(889,4464580493529634496537),(890,3210026233039891406856),(892,3481897),(893,6287809447624055307756440889163798),(908,986406527840805011),(912,3547447),(920,3547457),(923,138552693170260),(929,139104932864215),(933,3449161),(934,3481929),(935,3514697),(937,135255500382247),(945,2793793),(948,3449175),(970,16644735101),(971,3121521),(972,3481969),(986,3416445),(1035,8892393620597372215441),(1090,1153045214430617760),(1106,10330469431197724491796),(1131,4169432582853663203336),(1160,1116972980930379896),(1202,3383639),(1204,3383607),(1215,72845455265533977341075592),(1223,3383679),(1224,7822108621017824526366),(1227,5838921759),(1247,3416405),(1253,3514721),(1262,210013029670967),(1269,1441187618577842208),(1306,3210026236889792774169),(1312,227053513662502),(1327,279805884528888644087987830792),(1329,51681207705638),(1333,1080973869852729385),(1353,12987016787981905764384),(1356,279803768724151286813908172808),(1379,29319845686869884097691656),(1386,10330424401798990340103),(1423,16712081633),(1445,249),(1452,16913170553),(1458,136353669947512),(1493,106389641527147772022104089),(1509,436899197338763296),(1510,1396149973036507155),(1523,9298240004617022251172),(1529,2271892346101135253292025345753104),(1546,99135754491495030974652441),(1557,257506036793989630105254789128),(1579,227053312335894),(1582,257515709381282286892631638024),(1590,2398355975300804935697),(1593,170428664832022),(1649,120960977641668),(1663,99136086640974748669124625),(1665,4612122917624860639254),(1673,12544222866020157857817),(1711,905310946544763025),(1727,9076798001593969795207),(1748,111225344864159681416273961),(1757,206716307120201),(1820,122113314174702019078856736),(1841,135255904026759),(1872,8215069155850231684807248299835396),(1881,1441214007528112169),(1904,1108017465299157158),(1905,9150287705672744869909),(1915,1108018015054979238),(1916,9150598490336890331256),(1919,9150598493085333971064),(1923,436896996973273113),(1925,9150337241971252297848),(1937,138550679609398),(1945,12987016787981905371153),(1977,84628017435285879810891796),(1999,9445818463007429484711),(2022,1265559328208117785)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2600730 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x8c30b810f0759 0x13d402187e90156 0x3bfc05885770ae2 0x20cc022885503be) (w 0x16642fb804f006e 0x3418084830082 0x9c11086bd05e6 0x2212011c0070062)) (q (w 0x1fa201bc1eb0a36 0x15dc27a8ef90086 0x77c77f80b1110a 0xdc419804510aa) (w 0x198c01880230d2a 0x1af4179800d0002 0x23c2011c0270442 0x2c01a80230062))) (q (q (w 0x1c62005c00101f6 0x74005402385e2 0x1612005c0070002 0x198c0f782cd0512) (w 0x7600381e50002 0xcf2013c00707fd 0x7cc12f4035800e 0xde003805b00d6)) (q (w 0x44a00cc0310031 0x433180190c02 0x17d419484b88033 0xc400c893c8083) (w 0x251c0058f070033 0x1c06840438062 0x5cc785822c808b 0x1140f381cb07fe)))) (q (q (q (w 0xa12024c00703ca 0x1b5c3da814d05ee 0x1b9c3c2877b01b2 0x11cc5498d03084a) (w 0x704282804912ae 0x10c47880351066 0xc0406a8001128e 0x640828923129e)) (q (w 0x1c0058031000a 0x199408d83f28087 0xf2462b87b30e8e 0x27410180370b26) (w 0x1fa428d80110c2a 0x28d40e4808d037e 0x14bc2a1853f10aa 0x17541d5839f132e))) (q (q (w 0x79c1af82cd0472 0xc0406a80010962 0x248c4a781e5027a 0xc40028019020a) (w 0x1c021855b0016 0x12400e4011803a 0x46018801111e2 0x3e7c488857f0089)) (q (w 0xec2fc8ef71cc6 0x1d41ff804719c6 0x191c02785a502d2 0x43318697052a) (w 0x1c1bf80310ade 0x6401a88f08033 0xfa00cc0311066 0x734239859f00de))))) (q (q (q (q (w 0x4400586470582 0x14491801912ae 0xc4419856f128e 0xcf44784019800e) (w 0xc44198019003b 0x8c0904019800e 0x5a401385511afe 0x1c32384a30b4a)) (q (w 0x2b5401685308047 0x36407086d7131e 0x297c54c87850ef2 0x8c4ab859f1526) (w 0x1bc18080d50402 0x140bc80111246 0x4282800b0382 0x1c018893d0032))) (q (q (w 0x6402089468033 0x66018893d0946 0x25402583e10b25 0x2c783801c8047) (w 0xb600380310032 0x174436685ef0a71 0xde1af8105029a 0x12f404e857f102d)) (q (w 0x1c2d286290c4e 0x16444bf8232807f 0x8e0ad8e630046 0xfc01185f90139) (w 0x11340ec87e90936 0xc0437a835f10aa 0x146c082806f027a 0x251c26085a5004e)))) (q (q (q (w 0x440058019005a 0x1c01880051246 0x8e0038031003a 0x744ab81050321) (w 0x4400580190046 0xda00ec0070062 0x14142cb4023837e 0x8f44a340278382)) (q (w 0x23c44cb8855004e 0x7441985a50046 0x14491806f0032 0xc4000800b0022) (w 0x3f342064023800e 0x35437d402786d6 0x11940ab402d8602 0x1bc0138855006f))) (q (q (w 0x1fa408284db11e2 0x1d342cf879903a2 0x251c35e86d30df2 0x20cc01189570012) (w 0x144918019003a 0x1c018800b0022 0x23c401b8c5c807f 0x1af426d802710aa)) (q (w 0x744198009128e 0x167c3cc81d10fd2 0x1be43a6802312ae 0x44037814d0da6) (w 0x248c0058019020a 0xde0038031000a 0x17bc33c85af0c15 0x194416383c908c6)))))) (q (q (q (q (q (w 0x263c2cf830101aa 0x53436987990d9a 0xae4615404180de 0x12240708029005a) (w 0x34055804108de 0xdc1d5861b1df2 0x1e6412281d10fd2 0x25a44b286f90e9a)) (q (w 0x12c40a686cd0da6 0x4144a7830101aa 0x1af477f859f11ae 0x251c037802710aa) (w 0x8c4ab80010012 0x248c00c801d1066 0xc40058011000a 0x90c0a54029800e))) (q (q (w 0x1c8436b879d01e6 0x1d443a4874f0e96 0x167c03788d7020a 0x19943cb860a805b) (w 0x1a6c39a83b30bae 0xde06c80e102fe 0x1e6412284f309a1 0x1b343698965131e)) (q (w 0x118c2f780371ee6 0x186c77c800d0156 0x30541d583c9079a 0xc0406a84b1027e) (w 0x1bc46b81b5020a 0x6f43f48eff0b3e 0x9143b484e0801b 0x3840bd817f00fe)))) (q (q (q (w 0xfc7b9403781b2 0xb4006846f006e 0x35425886bd0052 0x167c46b894f0602) (w 0x9c004894710aa 0x4011895700de 0x41400e88330022 0xc400280191246)) (q (w 0xc414680070016 0x302000cb4b000e 0x1c01e807903f6 0x2610180c0800b) (w 0x14090808500f2 0x160f7800701a2 0x2e00381e507b6 0x2c006c0010f29))) (q (q (w 0x2d62005c0010206 0x17e406040118002 0x40088019802e 0x45b2401d800e) (w 0x24c431d83da8047 0x640038001003a 0x40c780070002 0x40c384068033)) (q (w 0x7600082cf0032 0x1cc431b8eb3125d 0x4535864f0f5a 0x2c00c801d06be) (w 0x203a00ec00102ee 0x6400e893d030e 0x71c0848832804f 0xd7c4ab82c10716))))) (q (q (q (q (w 0x51c05a402991b6 0x1cbc4e581091066 0x24c431d83db0052 0x1c4ab84730002) (w 0x6400e80271246 0x54192400b8016 0x101c00380198002 0x2c00c401d8002)) (q (w 0x660008407000e 0x9e407801511e1 0x2e003800b0032 0x6600080db16b1) (w 0x1f0a014c35f0371 0x298c4ee8247024a 0xd7c29b85bb0052 0x16842d28028805b))) (q (q (w 0x431a802d0186 0x6400081770982 0x1415d40298016 0x18d400381e50002) (w 0xaec09383ee805b 0xb40bb80010c6a 0x394000800b0052 0x2c00081230016)) (q (w 0x2c013801d0017 0x3c1c0bb400b800e 0x3c29a843e803b 0x42441380ff122e) (w 0x431a89331256 0x6406a8927000e 0x18dc0058001003a 0x3a00cc00102ee)))) (q (q (q (w 0x1bcc2cd89170012 0x431a8933125e 0x167402c4009800e 0x4493892f0012) (w 0x640bb8637039a 0x26000800b003a 0x1c00083d50e6d 0x2431b800111ca)) (q (w 0x3e13a895a8013 0x256a00cc0090045 0x6600480190212 0x79431d832712b5) (w 0x1c4ab80011262 0x2fcc213804c803b 0x14042b185690a76 0xd7c63681c11796))) (q (q (w 0x38e45e68ea0804f 0x3a439887210dae 0xf9c00e80270f0a 0x14041af81c1129e) (w 0x248a00ec0011262 0x764a7801d0586 0x255c259868702e1 0x24c4771801d11e2)) (q (w 0x64419813d0002 0x2406a800b11b6 0x24c408484b2803b 0x1d8c14140278002) (w 0x3a401084fd1a26 0x53c07c810100e2 0x8628081cd114a 0x1cbc3c284fd0505))))))) (q (q (q (q (q (q (w 0x73401086d50dae 0x84235818a8043 0x20cc771850101e2 0x7341af8bcb004e) (w 0x4498813d11e2 0x8d2010c3e7129e 0x1dec4df8d130756 0x23c28087e91e66)) (q (w 0x449880351066 0x8400381f103ca 0x2446d800b01aa 0x240074021803a) (w 0xe441d8400f800e 0x272c1d18d1301ea 0x1cbc4c789bf0da2 0x2f2c39387290e56))) (q (q (w 0xb040e0835f13d6 0x20cc1f3894f11e2 0x236c00e80210032 0x2400089310016) (w 0x18ec004895b014e 0x6600480011262 0x1e1435387310165 0x1b9c5d5805f01f2)) (q (w 0x3b8c28082d9158e 0x23c40e6800f1066 0x24c4005813d01aa 0x11cc46d894f0002) (w 0x7400480191246 0x1c1ea895a8017 0x2401180090016 0x31c06140099696)))) (q (q (q (w 0x17e400b8025015a 0x41ed80030076 0x24c431a8007009e 0x44978929163e) (w 0x1c29a400b8012 0x5e0038298801f 0xf0200cc0070c81 0x1c02b401d800e)) (q (w 0x8e00383da8043 0x8d2012c007009d 0x1c0f24027800e 0x5600380148053) (w 0x6c2003c007050d 0xea016c00b0012 0x401280210bf2 0x177c05680038006))) (q (q (w 0x2c31d8023010e 0xa40024021805a 0x845a5826e800b 0x424e400b8016) (w 0x8600481850012 0x9c406d801112b5 0x9c400640118042 0x182006c0110042)) (q (w 0x245a008c933023a 0x18dc0008933012e 0x177c001402586f6 0xe138802512b6) (w 0x2c010800d0c6a 0xc138800116ca 0xe0058021001a 0x2d64000816f0159))))) (q (q (q (q (w 0xc00580210002 0x2b401586608017 0x1982006c0010576 0x3400080258c76) (w 0xe01080030016 0x2e42b80771081 0x3600086370171 0x2d2c4ab80010411)) (q (w 0x9c41a740038006 0x234c46c8001119e 0x3c8a015c0090006 0x4467802b0892) (w 0x1440140038006 0xae31b80230002 0xac3a18005101d 0x18d4002c0210046))) (q (q (w 0x40398b648057 0x28a002c0050056 0x1d4c34e402b8002 0x894520402d81fa) (w 0x65c32385ef0b22 0xb6c00b40318f46 0xc400587d503c6 0x1c843a78cff005a)) (q (w 0x166c6dd87ad0f56 0x1c32380050056 0xf1c01780330756 0x401485830872) (w 0xc300802101a6 0x37a002c1ef004e 0x16441ef820300fa 0xe2003c6470b1e)))) (q (q (q (w 0x1c0078ee10542 0x1cc002895b042e 0x10e41e3802f0c8e 0x34c00080290b06) (w 0x9c00186010042 0x4039879503de 0x39c2d9801c800b 0x191c08f854d01ae)) (q (w 0x84069802a800f 0x1232005c0030c02 0x14001835f0bce 0x584034400b8016) (w 0x6c0838c72801f 0x14bc2a081a50496 0x263c4b4860113ba 0xe2c39687990e4e))) (q (q (w 0x5e160835f035a 0x167c23485f11b51 0x6c00780168037 0xe2c394872d0f32) (w 0x21540848833035a 0x253c491880f000e 0x2d2c06a80230016 0xd7c300802101a6)) (q (w 0x1e00280030582 0x6ac2a286370021 0x167432787ad0e62 0x1c00180210002) (w 0x2340b5400b800a 0xedc49881091dc6 0xb04003813d0016 0x2d2c002800106be)))))) (q (q (q (q (w 0xc300802101a6 0x1e004800d000b 0x1c1db807711e1 0x160108b4b000a) (w 0x1400080250c6a 0x200c00a8236800b 0x6b418240078002 0x21241588225021a)) (q (w 0x10b400f817300f2 0x1c0ae809106be 0x7c44938029080e 0x249c2e28001122e) (w 0xc30086370002 0x2f9a003c0050042 0x7c432c85850d02 0xa400089171262))) (q (q (w 0x18ec05f82ba8017 0x2c0008005001b 0xc3008021000e 0x13bc6af8180800f) (w 0x21244c88109085a 0x200c1af8727061e 0x452005c9270332 0x4242168d5f042a)) (q (w 0x2c30488491322 0xd7c40185a90032 0x8415d80130332 0x1c001859d0c9a) (w 0x448b8005124e 0x1982001c6370c6a 0x400640078002 0xe0028003000e)))) (q (w 0x1e0008005059d 0x4003824d16b1 0x40ea80030012 0xd3a001cb4b000a) (w 0xc00088cf1696 0x22e 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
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
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h58 h59 h63 h64 h74 h92 h94 h108 h114 h115
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have good : Claims4 f s2600730 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3928,(R u1 Z5 1),(R u1 Z5 1)⟩,Z830,(R Z1865 u108 108),Z2859⟩,⟨⟨Z179,Z4007,Z179,Z179⟩,(R u85 Z1106 85),Z2044,Z3302⟩,⟨⟨Z520,Z4085,Z520,Z520⟩,Z1341,Z2342,Z3519⟩,⟨Z689,Z1614,(R (R u114 (R Z2588 u113 113) 114) u122 122),Z3762⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3947,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u114 Z929 114),(R u101 Z1898 101),Z2909⟩,⟨⟨(R Z297 u69 69),Z4025,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1159 85),Z2060,Z3321⟩,⟨⟨Z546,Z4110,Z546,Z546⟩,(R u94 (R u85 Z1478 85) 94),Z2371,Z3579⟩,⟨Z774,(R u37 (R u1 Z1666 1) 37),Z2667,Z3854⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3966,(R u1 Z102 1),(R u1 Z102 1)⟩,Z983,Z1957,(R u121 (R u115 Z3027 115) 121)⟩,⟨⟨Z403,Z4046,Z403,Z403⟩,Z1200,Z2170,Z3412⟩,⟨⟨Z567,Z4135,Z567,Z567⟩,(R u94 Z1540 94),(R u63 Z2398 63),Z3645⟩,⟨Z790,Z1756,(R u114 Z2688 114),Z3885⟩⟩,⟨⟨⟨Z151,Z3985,Z151,Z151⟩,(R Z1041 u92 92),(R u101 Z2000 101),(R Z3155 u127 127)⟩,⟨⟨Z470,Z4066,Z470,Z470⟩,Z1225,(R (R Z2299 u41 41) u61 61),Z3467⟩,⟨Z621,(R u63 Z1562 63),(R Z2457 u44 44),Z3689⟩,⟨Z811,(R u115 Z1810 115),(R u114 Z2791 114),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3934,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 (R u65 Z868 65) 85),(R Z1869 u108 108),Z2878⟩,⟨⟨Z183,Z4011,Z183,Z183⟩,(R u94 (R u85 Z1110 85) 94),Z2048,Z3306⟩,⟨⟨Z528,Z4094,Z528,Z528⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2354,Z3525⟩,⟨(R u94 Z713 94),(R (R Z1630 u30 30) u64 64),(R (R u114 Z2593 114) u122 122),Z3816⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3951,(R u1 Z45 1),(R u1 Z45 1)⟩,Z944,(R u37 Z1907 37),(R u121 Z2937 121)⟩,⟨⟨Z334,Z4031,Z334,Z334⟩,(R u85 Z1169 85),(R u121 Z2102 121),Z3327⟩,⟨⟨Z551,Z4115,Z551,Z551⟩,(R u85 Z1488 85),Z2375,Z3615⟩,⟨Z778,(R u101 (R u65 Z1703 65) 101),(R u115 (R u114 Z2676 114) 115),Z3862⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3970,(R u65 Z116 65),(R u65 Z116 65)⟩,Z999,(R u37 Z1970 37),(R u121 (R u115 Z3040 115) 121)⟩,⟨⟨(R u1 Z408 1),Z4051,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1213,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3424⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4139,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u94 Z1544 94),Z2412,Z3653⟩,⟨Z794,Z1765,Z2700,Z3897⟩⟩,⟨⟨⟨Z158,Z3990,Z158,Z158⟩,(R u85 Z1064 85),Z2017,Z3192⟩,⟨⟨Z474,Z4070,Z474,Z474⟩,Z1229,(R u101 Z2311 101),Z3491⟩,⟨Z648,(R u63 Z1571 63),(R (R Z2461 u44 44) u64 64),Z3719⟩,⟨Z815,Z1824,(R u114 Z2796 114),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3938,(R u65 Z26 65),(R u65 Z26 65)⟩,Z897,(R u37 Z1879 37),(R Z2884 u64 64)⟩,⟨⟨Z187,Z4017,Z187,Z187⟩,(R u21 Z1130 21),Z2052,Z3310⟩,⟨⟨Z533,Z4098,Z533,Z533⟩,(R Z1388 u92 92),Z2361,Z3566⟩,⟨Z747,(R u94 Z1636 94),(R u115 (R Z2642 u113 113) 115),Z3824⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3957,(R u65 Z67 65),(R u65 Z67 65)⟩,Z968,(R u101 Z1933 101),(R u121 Z2944 121)⟩,⟨⟨Z344,Z4036,Z344,Z344⟩,Z1182,Z2117,Z3339⟩,⟨⟨Z557,Z4121,Z557,Z557⟩,(R u94 Z1529 94),Z2383,Z3619⟩,⟨Z782,(R Z1735 u50 50),(R u115 Z2680 115),Z3868⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3976,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1014 u28 28),(R u101 Z1986 101),(R (R Z3099 u108 108) u122 122)⟩,⟨⟨(R u65 Z446 65),Z4055,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1217,(R Z2218 u108 108),Z3434⟩,⟨⟨Z596,Z4157,Z596,Z596⟩,(R u94 Z1548 94),Z2421,Z3660⟩,⟨Z798,(R Z1791 u51 51),(R u101 (R u85 Z2742 85) 101),Z3901⟩⟩,⟨⟨⟨Z164,Z3994,Z164,Z164⟩,(R u85 Z1073 85),Z2025,(R u94 Z3204 94)⟩,⟨⟨Z480,Z4076,Z480,Z480⟩,(R u121 Z1271 121),(R u101 Z2322 101),Z3506⟩,⟨(R Z666 u69 69),Z1584,(R Z2483 u108 108),Z3737⟩,⟨Z819,(R Z1839 u44 44),(R u63 Z2814 63),Z3920⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3943,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z923,(R u101 Z1891 101),Z2902⟩,⟨⟨Z286,Z4021,Z286,Z286⟩,(R u21 Z1143 21),Z2056,(R Z3315 u127 127)⟩,⟨⟨Z542,Z4104,Z542,Z542⟩,(R Z1392 u92 92),Z2367,Z3572⟩,⟨Z769,(R u94 Z1647 94),Z2647,Z3829⟩⟩,⟨⟨⟨Z88,Z3962,Z88,Z88⟩,(R u115 Z972 115),(R u101 Z1937 101),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z378,Z4040,Z378,Z378⟩,Z1195,(R (R (R Z2166 u74 74) u108 108) u122 122),Z3395⟩,⟨⟨Z562,Z4128,Z562,Z562⟩,(R u94 Z1536 94),Z2389,Z3635⟩,⟨Z786,(R u114 Z1752 114),(R u114 Z2684 114),Z3880⟩⟩,⟨⟨⟨Z139,Z3981,Z139,Z139⟩,(R Z1037 u92 92),(R u101 Z1996 101),(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨Z460,Z4061,Z460,Z460⟩,Z1221,Z2222,Z3446⟩,⟨⟨(R (R (R Z615 u74 74) u92 92) u108 108),Z4163,(R (R (R Z615 u74 74) u92 92) u108 108),(R (R (R Z615 u74 74) u92 92) u108 108)⟩,(R u63 Z1557 63),(R Z2434 u127 127),Z3666⟩,⟨Z807,(R u115 Z1799 115),Z2768,Z3905⟩⟩,⟨⟨⟨Z175,Z3998,Z175,Z175⟩,(R u21 Z1080 21),Z2031,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z515,Z4081,Z515,Z515⟩,Z1288,Z2332,Z3512⟩,⟨Z671,Z1596,(R Z2487 u108 108),Z3758⟩,⟨Z823,(R Z1844 u44 44),(R u115 Z2839 115),Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3929,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 (R u1 Z836 1) 21),(R Z1866 u108 108),Z2865⟩,⟨⟨Z180,Z4008,Z180,Z180⟩,(R u94 (R u85 Z1107 85) 94),Z2045,Z3303⟩,⟨⟨Z521,Z4086,Z521,Z521⟩,Z1358,Z2344,Z3521⟩,⟨(R Z694 u30 30),(R (R Z1627 u28 28) u30 30),(R (R u114 (R Z2589 u113 113) 114) u122 122),Z3763⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3948,(R u1 Z40 1),(R u1 Z40 1)⟩,Z930,(R u101 Z1901 101),Z2910⟩,⟨⟨(R Z298 u69 69),Z4028,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1166 85),(R u121 Z2093 121),Z3322⟩,⟨⟨Z547,Z4111,Z547,Z547⟩,(R u94 (R u85 Z1481 85) 94),Z2372,Z3591⟩,⟨Z775,(R u37 (R u1 Z1672 1) 37),(R (R Z2669 u50 50) u51 51),Z3858⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3967,(R u1 Z103 1),(R u1 Z103 1)⟩,Z989,(R u37 Z1959 37),(R u121 Z3028 121)⟩,⟨⟨Z404,Z4047,Z404,Z404⟩,Z1201,Z2188,Z3417⟩,⟨⟨Z570,Z4136,Z570,Z570⟩,(R u94 Z1541 94),(R u63 Z2399 63),Z3649⟩,⟨Z791,(R u114 Z1757 114),(R u114 Z2689 114),Z3886⟩⟩,⟨⟨⟨Z155,Z3986,Z155,Z155⟩,(R u21 Z1044 21),Z2009,Z3158⟩,⟨⟨Z471,Z4067,Z471,Z471⟩,Z1226,(R u101 Z2304 101),Z3469⟩,⟨(R Z642 u5 5),(R u63 Z1563 63),(R (R Z2458 u44 44) u64 64),Z3708⟩,⟨Z812,(R u115 Z1811 115),(R u114 Z2792 114),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3935,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 (R u65 Z873 65) 85),(R Z1870 u108 108),(R Z2880 u64 64)⟩,⟨⟨Z184,Z4012,Z184,Z184⟩,(R u94 (R u85 Z1111 85) 94),Z2049,Z3307⟩,⟨⟨Z529,Z4095,Z529,Z529⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2356,Z3545⟩,⟨(R Z719 u74 74),(R (R Z1631 u28 28) u64 64),(R u115 Z2630 115),Z3820⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3952,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z959 u51 51),(R u37 Z1910 37),(R u121 Z2938 121)⟩,⟨⟨Z335,Z4032,Z335,Z335⟩,(R u85 Z1170 85),(R u121 Z2106 121),Z3328⟩,⟨⟨Z554,Z4118,Z554,Z554⟩,(R u85 Z1490 85),Z2379,Z3616⟩,⟨Z779,Z1712,(R u115 (R u114 Z2677 114) 115),Z3863⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3971,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1010 u28 28),(R u37 Z1971 37),(R u121 Z3041 121)⟩,⟨⟨(R u1 Z417 1),Z4052,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1214,(R (R Z2195 u44 44) u59 59),Z3427⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4154,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u94 Z1545 94),Z2413,Z3654⟩,⟨Z795,Z1770,(R u37 (R u21 Z2710 21) 37),Z3898⟩⟩,⟨⟨⟨Z159,Z3991,Z159,Z159⟩,(R u85 Z1065 85),Z2019,(R u94 Z3193 94)⟩,⟨⟨Z475,Z4073,Z475,Z475⟩,Z1230,(R u101 Z2316 101),Z3498⟩,⟨Z657,(R u63 Z1572 63),Z2469,Z3721⟩,⟨Z816,Z1825,(R u114 Z2797 114),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3940,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z906 u50 50),(R u37 (R Z1888 u5 5) 37),(R Z2885 u64 64)⟩,⟨⟨Z190,Z4018,Z190,Z190⟩,(R u21 Z1131 21),Z2053,(R Z3311 u127 127)⟩,⟨⟨Z538,Z4099,Z538,Z538⟩,(R Z1389 u92 92),Z2362,Z3568⟩,⟨Z751,Z1641,(R u115 (R Z2643 u113 113) 115),Z3825⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3958,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u115 Z969 115),(R u101 Z1934 101),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨Z346,Z4037,Z346,Z346⟩,Z1187,Z2135,Z3341⟩,⟨⟨Z558,Z4122,Z558,Z558⟩,(R u94 Z1530 94),(R u63 Z2385 63),Z3620⟩,⟨Z783,(R Z1737 u50 50),(R u115 Z2681 115),Z3873⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3977,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1015 u28 28),(R u101 Z1987 101),(R (R Z3100 u92 92) u122 122)⟩,⟨⟨(R u65 Z447 65),Z4056,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1218,(R Z2219 u108 108),Z3436⟩,⟨⟨(R (R Z612 u74 74) u92 92),Z4158,(R (R Z612 u74 74) u92 92),(R (R Z612 u74 74) u92 92)⟩,(R u94 Z1550 94),Z2426,Z3661⟩,⟨Z804,Z1796,(R u101 (R u85 Z2746 85) 101),Z3902⟩⟩,⟨⟨⟨Z172,Z3995,Z172,Z172⟩,(R u85 (R Z1075 u69 69) 85),Z2028,(R Z3205 u122 122)⟩,⟨⟨Z481,Z4077,Z481,Z481⟩,(R u121 Z1274 121),Z2325,Z3508⟩,⟨(R Z668 u69 69),Z1585,(R Z2484 u108 108),Z3742⟩,⟨Z820,(R Z1840 u44 44),(R u63 Z2815 63),Z3921⟩⟩⟩,⟨⟨⟨⟨Z35,Z3944,Z35,Z35⟩,(R u114 Z924 114),(R u101 Z1894 101),Z2906⟩,⟨⟨Z287,Z4022,Z287,Z287⟩,(R u21 Z1144 21),Z2057,Z3317⟩,⟨⟨Z543,Z4105,Z543,Z543⟩,Z1393,Z2368,Z3575⟩,⟨Z771,(R u94 Z1648 94),Z2664,Z3830⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3963,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u115 Z980 115),(R u101 Z1938 101),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z379,Z4041,Z379,Z379⟩,Z1196,(R (R (R Z2167 u74 74) u108 108) u122 122),Z3399⟩,⟨⟨Z564,Z4129,Z564,Z564⟩,(R u94 Z1537 94),(R u63 Z2390 63),Z3639⟩,⟨Z787,Z1753,(R u114 Z2685 114),Z3881⟩⟩,⟨⟨⟨Z141,Z3982,Z141,Z141⟩,Z1038,(R u101 Z1997 101),(R u121 Z3137 121)⟩,⟨⟨Z462,Z4062,Z462,Z462⟩,Z1222,Z2276,Z3451⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4165,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,Z1558,Z2435,Z3668⟩,⟨Z808,Z1800,Z2769,Z3906⟩⟩,⟨⟨⟨Z176,Z3999,Z176,Z176⟩,(R u85 Z1103 85),Z2034,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z516,Z4082,Z516,Z516⟩,(R (R (R Z1309 u25 25) u28 28) u30 30),Z2333,Z3514⟩,⟨Z672,(R Z1601 u127 127),(R u114 Z2579 114),Z3759⟩,⟨Z824,Z1845,Z2842,Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3930,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 (R u1 Z842 1) 21),Z1867,Z2866⟩,⟨⟨Z181,Z4009,Z181,Z181⟩,(R u85 Z1108 85),Z2046,Z3304⟩,⟨⟨Z522,Z4092,Z522,Z522⟩,(R (R Z1362 u25 25) u28 28),Z2345,Z3522⟩,⟨(R u94 Z700 94),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R u114 (R Z2591 u113 113) 114) u122 122),Z3764⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3949,(R u1 Z43 1),(R u1 Z43 1)⟩,Z936,(R u101 (R Z1904 u69 69) 101),Z2911⟩,⟨⟨(R Z326 u5 5),Z4029,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1167 85),(R u121 Z2096 121),Z3323⟩,⟨⟨Z548,Z4112,Z548,Z548⟩,(R u94 (R u85 Z1482 85) 94),Z2373,Z3613⟩,⟨Z776,(R u101 (R u65 Z1692 65) 101),(R u115 (R u114 Z2674 114) 115),Z3860⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3968,(R u1 Z104 1),(R u1 Z104 1)⟩,Z995,(R u37 Z1960 37),(R u121 Z3029 121)⟩,⟨⟨Z405,Z4048,Z405,Z405⟩,Z1202,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3420⟩,⟨⟨Z576,Z4137,Z576,Z576⟩,(R u94 Z1542 94),(R u63 Z2401 63),Z3651⟩,⟨Z792,(R u114 Z1758 114),Z2690,Z3895⟩⟩,⟨⟨⟨Z156,Z3987,Z156,Z156⟩,(R u21 (R Z1059 u5 5) 21),Z2011,(R (R (R Z3182 u30 30) u61 61) u64 64)⟩,⟨⟨Z472,Z4068,Z472,Z472⟩,Z1227,(R u101 Z2307 101),Z3470⟩,⟨Z645,(R u63 Z1566 63),(R Z2459 u64 64),Z3716⟩,⟨Z813,Z1813,Z2793,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3936,(R u65 Z23 65),(R u65 Z23 65)⟩,Z883,(R u37 Z1873 37),(R Z2881 u64 64)⟩,⟨⟨Z185,Z4013,Z185,Z185⟩,(R u85 Z1112 85),Z2050,Z3308⟩,⟨⟨Z531,Z4096,Z531,Z531⟩,(R (R Z1366 u28 28) u59 59),Z2358,Z3563⟩,⟨Z724,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u115 Z2639 115),Z3821⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3955,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z962 u51 51),(R u37 Z1914 37),(R u121 Z2940 121)⟩,⟨⟨Z336,Z4034,Z336,Z336⟩,(R u85 Z1171 85),(R u121 Z2109 121),Z3333⟩,⟨⟨Z555,Z4119,Z555,Z555⟩,(R u85 Z1493 85),Z2380,Z3617⟩,⟨Z780,Z1723,(R u115 Z2678 115),Z3864⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3972,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1011 u28 28),Z1983,Z3052⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z4053,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,Z1215,(R (R Z2196 u41 41) u59 59),Z3432⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4155,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u94 Z1546 94),Z2415,Z3656⟩,⟨Z796,Z1774,(R u37 (R u21 Z2716 21) 37),Z3899⟩⟩,⟨⟨⟨Z160,Z3992,Z160,Z160⟩,(R u85 Z1066 85),Z2022,Z3198⟩,⟨⟨Z476,Z4074,Z476,Z476⟩,(R u121 Z1265 121),(R u101 Z2317 101),Z3501⟩,⟨Z660,Z1580,Z2475,Z3722⟩,⟨Z817,Z1828,Z2803,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3941,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z908 u50 50),(R u101 Z1889 101),Z2887⟩,⟨⟨Z191,Z4019,Z191,Z191⟩,(R u21 Z1133 21),Z2054,(R Z3312 u127 127)⟩,⟨⟨Z539,Z4100,Z539,Z539⟩,(R Z1390 u92 92),Z2365,Z3569⟩,⟨Z757,Z1642,(R u115 (R Z2644 u113 113) 115),Z3826⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3959,(R u65 Z71 65),(R u65 Z71 65)⟩,Z970,(R u101 Z1935 101),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R Z349 u69 69),Z4038,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1189,(R (R Z2139 u41 41) u44 44),Z3351⟩,⟨⟨Z559,Z4124,Z559,Z559⟩,(R u94 Z1532 94),Z2387,Z3632⟩,⟨Z784,Z1749,(R u115 Z2682 115),Z3874⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3978,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1018,(R u101 Z1988 101),(R (R (R Z3101 u92 92) u108 108) u122 122)⟩,⟨⟨(R u65 Z450 65),Z4059,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1219,(R Z2220 u108 108),Z3437⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4159,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,Z1553,(R Z2429 u127 127),Z3663⟩,⟨Z805,(R u115 Z1797 115),Z2753,Z3903⟩⟩,⟨⟨⟨Z173,Z3996,Z173,Z173⟩,Z1076,Z2029,(R u63 Z3231 63)⟩,⟨⟨Z484,Z4079,Z484,Z484⟩,(R u121 Z1277 121),Z2329,Z3509⟩,⟨(R Z669 u69 69),Z1587,Z2485,Z3746⟩,⟨Z821,(R Z1842 u44 44),(R Z2829 u51 51),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3945,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u114 Z925 114),(R u101 Z1895 101),Z2907⟩,⟨⟨Z288,Z4023,Z288,Z288⟩,(R u85 Z1156 85),Z2058,Z3318⟩,⟨⟨Z544,Z4108,Z544,Z544⟩,(R (R (R Z1470 u25 25) u30 30) u61 61),Z2369,Z3577⟩,⟨Z772,(R Z1657 u92 92),Z2665,Z3831⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3964,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u115 Z981 115),(R u101 Z1939 101),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z400,Z4044,Z400,Z400⟩,Z1197,(R (R Z2168 u74 74) u122 122),Z3403⟩,⟨⟨Z565,Z4130,Z565,Z565⟩,(R u94 Z1538 94),(R u63 Z2392 63),Z3641⟩,⟨Z788,(R u114 Z1754 114),(R u114 Z2686 114),Z3883⟩⟩,⟨⟨⟨Z149,Z3983,Z149,Z149⟩,(R Z1039 u92 92),(R u101 Z1998 101),(R u121 Z3138 121)⟩,⟨⟨Z463,Z4063,Z463,Z463⟩,Z1223,(R u37 Z2278 37),Z3452⟩,⟨(R (R (R Z617 u74 74) u92 92) u108 108),Z1559,Z2437,Z3670⟩,⟨Z809,(R u115 Z1801 115),(R Z2778 u50 50),Z3907⟩⟩,⟨⟨⟨Z177,Z4000,Z177,Z177⟩,(R u94 (R u85 Z1104 85) 94),Z2042,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z518,Z4083,Z518,Z518⟩,(R u94 Z1319 94),Z2340,Z3515⟩,⟨Z675,(R Z1603 u127 127),(R u114 Z2583 114),Z3760⟩,⟨Z825,Z1848,(R u115 Z2851 115),Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3931,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R u65 Z862 65) 85),(R Z1868 u108 108),Z2869⟩,⟨⟨Z182,Z4010,Z182,Z182⟩,(R u85 Z1109 85),Z2047,Z3305⟩,⟨⟨Z524,Z4093,Z524,Z524⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2351,Z3524⟩,⟨(R u94 Z705 94),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3800⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3950,(R u1 Z44 1),(R u1 Z44 1)⟩,Z941,(R u37 Z1906 37),(R u121 Z2935 121)⟩,⟨⟨Z331,Z4030,Z331,Z331⟩,(R u85 Z1168 85),(R u121 Z2100 121),Z3325⟩,⟨⟨Z550,Z4114,Z550,Z550⟩,(R u85 Z1487 85),Z2374,Z3614⟩,⟨Z777,(R u101 (R u65 Z1698 65) 101),(R u115 (R u114 Z2675 114) 115),Z3861⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3969,(R u65 Z115 65),(R u65 Z115 65)⟩,Z996,(R u37 Z1961 37),(R u121 (R u115 Z3039 115) 121)⟩,⟨⟨Z406,Z4050,Z406,Z406⟩,Z1205,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3422⟩,⟨⟨(R Z587 u44 44),Z4138,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u94 Z1543 94),Z2409,Z3652⟩,⟨Z793,Z1760,Z2693,Z3896⟩⟩,⟨⟨⟨Z157,Z3988,Z157,Z157⟩,(R u85 Z1060 85),Z2016,(R u94 Z3188 94)⟩,⟨⟨Z473,Z4069,Z473,Z473⟩,Z1228,(R u101 Z2310 101),Z3488⟩,⟨Z647,(R u63 Z1569 63),(R (R Z2460 u44 44) u64 64),Z3718⟩,⟨Z814,Z1818,Z2794,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3937,(R u65 Z25 65),(R u65 Z25 65)⟩,Z894,(R u37 Z1875 37),(R Z2883 u64 64)⟩,⟨⟨Z186,Z4014,Z186,Z186⟩,Z1129,Z2051,Z3309⟩,⟨⟨Z532,Z4097,Z532,Z532⟩,(R (R Z1367 u25 25) u59 59),Z2359,Z3564⟩,⟨Z730,(R u94 Z1635 94),(R u115 (R Z2641 u113 113) 115),Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3956,(R u65 Z65 65),(R u65 Z65 65)⟩,Z967,(R u101 Z1932 101),(R u121 Z2941 121)⟩,⟨⟨Z343,Z4035,Z343,Z343⟩,Z1180,Z2112,Z3337⟩,⟨⟨Z556,Z4120,Z556,Z556⟩,(R u94 Z1527 94),Z2382,Z3618⟩,⟨Z781,Z1727,(R u115 Z2679 115),Z3866⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3975,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1013 u28 28),(R u101 Z1985 101),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4054,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1216,(R Z2217 u108 108),Z3433⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4156,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u94 Z1547 94),Z2417,Z3658⟩,⟨Z797,(R Z1788 u51 51),(R u101 (R u85 Z2736 85) 101),Z3900⟩⟩,⟨⟨⟨Z161,Z3993,Z161,Z161⟩,(R u85 Z1068 85),Z2023,(R u94 Z3199 94)⟩,⟨⟨Z477,Z4075,Z477,Z477⟩,(R u121 Z1268 121),(R u101 Z2320 101),Z3505⟩,⟨(R Z665 u69 69),Z1582,(R Z2482 u108 108),Z3724⟩,⟨Z818,Z1837,Z2806,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3942,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u114 Z922 114),(R u101 Z1890 101),Z2900⟩,⟨⟨Z284,Z4020,Z284,Z284⟩,(R u21 Z1142 21),Z2055,(R Z3313 u127 127)⟩,⟨⟨Z541,Z4103,Z541,Z541⟩,(R Z1391 u92 92),Z2366,Z3570⟩,⟨Z761,(R u94 Z1646 94),(R u115 (R Z2646 u113 113) 115),Z3827⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3961,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u115 Z971 115),(R u101 Z1936 101),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z353,Z4039,Z353,Z353⟩,Z1193,(R (R Z2164 u108 108) u122 122),Z3388⟩,⟨⟨Z560,Z4127,Z560,Z560⟩,(R u94 Z1533 94),(R u63 Z2388 63),Z3633⟩,⟨Z785,(R u114 Z1750 114),(R u115 Z2683 115),Z3875⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3979,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1036 u92 92),(R u101 Z1995 101),(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨⟨(R Z455 u74 74),Z4060,(R Z455 u74 74),(R Z455 u74 74)⟩,Z1220,(R Z2221 u108 108),Z3439⟩,⟨⟨(R (R (R Z614 u74 74) u92 92) u108 108),Z4162,(R (R (R Z614 u74 74) u92 92) u108 108),(R (R (R Z614 u74 74) u92 92) u108 108)⟩,Z1554,(R Z2432 u127 127),Z3665⟩,⟨Z806,Z1798,Z2767,Z3904⟩⟩,⟨⟨⟨Z174,Z3997,Z174,Z174⟩,(R u21 Z1077 21),Z2030,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z512,Z4080,Z512,Z512⟩,Z1282,Z2330,Z3510⟩,⟨(R Z670 u69 69),Z1591,(R Z2486 u108 108),Z3756⟩,⟨Z822,(R Z1843 u44 44),(R u115 Z2838 115),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3946,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u114 Z927 114),(R u101 Z1896 101),Z2908⟩,⟨⟨(R Z294 u69 69),Z4024,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1157 85),Z2059,Z3319⟩,⟨⟨Z545,Z4109,Z545,Z545⟩,(R u94 (R u85 Z1475 85) 94),Z2370,Z3578⟩,⟨Z773,Z1659,Z2666,Z3832⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3965,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u115 Z982 115),(R u101 Z1941 101),(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z401,Z4045,Z401,Z401⟩,Z1199,(R (R (R Z2169 u74 74) u108 108) u122 122),Z3408⟩,⟨⟨Z566,Z4131,Z566,Z566⟩,(R u94 Z1539 94),(R u63 Z2394 63),Z3644⟩,⟨Z789,(R u114 Z1755 114),(R u114 Z2687 114),Z3884⟩⟩,⟨⟨⟨Z150,Z3984,Z150,Z150⟩,(R Z1040 u92 92),(R u101 Z1999 101),(R u121 Z3150 121)⟩,⟨⟨Z466,Z4065,Z466,Z466⟩,Z1224,(R u37 Z2285 37),Z3454⟩,⟨Z618,(R u63 Z1560 63),(R (R Z2456 u44 44) u64 64),Z3680⟩,⟨Z810,(R u115 Z1808 115),(R u114 Z2790 114),Z3908⟩⟩,⟨⟨⟨Z178,Z4006,Z178,Z178⟩,(R u85 Z1105 85),Z2043,Z3301⟩,⟨⟨Z519,Z4084,Z519,Z519⟩,(R (R (R Z1338 u74 74) u92 92) u122 122),Z2341,Z3517⟩,⟨Z684,Z1606,(R u114 Z2586 114),Z3761⟩,⟨Z827,Z1850,(R Z2856 u127 127),Z3927⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
