import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2743024 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16912449571) (lf 57349) (lf 57349)) (lf 100617059360903) (lf 56630151028807) (lf 7248412720)) (node (node (lf 112710479126669) (lf 15772336214) (lf 112710479126669) (lf 112710479126669)) (lf 8781505959783715618958) (lf 14966989007) (lf 8389615707)) (node (lf 47832446984199) (lf 136902151184567) (lf 16711950489) (lf 3195179)) (node (lf 122608365592719) (lf 35738356146207) (lf 53332488618016) (lf 12886147136))) (node (node (node (lf 1409359877) (lf 13087719478) (lf 1409359877) (lf 1409359877)) (lf 483375) (lf 1646665) (lf 2007267)) (node (node (lf 1187857) (lf 138553901154406) (lf 1187857) (lf 1187857)) (lf 97318457409680) (lf 5436448841) (lf 563013732344234044)) (node (lf 118209782145159) (lf 12685107355) (lf 68725987057741) (lf 3162439)) (node (lf 53330676293649) (lf 12819325087) (lf 61029808136231) (lf 100066027552796))) (node (node (node (lf 1543577607) (lf 126456722931776) (lf 1543577607) (lf 1543577607)) (lf 7315234853) (lf 1695939) (lf 8121131061)) (node (lf 10134659219) (lf 522450545680990228) (lf 1794259) (lf 17249050873)) (node (lf 120407194837147) (lf 68723839311917) (lf 14832738461) (lf 3228003)) (node (lf 123705863938193) (lf 141300197744829) (lf 1925227) (lf 105563719991326))) (node (node (node (lf 4899020807) (lf 1925315) (lf 4899020807) (lf 4899020807)) (lf 4228243495) (lf 15906513101) (lf 7986667575)) (node (lf 99516339658901) (lf 531454995955236886) (lf 531476438915268630) (lf 3178761)) (node (lf 6936696433977169445004) (lf 106115557138589) (lf 15101321375) (lf 100065222246416)) (node (lf 6778363941) (lf 680003) (lf 110016824868412175078228012) (lf 1335363)))) (node (node (node (node (lf 9518817198302440767492) (lf 12080144436) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 819750800901554310) (lf 56629748359175) (lf 1007735)) (node (node (lf 918828891648401540) (lf 126458870415456) (lf 918828891648401540) (lf 918828891648401540)) (lf 401455) (lf 16040714439) (lf 16980598971)) (node (lf 100615582834835) (lf 136901614280857) (lf 6241869907) (lf 3326251)) (node (lf 8191210140627843104910) (lf 11732412989545260630046) (lf 17248821457) (lf 14362542166))) (node (node (node (lf 4630683653) (lf 12214632502) (lf 4630683653) (lf 4630683653)) (lf 1532077) (lf 43985364631620) (lf 2023651)) (node (node (lf 97316511015049) (lf 16913358972) (lf 97316511015049) (lf 97316511015049)) (lf 3557187603) (lf 53331750363153) (lf 9445872513900345000124)) (node (lf 10805780631) (lf 9224227824150620029082) (lf 12839366271999406604316) (lf 3162443)) (node (lf 106113677910173) (lf 12819226783) (lf 531485236082032678) (lf 109961632350236))) (node (node (node (lf 4764917767) (lf 138551351017536) (lf 4764917767) (lf 4764917767)) (lf 12685025453) (lf 1925339) (lf 16980582645)) (node (lf 1220629) (lf 134702859493557) (lf 1728661) (lf 17248821441)) (node (lf 1286173) (lf 68723570810909) (lf 53332690034775) (lf 3162479)) (node (lf 123708011454609) (lf 141300197728433) (lf 1007723) (lf 123155906297886))) (node (node (node (lf 9740205138888510980100) (lf 16913031292) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 7449600047) (lf 13758931085) (lf 2023655)) (node (lf 12147957909) (lf 101717107859607) (lf 1843415) (lf 3227925)) (node (lf 8117414157133615890572) (lf 139101174472861) (lf 14967038111) (lf 117657408552976)) (node (lf 55528894341157) (lf 1728707) (lf 7449927759) (lf 14362632278)))) (node (node (node (node (lf 1597573) (lf 123157382692916) (lf 1597573) (lf 1597573)) (lf 3288653833) (lf 98531217821735768159698950) (lf 1007699)) (node (node (lf 96217938927759) (lf 138553498501216) (lf 96217938927759) (lf 96217938927759)) (lf 4362477613) (lf 16040714383) (lf 68727732019293)) (node (lf 100615582834823) (lf 1116998273120764056) (lf 14832853147) (lf 3211583)) (node (lf 35736342749213) (lf 106115691372719) (lf 106993846205060452603936802) (lf 1245291))) (node (node (node (lf 10000343173) (lf 136351656640566) (lf 10000343173) (lf 10000343173)) (lf 1532067) (lf 15638012103) (lf 2056403)) (node (lf 7674638247921714299016) (lf 12550840499) (lf 123709085573265) (lf 17248936127)) (node (lf 12416458905) (lf 68723839311931) (lf 16980353243) (lf 3293515)) (node (lf 123705863954585) (lf 35738356162593) (lf 9076870068535266394278) (lf 126454307012636))) (node (node (node (lf 13355786375) (lf 14362894422) (lf 13355786375) (lf 13355786375)) (lf 15906218149) (lf 6241787981) (lf 16980549813)) (node (lf 1243022085866012676) (lf 9002839869819446395028) (lf 1761367) (lf 3187075)) (node (lf 51129505521677) (lf 95509714816837451367415836) (lf 53332689936415) (lf 3342703)) (node (lf 417827) (lf 9445602264933595545776) (lf 2056427) (lf 138549069316126))) (node (node (node (lf 84122371432581) (lf 13422649416) (lf 84122371432581) (lf 84122371432581)) (lf 11879702671) (lf 1695823) (lf 16577781943)) (node (lf 12147925125) (lf 9076653869361651925142) (lf 14430052505) (lf 3227927)) (node (lf 52231030448159) (lf 139100905906333) (lf 53332690051153) (lf 136349106503696)) (node (lf 1368103) (lf 55530236715013) (lf 16040911023) (lf 1335396)))) (node (node (node (node (lf 1335443) (lf 15772057652) (lf 1335443) (lf 1335443)) (lf 3221536776) (lf 127008023044231) (lf 679987)) (node (node (lf 113810124955783) (lf 16643981412) (lf 113810124955783) (lf 113810124955783)) (lf 4362477585) (lf 5436465225) (lf 563017031416119388)) (node (lf 118209782145171) (lf 8254890043) (lf 1810525) (lf 3195205)) (node (lf 53330676293663) (lf 12953575599) (lf 522476937181675556) (lf 86871887822876))) (node (node (node (lf 13221601413) (lf 109964048269376) (lf 13221601413) (lf 13221601413)) (lf 3288703013) (lf 1695949) (lf 1728691)) (node (lf 1204243) (lf 1482805) (lf 1728595) (lf 1153058960070918334)) (node (lf 50029859676187) (lf 35738221977645) (lf 15101304989) (lf 3342685)) (node (lf 88521223381137) (lf 35738289045536) (lf 9076870067985174806694) (lf 10603487262))) (node (node (node (lf 13355901063) (lf 1597540) (lf 13355901063) (lf 13355901063)) (lf 1433647) (lf 7315628109) (lf 8121147479)) (node (lf 99516339626131) (lf 34638307581975) (lf 531476438915366982) (lf 3260675)) (node (lf 3394345040695296950284) (lf 103916399665309) (lf 12913148743045081579550) (lf 10201726992)) (node (lf 1466531) (lf 9445602263833815416992) (lf 7315693613) (lf 12215148598))) (node (node (node (lf 9887797121270329483268) (lf 123159664394326) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040452263) (lf 6375989319) (lf 17249018041)) (node (lf 47832446984211) (lf 106115288719541) (lf 1843353) (lf 3211553)) (node (lf 122606218076303) (lf 35738356244535) (lf 53332622934096) (lf 1245219)) (node (lf 6912663591) (lf 13758931077) (lf 7315529777) (lf 1335403))))) (node (node (node (node (node (lf 286725) (lf 16912769148) (lf 286725) (lf 286725)) (lf 127005875364007) (lf 43435608825863) (lf 1007733)) (node (node (lf 95118293049477) (lf 136353804124246) (lf 95118293049477) (lf 95118293049477)) (lf 1450033) (lf 16040730831) (lf 8389615675)) (node (lf 10256632915856606773254) (lf 136901614297241) (lf 16711753881) (lf 3244331)) (node (lf 7010483411371519295630) (lf 34638576148511) (lf 15101321437) (lf 1245251))) (node (node (node (lf 2483101701) (lf 109963377180726) (lf 2483101701) (lf 2483101701)) (lf 483363) (lf 40136939708425) (lf 2007251)) (node (node (lf 2951695242168969052168) (lf 16643981419) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 1466419) (lf 6510223437) (lf 141304224522429)) (node (lf 7895918115861830975622) (lf 16845873339) (lf 53332555702301) (lf 3211591)) (node (lf 10625612834976808796176) (lf 105015642808479) (lf 531485236082262086) (lf 105563585773596))) (node (node (node (lf 2617319431) (lf 12885778496) (lf 2617319431) (lf 2617319431)) (lf 7315365933) (lf 1794255) (lf 8389566565)) (node (lf 10403111059) (lf 522446697188851732) (lf 1728659) (lf 17249050849)) (node (lf 120409073885339) (lf 68723839311901) (lf 16980353181) (lf 3309923)) (node (lf 123708011454621) (lf 106115691389105) (lf 893035) (lf 10603749406))) (node (node (node (lf 1140924421) (lf 16643981379) (lf 1140924421) (lf 1140924421)) (lf 3154436111) (lf 14027432077) (lf 2040055)) (node (lf 10537345173) (lf 531458844581478422) (lf 14967038151) (lf 3326217)) (node (lf 8117288054694580748428) (lf 139101174472885) (lf 14967070935) (lf 105562780467216)) (node (lf 3557072901) (lf 811075) (lf 139104127393965) (lf 1597603)))) (node (node (node (node (lf 1106053) (lf 13087703092) (lf 1106053) (lf 1106053)) (lf 1035923583015338118) (lf 56630687948871) (lf 974931)) (node (node (lf 918828892453707908) (lf 15033262176) (lf 918828892453707908) (lf 918828892453707908)) (lf 4362477615) (lf 13893165199) (lf 2056411)) (node (lf 87421443301511) (lf 1116998273120780468) (lf 8255152219) (lf 3178813)) (node (lf 8191210140627843072142) (lf 106115691405495) (lf 9445746397716005126304) (lf 15033630816))) (node (node (node (lf 4630814725) (lf 126456051843126) (lf 4630814725) (lf 4630814725)) (lf 1925293) (lf 40136872591368) (lf 2023635)) (node (node (lf 114910844559501) (lf 138555109113976) (lf 114910844559501) (lf 114910844559501)) (lf 3959873587) (lf 5436416017) (lf 9445872513899808129212)) (node (lf 101715094462601) (lf 1548349) (lf 12839492372788972978204) (lf 3195211)) (node (lf 123705863954589) (lf 7084410014100092207262) (lf 128108608413863) (lf 117658213859356))) (node (node (node (lf 4765048839) (lf 13422362691) (lf 4765048839) (lf 4765048839)) (lf 15906250925) (lf 1053962173398220994) (lf 2040053)) (node (lf 29139004465171) (lf 6936804533563976614036) (lf 2007261) (lf 141304224751809)) (node (lf 51129237069845) (lf 68723570745373) (lf 53332690034719) (lf 3211631)) (node (lf 1335331) (lf 141300197728417) (lf 1941739) (lf 10604019742))) (node (node (node (lf 84122371432583) (lf 117661166649416) (lf 84122371432583) (lf 84122371432583)) (lf 4058562945784431820814) (lf 15906611405) (lf 2023639)) (node (lf 99516339626117) (lf 105015642742935) (lf 1761481) (lf 3293461)) (node (lf 1302559) (lf 103915996946589) (lf 14966972575) (lf 123154966773776)) (node (lf 99517413499013) (lf 1859779) (lf 7449927727) (lf 15033172003)))) (node (node (node (node (lf 1204359) (lf 12080414772) (lf 1204359) (lf 1204359)) (lf 3288637449) (lf 127007486189767) (lf 1007667)) (node (node (lf 113810124972175) (lf 15435874404) (lf 113810124972175) (lf 113810124972175)) (lf 4362477585) (lf 8781650092566125265038) (lf 68727732019261)) (node (lf 118209782161559) (lf 1531963) (lf 14967070875) (lf 3277119)) (node (lf 53328528793629) (lf 106115691372703) (lf 1053968771877191842) (lf 1925272))) (node (node (node (lf 11074084997) (lf 138550679928886) (lf 11074084997) (lf 11074084997)) (lf 1925307) (lf 647245) (lf 2056371)) (node (lf 7674638256168252850316) (lf 12148170899) (lf 114912724066449) (lf 17248805055)) (node (lf 12416393353) (lf 33539064504349) (lf 14832853149) (lf 3342667)) (node (lf 106113677910161) (lf 35738221944865) (lf 8781695141208057757862) (lf 15771861020))) (node (node (node (lf 10134610055) (lf 15033172035) (lf 10134610055) (lf 10134610055)) (lf 12684992653) (lf 7315529805) (lf 2007221)) (node (lf 86321931657363) (lf 9002857884217955877012) (lf 52232641470535) (lf 3195139)) (node (lf 51131384602653) (lf 106115557187765) (lf 52232909938719) (lf 3252619)) (node (lf 811043) (lf 9445602264933595545760) (lf 1941613) (lf 12080021539))) (node (node (node (lf 110510650499205) (lf 15772221512) (lf 110510650499205) (lf 110510650499205)) (lf 16040468655) (lf 5436465223) (lf 16577650871)) (node (lf 1237015) (lf 9076626847213796245654) (lf 16711868569) (lf 3277079)) (node (lf 122606352326807) (lf 9298023808194401697964) (lf 53332690051105) (lf 138548129792016)) (node (lf 3691372583) (lf 11953832472922519257092) (lf 16040714415) (lf 15435874339)))) (node (node (node (node (lf 1597587) (lf 136351522422836) (lf 1597587) (lf 1597587)) (lf 3221520392) (lf 8486466157489772093634) (lf 4501537042519412064306)) (node (node (lf 113811198828687) (lf 16912449636) (lf 113811198828687) (lf 113811198828687)) (lf 106114751783057) (lf 6510223439) (lf 563017031416119356)) (node (lf 100615985488007) (lf 4228341811) (lf 68725987057755) (lf 3227973)) (node (lf 35736342732817) (lf 12953575583) (lf 522473088689405988) (lf 10469269532))) (node (node (node (lf 11074183301) (lf 117660629778496) (lf 11074183301) (lf 11074183301)) (lf 4094042157) (lf 1679555) (lf 9224480056518695862450)) (node (lf 1543675923) (lf 33538661834789) (lf 6107619411) (lf 1153058959534047422)) (node (lf 10404369013426501148690) (lf 35738221977629) (lf 123709890863261) (lf 3211615)) (node (lf 106113677893785) (lf 35738154827808) (lf 136904835915977) (lf 10940039198))) (node (node (node (lf 13356032135) (lf 15436636262) (lf 13356032135) (lf 13356032135)) (lf 3288719399) (lf 7315496973) (lf 8121147447)) (node (lf 10537312403) (lf 279253416822489110) (lf 423386199232135190) (lf 3293443)) (node (lf 3394471143134332141580) (lf 139100906021045) (lf 15101321435) (lf 85771570872336)) (node (lf 1859747) (lf 1597507) (lf 8389501005) (lf 12885426211))) (node (node (node (lf 86321394720901) (lf 14362116182) (lf 86321394720901) (lf 86321394720901)) (lf 12819226767) (lf 7449731143) (lf 16712016057)) (node (lf 30238650327047) (lf 101717107974297) (lf 2040009) (lf 3227943)) (node (lf 122608365592731) (lf 35738356244511) (lf 53332622934048) (lf 1335448)) (node (lf 6912532487) (lf 918844288368394372) (lf 7382859856) (lf 1925283))))) (node (node (node (node (node (lf 155655) (lf 100067638165556) (lf 155655) (lf 155655)) (lf 127005338427527) (lf 56630687899719) (lf 958547)) (node (node (lf 112710479093893) (lf 138552827412566) (lf 112710479093893) (lf 112710479093893)) (lf 4362477615) (lf 14027448463) (lf 2072827)) (node (lf 10256777031044682629126) (lf 106115288703129) (lf 1117015867253129368) (lf 3260715)) (node (lf 8191075032088930599054) (lf 34638307647519) (lf 17248821469) (lf 1597592))) (node (node (node (lf 4630585349) (lf 117659958689846) (lf 4630585349) (lf 4630585349)) (lf 10994736881380318609442) (lf 44535120453641) (lf 2007219)) (node (node (lf 2951695242168969035784) (lf 16644923512) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 3691421747) (lf 53331750395921) (lf 9445872513900345131228)) (node (lf 7896026202252887867526) (lf 12819325083) (lf 68725987057693) (lf 3227975)) (node (lf 88521357631641) (lf 12819292335) (lf 531485236082262054) (lf 10469531676))) (node (node (node (lf 4764803079) (lf 15772155968) (lf 4764803079) (lf 4764803079)) (lf 7315234829) (lf 1925327) (lf 8389566517)) (node (lf 14161207443) (lf 522450545680875540) (lf 14430134419) (lf 17249050817)) (node (lf 981886983818403986) (lf 33538661785629) (lf 9298167940976811278492) (lf 3342691)) (node (lf 106113677861009) (lf 106115691323553) (lf 909419) (lf 13087522846))) (node (node (node (lf 4899020805) (lf 16644595832) (lf 4899020805) (lf 4899020805)) (lf 7449468967) (lf 14832738501) (lf 16712130791)) (node (lf 99516071190661) (lf 105015777091751) (lf 14430036119) (lf 3326221)) (node (lf 8117414157133615939732) (lf 106115557073053) (lf 14967070879) (lf 9664225296)) (node (lf 6778429477) (lf 1614019) (lf 130307833036972) (lf 13423108168)))) (node (node (node (node (lf 1204357) (lf 109963242962996) (lf 1204357) (lf 1204357)) (lf 3288653861) (lf 56630687883271) (lf 974899)) (node (node (lf 1171471) (lf 15772418144) (lf 1171471) (lf 1171471)) (lf 4362477613) (lf 16040845519) (lf 2056379)) (node (lf 100615985504407) (lf 1116994424628740248) (lf 4501428942933745877018) (lf 3244349)) (node (lf 8191210140077751713934) (lf 106115691405471) (lf 1859683) (lf 1245284))) (node (node (node (lf 2508919334607006007301) (lf 12214689846) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 1532079) (lf 43985364631560) (lf 2023603)) (node (lf 6493974569610265067656) (lf 3691405331) (lf 6510223377) (lf 9335178535360133824700)) (node (lf 10268893321) (lf 35738222026805) (lf 15101305051) (lf 3244363)) (node (lf 88521357598865) (lf 1581121) (lf 131407143297191) (lf 123155772080156))) (node (node (node (lf 10134560903) (lf 13423370312) (lf 10134560903) (lf 10134560903)) (lf 12684992677) (lf 1679437) (lf 16712114357)) (node (lf 29139004465157) (lf 9002857885867424759972) (lf 1810581) (lf 1157563659344150720)) (node (lf 33537319477269) (lf 95507501207548606221221916) (lf 53332690001999) (lf 3285391)) (node (lf 303139) (lf 141300197695665) (lf 1958123) (lf 15771877406))) (node (node (node (lf 110510650499207) (lf 123158724870216) (lf 110510650499207) (lf 110510650499207)) (lf 11879702695) (lf 14832738445) (lf 2023607)) (node (lf 10537312389) (lf 7010591510958326464662) (lf 2040023) (lf 3326229)) (node (lf 34636831121431) (lf 139100905971885) (lf 8265145767599913156766) (lf 9664495632)) (node (lf 98967590576290) (lf 1613893) (lf 13503516619794991923246) (lf 15033720928)))) (node (node (node (node (lf 1335431) (lf 126455917625396) (lf 1335431) (lf 1335431)) (lf 3221536804) (lf 127007083520135) (lf 811091)) (node (node (lf 113811198713999) (lf 876644) (lf 113811198713999) (lf 113811198713999)) (lf 532529) (lf 1712209) (lf 68727731888189)) (node (lf 100615985488019) (lf 4228358203) (lf 16846119067) (lf 3350935)) (node (lf 35736342749201) (lf 12953575607) (lf 59930162520101) (lf 16644243576))) (node (node (node (lf 13221568645) (lf 12885450816) (lf 13221568645) (lf 13221568645)) (lf 1053944579064430754) (lf 745551) (lf 1859795)) (node (lf 7674638256168252850312) (lf 12550856883) (lf 123709085556881) (lf 1153058960071049438)) (node (lf 6789122479188201341064) (lf 68723570860085) (lf 15101305037) (lf 3178845)) (node (lf 123705863954577) (lf 35738289143856) (lf 9076843046387410583718) (lf 136349911810076))) (node (node (node (lf 11208351879) (lf 15033983072) (lf 11208351879) (lf 11208351879)) (lf 15906349229) (lf 6241755205) (lf 2023543)) (node (lf 99516071190675) (lf 9002857885867424645268) (lf 47834326425623) (lf 3227907)) (node (lf 51131384569877) (lf 106115557187741) (lf 52232641437727) (lf 3187075)) (node (lf 1351843) (lf 9445602264933595480224) (lf 8389501029) (lf 12080930868))) (node (node (node (lf 110511187435657) (lf 136352864600136) (lf 110511187435657) (lf 110511187435657)) (lf 12819226791) (lf 6376005711) (lf 2039929)) (node (lf 30238650327059) (lf 9076653869361651826838) (lf 1843401) (lf 3326235)) (node (lf 87421577519247) (lf 9298023808194401632412) (lf 53332689952801) (lf 10470227996)) (node (lf 6912598055) (lf 11953940561512599404548) (lf 1076488969238724782) (lf 15436374118)))) (node (node (node (node (lf 873787397950718084) (lf 138550545711156) (lf 873787397950718084) (lf 873787397950718084)) (lf 385069) (lf 7896134315035445444742) (lf 2023669)) (node (node (lf 927837190414786694) (lf 15772467302) (lf 927837190414786694) (lf 927837190414786694)) (lf 106114751766673) (lf 53331750412305) (lf 563017031415988284)) (node (lf 118208171532423) (lf 4501284810151336230938) (lf 53332555816989) (lf 3293509)) (node (lf 53328528777233) (lf 105015911309471) (lf 522476937181429796) (lf 10940022812))) (node (node (node (lf 13221798021) (lf 123158187999296) (lf 13221798021) (lf 13221798021)) (lf 7315267629) (lf 1794253) (lf 8389599349)) (node (lf 3422724115) (lf 270245118056103956) (lf 5839151123) (lf 1153056760510791870)) (node (lf 87421711769747) (lf 68723839311925) (lf 139103322218653) (lf 3293535)) (node (lf 123705863938201) (lf 106115691421881) (lf 15638249672) (lf 98966650126366))) (node (node (node (lf 7305658333200028598407) (lf 1925187) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4228259887) (lf 14027432133) (lf 7986798679)) (node (lf 12147925139) (lf 531458844581576742) (lf 531476438915366934) (lf 3326211)) (node (lf 103914386186381) (lf 139100906021021) (lf 15101321431) (lf 86871082516496)) (node (lf 1351717) (lf 565315) (lf 8389500973) (lf 12886237248))) (node (node (node (lf 95117487743109) (lf 126458199326806) (lf 95117487743109) (lf 95117487743109)) (lf 16040583343) (lf 7449862223) (lf 9445854497302812360888)) (node (lf 47830836371463) (lf 136901614297269) (lf 1646745) (lf 3326247)) (node (lf 122606218043535) (lf 35738356211759) (lf 436900847076114464) (lf 12080840756)) (node (lf 56628540137479) (lf 1630279) (lf 7382859824) (lf 16643981347))))) (node (node (node (node (node (lf 286739) (lf 105565196386356) (lf 286739) (lf 286739)) (lf 127005875298439) (lf 47833655336967) (lf 958515)) (node (node (lf 112711552966797) (lf 15033204832) (lf 112711552966797) (lf 112711552966797)) (lf 3288719377) (lf 14966972615) (lf 16980599003)) (node (lf 87421443301523) (lf 136902151184565) (lf 6376104027) (lf 3309867)) (node (lf 8191210140627843104918) (lf 11732417495893935505438) (lf 141302345474257) (lf 13423018056))) (node (node (node (lf 2483200005) (lf 123157516910646) (lf 2483200005) (lf 2483200005)) (lf 1433773) (lf 44535120437257) (lf 2056439)) (node (node (lf 97316511015053) (lf 16912449643) (lf 97316511015053) (lf 97316511015053)) (lf 3959857203) (lf 6510223433) (lf 9445872513900345131196)) (node (lf 7896026205551422750854) (lf 16845856923) (lf 68725718491165) (lf 3293511)) (node (lf 88521357631633) (lf 12819292319) (lf 531481387455791142) (lf 13087506460))) (node (node (node (lf 2617434119) (lf 136352327729216) (lf 2617434119) (lf 2617434119)) (lf 11879686309) (lf 1794243) (lf 7852564533)) (node (lf 7748434236364146507923) (lf 103916265447589) (lf 14698569875) (lf 17249018049)) (node (lf 981886983952621714) (lf 68723570810925) (lf 1826911) (lf 3342701)) (node (lf 123708011454617) (lf 106115557105825) (lf 876643) (lf 117658348077086))) (node (node (node (lf 4899086345) (lf 16912449603) (lf 4899086345) (lf 4899086345)) (lf 4228243471) (lf 15906480325) (lf 16712130743)) (node (lf 10268876933) (lf 105015777091735) (lf 9076798001593970114710) (lf 3178773)) (node (lf 8117414157133615939724) (lf 139101174472877) (lf 14967038159) (lf 109960827043856)) (node (lf 6778298373) (lf 1630403) (lf 1957999) (lf 14362001443)))) (node (node (node (node (lf 1335429) (lf 117659824472116) (lf 1335429) (lf 1335429)) (lf 2617548809) (lf 98531217785703672605851654) (lf 1007715)) (node (node (lf 87420906365063) (lf 136354475212896) (lf 87420906365063) (lf 87420906365063)) (lf 401453) (lf 14966972559) (lf 2072701)) (node (lf 118208171548823) (lf 1116998273120780440) (lf 14967087323) (lf 3277117)) (node (lf 1318945) (lf 12953575611) (lf 6913040483) (lf 15436284006))) (node (node (node (lf 9463472261) (lf 15772074038) (lf 9463472261) (lf 9463472261)) (lf 1925295) (lf 43985364615176) (lf 2056419)) (node (lf 7674566190327676371080) (lf 12282405043) (lf 114912858284177) (lf 9445872510601273245884)) (node (lf 12416393367) (lf 35738222026781) (lf 123709890977949) (lf 3260747)) (node (lf 106113677910169) (lf 35738356260897) (lf 9076870068535266394310) (lf 10469802012))) (node (node (node (lf 11208302727) (lf 14362001475) (lf 11208302727) (lf 11208302727)) (lf 11611185293) (lf 5436448837) (lf 2072821)) (node (lf 1243008891726479364) (lf 9002857885867424759956) (lf 1098999269451923604) (lf 3162371)) (node (lf 51129505521685) (lf 95509714830349899919622172) (lf 53332690001951) (lf 3309935)) (node (lf 319523) (lf 7121298999747529801888) (lf 1925347) (lf 136350046027806))) (node (node (node (lf 110511187370119) (lf 13422592072) (lf 110511187370119) (lf 110511187370119)) (lf 12819243183) (lf 15906480269) (lf 16577781975)) (node (lf 12147990677) (lf 9076653869361651925158) (lf 1761433) (lf 3211543)) (node (lf 52229017165847) (lf 139100905971869) (lf 1843297) (lf 15771762704)) (node (lf 94569074278532) (lf 55530505183301) (lf 16040911055) (lf 819235)))) (node (node (node (node (lf 1597575) (lf 12080472116) (lf 1597575) (lf 1597575)) (lf 2550431752) (lf 127008023109831) (lf 811059)) (node (node (lf 96217938911367) (lf 1925220) (lf 96217938911367) (lf 96217938911367)) (lf 401425) (lf 53331750412361) (lf 68726792364093)) (node (lf 118208171532435) (lf 4094124083) (lf 9224371956933029675162) (lf 3178821)) (node (lf 53328528793617) (lf 106115691307167) (lf 522476937181675588) (lf 16912679036))) (node (node (node (lf 11074117765) (lf 13087801408) (lf 11074117765) (lf 11074117765)) (lf 1417261) (lf 12175328519692063703106) (lf 1859763)) (node (lf 7674638256168252833928) (lf 12282388627) (lf 1008921229322191048) (lf 1153058960071049406)) (node (lf 1269787) (lf 68723570860061) (lf 16980386013) (lf 3277149)) (node (lf 123708011454623) (lf 35738289143840) (lf 9076870068535266164902) (lf 138548935098396))) (node (node (node (lf 11208417415) (lf 819267) (lf 11208417415) (lf 11208417415)) (lf 15906218125) (lf 7315497029) (lf 8121147495)) (node (lf 10268876947) (lf 1499191) (lf 52232641372183) (lf 3252619)) (node (lf 51131384569869) (lf 139101174472891) (lf 12913153249393756454942) (lf 3219847)) (node (lf 1368227) (lf 9445602264933327044768) (lf 7315693645) (lf 12214255651))) (node (node (node (lf 900803497552822404) (lf 138551887888456) (lf 900803497552822404) (lf 900803497552822404)) (lf 11745419407) (lf 7449747535) (lf 17249018089)) (node (lf 47830836371475) (lf 9076653868811560468630) (lf 2040033) (lf 3178785)) (node (lf 122606218076311) (lf 1564735) (lf 53332555735073) (lf 10604445726)) (node (lf 3691307015) (lf 13758963909) (lf 7449976913) (lf 1925155)))) (node (node (node (node (lf 1089541) (lf 105565330604086) (lf 1089541) (lf 1089541)) (lf 368675) (lf 8486466154191170060422) (lf 2056437)) (node (node (lf 927837191354310790) (lf 136354877866086) (lf 927837191354310790) (lf 927837191354310790)) (lf 105564995961004) (lf 53331750395977) (lf 563017030879117372)) (node (lf 118209782210711) (lf 12819341499) (lf 68725718605853) (lf 3342661)) (node (lf 53330676293661) (lf 12819325111) (lf 1892455) (lf 98966515908636))) (node (node (node (lf 7231862348606289805445) (lf 12885721152) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4094009381) (lf 1925325) (lf 8121131109)) (node (lf 5570207763) (lf 522450545680990244) (lf 1761491) (lf 1126035162746568894)) (node (lf 102815008792731) (lf 35738221912093) (lf 16980353229) (lf 3318163)) (node (lf 106113677893777) (lf 106115691421873) (lf 16644907208) (lf 100066161770526))) (node (node (node (lf 1122313) (lf 1597547) (lf 1122313) (lf 1122313)) (lf 7449485359) (lf 14832771277) (lf 7986798647)) (node (lf 86321931657349) (lf 531458844581576726) (lf 531472590289027094) (lf 3350935)) (node (lf 121508719730843) (lf 106115557138605) (lf 15101321423) (lf 98965710602256)) (node (lf 3557138469) (lf 581699) (lf 68726792429645) (lf 1597475))) (node (node (node (lf 95118293082253) (lf 14362173526) (lf 95118293082253) (lf 95118293082253)) (lf 16040452239) (lf 14027448519) (lf 2056315)) (node (lf 47832447049751) (lf 106115288719513) (lf 2039961) (lf 3162411)) (node (lf 122608365592727) (lf 35738356211743) (lf 53332622835744) (lf 12215058486)) (node (lf 88859811120685952352403462) (lf 47834058006599) (lf 7382630448) (lf 16644333688))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1362456c40509b1 0x150c3da48af8a9a 0x22c6195833b0d5a 0xbb6176862d05e9) (w 0xb2e165862505a9 0xb5607581eb06d6 0x58217ac2af05e1 0x8d2459c24d049e)) (q (w 0x136a45ac38f0732 0x1aaa26dc4e10c16 0xb3a270c6af0c3e 0x1aae1b0860b860a) (w 0xb72357c40509b5 0x18dc2d848b783e6 0xc840a348b98c5a 0x137245dc16302d2))) (q (q (w 0xb7a45ec60d0c32 0x230607f88bf854a 0x193c461c6850d49 0x4f406c8160918b) (w 0x192436088c2918f 0xe341cb82349187 0xe5e2c785a2871b 0x13fc464c4fd10e9)) (q (w 0x233627d87869197 0x2032467c8cb0f2a 0x1b1435448d189fa 0x1b0442448d38d0a) (w 0x1d5c39548d58d8e 0x71c0d787c891af 0x236e1cd818291b3 0x234a46ec6850d51)))) (q (q (q (w 0x1aa246fc3630ca2 0x2386361868506da 0x238e27c84fd10d9 0x235445586c5108d) (w 0x19b41d382f091cb 0x23a627e883891cf 0x1a9a46dc1af11b5 0x13f441148eb8d0a)) (q (w 0x23b636188dc9047 0x40a477c1bb0f31 0x6940c141038dde 0x23c6074879e8ddf) (w 0xb72479c62d059d 0x612131c26704c6 0xa941614267834a 0x14642e986ac91eb))) (q (q (w 0xb1430382bc91ef 0x1c1c39f8730857b 0xb3a162c225086e 0x23ee06e88f98566) (w 0x23f60d7839b07ad 0x1c2611286df0e11 0x166a47fc66d05e1 0x194435449018c2e)) (q (w 0xddc1dc490386de 0x1bc63a986f0920b 0x23c247ac64111e9 0x91c11a48f181c6) (w 0x1ffc432801c920f 0x24261b782ce90cb 0x1e321cfc39f0469 0x18e4267490b8baa))))) (q (q (q (q (w 0x198c360867c921b 0x21e40e3883a921f 0x6f40dd883c9223 0x6f40d287c89227) (w 0x245633682f2837b 0x23b2383c7070449 0x240a48bc64f0a6e 0x1f1400e49198a7a)) (q (w 0x194448447c58f76 0x79415e4909855e 0x24762ea86a09237 0x15f248fc2950775) (w 0xbf43bf457d833a 0xc2440249218efa 0xafa181c9210606 0xa641dd492183ca))) (q (q (w 0x24962ea869a9247 0x1dda493c1e50f19 0x9d410449298332 0x75c33286bd05ca) (w 0x24ae34286b485cb 0x1d62172c67905c9 0x1d4c36a467980ce 0x8d2496c0090e06)) (q (w 0xafa497c35b06da 0xa543004931854a 0x1cb249ac5d51267 0x183c2cc49378ea6) (w 0x24d625389349273 0x1e3249dc2af05a1 0x1e5c3c08935926a 0xb9433e86c10d8e)))) (q (q (q (w 0x1e1c276841d090e 0x19941f3864b09f6 0xb962d685ab00b6 0x8d22d5c2a505b9) (w 0x166a1aec35d06e2 0x1b7c36e493d83ca 0x1b7e15980c68dbb 0x85247cc0d911f1)) (q (w 0xad411a493f83ca 0x1df418182f49283 0x175441449438efe 0x251e2538580928b) (w 0xeea4a4c5d510f5 0x253614a894b867a 0xee2460c6611181 0x1a3411a494f852a))) (q (q (w 0x254e15282e092a3 0x1e924aac5dd0d35 0x8623b2c765034e 0xd941c64957852a) (w 0x25660d483d907ae 0x224adc64b0cf9 0x61a36ac6d70daa 0x175443746d7827e)) (q (w 0x80c4a082f092bb 0xabc166494183ae 0x2586253842c92bf 0x24ea496c92d0449) (w 0x129c214493b85fa 0x1c0e381822492c7 0x165a4b2c61705b9 0x1cb421b49678c1e)))))) (q (q (q (q (q (w 0x25a61a982348e5b 0x25ae1b583590469 0x145a4b6c8450f46 0x25be34585650282) (w 0xb3a4b8c295127d 0x5e4056424d849a 0x25ce03d816882f3 0xbd24bac2fd12bd)) (q (w 0x1b3c004497785fa 0x4f40c346cf8da2 0x25e61ca86b68da3 0x1afa4a8c5d112a1) (w 0xdfc171497b8aca 0x1a1435b497d8cc2 0xb8c30682da92ff 0x137c30c82e085b7))) (q (q (w 0x183630c84de85c7 0x85a4c0c3a70d7d 0x4f40b2498383ca 0x261e309869c930b) (w 0x3cc0c549898582 0x130c15b863a9317 0x36c09e80c6931b 0x264626182b7131f)) (q (w 0xb924c9c3a10d7d 0x20425b42e589fe 0x26560dc80ad016a 0x60a4cbc14102c9) (w 0xdfc2d54999827a 0x26760c9857a9337 0x1a6a4cfc5d50d31 0x4d24d0c5dd068e)))) (q (q (q (w 0x1cea4d1c0f300be 0x235e2ac843711ae 0xdca4d2c2770159 0x1a344c943738642) (w 0x269e1a487a29327 0x8224b4c35f12d1 0xbf433e49a983ae 0x174c2fe49ab8c9a)) (q (w 0x26be30b8598935b 0x9dc04f49b18586 0x26d630a85a29367 0xa6c4b449b789be) (w 0x22d24dcc3d707a6 0x26ee1e983d9053a 0x26f6006800b0245 0x8d24dfc07f02d1))) (q (q (w 0x92415049c18be2 0x270e1eb83d304e6 0x27161ec82470595 0x271e1b188a912d1) (w 0xd561aa83650469 0x1c624e4c5610d71 0x7bc16647198eae 0xb2a4e5c2290562)) (q (w 0x18542d349cd83ba 0x9b4088820a939f 0x274617782f103ae 0xbca4e9c3fd0b71) (w 0x10ba4eac1f101e6 0xa024ebc0670956 0x80c17749d98122 0x27764e784de93b7))))) (q (q (q (q (w 0xca24efc38b0469 0xe5417749e1827e 0xfb42cd49e38cda 0xc401982ca93cb) (w 0x279e329877c8063 0x9d417580570411 0xbae13789068413 0x16e4483c62f0d6d)) (q (w 0xb424f4c5f10cd2 0x1ada4f5c6210c6e 0x1b7400449ed84e6 0x27be033842e8dbb) (w 0x27c6195837707a5 0x62a4f9c20705e5 0xe941cf49f58122 0x27de1168374873f))) (q (q (w 0x27e61bb85e70d6d 0x1adc4fdc27905dd 0x27f63368685074a 0xabc17a827505e5) (w 0x27fe2c785a484eb 0xb42500c67113b5 0x2c093424d849a 0xcac4e64a03801a)) (q (w 0x28162f386be939b 0xbd2255c4ab0c01 0xdc0b44a07873e 0x282e2c785a69413) (w 0x91c14f4a0d880a 0x281e3368a06941f 0x1d62506c65d1419 0x19b417a4a11852e)))) (q (q (q (w 0x24c24942f5872a 0xabc4fe892e9427 0x285e14b8772942b 0x286602780550159) (w 0x1db250dc2970ecd 0x15c1774a1d852e 0x75c0ec89e2943f 0xd9c1ab82349443)) (q (w 0x288c139897e9447 0x289e31986b6944b 0x1c6a514c39305d9 0x239a49bc437126e) (w 0x28b61578a2b821a 0x1aee35d86270d79 0x49e15782b3024d 0x1af601b824f03dd))) (q (q (w 0x8224d9c0551365 0x75435e420983ae 0x17d62e685f48d7b 0x164a20dc3e70835) (w 0xf9c20e459387d6 0xfee1f283fa883b 0x107a105c1d70415 0x172c2f2441f87ce)) (q (w 0x7be0ea81ee8bcb 0x25d20f6c1d503d9 0x199c4bb49758c9a 0x24ee326893a92ef) (w 0xbd24d5c6671355 0xbec51642f585f2 0xbae0ea82ea945b 0x1782355c0e10d55))))))) (q (q (q (q (q (q (w 0x73c0ff45e18b86 0xfd61ee83f483ff 0x103a208c3df0821 0xf741f9440f87be) (w 0x17b62e285ec87e7 0x23822c8c5c70b21 0x1f744b648e18ca2 0x22b632e88ac92db)) (q (w 0x25f2517c6471279 0x19c44a0497d81fe 0x272e11889ca9283 0x2672458c64f1161) (w 0xf245124a318a4a 0x1b6e36d8008944b 0x22369c6d30011 0x1bfc11240098db2))) (q (q (w 0x1bfe38082248db3 0x10da112c7050449 0x1cac21b47018e52 0x1ca639784368e0b) (w 0x10da395c731086d 0x1d042c844378e66 0x1cc63a285908e5f 0x1c822c8c7430b21)) (q (w 0x1d543a447218eaa 0x1b663aa86d88e67 0x1b4a380c7550e01 0x1d5c37f46d38eae) (w 0x1c163ab87048dff 0x1bea374c7530dd1 0x1d4c38d46fb8ea6 0x1c963a987248e37)))) (q (q (q (w 0x22397c7530e5d 0x1d3411240098e9a 0x1ca63a68728844b 0x1c72375c73f0dd5) (w 0x1cfc393471d8e7e 0x1cf639f873c8e4f 0x1caa36dc73f0db5 0x1c5437a472b8e7e)) (q (w 0x1bf638a86fc8deb 0x1bb2371c7150dc5 0x1c5437246ed8e2a 0x1c56430801c8dcb) (w 0x72220c4410039 0xf9400e43e987d2 0x1cfe3ef801c87cb 0x723a0c85f0039))) (q (q (w 0xf9c00e43db87b6 0xfae1f5801c87cf 0x7221dc43b0039 0x216400e4447888e) (w 0x1d16426801c8e87 0x723a4c8370039 0x214400e474d90d2 0x1d56410801c8ea7)) (q (w 0x723abc85b0039 0x215400e47858f0a 0x202e405801c8fbf 0x112a00ec7a70039) (w 0x1f8c225401b8036 0x46008844a8f4f 0x1e9a00bc0170895 0x1fec38a444b8ff6))))) (q (q (q (q (w 0x164e0ed85928e2b 0x1d0239fc1cb0e7d 0x1f841ed47418ff2 0xfae0ed83ea87b7) (w 0x1642398c1d30e61 0x74c397459183a6 0x1d0e3f887428e5f 0x1d223a2c7e50e89)) (q (w 0x200c3a647498fba 0x1d4e3f487528e9b 0x1d5a3aac7d90ea9 0x1dec3c247578fea) (w 0x1e9e3f687de8f0b 0x723efc7d51015 0x2504176401d8f3a 0x202e32389208fc7))) (q (q (w 0x26c2410c3bf1449 0x7942ce483783ca 0x79448082be909b 0xaa4153892c90a3) (w 0x215615e82c103c6 0xb44126803303dd 0x2146323885090b3 0x4400b801b10c9)) (q (w 0x26bc15f485b914a 0x2186322892490bf 0x21a61bf80ff05bd 0x5a480c6431249) (w 0x1aa2490c55b0abe 0x25062f2892584aa 0x23fa4d7c2a50581 0xcec1dd49b1873e)))) (q (q (q (w 0x8f422b82c4944b 0x28ce2cc859b0b86 0x24ac35c827d0755 0x101c36a4a358d0a) (w 0x28de26e84db097a 0x28e62aa85530e55 0x1a9251dc2990771 0x18fc44d49419282)) (q (w 0x19044094a3d8c7a 0xe641eb4a3f8c7e 0x277a410ca231042 0xf641e9829b053a) (w 0x29061f684ce93bf 0x202a410c82107a5 0xbca430c8610c26 0x9ec0564a199432))) (q (q (w 0xec1664a4384de 0x272e4e582b1148b 0x5a2523c71707e5 0x1a62524c2cb0d7a) (w 0x292e32185990c1e 0x1792526c4a7085d 0x29462358a4f84a2 0x18b435386a9059a)) (q (w 0x7ec4964a538c4e 0x1a1435c4a5583ea 0x29662f385fc94af 0x9440f74a5b8ba6) (w 0xb34167803b14bb 0xee27086a90c66 0x272e15889cb059d 0x297e14e829b0469)))))) (q (q (q (q (q (w 0x298624d84a3086d 0xb4c2f286330d59 0x5a435e807f0102 0x29960fc89fe94c7) (w 0x23de2c088f70c01 0x1474533c54b0af5 0x278615889e094d3 0x29ae2e185c50bf9)) (q (w 0x29b60e781cd0429 0xacc2628117018d 0x297a063c0d9027a 0x13163b0882f0fb2) (w 0xb7a3b0c74f0bd9 0xe4c1784a6f855a 0x19cc15782f9023e 0x165c2e988ea94e3))) (q (q (w 0x29ce1ee83e310ae 0x1efe1ca839b0f7d 0x1aa24afc2f912bd 0x24c05946898d12) (w 0xd44112870e94eb 0x29e6047818a94ef 0x1e8a53dc4690115 0x169a53ec763034e)) (q (w 0x11ac3544a7f83f2 0x11ac298885a9503 0x2a0e34288eb0d52 0x4400b801b0e91) (w 0x2a1e0fb82e0950b 0xbc2544c6c514ad 0x128c2c04a8b85f2 0x170c2e285fa951b)))) (q (q (q (w 0x74c2cc87ee951f 0x17542cb41d3839a 0x172434d88a69523 0x1c2c1a64a938b86) (w 0x2a5618c86d9069b 0x292a54bc395079d 0x8943894a998a4a 0x1afa54dc315070e)) (q (w 0x172454a4a9d872a 0xfea54ac6a10d32 0x133c234c4690072 0x2a7e32980ef02d2) (w 0x1a72550c5c90d31 0x2a9619b8aa38d06 0x1afa553c66b0d7d 0x1b144754a5994b2))) (q (q (w 0xb4c157830e9553 0xa42ce4aab8596 0xfcc36e871e955b 0xb3a38fc3dd0052) (w 0x295a557c2af05f2 0x171c2cc4ab1874e 0x97412d82da9567 0x2ade12e82dc956b)) (q (w 0x1a82550c5c31541 0xcc45514ab98476 0x259e4b386989577 0x169a55ec5df089e) (w 0x163c2cc4abf8092 0x168a561c63f1583 0xd8c5574ac588fa 0x11c55f4ac78ca2))))) (q (q (q (q (w 0x2b262b487d0957f 0xb72565c44f07e5 0x163c2cb4acd86ee 0x2ab60f38aac959f) (w 0x2b4622a84590b39 0x194416986330d51 0x2b5625f84ce95a7 0x2aca505c6571415)) (q (w 0xabc5454ab38b86 0x2b5e24b842c9517 0xeda56cc03d07c9 0x85a56dc33106f6) (w 0x5c3a14add804e 0x2ae256fc0110036 0x1b3435c4ab9847a 0x2b8e1f68ad495c3))) (q (q (w 0x271a4ffc65713fd 0x133a4e3c3631006 0x2b62572c4bf01de 0x21145424ad983aa) (w 0x1196232803e950b 0x2b9e3ad85430ee5 0x139a574c1f105ed 0x1a72104c6bf0412)) (q (w 0x79c2cd4aeb8d02 0xa14146870695db 0x4400b875295df 0xe22578c8810036) (w 0x18bc35f43898e26 0x2bce32f8a648e27 0x194c1b080ef155d 0x2bde1b787b295eb)))) (q (q (q (w 0x23aa1fdc01107f5 0x7c410c4af98d82 0x2bf62f685fc95f7 0x15fa57fc5d50c01) (w 0x2c0e2a38b01894e 0x12da244c4890d7d 0x12942c0447f88fe 0x2c16292857a894b)) (q (w 0x2c1e2e685d10d69 0x139a584c63305a1 0x72585c0f307fa 0x29fa586c0ef01e2) (w 0x1af40b04a7f8cbe 0x3741f34b0f85a6 0x2c4e34086989623 0x2c3258ac3410775))) (q (q (w 0x9e44d44b0d81ba 0x164a2dac5b50b5e 0x291416745938b9e 0x2c5e0fc8214948b) (w 0x9f42fa4b1983ba 0x2c765408af89637 0x276a58fc08102d1 0x25ac16749db8746)) (q (w 0x18e41694b2181de 0x13341654b238d7a 0x10a423c857e964b 0x10045624b27892e) (w 0xfbc2ef8596958b 0x15442bf45df8c86 0x2cae308869c9653 0x22a596c33d0d35)))))))) (q (q (q (q (q (q (q (w 0xbe05980b5005e 0x1b2445a835f1389 0x2716336897e8117 0x20861ca866d1041) (w 0x27ca597c03d03dd 0x1b1441049f38ce2 0x9e42d6820a9663 0x1b144bf4b3380b6)) (q (w 0x2cde2568600966b 0x7ba59cc2730541 0x2cf61688b3b849a 0x22b259fc653059d) (w 0x199433e48ad939e 0x16bc17285b09683 0x2d0e2a7857e85cb 0x1c409a4b458332))) (q (q (w 0x2b25a4c0df168f 0x26a45a5c09104da 0x27ee13e89fa969b 0x2d3e17781f11419) (w 0xabc3338a1f12ed 0x17c451389e2943f 0x15c1054a278406 0x2d4e253860096a3)) (q (w 0x2d561b4854311a5 0x2d5e2c786431521 0xf4c35d827306a9 0x25664ac81a90736) (w 0x25425acc66314ad 0xe7c35d86b913f6 0x6cc52f83ce96b7 0x2d7e36386b896bb)))) (q (q (q (w 0x82a5b0c1dd1495 0x5dc0b14b6384da 0x14844a3417382e6 0xd0455c83ba96cb) (w 0x73c0e882dc96cf 0xa9432d82de96d3 0x2db619e886096d7 0xb2c16782b315b1)) (q (w 0xf7c4b14ad9899e 0x13f43c14b6f87ba 0x562425cb6f1096 0x212c42940d181a2) (w 0x21604288ba82b3 0x1aea0acc4f902b1 0xf7449e484b8abe 0x2dbe320893d87c6))) (q (q (w 0x1ab25b8c5610d75 0x24625b9c64f0a86 0x5643c149198d0a 0x1e0e3608b5882b3) (w 0xc9e19383250d71 0x2d661bf81990771 0x139a5bac6930b2d 0x2c6c35c411d823a)) (q (w 0x19141604b1b8d6a 0xcec1604b77854a 0x2dee15c830a96f3 0x2d525bec5610b15) (w 0x1a2c28b4b558c9e 0x120c35d45178ab6 0xd044aa4b7f8902 0x24f6323893c92ab))))) (q (q (q (q (w 0x19f25c0c2950bfd 0x1c3233ec64d060e 0x151c2bf46e98dd2 0x2e0e0cf83b68e1b) (w 0x18025c2c54f0af5 0x2e263568b878ba6 0x23125c5c39505d9 0xb425c6c5370d86)) (q (w 0x7fa5c7c0e90ca6 0x19b44c04b918df6 0x19b41d382f69303 0x2e5645e82e09727) (w 0x58a4f0c3a113c1 0x16ba5cbc53b0102 0x19bc20e4b998cd2 0x10da337c5b10b66))) (q (q (w 0x1e8a5cdc4590a0e 0x12bc5094b9d86de 0x5c00d87849427 0x2ca5cfc7930022) (w 0x1b7a5d0c24b04ae 0x51206ec4c301ba 0xe7c4e24325864a 0x2e8e45e82de938b)) (q (w 0x9545d2c31f0469 0x2e6a352c6a90d4a 0xb0434d80270dba 0x6125cdc2bf0d3a) (w 0x65c2bf4185864a 0x40454343258952 0x2e9e38386db150f 0x17d2120c2410d41)))) (q (q (q (w 0xafa5d4c27f0922 0x103a120c3470482 0xff426d4bab88e6 0xb3c060873e975b) (w 0x1cfe078873e975f 0x29b25d8c4ff0ef1 0x29145d74bb3852a 0x2ebe0c883b6948b)) (q (w 0x196435f854709b9 0x1fcc2ea8ac2976b 0xe4440082ef0406 0x7345d987db158e) (w 0x1ff4157866d0fde 0xa543ed4ac79762 0xbbc100873e976f 0x9d406082af074a))) (q (q (w 0x1f6a39fc66d158e 0x1cfc17c8ac79766 0x15c3298a448e7f 0x25a417c82af13c6) (w 0x2edc0e5873f0fee 0xbd4563473f94da 0x18e4168473f8e7e 0x1de41828ac6948b)) (q (w 0x1f6c1b183d0976f 0x2edc5368bb30506 0x1ff432d8b6906ee 0x1cfe39f87d71762) (w 0x14642e9832b0d59 0x2ece2c086010776 0x2ede14c84ad0342 0x1cfe39f86c5158d)))))) (q (q (q (q (q (w 0x139a5dcc4ef0ef1 0x2ef635f8bbb8c62 0x74a33ec6c70cf9 0x18f40e9c7ef0baa) (w 0x2ec43fe873f1002 0x1fbe2f385fa8e7f 0x1cfc3e9864503a5 0x2efe15a82ee83a7)) (q (w 0x2f0623782570bc9 0x1e6a5e1c723081d 0xcac19d86a90a86 0x2f1631884ce8f37) (w 0x1f4a5e3c5430d51 0x1e6e327873f0f36 0xafa3f5c4f90fd5 0x20040e686850f36))) (q (q (w 0x2ec43fe864103a6 0x2f260e8873f0fa6 0xcac1ea828314d9 0x1f4c0e681d1057e) (w 0x2f243ed81af0e7e 0x1f4c5d887fd0c82 0x1ee45b483770e7e 0x7440e782e101fe)) (q (w 0x74c3628800839f 0x1de40e78a6d958e 0x2004342879a839f 0x1ba4067479b83a6) (w 0x87c0038003069e 0x6bc41040038446 0x5342bd854f0f72 0x1f6c17f800302aa)))) (q (q (q (w 0x1de43fb81cb0f36 0xafc16181d31002 0x1ff432081cd03a2 0x1f5c39f87d31762) (w 0x1a1c4a04003839e 0x1de400187ea800f 0x556228852a8007 0x288a001ca6d0005)) (q (w 0x1b141ca8aa9144e 0x73633887f70396 0x2c740e7c24b0bc9 0x192451181cd07a2) (w 0x289c3fb81cb0d0a 0x1ff43638301072a 0x1fcc33087d70cb2 0xe00186550cba))) (q (q (w 0x2b1c00181d31001 0xc5dc87e68007 0x72e1f185908007 0x1cc20e6c3e30e5d) (w 0x192457c41d187c6 0x87e17e8a1e83a7 0x2b92111c6630cf9 0x199417245918ca6)) (q (w 0x199633889da85cb 0x2e5a33ec66316bd 0x198443446878382 0x1cbe323884c8dd3) (w 0x294a398c6851639 0x193c541473f8c3a 0x1e6e3298b208ef3 0xea3dcc6051655))))) (q (q (q (q (w 0x194c56c403b8ca2 0x1f5e32e89b68fa7 0x2af23edc647106d 0x19ac10447e78c86) (w 0x1fae1488b148413 0x2e523f9c66d16b5 0x19a457047f78cc2 0x16cc31485b68ffb)) (q (w 0x16de36087308b67 0x1f9a398c641135d 0x79447a47e788a2 0x20862c78a2e9003) (w 0x18c41288b2f099d 0xdbc4818ad309c2 0x1386327854301de 0x5a233cc6790f0d))) (q (q (w 0x157c35a48379782 0x213630f861d0bde 0xc5405d8abf1259 0x85416182bf04ba) (w 0x197c15285ab05c2 0xafa434c00303f2 0xa9443482150476 0x84161486983f2)) (q (w 0x21a60ac82a510d2 0x85c57985c50c8e 0x1c0a481c58f03f2 0x24b600185c50bb2) (w 0x2ac24d7c6c31255 0x25942d249b78cda 0x168e20285a292cb 0x276e4138af31111)))) (q (q (q (w 0x29022d1c58f0b45 0x287e26c84290972 0x18ea513c89715bd 0x1f42517c6850cda) (w 0x20743cb8833145a 0x1c1439d855694a7 0x197420284de8aaf 0xfbc2eb85968e77)) (q (w 0x2c42536c6150c0a 0x6940a24a8381e2 0xb820c6c18b031a 0x17b2558c0f9055a) (w 0x2cec5c74abd84ca 0x16ca55fc0e90ca6 0x196c4124ac78be2 0x14943b94ad38cb2))) (q (q (w 0x17c435f4ad98eb6 0x20c4330888295bf 0x24e44804ad395a6 0x1d740ce879895c3) (w 0x64c0cb875a95cb 0x1ee426e4ae595ca 0x16e42e689c095f3 0x1b0449549c18cd2)) (q (w 0x96c13285fe9623 0x27261cd89c8962b 0x59413d82531749 0x9ee0c3826702c6) (w 0x2c7625a84b10021 0x133a590c6c3136d 0x15ea310c6210c6a 0x2152595c57f08a2))))))) (q (q (q (q (q (q (w 0xc52a48558006 0x28ce0018a3294ab 0x22367c0030d9d 0xc36940098006) (w 0x1b7600186dc8da7 0x1b6a36ac0030da9 0xc38346db8006 0x1c2600187088e0f)) (q (w 0x1b62381c0030e05 0xc37f46d98006 0x89600182248dff 0x2a5251bc003146d) (w 0xc1624a958006 0x2bbe0018aee858b 0x1c7a53bc00314ed 0xc54d471f8006))) (q (q (w 0x2cbe0018b9a9537 0xb12001c003174d 0x13bc4414b3b892e 0x13fc3c44b5b8f2a) (w 0x2da65ad8b5f89da 0x165e16283ef0b2d 0x2e5606980df10c9 0x554394c7290e6d)) (q (w 0x1cde36d870682ab 0x1dca5cbc1e510f5 0x1b825cdc8770952 0x198c5884ba58d9e) (w 0x2e9e25385fe9623 0x6c00880170f4d 0x1b7421b4bb1911a 0xeec1bc8aee9773)))) (q (q (q (w 0xffc2144bc1876e 0x67c5824bc9892e 0x2f2e29b878a960b 0x2f36287848d173d) (w 0x295c2f7850f173d 0x11ac3628669166a 0xd8c3288aa911be 0x2cd45e68a56979f)) (q (w 0x2aa446f846b0d8a 0x16925e6c3630ca2 0xb825e8c2e10c2e 0x16a42bd861709ae) (w 0xf540c781f90b4a 0x179c29b878b039e 0x2aa423585190d8a 0x1dfc32a83630ca2))) (q (q (w 0x237c33587890cda 0x19565e7878f179a 0x26765aa899d0ee9 0x157c2b5878b0eee) (w 0x1aec2a3850f173e 0x11ac28c86c50caa 0xd8c3288aa911be 0x2f365aa87748cab)) (q (w 0x237c28c854f1339 0x267632a839b0eee 0x2f2a5e7c55f173d 0x2e7a4cec8df133a) (w 0x19ac495850f0ace 0x143c4ce87888a1f 0x2aa446f846b0d8a 0x2c92287c3630ca2))))) (q (q (q (q (w 0x267646f8363060e 0x2e7c2f78a650f1d 0x26743ca865b0a62 0x9443c6850f0bce) (w 0x19541ca88b50efe 0xd8c46f8aa908d6 0x143e3bd87930ca2 0xe6c3bf88c10eed)) (q (w 0xb0a32ac377072a 0x9540b4499d83ca 0xbec13a4a6584ae 0x1c0439a852884eb) (w 0x297c03e80ac8e6b 0x92c1ea4b2580e2 0x1b4c0814bcb84aa 0x15342a4872c8207))) (q (q (w 0x2f4e1cf86be8da7 0x3c632980f1099d 0x86a4e9c1f113a5 0x13fc5cf4bd583ca) (w 0x2f5e2248445087e 0x2f66460839b0f99 0x2f6e1bb8395105e 0x10725eec4a70af1)) (q (w 0x79444b4bdf80a2 0x2f8e0f8821517c3 0x2f962e785cd0b62 0x2b2c13286d90e2d) (w 0x167430085fd004a 0xd1c19a893f0436 0x79432085d510c2 0x13bc5ed888097cf)))) (q (q (q (w 0x2fa65f0821a97b7 0x111421f8bdb173d 0x13f43c94beb8892 0x18ea5f6c06710e6) (w 0xabc55786710992 0x132632985cf0ba2 0x111421f84f9173d 0x11145cf4bef8892)) (q (w 0xb7a5f8c449087e 0x774151821b1346 0x2fc407482cb059e 0xf0c32983c50506) (w 0x1324417865b06ee 0x22941df8beb1032 0x16c2d743c597ae 0x173c2e684c98b62))) (q (q (w 0x1cb4392840e97d7 0x47620c811c97e7 0x1a9a5fac1f91419 0x2fde2e585d10ca2) (w 0xa8c41781f905b9 0xddc07482cf155e 0xefc27788810cba 0x194c1e183c5113a)) (q (w 0xf0e0fc85aa877f 0x2e7c1df8bdb1031 0xefe21f84450892 0x1ada1e2c5dd0589) (w 0xb42557c6c70cc6 0x20641828bdb81d2 0xa0c10a81dd03ca 0x19b441781f90f26)))))) (q (q (q (q (q (w 0xefc35b861d0c5a 0x2fe644b85d10b9a 0x10fc22280e9173d 0x20641658bfb8892) (w 0x2b040ee83c903ca 0x18fc36288a90baa 0x17341df8aaf114a 0x2fe41e688970ba2)) (q (w 0x2ff60fc821897f3 0x2d461778b5105e1 0x22a44e386c517ed 0x10142144bf7845e) (w 0x17341df8aae97ff 0x19a435b4c018ba2 0x301621885be9807 0x1eca603c4310b71))) (q (q (w 0x302e4548c0996e6 0x140628082e51761 0x4d402c84fd0cdd 0x173c2d9805f088a) (w 0x109c397466f8b9a 0x22a45f385d50c02 0xcac33783cd0d4e 0x20040f280c9057e)) (q (w 0x19c44178a27054a 0x2fa45f185b10c3a 0x229432082a1038a 0x174411582830a02) (w 0x111421f822f0b9a 0x173c2e585c10892 0x10fe5f88bf9113a 0x225c5f384210b7d)))) (q (q (q (w 0x22943348b351152 0x17042e682831802 0x10fc5fc889d077e 0x136c2a386be887f) (w 0x19be07c84dc8a03 0x16fa5f1c6691669 0x2f9e5f884fd1802 0x2f9c2d783fd0a01)) (q (w 0x2a2c07981131102 0x173c2e685d10ce2 0x2fc45fc889d077e 0x15b2280c43f1032) (w 0x19a435b86bf0d92 0x11142e685d102d6 0x2f9e2688a8b8892 0x19a42d88beb1351))) (q (q (w 0x14042e7822f0b9a 0x5125f4cbf9113a 0x2a409a80e101aa 0x8bc0c3818b013a) (w 0xefc22484450466 0x138c5f88305035e 0x107204ecbf1021e 0x11145f4809d0862)) (q (w 0x27421f8818813b 0x22741df8a8a813b 0x27604e87cd17f2 0x27604e84ef17e1) (w 0x4d45f381af0f99 0x10fc40c830501d2 0x1640288bf1077e 0x227404e84191102))))) (q (q (q (q (w 0x2fb43b7405197f2 0x13c09a8219038a 0x16e40f889a900ae 0xa0c2e7822f0b9a) (w 0x14040288bf9113a 0x10fc40c80e9060a 0x2fe444e866917e2 0x8bc115829e80a3)) (q (w 0xe9c3e6405180a2 0x17442a3854f0d7e 0xbec55f409d8b9a 0x19a435f40a9855e) (w 0xefe2e685d106ee 0x302a21fc9e5099d 0x1744195833b067a 0xdf416244e38b96))) (q (q (w 0x8fc12185988a03 0xa9c1548a5493cb 0x2a2e5f082be94ab 0x1a2456c4051159) (w 0x4044ee4abf974a 0x186426c49dd881a 0x2f863848750974b 0x2b025f3c5eb0589)) (q (w 0x19142ea8be983ca 0x17642eb82c497d7 0x1744336897897db 0x146c2bc49798b9a) (w 0x2fe615382be97e3 0x130c15b8115131d 0x7ec2068a0a931f 0x10bc22a858083f7)))) (q (q (q (w 0x7dc36a4c01893e 0xa541da4c0b8e06 0x303e0fc87f6981b 0x304634085070d31) (w 0x304e34183350d35 0x30561a082910769 0x2724bcc6c512f1 0x2bdc356409d8cda)) (q (w 0x128c2c085190a46 0x17ea57bc5cb0ba2 0x305e2ed869908a2 0x17342e8866d1539) (w 0x22365f7888c953b 0x4d25ecc37717b1 0xa455f4bef90b2 0xafc15e821b0552))) (q (q (w 0x21740d083af0762 0x2f5c4528641111a 0x22943208a8a9833 0x270260dc2a517ae) (w 0x225c4b881f10862 0x173c11987fb0456 0x2f943c98a2d1032 0x1e4c51688190cda)) (q (w 0x138c1dd4431852a 0x79441081fb1832 0x22742108295112e 0x1e4c51688190862) (w 0x1afc2b68bd7114a 0x11242e685d10cda 0x22342b784d1088a 0x67c512443186ee))))))))) (q (q (q (q (q (q (q (q (w 0x86c2118ba497cb 0x225c0f28851057e 0x10c44398b01075e 0x2114320809d052a) (w 0x1afc2b68a2d1032 0x17342e8866d06ee 0x13443c984450892 0x229432c888d0ade)) (q (w 0x6644a7409d97ae 0x22343c98a2d0f9a 0xa5427183b48847 0x211404e84231032) (w 0x108e4308896813b 0x6bc40c83cf0656 0x25e42b688a9145a 0x27454e82ff072a))) (q (q (w 0x1e4c0288449088a 0x27644684d10ade 0x19a41698b191139 0xdbc5b944318c5a) (w 0x172c2e8819f0f66 0x2c5a222c819111a 0xefc162889d047e 0x126c2bd85470a92)) (q (w 0xcac35688f70a32 0xdf422283bb15ee 0x172c2e085d106f2 0x223404e882f10ba) (w 0x8fe14a88190ca2 0xee4195819f1811 0x174414a823f076a 0x2f0211fc88d0b96)))) (q (q (q (w 0x1b6c55f832b0342 0x8540ee802305a6 0x27744568bfd1562 0x1874316854703f2) (w 0x300c35b86bb113a 0x21742e085cd0ba2 0x229404e882f0cb2 0x21ca1dfc88d17ae)) (q (w 0x129c38a80b500de 0x14642bc80dd092a 0x5fc0b0816500f6 0x1e4c028817b0302) (w 0x1874218406f911a 0xeaa06ec09d105e 0x374583854700de 0x63c0d087b30ede))) (q (q (w 0xed41dc832b0686 0x1b3414a83bf06ee 0x2742b78233045e 0x2f5c42288a917f6) (w 0x2eb44e0406f911a 0x1fec11581f105b2 0x1ba206ec5cf0466 0x5ee2a780ff117a)) (q (w 0x211440c823f00dd 0x5fe29084a480df 0x129c09a807510e5 0x2fec57c857901e6) (w 0xcac5eb88a50cb2 0xf3c1b087b30a4a 0xc140d780510736 0x20640378bf70f26))))) (q (q (q (q (w 0x9a42ff4181911a 0x2c5414482dd0457 0x6042a68575058a 0x21742e0819d0ede) (w 0x17742ed8aa5105e 0x1a7434086130d42 0x19641b087b30a4a 0x2f5c44688a50c7a)) (q (w 0xe6c1e7832b013a 0x1e4c18281af00a2 0x60640c806f17ee 0x19a40f985a51139) (w 0x15342fb86bf058a 0x6042bd85810a8e 0x176c2ee860f0d02 0x14943508aa50d3a))) (q (q (w 0xf3c19583610f66 0x17342e8839b035e 0x20bc028885d0b82 0x196431e8793060a) (w 0x229440c806f17ee 0x1be04e8bd7111a 0x3760fc80dd1139 0x3fc3fb88bd05be)) (q (w 0x229444686590a9e 0x1bc3e6418197ae 0x1be04e882f0302 0x1bc04e8c1b105d) (w 0x8be422806f09c6 0x1b141ea832b1515 0x2f5c452864100a2 0x8ce08086d480a3)))) (q (q (q (w 0x2e9c2ff84ad157d 0x1ba11fc88d10ba 0x78c11f43ab8846 0x9a40808219042a) (w 0x2a6c55887f70512 0x60432c85c101ba 0x20bc5eb88a500de 0x18c10d40dd813a)) (q (w 0x1b6c0d181e3052e 0x7cc37f87070df2 0xb7c16e810101f2 0xcd41a3834901ba) (w 0x196442e85c10756 0x22940378181054a 0x18e04e882f17ae 0x9a411fca9b165d))) (q (q (w 0x135c2d385a90c1e 0x7e44ee8ab105c2 0x904334889d0786 0x151c2a685730d7e) (w 0x17042e685d100c6 0x604152865910ba 0x274417806f0c82 0x18e4468bd7114a)) (q (w 0xd1c06e88b70e11 0x146c24d8437066a 0x15ec2bf8b2b0756 0xa9432c885d0b82) (w 0x2294037809d105e 0x8fa06ec88d17ae 0x16a430782691342 0x2ac417084d70b4e)))))) (q (q (q (q (q (w 0x22741e181f913ba 0x151c2a686bf0cd2 0x144454806301ba 0x8bc1d68bd9035e) (w 0x21742e085cd0ba2 0x1f3415286590f26 0x223403786410302 0x2744178bd7114a)) (q (w 0xed410685aa80a3 0x1be0fe89dc80c7 0xafa04ec2a315d1 0x3761da85ab041a) (w 0x1e4c02884ef1101 0x606121860080a3 0x7942c78869042d 0x8be0d08a3a83fb))) (q (q (w 0x8fe39581e10e0d 0x103c022804b0431 0x11f423a85fe8483 0xefe2b08b208757) (w 0x1b72211c47909bd 0x9dc10544318202 0x11260c5844580aa 0x7fa252c3631739)) (q (w 0x138e10b821b04b6 0x17ea2e0c04b042d 0x1c441c345cb8bda 0x1736341869a870f) (w 0x173e40f89b70f81 0xd3e1a782250e1d 0x1b0c48c45d18476 0x1df43c587750f2e)))) (q (q (q (w 0x1dfc1df87768bef 0x1c4651687c88e1f 0xabc48a81d7140d 0x292238ac05105f6) (w 0xaac383476f86d6 0x3841b08a488f27 0xbec48447b3860a 0x1c4441347cd81c2)) (q (w 0x1fee17d89148e23 0x2e2a40cc3310b99 0xa54535482f85fe 0xc6618c861a908b) (w 0x143e3be850f0f2d 0xbc23d9c1bb0f65 0x2b72178c2ff072a 0x9c10d485d8042))) (q (q (w 0xbec41948698042 0xabc3fd48738f2e 0x17242e3861a8ff7 0x11cc23d85fa9103) (w 0x77c19c82bc88e7 0x176047805c911b 0x72a178c66d05e1 0xffc20281cb8e56)) (q (w 0x227633682f6912f 0x25fc4e283950fb9 0x1c0a452c0510cda 0x2fe2454c28f0512) (w 0xe0438148b7866a 0x1bf40ff490986f6 0x24561ff8405086e 0x2df248cc6130d31))))) (q (q (q (q (w 0xc14165494f8d92 0xc144e382ca92f3 0x62c24886be93bb 0x6c60d887989477) (w 0x85a2e0c0450b81 0x170426f80470082 0x19b41ca8a888b83 0xaee15d861a94d7)) (q (w 0x2a260ec81d705dd 0x2a2e36286c31079 0x1b1440f89810f81 0x17c10c4a9d8d0a) (w 0x19b41ca86b895bb 0x101c030842a95d3 0x16a60fc85a895ef 0x2eca4f1c2ff13c5))) (q (q (w 0x4443a64af9852a 0x1c46388878a960f 0x2c5e3c08a2d0f81 0x26be33485f1135d) (w 0x85a537c0f914dd 0x2ac436e802b004a 0x71c04583d29633 0x22d2590c051060a)) (q (w 0x14411a48b580a2 0xe36028838c846b 0xd723f1c0510fc5 0x1444b5435d80a2) (w 0x25a6028896892d7 0xbaa1aac05106a9 0x1441cf42eb80a2 0x288e0288a22873f)))) (q (q (q (w 0x2852497c051125d 0x1445034a1580a2 0x26e602889b8940f 0x424d8c0511361) (w 0x1444ef401180a2 0x26ee02889ba93bf 0x5a52fc05114bd 0x14400d401780a2)) (q (w 0x248602889208037 0x1e6a1fdc05107f5 0x144045479b80a2 0x2cbe0288b308117) (w 0x2d723f9c0510fe5 0x1444ac4b3180a2 0x1a9602886a492b3 0x2c724e2c0511389))) (q (q (w 0x14413d4b1d80a2 0x2d760288bd284f7 0x186a028c0511649 0x97c2f64b258556) (w 0xc625bec5fb0c02 0x2ec08143198556 0xc143bf4b8b82b2 0x41c3a642f985f2)) (q (w 0x2c963418b24973b 0x1dda58bcb17103d 0x2e9646c878b036e 0x71e0dd81c70f59) (w 0x1f7a388c7111021 0x28b43cc4bad8022 0xdf43834bd38f42 0x2f664f1875497af))))))) (q (q (q (q (q (q (w 0x273652589cd0d41 0x155a1a6c6d90699 0x17925fbc2c50706 0x5a4356846f14ca) (w 0x2fe600d874c94cb 0xdbc342865114c9 0x6c00b875694cb 0x6945324bfb8022)) (q (w 0x6a43ad4c0981c2 0x273253eca7d0366 0xd7c45a49cd8baa 0x306e341834c9833) (w 0x2eb600d80171759 0x3c00a81d717b1 0x23ba5ecc01903b2 0xea411a48ef835e))) (q (q (w 0x2640c2818a983b 0x187447941858216 0x307e03d803e91e7 0xafa610c33d0d41) (w 0x5c5fc4c238c26 0xce43834bf98022 0x308c34e4c25865a 0x30a620384de984f)) (q (w 0x30ae0ec81d505a1 0x1aea616cba90315 0x23043be4c2f8752 0x2042f24c3186fe) (w 0x30ce0b486ad00fe 0x2b7e33483a915bd 0x30a261ac5e70d75 0x6c43d64c298202)))) (q (q (q (w 0x6b43ad41b1837a 0x6e43ae41bd834a 0x16720dec1bd0f32 0x6543ac4c378baa) (w 0x23bc0d287c09873 0x2cbe5ec8b2e9877 0x59403f813f0469 0x1e5a5ecc35d02d2)) (q (w 0xe7411a470f8e1e 0x143c3c0439d8746 0x25fc246856c987b 0x12b43b14c3f94ae) (w 0x31060c781b90afe 0x310e2b2856b1509 0x4400d80170039 0x9ee09e827a988b))) (q (q (w 0x1dd406c80eb0f09 0x1436340850c988f 0x16aa583cb071065 0x31262f68abd06fa) (w 0x17fa1c5c38b0469 0xa2c1dc4c4b8bd6 0x9ea627c37d189b 0xe441c5427b820e)) (q (w 0x314633882748717 0x8d213dc01904f5 0x8d2629c39d0dae 0x11442144c5584a2) (w 0x28b42a787ce88a3 0x840148a4c98af 0x28162a38a0498b3 0x49262dc6c111b9))))) (q (q (q (q (w 0x42c4324c5d809a 0x25444f04c5f820e 0x159442d49e1846a 0x3844b582ca98c3) (w 0xf162ed83c498c7 0x3196297853b0035 0x243a33ec39b0cf9 0x11dc2fe490f8c92)) (q (w 0x17cc35f4c678c02 0x31862b58c6098d3 0x14025cec10b1739 0x98454d450186f2) (w 0xe8436b4c6b85c2 0xe8e1d182f68daf 0x31b60dd835507b1 0x1036206840b1771))) (q (q (w 0x2392637c4ad0bfd 0xdf439b4c718d1e 0x10742dc473786f2 0x31d614c8b3698e7) (w 0x25fa5ebc37917ad 0x31de33485f10752 0x14f629e835d11d9 0x2d0263cc35d0d51)) (q (w 0x16ee3c3878f0b76 0x16625a0c4a913dd 0x140c2de4c7b83ca 0x31fe033896098fb) (w 0x1a1435b848d14ad 0xf5c1ab8a5e9903 0x6ce1c981b313be 0x2012641c27905d9)))) (q (q (q (w 0x17d2642c3070602 0x17c45f14c8784f2 0x1996151866497c7 0x288c1b388b517c5) (w 0x4400b874497c7 0x21c42d4c898036 0x21e0b281690282 0x3072645c1a100d1)) (q (w 0x17c44e243a18742 0x2bc138829e983b 0xe743f14c8d816e 0x127624e857e8fc7) (w 0xb12647c6db1849 0x70405a4c91854e 0xe8e10183a29927 0x260264ac06112c1))) (q (q (w 0x2e444844c978bde 0x32661bf8b918702 0x26025f3c5e917cd 0x30b61d3810d185a) (w 0x86c19c80431721 0xa541dd83b912e2 0x77c15f4b9183ca 0x25ce06f89729937)) (q (w 0x51a1d1c6710745 0x18410c4c9d8a26 0x32860358864993f 0x26c04b827f18e5) (w 0xe601c8a7a812f 0x30ea04dc6490b6d 0x115438f45b78292 0x272636489c894f7)))))) (q (q (q (q (q (w 0x29ba558c6611561 0x19742d14a6f8cc2 0x2d763368b5c8b47 0x2afa1e1c65f0785) (w 0x5640814abf82b2 0x30ee32c84d88207 0x26822d4c65f0b51 0x18fc4cf49a18c8a)) (q (w 0x30de3218c3698e7 0x2cba4f0c96b13c1 0x19145964b2f85ae 0x30863228c20965b) (w 0x30a24cfc643133d 0x19744564c298cc2 0x14600780509947 0x2fca037c66100dd))) (q (q (w 0x1b245904bf387be 0xf8e1f188969643 0xf120c2c0130309 0x170c5f643c58b86) (w 0x10361ef840c912f 0x25a5f3c5c517cd 0x196426e409784ee 0x329631e869c97db)) (q (w 0x2452481c1e51205 0x31044894915880e 0x273631f89cc9227 0x2972001c6610005) (w 0x1ab431c87d30016 0x19442a182cf0c66 0x29761b780ef0596 0x142597c2ff165d)))) (q (q (q (w 0x171c1f14051838a 0x616221818487c7 0x2fa2069c0d304f5 0x190c48e427b8c8e) (w 0x24561ef89149883 0x1a92489c1bb1225 0x2ee24d7ca57135e 0xf625dcc4a100ca)) (q (w 0xbda0e7c6a7039e 0x314a313c6270c66 0x10aa1cec39d13ea 0x23aa4fac4291772) (w 0x17bc5094a819502 0x272c62a4a138ad6 0x27f450a82cd11d6 0x1bfc5e142cd85f6))) (q (q (w 0x2ee65f085ec93fb 0xb325e1c141030d 0x1dd2166c651055e 0xdbc5314be1833e) (w 0x15ac1d48c6894c7 0xabc0868bee98a7 0x1a2411a4bef85f6 0x2f3a328c651125e)) (q (w 0x142426c46898ab6 0x1426393872b1756 0x7fa5d5c4f71021 0x150c62d4bcf8086) (w 0x246c195833b0eea 0x193c3ca877d0f1a 0x3156036805c9237 0x251a46ac68f11a9))))) (q (q (q (q (w 0xe5464049478a32 0x31a62a38a6a98b7 0x1d641b4819d0ee9 0x1dec1c981b307a6) (w 0xda44ef41b3831e 0x64c0cb87750eb2 0x1dec0c781b30eee 0xe4e5f188d28367)) (q (w 0x129c63481b30afd 0x1b2c27b85bb0f16 0x167c3bf87810602 0x6ce3ca891b0c9e) (w 0x193c34289251189 0x1b2e32788d28b77 0x1056103841518a9 0x1dd248dc2a305ed))) (q (q (w 0x1f6c3c64925978e 0xcac3ba8b730ba6 0x1a1414a83bb144a 0x105428249df8f02) (w 0x26440b480ed0f0a 0x1d6403f854306e2 0x67c0d087e30eea 0x13444ef818f1252)) (q (w 0x1e043bd856f0cea 0x2ed425d82c4882b 0x174c2fe85e704d2 0x23dc5b984a30936) (w 0xcac196877506ee 0xa541dd8a250772 0x19c43c881590d0a 0x199416047e38c9e)))) (q (q (q (w 0x3b40b4832b06ba 0x1d643c2854300f6 0x68408d81150eea 0x1f8c0c78929033e) (w 0xc44446841501e6 0x1df4320877b0f02 0x80c48d44158cea 0xd9c51182c10716)) (q (w 0x2e7a332c6710656 0x246e29887e38a7e 0x19c4469899198b6 0x1dec32086650c9e) (w 0x40e2e081028ccb 0x1df407986c50cc9 0x19963bf81b3082a 0x199445e89270585))) (q (q (w 0x1dfc320841518d2 0x138a0d9c1b30efa 0x3b40b4441583c6 0x13d440644e380f6) (w 0x2c7405746659022 0x1b6a4efc14102ea 0x24c0c54b1d83c6 0x31560f28886978f)) (q (w 0x245c19589270579 0x6ce0d9878b0efa 0x216a112c2250711 0x8d21c4c5310a7e) (w 0x14fc622426f84de 0x16ec60e4c698a62 0x14f629b86c30a7a 0x6ae03d81ab13bd)))))))) (q (q (q (q (q (q (q (w 0x277e197833f0e0d 0xd1619983450e0d 0x28dc25d8a6d0e59 0x15844d74a6d89ba) (w 0x26be34286690d86 0x1c3c29e81910ee9 0x193c3bd877f0d1e 0xcac1d98b888a7b)) (q (w 0x2e2615382c08e1f 0x26124d7c537135d 0x8e41dd498581b6 0x2672653c339057a) (w 0x1d44624499d8c8e 0x2c04145854d0e12 0x129c2fd870f0c02 0x174c19c832d0cc2))) (q (q (w 0x1e32145c32b0d5a 0x1df40d982a5133a 0xe4c640891a8367 0x12c26d4ca98caa) (w 0x12e330810105c2 0x2496195833b1249 0xea42f7891b0d49 0x153c3c18b110eee)) (q (w 0x1a14327877b0a8e 0x193c492491b8d82 0x193c2a18c78924b 0x6c1f484ce9623) (w 0x112c00b801107f6 0x31e638b83f487f7 0xa655c4210a09 0x17c45da400383be)))) (q (q (q (w 0x5641528002995b 0x32be1bb88c08007 0x32c63428c771621 0x2c424d6c2691359) (w 0x1a142a185bb183a 0x30766128bc08b77 0x133a655c4d11955 0x10f42b643f787ee)) (q (w 0x28d44a08cb38872 0x32d6195891e946b 0x33a65bc4bb09b9 0x32e60ac86cf0dce) (w 0x3f636a80fd146d 0x32ee65c8027057d 0x2f62337c4bd0cdd 0x11c4ab4bd9834e))) (q (q (w 0x255e203806109b6 0x32e45c584bd09b9 0x30c429e8b909717 0xe4c3bb87810f1a) (w 0x1df42cf8537135e 0x14f632787910ef6 0xa545f249af9956 0x137c2a6840e97cb)) (q (w 0x12f405d872117da 0x10c0348abf0dc2 0xa5443482150436 0xe4a370c659176e) (w 0x193c3bd86c51322 0x249c37049918cd2 0x6cc2cf89af1863 0x1e2c3be86850c9e))))) (q (q (q (q (w 0x1e544c887810a7a 0xde429182c4935f 0x8e42a6854904ba 0x2c041dd83b70b02) (w 0xa9419d819f057e 0x1e3211cc4a70c82 0x1dd42a1828b1016 0x1e440ac859f0472)) (q (w 0xa943c586850c9e 0x6cc2cf8c310f2a 0x14f43c586850c9e 0x1df43ca89af0efe) (w 0x1dec3628ca88367 0x1e0211cc6690c9e 0x6ce3be82390366 0x1dd4492819f123d))) (q (q (w 0x1dec4c885bb0f02 0x28d2145c6c10d0a 0x150c6588b11045a 0x1b0433486850c9e) (w 0x14f60cf857e845b 0x13441d6822d0eea 0x1df448d828b0ef6 0x1e1c27b878b094e)) (q (w 0x1e020d9c1b309f6 0x6ce3be81b30472 0x39c3d3422d89f2 0x23c057423981ae) (w 0x1cc419d87ac8517 0x217a2ddc0c901c6 0x33436d499183ca 0x27449f49af8196)))) (q (q (q (w 0x26bc1a2409d9016 0x28d603388e2935f 0x202a588c2a51015 0x19b462d4c318656) (w 0x30fc29889409953 0x23043e74c3f9966 0x320441883770736 0x19a45f1877918b6)) (q (w 0xaa438f47798ffe 0x7e41704c5b857a 0x2b0a65ec2a51957 0x3fc6074cbf83ca) (w 0x328e0fc8ca2981f 0x10fa660c0ff09b5 0x2e8a21fc4b90c2a 0x30fc3c14ba38cb2))) (q (q (w 0x1a142b7864f09a2 0x32bc3bb4c3f8cc6 0xe543bf8c3f09fe 0x1dfa61fc4ff187e) (w 0x330e3c7878d15e6 0x193c661877b0725 0x13ec1c985bc9987 0x330c180890f1512)) (q (w 0x179c33184ff0c9e 0x1f8c1cd8685155e 0x15943318c8109fe 0x16f23c1c39b0f06) (w 0x293c35347e389f6 0x133434282cb0d4f 0xd8c183803b0a7e 0x18cc35344cd8c9e)))))) (q (q (q (q (q (w 0x32fc44446a78596 0x2a26408888f110e 0x166a305c0e90c15 0x28322cdc1e707e2) (w 0x275620284db13aa 0x32fe298853f1761 0x330e3c785a30f0d 0x27d24eec0e913b9)) (q (w 0x2ac406485e91482 0x7e454387310b52 0x29062028659054a 0x133a5f4cbe90f19) (w 0xa0c56e4cc58c56 0x7f60fc81fc95bb 0x168c50682651259 0xa9c014871f0daa))) (q (q (w 0xcac40582bd017a 0x166422b85d31552 0x163c0f281fb1042 0x1b6a05ec64116de) (w 0xaa40148aef0b82 0x214415e8619054e 0x19640f28ab31016 0x2acc0fe471f8c82)) (q (w 0x174443441fd83ca 0x1c7c51245d19972 0x2bba38fc19f0676 0x19401648218e56) (w 0x1cb436a81e707e2 0x53c28e83ff080e 0x15e450f852302a2 0x5464ef8bc0805b)))) (q (q (q (w 0x127c496c5230b01 0x5466278150893f 0x2bbe07481ad17dd 0x167421785f90435) (w 0x2bdc36d81e700ca 0x217a5b7c72b07de 0x1aa4462832b0ba6 0x217e34281e50c9e)) (q (w 0x1e825f7c0bd1111 0x6645c249b7936e 0x2b0410689fe970b 0x21a45c54cc78c7e) (w 0x332e27e878c9993 0x1cc459a80c91989 0x229441f8829116a 0x2c259ac64f10be))) (q (q (w 0x129c50e886f00ea 0x9cc3c685fb0bfa 0x288c1c985e71752 0x26443f8883f166a) (w 0x11842e9832b0c9e 0x9542f2846708de 0x2fd44688c3c80eb 0x205434788a5100a)) (q (w 0x193c3ea88070726 0x179c66385fc8163 0x1f541c988150162 0x193c03a8813100e) (w 0x1d612a85d3147e 0x2312058cbcf0429 0x331c420407580ea 0x11862f385f10bfa))))) (q (q (q (q (w 0xae458088e91879 0x1aec1d487c088df 0xb259ac5470a9e 0x1e0407488e9094e) (w 0x207c59a866f08de 0x23142e98461114a 0x20d432c864f0d1e 0x20fc3ee86511086)) (q (w 0x1d41b184a506da 0x2f45f18bfa80eb 0x2f6513844b175a 0x288c45a85f30d75) (w 0x2c443ec444b86ce 0x32a422587f10faa 0x118605e844b8656 0x201c40582a50b9d))) (q (q (w 0x151c2a78461107e 0x2c443ea44618656 0x28452f84c50fe2 0x15ac2478ae5005e) (w 0x63c1958ca90896 0x40a017c36706ae 0xa9415488bd019a 0x202c0c982bd0c32)) (q (w 0xbc05e410383ca 0x201c08187a2805f 0x125401780bd907e 0x1964230857b0af2) (w 0x310c617402f8656 0x2cd42bd81930f82 0x1f74542892f0be6 0x14fc0178363094a)))) (q (q (q (w 0x1d428c85430a62 0x4cc05b402f8c9e 0xe541cd830d15ca 0x179412582571796) (w 0x193c34288eb039e 0x15ec2bc8495031e 0x1c6c2538aca80eb 0x2acc556844f0da6)) (q (w 0x40e0f287db0e5e 0xd5e1cd81af07a9 0x28fc3e581030f79 0xc341e843678a9e) (w 0x92c1b3839b06ae 0x23ac53585d30bca 0x28fc53985470cea 0x20040a6899086cf))) (q (q (w 0x1efc3e587bd0f32 0xc341258bcb06ae 0x29ac0e785d30bca 0x28fc33a868511d6) (w 0x151c1b38581031e 0x19d432780750a9e 0x1b2c29f85430a32 0x89c4ee8c3c80eb)) (q (w 0x193c47585e504a2 0x1d434782b90a7e 0x40c2c040758d96 0x26443ed814d0af6) (w 0x29d43e041038c7e 0x6740c984950ec6 0x5362bd8579031e 0x24c05981ad0f01))))))) (q (q (q (q (q (q (w 0x160424a84ad0ec6 0xb4c316892a839f 0x30f42fd80e90bce 0x153c3e081cf0aea) (w 0x40c403814d0a8e 0x14c412587a3150a 0x94412b85190a86 0x1aa42e9846b0bca)) (q (w 0x20fc41a868511d6 0x1d6327868f00ea 0x1d20a6cbcb0bc9 0x1d665a802f805e) (w 0x133c27e80e30f51 0x18ac4bf41cf8c9e 0x119c25385e7039e 0x9542f289330bfa))) (q (q (w 0x2fa43c741cf8ba6 0x174c0e781b30efa 0xa541da8377118a 0x1ea20e7c32b147e) (w 0x2f4c3d884fd17ea 0x1e743ba823518ee 0xdb41ad87af0f32 0x6640cf81cf09c2)) (q (w 0x1ec203ac02f00ea 0x1aec33485e715e6 0xa541da83771902 0x1ebc3cc856b136e) (w 0x2e1465a819f18d2 0xbc03a85190a86 0x146446e40758656 0x1aea0e7c64f0af6)))) (q (q (q (w 0x73c2a388eb14b6 0x193c14a83b906ee 0x24c24a8ba0839f 0x31a449985e50f32) (w 0x174c235854315ce 0x68434288eb0d52 0x73c0c78199033e 0xbc03a864f0d1e)) (q (w 0xf7c1f084d8805f 0x73e3378cb880eb 0x28a212ac56b1869 0x2c7415f435b821a) (w 0x2f5c33782a50096 0x30ba1b3c6410cb2 0xa9464d436d8be6 0x8921b3c64106ce))) (q (q (w 0x2fbc408422584d2 0xf7e3f6836317c6 0x18ac1f0c0e9099d 0x17f42f3897f0f16) (w 0x231440884670ba6 0x1a14327885f1282 0x276a225c295110e 0x19b433487c904aa)) (q (w 0x32fc3d68c810322 0xed41bb844b0a86 0xf7c41e82950776 0xbc32788870c7e) (w 0x32bc64042558656 0xd5c33488270f92 0x20f43c588891952 0x794125833b1582))))) (q (q (q (q (w 0x174c44385e51322 0x32fc475846b0c82 0x1a1435485430f5a 0xf7e01782550c9e) (w 0x1a3c41e89dd0f15 0x29d43e4444b9022 0x63c0cd81910ed6 0xb4c074830e8337)) (q (w 0x3204316866d0e7e 0x12540cd83b906ee 0x112c1d682951266 0x89c125825104ae) (w 0x11ac2e986750bca 0x150c3d68cbf11d6 0x95432786850d52 0xbe1ef802f1022))) (q (q (w 0x3a418286a70c15 0x12540cd42558c9e 0x1794499824b04ae 0x13f423443df8ba6) (w 0x5a45b98631099e 0x193c07181bb106e 0x1ab2225c3690a86 0x118619589df135a)) (q (w 0x172234c4a31259 0x3bc532446f8402 0x3dc07e448f8a86 0x2c8c0b440f7946e) (w 0x1ca429540fd953e 0x15bc362802e894b 0x131458088e8898b 0x202c62d88508b9f)))) (q (q (q (w 0xb441c460b83ca 0x3a458b84fd0cde 0x54c2628843017a 0x196432785790a32) (w 0x173c0c9814902b2 0x129c36288e8805b 0xb62b7802f005a 0xb405ec6c5107d)) (q (w 0x1b52016c56f005e 0xa9406580cd150e 0x202a2e7c6591002 0xd1444b8651854e) (w 0xd162ff85fb0512 0xd14353c4a711d1 0x173c3628a9d0bce 0x794559872d0e56))) (q (q (w 0x15242a6854702b2 0x172a1a2c63f0a9e 0x23dc35682890ba6 0x1f744208adf125e) (w 0x172e2c085190d0a 0x2c645588aed0819 0x163c0fd81f90b4e 0x172a206c63f0cb2)) (q (w 0x2c5c3a7840d0d4e 0x1f0440384370e56 0x11a41a286c51086 0x15342a381590c9e) (w 0x40a2e5c54f0a92 0x15cc0ac83450bae 0x40e2b7802f0b96 0x2ca1a2c06b0269)))))) (q (q (q (q (q (w 0xb4c23f86bd141e 0x6144d488b90b66 0x14fc54280930bde 0x28b4074864f0a62) (w 0x1f743428adf125e 0x2dbc1bb8a6e8b9f 0x2df42f3874f0d7e 0x173c35685d30bf6)) (q (w 0x21043348adf125e 0x193c2108bf50b7e 0x1a1442187dd02b2 0x201c3b18b1711d2) (w 0x15d408186c50f82 0x18fc2e5818f033a 0x15342a381490cea 0xbc016854f0a92))) (q (q (w 0x15bc01780bd0ade 0x1941f88a4c805b 0x19640e78800817b 0x172e1018ac68207) (w 0xd742e7c83716e5 0x2f4081881f0b96 0xff420384051082 0x16fc40384a7143e)) (q (w 0x244c27e848f1072 0x1e8c342854301c6 0x19d432786c50fba 0xb42b7802f0cb2) (w 0x20fc22587ae8207 0x173e2a185ce8897 0xaf4353c2a91971 0x17042e7832b1016)))) (q (q (q (w 0x20e40f280bd087e 0x16dc60484fd100e 0x1f04342854301c6 0x40c2a786c50f46) (w 0x193c016844b0c7e 0xb62b7802f0cb2 0x40e03a866f0861 0x1b7408188bd0095)) (q (w 0x40e32c866f00ea 0xe5e2f4840b072d 0x150c32780ef14c5 0x112e24781b28863) (w 0xb601684c50f01 0x1a1435689ad0589 0xcac19f832f0772 0x247c14a88450936))) (q (q (w 0x15ec2bf85190a3a 0xb4327819f1656 0x2bbc3d044c582b2 0x8522dbc7990eb6) (w 0xc6c0ff861b0b2a 0x1d4437f86fd0206 0x2f420285ed0e96 0x136426e80490c7e)) (q (w 0x40e2ec82690cb2 0x29940ffc4fd0f51 0x182c18dc8f111a2 0x2e0449983b50206) (w 0x137402482950e1e 0x129425d850b09b2 0x1a140ac864f0d1e 0x15e428c857f031e))))) (q (q (q (q (w 0x116449941038cb2 0x40e42285790206 0x7943ed85a10dc1 0x142e14a85fd12e2) (w 0x1d822cac5cf03fd 0x29dc0f08ac30a12 0x174c2fe82690a16 0x136426e86ad0092)) (q (w 0xee425d832b062a 0x14642bb8155123e 0xa540ac86590d1e 0x3243ed4155894e) (w 0xcac35685950ba6 0x79410d80430c16 0xc6c14a864f12e2 0x150c0ff431b8d0a))) (q (q (w 0x5545c281bd0636 0x1a1432784a7095a 0xb42628103108a 0xb426281030946) (w 0x136425e86dc8207 0xc6c23d8957017a 0x146429587391702 0x1a3c2bf8579031e)) (q (w 0x10d421981590cb2 0xb426281030936 0x1a140cf8af8817b 0x1409d80d08207) (w 0x8640f3806900f2 0xcbc4ef8261042a 0x1b8c37686e5067e 0x247c1dc872b0dea)))) (q (q (q (w 0x129c25684a314c2 0x21140818571052a 0xb4327819f0e3e 0x153c2a4854d02b2) (w 0x30943284005817a 0x24cc4b88b15112e 0x133c1f6842880d3 0x1afc2f6862b080a)) (q (w 0x1c3c1da837704d2 0x3462f386850c9e 0x17b41da822106a1 0x10dc395840d17ae) (w 0x1c143a587010e16 0x8862db879e8207 0x150c24780d111a1 0x1a447881030442))) (q (q (w 0xa545c089330bb2 0x16043a5818f0342 0x1a3c25287050e56 0x15342a381590c9e) (w 0x14422854f0a92 0x24ca068c02d017a 0xb406881038bae 0x25c41308c2481a3)) (q (w 0x88447885948443 0x247c1dc81bd0656 0x1cac14a84a7095a 0x153c2a4854d02b2) (w 0xb40028685108a 0x128c05e80d10aea 0x1cac230400581a2 0xa5424d891f0772)))))))))) (q (q (q (q (w 0x15ec2bf85190a3a 0x21140cf80751656 0x325c5cf40bd8cb2 0x3463bb877f0f1e) (w 0x3420dec4bd09bd 0x174c35685310a7e 0x98413489ff0bfa 0x151c39582c502a2)) (q (w 0xee42a785490a9a 0x247c195832f067e 0x1a140cf864f052a 0x1a1405e884502b2) (w 0xb40cf84690c9e 0x5542bf40bd800a 0xa8c17740d18af6 0x332433683a7133a))) (q (q (w 0x7f40fd81f10efe 0x1df4188878f12e2 0x24a43ba848f0366 0xa54068818f0332) (w 0x2f4002863f0c9e 0xeb43428659108a 0x1e3a068c675005a 0x15fc0c787750896)) (q (w 0x55632c849b072e 0x344081c4a30205 0x2f4002802d02aa 0x10c4110877c81a3) (w 0x1d643bb872b034e 0x123a0aac1590eea 0x1e9440487c30eca 0x5541dc41fb927a)))) (q (q (q (w 0x145db8295123e 0x15342a786850c9e 0x152405e802d108a 0x123c3be415581a2) (w 0x63c2ba877500d2 0x2edc0fd872b02aa 0x211405e80050c9e 0x15242a6802d0d0a)) (q (w 0xb408180d10a9e 0xcfc14683ba800b 0x129c665886e80d3 0x67c48f832b11ee) (w 0x1414a86850c9e 0x6e42e740bd805a 0xcac3c680d181c6 0x193c5db876d123e))) (q (q (w 0x224a081c7af0d0a 0xff420288290b96 0x225432c8a1f06ce 0x2904449415590ae) (w 0x260456f862b1052 0x5542a385490d7e 0xcac2f383a9076a 0x3442538ba717b2)) (q (w 0x16fc437881301c6 0x332c247878d0f96 0x150c081818f0332 0x1fc444a80bd0f5e) (w 0x2edc3b6829510ae 0xb433a86850c9e 0x5800a 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2150150837085366486082543669100548),(2,139096341880919),(3,9445872510600199495884),(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(23,1153060607861137495),(24,846777897163235461),(28,108313439338637),(29,9445872497403912192181),(37,423386197420032007),(40,58337533764408135539343493),(46,59847953106111429574983815),(49,35665710034617308832768037),(52,35737148063773),(55,56630687752199),(58,64877494984771),(66,4462669916623847844076646281920645),(67,41210530509533317509903960959219826808),(69,557131355396702527567445622932),(75,609136323133382041685091147919),(77,139104932700348),(78,609123930057022716587333296176),(84,100617461899396),(88,88859811120687052333809673),(99,968373436358566035),(105,67103500276667713489936531),(110,292188910518474554870438731826),(120,990907379897245829),(123,982960057972650308992139255812),(126,604181237470888784485688778900),(142,74357461301979076927676551),(147,7896021713497137275014),(166,9445800431014116835488),(168,14905446628855638130717),(172,67),(185,67405731727066671241920652),(188,552174456161016907438387986568),(189,436896996973273119),(191,563003284902903825),(192,43984559145005),(194,67103020661321796974485639),(198,4503234731298638596562915014361230),(205,4543774796842721942686276629307421),(213,557121078272726585324201902213),(216,725163659088871452),(217,1139537711398584407),(222,531472589483327507),(227,869283249036984348),(229,262474119626695511910847709250),(230,218259904036963),(231,292182262238091870861338394628),(232,224307217989731),(233,139104932954300),(246,12081004709),(247,11544076420),(255,85772175212572),(260,75566645376010738036424871),(261,126455515504774),(271,1121500773102297223),(273,136904768495797),(274,33551602487808252008824862),(277,43984693362735),(278,1139537714418712663),(279,53330676531217),(281,119989097627488584571437060),(282,102266259734690),(284,1008890439170834528),(287,2150185509078721687468452836917285),(288,12027736546106405347376),(294,9002839869819446468756),(298,77380587426678003687923865),(305,531454995955310607),(307,67101249760377172994998414),(311,860289795288826018),(314,9076622342514455814294),(317,59380540940341),(325,62870046294216368882516103),(349,302093037177397441584209240101),(350,32988905898004),(354,262470492037476332793191841836),(357,846777897163456660),(358,9445872477062477136025),(362,828761848849604741),(365,34088551759894),(369,4353823453049633685526),(370,9187550532977523703905),(373,105015844151461),(374,855785096552431766),(376,869295345343078550),(378,106115154485398),(380,106115288703030),(385,136901613240372),(396,35667591764654508822978615),(402,436900845800644625),(403,1153056759436763291),(418,55616491349509745386070151),(422,262462633392378466706752110620),(423,307041168638452088749129302044),(426,869298643609600157),(427,9445602263833278406809),(429,7121271975399778410649),(430,1139514621251829917),(438,1153043564290498719),(441,9298023808193998979227),(451,14462535618802949144606),(452,1139547059999326328),(453,869299743725289634),(454,869299742987010207),(457,9335151506614470058146),(459,531481387657257039),(462,4503148070054836992469201363058833),(463,105015642783906),(464,105014904504479),(465,8523220018653901873302),(469,6375989296),(479,139103321907359),(481,56629010030645),(482,37782953658532082238308398),(493,80273342496835),(495,586851286105039503156626858013),(496,9003002015350158434457),(497,30226798351064124178899015),(498,887298196832829572),(499,896305396087570564),(500,950348591616016516),(501,124804368744580),(505,1459208065542299652),(506,1459221259950268420),(507,9003002015350762578068),(509,73752592545782794016063636),(519,12027736546106405347334),(520,12027736550504854511622),(522,88859811120689798562496517),(525,1035945575865450695),(526,963883583378350214),(527,1035945575462789254),(529,4353859491194313760790),(539,15053020595190753755202),(541,923326993851793540),(543,73752592230481335163707428),(544,932334193106534532),(546,15436406927),(547,986377388634980484),(548,69521425837985653746557078),(552,418877101442646084),(562,66800715437450194964250757),(564,53331481591837),(567,490279570370334538756994957447),(569,7248404551),(575,1008921229187940551),(580,9224480044422792798398),(583,139100368928925),(590,436900846203306001),(591,436891499951816733),(594,307041169708493860410606764060),(597,59378527240209),(612,9076870068535266394247),(614,1153060609539449013),(621,51682885550102),(624,140754468380829),(625,8117414157133615865989),(640,2150158270771006118245676999958572),(646,4612109407376003186714),(647,106113073643572),(651,1013430877135978650),(670,436900846270685213),(683,262472306053458110236139733022),(702,3579091739247529664529),(712,990910128676315293),(713,1884387),(715,1293590241111605697808843381229015308232409132),(717,522473088689446917),(721,495452590638293065),(724,60480052314167),(725,531458844581601318),(729,1071984270166769830),(730,74357498236005667501949062),(733,554643384510125345022019035189),(736,531472590288748551),(741,1044962120432017583),(742,563013732343971899),(743,9335178504568707457172),(744,20605184028558946394381239652723081222),(751,563005485335814217),(752,13429788191944442740780),(754,15906472108),(758,1648378493358686254),(762,131407076245678),(763,684615319524114460),(773,3726584616047455150086),(774,531472589483565078),(784,124809335308436),(787,1130507972356915350),(810,869299741644218421),(818,98962489540660),(823,531476438915145747),(828,109961364504585),(830,1126036810940031135),(835,8301958157414907936913),(836,123710025072792),(850,633901773896676362166604251298),(851,1955584570788780490756),(853,9002880402216092672153),(855,463922444504735766),(861,140753462083774),(862,1351821),(871,1751936540138848260),(872,67102393472023290916814995),(873,119687567288493311217205314),(874,1787965337157812228),(875,8191196629828961018006),(876,1751958533056086060),(877,1823994134176776196),(878,1842008532686258180),(879,7748447747163028619411),(881,3350793),(882,3350797),(884,391848905400533023),(885,3318037),(887,57429843203460139597349006),(888,3252503),(890,3350811),(893,3252519),(895,1769972931565568044),(896,14352044320389790793794),(897,1783483730447679532),(898,14499618272979467206722),(899,1819512527466643500),(900,1842030525603495980),(902,122602056712224),(904,1008859096713429022),(905,1108016365452378302),(906,824258249155092630),(908,3219781),(909,3252549),(910,3318085),(912,3187015),(914,3252551),(915,3318087),(917,14942340130748496445506),(918,14610298737421724516418),(920,544968543952085012),(921,3187055),(922,262472305979671133941301526556),(923,2150098845719631841347876782391300),(925,463918595878494230),(926,3318111),(928,80273342496875),(929,80273342496868),(930,900800198816596040),(932,864771401797632064),(934,1134987379439861884),(937,963850593599782998),(938,819735405523927094),(939,1035908187637710950),(951,66497709295870380772401300),(956,633901773822830824228437811253),(961,1153060609539448991),(962,83572682702980),(969,14905446623357811671084),(973,6789217068525882196125),(979,1008886589873487968),(985,990898033041580185),(988,68725651431484),(994,711649014467035166),(998,1139511323186667673),(1001,66498668558093459783843974),(1003,495452589698629654),(1005,59380406329364),(1007,810728206269186100),(1009,16712016102),(1011,68726255394893),(1013,68723839180832),(1015,16039903312),(1017,77379443638467942919012514),(1019,423386197419933718),(1021,824258248752439446),(1022,623997346814183088106639982782),(1024,544991083940454420),(1029,55529364168754),(1036,563013732344012859),(1040,262470492037476332793661702193),(1041,100065826373686),(1047,869295344537772182),(1058,876609),(1061,1153052361591742654),(1062,1153056210285240527),(1064,55529901097013),(1066,2353021977261412141442458263388166),(1068,9002839869819446263945),(1069,1117012568181407864),(1070,2550308869),(1071,9445872497399079673909),(1072,68726255222837),(1074,1116972980930379896),(1076,3221397509),(1081,1135008823070654518),(1088,531488534885449778),(1094,35737685041172),(1102,855784546461073558),(1108,217710416314417),(1110,4353895523839958917158),(1111,4353868498393568501830),(1112,626473226892776309469433274421),(1113,6383316631413488566420),(1114,106115691282594),(1115,563013729055580196),(1116,1071984270166614182),(1117,544759509646406076895413289100),(1118,51682885394454),(1119,531458844581601302),(1120,391847256133115935),(1121,139104932954332),(1122,140754468831452),(1123,56826191963905616159858828),(1124,136349710483528),(1125,10268639304),(1126,16711352392),(1127,983112),(1128,98966314745908),(1129,1139544860908855484),(1130,141304224751680),(1131,262472003637517751443241058334),(1132,869283249036984350),(1133,7121159369465303056526),(1135,139102986444981),(1136,1139534415548293293),(1137,10268442696),(1138,141295566651456),(1139,828762948696793238),(1140,105563384512576),(1142,1139544861244620988),(1143,869283249036443676),(1144,84122639171612),(1145,1112492474403037332),(1146,544965795038658580),(1147,626473226744986171454265884704),(1148,9002857885867424587923),(1149,1098981675520925843),(1150,9445602261634255151257),(1151,855785096552530070),(1152,68727664844860),(1153,56631627276341),(1154,105007722922016),(1155,1153056760510832830),(1156,14610298723676822274079),(1157,10201571437),(1158,1098999268512260244),(1159,139104932921528),(1160,7895931627206777421888),(1162,2150158273491089243907087965470759),(1163,16980385980),(1164,563013732344234035),(1165,76473745609589085973504087),(1166,563013731874471996),(1167,4362567712),(1168,123710025072775),(1169,35738154696721),(1170,77380587633821038303223861),(1171,10200981541),(1172,711652310518341665),(1173,1153060609338491102),(1175,1139514621721690274),(1176,522450545815232548),(1177,7248412737),(1178,684615869347209281),(1179,11990861078954968186946),(1180,554006533089566756),(1181,1121496924677243028),(1183,55528894365734),(1185,75264708924862433375731764),(1186,100063947628598),(1187,121502545027104),(1188,117656133673046),(1189,562985691106377760),(1190,68723839246368),(1191,8302025739449482346655),(1192,138000387637410),(1193,531454996156563478),(1194,563017031415767085),(1196,77379443679000888247312541),(1197,1153058410315186360),(1198,109959552278600),(1199,9002880406064719110308),(1200,53331213467656),(1201,53331213467716),(1202,4353927053983474966566),(1203,4612208495364569530436),(1204,869298644079460514),(1205,851279847053607069),(1206,7084401004151520624668),(1207,990912328638914717),(1208,55529699713062),(1209,66497856775238581711151237),(1210,1121499673590669476),(1211,1121500773102297238),(1212,7121289988698641997972),(1213,9224480053219691053215),(1214,391848905400434719),(1216,1126030763625996447),(1217,55528894283784),(1218,8117414157133750182035),(1219,563013731270230067),(1220,4612208486565724725268),(1221,8191210140627843006487),(1222,9224480056518695641235),(1223,100615985537171),(1224,522476937181364277),(1225,1108016365116547231),(1226,4543769842966944693432111093366920),(1227,66499000599473590939918484),(1228,57429880105957135337283726),(1229,4353724365611360108575),(1230,55528894382100),(1231,68727664844892),(1232,68727664451629),(1233,6789122479188066099209),(1234,53199193175658590463164552),(1235,7084252354570109820981),(1236,100067236438150),(1237,1153058409375260853),(1239,262463237855265752723526688774),(1240,6789226075725002719382),(1241,113260906135695),(1242,531485236082139206),(1244,633883637795502616463772221585),(1245,77378373745326614956474513),(1246,963857191877664901),(1247,66497856833787026402869393),(1248,69823804902881143901438114),(1249,77380070868302694383354000),(1250,9445872507299181199522),(1251,869298644079460476),(1252,1126035161873916063),(1253,1098981675722277045),(1254,55617266090229097342738524),(1255,531481386449158182),(1256,609136019573626447386241278105),(1257,9076870067985173766183),(1258,4989928379747691696418005302566985),(1259,4899504145),(1260,71938096822548198350643345),(1264,6678505075586893078685),(1265,869295345343185049),(1266,522473088689348653),(1267,16442916916),(1268,9445773406117616279718),(1269,1022418282630906004),(1270,9445859000898815402159),(1271,43985364615185),(1272,9445602261633180622909),(1273,8523224525002509566087),(1274,2150158270770895455797282720595974),(1275,9298023808193663434908),(1276,1153058960070008895),(1277,9076874545743393079471),(1278,2150187981331801415933833607741446),(1279,544996034964398118),(1280,8523251547150365376687),(1281,963870386419851397),(1282,1126035159524434015),(1283,6789226077374270161046),(1284,66497856797758229383905413),(1285,544992186539229222),(1286,463926292795432998),(1287,105564995960997),(1288,10201727025),(1289,8523328117690885988497),(1290,77380587359119061139497122),(1291,138548129792049),(1292,40877493286893093070546677368456577159),(1293,109960827043889),(1294,9664495665),(1295,4949452681642902331492958944698438),(1296,106115221610659),(1298,292763116058705949),(1299,119860593524836),(1301,828762948696793241),(1302,100617461948569),(1303,9335151503865019818162),(1304,563003286043746333),(1305,19275854704914700384683229046326542372),(1306,84119082115081),(1307,982960057972650308992139182084),(1308,122407650373614628820762655),(1309,619044376771883155458056511638),(1310,16912425077),(1311,12080586869),(1313,7047444454062500708488),(1314,9002961468658854166676),(1315,1747438441694011396),(1316,66497856883338167377436820),(1317,563009333827960868),(1318,53331213451272),(1319,15906472101),(1320,15906611365),(1321,1134975279442591774),(1322,262474420603564631530274086916),(1323,1153060609338359998),(1324,9224480044421651202096),(1326,139100570427549),(1327,869296994543485073),(1328,15053020599039849799746),(1331,436899747496984607),(1332,436899193781739549),(1333,139103120662711),(1334,19608263123337797104888641596000747524),(1335,47832917008403),(1336,968380035039142047),(1339,307041168527758110209454997532),(1340,67102393472023290447011975),(1341,3431418694817707868166),(1342,725166955476254736),(1343,56631426072631),(1344,9445872513900344877244),(1345,896315842521899142),(1347,531472588476923911),(1348,9150621011631615606880),(1349,141304223498304),(1350,53332488593440),(1351,876624),(1352,563013731874521156),(1353,138546250604604),(1354,2535588435189964629980699823538204),(1355,7121289990349184696480),(1356,4612172462718990975005),(1357,32038895686789422668677150),(1359,66498668612138854335643805),(1360,68727262240860),(1361,563013731270230075),(1362,563013731270221853),(1363,1126030763626258622),(1364,1139544861982597308),(1365,614092011044941609280845578388),(1366,522476937181044741),(1367,1126036812013772990),(1368,47832447107091),(1370,30239858483222),(1371,4353679326866038972454),(1372,563013731270139949),(1373,563013731270271035),(1374,1648378493358686247),(1375,2656412220204165152772),(1376,522476937315917860),(1377,544994935452770340),(1378,4353895526039519092809),(1380,1135029716073283614),(1382,860252403705200678),(1383,522476937315917892),(1384,522473088353935396),(1385,136353804632183),(1386,1098999269787467924),(1387,436892599463755784),(1388,9297861653862831333392),(1389,562985691508899871),(1390,11879391270),(1391,1126026915335233695),(1392,4612208495364569268260),(1393,1098999269787074629),(1396,1153058958460068023),(1397,563013731270484028),(1400,981902380337037398),(1402,106115154485405),(1403,47833655312391),(1405,11207573512),(1406,13503503106795475697710),(1407,68726255386672),(1408,53332622778400),(1409,122602056654880),(1410,563003286044024861),(1411,76167972019532010070442038),(1412,9261364504478491115668),(1413,9076798001593969074199),(1414,99515802632220),(1415,604171565363310545109981020308),(1416,55529364185141),(1417,563013732344234075),(1418,5369094183),(1421,9445859000901500125390),(1423,66498484090639526938181777),(1424,68009198643311589585002644),(1426,37783285817029995511898167),(1427,436892599463739424),(1428,436893149621911583),(1429,53332622811168),(1430,563017030878896181),(1431,1139516820879048857),(1432,477902286077402023408285507729),(1433,16040648871),(1435,59380137852945),(1436,131403519197328),(1437,17614238560735380151456110419145769004),(1438,9002839869819446263940),(1439,846777897163571348),(1440,53331213451281),(1441,436896997979717663),(1442,436896997979987999),(1443,55616491349509745386070149),(1444,55616491367525793297211525),(1445,52896666541324006669254792),(1446,450660652856521586483122995334),(1447,4989943235330579381096770515427401),(1448,74357424264358697190703278),(1449,59380138057776),(1450,16980123805),(1451,68726389776452),(1452,436884901674221599),(1453,16643981398),(1454,9224444015624163000482),(1455,2039894),(1456,743162665241452636),(1457,126455716831366),(1458,563003284903239712),(1459,4612208486566060204064),(1460,983126),(1461,544969643463712790),(1462,68726255263797),(1464,1153052361591603359),(1465,1139548160517439645),(1466,37783470284472382948671549),(1467,562982942461566996),(1468,4279937388216808874004),(1469,1116998273120780341),(1470,1648376844091261006),(1471,140751515803838),(1472,7382630465),(1473,436884902144081949),(1475,15905456176),(1476,522450546083667988),(1477,2393557092254411721618985261776900),(1478,16980476129),(1479,828761849185206425),(1480,262474119663435857878048833567),(1481,824256599485046934),(1482,9150292209824074612856),(1483,117653515968549),(1484,1071984270166999238),(1485,9298059812248247607377),(1486,9297875169613139968124),(1487,119860593524888),(1489,4464535452035601326102),(1490,106113677393950),(1491,60479649685552),(1492,16040902799),(1493,136901278040116),(1495,292768064666329117),(1496,1008926177124515936),(1497,626473226744576334541319700512),(1498,619044377362102366685046128662),(1499,9335178535350804422673),(1500,33551602663459632861003820),(1501,9261373532570748764310),(1502,74357719556396108056346774),(1503,9076653871010986516646),(1504,14905446628855973863456),(1505,67103463518288104782012566),(1506,1130537661654139028),(1507,67103020796430335752716433),(1508,436896997912944708),(1510,139101174169628),(1512,4353927053983005065238),(1513,6678424000340991131676),(1514,55528894365704),(1515,14905446628856175190060),(1516,626464157218677831915835392145),(1517,9002839869819446395033),(1518,53332622934089),(1519,963883583378350217),(1520,702645111263600673),(1521,1139537712271302818),(1522,53330676457501),(1523,33551491928950896100589612),(1525,68726389776437),(1526,544987237797478422),(1528,563003286044237904),(1529,262474119257666047147497807878),(1530,463926292795433015),(1531,144295676237479092629783422816950273032236),(1532,1135026966690889852),(1534,56628540211208),(1535,463918595744276548),(1536,436891499951816712),(1537,1153058959534121150),(1538,16644907207),(1539,74357719605944501929582758),(1540,9335043392731528536217),(1541,2150098843603716468584701136879620),(1542,4362584124),(1543,463922444504588319),(1544,563013732344258651),(1545,563013732343963701),(1546,68723839320109),(1547,563017031416135757),(1548,869299744128016546),(1549,2535605765745018684318307206922268),(1550,122105418783585388976259104),(1551,59243416400319521383055493),(1552,563009333223759925),(1553,554006529867948068),(1555,4612208486565724725284),(1556,391858252457369607),(1557,1098979476296196244),(1558,75566350228087963141791897),(1560,103910627254322),(1561,5132068673496107718045617410441361),(1562,140752388079727),(1563,68726255288356),(1564,684626312559861791),(1565,544987237797478470),(1566,83571205734452),(1567,633901773859553156347019845685),(1568,68726255484988),(1570,981897982155915292),(1571,815235105438089244),(1572,906207776164213587197641023541),(1573,56630217932847),(1574,35738289037344),(1575,35737819275296),(1576,8523220020303169265814),(1577,1126035160665809055),(1578,123151745196069),(1579,614073574520206457037761798231),(1580,53331213066245),(1582,7896026202252887867529),(1583,9150301217023463555192),(1584,1117015316825890936),(1585,55617266207344130883035289),(1586,1013431426018943123),(1587,7248404528),(1589,19608263031720864063334200607175327766),(1590,633883637574105654933947916441),(1591,60479649480721),(1592,141304223694912),(1593,563017031751606364),(1594,59380137992209),(1596,1747451636101980164),(1597,522476937181675573),(1598,136904835907737),(1599,53331213467665),(1601,8818399452329718177942),(1602,1121502422502916148),(1603,131407076245671),(1604,981897982156275784),(1605,653661659850430338636724617220),(1606,62871226944392128122421384),(1607,2150098845719558045365482201071620),(1608,2150158270771006118239079124811820),(1609,68009751991577410062631048),(1610,53331213467655),(1612,262474118335261271873208705030),(1613,522450545680990253),(1614,1004404982089474194),(1615,40135395950599),(1616,74959046177398833338679416),(1617,463922444504735799),(1618,563017031751532604),(1619,292763115857379348),(1620,1153060606720876727),(1621,531481384569946134),(1622,5071211537234722646771368741978134),(1624,9445872503449481109661),(1625,1008928926440464542),(1626,12684107808),(1627,531476439183843350),(1628,126112335646474244),(1629,287220224957082510403370631174),(1630,531481384569970710),(1631,1139533865859792992),(1632,423386198426705951),(1633,8486403077402134356055)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743024,get4 s2743024 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743024 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x136426e804917e5 0x10a403283f4805b 0x152428e857a817b 0x40e0138cb881a3) (w 0x5420aaccbb0e61 0xffc53641fb8e56 0x88662c8cb883fb 0x10b2119c0f90465)) (q (w 0x1c6c36940bd817a 0x8cc0de431b817a 0xfc41f786d30daa 0x6f6202806f0852) (w 0x16e219fc0cb0e61 0x1cac60e43518c5e 0xa94320815486cf 0x8c012859c82ab))) (q (q (w 0x10c60d9878e881b 0x10d63c78bf50f19 0xba225c7870efe 0x1eb2230c0051516) (w 0x202c195833b16e6 0x174c2ec859b14aa 0x221c54489710b1e 0x2044444888b10a6)) (q (w 0x1a1443688110c82 0x11ee33a800508c2 0x1cec07987fb0f15 0x7c41578a2f0972) (w 0x221c5fa8a0b104e 0x11ec44484050b26 0x11ee002864f10da 0x13e43c6885f0ef9)))) (q (q (q (w 0x131623d8a3f0a6e 0x330c2f388e11389 0x13e43c6877b0896 0x131623d8537098a) (w 0x64435d85610eed 0xed41dd85e706ee 0x23b42e9832b0bfa 0x193c27c8775171a)) (q (w 0x142614a84e10a6e 0x11ee23d86c30989 0x1316002878b09fa 0x1312260c4c112dd) (w 0xbda23dc47b09ea 0x173c3d644c58236 0x18b431b85b48a17 0xcec0d8850a8a57))) (q (q (w 0x16ec15f86e90656 0x221c31f81e5054a 0x64453b450b800a 0x7cc1dc83b513ca) (w 0x25f41bf86170556 0x8fa29bc63f0dd2 0x136c25d843f07fe 0x1cda21fc63f176a)) (q (w 0xb6410a81e703c2 0xfec226843f0202 0xde42a385650cde 0x2b7c2f883a918a6) (w 0x1a8c49783b504b2 0x222c429864f0656 0x1a1444386590fda 0xbc14a847b0cd2))))) (q (q (q (q (w 0xbe002886d08c2 0x16bc2d8805b0839 0x15941fd84670c42 0x16ba02dc6690ad6) (w 0x2dc1ef863717be 0x95c2f183b905a6 0x8d41bb82510496 0x16c56f89930d7e)) (q (w 0x12542f3876b035a 0x174c49985fd0956 0x1fb432784d10d5a 0xa5423d86690d0a) (w 0x19d42df80e908c2 0x66a02dc00510da 0xb4c23f86bd141e 0x6144d488b90b66))) (q (q (w 0x1afc1bb83b9031e 0x32fc2f7856b18a6 0x193c0a4805b0a7e 0xb5c23d8669075a) (w 0x1f2401786750b7e 0x1a3c44582950a6e 0x1a14285881101d2 0xbe0028461110e)) (q (w 0x16e3d681b1091d 0x14dc02d84fd005d 0x204414a888b0d1e 0x118444386850a16) (w 0x176464c402f800a 0x173c1958991076a 0x63c0c887ad01c6 0x86c021888b1722)))) (q (q (q (w 0x221c4b8829503ca 0x6c406485ce80b7 0xcac19d899d0f5a 0x43417b809d0546) (w 0x7c402d87c9074e 0xa54342888712e2 0xcac1dd405b904e 0xbec3d682cf0322)) (q (w 0x1c4407487cd055e 0xbc413805b1022 0x18fc2cf864f0f16 0xa5423d8669110e) (w 0x136a002c00508c2 0x8b423d402f83fa 0x13e4002405b800a 0xae43478c3c813b))) (q (q (w 0x142204ec09d00b6 0x274002805b0d86 0x16e10384c4800b 0x206a04ec0bb1971) (w 0x66e44c889f04f6 0x227a0d8c4ff10e9 0x13fc002889917ea 0x66a0d8c0050362)) (q (w 0x202a0cdc5d3000a 0xe220fec99d135e 0x20c40cd88c51952 0x31c40d884ff108e) (w 0x1ac237419b800a 0x1c401f422d821a 0x574116886507f2 0x314c0f681830836)))))) (q (q (q (q (q (w 0xd741b880910752 0x164c342898d0ffe 0x434071864f0cda 0x38c6168c610b9e) (w 0x6643da87710f9e 0x247c0c7819f0342 0x1a1456085d31162 0x191c44f81e509a2)) (q (w 0x20c4002881b1132 0x6c427f8005111e 0x10d43c3419b8336 0x16f44ad41b18336) (w 0x8b6002879483db 0x8b43c08783187d 0x9460028c710336 0x209c331830103d9))) (q (q (w 0x31c4128888f107a 0x7b2128c1b1000a 0x201c4028c850cce 0x31c40d882511036) (w 0x150c5f041b1800a 0x2b042e988c5123e 0x1e3449281e50c8e 0x66c0d8878f0d0a)) (q (w 0x1e520d8c19b0f16 0x6c40cd80050d82 0x1e520cdc19b0efa 0x66c00284f909ee) (w 0x95429f803a8337 0x20c201dc363060a 0x1ffc16681b197ea 0x143ca80051132)))) (q (q (q (w 0x26ac27f844a83db 0x66c0f685bd0336 0x133c31589d483db 0x2e3c167803d0d46) (w 0x193c07480a905f6 0x315c15780051132 0x22640d88795000a 0x140f6819b111e)) (q (w 0x1e3a0cdc1ed0d82 0x66c002889f09fe 0x21d427f87868337 0x1e520cdc19b000a) (w 0x66c00281b189f2 0x1f3a0cdc19b09ee 0x67c0cc87b51962 0x1c3452b41ed8ffe))) (q (q (w 0x140f689050cd2 0x1e520f6c4a7052a 0x211c3bc881b0076 0x21d4447819b03da) (w 0x24bc47b403b800a 0x2d142a387cf15be 0x1ffc327819f0afe 0x143428295094e)) (q (w 0x2dcc2e9893283db 0x1444784a706de 0x7b43da42518d0a 0x223c34788e504a2) (w 0x30c42e741ed800a 0xa940718685034a 0x9565a287ce84a3 0x1444c883104a2))))) (q (q (q (q (w 0x80c45c83a284a3 0x4342e7835d0be2 0x9540718685034a 0x23945f287b504a2) (w 0x129c0f681b31036 0x223c0cd868f0b7e 0xec00288750ffe 0x129c48d853c8077)) (q (w 0x1e1c0d984e10eea 0x13fc3c5819b0076 0x7b601d86c10076 0x9460f688d50075) (w 0x7b40d984cd0f01 0x13fc0cd803b04a2 0x66e27b803b8076 0xee01d84f9045a))) (q (q (w 0x18c43138b3309cd 0x6ce33686b90d76 0x205c17a81130f21 0x170c44a859903ca) (w 0x7b6416887f0b8e 0x7b60f688451085 0x2a3a116cc7b1129 0x13b443f4251894e)) (q (w 0x225431f81ec84ab 0x293a0f6c2551146 0x28544ba81d30136 0x205c59688428137) (w 0x9561e2869a83a7 0x302a12bc0230429 0x147c65c42cd83e6 0xdc60ac86d50e5a)))) (q (q (q (w 0x17f203cc45b00f1 0x1441d43898baa 0x7640ed863a87bf 0x106e2ad8ae887f7) (w 0x2462052c1570149 0x180c35041578c0e 0x14cc260443f8d3e 0x107e272841e8897)) (q (w 0x116e2f784171731 0x326a230c6850d59 0x73c5c54467868e 0x57c1908374839f) (w 0x11ee28d843688df 0x11fe21f8c1b0d31 0x123e38487470bc1 0xcac1a188f1059d))) (q (q (w 0x66458044c18572 0x133634083c4898b 0x13862928aa50d3a 0xafa266c6830999) (w 0x203a284c63d067a 0x2db43f8450b800a 0x19341848bda8a6f 0xed2184c1d503b2)) (q (w 0x140c0cd453d867a 0xc243ef85371006 0x1dec3ff84f30fd2 0x5400780190e92) (w 0x12fc32783fa8613 0x13ce2538b8087f7 0x1f54478865305a5 0x764195833d0686))))))) (q (q (q (q (q (q (w 0x96c1e2450383aa 0x1eec4c0875505ba 0xddc1da83b702de 0x184c33f86810d7e) (w 0x329421f8c3b09be 0x18f43f08abb0f72 0xff400288030cb2 0x5400c86690b72)) (q (w 0x75c0ed87f5001e 0x12ec2838c3a84b7 0x114622a84508a6f 0x15c63fc87e11041) (w 0x17342ea85f90179 0x1c6c28183b50ae2 0x14dc3f084510e5a 0x1fd433485b907fa))) (q (q (w 0x200c31e81d703b6 0x2e4a2c9c7f9000a 0xdec3aa87bb021a 0x3c0ec801906f2) (w 0x155a2cac1d7002a 0x63407984db0ae6 0x1f84118801902d6 0x63623884430ff2)) (q (w 0x1f140b8816d09b5 0x16542b883bb031a 0x14dc228859306ee 0xff4243848b04b6) (w 0x76c0eb86690b72 0x1440185030fea 0x11c40078019002a 0x3c00c87490e8a)))) (q (q (q (w 0x19a42dc416d802a 0x75c3f4816d083a 0x5b600a87f503b6 0xeda0c6c68507f5) (w 0x13bc0b642318332 0x13a427987ec82db 0x3c3a287490bce 0x96e0b680150032)) (q (w 0x17f42e686810ae1 0x12643a185d51202 0x3c00c8b810942 0x140c31e85e7002a) (w 0x96c3f480051006 0x643a4874502da 0xe220b6c015001e 0x643a1825b852a))) (q (q (w 0x643a48015001e 0x1d4a1fdc015001e 0xfec401800509e2 0x5400780190bce) (w 0x301c2d843fb82da 0x1fd40b683fb0cd2 0x200a0b6c1db03ae 0x8fa0edc0050baa)) (q (w 0x18443408c3b08fa 0x76c34d85cd0b32 0x168c50685df04ca 0x10143fc87e10b1e) (w 0x14401863d0a06 0x5b427e87450fe2 0x3c00c87490612 0x6320b6c77b002a))))) (q (q (q (q (w 0x13bc3a9418d8cd6 0x54007801903b7 0x122c2488bbc8613 0xc221fdc18b0cd6) (w 0x16020b6c77b02da 0x2e3a184c57902e2 0xeb40b6448b860a 0x1f7417f878489e3)) (q (w 0x5400c800f09e2 0x13c451087dc89e7 0x3c00c875509e6 0x1f8401744f3802a) (w 0x140e27986610ff2 0xfc401d8a911005 0x137428186050c2a 0x1fc427986610842))) (q (q (w 0x140cd87fe8a07 0x14de27f877a8337 0x1d0c3d988010fbd 0x88400a800f0032) (w 0x15e428c85250f3a 0x66c401853710ca 0x140c08080f90ef6 0x108400a800f0032)) (q (w 0x13cc27887dd094e 0x5400c800f03b6 0x5400c800f0f0a 0xe6c3f786ba83b7) (w 0x1fa42a787bb0d8e 0x13c43ee84a709da 0x1d0c2ea81db0a8e 0x200c00a800f0032)))) (q (q (q (w 0x19fc290899e8443 0x19a43a586bf0e0a 0x1eec3fa85ed0736 0x1fe43f0854f037a) (w 0x151c27984f10fba 0x11f42f386431822 0x18042fd825f03b6 0x1e120dec5d5094e)) (q (w 0x6f43a981db89de 0x196c00a800f0032 0x1d0c110886509e6 0x200c00a800f0032) (w 0x6340cd87e8837b 0x1dea0c6c421037a 0x6360c687e509fa 0x122a0cdc51b1625))) (q (q (w 0x1e120dec1d503b2 0x5400c800f09f2 0xe72007c18d0fda 0x176c34c418d823e) (w 0xf4c17583d883b3 0xe7603f81608443 0x11f625682970c01 0x111c64484fd0f09)) (q (w 0x122e007843b0882 0xb12278c5d5144d 0x97c290851b0a9a 0x17ec30085810afe) (w 0xd1c0f48c2289e7 0x133a281c6471342 0x194c28c8525161a 0x15c627f87848a6f)))))) (q (q (q (q (q (w 0x13622c7c5bf0b5d 0x2ec22c9c4bb1822 0x167628d859589f2 0x168625385490af1) (w 0x16742d1cc73144d 0x2bc4002874d0d02 0x111c21d844103b6 0x1e142b88865001e)) (q (w 0x142d1874c8b3b 0x10ec22081db15e2 0x15c4432800f088e 0x2f9c2c787568b47) (w 0x17542fd8c130bce 0x38c267861d0e86 0x14943ef8c451342 0x168c28c85210a6e))) (q (q (w 0xf941ed83eb094e 0x18f421083e907ce 0x76c57880050e9a 0x3c223843b0882) (w 0x1e14245857110ca 0x10ec22085950b3a 0xf9e3c2800f088e 0x1d341f5c4f1087d)) (q (w 0x2bc42b88865000a 0x111c21d844103b6 0x177c51344f1801e 0x17ec300825f058a) (w 0x15342788693068e 0xf6c3a084a70af2 0x1a0c307859d0916 0x2194002874d07ce)))) (q (q (q (w 0x11040ed8af10ae2 0x165400784470876 0x3c223843b0882 0xecc23f44f18f0a) (w 0x17ec3008ab904be 0x16040a483eb0d26 0x13e45d88545094e 0x1f7c32980e9099e)) (q (w 0xfa41f2874109e2 0xf9c3c2848b0c7a 0x15c443280050e9a 0x10ec22081db15e2) (w 0xf821f5c00f088e 0xffc61d43e18ca6 0x97c27982c50ae6 0x16642fd860103d2))) (q (q (w 0x2ec43a184a70a42 0x18f41ed874109f2 0x1a0c308860f0b3a 0x143a683e70d22) (w 0xfac28c83e10fbe 0x15c4432848b0f0a 0x10ec22081db15e2 0x3c1f283e9088e)) (q (w 0x182430884de83b7 0x424088875283d3 0xf6e0748b3e84bf 0xf96038806b0ea5) (w 0x202a036c06d0515 0x684491428b930e 0xfa62a6872a87cf 0x292a1f5c3ff0e55))))) (q (q (q (q (w 0x1214056443b8baa 0x852220c1bf016e 0x19846554447852a 0x122e14a853c88ff) (w 0xfca278c54f0d5d 0x110400844f38e36 0x42220c5410a66 0xeea29bc5410a66)) (q (w 0x58211ec243047a 0x51a29ec0c10186 0xcd416645718a22 0xd2c2ee843e8ae7) (w 0x34e0d280d28697 0xdce0b1837302d1 0x2baa2c7cc6b05bd 0xfd21b8c72d06e2))) (q (q (w 0x183c5ba4595889e 0x10e422185448b3b 0x10f429d80848873 0x9fe13f809e810b) (w 0xea2d1c9c30d6d 0x13b4407881d09f6 0x206c27f877c8b5f 0x198c48382e48b6f)) (q (w 0x16e615582cc85cb 0x18022ddc02b0db5 0x19cc27345d7851e 0x124413f45d9823e) (w 0x1246277877c84ff 0x15f22efca5f0159 0x4fc175457d895a 0x99e0d282670316)))) (q (q (q (w 0x10a421780450821 0x6360d3818c8823 0x2c6a2f0c54b0589 0x9f449545e38d16) (w 0x9f634286b90d4a 0xbba2fcc4971651 0x181633686bf0c66 0x9be18f824904dd)) (q (w 0x19144aa861308cd 0x1b6259806c863f 0xfca0cdc6430335 0x2a44194607804a) (w 0x121c24440a986fe 0x19d42df4487883a 0x182625a8c928913 0x16a315c68d1381))) (q (q (w 0x4444f9405b8ce2 0xabc12689b08c77 0x193617f8a968c8f 0x76a328cb6d1131) (w 0x21ea06bc0d701ce 0x114c16240e796da 0xeec1db86a104ba 0xb8a333cb671576)) (q (w 0x11633080450086 0xb8e0d78305079d 0x30a21a2c10b0689 0x3c45a46718c32) (w 0x15fc28d8b3a8ce7 0x622348cb2b0af6 0x1b14654469f827e 0x1e612280788d43)))))))) (q (q (q (q (q (q (q (w 0x97a122c059083d 0x194c47d425f8226 0x1461148050883f 0x19ba351c1b912e5) (w 0x1a2c20d466f8cc2 0x1a963228c128837 0xe5a354c661150d 0x1b0404d43978cba)) (q (w 0xfee2b583fa8137 0x119a247c5c3091d 0x3404244678c8a 0x1676301859c810b) (w 0x309a301c62f0c55 0x30ac323462b8c8a 0x1ab603a8a368c8f 0x3da365c65f17a1))) (q (q (w 0x190c14540f780ea 0x3f607780fc8517 0x199a017c075005d 0x9c404f40759542) (w 0x74a333c0b7015e 0xe7c5df41d38b86 0x1bb6007839e8dc3 0x18bc4a8826d0b61)) (q (w 0x440ed46fd8cd2 0x22040e5861a8e17 0x1c3611389f68397 0x1c3e34085070d39) (w 0xb7a38fcab70429 0x1b2394c317062a 0x11540ec406d8102 0x12b40cb8b4283b3)))) (q (q (q (w 0x15940d28bc28e5f 0x15242a684a48e6f 0xb7c4f882c0894b 0x17c44a8473f854a) (w 0x1d0e5ea889a8e83 0x18cc31b84871381 0xddc1ed88f31396 0xeec45083b90656)) (q (w 0x2d3427e821503f2 0xb5c0058803035a 0xa5432981eb03ba 0x21da3a2c0e5006e) (w 0x86c033874789fa 0x4d408787448e93 0x1d223a2c0e5035a 0x7743a287730526))) (q (q (w 0x5ec27788848e8b 0x1d143e884f91122 0x1bf435b4745903a 0x9cc33486cd0b7e) (w 0x2445fa80ad1142 0x13f41d089e110ee 0x1edc3b9810f110a 0x6640cf81a10fa2)) (q (w 0x63c09a84f91122 0x7ac01b889b0e8a 0x207407286751006 0x94c05646fd875a) (w 0x1ff44e0817d0492 0x7c41bb88a1090e 0xac417082df08fe 0x2e3c31682a30c66))))) (q (q (q (q (w 0x3cc087888509fa 0xf9c3b981ad026a 0x1bf44f582cb0656 0x15bc32d86751006) (w 0x39415c800b075a 0x1dcc19583e682fb 0x5f60be80710062 0x4fc26381070dbd)) (q (w 0x23c11a8bf90e9a 0x38440180910126 0x1bba129c08100fe 0x576048815d0752) (w 0x1b41fe8a1f10ed 0x1d345fc888500ba 0x11bc0a085471592 0x62c24a8481027a))) (q (q (w 0x290c057826d0306 0x244164815d015a 0xeb4401836b12d6 0x3845ce81350cb6) (w 0xfa02ec7d1035a 0x11740b4805d058e 0xfe3e881ad08be 0xb4c31686330d69)) (q (w 0x62c133826f0ca6 0x2fe424084830d9a 0x1bba02ec1ad1006 0x1740a0816104de) (w 0x200c09a830b007e 0x15bc16b83ad0cea 0x1f440d680af015a 0x7ac232403f81c6)))) (q (q (q (w 0x4fc0a0823517f2 0x231c0b081690e9a 0x4d4185880312d6 0x23c0498091035a) (w 0xb5c1d686750fa2 0xc564888480bb 0xddc1be8379030e 0x1cc4498802700c6)) (q (w 0xcac4b5881d0c82 0x1d3405c813d02c2 0x229c32d805d00e2 0x23c04881ad1006) (w 0x91c4f0405d8fa2 0x1b60f186dc80c7 0x8d2070c109160d 0x107c12683210e1a))) (q (q (w 0x50626182b30dbe 0x13f443b818f1601 0x22440d787d10a9e 0x234051415d89f2) (w 0x1f441cd818b142e 0x1dcc58085470a9e 0x21dc3b98b9b033a 0xacc42c408d80be)) (q (w 0x1ac038874d0ca6 0x13f40ae8135011a 0x2363db84f91122 0x232051c4ff1155) (w 0x122429541298252 0x2c2688439083a 0x20cc151847f1142 0x177c3b9415d855e)))))) (q (q (q (q (q (w 0xfb401c80971682 0x1f4c26789c706be 0x20cc23f88a102ba 0x18e415782b1024e) (w 0x200c31682a30c6e 0x21dc079865309a2 0x280a01cc00b1122 0x121404889b313c6)) (q (w 0x200c52f80b7015a 0x13c4450412789a2 0x19c50b821a82bb 0x77401b81270ee6) (w 0xb3c16889c706a6 0x21dc09486530072 0xe627c808d025a 0x2c02070c0e11065))) (q (q (w 0x2e743e8854f0326 0x21dc27c88910072 0x13f4051808d0f6e 0xf9c05285808073) (w 0x1ac3b98b9b0526 0x1edc0a0819f0e9a 0x212402f86531006 0x160460084a4811b)) (q (w 0x1dcc5cd81a10afe 0x28e43b8867114e 0x4f43e880a90461 0x130c47c86df0656) (w 0x194c051806b0e9a 0x2340a4884900be 0x1060208044811b 0x190449889af11e9)))) (q (q (q (w 0x1c4035874c808b 0x2a627c8890814b 0xfa2093c37f0461 0x16042bf85070a46) (w 0x125c06882c48253 0xee41978129050a 0x2e0c0348151093e 0x17401f4141833e)) (q (w 0x94c1d0818a807f 0x1edc01f807b00fe 0x17611787730282 0x2e9c2f386cd0d75) (w 0x212414a83770ade 0x219c453805d10ee 0x4cc09780e91006 0x21240bd87d10262))) (q (q (w 0xc14277888510e6 0x22ac27e88770152 0x200c1d0405d89fe 0x144c2b58bf88263) (w 0x1fc12981310dde 0x1edc01f808100f6 0x229c11781410ee6 0x4cc09780e910ce)) (q (w 0x21cc424817b0fa2 0x2a418284ef110a 0x13fc45584fd10ee 0x20401f413180ba) (w 0x125c28e82c4807f 0x54409480690af6 0x19c0514141833e 0x5043db803f0ee6))))) (q (q (q (q (w 0x15ac2b28bf9089a 0x151c098837d06f2 0x21240bd87d100ba 0x21cc182812f0266) (w 0x2a40748867114e 0x13f443b84ff1156 0x4d201fc4ef110a 0x5f40d28b9d011a)) (q (w 0x13f4074817b0fa2 0xeb401f84ef110a 0x17627f88ab0152 0x4d409481ad1735) (w 0x5f45ce808d02a2 0x1edc0cf817b0fa2 0x13f40748867114e 0xeb401f84ef110a))) (q (q (w 0x17427f88ab0152 0x314c03182e280bb 0x15e42a787d10736 0x15042998bf9094e) (w 0x18b440187b30a32 0x25e432986ab0c66 0x13bc442803906c2 0x13f443b803f01d2)) (q (w 0x176054805d1092 0x294c0798a0102b9 0x200c3cd89b1073e 0x13f443b80a90572) (w 0xabc12684ef110a 0x3a401f805d1066 0x1ab438140638ca6 0xe04146854f003e)))) (q (q (q (w 0xeec52980f301c2 0xc4c0cf89b1076e 0x1edc01c83751092 0xf6c126832b00c6) (w 0xfc02e8833055e 0x22ac43b88850cb2 0x2a427f84fd09de 0x200c45380e90ca6)) (q (w 0x6b41a240398572 0x17630f8b08807f 0x2b3a031c6231489 0x28142ff408d8c7e) (w 0x129c46840a38af2 0x124428540a98c02 0x38640e85af1036 0xed42ce8577133d))) (q (q (w 0x86413486070772 0x1d3c38b8abd0bda 0x66c253872b0e02 0xa542ea8809102e) (w 0x4a607087e708ee 0x1662098c701148d 0x183c3408269047e 0x190c2e68901076a)) (q (w 0x1f9c14a838908ee 0x1992099c5d51266 0xa541c489330252 0x16ca0a0c0e10baa) (w 0x5761fe842515f6 0x9942ce84270431 0x164c39a82c518e6 0x50421085bf02ba))))))) (q (q (q (q (q (q (w 0x4cc1a183310682 0x179c23b87e70252 0x203c32c83891266 0x190c40488170922) (w 0xa5407088150baa 0x2d4c40641298cea 0xa5407085d509f6 0x4a6094881b1756)) (q (w 0x2042099c47309b1 0xfb461b414189f2 0x1754054814082bb 0xb82054c77d01c2) (w 0x193445488050466 0x79c10686830656 0x292c4cf8157087e 0xa0c2ea8809102e))) (q (q (w 0x2a414b875f038a 0x1df4277880f0cb2 0x38409488070b6e 0x11cc4b088d082fb) (w 0x1a0c2cc82c50426 0x190c40488170c1e 0x66c054828f0512 0x3840be85210baa)) (q (w 0x27643de41838efa 0xb7407f85f103e2 0x193440282df116a 0x16dc32c81c50faa) (w 0xc5418b807f046a 0xcac1a681690626 0x1e7c47881831202 0x205440b87d50a4a)))) (q (q (q (w 0x71414782890506 0x203c05482970ebe 0x4a4403877d09de 0x5040be851901c2) (w 0x83c4b040a98efa 0x203c4068405141a 0x13e440884ef09fa 0x190c05485d51582)) (q (w 0x7d42d240a981c2 0x66c53040e18bd6 0x129c49941298baa 0x2a6054877c8283) (w 0x204a0bec3ff15ad 0x183416f40a98152 0x125c2bf41838cc2 0x8fe364841a83eb))) (q (q (w 0x94e27385ad0d7d 0x1602133c6850d99 0x1114313407580ea 0x2ce04080b284df) (w 0x86a146c37d0db1 0x175a012c0250056 0x268c26d42c98bba 0xc4e22185e28617)) (q (w 0x4fe0b0813f1661 0x118c25b84810309 0x23c03580b5015a 0x6160f9871e80d7) (w 0x2a218ac9690151 0x7e4365431786c6 0xd7c14e83d48643 0x19a434586b8865f))))) (q (q (q (q (w 0xdd633886a8868b 0x265a191c3230469 0xe3434f43e98a66 0x16e21c6ca5f053a) (w 0xbec5c7441b855a 0x153c518441d855e 0x41e08381da883f 0x109e59e80d503b5)) (q (w 0x36e07680db03b5 0xb2a1a8c3510d7d 0xd8c55488df14a2 0x48408c81da86c7) (w 0x196432b887c8873 0x118e35282c4888b 0x1e5a232caf50151 0x1443e446f8072))) (q (q (w 0x120e00288788903 0x1443d8b971581 0x21ea243c6410902 0x77c10b4489800a) (w 0x12462b28bc2842f 0x76a1a2c55b0689 0x1c2224ac4e3130a 0x19c5ea44978682)) (q (w 0x130e5688734894b 0x2802263c3a51401 0x13fc3cb43918722 0x14ae27f87808a17) (w 0x1dd22b2c07103b5 0x153c29287770352 0x164e0c7857f0b02 0xfce61b81d907e5)))) (q (q (q (w 0x16762ea864315c1 0x1e2a2d2c57102c1 0x14bc00845ad89fe 0x25ac0b440118a76) (w 0x16de2a48cb68b5f 0x16e62ea864312cd 0x16b2231c9a108c5 0xdf45dc45ad89ee)) (q (w 0xb7c20d82da8baf 0x12c45cf441b82b2 0x178e2f7884a8bbf 0x109e3d382b3084d) (w 0x165a06ec2a501b9 0x1aa40fe459793ca 0x7941528159030a 0x5641a3857283fb))) (q (q (w 0x7f633081fc8ae7 0x17ae4dd8c191371 0x1b1c32a87ef05c9 0x16b43c084a70baa) (w 0x2a4210803b0f2e 0xf4a172c4ff0f1a 0x218419586550b26 0xb9433d8677094e)) (q (w 0x1e5c2d687810152 0x13fc3c684210076 0x17ac508860085cb 0x175425383070ef6) (w 0x164e2538592860f 0xb942c986c7060d 0x1e043c6803b0f2e 0x2d7c2d6842109fe)))))) (q (q (q (q (q (w 0x233a172c4ff119a 0x104c50943078842 0xc1e33a83068827 0x175418381410f0d) (w 0x13fc17285ad0f1a 0xb962538b448283 0xc1e32189391659 0x32e22c9cb6d0f19)) (q (w 0x8144e045ad8a4a 0x9f6360827c840b 0x13fc3cb803b16d1 0x50627d81410cea) (w 0x62604883a90311 0x6244f0896b0739 0x278206cc0d9027a 0x4f60c4816100fe))) (q (q (w 0x25ac1b583590409 0x5c3854015802a 0x14ec632852f040b 0x81600d820486b3) (w 0xe762f785671255 0x86a29dc59d110d 0x88c0544607852e 0x18362ea8b368447)) (q (w 0x2fc2311c7af0eb6 0x17740ab46278a92 0x81232ac2df0836 0xe4c29fc5310a7e) (w 0x199629287aa8727 0xb82338c2a51339 0x191415282bf0ae6 0x19ee3808c788cef)))) (q (q (q (w 0xa32223c1f9088d 0x4345a4428d86f2 0xd84054469f834e 0x1e21e800686c3) (w 0x1aae2ea85db0179 0x1a356cc5d0169 0x15342bc40078a62 0x45c36845318936)) (q (w 0x1b060d4839b0ad2 0x1b2e184816f117d 0x5f2115cab50455 0x28ea0bec3ff0616) (w 0xfdc282430b8ad6 0x1b462b58bc687ef 0x2a236cc61f1789 0x19144c446df81de))) (q (q (w 0x7d62a681f48ddf 0x2a237ec9770151 0x324416042b38566 0xedc1dd825d194e) (w 0x3be07785ae84bb 0x2a21dbc005114d 0x12842174305860a 0x98c13545af83b2)) (q (w 0x9ae1b580a884c7 0x2a20f5c1eb0151 0xb5405442d185a2 0xb3e16780a885ab) (w 0x2a217ec2fd0151 0xd7c054435386a6 0x3a607480a886bf 0x2a2169c2d30151))))) (q (q (q (q (w 0x3ac05442cb8596 0x35606a80a881d7 0x2a2072c0e50151 0xbec054436b8ca6) (w 0xabe15780a885f7 0xc42158c2b10151 0xae418643118572 0xb1e16380a8861b)) (q (w 0x2a21b7c36f0151 0x25b4054465392ea 0x1c2e4b580a88e03 0x2a2386c93b0151) (w 0xc405442f585ea 0x1c7e51680a88063 0x2a2126c24d0151 0x28540544735925e))) (q (q (w 0x1d2650380a88e8b 0x2a23a6c9eb0151 0x216405440c7818e 0x16462c880a88ea7) (w 0x2a23aac95f0151 0x2a7c05447579556 0x1d8653880a88ebf 0x2a23b2c79b0151)) (q (w 0x87c054408b8116 0x1de652480a8843f 0x2a23becb0f0151 0x2e3c05447838fa6) (w 0x1e7654180a88f37 0x2a2078c0f10151 0x1c54054427584ea 0x1e7e59080a88e2b)))) (q (q (q (w 0x2a23d2c7b30151 0x273405447b38ff6 0xbe617c80a88f77 0x2a23decc470151) (w 0x278405447bf98a2 0x1dbe3b780a88f87 0x2a23e6cc090151 0x23cc05447d397a6)) (q (w 0x1f6663180a88fab 0x10c23eeca5d0151 0x3f405444318572 0x130626080a881fb) (w 0x2a204dc09b0151 0x25e405441bd837a 0xf6e1ed80a88fbf 0x2a21b9c2b906e5))) (q (q (w 0x2cf405443e187c2 0xb8e17180a88fc3 0x2a20e9c2b903a5 0xe405442b98c8e) (w 0x17602e80a88073 0x2a2031c0630151 0x11bc054441d883a 0xcbe19780a888df)) (q (w 0x2a21b1c3630151 0x17ac0544427884e 0x36606c80a88bd7 0x2a209ec13d0151) (w 0x3bc0544015802a 0xf5c56e81348153 0xe0c1c2870681df 0x2436d86f3020a))))))))) (q (q (q (q (q (q (q (q (w 0x8644e9842c8013 0x14cc2a082048c8f 0x1bce27c88788a67 0x19a435f82670d75) (w 0x18d410485b284cf 0x159c22d85ef0c5e 0x14645b04209882e 0x167222dc7790596)) (q (w 0x116e2ea845b0656 0x9a423b87e70589 0x11de2ea825b1266 0x16ce38589bf0f85) (w 0x70413682770169 0x190c44c46358e16 0x125e19884968fcb 0x4f609e81890e15))) (q (q (w 0x6261668c9f0db5 0x1f9e16e861714fd 0xb4630e862d05a1 0x18760fc865f0fcd) (w 0x18741bb8c350b51 0x1fbe18285ea8fcf 0xd942d2c5a502d1 0x3ec17047f18452)) (q (w 0xdc04447f583ee 0x1fe612f82f48113 0x110c21e84b70ccd 0x37c34f807b1176) (w 0x360dc800d0016 0x292a06fcb5f1105 0x22142ea845b0cca 0xbac1ec887b0d8a)))) (q (q (q (w 0x22c3ef887903ba 0x21aa045c38f0fd2 0x13f40108029149a 0x1fd447a80f51972) (w 0xa943e3865b117e 0x15cc551438f81be 0x16ac45f80f5059a 0x213c43f838f03c6)) (q (w 0x37c32087c70cb6 0xe6c339823706ee 0x1a0c18e42cd8292 0x1cac58a8707066a) (w 0x21ac58085ab0aa2 0xa9432d884f10fe 0x1da40cb84ad09fa 0x5a40b2807f026e))) (q (q (w 0xb3428c851b0a42 0x37c339823706ee 0x4de045839b0f8e 0x21e409b8b551109) (w 0x2e5c022413789f2 0x21fc2d587f503e6 0x1f1c1bb865b109e 0x1eac06f82a50736)) (q (w 0x22e0458137059b 0x19041528b970585 0x22c06480df01d2 0xc541b282cc8117) (w 0x19cc3f483990116 0x99413485aa8117 0xa242ff81378cb6 0xfcc5a98878859b))))) (q (q (q (q (w 0xf3c38e86c90506 0x2ab4383860f07a6 0x61445b85990656 0x794430899d0baa) (w 0x196c43f846710f6 0xa9406f86410116 0x254c07980ee86cb 0x1cc443e80c903f2)) (q (w 0x1b141e9832b17c6 0x196c3f48365110a 0x168a077c0df0116 0x21ea02ec05d05a2) (w 0x1fbc02e81dd0b3a 0x22143f4832b0116 0x252421f4365862e 0xd9436488790a4a))) (q (q (w 0xd8418b87ab110a 0x116c33243658656 0x21e4442887b0f76 0x1f7c3cf86c503ba) (w 0x37c3f4808b07a6 0x22e07780e906ca 0xafc42e81df0011 0x3be15286410e62)) (q (w 0x15121b2c5251949 0x1cbc3e8438f88be 0xf6644287731122 0x1bba1f9c2891895) (w 0x1c4a21ec3490a4a 0x18f434c44438c52 0x15fc0bf86d288bf 0x26d426c44b78daa)))) (q (q (q (w 0x102e2a685e90816 0x1d5a04dc2fd0135 0x1b7a0f5c70b03d6 0x18cc1fb88e70622) (w 0xc462a0861f0c62 0x2de21fbc541163d 0x198c13e44d98c82 0xe8433f8a5884fb)) (q (w 0x8dc4aa85dd0522 0x1ec0758168846f 0x41605d81048523 0x22fa1d0c7230821) (w 0xe82023c5ab008e 0x62438343a18e0a 0x13e43c4418982b2 0xea2d1c4210076))) (q (q (w 0xe0c460403b8842 0x1e044a687968c53 0x43c01d88828c63 0x1c6c05e403b9192) (w 0x2a429c878a821f 0xa541dc818f1252 0x1b7c38587570d7a 0xdac33a87810ef6)) (q (w 0x199e1a18bae8ccb 0x1dd41d28b6d0cc9 0xe9c3bb878d0cce 0x19961bb83950f02) (w 0x178634885f90bc1 0x17e614e89510145 0x1602333c5e7174d 0x14fa0cec4ad033a)))))) (q (q (q (q (q (w 0x15ac3e346918d42 0x12429f87f50fce 0xf0c17080cb01de 0x2094152873103f2) (w 0x1b14427887f0d22 0x12041b487ab0656 0x121a024c7e917c6 0x111402488c50ba6)) (q (w 0x12636287e917c6 0x1141ab87f50f8d 0x17945cb824b030a 0x1eac362884f10fe) (w 0xa94554846b16aa 0x14fc3508ad3104a 0x19d4024864f11a6 0x1b341b640498f12))) (q (q (w 0xa5c30640ef8b66 0xdac0748363110a 0x7143b4830510f6 0x1eaa125c83b1222) (w 0x3943dd852508ca 0x1bcc59787f9110a 0x21ec06f808b104a 0x22e125883b060a)) (q (w 0xd8a125c4ef075a 0xac419443578c9e 0x219462f8a788653 0x22642ea8a9886d3) (w 0xdb422d87b486db 0x1f7c0ee888f1132 0xe6c1e986c50072 0xb3a1b6c1af060a)))) (q (q (q (w 0xf6a167c61f0c66 0x27b41e843d3860a 0x88a1e8c8b5046a 0xe2222c14118fa) (w 0x2264256829715fe 0x8840e2877106ae 0xc14222888f0562 0x116e3ef81d50f3e)) (q (w 0x22642ea8a99111d 0x5842b887a488d7 0x1af423587b50376 0x23941b687df03ba) (w 0xac4159844508b6 0x1f7c0ea879f075a 0x1f2a1b6c30507b6 0x111644387af083e))) (q (q (w 0x10ec28c815d099d 0x18e40aec1dd088a 0xf4c125879f0c4a 0x22222dc7df03aa) (w 0xf3c0b088b314be 0x7543598cb3193a 0x93c3f840898442 0x6ec04486bf0ce6)) (q (w 0xb3c3ea824b09a2 0x1f7c0ea879f060a 0x2261e982b30562 0x1e7c125839b02ba) (w 0x18941b180390c72 0xc143ef81d507a6 0xe4044845a8443 0xc141e9862506c6))))) (q (q (q (q (w 0x257439481888113 0x117c5508243128a 0x184425e85190d3a 0x7c5da878309fa) (w 0x236c079810b03b6 0x18e41258659028a 0xe431e82b3055e 0x1f544bd862506c6)) (q (w 0x9c412c8283059e 0x75459882470542 0xf4c15883050fbe 0x88404482e306da) (w 0x5840bb8134828b 0x5140f786bd0062 0x2240d782e3048e 0xb3c3ea82210d7e))) (q (q (w 0x2ce2044c7df060a 0xe6c1718b31048e 0xac43ef81d5060a 0x116a0a2c08907a6) (w 0x1b141e780390376 0x1f5411a83d104e6 0x1f7c0ea8305059e 0x51404483d30562)) (q (w 0xe40dd815c82ef 0x5dc1238357079e 0x7543cf83050496 0xf4c31c86250fbe) (w 0x57401c4177828a 0xbac3588c6d06ae 0x2240a281770732 0xf4c31286390562)))) (q (q (q (w 0x754182824b0f3e 0x1cbc3cc40898fbe 0x5162bd852515b2 0x22240f883fd13d1) (w 0x3fc60787f709b6 0x5160a287c9104e 0x5762a685550f91 0x209c44480ff0641)) (q (w 0x14940ce41778f92 0x5dc2a788ef0eba 0x151c35d85e70be2 0xc5c01c8361028a) (w 0xf5c0c781c5062a 0x23f41af81bd116a 0x92c27c8089060a 0x1dac51a8606828b))) (q (q (w 0x10fc29884e082ef 0x5dc31181898a4a 0xcac125863d02b2 0x13e418b803906c2) (w 0x2240de831504b2 0x1dc4292857c82ef 0x13fc0bb888f0f6a 0x13e418b803906c2)) (q (w 0xf1c02e81dd0506 0x151c182835314be 0xc540a282730d76 0x2241af81bd116a) (w 0x5162ea844480bb 0x11fc44486691959 0x1a6c309867f0c22 0xd841e0832b028a))))))) (q (q (q (q (q (q (w 0x92c41387c901fe 0x223c31e87ed062a 0xe427c805d0d8e 0x9520a2c089062e) (w 0x13742db83830c22 0x3fc3d48ba302fa 0x1e843cc84fd0a9e 0xc1431e81590312)) (q (w 0xc5c01c83610656 0x1b1c56981450796 0xc5412c824b09a2 0x5de044805d001e) (w 0x5dc3e7841f0f69 0xe41b0824b0d8e 0x514044805d062e 0x18f412c8188828b))) (q (q (w 0xc5c01c81bd062a 0x56412580890656 0x10fc29884cc82ef 0x1ac2da417d994a) (w 0x2ffc3ad83fd0f62 0xf841f689ef0852 0x18e3d482d100c6 0x18c0ee859d0f5d)) (q (w 0x1ea425385bf09fa 0x9640be851909fa 0x1f82031c1590656 0x18dc310874d007a) (w 0x5dc0be851900c6 0xd84195830502b2 0xf2427c83170072 0x92c0a2805d0796)))) (q (q (q (w 0x6f418a825906d6 0x1f9448e403d8112 0x1ed4292832b1132 0x22418b803906c2) (w 0x17201ec4ff007a 0x149c2ab40638d8e 0x329461d851f02ef 0x169c2f4860f0c2a)) (q (w 0x19840fc84050b52 0xcac125815911c6 0x222c0b583170072 0x223c44483610f5a) (w 0x18c4138089028a 0x221a031c4f9007a 0xa5c255817d8baa 0xb84151879a83ab))) (q (q (w 0x4d405680f3006e 0x1ac213422180e2 0x24414081f10442 0x10842f881d50ed6) (w 0xc141b5806311c6 0xf041e483170072 0xd840a2805d0796 0xc5412588270cc2)) (q (w 0x13e401e80890fda 0x3cc4fd8bb4807b 0x1a7433f82f50cda 0x17631e82af0f72) (w 0x129c202810f0e59 0x1ec43d4859d0816 0x1494290851b09fa 0xcac0ac8a9300ba))))) (q (q (q (q (w 0x7741af838b06c2 0x18f41258659083a 0xc541c883170072 0xabc1828089037a) (w 0xcac29d405d807a 0x17401e841d03ba 0x17604483170072 0x18e29284ff0f69)) (q (w 0x184417a80f30e75 0xcac34e803d0496 0xc5c01c805d00c6 0x232a031c08906c2) (w 0x1f9401c406b80ba 0x17404484ff062e 0xe4427f889f00c6 0xc1404481bd062a))) (q (q (w 0x1ac02e803d055e 0x13e402e84ff111e 0x121404f403981d2 0x89c14e8051016e) (w 0x10fa01ec071038a 0x1d6a028c3490a4a 0x13544fa405d864a 0x1c5c4a984990b2a)) (q (w 0xc3678573059a 0x196c35481e303ca 0xcd425d84bd054a 0x16bc1f5842a80c7) (w 0x32e438380650052 0xcd403188f5030a 0x184425e84bb02aa 0x119c354864102b2)))) (q (q (q (w 0x1caa031c2a50cb6 0xffc250861b0d02 0x10ac2178c3703a2 0x19442e802903f2) (w 0x1cac2508b7c80d7 0x130a044c6810d26 0x7442ea899f1822 0x1cec23c80890c36)) (q (w 0x1b54119866f09be 0x1c1c384875100d6 0x61449888b70e06 0x119c354864111ea) (w 0x2bf2035c2a50cb6 0x1d44106861b099a 0x1c0c3848ab1039a 0x7940f182a50006))) (q (q (w 0x176c28383e28113 0x2c943988ca5039e 0xcd434186290d4a 0xa9432d86a90c82) (w 0xa242128218813f 0x27c04482cd03e6 0x119c3208159080a 0x78c03182a50cb6)) (q (w 0x3fc3fb409f83ca 0x5160f28306821f 0x55608982fb0e91 0x272058c0b10435) (w 0x2dac023809d804e 0x1c405641bd8cb6 0x42413b87c500f6 0x1d244e882ef0222)))))) (q (q (q (q (q (w 0xabc135870b0dda 0xf6c17d871f0cda 0x1c7c3ae82fb055e 0x7360b682d70fa6) (w 0x1f0c03d80331695 0x454386824d0f0a 0x87c37e82ef0f7a 0x19b4157864b05fa)) (q (w 0xdac3a941cf874e 0x1f0c048826d015a 0x1ef43c282d500f6 0x239c177811b022a) (w 0x87e1d3866d055e 0x62c113808f0415 0x23e1d38569031a 0x2a413c86cd0d6d))) (q (q (w 0x1e2400285410622 0x1b445cf8081011e 0x19b415782f70922 0x23e3ca83a702da) (w 0x5ce2b5853702e5 0xfe403982c7183d 0x14dc5cf850502d2 0xcc057418d80f6)) (q (w 0x1b340af8b7f05a6 0x4f40ba818d01de 0x1ec002844b02e6 0x4543c487bd0f0a) (w 0x279c047811f0236 0xe9c0e78795043e 0x734494875917c2 0x15bc0cf81990342)))) (q (q (q (w 0xeb40b6818f055e 0x14e425c80f08067 0x1cc01a87870e76 0xeb40b6813d0356) (w 0x47c3c480f30ac2 0x45408d878501d6 0x10ac1f680f0806b 0x19e439d84050972)) (q (w 0x3cc29c84f50f0e 0x1e2408a811b0f0a 0xd63c78035023e 0x12ec3dc8ac502ed) (w 0x1e1c39d86af0c2a 0x1e2c3c8815909ea 0xd43ba83430cba 0x63c079811f0f12))) (q (q (w 0xefc237816b0f1e 0xbda01ac0330f16 0x15841d380350892 0x1e2c336818f055e) (w 0x177c31a40358066 0x77402f87570c12 0x1a2c14a82150432 0xeb40b68b5d0c3e)) (q (w 0x12d4059407383e2 0x1cc2ad855f173e 0x82c113827904ee 0xb5c17b894316c6) (w 0xbca039c66d055e 0x1994105879505fa 0xabc3de8073074a 0x2862039c7750cda))))) (q (q (q (q (w 0x1e5432982fd048e 0xe7c332826b00fe 0x1afa047c66d055e 0x5c49081670a2a) (w 0x12c425a83590bea 0x154027807f015e 0x2d425880168167 0xca40a1829f0c12)) (q (w 0x1c2c0598951046a 0xbdc02780550402 0x19b41578073011e 0x1563ba83ad02da) (w 0x12c400b85890625 0x1ce30480b51242 0x89c139851516b9 0x2a40b188bb1242))) (q (q (w 0x14e400980ab096a 0x1a2c00b40138dbe 0xa7c139849316ba 0x2bc03f80811242) (w 0x13433680730026 0xeb40b6805300b2 0x6543ac80550eea 0xd43bb81910bee)) (q (w 0x4e0c780330f16 0x9ac03f853d0b49 0x156c5ae40178452 0x12c425a8b9f0d16) (w 0xa7c05680af04e6 0x124a039c16d015a 0x914258855f0be6 0x145c27a870b173e)))) (q (q (q (w 0x30c062853902ca 0x1cc040807b0f0a 0x13d403b408f82da 0x13a44de40778f16) (w 0x5c3c5808f00ee 0x254404a8b9e80ef 0x15745ae808f8d16 0x2d7204ac9bd010a)) (q (w 0x30c343808f0d12 0x1dc13f80950f0a 0x15400987bd002e 0x1e2c1d6816d031e) (w 0x6443ba80330bee 0xd43bb81950eb2 0xd627c87c88027 0x4c38f80330322))) (q (q (w 0xd638f803480ab 0x2d4203bc4f90025 0xe7c4e882ef134a 0x38c03d801700e2) (w 0x1dc3d6876b0f4e 0x19b415781110212 0xbec38f83ad02da 0x4c02a8035032a)) (q (w 0x4d2019c18f0066 0x1ecc105804f11e2 0xbec02a803304ea 0x4e336818f0026) (w 0xed440c822504b5 0xd0c14a859d03c2 0x11bc3ba863d0baa 0xb5c3ca878d0f22)))))))) (q (q (q (q (q (q (w 0x4c0a083bf02d6 0xcac38785568067 0x24cc633802f0942 0xdac27a878701fa) (w 0x19642ea82950a72 0x1e4423787890c7a 0x15bc0ac87950f1a 0x187c0f54035803e)) (q (w 0x264c4c08259046a 0x206463385e71772 0xa541d685d504b6 0x2b7a02ac66d046e) (w 0xd401940778db2 0xefc08f811503b6 0x5ac08683a700b6 0x4c0a0818f055e))) (q (q (w 0x24845ae403581e6 0x5c30180730102 0x13402c805300ae 0x1b7c12d85e71872) (w 0x48c3c685f70eee 0x15bc009818f075a 0x1360078149006a 0x8d42c18585064d)) (q (w 0xb5401b877902c2 0x131c0ed87d90e16 0x13417d863b01c6 0x19b40c782af001e) (w 0x22cc16540378026 0xb9c1d2839f0e16 0x14f435e82ca809b 0x30415784c70e16)))) (q (q (q (w 0x157c35f40578032 0x59430f8c650bde 0x30142d840738efa 0x50435f84430c06) (w 0x30e43bb408f8032 0x156c2af801b0d0e 0x9ac38585f1011e 0x13402b82e900e6)) (q (w 0x6406081090186 0x19b40c782af006e 0x1dda00dc0350026 0x1363ba80378322) (w 0x6e01a801b09f2 0x1de401885871919 0xabc26387f30e16 0x1a3435f403180f6))) (q (q (w 0x58400885710bde 0x812008c07b0522 0x1afc3458603082e 0xba4008870b0be2) (w 0x21433280170062 0x1e142fb87bd0eb2 0xeb40ca816d0f2a 0x4c0a0866d031e)) (q (w 0x48408c855d0ade 0x6c089804d006e 0x6c0898777006a 0x24a43c54011806a) (w 0x6e089811f002f 0x140b9805508dd 0x18fc0d0875900f6 0x1e243c287bd0e22))))) (q (q (q (q (w 0x5b43ca878d0f22 0x5ac1d3805b022a 0xeb415782d7002e 0x6c009859f0282) (w 0x1d9200dc1490022 0x6c17d800f098e 0x1e6200dc013055e 0x1eb2018c19f0332)) (q (w 0xc601887110322 0x6c00882d70e3e 0xde5f0878a806b 0x46008801b006a) (w 0x6e0268033006d 0x14e41b584f501f9 0x199417b82030e16 0x15bc0b687950bee))) (q (q (w 0x19b40c783ad055e 0x52400980110282 0x15045cf40338036 0x6843ac86d10b66) (w 0x12440a4878b0f7a 0x2e4c0eb8017031e 0x5c1d3805b0746 0x44157801b0066)) (q (w 0x1d94018401b8026 0x1efc38f82af05ae 0x4400d82fb001e 0x213463240318026) (w 0x22cc2978585028e 0x38c3ec876f0572 0x3c3df82fb0e3e 0x1f12019c7150452)))) (q (q (q (w 0x39406a801d0322 0x741b582b8803b 0xbec31d80310066 0x4c008801b0e3e) (w 0x2a02008c18f055e 0x1441240138d0a 0x760db894e8037 0x74a018c0390a1d)) (q (w 0x6e45a440338b92 0x13632288b6806b 0x1a02ac6690739 0x192413e40078c9e) (w 0x16e32d895280af 0x11a039c5c51771 0x2c01e40478cb6 0xf619e84c08017))) (q (q (w 0x16aa042c3dd0261 0x69c24a408f8cb6 0x2a603d8440812b 0x175a055c1a90719) (w 0x6406c40ad8b8a 0x2ce32e840a8033 0x5ca05ac14104cd 0x19a412940c181da)) (q (w 0x3160d385b28187 0x4fa001c1e30005 0x56400440d5834e 0x93419182ce8013) (w 0x299a06cc6330c3e 0x16b43dc40e58a36 0x12a421640ef817e 0xabc17d83da81e3)))))) (q (q (q (q (q (w 0x185c34b859881fb 0x44e32282c3057a 0xafc30586190b81 0x11d43878074822b) (w 0xdac16940758b02 0xea42f880b48233 0x19c14b8bd48237 0x48e19e8b768243)) (q (w 0x4c635d87410d71 0x1cea09ec2a30231 0x1e5a09fc405139e 0x19420a4147800a) (w 0x57e37d80f70002 0x5862968535173d 0x2a9a083c10b020d 0x29fc2f38617159a))) (q (q (w 0x42e0fc865f0b52 0xb720b3c0f5191d 0x223c32c81f3027a 0x7cc10a413d89fe) (w 0xdf409e81dd050a 0x5b614283b4827b 0x4f607e813d104d 0x4438883811899)) (q (w 0xdf40b6417385ae 0x4f41958173104e 0x24fc443413d81d2 0xcf414283b504c2) (w 0x120c448883d027a 0x4f627f888f09a2 0x13fc44789ff110d 0xe24132893e82db)))) (q (q (q (w 0x1f400541738512 0x22440b988868017 0x223c26884830072 0xbc203ec13d09fe) (w 0xa447a413d856e 0x1bfc1c341758056 0x175428186a502ef 0x1f44458887031b)) (q (w 0x13442418891075a 0x3fc27f888f0072 0xc740a58aa48323 0xd2402280030d06) (w 0x1aa022c2a50c7a 0x238c022809d00c6 0x120c448888b10a6 0x223c354807d09a2))) (q (q (w 0x11607c82a509fe 0x23d45bb83350005 0x3e40c880450297 0x120c448807d1116) (w 0x13fc447803909a2 0xa461b8886808b 0x224432c888b0cee 0x13fc44784d10906)) (q (w 0x1ac4fe402998aa 0x137c23c8c55009a 0xa4065866f097a 0x1f432c888b10a6) (w 0x120c44884670d52 0xa9426884ff111e 0x12f41d580888053 0x52c10683350cde))))) (q (q (q (w 0x16c01488f516ee 0x214c1528467008a 0x1f431e86591116 0x120c448859f0072) (w 0xa627f888f09a2 0xaea022c99d110d 0x17f405881d1099a 0x71c32682830712)) (q (w 0xe431e832b0692 0x1c3c309825480d7 0x1bec03540898582 0x1c24381807300d7) (w 0x222c4298089068e 0x22631e8039104e 0x1372058c3351711 0xa42cf807d0112))) (q (w 0x18f401c86590162 0x13fc44784831122 0x1cc60b408989a2 0x12ec23382c50323) (w 0x214c04486190c22 0x2c42cf807d1116 0x120c448863d0072 0x22626884ff111e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,262469584605147276133123006482),(2,16979533911),(3,17181941979),(4,2150148362716445149295238034014212),(5,7121222422059109458053),(6,37222846507322080862869729226383229061),(7,163),(8,100609676443681),(9,1153060609204003004),(10,69823804902882792161992756),(11,1008893188150665249),(12,67101286662874168533590068),(13,1139528365683712054),(14,1013430876397641887),(18,4630904837),(20,69823731093368703883599927),(22,19608263125813677294180403933310713928),(23,292185889532235221637280219140),(24,12953026612),(25,105561505751093),(26,6789108968389319204997),(27,1008892088639037473),(28,12953264180),(29,9335169481426064302200),(30,73751264200036359472685117),(31,6789117975588439728263),(32,47832446869511),(34,1008859096646303764),(35,544969643463712775),(36,9335016377728283361333),(37,423386197420032007),(38,68723436593188),(40,563009333559205917),(42,1153060608331669711),(43,1139547609822363810),(45,544965795038674966),(46,47153420064164611965050908),(49,2535600813985710192115335528095772),(52,35737148063773),(53,167861402105098112780793722288467029729652681566383404109921697838),(54,15089733919009360986118),(55,56630687752199),(57,4095636594410358423596),(58,2535588431865529432613399273373728),(59,69823657428013243786584212),(60,1207024624592855044),(62,1008890435613679663),(66,32039854985043498058162180),(67,41210530509533317509903960959219826808),(68,4685791273917451650780780875137044),(69,963854438668697652),(70,544994935452770372),(71,544969643463712806),(74,8117414156583860052102),(75,609136323133382041685091147919),(77,1139547607204642868),(78,166648580919173126),(79,170161290184056321714924721809756101320732),(81,75566940379735850207543344),(82,9297848144166682435708),(84,66800272769640569601327237),(85,549703714644382320567417708686),(86,274853519207739438184538759212),(89,56631359103055),(90,8781690633759871205566),(94,11953940563712092479558),(96,8227964015537009295493),(97,619039843300095640392799936662),(98,544746211536181795868957089844),(99,968361341596360756),(104,436899197472735261),(105,8191345248066774179987),(106,32071479521656860587651390155357560972),(107,10268876934),(108,9261094283002015547444),(109,10537312390),(110,35667591616024725936332853),(111,14362280022),(112,64878099054639),(114,563003285842427935),(115,963839045505916981),(116,10268876852),(117,86321663090740),(119,37782510905139217192501252),(120,436889300727111688),(123,119990241451739539671605252),(126,103366375186484),(129,166648580784930822),(130,10256777031044682653702),(131,87421443301508),(133,9224371954176464830519),(135,423386197419933727),(137,4612140933120600080404),(138,2393611565848598339300922497605668),(140,846774597487591476),(141,8523404690429020856479),(142,74357461301979076927676551),(144,55530236583953),(145,562985691240636436),(147,436884902009823263),(148,123315045764147695556632642),(152,77380329293874104745951394),(153,4353918041838095843407),(155,544996581498593327),(158,869295343665332371),(159,4353895519990728409110),(160,2040039),(162,563009333827739701),(163,83571206201431),(165,2535600813985710066003550241194002),(166,9445800431014116835488),(168,14905446628855638130717),(170,7932924204995788873780),(171,68726725247027),(172,67),(174,1008893184325640271),(175,8052408797330061287964139684536351),(176,123709890871448),(179,144290691023950803611259265665017258754052),(182,8264830456244919336998),(185,68726255165487),(186,544973491754409989),(187,32038895686787773401235486),(188,552174456161016907438387986568),(189,436896996973273119),(190,123153691811936),(191,563003284902903825),(192,43984559145005),(193,391851654649405462),(194,531454995955310628),(196,309520072249174092725992407069),(198,309517050082095424301565329438),(200,2535603292888656691718870637330476),(205,563009333828001883),(206,53332488200209),(216,16644841592),(217,9445732883066818846870),(222,36572293687334791566032917),(229,166077403523367881697326399971855178416178),(232,224307217989731),(234,1008875042450776081),(236,563017031415865413),(237,9798992004),(244,67625804152854),(246,7181353014),(247,11544076420),(250,436896997912944672),(253,2150158270771006118245676462899229),(254,3911164655021236592669),(255,85772175212572),(258,14631420108),(260,127558852731087),(267,29140078346248),(273,136904768495668),(274,33551602487808252008824862),(277,360322608497287190),(278,522476937584328757),(279,53330676531217),(280,436884902144081951),(281,14647106643980540108804),(282,102266259734690),(284,1008890439170834528),(286,59927746158624),(287,123709756547255),(288,12027736546106405347376),(294,9002839868169843277876),(296,7181443145),(299,26390829277189),(301,68726859538497),(302,157908632347869603129126486432674708979732),(303,824242854582845526),(305,292187097019033137788999819302),(311,9261301457382376915087),(317,59380540940341),(325,563005484933021749),(326,14352044306644888641580),(343,12282388532),(348,9002839870917078843444),(350,32988905898004),(354,262470492037476332793191841836),(356,8389263405),(358,544979539068362799),(359,1130506872912248884),(361,9002857882567748780084),(365,34088551759894),(370,436896997510225951),(374,855785096552431766),(376,869295345343078550),(380,106115287662644),(381,101717107744820),(385,136901613240372),(388,436899746759041055),(389,75566940456348175727583382),(390,1116994424628510773),(396,35667591764654508822978615),(397,17614299425299583302691257629165535298),(399,68723839246381),(402,436900845800644625),(407,77378373754327766762922036),(415,4464382312055480492051),(418,1153048513301143742),(421,68725651120157),(422,262462633392378466706752110620),(423,307041168638452088749129302044),(424,74357719596932352993378470),(426,869298643609600157),(429,7121271975399778410649),(430,1139514621251829917),(432,106115556941876),(434,4612235524108890636317),(435,17614096554156082120668581585479909408),(436,41210571034729980558834971243837423736),(437,2007092),(439,139100905775156),(440,4415717709768479918696689293790678336957104132),(441,5111711971772292256281481385705525),(442,47833655205895),(455,9298167940976811319452),(457,9335151506613530534050),(459,56631627538511),(464,17614339972784909714679224528248799298),(469,6375989296),(475,68177841971287),(481,56629010030645),(482,37782953658532082238308398),(492,9298167937124493557884),(495,1139528366354800704),(498,7895895594564756512854),(499,53330676514833),(500,8080520668986331078804),(505,6912868399),(506,1459221259950268420),(507,7564011834922329342097),(509,7933032301282316247190),(518,522476937180946437),(519,12027736546106405347334),(520,98531217821736868141146180),(521,1040445326866243729),(525,35667222667628603498479620),(526,100616321048628),(527,563003285573984285),(529,4353859491194313760790),(536,1139494275454263349),(538,1035911483017994295),(539,15053020595190753755202),(540,118209782145156),(541,68726255484964),(542,563003283292266516),(543,68726725247036),(545,130857119236286),(547,56629211357220),(549,14698143901),(552,51132458672198),(559,563017031751663708),(560,1139544861982818492),(561,20771662155538044358540889757403488302),(562,106115154288692),(563,68723033915437),(564,53331481591837),(567,16912449588),(569,7248404551),(571,2535563674273484960087653168398380),(573,1010196854899879905402200621122),(574,7248551953),(575,463918594066366486),(576,1139537163924217958),(577,1139533865389334624),(580,139102583201892),(581,68723839320117),(583,37480722248663321169739820),(584,8080529676185585819798),(587,15089999660526313381934),(590,436900846203306001),(591,436891499951816733),(594,454903698095996945),(597,59378527240209),(603,170158797699022539169002473085546618994692),(610,436900845800923167),(611,1040432681274720431),(612,9076870068535266394247),(614,4612240021110173220910),(620,4464404828953904390164),(621,51682885550102),(624,2535588435492380615383186516852765),(625,8117414157133615865989),(632,3800466176181677580310),(633,1787970838340345860),(640,2150158270771006118245676999958572),(644,4612230989719984816164),(645,16913473660),(646,4612109407376003186714),(661,16711680064),(664,53332488675407),(665,14832746653),(671,16980353230),(690,689131017068421254),(711,2393586795864289474980583875788822),(712,990910128676118580),(713,83571272851509),(715,1293590241111605697808843381229015308433834030),(717,522473088689446917),(718,68726255222820),(720,436899747497435209),(721,139103322161225),(731,531478088451285014),(732,68726255484996),(733,14942173484365392265222),(736,531472590288748551),(741,1044962120432017583),(742,563013732343971899),(743,9335178504568707457172),(744,20605184028558946394381239652723081222),(748,8191322758108935544991),(752,170158797698995302372518127502883069100063),(753,1153048513301045438),(757,77378373727300121684746292),(758,1648378493358686254),(764,334869920529697867205369374617010669486128),(770,8781650082668976988326),(782,56629546958903),(787,563003285842878544),(788,391845606865674271),(789,563000534983155748),(792,1135012669414613024),(803,609138438938087785241227165704),(806,7121289989798958989465),(808,1116961435118215221),(810,309520677044147809166129545220),(818,860288144343277689),(819,131398149677104),(823,51682885427219),(824,55529028624404),(825,12953575596),(829,262473514794756239832709087236),(830,1126036810940031135),(848,139102114029751),(849,8117414155484079988869),(850,68726724976693),(851,1955584570788780490756),(852,47832447205383),(853,11954053169645963780166),(854,35561068079107432087209217391078809742),(855,463922444504735766),(861,140753462083774),(864,968380033428332691),(869,2393564522313901250874321855062047),(872,7637807818416556523665),(873,119687567288493311217205314),(874,1787965337157812228),(875,8191196629828961018006),(876,138003474841748),(877,1823994134176776196),(878,1842008532686258180),(879,10537312308),(880,74355837817346209910931618),(881,3350793),(882,3350797),(884,391848905400533023),(885,3318037),(888,3252503),(890,3350811),(895,1769972931565568044),(896,7084401000295847854108),(897,1783483730447679532),(898,14499618272979467206722),(899,1819512527466643500),(900,1842030525603495980),(901,851275997957562420),(903,563013731471810620),(908,3219781),(909,3252549),(910,3318085),(911,100615985504308),(912,3187015),(914,3252551),(915,3318087),(917,14942340130748496445506),(918,14610298737421724516418),(919,53332152672273),(920,544968543952085012),(921,3187055),(922,1139514621251829812),(923,8080529675635695755414),(926,3318111),(927,42539210825781108549072223270691061780),(929,1134975279375450120),(930,77380587359119061139341364),(931,138548733771848),(938,9002880406064718970932),(943,66498668612138852926332980),(944,968380035038961716),(946,6789203555527171481652),(969,14905446623357811671084),(974,896305396288897076),(979,1008886589873487968),(988,68725651431484),(989,55616048501535240717303860),(998,9335043380636766380084),(1003,495452589698629654),(1005,59380406329364),(1006,139100570230836),(1009,16712016102),(1011,1153043557310316599),(1013,68723839180832),(1018,531454995955179527),(1024,544991083940454420),(1029,55529364168754),(1036,563013732344012859),(1040,262470492037476332793661702193),(1041,100065826373686),(1047,869295344537772182),(1058,876609),(1064,55529901097013),(1066,2353021977261412141442458263388166),(1069,1117012568181407864),(1070,2550308869),(1072,68726255222837),(1074,1116972980930379896),(1076,3221397509),(1094,35737685041172),(1102,855784546461073558),(1108,217710416314417),(1110,4353895523839958917158),(1111,4353868498393568501830),(1118,51682885394454),(1120,391847256133115935),(1121,139104932954332),(1125,10268639304),(1127,983112),(1129,1139544860908855484),(1131,262472003637517751443241058334),(1132,869283249036984350),(1137,10268442696),(1138,141295566651456),(1139,828762948696793238),(1140,105563384512576),(1143,869283249036443676),(1146,544965795038658580),(1151,855785096552530070),(1152,68727664844860),(1153,56631627276341),(1156,14610298723676822274079),(1157,10201571437),(1158,1098999268512260244),(1159,139104932921528),(1162,2150158273491089243907087965470759),(1163,16980385980),(1167,4362567712),(1171,10200981541),(1176,522450545815232548),(1177,7248412737),(1178,684615869347209281),(1179,11990861078954968186946),(1183,55528894365734),(1187,121502545027104),(1189,562985691106377760),(1192,138000387637410),(1196,77379443679000888247312541),(1198,109959552278600),(1200,53331213467656),(1201,53331213467716),(1202,4353927053983474966566),(1208,55529699713062),(1214,391848905400434719),(1216,1126030763625996447),(1217,55528894283784),(1221,8191210140627843006487),(1223,100615985537171),(1226,4543769842966944693432111093366920),(1228,57429880105957135337283726),(1229,4353724365611360108575),(1232,68727664451629),(1235,7084252354570109820981),(1239,262463237855265752723526688774),(1245,77378373745326614956474513),(1247,66497856833787026402869393),(1252,1126035161873916063),(1259,4899504145),(1276,1153058960070008895),(1284,66497856797758229383905413),(1291,138548129792049),(1293,109960827043889),(1294,9664495665),(1295,4949452681642902331492958944698438),(1298,292763116058705949),(1301,828762948696793241),(1305,19275854704914700384683229046326542372),(1308,122407650373614628820762655),(1310,16912425077),(1317,563009333827960868),(1318,53331213451272),(1327,869296994543485073),(1328,15053020599039849799746),(1332,436899193781739549),(1333,139103120662711),(1335,47832917008403),(1341,3431418694817707868166),(1342,725166955476254736),(1343,56631426072631),(1350,53332488593440),(1353,138546250604604),(1354,2535588435189964629980699823538204),(1355,7121289990349184696480),(1357,32038895686789422668677150),(1361,563013731270230075),(1362,563013731270221853),(1363,1126030763626258622),(1364,1139544861982597308),(1366,522476937181044741),(1367,1126036812013772990),(1368,47832447107091),(1374,1648378493358686247),(1375,2656412220204165152772),(1376,522476937315917860),(1377,544994935452770340),(1384,522473088353935396),(1385,136353804632183),(1386,1098999269787467924),(1389,562985691508899871),(1391,1126026915335233695),(1393,1098999269787074629),(1396,1153058958460068023),(1403,47833655312391),(1406,13503503106795475697710),(1407,68726255386672),(1408,53332622778400),(1409,122602056654880),(1410,563003286044024861),(1413,9076798001593969074199),(1416,55529364185141),(1418,5369094183),(1423,66498484090639526938181777),(1427,436892599463739424),(1428,436893149621911583),(1431,1139516820879048857),(1432,477902286077402023408285507729),(1435,59380137852945),(1440,53331213451281),(1442,436896997979987999),(1443,55616491349509745386070149),(1447,4989943235330579381096770515427401),(1450,16980123805),(1451,68726389776452),(1452,436884901674221599),(1453,16643981398),(1454,9224444015624163000482),(1458,563003284903239712),(1460,983126),(1461,544969643463712790),(1462,68726255263797),(1464,1153052361591603359),(1465,1139548160517439645),(1469,1116998273120780341),(1470,1648376844091261006),(1472,7382630465),(1475,15905456176),(1481,824256599485046934),(1482,9150292209824074612856),(1489,4464535452035601326102),(1490,106113677393950),(1491,60479649685552),(1492,16040902799),(1497,626473226744576334541319700512),(1499,9335178535350804422673),(1501,9261373532570748764310),(1502,74357719556396108056346774),(1504,14905446628855973863456),(1508,436896997912944708),(1510,139101174169628),(1514,55528894365704),(1515,14905446628856175190060),(1516,626464157218677831915835392145),(1518,53332622934089),(1522,53330676457501),(1525,68726389776437),(1526,544987237797478422),(1528,563003286044237904),(1529,262474119257666047147497807878),(1530,463926292795433015),(1531,144295676237479092629783422816950273032236),(1534,56628540211208),(1535,463918595744276548),(1537,1153058959534121150),(1542,4362584124),(1544,563013732344258651),(1546,68723839320109),(1552,563009333223759925),(1558,75566350228087963141791897),(1561,5132068673496107718045617410441361),(1563,68726255288356),(1566,83571205734452),(1568,68726255484988),(1572,906207776164213587197641023541),(1575,35737819275296),(1583,9150301217023463555192),(1584,1117015316825890936),(1587,7248404528),(1591,60479649480721),(1593,563017031751606364),(1594,59380137992209),(1599,53331213467665),(1601,8818399452329718177942),(1603,131407076245671),(1605,653661659850430338636724617220),(1610,53331213467655),(1615,40135395950599),(1616,74959046177398833338679416),(1617,463922444504735799),(1618,563017031751532604),(1626,12684107808),(1628,126112335646474244),(1630,531481384569970710),(1632,423386198426705951)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743024 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11430c84231179 0x223c32c80390112 0x11e426e404589fe 0x13c2b2408989be) (w 0x20bc09a82b70ed6 0x236408688e7052e 0xbfc2aa815d0756 0x11ca027c029104e)) (q (w 0x224402784db02fa 0x13fc44784d10906 0x10da022c0450192 0xf142ed804d00da) (w 0x1a940c88462809f 0x12ec2338407009e 0x22f426d8611097a 0x1cc2fd406d89ba))) (q (q (w 0x245410b40b18592 0x2c42508425058a 0x1c3a0aec6a51822 0x1c24381807300d6) (w 0x209c4458853078a 0x72a035c5dd0c7a 0x1ac19a82a70e1e 0x57426685d50bb6)) (q (w 0x1f4445885309a6 0x238c31e80290b3e 0x134424188910072 0x1ae27f888f0cb2) (w 0x457b871b07e9 0x17542ed804f0e5a 0x117c22884628003 0x7a425e84bb0002)))) (q (q (q (w 0x238c036806b09be 0x19644458853008a 0x167c01c807d0c7a 0x223c26884831122) (w 0x8e45a3400189fe 0xadc10381c50f4e 0x754178882f0ed6 0xbfc00088e301e6)) (q (w 0x120c4488029104e 0x626884ff111e 0x1afc2a388ad11c5 0x18cc0f8816d0bce) (w 0x19b41ca82f1105e 0x223c00088890cb2 0x240c443402989fe 0xe40798029104e))) (q (q (w 0x238a014c0011112 0x44448659027e 0x11601484ff111e 0x1f5c2a385e70c09) (w 0x13f4436840509b6 0xbfc1ca804503e2 0x19640148cbd104e 0x222401c84ff111e)) (q (w 0x42409e40018002 0x11633686e08053 0xbec157803d123d 0x78423b403d8022) (w 0x24042ce8681181a 0x175440c888b10a6 0x16ec561404f8c7a 0x319c039806f011a))))) (q (q (q (q (w 0xecc3838a6f0bfa 0x175440c8341075e 0x13c443406b8c7a 0x120c4488001107a) (w 0x13e27f888f09a2 0xa5412d89f90771 0x1b608c862d0c66 0x30441f88233005d)) (q (w 0x115427e852910da 0x1b40ee8c371496 0x1ac07487030e72 0xcf41a18341092e) (w 0x222c429804f0656 0x196440c86cd00fa 0x441e88870baa 0x134424188910c7a))) (q (q (w 0x3f2017c4ff111e 0xbc413804f0656 0x441e888716da 0x223c26884831122) (w 0x217447a400189fe 0xf0c233800903c6 0x3d407d82a503f2 0x13e2a7810e805f)) (q (w 0xe4a035c6411261 0x259202ac64f00aa 0x7242f5406d83f2 0x2360e4832e80fb) (w 0x4262f183450409 0x21e2087c25110e1 0x47c0d9413d8002 0x60209fc569074e)))) (q (q (q (w 0x1b2c2c0415d8476 0x1244102416d8cb6 0xcc453417d87f6 0x5b60b685788303) (w 0x2934011802111e9 0x126c594417582ea 0x65614c8c6e8323 0x6b439b86d10409)) (q (w 0x3460cf80d08357 0x6b632b865b1055 0x1cb4199833f0da9 0x6442348a69058a) (w 0x175402841b38326 0x71e09e878a836f 0x141c2a885211041 0x2c042c083bb06f6))) (q (q (w 0x7360cc84a70462 0x33c0de828d0dcd 0x8f405641bd804e 0x6542bf83ab06f2) (w 0xa64256822f18ea 0xd042f041cf8342 0x49c6278adb16ca 0x320c5ae41278332)) (q (w 0x1ae20e9c227074a 0xddc07983fd1776 0x19ac1e18cbd0fce 0x75e2048c9483ab) (w 0x22024c0491075 0x32f41e181d702ea 0x30c44e40098cb6 0x6e458f40c38c4a)))))) (q (q (q (q (q (w 0x184201842c83d7 0x57454d40618932 0xa241c282628403 0xa9432d81f3026e) (w 0x2dac0b380dc826f 0x1fd44cd837f03e6 0xb6a0b3c65b054a 0x80e2bc830902de)) (q (w 0xb7c15583c502ad 0x152c2a8816f162a 0x196c2bc82030612 0x3ac50482d282df) (w 0x80e1418a9681d7 0x12aa098c6730261 0x6aa105c2971216 0x179c5c0421581e6))) (q (q (w 0x87e2908a8c842f 0x19fc0e880bf0c35 0x1bac35c8709019e 0xde41be8869033e) (w 0x75448f8bd706ee 0xa9418f848b0246 0xa54335833d16da 0x2e426481da817f)) (q (w 0x32f205cc5e70b1a 0x252a017c65b005e 0x1932067c2950332 0xad40e98a5f06aa) (w 0x71417f82f10c66 0x1754239846283a7 0x189c48a422182e6 0x11ca113c4a7162a)))) (q (q (q (w 0x1ac207816d0d2e 0xc031872514c2 0x19bc26e87030e12 0x107c2db8cbd1982) (w 0x3fc2a781370c52 0xa9432c84670d52 0x1aa465c814a8453 0x78c55f4231854a)) (q (w 0x24cc22b86d2846f 0x1b542538ca317fe 0x2ff45588023157e 0xa540fc806f088e) (w 0x68425684b68473 0x2ff411c8ab10046 0xa540fc806f088e 0xb8415581768047))) (q (q (w 0x9bc616406f85b6 0x1aa11cc10d0316 0x16c1ea820d0656 0xa0c46080ff06ee) (w 0x1cc1e285fc8477 0x7cc0fc84790aa6 0x30540c18ba30556 0xdfc07f86e912fa)) (q (w 0x95c10c423d852a 0x1dfa122c2d90466 0xb82123c81f0072 0x2ef205dc2ad0176) (w 0xb6c2f383fd01e6 0x19ac0fc806d0c3a 0x20cc1ca884880db 0x94615284668497))))) (q (q (q (q (w 0x90e65282430d31 0x2a8a129c0390f19 0x94c41f4255866a 0x95e08681aa84a7) (w 0x127208ac1e50229 0x9142db872b0a9a 0xcc41be8bd70e06 0xa4c1f3822f02fe)) (q (w 0x5fe0d0865b0fd6 0x1aea122c33d01b9 0x9861bb83b10cce 0xd0c582852500e9) (w 0x1e74571896280eb 0x98e007836b07fa 0x136419580950ee9 0x2f02132c2a50e62))) (q (q (w 0x2c9c208833b0e4e 0x2f641f68775006e 0x134413280c915aa 0x1e2c25387910c9e) (w 0x67c03a4265801e 0x3c362805480eb 0xddc0f8835080ab 0x139c0798b6b00b6)) (q (w 0x12fc33585ef082e 0x73409f877684cf 0x19d4347833d0d9a 0x56426882d703da) (w 0x1e3209fc78b0f02 0x1dda0e6c7971882 0x1e1c3c8877f024e 0x1d2093c1590f16)))) (q (q (q (w 0xd241b2426b8c82 0x32f4585810a84df 0x1a143bf878f0cd6 0x6b427784bf0f2e) (w 0x1dfc05f87808217 0x6b432080bf8066 0x209c0ea888884e3 0x13bc33a86cd04e2)) (q (w 0x756085868f035a 0x9c64158beb1051 0x2ec166820110a9 0x7e41e181d7094e) (w 0x1e3c3c3802f0012 0x9c43208251021e 0xeb40d6815909a2 0x13bc08581d50f16))) (q (q (w 0x8444b0400989d6 0x46c08e8264805f 0x59c5db87770eb2 0x190425f866b0f02) (w 0x1a14087859f02b2 0x5d4133853f0c9e 0x1e1c00484eb09de 0x13ac277877f0f2e)) (q (w 0x42c02a87968217 0x13bc3c5800909de 0x42e277877e80ab 0x190433a86cd017d) (w 0x42c32d80550d1e 0x138c05c40bf89de 0xcac2cc8cb90bf6 0x79440085d5037e))))))) (q (q (q (q (q (q (w 0x16fc3c6877510c2 0x1fd40b681b30a32 0x944152810f0cea 0x1d6425382cd02ea) (w 0x2e6320865b0416 0xd5407683f900ed 0x112c04a81db040a 0x19ac25f811d0d82)) (q (w 0x18436d4077801e 0x2a9427080cb0e0e 0xd24292843d00a2 0x1dd4299807680c3) (w 0x82c3ac80b90eee 0xb3403082670cd6 0x43c1288175094e 0x2fc3c3864109d6))) (q (q (w 0x13bc085805502b2 0x13bc3c5800909d6 0xddc00b83b88013 0x2e042f38aa71302) (w 0x1e0434284a7052a 0x2427787970f0e 0x5c5358796802f 0x13ac3c5800909de)) (q (w 0x4fc3c3401789de 0x15600484ef002e 0x1e3c03bcbeb0f19 0x242c5be409589de) (w 0x3940c887050e96 0x2e62cf84a7043e 0x36c56a86d90185 0x105c4b1853307da)))) (q (q (q (w 0x19ac27383fd0832 0x14cc27140bf897e 0x16fc2e5820906aa 0x1d6405f843909ca) (w 0x63c0c981970eea 0x7b433a87770172 0x1e1c0ac84d105ae 0x3c1ca809509de)) (q (w 0x84c1d588d68173 0x18ac2bc85db0d02 0xd2429280510d3a 0x2fc1fe877512c2) (w 0x2e40b5811f0bb2 0x12fc3c384a7012a 0x134416b81ed0c82 0x1541ca84ef02b2))) (q (q (w 0x262758009002e 0x2400bc4ef0f15 0x1f7401b8bb28013 0xc3c61e84a7052a) (w 0xdac237868509de 0x1e1a01bc6750012 0xde01b805589de 0x129c14a80111765)) (q (w 0xdac2378c3d0d0a 0xdc277878709de 0x13ac00480310012 0x1ad41d480d8806f) (w 0x1dd42f386df0d76 0x129c09380751702 0x19ac277830f0f02 0x1b340ac863d0012))))) (q (q (q (q (w 0x3c33a80370d1e 0xe0c036405580aa 0x2c9c33982c511ae 0x16440b483ed00fe) (w 0x1dd41b086df037e 0x160428385190a4a 0x1e44268821f1602 0xe432d820b0eb2)) (q (w 0x25625383f30592 0x100403683830589 0xfb403f89630ce6 0x146c290859102d2) (w 0xb2432d816f0a32 0xd840c784a707e6 0x3cc0be40b98dbe 0x2e43bb806f0736))) (q (q (w 0xeb41b086df07ee 0x196c10587590f22 0xfcc0fc82c90072 0x1be04a818f094e) (w 0x5dc3bb839b00d9 0x1dd42928aa50326 0x18f41f9809500de 0x196c01c8791075a)) (q (w 0xe82036c4a70592 0x1dd42c883ed164e 0x160428385190a4a 0x1e44268821f1602) (w 0x14643af406f894e 0x129c0ac84bf02de 0x176c1fa4095831e 0x7c5be84110baa)))) (q (q (q (w 0x1c64390873308e2 0x1be437b820503b6 0x68c063844b023a 0x1b7c1fb80950eee) (w 0x12fc268814906c2 0x19ac1058759094e 0x1b4037818f0f1e 0x56401c83ad048e)) (q (w 0x2dc14185f8812b 0x15141c7805f08da 0xff4048851112c2 0x19ac273818b030e) (w 0x2de007839b094e 0x7c32a822b02ed 0x7e079811703b6 0x7c27380b704c5))) (q (q (w 0x2a940c98777023a 0x63c04a87750a4a 0xb24036878f00de 0x196c253820b0eb2) (w 0x12fc33582470f22 0x56401b863d0d1e 0x2402a8039075a 0x2402a80390f0e)) (q (w 0x129c10b86ba803f 0x19943c086750d9a 0x1a3c275801f09de 0x64c2c04055806e) (w 0x1ddc253852500db 0x15423287610eea 0xdc275801f09de 0x13ac27787870012)))))) (q (q (q (q (q (w 0x164c3c04009802e 0x262748008803f 0x7aa01bc1931799 0x13143c0405581c6) (w 0x22037c78b0eee 0x13bc03740959606 0x242b4855d0a8e 0x1e5c01b877680df)) (q (w 0x242b4809509de 0x14945ee403780de 0xcac06483f6816f 0x1e340f288610226) (w 0x129c19285790eb2 0x2dc27787770eea 0x151c01b8095031e 0x159c2b182050ad2))) (q (q (w 0xd841fb40378012 0x64c3ac87750dbe 0x1ddc580820b031e 0x1bc2b485470062) (w 0x158c102803709de 0x157400b80090ace 0x13ac3c340098012 0xc619e89a6802f)) (q (w 0x2600484ef002d 0x5e25884b50409 0x1ada01bc6511155 0x23fc1768633190e) (w 0x256276879480df 0x25205bc8611131 0xd1c381409589de 0x3c11a40b9866a)))) (q (q (q (w 0x30e0078950817f 0x1c2a063c00f06b9 0x3c1aa40d9801e 0x396007873481b7) (w 0x26ea076c00f0e89 0x3c52f410b801e 0x44e0078764821f 0x256208bc00f1661)) (q (w 0x3c5ec411d801e 0x26e007809a823f 0x2aa06ac00f01a9 0x3c06240ab801e) (w 0x15e0078056818b 0x1f2093c00f02a9 0x3c022407d801e 0x4c60078130808b))) (q (q (w 0x2192007c00f03a5 0x1b5201ac03f006a 0x2fa01fc0fb01ea 0xac04240f58be2) (w 0x4fe588889881f7 0x1a8400381af0ad9 0x20c44728b2f14d6 0x211c2b78795027e)) (q (w 0x11fa003c0951156 0x18bc04b413f854a 0x24da04bc66915be 0x18042ff86ab0bd2) (w 0xf044df867282ab 0x20c04c81da82cf 0x36c05f8169010e 0x4bc36b818b012e))))) (q (q (q (q (w 0x38c1cd81af01a6 0x26fa043c5330107 0x20c204bc673077a 0x220c44f8239027e) (w 0x1a04cc795012a 0x10844654007816e 0x5741a740b78f2a 0x6bc1cd814c817f)) (q (w 0x1b43e740db8f2a 0x4c43a84a701b6 0x193c55488d30a32 0xcac4728b550f6a) (w 0x4e42388ab000e 0x191a036c5190105 0x317a06dc067052e 0x1dc4368812b0152))) (q (q (w 0x1aec22183cd01b6 0x21d404180870bde 0x20e334839b0376 0x21e06986a306d1) (w 0x1ed40dd80830131 0x129c00380130692 0x211c1cd879510ea 0x14ca041c0950a8e)) (q (w 0x31fc3b880870da2 0x151c04180f309ae 0x25444188750656 0x4c1a487b50376) (w 0x211c1cd8795000e 0x21e09088988107 0x318402a80998ee2 0xcac04a851900da)))) (q (q (q (w 0x4c1a487b510ea 0x1b63ca8847000e 0x220c0368ca3113d 0xbfc4188875012a) (w 0x1b60418795108e 0x2f7206dc53300a9 0x1b643a808300da 0x30a041c08710e9)) (q (w 0x17bc16286bf04b2 0x1afa043c66908e2 0x216c345814301ea 0x19a44518863010e) (w 0x1c143a58b7c810f 0x21c289885b08e2 0x25c0b2816900fe 0x148434b80e300aa))) (q (q (w 0x228c43185190a36 0x2f7444f81bb0656 0x3fc35780830ee2 0x20c403687cf0a9e) (w 0xcd4423879505fe 0x4c1a487b5068e 0x129c04a8883000e 0x26443a405590ea)) (q (w 0x29c5ca80d480db 0x45c05586d700a6 0x14e0dd839b079e 0x220c2a787cf00da) (w 0x1ed402a8547012a 0x1c19580130692 0x36a03fc795108e 0x1b40298c610ad6)))))))) (q (q (q (q (q (q (q (w 0x4c1a487b50656 0x1543ca8847000e 0xf3c141860080a7 0x146434b80e302ce) (w 0x2f7419581bb0216 0x14c3e7872f0ee2 0xd243da88470f2a 0x25444180070026)) (q (w 0x1fc02a8875094e 0x1c46504007816e 0x14e2a1811e8027 0x5e202acbe5000d) (w 0x36c0b183730492 0x2040d280e30a82 0x160422a89d680db 0x218c117837d06ce))) (q (q (w 0x15342a484a71146 0x220c43a80071602 0xec01a4071812a 0x151c06980710ee2) (w 0x1ed407185431602 0xeb45bd879500aa 0x21d441882e50f9e 0x1c604a8883000e)) (q (w 0xd41d480911331 0x6843b8803b00a6 0xb943e781a500e2 0x21d41d6888316f6) (w 0x1ed404a80e3000e 0x173a01ac79500aa 0x694616811b018e 0x15bc2a3854f0f9e)))) (q (q (q (w 0x2432038c0e30d0a 0x9b40578b9308ba 0x4c12b89950102 0x263c1d3830b0122) (w 0x1dc43e7803b00a6 0x2c040c781a10332 0x38c01a866d00e2 0x1e5432785430d0a)) (q (w 0x2544418875075a 0x1c02a87b50ade 0xd6119841a8027 0x2dc0038013006d) (w 0x154c09c850c800f 0x1c27c888e8027 0x26bc16140078f2a 0x13fc0034037857e))) (q (q (w 0x151c4a380568077 0x14e00384a70afe 0x15603780f309b5 0x230c2e9827b0f19) (w 0x1ddc33e856b0a7e 0x67c0c9878f0f02 0x1a14003814100a6 0x71c01d87870eea)) (q (w 0x14940e64053812a 0x1c27f87970692 0x123402a405380a6 0x2d3c3198ae9155e) (w 0x14c27f877480ab 0x50402a4053800e 0xe5436384050cc6 0x14c0e340558602))))) (q (q (q (q (w 0x13ec0034053812a 0x14e00384f700a6 0x1c0298b550a15 0x81202bc0070a56) (w 0x2f5c1e1406f895e 0x19465c86db111a 0xa540808bfd01f2 0x2e1c461407182b2)) (q (w 0x14c2a188cf094e 0x2540e38295000e 0xec3cb405780ae 0xee00384f700ae) (w 0x47202bc5db1265 0x1fe3c087770d8e 0xa9423f8ba91315 0x6a41cd877f0d76))) (q (q (w 0x153c03f87770602 0x1b1c0a0878f0a8e 0x1543c6407f8f02 0x1e0403f8ca30efe) (w 0x11fa02ac1410f1e 0xc6a038c2a500e2 0x2db420284a700ae 0x1014253815480af)) (q (w 0x2fc45ee852100ff 0xa54253815900ae 0x233c3c780550f22 0x14c003814109fe) (w 0x2540e3803b01be 0x1e02003c00709ee 0x40c498403b89f2 0x1402029c2a50582)))) (q (q (q (w 0x228202ac2df0b6e 0x143d540578902 0x1402440818f6e 0x19d400485048107) (w 0x24c2043c0070842 0x22426f858f013e 0x184118806301f2 0xa941148175059a)) (q (w 0x129c164865902b2 0x1682030c0070c82 0x176c38240638a36 0x1bdc39986f916fa) (w 0x2561ff80bc8113 0x1be438c80890866 0x1b241cd8b708113 0xce41968224812f))) (q (q (w 0x27e00487888133 0x43c3ac40a7800e 0x1b24105868d07ae 0xc34334839b1392) (w 0x1c043878f0cea 0x2be05384310f2e 0x17bc00b81610039 0x82c3ac8097047e)) (q (w 0x1e3c2b78ba5015e 0x21c05384310f2e 0x10c43cb801f0eee 0x28e407b401d814e) (w 0x1cfc11d844d10d2 0xddc36481c90212 0x23043c087030e0e 0x3fc11e8629026e)))))) (q (q (q (q (q (w 0x19d43bf830d04a2 0x1d643c88159010e 0x19643c7801d0416 0x29c21887970c82) (w 0x5cc05c401f800e 0x151c0af878d10c2 0x42400b85350b16 0x1e4436481c9047e)) (q (w 0x741058759010e 0x199416b86590f1e 0x10c43cb8007003e 0x57c4844017814e) (w 0x18c418f848b02e2 0x7c16b80170f02 0x19642188797003a 0x5e0038791014e))) (q (q (w 0x1dc0038147014d 0x244124017802e 0x170c2e3822c803b 0x21e200fc0070c82) (w 0x6c41940778012 0x21e1ef88488037 0x1a04bc00910f5 0x12cc03740af8012)) (q (w 0x2de588889a80df 0x21aa05ec3b710fd 0x2443540c7800a 0x356290847a81a7) (w 0x268206dc45509e5 0x45207ac4670c26 0x19640a2828b08b2 0x3de19e80070c82)))) (q (q (q (w 0x2e43ed8aad01b5 0x175461b81730876 0x51c3c8801710c2 0x1e340038641014e) (w 0x2741604017924e 0x29e0038641057e 0x32e206dc2a50202 0xafc013804b0cde)) (q (w 0x1c32082a50582 0x7142a7805c804f 0x12e00b88ef0376 0x1f4202ec0a90019) (w 0x2bc00387c7000a 0x40614a8b588153 0x21e0578087000d 0x221408084f90905))) (q (q (w 0x1c05780170dd2 0x13f400b4101854a 0xddc06080b48207 0x3cc0838b6b00f6) (w 0x1d0a03dc017000e 0x1dcc03d813500be 0x2e9c02b81cf0bce 0x2f4442887700e2)) (q (w 0x21c14a81030ade 0x2bc04080e3034a 0x3122038c017000e 0x123c3a581f90866) (w 0x6f41bc86ff0176 0x2c4449880dd03be 0x174c230832b0e62 0x129c5d38933059a))))) (q (q (q (q (w 0x1c432780c70a86 0x2f45f282950102 0x21c08080a90206 0x19d4569801b16f6) (w 0x1c60038641015e 0x2bc03dc4f90279 0x1742038c071002e 0xc03588f5006e)) (q (w 0x18a42a783850cde 0x2f40ac86411182 0xe1528007015e 0x1fd400180491109) (w 0xeb41528007015e 0xc6426a89608007 0x23d433881d1041e 0x2dac5378cb90dba))) (q (q (w 0x80405f83c3011e 0x1aa405780bd02b2 0x129c1668175054a 0x21dc05b80070c82) (w 0x2bc44283ad0206 0x7f444d40038006 0x1c405e88850006 0x1c33a8ad30036)) (q (w 0x1c0578083015e 0x5c03d8071075a 0x2c4443d4003815e 0xde057883b067a) (w 0x114c1208457085d 0x83410784df1842 0x16c07780d500aa 0x1c24393854d197a)))) (q (q (q (w 0x2f5c013809d03c6 0x1424135837d06f2 0x564122833d0246 0x190415286a904a2) (w 0x5641144055800e 0x40c030883880d7 0xc019803700aa 0x2bc003867515a6)) (q (w 0x209407b88288067 0x170465c4037815e 0xaf430c82a907e2 0x1560f2880b10a2) (w 0xcf413580371052 0x5640198825103e 0xc057867515a6 0x2bc00b807b000e))) (q (q (w 0x319c017805a8067 0xb1401f886b0442 0x13f40cd8aad03b2 0x10ec02680b90d2a) (w 0x19c42ea8173186e 0x5c0ac81e51622 0x21fc003864104a2 0xbe057887b015e)) (q (w 0xcac2c783f70429 0x29a01bc2a5002e 0xa940038b6b008e 0x11c3788104807f) (w 0x19c40c680b90b1e 0x129c166887b1622 0x21fc017810310d6 0x94415283ad015e))))))) (q (q (q (q (q (q (w 0x1ac003402f800e 0x286c1cd8036808f 0x32443484fd0f52 0x163c11980f90296) (w 0x94415281590172 0x23bc00380610f96 0xeb40178047002e 0x95429081ca806f)) (q (w 0x5dc25e854d0d06 0x14c0138cbd0b6e 0x56401b80db007e 0x190415286a904a2) (w 0xeb40178047000e 0x12b45588236804f 0xb340f981850432 0x1c15286a90512))) (q (q (w 0x19041a48188806f 0x29ea01fc00702b2 0x30dc21d818d14de 0xfc01381e50ce2) (w 0xeb40238061006e 0x7c01782a50d52 0x1c3208370804f 0x1ea017c1590daa)) (q (w 0x19d45698017004e 0xcc0018007015e 0xffc0af872c804f 0x14642908a1f080a) (w 0x9c414403397ba 0x2240598704806f 0x148429281a30df2 0x129c0ac8bdd1602)))) (q (q (q (w 0x22bc162404780c6 0xfbc34a82210c2a 0x134411819b0b32 0x17540b98c370876) (w 0x4f401b81e510c2 0x2094416801702b2 0x2b4c00180f5004e 0x1c32080af0cea)) (q (w 0x1a9a001c01709f2 0xafc15e80210086 0x7944b8832b0436 0x1da40dc84891866) (w 0x2040718543176e 0x5c09e864f0c82 0x221402482950d0a 0x1245f28007015e))) (q (q (w 0x22140038017027a 0x13e400b4021815e 0x2bc07380218042 0x146406180a2804f) (w 0x17400682830536 0x4d4086825f0016 0x19b4014839507ca 0x129c0dd82ff01c6)) (q (w 0x4f400184fd10d6 0x21ea005c017015e 0x2c3b4829715fe 0x20ec27e886b094e) (w 0x4f43d58021004e 0x5c27c8017015e 0x2bc430887a8017 0x2e010800b0692))))) (q (q (q (q (w 0x861f483f70409 0xf9c11780990329 0xb5c1ec877302d6 0x4f41d681810006) (w 0x1aea013c017015e 0xe9c12b86d100da 0x29400b810d0372 0x2d142f380a9131e)) (q (w 0x13f443b84a7174e 0x5c09e86cd004e 0x1400180af0cea 0xa541d680070016) (w 0x2bc00b808109f2 0x3dc3b64027800e 0x2c19e83e70842 0x1d9c02a876c806f))) (q (q (w 0x9c19e83e7006e 0x196400b80af027a 0x21ba01bc0070016 0x5c00580f709fa) (w 0x196402a80f68087 0x12619e80070016 0x17c31786471125 0x113403686b700fe)) (q (w 0x43436881ab0bce 0x18c5d3866d04c2 0x1ebc02187cb094e 0x33c3668377031e) (w 0x12414a848b123e 0x56433a813d006e 0x60400180af002e 0x1c0058005075a)))) (q (q (q (w 0x5c27c8027067a 0x5642a78032804f 0x1964313800305ae 0x2452019c0070016) (w 0x2f544c180f1050e 0x12a403383ef0c4e 0xb5c3b1883f1682 0xde005801f0006)) (q (w 0x13ca021c1f10089 0x1f6c55680b90a42 0x21840b98c370876 0x13f4437895d03ca) (w 0x7c00280170e8e 0x11600386410016 0x226a01bc0371091 0x12650b8773094a))) (q (q (w 0x19c2ed82270431 0x1db450e8b3718fe 0x2c00f800305ae 0x2bfc195820280a7) (w 0x12c024805310c2 0x2c001803705fe 0x5c057813d094e 0xa74021893e806f)) (q (w 0xcac54b8283021e 0x212444d82ff00aa 0x1c00586590006 0x4ca021c0170372) (w 0x166405886150a9a 0x17540b98beb009a 0x2c320865903ca 0x76a025c4a7000e)))))) (q (q (q (q (q (w 0xbc4088812d001a 0xa417f86250996 0x4342a3800e801b 0x3401987cb008e) (w 0x284021804b107e 0x11421084a7006e 0x1400180e3003e 0x5c057813d004e)) (q (w 0x5a006c0070016 0x1eba007c00d03fe 0x34040800f0096 0x1c0578017027a) (w 0x28ca006c01709f2 0x202c2198617054e 0x226c14281e5022a 0xcec0cf8075144a))) (q (q (w 0x190432c815901a2 0x1c005800d000a 0x2c0028746801f 0x56a00fc017000e) (w 0x15d42a7813b00f2 0x28c01686f50dca 0x38421b866d072a 0x19fc30786810512)) (q (w 0x1ee406680cb0bb6 0x2a4c2988255033a 0x144137803f107e 0x6dc1a48525087a) (w 0xc0ac800f003e 0x3400286410cb2 0x2c00b80af027a 0xfd457b400f800e)))) (q (q (q (w 0x32c15386dd1016 0x974162871b019a 0x7d414284370e5a 0x604512849f00d2) (w 0xeb4068833b033e 0x34002864102b2 0x2c00b80af027a 0xba00fc00f000e)) (q (w 0x176c58a8289193e 0x32c253803f0a62 0x10f40288027819a 0x21240c080310a4a) (w 0x4f40068149000a 0x1c0058017015e 0x122016c01f001e 0x3c003800b000a))) (q (q (w 0x2a41518a2a805f 0x53c0c981530582 0x343208bdd1602 0xc17f80af027a) (w 0x1c007802d002e 0x4d410380d68063 0x2a4086835b0472 0x29401885470a9e)) (q (w 0xbc0e2824b0052 0x1c005800505ae 0xbfc00f80af027a 0xe00b8003005a) (w 0x10f40288a93004d 0x3c00183490a4a 0x19040578017027a 0x34003800b000a))))) (q (q (q (q (w 0x2dca001c01709f2 0x1562003c00306de 0x160439e85070756 0x1eac0cf81511602) (w 0x24cc2e98685000e 0xa5406384a716b2 0x82003c3df000a 0xd2005c00306c2)) (q (w 0x1cb4395806517ae 0x360ac8bc9149a 0x3e30082890161 0x1b4405580190d59) (w 0x2c037856b0126 0xe6c36f81bf0896 0x11cc5f9400b8006 0x13c2db84db03ee))) (q (q (w 0x5e32d80ff0a9e 0x29fc18d860f03b1 0x5642028ca317fe 0x16400a401f894e) (w 0x2b7c0c582cf024a 0x6406283a90122 0x6d42b086df0a72 0x1c7404a40158006)) (q (w 0x24cc5eb80ad0bb6 0x661bc82c91702 0x7642aa855317ed 0x10a40f484db070a) (w 0x9e07f81590306 0x176c2938aa5001d 0xb7c0f987928053 0xe14384402d85b6)))) (q (q (q (w 0x10dc395802d0706 0x147c009402d82b2 0xa401640138976 0x3fc164802707fe) (w 0xa3c2ee8afc804f 0x1c14016874b043a 0x4c01384a10932 0x1f2009c15901fe)) (q (w 0x1e22013c0030d92 0x1b7a014c0030116 0xc1b5402d8006 0xc600182ae805f) (w 0xc0a019c0030e01 0xc06c40358006 0xfe001871e806f 0x392021c0030499))) (q (q (w 0xc07640458006 0x1260018754808f 0x44a025c0030ebd 0xc111404d8006) (w 0x14e00187ba80a3 0x1f3202ac00305f1 0xc1a640598006 0x176001809a80b7)) (q (w 0xae202fc0031529 0xc20e40618006 0x196001846e80c7 0xbea033c00308c9) (w 0xc07440698006 0x1b6001836080d7 0x4201cc0030071 0xc09340118006))))))))) (q (q (q (q (q (q (w 0x1c600180fc80df 0x46201ec0030079 0xc04640798006 0x1f6001825280f7) (w 0x3aa03fc003048d 0x1dc44740038006 0x1e52000c78b0002 0x6c4184077828e)) (q (w 0x1e3401e88288037 0x2b44121403d907e 0x190c381872d03c2 0x20e31c804a8103) (w 0x21e3bb80390f81 0x2263ba80390f45 0x22e3c880391085 0xc03c824f03dd))) (q (q (w 0xe016802f02d2 0xde01b80830099 0x13602586390005 0x1e642380390f29) (w 0xc31c84f50095 0x1c403387808007 0x70c001404b8112 0x212001c06d0a72)) (q (w 0x7d40fd4083889e 0x23628e8523033e 0x2d5c1cb80fb1581 0xcdc2e6408f8baa) (w 0x2042cd86d48123 0xe0c1ff86110c2a 0x2e8c26d8bed0cde 0x3fc2a781f30b6e)))) (q (q (q (w 0x13e1ba863f009e 0x1e22040c3a90885 0x24e00480d309fa 0x1dda04ac4fd0f1d) (w 0x15dc65a409989fa 0x69c20980530042 0x1dd43ac8aff005a 0x26427e878d061e)) (q (w 0x1d414a83ad012a 0x8c51e817f02f6 0x564422800500ca 0x322a010c6750002) (w 0x313c10c8041081a 0x1b8c3a785ed157a 0x319c25181290e56 0x257457f825b0336))) (q (q (w 0xa54011802110de 0x1451e806502b2 0x19d40008093108a 0x84411877e8043) (w 0x13f404f4021919e 0x8e0048005018e 0x2bfc0cd802b0105 0xe5c2ea8b571582)) (q (w 0x1c4422878d013e 0x19451e83bb0656 0x8e00882950046 0x1a403884c70089) (w 0x19402b8005013e 0x1ca015c0090062 0xcc42fe8c6704d2 0x247c3f583b90baa))))) (q (q (q (q (w 0x4011802b007a 0xbc14a83ad0cea 0x233c010801105ae 0x8427c87868043) (w 0x2b2010c02109ea 0xd0c2ce83b503c2 0x25c44c40238eea 0x2405e80068057)) (q (w 0x1e03283ad16d2 0x1e003801d1061 0x160200ec54300b1 0x67c45184a7011a) (w 0xb943e7801d0f6a 0x134400280770036 0x842108001000e 0xd2003c06502b2))) (q (q (w 0x243c27f80df086a 0x50433a85bd09da 0x842108065000e 0x247c1958070800f) (w 0x1ba00dc011013e 0x220c03580690086 0xc4017801b0f2a 0x131c278889e8037)) (q (w 0x1843e7804501e6 0x1ac034803f00e2 0x400d800500ee 0xbc010806500ba) (w 0xaa003c0070062 0x4253829515fe 0x1a5c298867a8037 0x640068c0d004a)))) (q (q (q (w 0x1804414801f0bb6 0x189c42282c915fe 0x8425382950c7a 0x3457f8898801b) (w 0xa5400d84d115a6 0x4253800702b2 0x2bfc01e400d8042 0x842538295075a)) (q (w 0xbc000800d05ae 0x24d43c5400d800e 0x1c010800d09fe 0x19427485a2800f) (w 0x6629c804c801b 0x1c5ad84f9013d 0x1c27c878c8037 0x540408036803b))) (q (q (w 0x8c2b081b50a72 0xc3c3ac87770f1e 0xeb411e8bf509f2 0x134425581590842) (w 0xa542ea8c671032 0x34321825b0bce 0x3427c877e801b 0x8400d801d0362)) (q (w 0x1dc3c4400d800e 0x13a448b804700d2 0x6200ac0650d86 0xd0c3ac87750382) (w 0xeec27c820b0656 0x540088421052a 0x3600680070042 0x1e00684f7000d)))))) (q (q (q (q (q (w 0x13f43c0800b0eb1 0x22c0478017010e 0x431f847d0336 0xa400280650baa) (w 0x1e403f807d0012 0x16a005c0070112 0x10fc14782890d06 0x128c2908aff18e6)) (q (w 0x1942ea808b0016 0xa403e8001000a 0x2e00380790012 0x128c11988a915fd) (w 0x55c0f380850b1e 0x14c42dc834b087e 0x107c29280910876 0x196431f819b000e))) (q (q (w 0xe43c3400d8baa 0x3400540119072 0x22c03e815900fe 0x24014800500ca) (w 0x1c008800100f2 0x19c47487808017 0x1e02006c0070112 0x77419580630092)) (q (w 0x342928a4b087e 0x1942ea802f0016 0xa403e8001000a 0x2e00380790012) (w 0x21041d4867f1805 0x1b401989010d9a 0x29f428c804d0656 0x108423e808900be)))) (q (q (q (w 0x179c57f82890592 0x2fd42ea84a70bf6 0x196402780870c7e 0x22c03e800500ca) (w 0x1e400480290002 0x36003800b02b2 0x14940488531001d 0x1942ea8bf5001a)) (q (w 0xa403e863f000a 0x129c00380790012 0x18a006c0010016 0xcac3c0859d03ba) (w 0x1f4044804b00ce 0x183c2cb400f800e 0x2440c48c730a62 0x3403f800f0a4a))) (q (q (w 0x2c2538aff0512 0x22c0ac80010336 0x1403285d50c7e 0x1f403c80090052) (w 0x13d40084001800e 0xea005c0070002 0xe00380890006 0x82c098807b0eb1)) (q (w 0x1e3c364839b0cd2 0x21c2b084f90f02 0x2c5fa80030026 0x15bc00280650116) (w 0x2401486590002 0x1c03e80790c7e 0x15401387588007 0x4427c87810416))))) (q (w 0x194000800309ea 0x1e40048029000a 0x1e0427f8001800e 0x1f8c0284003800e) (w 0x80030282 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h20 h28 h42 h52 h56 h63 h64 h106 h108 h114 h127 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2743024 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4013,(R u1 Z3 1),(R u1 Z3 1)⟩,Z979,Z1771,(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184)⟩,⟨⟨Z288,Z4128,Z288,Z288⟩,Z1180,(R u101 Z1986 101),(R u57 Z3111 57)⟩,⟨Z532,Z1427,(R u108 Z2268 108),Z3519⟩,⟨Z770,Z1561,(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3925 u12 12)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4052,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1050 21),Z1818,(R u121 Z2932 121)⟩,⟨⟨Z353,Z4152,Z353,Z353⟩,(R (R Z1231 u84 84) u120 120),(R u56 Z2023 56),(R (R Z3184 u64 64) u190 190)⟩,⟨Z558,(R u85 Z1481 85),Z2343,Z3642⟩,⟨Z797,(R u127 Z1595 127),Z2613,Z3945⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4072,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1083 21),(R u101 Z1894 101),(R u57 Z2950 57)⟩,⟨(R u65 Z434 65),(R (R Z1311 u28 28) u154 154),(R u121 (R u106 Z2096 106) 121),(R u127 Z3291 127)⟩,⟨Z648,Z1515,(R u106 Z2373 106),Z3769⟩,⟨Z818,Z1636,Z2700,Z3966⟩⟩,⟨⟨⟨(R u20 Z151 20),Z4094,(R u20 Z151 20),(R u20 Z151 20)⟩,(R u21 Z1140 21),(R u101 Z1934 101),(R u57 Z3015 57)⟩,⟨Z497,(R (R Z1365 u28 28) u155 155),(R (R Z2195 u44 44) u171 171),Z3351⟩,⟨Z718,Z1538,(R u127 Z2418 127),Z3902⟩,⟨(R u20 Z896 20),(R u37 (R u1 Z1677 1) 37),Z2778,Z3991⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4036,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z983 u84 84),Z1775,(R u57 Z2919 57)⟩,⟨⟨(R Z296 u69 69),Z4134,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u56 (R u20 Z1189 20) 56),(R u101 Z1996 101),(R u121 Z3138 121)⟩,⟨Z541,Z1436,(R u37 Z2281 37),Z3525⟩,⟨Z774,(R Z1579 u63 63),(R u108 Z2478 108),(R Z3930 u12 12)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4057 u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1062 85),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u121 Z2936 121)⟩,⟨⟨Z385,Z4159,Z385,Z385⟩,(R u57 Z1245 57),Z2029,Z3207⟩,⟨(R u108 Z598 108),Z1496,(R Z2351 u42 42),Z3661⟩,⟨Z806,(R u127 Z1599 127),(R (R Z2619 u52 52) u179 179),Z3949⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4077,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1104 85),(R u101 Z1901 101),(R u121 Z2973 121)⟩,⟨Z459,Z1327,(R u108 (R u106 Z2147 106) 108),(R u127 Z3300 127)⟩,⟨Z671,Z1519,Z2383,Z3818⟩,⟨Z823,Z1647,(R u37 (R u21 Z2720 21) 37),Z3972⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4100,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u21 Z1144 21),(R u101 Z1938 101),(R u127 (R u121 Z3036 121) 127)⟩,⟨(R u106 Z501 106),Z1375,(R u108 (R u106 Z2250 106) 108),Z3415⟩,⟨Z723,Z1542,(R u127 Z2427 127),Z3908⟩,⟨Z901,(R u101 (R u65 Z1703 65) 101),(R u56 Z2812 56),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4041,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u20 Z995 20),Z1791,(R u57 Z2924 57)⟩,⟨⟨Z334,Z4139,Z334,Z334⟩,(R u56 Z1197 56),(R u101 Z2000 101),Z3166⟩,⟨Z546,(R Z1446 u84 84),(R u101 Z2311 101),Z3608⟩,⟨Z780,Z1584,Z2511,(R Z3934 u12 12)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4062,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1069 85),(R u108 Z1852 108),(R u121 Z2940 121)⟩,⟨Z402,(R u121 Z1268 121),Z2046,(R u127 Z3246 127)⟩,⟨(R u108 Z610 108),Z1504,(R u106 Z2361 106),Z3668⟩,⟨Z810,Z1614,Z2642,Z3954⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4084,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1109 85),(R u37 Z1907 37),(R u121 Z2979 121)⟩,⟨(R (R Z483 u12 12) u42 42),Z1338,Z2170,Z3318⟩,⟨Z686,Z1525,Z2391,Z3825⟩,⟨(R u21 (R u1 Z847 1) 21),Z1654,(R u101 (R u85 Z2746 85) 101),Z3979⟩⟩,⟨⟨⟨Z178,Z4108,Z178,Z178⟩,(R u85 Z1158 85),Z1958,(R u121 Z3040 121)⟩,⟨(R u106 Z505 106),Z1390,(R u108 Z2258 108),Z3425⟩,⟨Z734,Z1546,Z2437,Z3915⟩,⟨Z936,Z1728,(R u127 Z2850 127),(R Z4002 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4045,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R (R u20 Z1014 20) u28 28) u52 52) u148 148),Z1811,(R u57 Z2928 57)⟩,⟨⟨Z344,(R Z4145 u114 114),Z344,Z344⟩,(R u56 Z1202 56),(R u56 Z2017 56),(R (R Z3179 u64 64) u190 190)⟩,⟨Z554,(R u21 Z1456 21),Z2329,Z3633⟩,⟨Z787,(R u127 Z1588 127),(R (R Z2563 u52 52) u178 178),Z3940⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4067,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1077 21),(R u101 Z1889 101),(R u121 Z2944 121)⟩,⟨Z406,Z1288,Z2064,(R u127 Z3260 127)⟩,⟨Z622,Z1511,(R u106 Z2368 106),Z3749⟩,⟨Z814,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2646,Z3961⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4088 u114 114),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1129,(R u37 Z1913 37),(R u57 Z3002 57)⟩,⟨Z491,Z1358,(R (R Z2191 u44 44) u171 171),Z3323⟩,⟨(R Z693 u142 142),Z1532,(R Z2408 u63 63),(R Z3895 u12 12)⟩,⟨(R u85 (R u65 Z873 65) 85),Z1658,(R u56 Z2766 56),Z3986⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4124,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1168 85),(R u37 Z1969 37),(R u108 Z3097 108)⟩,⟨Z528,Z1421,(R u108 (R u106 Z2262 106) 108),Z3470⟩,⟨Z765,Z1554,(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3920 u12 12)⟩,⟨(R u20 Z945 20),(R u106 Z1756 106),(R u56 Z2875 56),Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4014,(R u1 Z6 1),(R u1 Z6 1)⟩,Z980,Z1772,(R u57 Z2915 57)⟩,⟨⟨Z290,Z4130,Z290,Z290⟩,Z1182,(R u101 Z1987 101),(R u57 Z3112 57)⟩,⟨(R Z533 u12 12),Z1430,(R u108 Z2269 108),Z3521⟩,⟨Z771,Z1565,(R u108 Z2462 108),(R Z3926 u12 12)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4053,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1053 21),Z1822,(R u121 Z2933 121)⟩,⟨⟨(R Z378 u136 136),Z4156,(R Z378 u136 136),(R Z378 u136 136)⟩,Z1235,(R u56 Z2025 56),Z3200⟩,⟨Z560,(R u85 Z1482 85),Z2344,Z3644⟩,⟨(R Z798 u12 12),Z1596,(R (R Z2615 u52 52) u179 179),Z3946⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4073,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1085 21),(R u101 Z1895 101),(R u57 Z2951 57)⟩,⟨(R u65 Z443 65),(R (R Z1312 u28 28) u154 154),(R u121 (R u106 Z2100 106) 121),(R u127 Z3293 127)⟩,⟨Z654,Z1516,(R u106 Z2374 106),Z3773⟩,⟨Z819,Z1637,(R u37 (R u21 Z2710 21) 37),Z3967⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4097,(R u20 Z153 20),(R u20 Z153 20)⟩,(R u21 Z1141 21),(R u101 Z1935 101),(R u127 (R u121 Z3026 121) 127)⟩,⟨(R u106 Z498 106),(R (R Z1366 u28 28) u155 155),(R u108 Z2201 108),Z3359⟩,⟨Z719,Z1539,(R u127 Z2420 127),Z3903⟩,⟨(R u20 Z897 20),(R u37 (R u1 Z1678 1) 37),Z2799,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4037,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z985 u84 84),Z1782,(R u57 Z2921 57)⟩,⟨⟨(R Z298 u69 69),Z4135,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u56 Z1191 56),(R u101 Z1997 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨Z543,(R Z1442 u84 84),(R u37 Z2284 37),Z3598⟩,⟨Z775,Z1580,Z2485,(R Z3931 u12 12)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4058,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1064 85),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u121 Z2937 121)⟩,⟨⟨Z395,Z4165,Z395,Z395⟩,(R u57 Z1248 57),(R u56 Z2030 56),Z3208⟩,⟨Z599,Z1500,(R Z2354 u42 42),Z3663⟩,⟨Z807,Z1600,Z2630,Z3951⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4079,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1106 85),(R u101 (R Z1904 u69 69) 101),(R u121 (R u106 Z2975 106) 121)⟩,⟨Z465,Z1335,(R u108 (R u106 Z2155 106) 108),Z3303⟩,⟨Z678,Z1520,Z2386,Z3820⟩,⟨Z830,Z1648,(R u101 (R u85 Z2736 85) 101),(R Z3973 u114 114)⟩⟩,⟨⟨⟨Z172,Z4104,Z172,Z172⟩,(R Z1154 u151 151),(R u101 Z1939 101),(R u127 (R u121 Z3037 121) 127)⟩,⟨Z502,Z1384,(R u108 (R u106 Z2251 106) 108),Z3418⟩,⟨Z724,Z1543,(R u127 Z2428 127),Z3909⟩,⟨Z926,(R u101 (R u65 Z1704 65) 101),(R u56 Z2813 56),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4042 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u20 Z1001 20),Z1797,(R u57 Z2925 57)⟩,⟨⟨Z335,(R Z4141 u114 114),Z335,Z335⟩,(R u20 Z1199 20),Z2009,Z3167⟩,⟨Z548,Z1447,(R u101 Z2317 101),Z3610⟩,⟨Z781,Z1585,(R Z2537 u114 114),(R Z3935 u12 12)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4063,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1073 85),(R u37 Z1873 37),(R u121 Z2941 121)⟩,⟨Z403,(R u121 Z1271 121),Z2050,(R u127 Z3247 127)⟩,⟨(R u108 Z611 108),Z1506,(R u106 Z2362 106),Z3670⟩,⟨Z811,Z1620,Z2643,Z3956⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4085,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1110 85),(R u37 Z1908 37),(R u121 (R u106 Z2982 106) 121)⟩,⟨Z486,Z1339,Z2181,Z3319⟩,⟨Z687,Z1527,Z2395,Z3854⟩,⟨(R u21 (R u1 Z849 1) 21),Z1655,Z2753,Z3983⟩⟩,⟨⟨⟨Z180,Z4109,Z180,Z180⟩,(R u85 Z1159 85),(R u37 Z1959 37),(R u121 Z3041 121)⟩,⟨Z512,Z1391,(R u108 Z2259 108),Z3427⟩,⟨Z757,Z1548,Z2439,Z3916⟩,⟨(R u20 Z941 20),(R Z1734 u42 42),(R u127 Z2852 127),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4047,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R (R u20 Z1015 20) u28 28) u52 52) u148 148),Z1812,(R (R u57 Z2929 57) u185 185)⟩,⟨⟨Z346,(R Z4146 u114 114),Z346,Z346⟩,Z1216,(R u56 Z2019 56),(R (R Z3180 u64 64) u190 190)⟩,⟨Z555,(R u21 Z1458 21),Z2332,Z3635⟩,⟨Z791,(R u127 Z1589 127),(R (R Z2565 u52 52) u178 178),Z3941⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4069,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1078 21),(R u101 Z1890 101),(R u121 Z2945 121)⟩,⟨(R u1 Z408 1),Z1293,(R u57 Z2076 57),(R u127 Z3261 127)⟩,⟨(R Z644 u5 5),Z1512,Z2370,Z3752⟩,⟨Z815,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2681,Z3962⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4090,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1130 21),(R u37 Z1915 37),(R u57 Z3003 57)⟩,⟨(R u106 Z492 106),(R (R Z1362 u28 28) u155 155),(R (R Z2192 u44 44) u171 171),Z3325⟩,⟨(R Z695 u142 142),Z1533,(R u127 Z2411 127),Z3896⟩,⟨(R u85 (R u65 Z875 65) 85),Z1659,(R u56 Z2767 56),Z3987⟩⟩,⟨⟨⟨Z284,(R Z4125 u114 114),Z284,Z284⟩,(R u85 Z1169 85),(R u37 Z1970 37),(R u108 Z3098 108)⟩,⟨Z529,Z1423,(R u108 (R u106 Z2263 106) 108),Z3501⟩,⟨Z766,Z1556,(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3921 u12 12)⟩,⟨(R u20 Z946 20),(R Z1761 u114 114),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4034,(R u1 Z9 1),(R u1 Z9 1)⟩,Z981,Z1773,(R u57 Z2917 57)⟩,⟨⟨Z291,Z4131,Z291,Z291⟩,(R u20 Z1187 20),(R u101 Z1988 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨(R Z534 u12 12),Z1432,(R u108 Z2274 108),Z3522⟩,⟨Z772,Z1570,(R u108 Z2473 108),(R Z3927 u12 12)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4055,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 (R Z1059 u5 5) 21),Z1825,(R u121 Z2934 121)⟩,⟨⟨(R Z379 u136 136),Z4157,(R Z379 u136 136),(R Z379 u136 136)⟩,(R u57 Z1239 57),Z2026,Z3205⟩,⟨Z562,(R u85 Z1487 85),Z2345,Z3645⟩,⟨Z804,(R u127 Z1597 127),(R (R Z2616 u52 52) u179 179),Z3947⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4074,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1086 21),(R u101 Z1896 101),(R u57 Z2953 57)⟩,⟨(R u65 Z447 65),(R (R Z1314 u28 28) u154 154),(R u121 Z2106 121),(R u127 Z3294 127)⟩,⟨(R Z669 u69 69),Z1517,Z2379,Z3774⟩,⟨Z820,Z1640,(R u37 (R u21 Z2716 21) 37),Z3968⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4098,(R u20 Z157 20),(R u20 Z157 20)⟩,(R u21 Z1142 21),(R u101 Z1936 101),(R u121 Z3027 121)⟩,⟨Z499,Z1372,(R u108 Z2205 108),Z3380⟩,⟨Z720,Z1540,(R u127 Z2424 127),Z3904⟩,⟨(R u20 Z898 20),(R u101 (R u65 Z1692 65) 101),(R (R Z2802 u114 114) u120 120),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4038,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u20 Z990 20),Z1785,(R u57 Z2922 57)⟩,⟨⟨Z300,Z4136,Z300,Z300⟩,(R u20 Z1193 20),(R u101 Z1998 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨Z544,(R Z1444 u84 84),(R Z2299 u173 173),Z3601⟩,⟨Z776,Z1582,Z2488,(R (R Z3932 u12 12) u114 114)⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4059,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u85 Z1066 85),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u121 Z2938 121)⟩,⟨Z400,(R u57 Z1251 57),(R u56 Z2031 56),Z3209⟩,⟨(R u108 Z600 108),Z1501,(R u106 Z2356 106),Z3665⟩,⟨Z808,Z1606,Z2639,Z3952⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4080,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1107 85),Z1905,(R u121 Z2976 121)⟩,⟨Z476,Z1336,(R u108 (R u106 Z2156 106) 108),(R Z3316 u120 120)⟩,⟨Z683,Z1521,Z2387,Z3823⟩,⟨(R u21 (R u1 Z836 1) 21),Z1650,(R u101 (R u85 Z2742 85) 101),Z3976⟩⟩,⟨⟨⟨Z174,Z4105,Z174,Z174⟩,(R u85 Z1156 85),(R u101 Z1940 101),(R u127 (R u121 Z3038 121) 127)⟩,⟨(R u106 Z503 106),Z1388,(R u108 (R u106 Z2252 106) 108),Z3420⟩,⟨Z730,Z1544,Z2430,(R Z3910 u114 114)⟩,⟨(R (R Z931 u84 84) u114 114),Z1712,(R Z2832 u63 63),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4043,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R (R u20 Z1011 20) u28 28) u52 52) u148 148),Z1801,(R u57 Z2926 57)⟩,⟨⟨Z336,(R Z4142 u114 114),Z336,Z336⟩,(R u56 (R u20 Z1200 20) 56),Z2011,Z3168⟩,⟨Z550,(R u21 Z1449 21),(R u101 Z2322 101),Z3613⟩,⟨Z785,(R u127 Z1586 127),Z2548,(R Z3937 u12 12)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4065,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1879 37),(R u121 Z2942 121)⟩,⟨Z404,(R u121 Z1274 121),Z2052,(R u127 Z3258 127)⟩,⟨Z612,Z1507,(R u106 Z2366 106),Z3742⟩,⟨Z812,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2644,Z3958⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4086,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1111 85),(R u37 Z1910 37),Z2999⟩,⟨Z488,Z1340,Z2185,Z3321⟩,⟨Z690,Z1529,Z2400,Z3866⟩,⟨(R u85 (R u65 Z862 65) 85),Z1656,(R u56 Z2764 56),Z3984⟩⟩,⟨⟨⟨Z185,Z4111,Z185,Z185⟩,(R u85 Z1166 85),(R u37 Z1960 37),Z3052⟩,⟨Z524,Z1392,(R u108 (R u106 Z2260 106) 108),Z3449⟩,⟨Z761,Z1550,Z2444,(R Z3918 u12 12)⟩,⟨(R u20 Z943 20),(R Z1737 u42 42),(R Z2855 u120 120),Z4004⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4048,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1044 21),Z1813,(R u121 Z2930 121)⟩,⟨⟨(R Z349 u69 69),Z4149,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1222,Z2020,(R (R Z3181 u64 64) u190 190)⟩,⟨Z556,(R Z1470 u157 157),Z2333,Z3639⟩,⟨Z792,Z1591,(R (R Z2567 u52 52) u178 178),Z3942⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4070,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1080 21),(R u101 Z1891 101),(R u57 Z2947 57)⟩,⟨(R u1 Z414 1),(R (R Z1309 u28 28) u154 154),(R u57 Z2080 57),(R u127 Z3262 127)⟩,⟨Z645,Z1513,Z2371,Z3755⟩,⟨Z816,Z1633,(R (R (R Z2696 u84 84) u114 114) u120 120),Z3964⟩⟩,⟨⟨⟨Z139,Z4092,Z139,Z139⟩,(R u21 Z1131 21),(R u101 Z1932 101),(R u57 Z3013 57)⟩,⟨(R u106 Z495 106),(R (R Z1363 u28 28) u155 155),(R (R Z2193 u44 44) u171 171),Z3327⟩,⟨Z705,Z1536,(R u127 Z2414 127),Z3897⟩,⟨Z883,(R u37 (R u1 Z1666 1) 37),(R u56 Z2768 56),Z3988⟩⟩,⟨⟨⟨Z285,Z4126,Z285,Z285⟩,(R u85 Z1170 85),(R u37 Z1972 37),Z3100⟩,⟨Z530,Z1424,(R u108 (R u106 Z2264 106) 108),Z3506⟩,⟨Z768,Z1558,(R (R Z2459 u64 64) u176 176),(R Z3923 u12 12)⟩,⟨Z956,Z1765,(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4035,(R u1 Z15 1),(R u1 Z15 1)⟩,Z982,Z1774,(R u57 Z2918 57)⟩,⟨⟨Z293,(R Z4133 u114 114),Z293,Z293⟩,(R u20 Z1188 20),(R u101 Z1995 101),(R u121 Z3137 121)⟩,⟨Z539,Z1433,(R u37 Z2278 37),Z3524⟩,⟨Z773,(R Z1577 u63 63),Z2475,(R Z3928 u12 12)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4056,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1060 85),Z1831,(R u121 Z2935 121)⟩,⟨⟨Z382,Z4158,Z382,Z382⟩,(R u57 Z1242 57),(R u56 Z2028 56),Z3206⟩,⟨Z564,(R u85 Z1493 85),Z2349,Z3649⟩,⟨Z805,(R u127 Z1598 127),(R (R Z2618 u52 52) u179 179),Z3948⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4076,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1103 85),(R u101 Z1898 101),(R u57 Z2955 57)⟩,⟨Z455,Z1325,(R u121 Z2109 121),(R u127 Z3297 127)⟩,⟨(R Z670 u69 69),Z1518,Z2382,Z3817⟩,⟨Z822,Z1646,(R u37 (R u21 Z2719 21) 37),Z3971⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4099,(R u20 Z160 20),(R u20 Z160 20)⟩,(R u21 Z1143 21),(R u101 Z1937 101),(R u121 Z3029 121)⟩,⟨(R u106 Z500 106),Z1373,Z2222,Z3412⟩,⟨Z721,Z1541,(R u127 Z2425 127),Z3906⟩,⟨(R u20 Z899 20),(R u101 (R u65 Z1698 65) 101),Z2806,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4040,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u20 Z992 20),Z1788,(R u57 Z2923 57)⟩,⟨⟨Z331,Z4138,Z331,Z331⟩,(R u56 (R u20 Z1195 20) 56),(R u101 Z1999 101),Z3158⟩,⟨Z545,(R Z1445 u84 84),(R u101 Z2304 101),Z3602⟩,⟨Z777,(R u127 Z1583 127),(R u57 Z2490 57),(R Z3933 u12 12)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4060,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1068 85),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u121 Z2939 121)⟩,⟨Z401,(R u121 Z1265 121),Z2044,Z3210⟩,⟨(R u108 Z601 108),Z1503,Z2359,Z3666⟩,⟨Z809,Z1609,Z2641,(R Z3953 u114 114)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4083,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1108 85),(R u37 Z1906 37),(R u121 (R u106 Z2978 106) 121)⟩,⟨(R (R Z481 u12 12) u42 42),Z1337,(R u106 Z2168 106),Z3317⟩,⟨Z684,Z1524,Z2389,Z3824⟩,⟨(R u21 (R u1 Z842 1) 21),Z1653,(R u101 (R u85 Z2745 85) 101),Z3978⟩⟩,⟨⟨⟨Z176,(R Z4106 u114 114),Z176,Z176⟩,(R u85 Z1157 85),(R u101 Z1941 101),(R u121 Z3039 121)⟩,⟨(R u106 Z504 106),Z1389,(R u108 (R u106 Z2253 106) 108),Z3424⟩,⟨Z731,Z1545,Z2435,Z3913⟩,⟨(R (R Z932 u84 84) u114 114),Z1724,(R u127 Z2849 127),(R Z4001 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4044,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R (R (R u20 Z1013 20) u28 28) u52 52) u148 148),Z1808,(R u57 Z2927 57)⟩,⟨⟨Z343,(R Z4143 u114 114),Z343,Z343⟩,(R u56 (R u20 Z1201 20) 56),Z2016,Z3178⟩,⟨Z551,(R u21 Z1452 21),Z2325,Z3632⟩,⟨Z786,Z1587,(R (R Z2562 u52 52) u178 178),(R Z3938 u12 12)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4066,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1076,(R u37 (R Z1888 u5 5) 37),(R u121 Z2943 121)⟩,⟨Z405,(R u121 Z1277 121),(R Z2058 u120 120),(R u127 Z3259 127)⟩,⟨Z618,Z1510,(R u106 Z2367 106),Z3746⟩,⟨Z813,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2645,Z3959⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4087 u114 114),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1112 85),(R u37 Z1911 37),(R u57 Z3001 57)⟩,⟨(R u106 Z489 106),Z1341,Z2188,Z3322⟩,⟨Z691,Z1530,(R Z2406 u63 63),Z3868⟩,⟨(R u85 (R u65 Z868 65) 85),Z1657,(R u56 Z2765 56),Z3985⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4112,(R Z191 u84 84),(R Z191 u84 84)⟩,(R u85 Z1167 85),(R u37 Z1961 37),(R u108 Z3095 108)⟩,⟨Z525,Z1393,(R u108 (R u106 Z2261 106) 108),Z3469⟩,⟨Z763,Z1553,Z2450,(R Z3919 u12 12)⟩,⟨(R u20 Z944 20),(R u106 Z1749 106),(R u56 Z2862 56),Z4006⟩⟩⟩,⟨⟨⟨⟨Z35,Z4050,Z35,Z35⟩,(R u21 Z1045 21),Z1815,(R u121 Z2931 121)⟩,⟨⟨(R Z352 u69 69),Z4151,(R Z352 u69 69),(R Z352 u69 69)⟩,(R (R Z1230 u84 84) u120 120),Z2022,(R (R Z3182 u64 64) u190 190)⟩,⟨Z557,(R u85 Z1475 85),Z2339,Z3641⟩,⟨Z793,(R u127 Z1592 127),Z2594,Z3944⟩⟩,⟨⟨⟨Z87,(R Z4071 u114 114),Z87,Z87⟩,(R u21 Z1081 21),(R u101 Z1892 101),(R u57 Z2948 57)⟩,⟨(R u1 Z415 1),(R (R Z1310 u28 28) u154 154),(R u121 (R u106 Z2093 106) 121),(R u127 Z3263 127)⟩,⟨Z647,Z1514,(R u106 Z2372 106),Z3756⟩,⟨Z817,Z1634,(R (R (R Z2699 u84 84) u114 114) u120 120),Z3965⟩⟩,⟨⟨⟨Z141,Z4093,Z141,Z141⟩,(R u21 Z1133 21),(R u101 Z1933 101),(R u57 Z3014 57)⟩,⟨Z496,(R (R Z1364 u28 28) u155 155),(R (R Z2194 u44 44) u171 171),Z3328⟩,⟨Z707,Z1537,(R u127 Z2416 127),Z3901⟩,⟨(R u20 Z894 20),(R u37 (R u1 Z1672 1) 37),Z2770,Z3990⟩⟩,⟨⟨⟨Z287,Z4127,Z287,Z287⟩,(R u85 Z1171 85),(R u101 Z1985 101),Z3105⟩,⟨Z531,Z1426,(R u108 (R u106 Z2265 106) 108),Z3517⟩,⟨Z769,Z1559,(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3924 u12 12)⟩,⟨Z962,Z1770,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4012⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
