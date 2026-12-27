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
private def s2743024 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100065222246416) (lf 57349) (lf 57349)) (lf 1351717) (lf 141300197728433) (lf 61029808136231)) (node (node (lf 109960357789828) (lf 15435874339) (lf 109960357789828) (lf 109960357789828)) (lf 1433647) (lf 876621) (lf 974947)) (node (node (lf 99516339626117) (lf 123158724870216) (lf 99516339626117) (lf 99516339626117)) (lf 9002857884217955877012) (lf 123709085524113) (lf 16980598971)) (node (lf 8117414157133615890572) (lf 106115557187765) (lf 16980353243) (lf 3309863))) (node (node (node (lf 2483101701) (lf 98966515908636) (lf 2483101701) (lf 2483101701)) (lf 6912532487) (lf 1728707) (lf 136904835915977)) (node (node (lf 9961593105864873598982) (lf 12080414772) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 16040583343) (lf 6241755205) (lf 2023651)) (node (node (lf 30238650327047) (lf 15033262176) (lf 30238650327047) (lf 30238650327047)) (lf 7010591510958326464662) (lf 1810581) (lf 9445872513900345000124)) (node (lf 122608365592727) (lf 7084401006900703232156) (lf 53332690001999) (lf 3309887))) (node (node (node (lf 1105927) (lf 98966650126366) (lf 1105927) (lf 1105927)) (lf 3221536776) (lf 56629748359175) (lf 7315693613)) (node (node (lf 97317584773263) (lf 136351656640566) (lf 97317584773263) (lf 97317584773263)) (lf 105564995961004) (lf 6376005711) (lf 16980582645)) (node (node (lf 1543675913) (lf 16913358972) (lf 1543675913) (lf 1543675913)) (lf 4094124083) (lf 2040023) (lf 17249050817)) (node (lf 2214830097) (lf 106115691405495) (lf 14967038111) (lf 3260747))) (node (node (node (lf 13355901063) (lf 12214255651) (lf 13355901063) (lf 13355901063)) (lf 4094042157) (lf 44535120453701) (lf 16040911023)) (node (node (lf 10403111059) (lf 14362894422) (lf 10403111059) (lf 10403111059)) (lf 1482805) (lf 1712209) (lf 2023655)) (node (lf 33537319477269) (lf 68723839311931) (lf 14967070875) (lf 3326211)) (node (lf 123708011454623) (lf 7084410014100092207262) (lf 15101304993) (lf 3342691)))) (node (node (node (node (lf 1106053) (lf 109960827043856) (lf 1106053) (lf 1106053)) (lf 6778429477) (lf 9445602264933595545776) (lf 531485236082032678)) (node (node (lf 86321394720901) (lf 1925283) (lf 86321394720901) (lf 86321394720901)) (lf 4228243495) (lf 1679555) (lf 1007699)) (node (node (lf 1237015) (lf 15772221512) (lf 1237015) (lf 1237015)) (lf 34638307581975) (lf 1728595) (lf 68727732019261)) (node (lf 3468132018089646800910) (lf 139100906021045) (lf 16980386013) (lf 3260715))) (node (node (node (lf 4630683653) (lf 13087506460) (lf 4630683653) (lf 4630683653)) (lf 100617059360903) (lf 55530236715013) (lf 1925227)) (node (node (lf 96217938927759) (lf 136351522422836) (lf 96217938927759) (lf 96217938927759)) (lf 4362477615) (lf 14832771277) (lf 2056403)) (node (node (lf 100615985488019) (lf 15435874404) (lf 100615985488019) (lf 100615985488019)) (lf 9076653869361651826838) (lf 52232641372183) (lf 17249034479)) (node (lf 8191210140627843104910) (lf 1564735) (lf 52232641437727) (lf 3195205))) (node (node (node (lf 4764803079) (lf 13087522846) (lf 4764803079) (lf 4764803079)) (lf 10994736881380318609442) (lf 98531217785703672605851654) (lf 68726792429613)) (node (node (lf 7674566190327676371080) (lf 109964048269376) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3691421747) (lf 7449862223) (lf 16980549813)) (node (lf 1476558856) (lf 8254906427) (lf 2040033) (lf 141304224751841)) (node (lf 53328528777233) (lf 106115691372703) (lf 53332690051153) (lf 3211601))) (node (node (node (lf 73735) (lf 548899) (lf 73735) (lf 73735)) (lf 7315365933) (lf 43985364631620) (lf 7449976881)) (node (node (lf 14161240211) (lf 1597540) (lf 14161240211) (lf 14161240211)) (lf 522450545680990244) (lf 5436448841) (lf 16577781943)) (node (lf 3394471143134332141580) (lf 35738221977629) (lf 1810525) (lf 3227925)) (node (lf 123708011454609) (lf 35738289143856) (lf 9445746397716005126304) (lf 3211631)))) (node (node (node (node (lf 1204359) (lf 126453501706256) (lf 1204359) (lf 1204359)) (lf 99517413499013) (lf 9445602263833815416992) (lf 131407143526599)) (node (node (lf 112710479126669) (lf 16912769148) (lf 112710479126669) (lf 112710479126669)) (lf 11879702695) (lf 1794255) (lf 679987)) (node (node (lf 2080563207) (lf 14362116182) (lf 2080563207) (lf 2080563207)) (lf 531454995955236886) (lf 1794259) (lf 563017031416119356)) (node (lf 87421577519247) (lf 139101174472885) (lf 16980353229) (lf 3227955))) (node (node (node (lf 11074084997) (lf 10469802012) (lf 11074084997) (lf 11074084997)) (lf 819750800901554310) (lf 13490495621) (lf 1007723)) (node (node (lf 113811198828687) (lf 13087719478) (lf 113811198828687) (lf 113811198828687)) (lf 4362477613) (lf 15906480325) (lf 1728691)) (node (node (lf 118208171532423) (lf 16912449636) (lf 118208171532423) (lf 118208171532423)) (lf 136902151184567) (lf 531472590289027094) (lf 1153058960071049438)) (node (lf 2214846493) (lf 35738356211743) (lf 123710025195679) (lf 3162439))) (node (node (node (lf 9597689991) (lf 10604019742) (lf 9597689991) (lf 9597689991)) (lf 1925293) (lf 127007083520135) (lf 130307833036972)) (node (node (lf 7674638256168252833928) (lf 126456722931776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3691405331) (lf 14027448463) (lf 8121147479)) (node (lf 87421711769747) (lf 12685107355) (lf 1794139) (lf 1157563659344150720)) (node (lf 6510092321) (lf 12953575583) (lf 53332622934096) (lf 3277149))) (node (node (node (lf 4899020805) (lf 13422362659) (lf 4899020805) (lf 4899020805)) (lf 15906250925) (lf 13490512069) (lf 7382859824)) (node (node (lf 3556941843) (lf 1925187) (lf 3556941843) (lf 3556941843)) (lf 103916265447603) (lf 5436416017) (lf 17249018041)) (node (lf 121506572230797) (lf 68723839311901) (lf 68725987057741) (lf 3244315)) (node (lf 303139) (lf 106115691421873) (lf 1053968771877191842) (lf 3252619)))) (node (node (node (node (lf 1597587) (lf 138548129792016) (lf 1597587) (lf 1597587)) (lf 3691372583) (lf 680003) (lf 8781695141208057757862)) (node (node (lf 918828891648401540) (lf 13087703092) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819226791) (lf 1053962173398220994) (lf 2007267)) (node (node (lf 5838659591) (lf 136353804124246) (lf 5838659591) (lf 5838659591)) (lf 101717107859607) (lf 1728709) (lf 141304224653533)) (node (lf 122606218076303) (lf 103915996946589) (lf 9298167940976811278492) (lf 3326269))) (node (node (node (lf 11074183301) (lf 136349911810076) (lf 11074183301) (lf 11074183301)) (lf 3288653833) (lf 47834058006599) (lf 2056427)) (node (node (lf 2951695242168969052168) (lf 12214632502) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 401425) (lf 15906480269) (lf 8121131061)) (node (node (lf 963857191810515078) (lf 138553901154406) (lf 963857191810515078) (lf 963857191810515078)) (lf 136352328261814) (lf 14430036119) (lf 1153056760510791870)) (node (lf 4362346527) (lf 11732417495893935570974) (lf 15101321375) (lf 3342663))) (node (node (node (lf 10134610055) (lf 136350046027806) (lf 10134610055) (lf 10134610055)) (lf 1925307) (lf 8486430125394151096454) (lf 7449927727)) (node (node (lf 5570207763) (lf 138551351017536) (lf 5570207763) (lf 5570207763)) (lf 12148170899) (lf 16040845519) (lf 7986667575)) (node (lf 981871590655615122) (lf 9224227824150620029082) (lf 6241869851) (lf 3227907)) (node (lf 106113677910173) (lf 105015642808479) (lf 53332488618016) (lf 3293535))) (node (node (node (lf 4899086345) (lf 15033172003) (lf 4899086345) (lf 4899086345)) (lf 12684992653) (lf 13490495625) (lf 1007733)) (node (node (lf 10182836931262867980292) (lf 16644595832) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 6936804533563976614036) (lf 114912858284177) (lf 8389615707)) (node (lf 8117288054694580748428) (lf 68723570745373) (lf 12839366271999406604316) (lf 3227941)) (node (lf 1351843) (lf 141300197744817) (lf 522476937181675556) (lf 86871082516496))))) (node (node (node (node (node (lf 155655) (lf 105562780467216) (lf 155655) (lf 155655)) (lf 3557138469) (lf 141300197695665) (lf 531485236082262086)) (node (node (lf 109960827576454) (lf 15436374118) (lf 109960827576454) (lf 109960827576454)) (lf 3288719399) (lf 876635) (lf 974931)) (node (node (lf 10537312389) (lf 13422592072) (lf 10537312389) (lf 10537312389)) (lf 9002857885867424645268) (lf 1008921229322191048) (lf 2056411)) (node (lf 1302559) (lf 106115557187741) (lf 14832853149) (lf 3162411))) (node (node (node (lf 4630585349) (lf 100066027552796) (lf 4630585349) (lf 4630585349)) (lf 56628540203047) (lf 1859779) (lf 16644907238)) (node (node (lf 87420906365063) (lf 126455917625396) (lf 87420906365063) (lf 87420906365063)) (lf 16040452239) (lf 7315497029) (lf 2023635)) (node (node (lf 47832447049751) (lf 15772418144) (lf 47832447049751) (lf 47832447049751)) (lf 9076653869361651925158) (lf 1098999269451923604) (lf 9445872513899808129212)) (node (lf 7010483411371519295630) (lf 9298023808194401697964) (lf 53332690001951) (lf 3326271))) (node (node (node (lf 1006706695) (lf 100066161770526) (lf 1006706695) (lf 1006706695)) (lf 3221520392) (lf 56630687948871) (lf 8389501005)) (node (node (lf 114908697043081) (lf 138550679928886) (lf 114908697043081) (lf 114908697043081)) (lf 105564995960976) (lf 7449747535) (lf 2040053)) (node (node (lf 2214780937) (lf 138555109113976) (lf 2214780937) (lf 2214780937)) (lf 8254890043) (lf 15101255881) (lf 17249018081)) (node (lf 4362346525) (lf 106115691405471) (lf 14966972575) (lf 3293515))) (node (node (node (lf 13356032135) (lf 12215148598) (lf 13356032135) (lf 13356032135)) (lf 7315267629) (lf 40136939708425) (lf 16040714415)) (node (node (lf 12013723795) (lf 15033172035) (lf 12013723795) (lf 12013723795)) (lf 29140480991253) (lf 53331750412361) (lf 2023639)) (node (lf 51129505521685) (lf 68723570860085) (lf 14698569883) (lf 3350935)) (node (lf 106113677893777) (lf 1581121) (lf 141302345474257) (lf 3178861)))) (node (node (node (node (lf 1204357) (lf 117657408552976) (lf 1204357) (lf 1204357)) (lf 6778298373) (lf 9445602264933595545760) (lf 131407277777063)) (node (node (lf 95117487743109) (lf 16643981347) (lf 95117487743109) (lf 95117487743109)) (lf 7449468967) (lf 1794253) (lf 1007667)) (node (node (lf 2080563219) (lf 136352864600136) (lf 2080563219) (lf 2080563219)) (lf 279253416822489110) (lf 6107619411) (lf 68727731888189)) (node (lf 105014166282395) (lf 139100906021021) (lf 15101304989) (lf 3309867))) (node (node (node (lf 4630814725) (lf 109961632350236) (lf 4630814725) (lf 4630814725)) (lf 127005875364007) (lf 11953832472922519257092) (lf 893035)) (node (node (lf 113810124972175) (lf 138550545711156) (lf 113810124972175) (lf 113810124972175)) (lf 401455) (lf 15906513101) (lf 2056371)) (node (node (lf 118208171532435) (lf 876644) (lf 118208171532435) (lf 118208171532435)) (lf 9076653868811560468630) (lf 531476438915366982) (lf 17249034431)) (node (lf 8191210140627843072142) (lf 35738356244535) (lf 12913153249393756454942) (lf 3227973))) (node (node (node (lf 2617434119) (lf 109961766567966) (lf 2617434119) (lf 2617434119)) (lf 1433773) (lf 98531217821735768159698950) (lf 110016824868412175078228012)) (node (node (lf 7674638247921714299016) (lf 117660629778496) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3959857203) (lf 14027448519) (lf 2007221)) (node (lf 2147663880) (lf 4501284810151336230938) (lf 2040009) (lf 141304224751809)) (node (lf 53330676293661) (lf 12953575607) (lf 53332690051105) (lf 3293521))) (node (node (node (lf 4899020807) (lf 1597475) (lf 4899020807) (lf 4899020807)) (lf 11879686309) (lf 40136872591368) (lf 7449747505)) (node (node (lf 7748434236364146507923) (lf 15435874371) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 522450545680990228) (lf 6510223437) (lf 16577650871)) (node (lf 86322065875085) (lf 68723839311925) (lf 68725987057755) (lf 3277077)) (node (lf 1008911880453079196) (lf 35738289143840) (lf 1859683) (lf 3285391)))) (node (node (node (node (lf 1335431) (lf 9664552976) (lf 1335431) (lf 1335431)) (lf 94569074278532) (lf 1597507) (lf 131407143297191)) (node (node (lf 95118293049477) (lf 100067638165556) (lf 95118293049477) (lf 95118293049477)) (lf 12819243183) (lf 1925327) (lf 4501537042519412064306)) (node (node (lf 3691241495) (lf 126458199326806) (lf 3691241495) (lf 3691241495)) (lf 531458844581478422) (lf 1728659) (lf 563017031415988284)) (node (lf 105014032031895) (lf 106115557073053) (lf 14832738461) (lf 3309875))) (node (node (node (lf 13221568645) (lf 126454307012636) (lf 13221568645) (lf 13221568645)) (lf 1035923583015338118) (lf 13758931077) (lf 1941739)) (node (node (lf 927837190414786694) (lf 109963377180726) (lf 927837190414786694) (lf 927837190414786694)) (lf 401453) (lf 13758931085) (lf 9224480056518695862450)) (node (node (lf 118209782210711) (lf 15435915366) (lf 118209782210711) (lf 118209782210711)) (lf 136902151184565) (lf 531476438915268630) (lf 1153058960071049406)) (node (lf 35736342749213) (lf 35738356146207) (lf 15101321431) (lf 3211591))) (node (node (node (lf 10134560903) (lf 126454441230366) (lf 10134560903) (lf 10134560903)) (lf 1532079) (lf 127008023109831) (lf 1135037413930401964)) (node (node (lf 1204243) (lf 12885778496) (lf 1204243) (lf 1204243)) (lf 92484965266054652776169490) (lf 14966972615) (lf 8121147447)) (node (lf 102815008792731) (lf 16845873339) (lf 6376104027) (lf 3162371)) (node (lf 53330676293649) (lf 105015911309471) (lf 436900847076114464) (lf 3293533))) (node (node (node (lf 4899020805) (lf 13423108168) (lf 4899020805) (lf 4899020805)) (lf 12684992677) (lf 15638012103) (lf 60480387940400)) (node (node (lf 1946329093) (lf 1597547) (lf 1946329093) (lf 1946329093)) (lf 103915996995749) (lf 6510223377) (lf 16712016057)) (node (lf 121508719730843) (lf 33538661785629) (lf 53332555702301) (lf 3178785)) (node (lf 319523) (lf 106115691421857) (lf 55531981545509) (lf 3187075)))) (node (node (node (node (lf 873787397950718084) (lf 86871887822876) (lf 873787397950718084) (lf 873787397950718084)) (lf 6912598055) (lf 811075) (lf 9076843046387410583718)) (node (node (lf 918828892453707908) (lf 109963242962996) (lf 918828892453707908) (lf 918828892453707908)) (lf 11745419407) (lf 1679437) (lf 2007251)) (node (node (lf 5838921751) (lf 138552827412566) (lf 5838921751) (lf 5838921751)) (lf 105015642841255) (lf 1728661) (lf 141304224522429)) (node (lf 122608365592731) (lf 139100905971885) (lf 1826911) (lf 3211583))) (node (node (node (lf 13221666949) (lf 138548935098396) (lf 13221666949) (lf 13221666949)) (lf 3288637449) (lf 56630151028807) (lf 1941613)) (node (node (lf 2951695242168969035784) (lf 126456051843126) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 4362477585) (lf 8707854109071898083468) (lf 8389566565)) (node (node (lf 963870386419851410) (lf 16643981419) (lf 963870386419851410) (lf 963870386419851410)) (lf 136352328261812) (lf 9076798001593970114710) (lf 1126035162746568894)) (node (lf 6509830175) (lf 11732417495893935505438) (lf 14967070935) (lf 3162443))) (node (node (node (lf 11208351879) (lf 138549069316126) (lf 11208351879) (lf 11208351879)) (lf 1053944579064430754) (lf 8486466154191170060422) (lf 7449731119)) (node (node (lf 10134659219) (lf 13422362691) (lf 10134659219) (lf 10134659219)) (lf 12550856883) (lf 14966972559) (lf 2040055)) (node (lf 981886983818403986) (lf 1548349) (lf 14967087323) (lf 3252619)) (node (lf 123705863954589) (lf 12819292335) (lf 15101321437) (lf 3318163))) (node (node (node (lf 598025) (lf 15033720928) (lf 598025) (lf 598025)) (lf 15906349229) (lf 8560226109437932765320) (lf 958547)) (node (node (lf 99516339626131) (lf 16912449603) (lf 99516339626131) (lf 99516339626131)) (lf 9002857885867424759972) (lf 123709085573265) (lf 8389615675)) (node (lf 8117414157133615939732) (lf 95507501207548606221221916) (lf 12839492372788972978204) (lf 3326245)) (node (lf 1368227) (lf 141300197744801) (lf 522473088689405988) (lf 9663963152))))) (node (node (node (node (node (lf 548883) (lf 9664225296) (lf 548883) (lf 548883)) (lf 6778363941) (lf 141300197630113) (lf 531485236082262054)) (node (node (lf 109960827576452) (lf 1925155) (lf 109960827576452) (lf 109960827576452)) (lf 4228259887) (lf 12175328519692063703106) (lf 974899)) (node (node (lf 12147990677) (lf 126457259802696) (lf 12147990677) (lf 12147990677)) (lf 1499191) (lf 1008921229322158224) (lf 2056379)) (node (lf 52231030448159) (lf 139101174472891) (lf 139103053766813) (lf 3195179))) (node (node (node (lf 2483134469) (lf 105563585773596) (lf 2483134469) (lf 2483134469)) (lf 56628540137479) (lf 1613893) (lf 15638249672)) (node (node (lf 96216999387271) (lf 12080472116) (lf 96216999387271) (lf 96216999387271)) (lf 8781505959783715618958) (lf 7315628109) (lf 2023603)) (node (node (lf 47832446984199) (lf 136354475212896) (lf 47832446984199) (lf 47832446984199)) (lf 9076653869361651925142) (lf 1761367) (lf 9335178535360133824700)) (node (lf 8191075032088930599054) (lf 9298023808194401632412) (lf 53332689936415) (lf 3350935))) (node (node (node (lf 1543577607) (lf 105563719991326) (lf 1543577607) (lf 1543577607)) (lf 483373) (lf 47834057990151) (lf 8389500973)) (node (node (lf 114910844559501) (lf 12885450816) (lf 114910844559501) (lf 114910844559501)) (lf 105564995944592) (lf 6375989319) (lf 16712114357)) (node (lf 2214764553) (lf 4228341811) (lf 16711950551) (lf 17249018049)) (node (lf 6509830173) (lf 12953575611) (lf 8265145767599913156766) (lf 3342667))) (node (node (node (lf 7305658333200028598407) (lf 12885426211) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094009381) (lf 44535120453641) (lf 1076488969238724782)) (node (node (lf 14161207443) (lf 15033983072) (lf 14161207443) (lf 14161207443)) (lf 33538661720085) (lf 5436465225) (lf 2023607)) (node (lf 51131384602653) (lf 68723570860061) (lf 16846119067) (lf 3211535)) (node (lf 123705863938193) (lf 35738356260913) (lf 123709890896033) (lf 3260781)))) (node (node (node (node (lf 1335429) (lf 123154966773776) (lf 1335429) (lf 1335429)) (lf 55528894275589) (lf 9445602264933595480224) (lf 135805324288167)) (node (node (lf 112709673787525) (lf 16644333688) (lf 112709673787525) (lf 112709673787525)) (lf 7449600047) (lf 1925325) (lf 811091)) (node (node (lf 3691175955) (lf 138551887888456) (lf 3691175955) (lf 3691175955)) (lf 531458844581576742) (lf 5839151123) (lf 68726792364093)) (node (lf 122606352326811) (lf 106115557138605) (lf 123709890863261) (lf 3326251))) (node (node (node (lf 9463472261) (lf 117658213859356) (lf 9463472261) (lf 9463472261)) (lf 127005338427527) (lf 11953940561512599404548) (lf 909419)) (node (node (lf 113811198713999) (lf 105565330604086) (lf 113811198713999) (lf 113811198713999)) (lf 4362477615) (lf 14027432077) (lf 1859795)) (node (node (lf 118209782145171) (lf 1925220) (lf 118209782145171) (lf 118209782145171)) (lf 106115288719541) (lf 423386199232135190) (lf 17249001711)) (node (lf 8191210140077751713934) (lf 35738356244511) (lf 12913148743045081579550) (lf 3293509))) (node (node (node (lf 4764917767) (lf 117658348077086) (lf 4764917767) (lf 4764917767)) (lf 1417379) (lf 127007486189767) (lf 139104127393965)) (node (node (lf 7674638256168252850316) (lf 123158187999296) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3557187603) (lf 14966989007) (lf 2023543)) (node (lf 2147647496) (lf 12819341499) (lf 16711950537) (lf 141304224555201)) (node (lf 4362346513) (lf 106115691307167) (lf 53332689952801) (lf 3178845))) (node (node (node (lf 4899020807) (lf 1335363) (lf 4899020807) (lf 4899020807)) (lf 12685025453) (lf 43985364631560) (lf 7315529777)) (node (node (lf 1220629) (lf 15436636262) (lf 1220629) (lf 1220629)) (lf 522446697188851732) (lf 53331750395921) (lf 2039929)) (node (lf 103914386186389) (lf 35738221912093) (lf 53332555816989) (lf 3326229)) (node (lf 1008911880453062800) (lf 35738289045536) (lf 6913040483) (lf 3309935)))) (node (node (node (node (lf 1597575) (lf 15771762704) (lf 1597575) (lf 1597575)) (lf 98967120789636) (lf 565315) (lf 9076870068535266394310)) (node (node (lf 112710479093893) (lf 105565196386356) (lf 112710479093893) (lf 112710479093893)) (lf 11879702671) (lf 1794243) (lf 2023669)) (node (node (lf 5838725143) (lf 14362173526) (lf 5838725143) (lf 5838725143)) (lf 105015777091751) (lf 14430134419) (lf 563017030879117372)) (node (lf 122606218076311) (lf 139101174472877) (lf 16980353181) (lf 3178813))) (node (node (node (lf 11074117765) (lf 10469859356) (lf 11074117765) (lf 11074117765)) (lf 3288653861) (lf 918844288368394372) (lf 1958123)) (node (node (lf 927837191354310790) (lf 117659958689846) (lf 927837191354310790) (lf 927837191354310790)) (lf 4362477613) (lf 15906611405) (lf 8389599349)) (node (node (lf 118209782145159) (lf 15772467302) (lf 118209782145159) (lf 118209782145159)) (lf 105565532897460) (lf 14967038151) (lf 1153058960070918334)) (node (lf 53328528793629) (lf 34638576148511) (lf 15101321423) (lf 3227975))) (node (node (node (lf 11208302727) (lf 10604077086) (lf 11208302727) (lf 11208302727)) (lf 1925295) (lf 127008023044231) (lf 1957999)) (node (node (lf 1543675923) (lf 15772155968) (lf 1543675923) (lf 1543675923)) (lf 12282405043) (lf 16040714439) (lf 7986798679)) (node (lf 120407194837147) (lf 12550824091) (lf 6241869907) (lf 3187075)) (node (lf 87046201075363972919820304) (lf 12819325111) (lf 53332622934048) (lf 3342685))) (node (node (node (lf 139273) (lf 14362001443) (lf 139273) (lf 139273)) (lf 11611185293) (lf 14027399365) (lf 7382630448)) (node (node (lf 3557007381) (lf 1925315) (lf 3557007381) (lf 3557007381)) (lf 103916265447589) (lf 101553310987325458780586000) (lf 9445854497302812360888)) (node (lf 103914386137229) (lf 68723570810925) (lf 68725987057693) (lf 3211553)) (node (lf 417827) (lf 106115691389105) (lf 59930162274341) (lf 3219847)))) (node (node (node (node (lf 1089541) (lf 10469269532) (lf 1089541) (lf 1089541)) (lf 3691307015) (lf 1614019) (lf 9076870068535266164902)) (node (node (lf 1171471) (lf 117659824472116) (lf 1171471) (lf 1171471)) (lf 16040452263) (lf 5436448837) (lf 2007219)) (node (node (lf 30238650327059) (lf 15033204832) (lf 30238650327059) (lf 30238650327059)) (lf 100617327796375) (lf 1810629) (lf 9445872513900345131228)) (node (lf 105014031999119) (lf 139100905971869) (lf 53332690034775) (lf 3244351))) (node (node (node (lf 13221798021) (lf 10603487262) (lf 13221798021) (lf 13221798021)) (lf 3221536804) (lf 56630687899719) (lf 8389501029)) (node (node (lf 88520417992845) (lf 12214689846) (lf 88520417992845) (lf 88520417992845)) (lf 106114751783057) (lf 1695823) (lf 8389566517)) (node (node (lf 963870385950048390) (lf 16644923512) (lf 963870385950048390) (lf 963870385950048390)) (lf 1531963) (lf 1843415) (lf 17249050873)) (node (lf 53328528793617) (lf 11732417495893667069982) (lf 14967070879) (lf 3195211))) (node (node (node (lf 13355835527) (lf 12080021539) (lf 13355835527) (lf 13355835527)) (lf 1417261) (lf 8486466157489704943750) (lf 13503516619794991923246)) (node (node (lf 10403094675) (lf 13423370312) (lf 10403094675) (lf 10403094675)) (lf 12282388627) (lf 16040714383) (lf 16712130791)) (node (lf 981886983952621714) (lf 35738222026805) (lf 16846135515) (lf 3260675)) (node (lf 106113677910161) (lf 12819292319) (lf 15101305041) (lf 3228003))) (node (node (node (lf 110510650499207) (lf 819235) (lf 110510650499207) (lf 110510650499207)) (lf 15906218125) (lf 647245) (lf 958515)) (node (node (lf 10537312403) (lf 16913031292) (lf 10537312403) (lf 10537312403)) (lf 9002857885867424759956) (lf 114912724066449) (lf 2072827)) (node (lf 8117414157133615939724) (lf 95509714830349899919622172) (lf 15101305051) (lf 3211559)) (node (lf 1466531) (lf 106115557171361) (lf 522476937181429796) (lf 10939924496))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13087408144) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3557072901) (lf 7121298999747529801888) (lf 531481387455791142)) (node (node (lf 1155085) (lf 1335403) (lf 1155085) (lf 1155085)) (lf 7449485359) (lf 1695949) (lf 1007715)) (node (node (lf 12147925125) (lf 13422649416) (lf 12147925125) (lf 12147925125)) (lf 34638307680279) (lf 1008921229187940496) (lf 2072701)) (node (lf 52231030431767) (lf 103916399665309) (lf 15101305037) (lf 3244331))) (node (node (node (lf 2483200005) (lf 10469531676) (lf 2483200005) (lf 2483200005)) (lf 88859811120685952352403462) (lf 55530505183301) (lf 16644907208)) (node (node (lf 113809185431687) (lf 15772057652) (lf 113809185431687) (lf 113809185431687)) (lf 1450033) (lf 14027432133) (lf 2056419)) (node (node (lf 84023517546408279781031942) (lf 138553498501216) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 9076626847213796245654) (lf 52232641470535) (lf 9445872510601273245884)) (node (lf 8191210140627843104918) (lf 9298010295745849426076) (lf 52232909938719) (lf 3178821))) (node (node (node (lf 2617319431) (lf 10603749406) (lf 2617319431) (lf 2617319431)) (lf 483375) (lf 56630687883271) (lf 68726792429645)) (node (node (lf 6493974569610265067656) (lf 13087801408) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1466419) (lf 7449731143) (lf 2072821)) (node (lf 2147663892) (lf 4228341787) (lf 1843401) (lf 17248821441)) (node (lf 35736342732817) (lf 106115691372719) (lf 1843297) (lf 3178833))) (node (node (node (lf 1122313) (lf 12886237248) (lf 1122313) (lf 1122313)) (lf 7315234853) (lf 44535120437257) (lf 7449976913)) (node (node (lf 12013756563) (lf 819267) (lf 12013756563) (lf 12013756563)) (lf 270245118056103956) (lf 6510223439) (lf 16577781975)) (node (lf 51131384569877) (lf 35738221977645) (lf 9224371956933029675162) (lf 3195157)) (node (lf 123708011454621) (lf 35738356260897) (lf 17248821457) (lf 3309933)))) (node (node (node (node (lf 1597573) (lf 9664495632) (lf 1597573) (lf 1597573)) (lf 88255274414894044026257412) (lf 9445602264933327044768) (lf 128108608413863)) (node (node (lf 95118293082253) (lf 16912449571) (lf 95118293082253) (lf 95118293082253)) (lf 4058562945784431820814) (lf 1695939) (lf 811059)) (node (node (lf 5838659603) (lf 123159664394326) (lf 5838659603) (lf 5838659603)) (lf 531458844581576726) (lf 1761491) (lf 563017031416119388)) (node (lf 122606352326807) (lf 106115557138589) (lf 139103322218653) (lf 3195187))) (node (node (node (lf 10000343173) (lf 123155772080156) (lf 10000343173) (lf 10000343173)) (lf 127005875298439) (lf 13758963909) (lf 876643)) (node (node (lf 96217938911367) (lf 12214362166) (lf 96217938911367) (lf 96217938911367)) (lf 3288719377) (lf 14832738501) (lf 1859763)) (node (node (lf 100615985488007) (lf 16643981412) (lf 100615985488007) (lf 100615985488007)) (lf 136901614297269) (lf 531476438915366934) (lf 17248936159)) (node (lf 1318945) (lf 35738356211759) (lf 15101321435) (lf 3342661))) (node (node (node (lf 4765048839) (lf 123155906297886) (lf 4765048839) (lf 4765048839)) (lf 1532077) (lf 127008023060679) (lf 138554371817644)) (node (node (lf 7674638256168252850312) (lf 12885721152) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3959873587) (lf 16040730831) (lf 8121147495)) (node (lf 10404369013426501148690) (lf 12685107379) (lf 136354475983048) (lf 141303956119745)) (node (lf 6509830161) (lf 12953575599) (lf 53332555735073) (lf 3244381))) (node (node (node (lf 73733) (lf 1597603) (lf 73733) (lf 73733)) (lf 11879686285) (lf 43985364615176) (lf 7382859856)) (node (node (lf 1946329107) (lf 876611) (lf 1946329107) (lf 1946329107)) (lf 522450545680875540) (lf 6510223433) (lf 17249018089)) (node (lf 103914386186381) (lf 68723839311917) (lf 68725718605853) (lf 3277079)) (node (lf 1335331) (lf 35738154827808) (lf 106993846205060452603936802) (lf 3342703)))) (node (node (node (node (lf 1335443) (lf 136349106503696) (lf 1335443) (lf 1335443)) (lf 1368103) (lf 581699) (lf 9076870068535266394278)) (node (node (lf 112711552966797) (lf 12080144436) (lf 112711552966797) (lf 112711552966797)) (lf 16040468655) (lf 1925339) (lf 2056437)) (node (node (lf 3691175943) (lf 15772336214) (lf 3691175943) (lf 3691175943)) (lf 105015777091735) (lf 1810643) (lf 563013732344234044)) (node (lf 105014032031887) (lf 139101174472861) (lf 139103053652125) (lf 3277117))) (node (node (node (lf 13221601413) (lf 15771861020) (lf 13221601413) (lf 13221601413)) (lf 2617548809) (lf 1630279) (lf 1925347)) (node (node (lf 1187857) (lf 123157516910646) (lf 1187857) (lf 1187857)) (lf 532529) (lf 14832738445) (lf 8121131109)) (node (node (lf 819742003734659206) (lf 136354877866086) (lf 819742003734659206) (lf 819742003734659206)) (lf 136351858475188) (lf 14967038103) (lf 1153058959534047422)) (node (lf 2214846481) (lf 34638307647519) (lf 123710025097375) (lf 3293511))) (node (node (node (lf 13355786375) (lf 15771877406) (lf 13355786375) (lf 13355786375)) (lf 1532067) (lf 7896134315035445444742) (lf 7449927759)) (node (node (lf 3422724115) (lf 136352327729216) (lf 3422724115) (lf 3422724115)) (lf 12550840499) (lf 13893165199) (lf 7986798647)) (node (lf 102814874558611) (lf 16845856923) (lf 8255152219) (lf 3195139)) (node (lf 88521357631633) (lf 12819325087) (lf 53332622835744) (lf 3211615))) (node (node (node (lf 4899086345) (lf 14362632278) (lf 4899086345) (lf 4899086345)) (lf 15906218149) (lf 15638012101) (lf 7248412720)) (node (node (lf 3556941829) (lf 16643981379) (lf 3556941829) (lf 3556941829)) (lf 103916265447573) (lf 123709085573321) (lf 2056315)) (node (lf 6936696433977169445004) (lf 68723570810909) (lf 68725718491165) (lf 3244321)) (node (lf 811043) (lf 106115691389089) (lf 522476937181675588) (lf 85771570872336)))) (node (node (node (node (lf 1409359877) (lf 10940022812) (lf 1409359877) (lf 1409359877)) (lf 6912663591) (lf 1630403) (lf 9076870067985174806694)) (node (node (lf 9961593097067841052678) (lf 123157382692916) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 12819226767) (lf 6241787981) (lf 2056439)) (node (node (lf 47832446984211) (lf 126458870415456) (lf 47832446984211) (lf 47832446984211)) (lf 105015642742935) (lf 2007261) (lf 9445872513900345131196)) (node (lf 122606218043535) (lf 139100905906333) (lf 53332690034719) (lf 3277119))) (node (node (node (lf 7231862348606289805445) (lf 10940039198) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 2550431752) (lf 47833655336967) (lf 7315693645)) (node (node (lf 97316511015053) (lf 15772074038) (lf 97316511015053) (lf 97316511015053)) (lf 106114751766673) (lf 5436465223) (lf 7852564533)) (node (node (lf 2214780949) (lf 16912449643) (lf 2214780949) (lf 2214780949)) (lf 4228358203) (lf 1761481) (lf 17249050849)) (node (lf 53330676293663) (lf 11732412989545260630046) (lf 14967038159) (lf 3244363))) (node (node (node (lf 11208417415) (lf 12080930868) (lf 11208417415) (lf 11208417415)) (lf 3288703013) (lf 1646665) (lf 16040911055)) (node (node (lf 12013707411) (lf 14362001475) (lf 12013707411) (lf 12013707411)) (lf 6863008549520194945170) (lf 8781650092566125265038) (lf 16712130743)) (node (lf 1286173) (lf 35738222026781) (lf 14832853147) (lf 3293443)) (node (lf 123705863954577) (lf 12819226783) (lf 17248821469) (lf 3309923))) (node (node (node (lf 110510650499205) (lf 1335396) (lf 110510650499205) (lf 110510650499205)) (lf 8707709976289488437388) (lf 745549) (lf 1007735)) (node (node (lf 12147925139) (lf 117661166649416) (lf 12147925139) (lf 12147925139)) (lf 9002839869819446395028) (lf 123709085556881) (lf 16980599003)) (node (lf 8117414155484147122316) (lf 95509714816837451367415836) (lf 123709890977949) (lf 3227943)) (node (lf 1859747) (lf 141300197728441) (lf 1892455) (lf 98965710602256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20e24a2c43d0a55 0xd6c1b487250b2a 0xc843528328928f 0xbe434e83028643) (w 0xca616a832485f3 0x2526139827502ed 0x252e1e283cf04b5 0x14b629986830a59)) (q (w 0x1c8a04cc4b30131 0x14b2299c7270d2e 0x1a3c18846838b46 0x10f429647238c0e) (w 0x1a403780068e4f 0x1a943578616929b 0x6041a8815c929f 0x1a44297495182f2))) (q (q (w 0xb2418749538d0a 0x1c724abc12312ab 0x256e36389598dfa 0x25760a880fb02ed) (w 0x56a4afc0f505d5 0x1a0a4b0c2dd05b6 0x1cf44ac4683822a 0x22a445589598d82)) (q (w 0x1d2c3a488cc92c7 0x249c3a788d88e93 0xf3412d474f8e92 0x17b430149658786) (w 0x25a62a5889a92cf 0x152c464496b9152 0x1d04390496d91ae 0x78446b496f8dfa)))) (q (q (q (w 0x23624b8c92510b2 0x1ef24b9c7450e7a 0x1fac3f249758fea 0x25de37e87208fcb) (w 0x25e61c886c912dd 0x1cfc37e839b0e41 0x250c3a088d692f7 0xf74190497d92e6)) (q (w 0x260634685fa92ff 0x260e37283dd0649 0x1bf438f4985915a 0x262639f8976930f) (w 0xbb24c5c6a505f9 0x18ec392498d8592 0x19f4173498f8ad2 0x1f6c3e142e785de))) (q (q (w 0xbbe12484850f16 0x264607f82d905f9 0x1c824c9c0ff0035 0x1d8c3c649958722) (w 0x1b94192478d8492 0x26661e881aa932f 0x1c824cdc68f0bf5 0x96a4cec39d0d92)) (q (w 0xea41f6499f8e02 0x263635c898c9343 0x6a4d1c26b04b5 0x96a47cc88d11f2) (w 0x1ac429143d587aa 0x1cf437a49a58602 0x18ec29949a78db6 0x26ae16383269353))))) (q (q (q (q (w 0x26223c5c78b0491 0x26724d6c6c70b12 0x16e44cc49af8b1e 0x1a5c39a499983c2) (w 0x20fc424801a9363 0x15d41bb87129093 0x41c4c949b38d7a 0x26d610482e69327)) (q (w 0xba24dbc2b707dd 0xaec1f749b98412 0x26f631e87109377 0x26fe18a82990461) (w 0x1bf439849c18e72 0x1e1c3f887589387 0xe6c12d49c5800e 0x27262b48522938f))) (q (q (w 0x25824e3c389138d 0xc940d581ad03ae 0x272e16482e8835b 0x18f44e6c2b70ced) (w 0x27463f887be939f 0x273a4e9c6870bf1 0xb5417f49cf89de 0x275e164830c93ab)) (q (w 0x27661c5839f04b5 0x1d824edc2090bf5 0x82411e47618ec6 0x277616d825a8ec7) (w 0x27024efc4ef0bb1 0x1bd42a5845709a6 0x18c0fd841f0d86 0x1a5c29a87309383)))) (q (q (q (w 0x14d439c49e18dea 0x7ec4e089e1137e 0x166c296453580c6 0xadc1b583ee937f) (w 0x184c29a49c183a2 0x255a29ac6dd0c1e 0xadc1f649578db2 0x278e382825a93c3)) (q (w 0x1c424f2c2c90621 0x4540a549e78c8a 0x20140eb882693d3 0x27b615b824093d7) (w 0xe4c4b249ef80f6 0x27c60ec8411081e 0x175a4f9c1090295 0x1b0c37a49f589e6))) (q (q (w 0x1d6c3ac800693ef 0x27ee0ec81aa93f3 0x240a4fec153034d 0x1d40a549ff8c7a) (w 0x280e03d846a9403 0xc92502c07b1055 0x27760fd822b13ba 0x11b2503c2d505f5)) (q (w 0x5f2504c07b09de 0x27141244a0b82a6 0x275619789d4938b 0x27b603d89ed1129) (w 0x922506c4ef08d1 0x1a3c18647878f0e 0x284634385f6941f 0x96a3dfc7bf0909)))))) (q (q (q (q (q (w 0xe1c12d4a138702 0x23544128a158732 0x286639e8930942f 0x16f450dc1550acd) (w 0xadc3b14a1d8e06 0x288650488c8943f 0xbf2511c03905f9 0x39c16f4a2584e6)) (q (w 0x13bc279880881cf 0x28a64f788ac944f 0x2532515c32f140d 0xca23acc75b0eb2) (w 0x714412475b865e 0x1d4c003494d83a2 0x5440d347538eaa 0x28b608d85308eab))) (q (q (w 0xf2c3994a2f8db2 0x278e31c89e29463 0x233a519c1170295 0x6ec4f44a358412) (w 0x28de37e873293d3 0xc2e18986850615 0xcc445a43138752 0x45442146859196)) (q (w 0x28ee0ee880a9473 0x28da51ec54b08ad 0x28fe36e86130532 0x28da520c0710299) (w 0x7ec51f8231062a 0x1b0430786f500c6 0x23fa51fc6dd0c26 0x28fa521c8cb13de)))) (q (q (q (w 0x1a441884a3f8e7a 0x1bc439c4a458a62 0x115c26986130dba 0x152c14c8063083e) (w 0x46c36c8a44948f 0x1bd43a28a439486 0x85c36e8437148e 0x183e2a586c50c1e)) (q (w 0x22cc29a87451451 0x152c11582170c1e 0xd3439d460f8a82 0x124c269825b06a6) (w 0x9cc2a0854b08ae 0xcbc16a89d505fa 0x107c4c9860f0462 0x184c03181fb0dba))) (q (q (w 0x7441f7460f8d8a 0x291e1ee873a9327 0x8fa524c0f70299 0x5440bd4a4b8412) (w 0x18c20f8a3c949b 0xbac3458712949f 0x113451488b294a3 0x15045274a29842e)) (q (w 0x28a63a28a2914a7 0x114c10b84371485 0x28a65148a53089a 0x290e22689ef1219) (w 0x1762514c7451451 0x3d40a34a558ad2 0x296608a884a94af 0x10dc529844d1441))))) (q (q (q (q (w 0x85c5214a218e8a 0x28fe5298a3f1442 0xc92521c23b05cd 0x27fa529c6ab0e56) (w 0x744388814b00f6 0xdac35e81090dee 0x296c3788a5294b7 0x28a436e8a4f089a)) (q (w 0x28a62a08a21147e 0x1cec527c3a907d5 0x1ec5254a5383a2 0x144c16e86b294b7) (w 0xdac5148a5294bb 0x134c30986dd147e 0x3f40a880ea9453 0x294e28982dd147f))) (q (q (w 0xf8c51489ed1135 0x2884226860f042e 0x27b61eb873a8c1f 0x28f2307c60f0a69) (w 0x183c510c41f0a82 0x12b4281460f80c6 0x5ea514c0cf018e 0x3740d24a3d82aa)) (q (w 0x297e1d889d681bb 0x1c3a530c1b50ba9 0xdd43884a638c7a 0x25d43eb4a658c8a) (w 0xe8a2d6c5ad090a 0x1c144f6497586a2 0x2ce14d80b293db 0xe92509c38d1425)))) (q (q (q (w 0x7ec1184a6784e6 0x1b1419786f494d3 0x29b631d867094d7 0x2404537c07b0481) (w 0x233415b8217089a 0x183c29a87430e8a 0xfba29ac0631442 0x28861b887438386)) (q (w 0xbb4538c68f0bf1 0x29d614d80b494e7 0x29de00b80130271 0x14c453cc68d0c05) (w 0x102c15e8a1294f7 0xafc4a54a7d881e 0xbea53fc40b0822 0x9c438f86ab04d6))) (q (q (w 0x2a0e278846c9503 0x4e2542c0b10351 0x4ea543c00b0012 0x9cc17e82d905aa) (w 0x29dc10a82130d8a 0x23c0c0413b950e 0x29de330825a84e7 0x288e16a8a231455)) (q (w 0x2a2603d80751011 0x2a2e1c889411425 0x2a361c1839304b5 0x2112547c5b90e69) (w 0x1fd43d44985930a 0x4544c247a98f92 0x84c17d47c98212 0xbe24c2c24f05ae))))))) (q (q (q (q (q (q (w 0xe447c4a918402 0xb5417e8a0701b6 0x2a5634686069527 0x2a3254bc55f02b5) (w 0x2a662078411078e 0x189254dc63b0e3d 0x10dc30f4a9d88be 0x1ccc3058322953f)) (q (w 0xd345334aa18796 0x11ba533c2ff05fa 0x103a551c07909e2 0xe3450989650522) (w 0x104415f8964954b 0x2a41524aa78816 0x284c5528965057a 0xc8a552caa7071a))) (q (q (w 0x2a542984aa98456 0x2aae1e0825a952b 0xc8a556c15306b1 0x17ea557c6e50796) (w 0xc417c4ab1884a 0x17c118402f805e 0x268a118c299063e 0xc0c16b89a38526)) (q (w 0x1cca181c41105fa 0x10942374ab38d4e 0x1a6435782fe956b 0x2ae625c809a956f) (w 0x284a3b0c761000d 0x2aee208840f078e 0x182255ec501019d 0x25044a54abf887a)))) (q (q (q (w 0x2b0e05481aa9583 0xe921eac3db07a9 0x19543994ac584a6 0x2b2614e8322958f) (w 0x1b9437e83db0e66 0xca414c83269597 0x17b43024acd85aa 0x2b463748aa8959f)) (q (w 0x200a512ca2505fd 0xd6c5484ad38572 0x2b5627886769523 0x181a56bc0350301) (w 0x1b5421e8ad98bda 0xf2c372832895b7 0x2b7605584de8653 0x2b7e16a8acb138d))) (q (q (w 0x2042570c2b91031 0x16c0634ae38572 0xae44044ae580aa 0x2ba602f832295cf) (w 0x2bae0fd81fd155d 0x96a576c29713c5 0xe9a577c395070a 0x28da1d3c24b04a6)) (q (w 0x1cca578caef052e 0xdc44154af38d56 0xea439a4af5921a 0x2bde34586f7061e) (w 0x274624289d10f55 0x278c12d83d70e69 0x1aac319871e95f3 0xe4420582fd0606))))) (q (q (q (q (w 0x1cdc34f87388607 0xd413a82128e6f 0x26601b80988e73 0x2ca53ac05b14e9) (w 0x7ec11840b380b6 0x1ce60fc87388463 0x117216fc1fd05bd 0x18d4332445d883e)) (q (w 0x116620f84588ccb 0x115a2f8c4230be1 0x107421a4457883e 0x8ce0fd8232886b) (w 0x194222dc41f08b5 0x18cc32946518c66 0x193e319864e8ca7 0x852109c1f90425))) (q (q (w 0x1b14515421583f2 0x1d6e36f875a9457 0x39a4eac6c513a9 0x1b7c53540e786aa) (w 0xca6196832886ab 0x192a4d1c1f91345 0x7cc113464b8c56 0xb4e0fa82d2844f)) (q (w 0x112a216c4150859 0x105c224444b882e 0x10ae20a842a8893 0x17ba32ec62d0cb9) (w 0x7c410745ef8c5e 0x25ee364897a841f 0x288a50bc867142d 0x1b544a24a23865e)))) (q (q (q (w 0x29ae35f89da928b 0x2772540c39b1501 0x46c3e449dd8dd2 0x261612b89848f93) (w 0x251a553c1dd154d 0x15d453049478d8e 0x2bc62008af094c3 0x2a92550c6e51541)) (q (w 0x19fc57b4aa583ba 0x1d7e3af800695ef 0x1a3abc757000d 0x1e0c12440078eba) (w 0x1e0e3c282488ebb 0xb4a124c7890491 0x1e3c16947858f22 0xb4e3c982d28f13))) (q (q (w 0x12123c7c7bb0909 0x1f0424247918f7a 0x1eee3e184848f27 0x17ba242c7c50909) (w 0x1f842f747bd8fba 0x17be3ef85ee8f83 0x1d723d8c7f30f61 0x1fcc3c7475d8fe6)) (q (w 0x1d9e3fa87668f1f 0x1e0a3abc7f50ead 0x1fd43c447838fea 0x1e463fa87908f13) (w 0x1de23b4c7f10ed1 0x1fc43bf47798fe2 0x1eae3f887aa8eff 0x1e123dac7f10f69)))))) (q (q (q (q (q (w 0x1fc43de47858fe2 0x1e3f580068f7b 0x1e4a124c7eb0491 0x1f6c3d647938fd6) (w 0x1ede3ed87b68f5b 0x1f4a3e1c7db0f95 0x1f6c3ec47c58fb6 0x1d7e3ed875e8f97)) (q (w 0x1e8a3ddc7db0f75 0x1e943bd47a38f4a 0x1db63d2876c8ef7 0x6a3ccc7a50f31) (w 0x123c00d47a591ea 0x1086210801a891f 0x6a20ec41d0035 0x23cc00d47d390d6))) (q (q (w 0x104e209801a8fb3 0x6a20fc41f0035 0x122400d44238846 0x125624a801a8913) (w 0x6a3edc8e90035 0x231c00d47dd91ba 0x1f8647e801a8fbf 0x6a3f5c8e10035)) (q (w 0x23b400d47f19162 0x1fd6472801a8fe7 0x6a435c8990035 0x20a400d4807900e) (w 0x6600c84988037 0x1262414c86f0931 0x5424c400f801e 0x12664448828802b)))) (q (q (q (w 0x17c23d2c8890f49 0x7f407345f183fe 0x1f4e0f787d281cf 0x104a3ecc8870fb1) (w 0x7fc211441390da 0x20a63628a228847 0x17ba3e0c1f70f81 0x7dc3de45ef83ee)) (q (w 0x1f6e43f87da8f7b 0x1f7a3eec8730fb9 0x22443f047df90ce 0x1fae43b87ea8fc3) (w 0x1fca3f8c8630fe1 0x21ec3fa47f39106 0x21ae42f886a8feb 0x6a3fec7fd100d))) (q (q (w 0x1b24540401b903e 0x21be4ee8320900f 0x2bc244cc6bf1371 0x82453948b187e2) (w 0x237610485fc918f 0x2386104899b05d1 0x239616682cb1389 0x23a617382eb040e)) (q (w 0xbfc51280310425 0x238635f88e091db 0x3c00a801911f1 0x29c417448f3927a) (w 0x23f635e89bc91eb 0x27761d88123061d 0x524dec6bb1379 0x1c82511c5af0b6a))))) (q (q (q (q (w 0x29ce3288a7184f6 0x2b52540c2c905d5 0x228a578c2bb0c7a 0xf8257dc89b087a) (w 0x1bf44e187350542 0x143421f89f887c3 0x1eea57ec52f0a5a 0xfb257fc5a90b4e)) (q (w 0x29cc38e4b018576 0x1ad435b893094e7 0x212c1d888b29607 0x1adc35c88a0960b) (w 0x2c2603a8242960f 0x2c22576c26d15d9 0xf3c2074b098572 0x2aaa458caef1162))) (q (q (w 0x104420582bd057e 0x2c2e21285229557 0x2262458c8b10815 0x277a47ec8fd0d16) (w 0xa7c0634b0d83a2 0xe417d4b0f8526 0x26164c282d71623 0x102c403829304b6)) (q (w 0x10aa181c3030822 0x1ce40c048078f4e 0x41458ac2f91627 0x17e4343870e962f) (w 0x13bc2374b198d76 0x2c7613b86509637 0x2c7258fc1d1136d 0x1c7c39082fb096a)))) (q (q (q (w 0x14ea590c69f0d4a 0x9c44cf4b238b36 0x27124cfc5330e42 0x1cd2592c21b0442) (w 0x19543384b278dfa 0xc0a595c63b1653 0x84a181c3910d92 0xbf401c8b2d84ee)) (q (w 0x14cc39086ab05f6 0xb5c4c282fc965f 0xafc15e825a930b 0x2cce03380d09663) (w 0x121259ac10d13f1 0x1c9259bc4e709d6 0x24418086510d56 0x2ce60c08739011e))) (q (q (w 0x18fc3374b3b8d92 0x2cfe11c830a967b 0x3cc0a64b418292 0x2d1610f8ace9687) (w 0x263e2ec898f0ced 0x15b45a3c59f0ba9 0x1e543cd837f077e 0x1e343ae8783166e)) (q (w 0xb5c5564b49867e 0x52c18482409697 0x19542cd8730969b 0x15a433885d5169f) (w 0x1bf44c387210c76 0xb3c4e24b518dc6 0x1384599814a96a7 0x18b43384b338226)))))))) (q (q (q (q (q (q (q (w 0x7c411e4b558c56 0x4ac0754b5783e6 0x3ec0a882d90a2a 0x24f459888168a2b) (w 0x218c5984b59911a 0x1f6a5adc801117e 0x203a5aec0890a2a 0x1dba5afc85103ba)) (q (w 0x208a093c127000e 0x192a3b7c80103c6 0x1d823f3c7bb0fce 0xc3a5b0c06f00d2) (w 0x1e343b082cf021a 0x82c102821d0432 0xc3a5b1c2430482 0x2d9e0868b6585a2))) (q (q (w 0x2d865b38b6116c5 0x4cc5b1c3c90649 0x2da637582d5065a 0x26a25b5c6e3164d) (w 0x2db62ec86770ad2 0x239c2fb863b130d 0xef25b7c4150836 0x210a1dcc3b9048e)) (q (w 0x281a1dec3cb07a2 0x12d43284b71865a 0x23ca5bac71f16e7 0x28dc5b584d90b76) (w 0x1a441874b778dc6 0x2dee380872096f3 0x1e5a5bec0ab0199 0x6aa5bfc37f0492)))) (q (q (q (w 0x9f404c4b818146 0x1c940c085231676 0x2e0e3648595020a 0x4140c087390601) (w 0x2cea5c2c6c90b2a 0x1fe459dc595020a 0x2cec4164b879036 0xf445b54b899016)) (q (w 0x2e1c5c5c7410b82 0x6bc0e281cf0376 0x253459d8802970f 0x2e1c0e781d1035e) (w 0x6bc0e281cf1712 0x2e143558b829677 0x1e003876a9707 0x17dc2fc820b0855))) (q (q (w 0x1d045a8476b8d6e 0x20925a8cb3b0d92 0x10d25c2c80303ae 0x14fc4154b87807a) (w 0x1bf44c784ef171b 0x2e3e2878b830d92 0x51a5c8c53f1191 0x1e1a5c9c10d01de)) (q (w 0xeac1d78b4d0eb2 0x2d5c1f7836d07da 0x2e4e5c887599726 0x1acc29d86110be1) (w 0x14fc45982d50266 0xfb41d4873b0c6a 0x143c2e086119722 0x2e565aa8b930dc6))))) (q (q (q (q (w 0x2d241d9853f1095 0x2d545ab870705c2 0x2e5e364898f09de 0x2e441f7836d07da) (w 0x2d545c78b93172a 0x1bf44c784ef16a2 0x2dfa5c7c6c91676 0x1cec32a867104d2)) (q (w 0xfbc1d583af0752 0x2d542e08b8507da 0x12c45c34b7f8dc6 0x1c9429182f90a7e) (w 0x2dfc0f58595020a 0x1c1c17083050672 0x2dfe37e850f0d92 0x18ec39285951719))) (q (q (w 0xea439d86550ce2 0x1bf42e08b8507da 0x9743284b878dc6 0x1c942918b970962) (w 0x165408283ed07de 0x2dfc5c381eb1722 0x13bc2878b570b8e 0x1b2437e898f09e6)) (q (w 0x2e1e10f860696ff 0x7ac2e08b930c21 0x13bc5c78b7f02be 0x2d4437e86e3131e) (w 0x2d5459d86c90b8e 0x41c20946118a1e 0x14fc46d4b5181fe 0x184630884171412)))) (q (q (q (w 0x2d84426859f166d 0x166c39b83a907a2 0x15a433885d50caa 0x261c5b687210c76) (w 0x2cec36487410dfa 0x244446f8b5516ae 0x75c4054b618da6 0x20b442680751712)) (q (w 0xfb43ac83b1169a 0x2d5459d8b611196 0x1484392475991be 0x424193869f16c3) (w 0x8f413b8147042e 0x80401c821301da 0x2cec3648a0705fa 0x18443ac88b505aa))) (q (q (w 0x18ec5b083008073 0xa3411e86710402 0x187a5b0c6c90512 0x244c195813908a2) (w 0x17b40eb821714ba 0x2e2411e86550bd6 0x99433885f9105a 0x2d845a4826906da)) (q (w 0x13bc27988ff1016 0xea437e86e5131e 0xcb446583ed07de 0x1d6445a82d50072) (w 0x184446f89110d6e 0xb8459d8b5716aa 0x20e201cc6c90e0e 0x18460d781c51706)))))) (q (q (q (q (q (w 0x2ddc3acc4b50e41 0x23ca59dc6fd130e 0x261c39084b50b02 0x13bc4c74b498dfa) (w 0x1b2437e853f1216 0xe448c850f0c22 0x1846077875e8073 0x3c00a80190fbd)) (q (w 0x90c2fa867696c3 0x2db603d84ef08de 0xfbc46788cb1722 0xe441ce894d06b6) (w 0x87418840398072 0x2d4e10e8b5296ef 0x2dfe044807f01a1 0x2c9a5c7c7410819))) (q (q (w 0x2e3c4a64b938e82 0x253440d83d1035e 0x10325cac1bb038a 0x13e40684b9787a2) (w 0x2e66044807f001e 0x7144a68b691045 0x233c5b488b89737 0x2e7e27585d8973b)) (q (w 0x2e3e0c183bd171d 0x2e8603e84dd0169 0x2e8e315862d0cdd 0x7c40fb85f910f9) (w 0x2cd608b8b3483ef 0x3e40a44ba58622 0x82c5d2830705a2 0x2e52183c769047e)))) (q (q (q (w 0x7145c4850f1706 0xe415c82a7035e 0x2e2603d814a9707 0x3344598ba11385) (w 0x1384277859b01a2 0x17642ea827d1002 0x164432883cb079e 0x25bc4c3840d0ad2)) (q (w 0x1b245c786e30e82 0x21121e7c2b9054e 0x3b44e44b8f8266 0x11bc0a685d9084a) (w 0x25ba5cac07b09de 0xf445934ba18ad2 0x2cfc0a54ba58e82 0x2c9c08983a9167f))) (q (q (w 0x2e9429f884b0e82 0x2e9e29f8902974b 0x2e862cd8ba10ba9 0x2e9637186c9174a) (w 0x1b242878b95079e 0x2e5415b8b90879f 0x2e425d4c6c90a1e 0x143c5ca82b7079e)) (q (w 0x2ccc45a43cf8d92 0xf2c2ec827d109a 0x15a42c8865107a2 0x1d044b78987081a) (w 0x1b241e788cb1016 0xe415b82b9054e 0x7643fc43cf9706 0x14fc4594b3383c6))))) (q (q (q (q (w 0x1b8c3a087350796 0x2e545d48ba10dfa 0x2e425d0c6c90a1e 0x143c5ca8ba1174a) (w 0xc3a5d0c2b70d92 0xf2c45a8ba58226 0x244c3708b270752 0x1dac34786810bda)) (q (w 0x166c2cf87bf0f56 0x175427784e709d6 0x261c2b4863b0bb2 0x774426874112de) (w 0x245448888cb1016 0x2e0c1e78ba111be 0xe415b82b90d92 0x232c4a68ba8879f))) (q (q (w 0xadc1e78391073a 0xbc04043cf8072 0x33406583f700a6 0x133c26a84dd0a76) (w 0x19442df827d1386 0x261c59d8b490b22 0x25f4371853f12de 0x235c40b83910a1e)) (q (w 0xae415b83cf1232 0x1c1c3648039054e 0xf3e31e85f68073 0x105420d88e711f6) (w 0x6ec5cd881a9677 0x1c4449f4b83838a 0xdea5cdc62b0c62 0xd0c3ae8ba18f2a)))) (q (q (q (w 0xd0c3c68b369753 0x1c5c38785d90df2 0x84425a827e8687 0x96c00781010302) (w 0x5540a987db16ba 0x69c05180ab0152 0x1454496887f0356 0x1e1c183830c9757)) (q (w 0x1bec2fc823b046a 0x31a183c68b0d0e 0x5dc18081910062 0x4c43ed8b5d0202) (w 0x2cc434b86ab1756 0x24b443f89ed0e76 0x1704371838f0a2a 0x9243cf4b5d87a2))) (q (q (w 0x175a5d5c33f0776 0x2cdc24286750992 0x27443b54bad96aa 0x18724e8c6870df2) (w 0x160c3f0800f0cbe 0x8fc0988593042e 0x10942fa853b0a46 0x1ec504846f086e)) (q (w 0x1b9c29f8627121a 0x1b2c3348b451272 0x4144a089310a1e 0x1b4c0e2883b0a2a) (w 0x6ec42d8b691186 0x17442cd82b711b2 0x17e42f689388cd3 0xc0421b82010c2a))))))) (q (q (q (q (q (q (w 0x243435386ab1412 0xf4429f873b0c4e 0x216c49886cb0dc6 0x20ec082838f0376) (w 0x28244864baf838a 0x2eba227c437089e 0x166c334866f0caa 0xadc46c8b030ba2)) (q (w 0x2ebe29f890c8cd3 0x14fc21a4bb189de 0x60429180890122 0x4145d886690ad2) (w 0x6bc0e2883b071e 0x2364570850f0d96 0x2e545d74669856e 0x19a628786cb0cd2))) (q (q (w 0x1c5c38786311751 0x22cc16a83009753 0x8ec4de846f06b6 0x17dc2fe86870402) (w 0x414291853f084a 0x18f428786cb1706 0x12cc01b84349707 0x1b2c08281810a46)) (q (w 0x1d8422088328967 0x10a43538615090a 0x11bc39d8437098e 0x1b8c1e885c11412) (w 0x12cc40d882b140a 0x2eac5b3853f0c4e 0x15c40dd81af0a1e 0x26f41ad86550ad6)))) (q (q (q (w 0x1b4c337862d060e 0x2ea42b485cf1706 0xacc31e81f7038a 0x2c0c59d82b70556) (w 0x2c5a5d8c66905c2 0xd6c5d8894d0672 0xc143698307137a 0x173c337862d1706)) (q (w 0x6bc0e28ba90ad2 0xaac15b8b3b05c2 0x19a431e81f70566 0x18c438743079606) (w 0x19721a1c343162f 0x1e9c3f4876b0bda 0x18b4264878f0f22 0x18f415585d70cde))) (q (q (w 0x2e0e28786cb172a 0x14fc25981e315cd 0xd6c5c68bb18a1e 0x139c31e89d1137a) (w 0x20d41ad8bb0971b 0x2c0c59d8b8d1736 0x2e442b585711706 0x7dc1a185690aea)) (q (w 0xaac15986690c7a 0xc1c5ca8b031676 0xc1e15b850f0d96 0x16b25c1c53f13fd) (w 0x2d4a5c6c7130df2 0x2d04187830b0052 0x1b8c5b3853b0212 0x10dc2628b8d1756))))) (q (q (q (q (w 0x2e0c03d8a0908de 0x190c33685d10b36 0xaac28782e11752 0x71443e892b0566) (w 0x6ec4288b9d0da6 0x117c2594b41856e 0x2d042b48b539762 0x6bc0e28831071e)) (q (w 0x2d0615b88cf0a1e 0xd0e1a1866d0bb1 0x2d045c1cb95174d 0x2c0c59d8669060e) (w 0xc1e28786cb0072 0x19a64988b6d175d 0x17f45a0c06f0855 0xfb41bd4b8d8486))) (q (q (w 0x81432e8247051a 0x1fa43b585ed171a 0x1e3c3c887990f4e 0x15ac2ba85cf175a) (w 0x13ac4e889bd0e1e 0x2db433b867109ce 0x2d721bdcb550c7a 0x20c40d786750caa)) (q (w 0x73c40788cf038a 0x13bc0e881bb10a2 0x1c4a3b5c53f1206 0x27461b287998df6) (w 0x2e0a5aec6e30e75 0xc1c334837b0ed6 0x2cec17086cb0a1e 0x2ea2183c0391606)))) (q (q (q (w 0x33a1a1c343038a 0x1fac23a8479014a 0xb64259852304b6 0x23c18086b105ae) (w 0x78c0c087390112 0x20b43658105071e 0x232c1a185690aea 0xadc15582b31016)) (q (w 0x245c17082a70572 0x244431e887510ee 0xc1c488891b06f6 0xe41708b031676) (w 0xaac4458ba8814b 0x71415b863d0566 0x2944a1892f0d76 0x2d4a183c2e10072))) (q (q (w 0xc1a1a1c38f0a1e 0x71441c83430ad2 0xadc46b8919035e 0x14fc4854307814a) (w 0x242c29f891886f7 0xc1c05285d909de 0x20e40f18342860f 0x235c18385690aea)) (q (w 0x246415c82b7102e 0xc1e01c80a51286 0x17041a1cb290e75 0x1c3c37b86e307a2) (w 0x235c49786bb0c7a 0x24640e881bb10b2 0x29401c83071286 0x4ac09888f8860f)))))) (q (q (q (q (q (w 0x19a64ef837a88f3 0xc1e0528919060e 0x1094485807b1635 0x143c08285230a7e) (w 0x15a42ba88390d96 0x29448c8943060e 0x1d044c340398072 0xc0416a8338814b)) (q (w 0x7645cb430785f2 0x2ca601485fc8ed7 0x1eba5a9c78f0f8d 0x1054014842b0ec2) (w 0xb5419682fc96db 0x2e361ee8b269707 0x1e1a5c8c62f0bf1 0x2e561a287858f0a))) (q (q (w 0x2e5e14282830615 0x1c3a58bc62b162d 0x191c24e8b9d9422 0x1e00380f8974f) (w 0x181a5d6c5c11089 0xa0c5674bb1809a 0x17b42fc4bb3850e 0x20ea5dbc6b7176b)) (q (w 0x2e0a5dcc391071e 0x2ec25ddc6c90722 0xa42fd4bb18096 0x170442d4bbd8416) (w 0x2f0624e842a977f 0x17da5e1c3a90619 0x1ec11f4bc58bda 0x2ca61058b28978f)))) (q (q (q (w 0x2f263648391130d 0xcb43648391140d 0x128425285fc9797 0x1f44077857a979b) (w 0x2f3e3df879313f2 0x2f4618086ab0e41 0x2f425e9c6c90722 0x17b45d84bd18d92)) (q (w 0xf7442d4bd58d9e 0x2f66287852297af 0x1c7256cc6cf15b1 0x1ec2364bdb8c76) (w 0x2e463158b9097bb 0x2f7e32482610e21 0x11b2508ca110e21 0x3540034be189c6))) (q (q (w 0x2f9601e841c97c7 0xfaa5f3c07b0299 0x2f7a5f4c361075a 0x28ca324c64913a6) (w 0x9c11f4bdf80d2 0x6400a87da97d7 0x1bc1214bed801e 0x1b3c5674bef8416)) (q (w 0x2fce11b831097e3 0x2a2a5fac1070fc1 0x572545c3911122 0x4142914bf783b2) (w 0x2c4c1834bf98a1e 0x2f960fc8be49627 0xc425b0c8d516c1 0x165440c4bfb8226))))) (q (q (q (q (w 0x8c429d4bfd8fee 0xac43c542318e76 0x543f54bff8552 0x300648b8019001e) (w 0x1cea3cfc79f077d 0x143c29d4c038d4e 0x2d1636b8b44980b 0x1b2c1c781051705)) (q (w 0x302610f823e980f 0x1b1450388290425 0x8142fe4c0b865e 0x303e0078434981b) (w 0x260a608c5c11095 0x1cf44c34c138266 0x305e10b8240982b 0x19da60cc5410071))) (q (q (w 0x13bc2eb4c1b8c7a 0x1cea60fc59b183b 0x132c2814c2189aa 0x29f41508a129847) (w 0x2a960ee8aa7154a 0x1752276c4ed0bb1 0x18e43984c258aea 0x1aac17f4c278c6a)) (q (w 0x30ae1c7881e9853 0x14ea616c1130295 0x2c22617c109086e 0x41c00d4c318402) (w 0xe3c17c4c33820a 0x212c5528808986b 0x2e1a61bc8731212 0x1ce40bb4b878dae)))) (q (q (q (w 0x3fc20f4c398602 0x30f637c870e9877 0xc0261fc36f07dd 0x3fc6194c4185ae) (w 0x185414e8a689867 0x18dc2f84c438c36 0x2c4658882fc8be3 0x270c622c2a10cc9)) (q (w 0x1d6460a4b6b96d6 0x2a6e1ad8a9a8eb3 0x246a623c0910301 0x332624c73d139e) (w 0xf7c3994c4b8152 0xcbc56f8c0a989b 0x273c4bb891a9817 0x2c342b483ef06b6))) (q (q (w 0xe43628c49056e 0x244447f88cb03a2 0xf6455449cf9832 0x41450a82fc9553) (w 0x1c7c13b8a2a9893 0x1cf437e8adf1816 0xc02605c32f0d8a 0x273a627c7390d62)) (q (w 0x21324e7c0390a96 0x2a944054c518226 0xe43a289ce98a7 0x73c629884c98ab) (w 0x78c4054c538376 0x1ac410084b31612 0xe3c08282fd05f2 0x1b142b48575105a))))))))) (q (q (q (q (q (q (q (q (w 0x306401c89cf0666 0x152c60c88ff13be 0x245c6294c578072 0x306462a8c5710ee) (w 0x314e01c89cf0666 0x194413b852105f1 0xe4437e80a50eb2 0x2cbc19986c50e96)) (q (w 0x314c48d874b0722 0x1b1460c89cf0666 0x2ecc1f640398072 0x109c32385f6939f) (w 0x12c421a46478d76 0xebc111830c886b 0x8941884c198dae 0x1e2c3c3875f166a))) (q (q (w 0x33c01680cc98a7 0x16962d285d698ab 0x1812629c6d718a5 0x1bdc343873b0caa) (w 0x1c4a62bc6cf0e26 0x14d430b4c598d12 0x1c4229ac6db0c2a 0x7146124c5b86d6)) (q (w 0x33c016809a984b 0x134c22e402d819a 0x317e3728a3698bb 0x22c61e586e51161) (w 0xbfc630c03d0425 0x1d044584c63944a 0xa7430982329163 0x1d0451b4c6580c6)))) (q (q (q (w 0x31a6279867698cf 0x180a635c4f30bb1 0x84a21dc6570876 0x28941094c6d8862) (w 0x148a638c2ff18df 0x168c2e84c738a22 0x31de36e86f498eb 0x183e30a860f0c2d)) (q (w 0x6fc63cc5a30bad 0x2b261508ac898f7 0x31f6191821715b5 0xb5436f8ae90eb5) (w 0x1cf456f872095d3 0x32a63fc6c50dfa 0x2bcc5574c8180a6 0x8ca579c22b0cc2))) (q (q (w 0x13bc33b4c8380be 0xe0c59889f0990b 0xe5c2ca896e990f 0x43c08c87609913) (w 0x322e3df848515fa 0x32360f18b310821 0x323e2f686bb079d 0x2a9a648c43d08d9)) (q (w 0xa5c5464c87990e 0x7641e8840b0e6e 0x1b6c59349f193e2 0x1cd456489e29927) (w 0x8ca64ac3d50e6e 0x2cc42034c978c16 0xd40634c9983ba 0x32763a287349937))))) (q (q (q (q (w 0x1aac5648c97155d 0x1d1437a87350e6e 0x1b7c3a289b10dbe 0x325e14b87369363) (w 0x14ca64fc2910465 0x1dc5414ca18b12 0x63c0ca81789947 0x15ac2ce85d4832b)) (q (w 0x329e2b889de994b 0x32a60f981f50619 0x32ae16486d3061d 0x1762656c36b11f9) (w 0xb645f24caf838a 0x295a658c2f905fa 0x7440a34cb3838a 0x32c66588522996b))) (q (q (w 0x2cea65bc105071e 0x28b265cc6b50e0e 0x1b4c65dc4170832 0x23ea65ec53d11be) (w 0x105c5064cb99972 0x28b446f4a0d882a 0x105c50688db0a7e 0x239a516c6d30832)) (q (w 0x1adc2fb4cbf8d6e 0x1852660c41b082a 0x330e370865f089a 0x2542516ca2d11c5) (w 0x16d439b4cc5812a 0x640078412998f 0xd441c7815a9993 0x105420b846a86a3)))) (q (q (q (w 0x106c20a89da9997 0x239c666c6b913b7 0x33461cb8532999f 0x332a669c3970e41) (w 0x16e439b4cd580f6 0x1b1c2ca872499af 0x26be37e89ae99b3 0x22bc5168cbd115d)) (q (w 0x32f62e18734945b 0x2e9266dc33305f9 0x1cf46494cdd8592 0x237c36c8cba9927) (w 0x22bc51688f70a82 0x239c35d8b3a915f 0x32ee0f385e8945b 0x337e1d881bf07d9))) (q (q (w 0x14ea384c7090bed 0x1a9c29a4ce18262 0x339603b814a99c7 0x31163988c450e69) (w 0x52a66dc6c519b5 0x1af41754ce78236 0x283446d4ce98592 0x33ae1b482ea941b)) (q (w 0xc3a676c1cf13e9 0xfaa677c6d30d16 0x17a2678c3b10372 0x546644cf38b72) (w 0x9f43294cc991e2 0x26563a689948ca7 0x159a67ac6c71911 0x279a2b3c5af0e06)))))) (q (q (q (q (q (w 0x28b447d4cf786de 0x276e35f89da945b 0x1bd267cc2b70ce9 0x175a67dc6c50666) (w 0x168c2ea4cfd8b36 0x106420b853099ff 0x1bac1954d018da2 0x341666688969a07)) (q (w 0x341e2c4873f12b5 0x89a684c5b30e61 0x1b945234d0b8efe 0x166c45786f7148f) (w 0xd043c24d0d8caa 0x23bc4348b9507d6 0x1e164578305000a 0x1e6c15883bf07d9))) (q (q (w 0x143c282450f12 0x1614588af060a 0x238c235854711b5 0x1a4c00281d10286) (w 0x105c30186071a1a 0x211c20d84150832 0x105c298852b022a 0x1666788df0832)) (q (w 0x91637283dd0655 0x28b2002ccbf0009 0x17ec1008307138e 0x1b2c5a88cbf11ce) (w 0x424122822b045e 0x106c20a88f110da 0x225c16a83e30dda 0x1447588af199e)))) (q (q (q (w 0x237c20c84170a62 0x211c08a8530800b 0x106420b88df000a 0x14fc50688e2800b) (w 0x1600287858a7a 0x1adc20d84150bf5 0x2cec4578bcb0402 0x239c68288e70d6e)) (q (w 0x237a002c005118a 0x1436887858f0a 0x1e264a98310800b 0x5e2434c3d71695) (w 0x1852477c58d0122 0x1b9c22b4a0d8dc2 0x121259dc6170c32 0x20925a5c4a50aa6))) (q (q (w 0x1adc1e74b51873a 0x2b7627c8adc972b 0x32fe23681430bad 0xb54197810505fd) (w 0x9f40664ccf8d86 0x36c06e4d0584e2 0x317e1ea8c5e81bb 0x1b64686c953061d)) (q (w 0xd3412d4d0f8236 0x3446390871d04f6 0xbaa689c1b114ad 0x4945bb48e591ca) (w 0x34563c5875f16ef 0x199268bc2670e2d 0xba268cc2a309ba 0x1f4a68bc3751a2e))))) (q (q (q (q (w 0x20a468dc2fd01b6 0x4bc08087d29a3b 0x6e40e1883d103a 0x4240a34d1f81b6) (w 0x347e68f80ed1a43 0x21e2691c1070fa5 0xbf41ad8549163e 0x347c362832f05aa)) (q (w 0x26c40c78aba963f 0xc7c197813b0e8a 0x2214509829100be 0x27a209dc9d503de) (w 0x150409d431f80f6 0x348a09dcb1f10ca 0x347402f813b01b6 0xcbc36282d500be))) (q (q (w 0x219419782d5155e 0x70c1f5413b963e 0x284c50a8865103a 0x2b3444281ef06b6) (w 0x1d6c1d4832f0dbe 0x9d457249b18276 0x3ec12d89a30fa6 0x20f440e87fb07a6)) (q (w 0x6bc0dc81c3039a 0xea44f0888503de 0xbf441482fb064e 0x2b3436282d51362) (w 0x4ec3ad832f0dbe 0x1f4c19488648fa7 0x18f42fc413b8276 0x7c40f98bc68fa7)))) (q (q (q (w 0x20a615b8b568ff7 0x14ba41ecb111a35 0x268e368873b0b36 0x8ac440863d176d) (w 0x2eec1e3888f0646 0x21f40f8882910ca 0x4ec44582d50dca 0x220615b88648277)) (q (w 0xf6c19182291a45 0x4ec56680db05aa 0x20a4432413b8dca 0x4ee09d832d1053) (w 0x2abc02f86cb1079 0x2214509832d05aa 0x2d5c44081ef0276 0x4ec19488288277))) (q (q (w 0x7be03a814c8277 0xea437185b3164d 0xbfa41ec6d31952 0x46c43a48658d62) (w 0x7d40f9883d0622 0x4ec430873f0da6 0x20f42a4888a907b 0x7cc08d8310907b)) (q (w 0x4ec43086d903ea 0x20f401c88788277 0xd6c39241f38276 0x19dc1f785690c76) (w 0xaec27981d30bb2 0x2186354853a907b 0x4ec43a48798e76 0x1d1467d413b8a82))))))) (q (q (q (q (q (q (w 0x2206370873490eb 0x7de43e863d03ed 0x222c0f9888f0d6a 0x135422b413b8276) (w 0x195433741f38c2e 0x217435e81f690fb 0x6ec67f41f78276 0x26a61ad89a8910b)) (q (w 0x26c625c827d0ca1 0x148a4eac43d1411 0x1fec4384abb8d52 0x1bfc53947fb8a96) (w 0x2b3624f857a90e3 0x3d440e8c891051 0x1b1c0f881f505da 0x222c35c81f7111e))) (q (q (w 0x4ee09d885d0ff6 0x7c637283cb18cd 0x17ba0fac2710ca1 0x106c3de41f78836) (w 0x106e20d87c08bdf 0x3052329c4b90ca5 0xcbc57447bd8d82 0x1fee36d88748f83)) (q (w 0x183a40ec6cb17f1 0x1ba4554460f8dba 0x217636d8c9c9053 0x23ba43ac6c91329) (w 0x18ac5a5488b83ca 0x23be36c89dc911f 0x1d6246ec6bf11b9 0x1a5459047598dfa)))) (q (q (q (w 0x27763638b48932b 0x31223f3c62b0fcd 0x19ec62c4aa98d96 0x2c7e3718b6a95d3) (w 0x2cba590c32f18fd 0x1b2c6584b2f8d92 0x2bce3748af29693 0x32da53dc6d514f5)) (q (w 0x1afc4634b4b8d96 0x284635d8a10918f 0x19225abc6bb174d 0x1b8c118464984be) (w 0x2dae15a8c3e8463 0x1e225d3c6e51929 0x1ad462b47898db2 0x20c00480849777))) (q (q (w 0xb0c12582c48107 0x141c2438504810b 0x1864350861c8587 0x141639e8758858b) (w 0x2bca283c6b91501 0x127c5ab461987b6 0x192635d86488c3b 0x26323acc1d10bad)) (q (w 0x17b45354a818412 0x4ec079861094d7 0x9dc63085228c23 0x2f44579c5330d52) (w 0x1654082839d133a 0x2e3c456499d8d8e 0x2e3e4d8818096af 0x1ae41754bc78a66))))) (q (q (q (q (w 0x3545d889c497a3 0xbb41748285067e 0xb244eb8311047a 0x271609d821f0dae) (w 0x271411e826105d1 0xbb24e2c21f0592 0x22bc16489c5003e 0x19043c349c5860a)) (q (w 0xbb25d8c13b0c5a 0x1cfc4e14bf9841a 0x14ce2588532982b 0x30fe286810f0a61) (w 0x2e32624c6d5087a 0xd041864b8d8dca 0x283c3024c57867e 0x31661438285141f))) (q (q (w 0x247a63fc43d0c05 0x31fa644c8b7168a 0x46c0a44c7f8bda 0x1bf43a08880992b) (w 0x2fb64968bec9103 0x1bf464ec6e50d65 0x52c06a8b6c9953 0x14ba658c13b029a)) (q (w 0x1f5c2d54cb7821e 0x10f429847d78f22 0x18fc2fb4cfb8daa 0x346e346867b084e) (w 0xc4261dc1071875 0x197268ec11f05a2 0x46c3c44d1f8516 0x349633082c49a47)))) (q (q (q (w 0x1cb639687290d65 0x349e36886d31169 0x2462694c6610e75 0x349e69388c10db2) (w 0x206a4e9c9d31379 0x1fda695c7f90392 0x6f669581b5037a 0x1b8430f863514ed)) (q (w 0x2424598880894ef 0x270a695c4ef09e6 0xa2c33a4d2d8e7a 0xf445474d2f8506) (w 0x2a161ef8a849a63 0x169e08a85a70a5d 0x3a699c7b90891 0x2e3269ac4ff09f6))) (q (q (w 0x1ab42914d378e7e 0x6e40a546998d32 0x127c2ea4d39822a 0x4ec4744d3b8bae) (w 0x2c9609d8b2491d3 0x1d5a3a9c13b0ea5 0x4ec3b047578276 0x27e609d89f88ec3)) (q (w 0x1e2a3afc13b0ebd 0x4ec3c6478b8276 0x1e1e09d87868f1b 0x1e0a3aec13b0eb9) (w 0x4ec12447838276 0x2bf609d8afc8493 0x49a5d4c13b1751 0x4ec17741278276)))))) (q (q (q (q (q (w 0x2ffe09d8bfe85df 0x2f3a5b6c13b16d9 0x4ec0034bcf8276 0x2f8e09d8be2800f) (w 0x2cd25d5c13b1755 0x4ec6294b358276 0x322e09d8c8a98a7 0x3452472c13b11c9)) (q (w 0x1e4c3e8413b8276 0x34563af878a8f27 0x34b269ec2091221 0x13bc33a4d3f8db6) (w 0x3c00a87f49a83 0x12126a1c9230032 0xeac5ff4d458ec2 0x18126a3c3eb07de))) (q (q (w 0x6026a4c3110d1e 0x14ca0c6c17f031a 0x82417644af895e 0x9f413d81808a67) (w 0x3a42b1815a9a97 0x1e3c3e685788ac7 0x10326a7c5591a9b 0xe826a8c27b04e2)) (q (w 0x1efa6a9c24b04a6 0x1cea6aac5a10b3a 0x1b8c6134d5787aa 0x1b2c08385229ab3) (w 0x2a7e10b8a9e9ab7 0x14942a280391a85 0x151624b8493091a 0xf442a285490b89)))) (q (q (q (w 0xfe424b8493184e 0x46c18745458dba 0x357e16486d91abb 0x1ec6b0c2090485) (w 0x152c4848bed1ac7 0x125c249848d054e 0x29ba2a2c545114e 0x18dc31a8bdd153e)) (q (w 0x35961b182ee953f 0x1c7a6b3c4ef0ba1 0x18cc31c8d698d8e 0x35b6104892c9ad7) (w 0x2f04145875d0f4d 0x17f433b86710046 0xdd41b187630486 0x82435c863d11fa))) (q (q (w 0x35bc6b489409adf 0x124c246863917da 0x24f43198629092e 0x15141f882a708be) (w 0x35b41214d6987f2 0xa9c6b4890900f6 0xb1c6ae88be9ad3 0x5226aec2fb140e)) (q (w 0xbf40768d7180f6 0x35ce08d830f058e 0x1ba428dc51b0d65 0x18dc31c82d51706) (w 0x1b446b94b838d96 0x14f42a389171212 0x1a3c3e94d738d96 0x3574187820117da))))) (q (q (q (q (w 0x1b4c36589170236 0x124c24b893d0d6a 0x34ac54f47d3891a 0x1f4c373853f1212) (w 0x350c12c8889054e 0x124c1d483f51ae6 0x2e0c45f8497091a 0x35ac4a08d69114e)) (q (w 0x151449e83f907e2 0x185c031861487e3 0x11221fcc6370c6a 0x33822a2c7bf0f6a) (w 0x87c56d461588aa 0x18e4364871e8fa7 0xf442e24a9f8c66 0x2e0e24b8493184e))) (q (q (w 0xc2a613c21f13ad 0x22fc670c21f0226 0xea41e883cb10ae 0x35621f8c3f1126a) (w 0x6dc0a54d2b8b66 0x2d4e5a984f49ab3 0x1cca6aec64505dd 0x348a6b4c7450db6)) (q (w 0x245c45f8d6b843e 0x1cdc37186e50b36 0x18e431a83f10e66 0x82417d88a69ae7) (w 0x22fc10f823d0402 0x35d634a86a50dca 0x35de09782330645 0x35ac45f832905aa)))) (q (q (q (w 0x17fc12a85250b8a 0x1d1c6ba873b0b36 0x229c15384970926 0x18f45da84010412) (w 0x24f435b87411282 0x18e431a83f11ad2 0xe46b98403125a 0x1adc5da8209114e)) (q (w 0x350c3a089410c7a 0x125c24684930e8e 0xfc46b4893d1ae6 0x35ce49686390c6a) (w 0xc926bcc21f0481 0x20da641c3231906 0x2a7a6bdcbd101ea 0x9544a08a8b0e82))) (q (q (w 0x143c37586b2953f 0x1b2c16a86370c72 0x18d41f88d689afb 0x1b843994d7f8c72) (w 0x360e03a82409b03 0x34ca6c2c039114d 0x18e46c04d338ec2 0x35cc49a83f10c6a)) (q (w 0x362623986269b0f 0x35fc31b86350c3e 0x362e6b989350dd2 0x1d8c45386cb140d) (w 0x363611e820117da 0x10041538d8b042e 0x124c24b8d870806 0x68c42b4d8b891a)))))))) (q (q (q (q (q (q (q (w 0x85c02f805b17f6 0x1e940ad84510c3e 0xb1c06f8107020a 0xbe436582fb0d4a) (w 0x18d41008209114e 0x2fb4369863704b2 0x363e249848d092e 0x114417d86a50c3d)) (q (w 0x3fc08387a50426 0x1b2c31b863504a2 0x1a94239861e9b23 0x18d43658d9105fa) (w 0x336441b44738c6e 0x2a046b780f51282 0x18e41538473114e 0x2fb422f86330c52))) (q (q (w 0x85c249848d092e 0x10041538d8f047a 0x35cc49a84050806 0x22fc6bf893d07e2) (w 0x35fc3138d871b16 0xfc4370861687e3 0x35cc49a86350c6e 0x8f410488a6880b)) (q (w 0xa9c5f6821305f6 0x1234249849704a2 0x85c6c384030802 0x29a400486a50d2a) (w 0x9546b989350dd2 0x363453442fb880a 0x101410b82fb07f2 0x100c2008255054e)))) (q (q (q (w 0x35cc49a83f11b0e 0xbee2468493092e 0x319a1f8c11f0a5d 0x94416043f98dc2) (w 0x17a212ac2fb04aa 0x2de451742fb8b16 0x2ac429144018236 0x18e42d9873a8807)) (q (w 0x9a42fc44058c6a 0xb34592447384ca 0xdbc177448d8596 0x111c0928a9494d3) (w 0x2ac60e883ec952b 0x8f26b9c07b0485 0x1e343f74d7f964a 0x362e32c82ee9b0f))) (q (q (w 0x2ed26c6c2e507dd 0x1af431e8d8f8412 0x364e15b8ab09b23 0x14b26cac28905dd) (w 0x32fe277843d197e 0x18d431c8b831ad1 0x245a5c1c5c70a4a 0x2e0e3a28b830a82)) (q (w 0x2e0c6cbc5491245 0x1be41774b838db6 0x34b42cd87589b33 0x306c4964d2d8db6) (w 0xadc31a8d2d1282 0x24245c188d509de 0x11625c1cd970a96 0xe5c6bd4d2d80ba))))) (q (q (q (q (w 0x35ee5c1893d06b6 0x18d431c86e51461 0x365e1d48d5e9463 0x366e07b80f118a5) (w 0x1e926cec56b0ba1 0xba2069c0d30146 0x1ebc21647a58596 0x192468a4d9f8ec2)) (q (w 0x81415882429b43 0x33c06987609b47 0x23c4033806f00d2 0x4a451f40d384aa) (w 0x2b6251fc51305ba 0x11ba56cc221088e 0x8744fc4da580f6 0x18cc6834da78f0e))) (q (q (w 0x36ae28689f89b53 0x1bc03487871346 0xecc69c8be9022a 0x1cec2dc88570372) (w 0x23c431486350c72 0x36b61d48b83127a 0x1b8445f8d6b1269 0x10126d6cdad0dca)) (q (w 0xea46d689170dc6 0x8046b98908880b 0x36b608283070a8e 0xea410f8d811269) (w 0x18d431c8d0f0f12 0x87c49a4daf8236 0x18f44964db18616 0x36d66d489411b67)))) (q (q (q (w 0x1be424f81c31a99 0xdbc67b871707de 0x1ad44788629080a 0x36d433b86710986) (w 0x2e0c49e8da91282 0x36bc45f44059246 0x34ac5188daf922e 0x101446a4db78e8e)) (q (w 0x36b2202c9231b6e 0x20dc4538b830d96 0xfa40e1835b06d6 0x23542028dad87da) (w 0x248c6d489411b6e 0x248c6db88d5056e 0x1a2c67b8786880b 0x1a468e831113f2))) (q (q (w 0x35e408d821f00de 0x245c45f89350756 0x1b8c37286e111aa 0x1cdc39d87470d9a) (w 0x18d431c83a9051a 0x166c35a88f10c52 0x25046da8671080a 0x2e0c49e89231b52)) (q (w 0x1be42a9870e9b6b 0x25041f18dac9b6f 0x36a66da89231b52 0x36b6370811b1b61) (w 0x1cc448b8db1917e 0x23543a38d2b1462 0x18d431c8db51b52 0x36a649184050b36)))))) (q (q (q (q (q (w 0x245c45f83a91b59 0x34ac51887370e62 0x36a415b88d50e8e 0x18e449184050b36) (w 0x1b1c39244058c6a 0x17541f7856906b6 0x1014319863903a2 0x28c43718dae8c67)) (q (w 0x18cc46a874118ce 0x24b2319c3a90c6a 0x1b9449a83391aea 0xfbc3998d8106b6) (w 0x18e41f181d10ea2 0x2e0c20285c70c6a 0xbb2491c6330752 0x90c0a1814512a6))) (q (q (w 0x20dc60388a71ada 0x2354695c6b5038a 0x101431989411246 0x2cda6b6cb83127a) (w 0x35d62ea85d70ad6 0xc141dc87a31ada 0x250420288f10c52 0x24d2319c9230c66)) (q (w 0x10dc10b821f14ee 0x94408d852d0f12 0x94631b82591112 0x18cc39d81830b89) (w 0x149412888bf0dca 0x125c24986350c72 0x9661d484050b8e 0x2422319cd6f1259)))) (q (q (q (w 0x6ec2eb84ef0a7e 0x1b8c39d85c110ae 0x18e41d48259122e 0x102212cc4050c6a) (w 0x33746bd885707a2 0x22fc19b86d30592 0x2a7c3a088a71462 0x2e0c49e82551282)) (q (w 0x343c69588be9113 0x96455888d51112 0x248e5c1893d080a 0x24b608781190ec1) (w 0x34c453814b1492 0x20545998b7f180e 0x13cc59b8909106e 0x30742b5857509c2))) (q (q (w 0x60c49185d50bae 0x1b941e5873b0b8a 0x18e42928d0f117e 0x18a424b84930c6a) (w 0x22242e3825511e2 0x9642028ab111aa 0x175c277863281a7 0x215c6be81bb114e)) (q (w 0x18e41e5873b0b82 0x235444486290c6a 0x2e0c49e84051562 0x34c48b86e304b2) (w 0x229c36586b284ab 0x143c5d28cdd058e 0x18e439d85c110ae 0x1b4c37186370c6a))))) (q (q (q (q (w 0x27e2319cb83127a 0x15ac27387bf00de 0x175c69d8bdf0296 0x215c0dd81130baa) (w 0x1b4c5b3863307a2 0x34c48b8255117e 0x96455888d51112 0x24f420288f10c52)) (q (w 0x99c3c540d39706 0x2cdc3028677051a 0x1d7c3b0868f059e 0x1a411e8d1d0622) (w 0x46c6bc821f00de 0x245c45f89350b3a 0x1b3437186e50dc2 0x18d431c83a90e76))) (q (q (w 0x166c20288f10c52 0x1b946d8425581a6 0x168c42b83d10e76 0x9662cd86350c72) (w 0x215c3698cdd1b09 0x1cec1e583d1117e 0x235412c89170dc6 0x34c2cd82551562)) (q (w 0x24f420286350c72 0x111429640d39706 0x81c09f80f113f2 0x301c45382e917a2) (w 0x15d424285d7106e 0x1c4c321866d0ad6 0x1e0c1a483450e22 0xee43cd879d0f46)))) (q (q (q (w 0x171435a81831756 0x1b94633873b1282 0x18e42928251117e 0x18a424b84930c6a) (w 0x24f420285c711e2 0x235415982ab1706 0x9461d480d3056e 0xbbc1a4833f0e21)) (q (w 0x34ec2b584e70cda 0x215c0dd85d50bae 0x1cec4a085c10d6a 0x94448b86e318ce) (w 0x18a431a86390752 0x2e0c49e840511e2 0xadc46a82b30556 0x131c6b2425181a6))) (q (q (w 0x23c4314866f0e22 0x36cc5c1893d0d6a 0xaac297852d0d12 0x15c42b586d10566) (w 0x22245c1893d0ba2 0x34c15b88d504a2 0x81c11f4255880a 0x27e432b8227068b)) (q (w 0x1e0c3c382ef0efa 0x23a438683630cde 0x43c08c8143027e 0x17442b5857104aa) (w 0xacc15588f10c52 0x20dc60388a70d6a 0xadc46a8889038a 0x94468788bf01a6))))))) (q (q (q (q (q (q (w 0x9565c1893d080a 0x173c38786fb1b31 0x95427584e70cda 0xaac20288f10c52) (w 0x94444486b50566 0x24f406982b711aa 0xd8c45342559706 0x20dc37d8c070e22)) (q (w 0x15d4273866d05de 0x17542eb8d3b0ad6 0x18a468788bf04aa 0xacc155840511e2) (w 0x235412888890d6a 0x2e0c49e80d3056e 0x1bec1b1871084ab 0x139c33682ef088b))) (q (q (w 0x17542eb8d3b0ad6 0x35f442b88a70376 0x18e41e5873b0b82 0x101447886290c6a) (w 0x222435a82b30556 0x34c15b88d504a2 0x245c3718b83127a 0x139c177449384aa)) (q (w 0x175c69d82cf0ad6 0x215c0dd8ba50baa 0x22fc369863307a2 0x222412a89170926) (w 0x1014478862904a2 0xacc1558b83127a 0x94606982b711aa 0x22243a083a90e6d)))) (q (q (q (w 0xadc46a86351282 0x956128859b01a6 0xb3c389857105dd 0x46c10f83110d16) (w 0x1b9437088bf126a 0x9645d583a90e76 0x1b442d0859d0b46 0x23c431486350c72)) (q (w 0x24f435a859b11aa 0x44c59f42599706 0xf4445f88570376 0x1b8c39d83a90796) (w 0x166c12a8259122e 0xaac15988d504a2 0x18e420280d3056e 0x98c33740d38c6a))) (q (q (w 0x10fc4fc42518cea 0x1240238a4484ab 0x13c469742598236 0x1d342c78cd0880b) (w 0x48c4a988ee8927 0x167417744978b46 0x13b62b884ec8c53 0x27e2319c28d0ce9)) (q (w 0x89454a4635824a 0xa2414686048c6f 0x275c11a82e88c73 0x9a433b46cd87d2) (w 0x17b44e2823e8f47 0x74c58048158412 0x1eec102878a906f 0x1a408c814890af))))) (q (q (q (q (w 0x12402782409113 0x130433a48a78892 0x73458044c18992 0x23562dc8d36917f) (w 0x6e4478c115028d 0x245e0b083e89213 0x8ca491c73f164d 0xf740d5805b0536)) (q (w 0x24e249ac1db048a 0x24f648f8833135e 0x250641182451035 0x2b3a2abc5570d25) (w 0x16e449a49af846e 0x2716144823c926b 0x2112518c39116a1 0x2a5646688ad11aa))) (q (q (w 0x8fc1218283044d 0x2b3e3a3840a953f 0xeea580c04f047d 0x1d345974b338f36) (w 0xf444404b3f8722 0x2d4616a82449103 0x21125c1c6fb0e21 0x21125a8c8ad16a2)) (q (w 0x2b3a633c8ad171a 0xe3c19681e70796 0x34ae0a981a2959f 0x227a697c2bb0ced) (w 0x224c42088ab11aa 0xdf412487969a6f 0xb4e3af82d286fb 0x1e5e45988d51095)))) (q (q (q (w 0x90a6b2c2cf0f15 0x83c11e4d6d856e 0x35ee1b08b829adf 0x1e1a6bec2b716a9) (w 0xca44614d859a16 0x2fae00f8bea9b33 0x9e00f80270485 0x36a6318862f0d25)) (q (w 0x19ba6d6c77d153d 0x1926d7c4bf098e 0x12fc2eb4db18146 0x90414586729b67) (w 0x235442846738556 0xcaa6dac8b9123a 0xe5c4564db98dca 0xf2c4334dbb9046))) (q (q (w 0x34c3728a3718be 0xf2c43383d49b7b 0xaac3c34dbf81a6 0x12943254dc18566) (w 0x370e6df8db88c97 0x35fe1b3835d1afd 0x1e1a3d2c3630f49 0x1a4a6e2c3ad0766)) (q (w 0x1c3a1a4c30d0692 0x1d1c6794dc78d16 0x372e02d82329b93 0x37360d584dd0e75) (w 0x8fa580c0491601 0x2c04298804b008a 0x373e2d1885a9603 0x374637283cb1725)))))) (q (q (q (q (q (w 0x374e0fe81fb0645 0x37563a0873f1199 0x1d044568a471089 0xdcc1734dd78dfa) (w 0xf2c39a43738406 0x1b42354dd98dca 0x87c304406d887e 0x23345e5889e9bb7)) (q (w 0x30526eec927116e 0x271c6efc6e10cc2 0x2d9608f8b649bc3 0x26244338de111a1) (w 0x378606986c912f2 0x252a6f1c21f0891 0x34c12d494b81a6 0x2596069896484b7))) (q (q (w 0x2762437c0d310dd 0x34c50a49d981a6 0x284e0698a12942b 0x2a62546c0d31519) (w 0x34c1ea4a9981a6 0x2a9e0698aa687ab 0x271a577c0d315dd 0x34c57c49c781a6)) (q (w 0x2b7e0698ade95f3 0x3a53ec0d314f9 0x34c181400f81a6 0x2aae0698aaa8607) (w 0x267a53fc0d314fd 0x34c598499f81a6 0x5606980149663 0x288a00cc0d30031)))) (q (q (q (w 0x34c5cc4a2381a6 0x303e0698c0e9733 0x2a92554c0d31551 0x34c6054aa581a6) (w 0x2c860698b209817 0x2e9a458c0d31161 0x34c64c4ba781a6 0x321e0698c869933)) (q (w 0x32324f8c0d313e1 0x34c6884c8d81a6 0x317e0698c5e9a23 0x355a69ac0d31a69) (w 0xb3c34940d381a6 0xd2616783489aaf 0x19bc33b82870cb9 0x225444088a29bcb))) (q (q (w 0x2c5c49f48819082 0x102c3308a8a9bcf 0x37a63a383d10e6e 0x21aa6abc6fb1aad) (w 0xebc3c54deb801e 0x2c6454887169bdb 0x2e863ae8ba09523 0x1c9425c8d4b0ca1)) (q (w 0x643f84def8302 0x643f04df1801e 0x1bf43648dee9be7 0x543f94def873a) (w 0x1fda6fac00f0032 0x2e165c281dd03b2 0x252a548c63d1521 0x1bec5d04df7871a))))) (q (q (q (q (w 0x6400a8dea9bf3 0x37ee1ef825a9bd7 0x37ca4c5c6951315 0x1e2a6f9c00f002a) (w 0x1fda6fec35d06ce 0x10fc2984dff839a 0x7f40fc82fe9c03 0x38161ef87369c07)) (q (w 0x1c9404780910ca1 0xf7c6944e078302 0x195439b4d298dc2 0x38060928e009c13) (w 0x31a705c63d0bf9 0x27645e34e0d8152 0x344e08a8d129c1f 0x96a708c28d077d))) (q (q (w 0x6040bd808f02a6 0x79c4224e1393b2 0x7844214e1583b6 0x4540d881469c2f) (w 0xf641e9825a9c33 0x386e19487c887a7 0x2c9c51b84d90b89 0x16f42e18b609c3b)) (q (w 0x6400a801a9c3f 0xb5470d4e21801e 0x170c6a14e1b8212 0xef44cb4e238b7a) (w 0x389608a81090f92 0x96a6f8c0151be1 0x196433a43c18782 0xebc15683ec9c4f)))) (q (q (q (w 0x385e70b88b69c53 0x2f2e0fc8bcb1121 0x1fd21e0c3c70781 0x96a715c129025e) (w 0x11a2716c3d313fa 0x4a447c4e2f893e 0x7cc30d4e31825e 0x38ce68c81a883e7)) (q (w 0x228271ac73d12ed 0x14c09e4e378c7a 0x96c4f188689c73 0x38ee08d814690d3) (w 0x29cc38e84ab0bd1 0x38f637e873f0b72 0x1cea71fc5bd11e5 0x27e46aa4e4187be))) (q (q (w 0x391632a86169c87 0x391e2d084430a59 0x1812724c74511a1 0x3572725c6590446) (w 0x163400c4d5d8c86 0xf4442e4e4d8afe 0x269e36089a69c9f 0x394641083971129)) (q (w 0x394e33b84c30ce1 0x96a72ac6630e75 0x170c71f4e5785ae 0x396632a82c49c7f) (w 0x1cea72dc92d0909 0x351272ec1ab1a32 0x4bc3f04e5f887e 0xa245d54e618252)))))))))) (q (q (q (q (q (w 0x357c732c3111cc7 0x31ae0e78c6a9ccf 0x37124fec3d713f9 0xf641954e6993f2) (w 0x1b5436c88ba87b3 0x39b60aa81789cd7 0x35121c1c3831559 0x3962556c4470886)) (q (w 0x2ac0674e59886e 0x39c6383897c9cdf 0x37b2739c4570c3d 0xf7c51b4ded8756) (w 0x262273ac6e10cc2 0x2e3273bc58f13b2 0x39e62d188590b36 0x39ee08c844714f5))) (q (q (w 0x37c62de85c31be1 0x267a73ec9d90e41 0x3a062058e7f8526 0x17a2741c63b11b9) (w 0x2a62269c4d30996 0x8242fc4e819d02 0x3a1e1cb896e9d0b 0x2bbc4a586610e65)) (q (w 0xe541cb8833103e 0x13645934e898dfa 0x2cba26cc6fd0e66 0x3a2e1c883030bc2) (w 0x267a746c1cf1401 0xaf415f870116ea 0x7ba5bac40d1662 0x321c41841ef839e)))) (q (q (q (w 0x3a3e43f880f10a2 0x2a7c121877f1b81 0x103c1c28b309d23 0x3a4e1e481dd1556) (w 0x23a274ac29d0641 0xf445ba437386e6 0xccc19888929d2f 0xb9c4d488c69d33)) (q (w 0x3a6e2738bce9353 0x14ba74ec29d0cc9 0x19841fc4125824a 0x68c2d8896087f3) (w 0x252c1fc4e9f8356 0x1f721fccaef072a 0x3a8600c800f002a 0x3a8e08d81151c2d))) (q (q (w 0x20ba752c28106e5 0x85c72c4ea78386 0xf5e1eb8dfa9cb3 0x3222c7c58f1311) (w 0x198462f4dfb89f2 0x3aa63328a3698bf 0x34406482950581 0x3ab61e9886e9d57)) (q (w 0x2e32757c75f1bf9 0x1a40a54e239c46 0x3ace5a288a29d63 0x29ca75ac1d117cd) (w 0x7940674eb78956 0x3aa626c8ea89d73 0xf6238eceb70e39 0x109403643d98456))))) (q (w 0x3ade1568dfc80db 0xec41d98d0b1b89 0x362e32b8d8a9a17 0xba275dc0910975) (w 0xb946bf4ebd8406 0xf6637483d89aff 0x39ca2b0c56102b9 0x39ce05880af0546))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,991299),(3,19949194611137382822494212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(19,3221397509),(22,515044718053547161499015979150),(23,846777897163235461),(28,12147499094),(54,108307734405127),(65,13422952585),(66,12886352016),(76,108313439240333),(82,1139544861982597308),(89,113260906021007),(105,75566940595977357905723554),(110,8191075032088595030158),(115,100067639189659),(146,4353854987594686193671),(147,212945636025492529259076435972),(157,160630891222360166024363538696545029472260),(198,67405731857672160349945996),(202,67405731727066671241920652),(214,40878264105117461656709743413388517518),(222,711654512695975969),(247,6509723665),(248,139104194404535),(249,609136625549358436973267959942),(250,15906472113),(251,222108194734179),(263,10773348927599370608644),(265,11544076420),(266,12080947332),(275,10847144912193109417990),(280,75566645376010738036424871),(281,126455515504774),(290,824256599485046934),(292,1806001728584532012),(296,7382630445),(298,119989097659022580941733892),(300,531472588476588039),(301,102266259734690),(313,66497856833787026402869393),(353,123159329702032),(354,1071984270166769830),(361,163425616602537183589726994436),(367,837769598330101906),(371,32988905898004),(375,262470492037476332793191841836),(380,846777897163456660),(381,9445746397715199426717),(385,77380587377133459514605728),(387,74962403692009473789165716),(389,34088551759894),(393,105007051751446),(399,53332153016351),(400,855785096552431766),(404,106115154485398),(417,9224480044421651202096),(418,29139608338437),(420,35667591764654508688728102),(424,8043649714781443809426),(426,1153058409375260853),(441,2353021977261412141442457256755206),(445,136353871233096),(446,307041168638452088749129302044),(449,75564985024913520790331549),(467,1135011022027219100),(476,1432179870104207390),(478,106115690315806),(480,869299743725289634),(487,563013731874521156),(489,860288145685758111),(490,105015642783906),(491,105014904504479),(492,8523220018653901873302),(496,633901773749003314991627419806),(504,4353854987594686193683),(508,1139537712271302818),(512,531472589483655223),(513,604181237839643486236697182244),(514,40135328849937),(521,80273342496835),(525,224307217989731),(526,887298196832829572),(527,896305396087570564),(528,950348591616016516),(529,124804368744580),(533,1459208065542299652),(534,1459221259950268420),(538,130305551278212),(541,531481387455864905),(546,563013732343963701),(548,12027736546106405347334),(549,12027736550504854511622),(551,9298199462874392264801),(555,963883583378350214),(556,1035941177416278150),(557,1035945575462789254),(558,1035945575865442438),(569,522473088689348653),(572,9150553421901131186296),(578,15053020595190753755202),(580,923326993851793540),(582,262474420603564631530274086916),(583,932334193106534532),(585,1139540463197888669),(586,986377388634980484),(587,436896996973273119),(588,119860593524899),(599,1153060606586691772),(601,66498668612138854335643805),(608,6375989296),(617,9445746396615621009568),(620,1153060609338237118),(630,563003284902903825),(642,1139547611298635964),(643,544968543952085012),(650,968373436358566035),(653,9224480056518695600277),(662,51682885550102),(665,522473085669359636),(666,1121527164670107874),(674,2150187984958800258232302042628102),(683,35667591764660558150385714),(688,1004404982089474194),(689,116010960257179),(691,1013430877135978650),(711,1139544861244358813),(722,436893149621911583),(723,531474789647925279),(726,262472003637517751443241058334),(759,218259904036963),(760,1884387),(775,9187550532977523703905),(776,1823994134915096582),(778,74357461301979076927676551),(780,9445773403368434622639),(782,68726255394893),(788,17614238573116594006839822205619388460),(793,43984693362735),(794,119989097627488584571437060),(795,531481386717470727),(796,531481387455733807),(803,563005485335814217),(804,68726255132717),(805,13429788191944442880044),(807,16913375404),(808,15906472108),(809,16913375373),(814,1648378493358686254),(818,131407076245678),(820,9150553400457030238240),(825,59378996994056),(833,53332152991775),(834,9187442420738211446838),(844,124809335308436),(870,292188910518474554870438731826),(900,37783470284472382948671549),(910,9445872513900345000145),(913,4353895510643671613462),(915,463922444504735766),(918,9482725463602595774642),(923,140753462083774),(924,1351821),(929,35738154827805),(932,1157564209166024768),(935,1157562001754161216),(937,1751936540138848260),(938,67102393472023290916814995),(939,1769950938648330244),(940,53332622835777),(941,1121500773102297238),(942,1751958533056086060),(943,1823994134176776196),(944,1842008532686258180),(945,55528894365734),(947,3219733),(948,3252501),(949,9445602263833278406813),(950,3350805),(951,7121262956098378498064),(956,3252517),(957,3350821),(959,3252519),(961,1769972931565568044),(962,704579),(963,1783483730447679532),(964,423386197419933718),(965,1819512527466643500),(966,1842030525603495980),(967,14352044320389790793794),(968,14499618272979467206722),(969,12876304794493026664514),(971,9335065921169186537502),(972,563013731270230075),(975,14757679017633627095070),(977,43984559145005),(978,563013729055580196),(980,2761029),(981,3252549),(982,3318085),(984,3187015),(986,3252551),(987,3318087),(989,14942340130748496445506),(990,139104932954300),(991,14610298737421724516418),(992,1121500773102297223),(993,3318097),(994,3318109),(996,7084378484498277859351),(997,3318111),(1001,463926292795433015),(1003,262472306053458110236139733022),(1004,80273342496875),(1005,80273342496868),(1006,900800198816596040),(1007,864771401797632064),(1008,1134987379439861884),(1010,3285357),(1011,307042076661112988414421516332),(1013,963850593599782998),(1016,819735405523927094),(1017,1035908187637710950),(1018,1008886589873487968),(1021,136904768495797),(1022,657604719426961424),(1027,1747438441694011396),(1034,35062759942494163139207206),(1038,990910128676315293),(1044,8523224525002509770911),(1051,53330676531217),(1054,9335178535350804422673),(1060,711649014467035166),(1067,2150185509078721687468452836917285),(1070,1126036810940031166),(1072,9261373532570748764310),(1074,9002961468658854166676),(1076,56826192026963158104268957),(1077,810728206269186100),(1079,8523251547150365327510),(1080,9445872510600199495884),(1082,9335178524913699397813),(1084,74357719556396108056346774),(1086,16039903312),(1088,76472749255698034656182302),(1090,53332488675359),(1092,5838635015),(1093,8301958157414907936913),(1095,15053034108739421585474),(1100,55529364168754),(1107,12027736546106405347376),(1111,1491011),(1112,9334921797192467628192),(1119,4362584081),(1123,59380406329364),(1130,139103321907359),(1134,59380406452277),(1136,55529901097013),(1138,19275956037725488262696618093675855876),(1140,2353021977261412141442458263388166),(1142,9002839869819446263945),(1143,391848905400533023),(1144,47830903545876),(1145,1117012568181407864),(1146,4280131069389736157220),(1148,1116972980930379896),(1150,68726255222837),(1156,47833118138388),(1163,2398355979149632577557),(1169,1139545960756265150),(1174,1842020080779714564),(1178,69521536486930945859100822),(1182,77379738772829882695811100),(1184,53803323994527478711566364),(1186,463922444504809545),(1187,626473226892776309469433274421),(1188,6383316631413488566420),(1189,106115691282594),(1190,105563586043937),(1191,1071984270166614182),(1192,544759509646406076895413289100),(1193,51682885394454),(1194,531458844581601302),(1195,391847256133115935),(1196,139104932954332),(1197,140754468831452),(1198,56826191963905616159858828),(1199,522450545680990237),(1200,981885336094474395),(1201,8707854093673298853940),(1202,869299742987010207),(1203,531485236082286662),(1204,136901277843508),(1205,98964100153396),(1206,105561169920064),(1207,1139544860908855484),(1208,9150310206077084893214),(1209,141303955292224),(1210,9298023808193998979227),(1211,1153060609204125884),(1212,139102986444981),(1213,1139534415548293293),(1214,141295566651456),(1215,828762947891486870),(1216,522473087682773028),(1217,828762948696793238),(1218,1098981675722277045),(1219,1153060609204256956),(1220,1139544861244620988),(1221,1112492474403037332),(1222,544965795038658580),(1223,626473226744986171454265884704),(1224,1098981675520925843),(1225,53330676514864),(1226,9445872512247319167157),(1227,855785096552530070),(1228,1013416029701980302),(1229,522473086676000804),(1230,140754468380829),(1231,633901773675207329297907171490),(1232,105007722922016),(1233,619044377362102366685046128662),(1234,73752592446693705065463956),(1235,139104932921528),(1236,77380587498685011130089492),(1237,9076626847212990808115),(1238,16980385980),(1239,4353927053986092064777),(1240,1941645),(1241,563017030140600349),(1242,55529364168724),(1243,4362567712),(1244,522473086139146290),(1245,35738154696721),(1246,68727664844860),(1247,122601385541654),(1248,68725986828341),(1249,1153060609338491102),(1250,34637837885476),(1251,1139514621721690274),(1252,1098993770953867357),(1253,522450545815232548),(1254,7248412737),(1255,35667112162810045474922528),(1256,563013731270221853),(1257,4612208495364569268260),(1258,56631359103049),(1259,531458844581601318),(1260,1139514621251829917),(1261,6778544181),(1262,9445872512798282973304),(1263,53332488560672),(1264,4362584096),(1265,138000387637410),(1266,531454996156563478),(1267,563017031415726125),(1268,53332152672264),(1269,725166955677581328),(1270,1108016365116547231),(1271,4899479590),(1272,77379443679000888247312541),(1273,10133700616),(1274,53332622442513),(1275,1153058410315186360),(1276,1787965337157812228),(1277,67102504287595721995239566),(1278,8191196629828961018006),(1279,109959552278600),(1280,2147663889),(1281,4899520580),(1282,109961631989769),(1283,9002857885867559002276),(1284,6510157894),(1285,66497856896837421320347788),(1286,1071984270166999238),(1287,4353927053983474966566),(1288,563009333827764284),(1289,869298644079460514),(1290,851279847053607069),(1291,7084401004151520624668),(1292,141303955292260),(1293,75566055071195379098968221),(1294,990912328638914717),(1295,55529699713062),(1296,68723839205405),(1297,123710025072775),(1298,9002839869819446468756),(1299,109960827248721),(1300,554659404659050867546205044872),(1301,1121499673590669476),(1302,2064451),(1303,47834259308599),(1304,1139514621720789020),(1305,30238717313031),(1306,105557411668005),(1307,1153060609338491070),(1308,819741999438938135),(1309,7896075746797127647248),(1310,66499000599473590939918484),(1311,100615985537171),(1312,40134322061317),(1313,270245117988864009),(1314,4353823453049633685526),(1315,1126030763625996447),(1316,29139205685253),(1317,55528894283784),(1318,66497856775239681491239059),(1319,105007723020320),(1320,4612208486565724725268),(1321,824246153520529555),(1322,121502545084448),(1323,29139205857302),(1324,900806792731754519),(1325,55530236583974),(1326,9224480056518695641235),(1327,4353724365611360108575),(1328,563003286043746333),(1329,563017031416062044),(1330,563017031415668781),(1331,5111771392894879038909064716451988),(1332,20771337592410081520240230993746149422),(1333,56631627382837),(1334,15905701936),(1335,4899340326),(1336,77380587633871627382128813),(1337,9445872513900345000140),(1338,113260906135695),(1339,69823804902881143901438114),(1340,531485236082139206),(1341,495452589698629654),(1342,633883637795502616463772221585),(1343,77378373745326614956474513),(1344,544991083940454420),(1345,40136872173576),(1346,8191286710067912761498),(1347,117658348609669),(1348,13422952457),(1349,869298644079460476),(1350,869298643609600157),(1351,9445859000901164318879),(1352,55617266090229097007194204),(1353,5030641753271088278678013163389048),(1354,9334917245206341795870),(1355,995397782700515474),(1356,633883637574137181230851162269),(1357,9445872513900344090685),(1358,15638249545),(1359,10847144912192438075398),(1360,633900866575063791049565986994),(1361,4899504145),(1362,77378373727310567179542673),(1363,77378373745326614956466321),(1364,6789217068525882196125),(1365,633883637721715641268445642897),(1366,2150190460839210870385628521054212),(1367,869295895434641574),(1368,53330676531248),(1369,1153056760510832830),(1370,108307264643080),(1371,1022418282630906004),(1372,1067447680156934276),(1373,1130537661654139028),(1374,68009493737162027396350088),(1375,4353927053985152835622),(1376,9298028312892601024636),(1377,67102393539577835217404049),(1378,9298023808193663434908),(1379,1153058960070656111),(1380,9076874545743393079471),(1381,9445872477612367298735),(1382,12839492372788973019164),(1383,1013416031312847005),(1384,8523251547150365376687),(1385,105562780467249),(1386,59378527240209),(1387,66497856797758229383905413),(1388,544992186539368455),(1389,463926292795432998),(1390,71939277553794800009076881),(1391,77380587359119061139497122),(1392,138548129792049),(1393,126453501706289),(1394,6494006103054195196039),(1395,109960827043889),(1396,68725651431484),(1397,106115221610659),(1398,1130534910794539170),(1399,1139516821281816738),(1400,563005483657994257),(1401,633901773933569850313821954196),(1402,9298059818841827450941),(1403,9445840973301669093398),(1404,77380329253315318612508831),(1405,8486403092793753395252),(1406,982960057972650308992139182084),(1407,122407650373614628820762655),(1408,531472590288748551),(1409,16912425077),(1410,7379517371482253041727),(1411,12080586869),(1412,294929),(1413,1098999269451530309),(1414,53332488560705),(1415,7047444454062500708488),(1416,9002857885867424759941),(1417,5030641762942790006018224654885012),(1418,66497856883338167377436820),(1419,68727262240860),(1420,563009333827960868),(1421,53331213451272),(1422,15906472101),(1423,9445872502903752286414),(1424,9335174018562809831586),(1425,9076766473646993752159),(1426,262474420603587145679784525828),(1427,1153060609338359998),(1428,522476937181044741),(1429,16040960048),(1430,15906152580),(1431,9445872497403912192181),(1432,869296994543485073),(1433,14462535618802949144606),(1434,1787965339640979460),(1435,15053020599039849799746),(1436,5132053810960900752648628769816721),(1437,589329584920792348176835461254),(1438,60479918178381),(1439,9335065932172424052917),(1440,1459208065542299657),(1441,17594132267013),(1442,60480052568119),(1443,436899747496984607),(1444,66498668558093459783843974),(1445,66498668580611457920770182),(1446,283757016315592712),(1447,1153058960070008927),(1448,58035117810536889054576670),(1449,2150173129678439523142843855552528),(1450,876592),(1451,7932964725840985636894),(1452,9150454357554480742416),(1453,7121280982050014674960),(1454,1126030763626258622),(1455,869283245479673872),(1456,981897982156210240),(1457,74356059178275094828146838),(1458,531472588946726931),(1459,64875347238931),(1460,968380035039142047),(1461,68723839180832),(1462,2804229396311583113222),(1463,9445872510598051168323),(1464,9002880406064719110308),(1465,15906611372),(1466,5192923329946302326441720996429969),(1467,531472588476923911),(1468,531470389923471382),(1469,9445872510600199241915),(1470,62871780364728738858016908),(1471,62871559003799854209179781),(1472,67102393472023290447011975),(1473,563013732343971899),(1474,725166955476254736),(1475,56631426072631),(1476,4899209238),(1477,139102650900639),(1478,1153060607727427743),(1479,8744747586221180690580),(1480,63778855886884),(1481,1139545960554700990),(1482,563016480653590596),(1483,30239858483222),(1484,539803519761609985081052635269),(1485,138546250604604),(1486,4612208495364569530436),(1487,53332488593440),(1488,262462633392378466706752110620),(1489,876624),(1490,531458844581576735),(1491,77379443638467942919012514),(1492,2535588435189964629980699823538204),(1493,32038895686789422668677150),(1494,1004420927289032734),(1495,138552894521416),(1496,14610321265866765189166),(1497,531481387656945711),(1498,522476937315917860),(1499,544994935452770340),(1500,869298644079050780),(1501,4990022465304342295838578149130278),(1502,522473088689020933),(1503,1135029716073283614),(1504,1459210814321369092),(1505,860252403705200678),(1506,522476937315917892),(1507,77380587498732847067537556),(1508,1153060608667033781),(1509,869295345544487036),(1510,522473088353935396),(1511,20605184100368234123130393486312914948),(1512,544968543817842708),(1513,77380587498735597255950484),(1514,544992186538844167),(1515,1135012121739755550),(1516,1098999269787467924),(1517,9445872513900345000045),(1518,5369307206),(1519,3691249671),(1520,436892599463755784),(1521,19949194611138482535448580),(1522,108312969494662),(1523,4899209236),(1524,562985691508899871),(1525,2550308869),(1526,119860593524836),(1527,6778388485),(1528,544996034964398118),(1529,4353679326865233461257),(1530,9297974246605583335548),(1531,65893578449967793822720146),(1532,4280099517803394138117),(1533,531454995955236895),(1534,995374690807808016),(1535,1819512527936503857),(1536,981902380337037398),(1537,1108016365452378302),(1538,1108007568553853078),(1539,106115154485405),(1540,56628540112904),(1541,1139547607204798626),(1542,522476937181429805),(1543,981897982156275909),(1544,1004420927825969182),(1545,968375087236792479),(1546,1139545961628704990),(1547,11207573512),(1548,463906499438460975),(1549,68726255386672),(1550,53332622778400),(1551,122602056654880),(1552,9224480044422792798398),(1553,1008921229187940551),(1554,68725987065885),(1555,531481385039749173),(1556,9261364504478491115668),(1557,869298644079370268),(1558,30238717501448),(1559,9076798001593969074199),(1560,1351697),(1561,99515802632220),(1562,7121271974300132548756),(1563,633885753526367406501044404240),(1564,604171565363310545109981020308),(1565,896315842521899142),(1566,563013732344234075),(1567,64877025083411),(1568,9002857887516692086932),(1569,74357498236005667501949062),(1570,9445859000901500125390),(1571,66498484090639526938181777),(1572,56630687899667),(1573,62870636662092569238446220),(1574,9445859000902036611231),(1575,9002961470857877291149),(1576,963857187447693335),(1577,17614360195764928077450771906454241284),(1578,7674638256168252850309),(1579,531458295094239270),(1580,4353895502396931825702),(1581,4612235521360849805365),(1582,1035950524204638342),(1583,77380587548269695196299426),(1584,13221855397),(1585,9002898418264071094420),(1586,16040648871),(1587,77380587507742238902239262),(1588,59380137852945),(1589,6510313489),(1590,110514140446885),(1591,73751264213560904935178372),(1592,9002839869819446263940),(1593,1098999270055903380),(1594,436899747228942367),(1595,9445854496202495418552),(1596,436896997979717663),(1597,436896997979987999),(1598,4989943235330579381096770515427401),(1599,4353927053986092474441),(1600,62870636553997930703454343),(1601,74357424264358697190703278),(1602,59380138057776),(1603,77378373727300121617735825),(1604,8486511180285865664608),(1605,19608263106005427629073704767975866372),(1606,633883637721724649017456173201),(1607,68726389776452),(1608,463918595744276488),(1609,139104932839614),(1610,47832446959624),(1611,1153043563149664431),(1612,477902286077402023408285507729),(1613,53198824209243672341971077),(1614,9224471039422762508466),(1615,126455716831366),(1616,1153060608667295932),(1617,4899520529),(1618,563003285842878496),(1619,563003284903239712),(1620,9335151503865019818162),(1621,544969643463712790),(1622,68726255263797),(1623,53332488618013),(1624,2804229396312321228806),(1625,53329870954518),(1626,53330676203540),(1627,531476438915366931),(1628,16912425027),(1629,77379554490089513994952861),(1630,9445859000899956359327),(1631,463924094242054217),(1632,66527702065219),(1633,1044962122311262409),(1634,4462669916623847844076646281920645),(1635,1153052361591742654),(1636,119860593524803),(1637,4899495944),(1638,66527232024629),(1639,1121496924677243037),(1640,9445872506202152771741),(1641,77380587633871626241056925),(1642,598083),(1643,1153052361591603359),(1644,1139548160517439645),(1645,9187347846801680384148),(1646,531458844581601311),(1647,436884901674221599),(1648,56629010030623),(1649,1130540411641463015),(1650,40134322077713),(1651,47832447057928),(1652,562982942461566996),(1653,4279937388216808874004),(1654,6510329873),(1655,554009278781251606),(1656,35738154885151),(1657,9445746396615687798943),(1658,16980123805),(1659,563017031415767085),(1660,7382630465),(1661,463918595878494230),(1662,122602056712224),(1663,436899747228549151),(1664,66526292500502),(1665,7932955736241568268438),(1666,8744693534779314937998),(1667,16980476129),(1668,9445859000902037020887),(1669,262474118335261271873208705030),(1670,4353854987593344016406),(1671,51682885484599),(1672,633901773896676362166604251298),(1673,47832312832029),(1674,262463237744553761983627837444),(1675,4612208486565254938669),(1676,16040902799),(1677,55530907869257),(1678,531472588476825619),(1679,1648378493358686247),(1680,10133700628),(1681,51682885427238),(1682,1044962120431952038),(1683,136353804632183),(1684,1126026915335233695),(1685,57430876234641815261855886),(1686,1035941177416278159),(1687,59378997141521),(1688,9445859000901164343455),(1689,252563344724350999821138575364),(1690,1013429776952729733),(1691,6641386365669414961182),(1692,47833118138376),(1693,53332622811168),(1694,117653515968549),(1695,139104932970718),(1696,60479649685552),(1697,1008926177124515936),(1698,262470492037476332790507159556),(1699,14905446628855973863456),(1700,4353927053983005065238),(1701,8744747577974843482260),(1702,262472305979671133941301526556),(1703,262472305979617089645590052891),(1704,9445800424966601416864),(1705,864795044384989340),(1706,119687567288493311217205314),(1707,37783285817029995511898167),(1708,17043906764808),(1709,990907379897245829),(1710,309517956961044677848063229998),(1711,47832917008437),(1712,55528894365704),(1713,55530236583984),(1714,14905446623357811671084),(1715,53332622934089),(1716,1126036812013772990),(1717,56631157776439),(1718,4362371080),(1719,88255274414896243519307780),(1720,4899127316),(1721,4899340324),(1722,123315045764145496331927584),(1723,4990042272347147856988088348958871),(1724,56628540211208),(1725,563013732344012859),(1726,876609),(1727,17614360195767043919009538288874831876),(1728,1153058959534121150),(1729,3221536785),(1730,262474118076966323544475885574),(1731,1652879341253935148),(1732,16644907207),(1733,274854729056008853637237784620),(1734,2398315446753254703125),(1735,522476937315917877),(1736,68726389776437),(1737,6510092350),(1738,2150158270771006118244577152696359),(1739,105009199374389),(1740,9298028307393566179382),(1741,17614360195764928077464284904494039061),(1742,563003286044237904),(1743,30225949706249592599789572),(1744,20771337619641134942900394858547036164),(1745,55529699647496),(1746,5369307204),(1747,2150098843603716468584701136879620),(1748,531488534885449778),(1749,14647106653327127003140),(1750,14462706750639510192134),(1751,7248404551),(1752,59847953106111429574983815),(1753,436900846203625504),(1754,1139465687749017630),(1755,563013732344258651),(1756,855784546461073558),(1757,9334903781686459678748),(1758,9445872507299181199424),(1759,105015642783808),(1760,217710416314417),(1761,6752310066280509128768),(1762,14610298723676822274079),(1763,563013732344234035),(1764,8302025739449482346655),(1765,126455515504783),(1766,619044376771883155458056511638),(1767,9297870650066969813079),(1768,139103120662711),(1769,1107989974287311011),(1770,141304223498304),(1771,77682819034719982908260382),(1772,1153058958460068023),(1773,531485236082032695),(1774,67705896988974545163960372),(1775,1139537714419056815),(1776,76472860125378540301238336),(1777,98530332314965985953374214),(1778,1648376844091261006),(1779,138546250604636),(1780,4685793758563718549641738713292924),(1781,981897982156111924),(1782,14905446628856175190060),(1783,9335043392731595645076),(1784,1004414879304769590),(1785,1135026966690889852),(1786,1035947774888738918),(1787,869299744128016546),(1788,2535605765745018684318307206922268),(1789,62569327476830355533693064),(1790,14905446628856040955950),(1791,702640711069343772),(1792,4353823459647911550983),(1793,1098979476296196244),(1794,1153052361390153887),(1795,5132068673496107718045617410441361),(1796,140752388079727),(1797,563013731874275364),(1798,53199193144132843315757192),(1799,633901772789556433882197500052),(1800,11732629165076421984286),(1801,5131994375935408803559223275454609),(1802,1013398437381013534),(1803,7121262956101197283358),(1804,47830836420628),(1805,6789226077368565104663),(1806,633901773749012336486412435614),(1807,1004414879975858240),(1808,981897982155915292),(1809,77380587516756043213561952),(1810,55617340012292486455541783),(1811,56630217932847),(1812,35737819275296),(1813,8264965591174996852832),(1814,4503148070659668846165739286274198),(1815,418877101442646084),(1816,9150409306713055330424),(1817,72241804224151581202047130),(1818,1139547611298758844),(1819,98964436000820),(1820,963870385950048393),(1821,47832447057940),(1822,9335151503315934904479),(1823,1117015316825890936),(1824,9224480053219892256927),(1825,2150175607069896720337864199553028),(1826,9076843046387410321519),(1827,463924093772226582),(1828,1157562008867749952),(1829,531481387455668271),(1830,1013431426018943123),(1831,1126036810940031135),(1832,9334903780586948034588),(1833,7248404528),(1834,9224480044422792724655),(1835,815249950523097250),(1836,1044962114592628775),(1837,262470492369526738817313333252),(1838,619044377067098614631819894934),(1839,17614096576439607659686152916426702852),(1840,9297983259302731743356),(1841,32038895686789422534418462),(1842,19608263031720864063334200607175327766),(1843,160630891222355215170900775399415219470358),(1844,2150098845719631791801134055735300),(1845,126456051982423),(1846,66499000473372251483439244),(1847,62871780364728738858016904),(1848,141304223694912),(1849,4990044759108665685484267153645711),(1850,1153060608331341983),(1851,9335151503312847913117),(1852,633901773822614611312606175319),(1853,60480052453383),(1854,633901773896676362165463302301),(1855,633901773675207330947912835234),(1856,348491185511860379796876932613017036914845),(1857,130298906443829),(1858,522476937181675573),(1859,1139544860908855453),(1860,77380587615829188103946268),(1861,77380587521253595594268834),(1862,6509740049),(1863,77378373727266028099174416),(1864,32040297616817177495666694),(1865,633901771793477301443161743505),(1866,8818399452329718177942),(1867,5192923329946302317420227956301969),(1868,1121502422502916148),(1869,168797668231353643618488548762674710757380),(1870,131407076245671),(1871,4564012633351515192303627992744078),(1872,981897982156275784),(1873,7121262956101197553687),(1874,3549708914767125992665065009086470),(1875,1008892084880941089),(1876,9445872511700381974702),(1877,62871226944392128122421384),(1878,69822255308817260636004502),(1879,2150098845719558045365482201071620),(1880,2147663879),(1881,8486312982319238406196),(1882,53331213426708),(1883,14905446628856040955953),(1884,68009751991577410062631048),(1885,71334740861516989099909265),(1886,522450545680990253)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743024,get4 s2743024 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743024 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2db2282c6c10a09 0x170c5424ebf8942 0x34c63a38d30950b 0x2d9268ec6d91a39) (w 0x142c2d34b658db2 0x2fe635f8bf88b4f 0x34a63fc6d518fd 0x1b5c61340d38dca)) (q (w 0x3b06368852a984f 0x376a699c4171a65 0x1af45324ddb8dae 0x3b0e35b8a6294cb) (w 0x21a2705c6bb1c15 0x1af462d4869942a 0x298e35d8a6298b7 0x392a700c6d91c01))) (q (q (w 0x1d047444e4b8dae 0x388e46a8e229d13 0x100268bc6bd1a2d 0x1b6431b44018db2) (w 0x151620b85448c6f 0x2ab26aec62b1ab9 0x18b46c54aad882e 0x39ce14d8e729b17)) (q (w 0x1c4a762c6d10a5d 0x88c62c4ec78d6a 0x96636c82588447 0x37a262cc3051c49) (w 0x1d347454de983c2 0x3a2e36c852e9c4b 0x2a42092c6d90249 0x9c6bf4a918d6e)))) (q (q (q (w 0x4ee36c813a9aff 0x1ac45a480091659 0x165417e86ab0e4a 0xe7408282f90d92) (w 0x88e36b8222965b 0x363a6f4c5b91bd1 0x70c5f34ec98d7e 0x2c9c6ef8d109d97)) (q (w 0x3b3603d8c949bbf 0x7d638f81f50821 0x1a7e34f86ab0655 0x38b2767c2690ce1) (w 0x2b721e9c3d31586 0x51a56ec5c30cbe 0x361c32e4ed18386 0x3b4e0aa81a69b0f))) (q (q (w 0x2ce276ac20705d9 0x245c1f64b39873a 0x170c1ef8e54922f 0x37ee0558dfa9cab) (w 0x3b5e35086af0649 0x1b244e38b7b04b5 0x3b6600c884896f7 0x3b6e48585491201)) (q (w 0x25da4d4c2091351 0xda441c8edd8b2a 0x22a436389b506b6 0xbb276fc54b125e) (w 0x43c0a34ee1859a 0x251c31d88c69dc7 0x1cf449789b50dfa 0x251c39e88a8928f))))) (q (q (q (q (w 0x165441549479dbe 0xda403d8edf8e42 0x3b964da814d06b6 0x1b1c7728eb51205) (w 0x242a772c6fd03a2 0x744772873d17ce 0x3b9c5f3889a9dcf 0x24724a3c1d1128e)) (q (w 0x26a2773c92f0a9a 0x152c492873f0b12 0x152448e4ee79dce 0x35cc76d4ee9925e) (w 0x3ba477382b70412 0x3b9e2a4889e9db7 0x251e4a38edb1152 0x39d471189d90a09))) (q (q (w 0x1cf443d884f105e 0x3b6e2a389249c47 0x3b7a774c047044d 0x20a276fc35b06d2) (w 0x1f46d84eeb8d62 0x8bc228812f1b63 0x3bbe38389729ddb 0x277a778cbe71191)) (q (w 0x2f9c4594ef38ad2 0x1d2c63b83311deb 0x25cc4d44ef79de2 0x1c1c467894d0b2a) (w 0x16544d449739dee 0xcc477cc8b91046 0x7144b9874b18ee 0x1bd24b9c6c71dee)))) (q (q (q (w 0x224c44a83310e96 0x25ce36e86c712e6 0x3a8477bc3cb09b1 0x2f9c4d485810b22) (w 0x3bf62cd8dd09df7 0x1d2c77d8be71205 0x26a2778cef11dea 0x233c4a685950dde)) (q (w 0x207c749881a9deb 0x26a4383859517fa 0x3be43a583311d1e 0x73c0e28ef50e96) (w 0x1ffa778cef10376 0x6ec0e788411d26 0xcc43a5807b029a 0x217c44988951136))) (q (q (w 0x251c2a589731de2 0x152446649738dba 0x15245f389009de3 0x2034749884e9deb) (w 0x3be643d81c10362 0x20bc2ca83971d01 0xcc42a4887b1df2 0x152445b4e81835e)) (q (w 0x3bc477a8e811df3 0x25cc2a587070e9e 0x319a3a7c9470d8e 0x165466849738b36) (w 0x3a061fc896e99a3 0x7745ba835b05cd 0xf242eb84f3102e 0x2dd64978209111a)))))) (q (q (q (q (q (w 0x1b1c5ba88f110b1 0x2d625bac8a91cf2 0xe5c390840d0e02 0x216441c83c90b2a) (w 0x6bc0dd81cf038a 0x1c1c4be86c716ea 0x1d3c460894711ae 0x2d662a3890a8e03)) (q (w 0x24ba5bac92517ce 0xaf44cf4ef59352 0x162477a4efb881a 0x1c0446b89250e9a) (w 0x1c064a3874f1152 0x18a23a7ca4307dd 0x2c1c2ea828d16de 0x139c31d85690ce2))) (q (q (w 0x263c38f872109d6 0xc9412e86ab0d3a 0xea419f810910de 0xd6c55881471afa) (w 0x18a637482b707de 0xd6c1b48edd1045 0x224c363814d0e9e 0x29c44ad46298c52)) (q (w 0x18a24a3c6c70dfa 0x1c0437683e30676 0x4544b985d48c53 0x3bf42ea4973828e) (w 0x26a4467497392e6 0x2cda538c8951487 0xbb43b0823b16aa 0x14ac34884190a16)))) (q (q (q (w 0x3bf42eb84e71a66 0x3b7636885ff0d72 0x3b7442f86c71d01 0x3bd6363896e9dbb) (w 0x51c037810f1db9 0x29c45f38889029a 0x1c0431489730ad2 0x36ec7528aee92e7)) (q (w 0x20045538ea586b6 0xcdc35c81ef1112 0x22b44498863117a 0x23c44b98843115e) (w 0x18a638086ed0c52 0x22544a685951485 0x3bdc710497383a2 0x1ba42c885950b02))) (q (q (w 0x217c4d4887e9487 0x25cc52186c71d02 0x36ec5534973838a 0x218c19b88431002) (w 0x73c0e28973115a 0x1bb431481d10376 0x25840d346298e02 0x1754084859b064a)) (q (w 0x3c10a4961828e 0x2f406080ab04fe 0x171c4b081ed035a 0x166c0a381090dd2) (w 0x16041ee886f0baa 0x1c6c38c85910b2a 0x51c084833b0ad2 0x231c3ed40bd8dda))))) (q (q (q (q (w 0x11dc66140c190d6 0x40c00785230a9e 0x18ec3268a1d0182 0x1ac416e822f19b2) (w 0xc94190839f0d56 0xcec374886f1dae 0xc9a060c6c70dda 0x3020d6c1fd03f6)) (q (w 0x171c29280c187ba 0x42431480bd03db 0x20c210ac701028e 0x233a13fc821118e) (w 0xc9e5e888c706d2 0xfb4338835f1c21 0xc9c44a82b707de 0x143ab879b04fe))) (q (q (w 0x26dc44a427f8c76 0x9fc392835b17a2 0x1ba419282c70d56 0x2f410a83dd0d8e) (w 0x1bc44488f10c52 0x51c084810f029a 0x2f638086ed0676 0xc943558a6d0e49)) (q (w 0x16541f683a9051a 0xda46fe881b0552 0x21543af874f06b6 0x2f442288471082) (w 0x1bc084810f0d8e 0x23c4444814d028e 0x1c04376833b0dd2 0x22e205ec6290e82)))) (q (q (q (w 0x2ffc1f682890ec6 0x22f43a7835d1bfa 0x1d0445642159126 0x43c3af821504ff) (w 0x22240a6814700de 0x2f631480bd115e 0x148a0f6c59503d9 0x60421889d91dd6)) (q (w 0x1ec04481031192 0x4bc09481490fbe 0x165436381ed0212 0x25344018867108a) (w 0x7440d786ed0676 0xbb20f6c1cf0376 0x36c2193ce910596 0xcaa228c22f08a2))) (q (q (w 0x1d040f6464d858e 0x9fc05e86290e02 0x2f631480bd03a2 0xbac1e0822b0c99) (w 0x1ba41ad839515de 0x20bc1b4874e83db 0x9fe2c48595119a 0x1aac19283a913c1)) (q (w 0x1d3c1ad86e90e42 0xcec363827f14e2 0x18a6376814d0212 0x262442780c1105d) (w 0x1b1c6ea874f06d2 0xb9a13fc52504fe 0x9fc1ad874f146a 0x18a40a681150212))))))) (q (q (q (q (q (q (w 0xfac75b83ec84ff 0x1c0405e827e8c53 0x2f438381151a6e 0x1bc3af821484ff) (w 0x43c13f88af115a 0x8560a68147008a 0xb9c13fc2091b69 0x20bc2ca80c08c9b)) (q (w 0x9fc12140c1909e 0x81c54f427f856e 0x9fe13f8a948e33 0x8540a18115017a) (w 0x2f438381151a6e 0x1d3e2a388c88e37 0x20a44ec486f919a 0x40c29181810d62))) (q (q (w 0x38ac2ca84310112 0x213c406882f1202 0x3ab2478c6c710f6 0x26aa0d6c6e9035a) (w 0x82450f82ed042e 0x25ce2a3890292c3 0x304374807b12c2 0x1ae4376833b0386)) (q (w 0x22408181808183 0x151c54487dd12c3 0x34ca4d5c58900f6 0xb344a98531098a) (w 0x4a44d549e18d22 0xd6c4188851025e 0x278417682eb0412 0x24240e180c111e2)))) (q (q (q (w 0x2f429286b910de 0x222410a81af0676 0x524037807500f6 0x1bb42ff86d10e36) (w 0x151c44d40c18e02 0x304437c89f042b 0x2f438d814900f6 0x64469a80c88183)) (q (w 0x26a445c471b82aa 0x22dc39f88930b12 0x6aa060c0bd0182 0x28d62db89ab8156) (w 0x290e52989610fe9 0x18fc347842b0bf5 0x247410488c705da 0x2f9c037892d0f5e))) (q (q (w 0x227c35c88e3029a 0x2a9e26680ce94e3 0xc9c661c2091239 0x227c35c89210bfe) (w 0x267c115869e864f 0xc9a4cfc40d0e42 0x2f44448a710286 0x330c17643278e02)) (q (w 0x52403d806f13c2 0x1ae419388890bfe 0x1c0405e86d1113e 0x267c0fd869e864f) (w 0x7ec195499f8e42 0x1ba44cf81ed03fa 0x18ec463885083db 0xf1c41f8aef1942))))) (q (q (q (q (w 0x42408a81ed0792 0x1ae43a685890d8e 0xbb4104897283db 0x52403d806f13c2) (w 0x1b442ff86b903da 0x151c73941ed9112 0x2bbc1ec86af1d3e 0x21041e4899f072e)) (q (w 0x1ba42928109022a 0x217c3a685890d8e 0x52403d8214933f 0x19da0f6c1ed133e) (w 0x1fe210ac26704be 0x5340a3811500ea 0x7b40d781e103d2 0x7b60608701064e))) (q (q (w 0x218c45783e31d49 0x39fc2084327917a 0x3a8c0a344118816 0x1d341938411035e) (w 0x222435c86c70b12 0x224c4318337116e 0x1c0437680c103da 0x9243cf40bd817a)) (q (w 0x16042c888f28183 0x926149825a83db 0x3882193c5a71915 0x1654208c5810b22) (w 0x39dc4a38c5e8e03 0x3223cfc5890e7e 0x76c38d41998332 0xdb43c5471b8112)))) (q (q (q (w 0x10a44cd499f86be 0x1efa4cdc20d17f2 0x14bc57e850b1a36 0x2e4c2c88df093c3) (w 0x29c61de86e11d02 0x1b8439f85b91bbd 0x218c5384afd8dfa 0xbaa538c8430d8e)) (q (w 0x162457e4bf98596 0x242444f88411987 0x1b1c42f811b196a 0x36c607e886a9a37) (w 0x1b641648bf31319 0xfe453f4bf38236 0x1ffc68d88950e82 0x6bc5f9885f00ea))) (q (q (w 0x1bb419b8c95028e 0x2fce05e811b060a 0x2162526c0fd1499 0xfba68dc88d15fa) (w 0x36ee1b382e704be 0x346a299c6bf0a65 0x162416486c711de 0x23bc65a892491df)) (q (w 0x2402477c11b11ae 0x32d47668d1b8a96 0x2f447785490236 0x3b344b648ef97e6) (w 0x23be5f980bd11de 0x1b1c6efc5891d01 0x33d441c4df1911a 0x37c44928147038a)))))) (q (q (q (q (q (w 0x23bc05e8bf30236 0x3b344398dde9be3 0x153447786c7017a 0x3b3405e454d9be2) (w 0x28c13e80c69c23 0x25841fa87dd12ca 0x321c6688a4d1df6 0x20ac42583970b2a)) (q (w 0x1d2c2a588731512 0x6bc0e281bb00ce 0x384468d8149028e 0x37c405e86c70236) (w 0x227a1fac54d11de 0x46c44a8549196a 0x2f41fa8bf31152 0x153642f8dde817b))) (q (q (w 0x33d441081c517cd 0x152c44d854d113e 0x1b1c1fa88a9017a 0x165473e40bd97e6) (w 0x133c30f43f58d8e 0x26dc70a88248a9b 0x1c741ad85e9035e 0x3a0c65048ef8e42)) (q (w 0x2fcc1ad88e097e7 0x20a40ed8e0e97e7 0x2fcc45c887f10a2 0x1aa43558523084a) (w 0x23be2c486c711de 0x303c00c84210a45 0x2fce24c8015001e 0x303e2a784310839)))) (q (q (q (w 0x397a6f8c1d107d5 0x383e237846d084e 0x153a708c0490a59 0xe7c5214e5f8a4a) (w 0x75c47881ad08a2 0x213c4178595101a 0x12469941ad88be 0x11463ab8dac873f)) (q (w 0x352c04c83c11df5 0x14ba04cc3970302 0x1e9c21643c18a12 0x290e22f854e91e3) (w 0x2aea6d6c1191d61 0x79c24987210132 0x2662ca83970e9a 0x165437f85111435))) (q (q (w 0x1bfe10e80068927 0x90a09dc2030275 0x235440d4d8d9b1a 0x254c4dc4e73905e) (w 0x153c1ad88ef0b36 0x14946da8bc70d7e 0x165422f80bd01da 0x397a477c33b1ce6)) (q (w 0x6bc0dc88ef0e7e 0x23be22f80bd01ea 0xad4156806b1a29 0xe841f7814b067a) (w 0x1cfc390827b06b6 0x20bc37e8d070b12 0xe863638835104e 0x293a477c8ef1711))))) (q (q (q (q (w 0x19844218d810372 0x39dc57e873f06b6 0x22dc2ca86fd0b1e 0x3d447788631046) (w 0x1e7a2c7c6c7017a 0x22b4466882510ce 0x1b1c05e80f50b1e 0x207c6ef882e8b1f)) (q (w 0x254e67a88ef8d8e 0x9fa4dcce731045 0x163c08a814112a6 0x9fe05e80f512a6) (w 0x6e42c7cafd1035 0x20bc41283a10b12 0x4ea1d0c6c7103e 0xba418288af0592))) (q (q (w 0x3c407b813b87ce 0xebc1d582c90d72 0x255a6efcb891abe 0x19844228d810752) (w 0x1bf44338e7715fa 0x198473b4e738e7e 0xec45478a37107e 0x1cfc7398d5f0752)) (q (w 0x1b1c2ca86e10dfa 0x24846ef88cc9ce7 0x3d41d08e73124a 0x46c05e80f101ee) (w 0x2f407a827f12a6 0xe862a3882a84ff 0x21cc3cf4ddf905e 0x39ce36385471166)))) (q (q (q (w 0x7340dc833b0359 0xfd273bc8cd116e 0x29b273ec6fd1cea 0x1d40d64e7f851a) (w 0x39dc0a588b70676 0x3d46ef8e731202 0xfd20d6c27f017a 0x1bf42ca894718be)) (q (w 0x27e41b38dc487eb 0xadc03483ef07da 0x3c407b814b035a 0x39dc466892111c6) (w 0x9fc6ef8e731202 0x305a0d6c0bd01ea 0xf7419d8321056e 0x42408a8141109e))) (q (q (w 0x39cc45b88cd035a 0x2f407a827f1bbe 0x2bf45828d5e835b 0x1b1c2a388c910e6) (w 0x4ea57ec3050b2a 0x357c1d783ab1242 0x37f46a3413b8592 0x4ec0a582590ebe)) (q (w 0x233435c8d5f075e 0x22bc57e89251242 0x3dc0d683050236 0x3d413f8ddf01e2) (w 0x2f407a8953017a 0x171c2928a428277 0x9fe2738d32835b 0x8f403482891d5d)))))))) (q (q (q (q (q (q (q (w 0x2ac41f782e50486 0x20d407880f7056e 0x253407a8825104e 0x3d440f86c71d02) (w 0x1cec6cb882292a7 0x206c32f85c3148e 0x16042c888851c42 0x1bf407a89530ad2)) (q (w 0x6b409d49538dc2 0x2bf64148e12835b 0x1d7c17289c51bf9 0xadc0348ab107de) (w 0x3dc0028d7d160b 0xe7a62fc1d101e2 0xe7e29785310b42 0x317e0e88c5f0295))) (q (q (w 0x148a6cbc4310a9d 0xc84358822f181e 0x16543638a53132e 0x294e1ee86e11ba6) (w 0x200c5c286b115f9 0x23242188e8d0a46 0x317c2ca86c70fbe 0x294c0848129025e)) (q (w 0x14941ee833b1ba6 0x1b842e380f501da 0x4ec4a98cf5035a 0x12413f4afd817a) (w 0x1a0c0a585d704ff 0x303e42281bb0b46 0x9fe63d827f0d05 0x9fc42388551609)))) (q (q (q (w 0x3c407b81d10296 0x9fe07880f7181e 0x2114582c2b71b19 0x9fc08a8141027e) (w 0x6b42ff8afd04ff 0x2f409d895319ea 0xd6c59b898e95fb 0xadc03483ef0ec2)) (q (w 0x142c0e888af1afa 0x1b44363814b073e 0x5045824c0f83a2 0x3c407b81d1181e) (w 0x317e2178522981f 0x34a44d18e1f0a12 0x200c5c28e130cc2 0x46c6af8e8d0752))) (q (q (w 0x303c43388c9115a 0x1b1c07a80ed0bfe 0x6b42ca86e10dfa 0x2f409d895319ea) (w 0x46c51c49a395fa 0x17fc4d1827e9473 0x2f409d895319ea 0x2c2440b427f835a)) (q (w 0x24bc5c7820903ae 0x1ac441489d919b2 0x294c71884310a46 0x165437e86c70b8e) (w 0x1a43af4829911a 0xfbc0a583b31bfa 0x216408a81d11562 0x149419d82b71052))))) (q (q (q (q (w 0x24ec07880f701da 0x235c0d6890b11ee 0x2f44a98cf504fe 0xebc75741ad8276) (w 0x74455883ef17be 0x3c407b8829856e 0x33d446b88f71276 0x254c13f81ad1182)) (q (w 0x137a09dc13b017a 0x6b6055844d09f2 0x175c69d80491d35 0x1a0c2d388850296) (w 0x9fe08a81bb0b46 0x254e03d81d11609 0x254c28283f91049 0x3d440f882b1c42))) (q (q (w 0x219c4a988729347 0x2c1667a83f515fb 0x388c26c85bd1346 0x3d40c183dd171a) (w 0x1cf42a585490dba 0x20bc43d83f49347 0x2e3e0dd8b8887eb 0x303e40d831f1055)) (q (w 0x268c1fa80f5160a 0x1cf42a5854901ea 0x20bc43d8e7c87eb 0x197c2e18d3e9347) (w 0x3a044a98824960b 0x3d440f882b0822 0x33d457e8e7c9bbf 0x268c360854b1bbe)))) (q (q (q (w 0x2c1407a85490e7a 0x2bf6607882e9347 0x303e243848b0b89 0xf861f08ddf94e6) (w 0x165467a87210716 0x152c1fa89a315fa 0x14942a486fd0e7a 0x1b7436080bd01ea)) (q (w 0x15a4442413b8276 0xfd61ad89b68717 0x16447408721112a 0x2e3426c85bd1bd6) (w 0x217c36386e10dfa 0x291a4d1c13b07ba 0x166c3388afd8caa 0x59c39285d50c76))) (q (q (w 0x1bf415b83ef06b6 0x268c3a08895017a 0x1b1c661889f038a 0x291a4d1c13b10be) (w 0x16446f5865f0b86 0x4ec37e89a30b02 0x2f7c3088dec9347 0xadc1f7836d122e)) (q (w 0x22947408895122f 0x227c0e280bd112e 0x224c42f86c71986 0x226a4d1c13b1346) (w 0x20dc3ff8b0d035a 0x170c39d88810752 0x16042c88deb0cbe 0x1bf42ff89a30ad2)))))) (q (q (q (q (q (w 0x330c44f81830dc2 0x20de09d885f0d8e 0x2582440c5911bd5 0x3a3443587ff03ae) (w 0x424094812f06b6 0xcec15b8a5307de 0x165405e80ed0a4a 0x208467a889503a2)) (q (w 0x1b1c661889f106e 0x381a4d1c13b10be 0xd6c74687ff03ae 0x224c08d82b707de) (w 0x33d444a81d11346 0x227c41b88210b2a 0x217c05e80ed1986 0x20de09d86fd0d8e))) (q (q (w 0x20842cd8e110c21 0xad43cf87350f16 0x224c1d483ad0766 0x33c41f583ef1a72) (w 0x1b8437e8897114a 0x26241ad873f022a 0x162474088950372 0x210405e885f0d8e)) (q (w 0x9fa4d1c13b106e 0x229438382b7004e 0x3a0444a86d1112e 0x22a4363885f017a) (w 0x20dc42089a3113e 0x268c44f838b0276 0x2f609d88371082 0x344431d887d146d)))) (q (q (q (w 0x1bf442f870712c6 0x1604440427f89de 0x2c1473a827f0717 0x152c44d86ed0dc2) (w 0x2e2444d427f8e7a 0x21040dd81150a96 0x152444f86c704fe 0x32205ec13b017a)) (q (w 0x14ba01bc0370066 0x14341f8427f8a16 0x20de10487da87e3 0x103a440c0a30191) (w 0x82447a4963857a 0x294e0768b0a9347 0x2c1636389a911c2 0x3bda585c2c91131))) (q (q (w 0x16045394e078dca 0x2db2708cc0f1c3a 0x20e2709c2e7059a 0x387642c8cf51a26) (w 0xb24711c21f0621 0x39de1048bb69ce7 0x38ea741c11b1965 0x46c7394e91838a)) (q (w 0x34363688d0c9d37 0x1aca74fc11b1d19 0x2c21a4ea38a22 0x3a967418832886b) (w 0x1b1c2928e111925 0x384636d86fd0b8e 0x3ab670883a91a1d 0x3ac64218d131045))))) (q (q (q (q (w 0x33d470883cb1d5a 0x168c741881a9d5b 0x33d41e58eb11d5a 0x39ec1b94e119c22) (w 0x208c45c80f50d7e 0x39ee4578d6b117a 0xa0473d8ea51175 0x3a0c7444e7b9d52)) (q (w 0x33d473d85ff14e2 0x29c6363896f06b6 0x374c2a58e810c49 0x1b1c5388331134e) (w 0x1954649859b0db6 0xb7a538c6fd1ad2 0x37e359852301be 0x29c61e8818314e1))) (q (q (w 0x152c75084ef0ba5 0x15a42c88411038a 0x1b6c26c8cf514e2 0xf4464985bd0b36) (w 0x29c65a288928ba7 0xcc4458818f12fd 0x228453883d11926 0x2bbc1fc829d1146)) (q (w 0x174c42f8deb0a0a 0x35a426c85bd0caa 0x1b6c37e83d11926 0x20cc07a85328ba7) (w 0x2a6c44c4a719252 0x53254dc2c91d92 0x16546694d6981ea 0x3d465a4cd38d8e)))) (q (q (q (w 0xc443488cfa9cf7 0x1892744c6d9043e 0xc4c6494ea58a96 0x39d41f04313843e) (w 0x251c3908b7b0712 0xbe458e871e8713 0x2cbc2c885210dfa 0xf8636383910666)) (q (w 0x249448e8e77123d 0x22241b94c93913e 0x2bbc418828101ea 0x21fc495835b072e) (w 0x1ec69c437391ce 0x82c21485fa9cef 0x16042c88d429d5b 0x33960e08ce49d63))) (q (q (w 0x345275bc0f50a0d 0x347431b8e4b059e 0x1b445db820b0622 0x2912725c21f0bda) (w 0x363c1b94a458236 0x23be47788329b1f 0x344c07a85070c99 0x341c31d8d8f11de)) (q (w 0x33d4363898906b6 0x19362c48979160e 0x52a477c11b1c95 0x4540d88655135e) (w 0x23bc4498d371b7a 0x3a044518bb5040a 0x217c44b88a11042 0x1b44383864d114a))))))) (q (q (q (q (q (q (w 0xf8c683863b128e 0x1b1c4bc8b0719ea 0x34745b6464d8b12 0x46c10f87d3028e) (w 0x87c52249af95b2 0x87c21e8a449b1f 0x33ec2cd8de0948b 0x151c28488c90a5e)) (q (w 0x162453984b10a46 0x378668386c70dfa 0x38640d78e3d1089 0x20946f080ed028e) (w 0x267436885890d8e 0x38f61e085229c33 0x100453d83a91c11 0x1c9c4854e4b8236))) (q (q (w 0x1b64522890a9daf 0x3bae1968b3e9dbb 0x34fa5fbcbf702fd 0x2dec3308e75181e) (w 0x3a2448f8d61113e 0x21ec292807b0236 0x251e15b8947123a 0x22dc5908d63113d)) (q (w 0x247443d82b7128e 0x2c860e18d68928f 0x227c6058ce7116d 0x70c43d807b1642) (w 0x34fe2ca882f119a 0x3a6a6b1c6d51b1d 0x3b2444d4d698daa 0x39d624c84209b1f)))) (q (q (q (w 0x6aa522c6d91489 0x26fc725405d80ba 0x87c40a49bf8236 0x2b6c1458bb0902b) (w 0xa45b689f918fe 0x226417380d70596 0x128c31d80a506b6 0x82456c8a6b0bf2)) (q (w 0x35e35c8ccd0bda 0x20561048b911029 0x20ca5ffc7bb17fd 0x267c6a34ccd838a) (w 0x3a262b985d89c97 0x23d2764ce291c95 0x1c844ad835b0c76 0x23d637e82090d8e))) (q (q (w 0x3bde44281c51035 0x247a77dc1c5103d 0x2e344114efd81ae 0x33fe0df8cfe9dff) (w 0x1adc5da823517e1 0x3c0e2188d5a9e03 0x9e606682790059 0xd6c4d18373119d)) (q (w 0x26bc44943738c76 0x225474088a31b7a 0x19c24d7c6c710be 0x26bc32a8f059e02) (w 0x3a0445185ed0bee 0xdcc450889510be 0x126c31d8b070d8e 0x312a4d7c27b0ca2))))) (q (q (q (q (w 0x6d43ff88411662 0xe1457788210392 0xdcc44a885f072e 0x12ac58389af035e) (w 0x9ee13d86510972 0x8f21b9c1dd0199 0x9ec4ad44ab9dd2 0x51c0798bce84f7)) (q (w 0x23424d7c11b17be 0x195433086711e02 0x15b427389ae9897 0x234c46285d50bae) (w 0x1cdc1ef8844935f 0x26ba774c59b0b46 0x36f44568ee9129a 0x29cc31d849b1896))) (q (q (w 0x1b1c38386fd12b6 0x233c4338b7b133a 0x9ec1c88a310736 0x35c1fc8df484f7) (w 0x35e5f684991bd6 0x2bbc4a586630e6d 0x2c2c431439b872a 0x381c1cd887f10be)) (q (w 0x218e06b839b86b6 0x225444c82c918cd 0x166c2d18863119e 0x2c2c42f486386b6) (w 0x2dc5988b5b10fe 0x170c26d81bd005a 0x6bc1ad8e070736 0x253406b8395070a)))) (q (q (q (w 0x218c2ea85d109c2 0x211470f8e04805b 0x198c77485d5036a 0x28c44338b61138e) (w 0x16042c8802d0722 0x1b1c13d85690b2a 0x2de1e58336805b 0x261c0fa86511aa2)) (q (w 0x17540d786c70dfa 0x1eac2778bc081af 0x2e44594849d1aaa 0x210410488c711ba) (w 0x6f62d18b0710a2 0x6f41e883370811 0x374431d865104e2 0x2dbc2cd86ed130e))) (q (q (w 0xcdc0fa41bd960e 0x6bc37686fd1ba2 0x35c2cd81bd0bb2 0x16442b486ed0d8e) (w 0x3a5c5fe40d79dea 0x3bec77b81c5039e 0x1b1c38385d5035e 0xe7a0dec5950ad2)) (q (w 0x149c277814b01e6 0x215451c8e9111de 0xef45b284011036 0x168c36883a907a2) (w 0x148418041f5915e 0x194413b8b930d4a 0x9ee2c886c7130e 0x9ec1e881f510a1)))))) (q (q (q (q (q (w 0x168c2ca85690bb2 0x97431d859b1ba2 0x164436389870ca2 0x9ee1e8881a83eb) (w 0x7d40d781c51aa2 0x165436389870ca2 0x35c0de85a30b22 0x2df442240d79dea)) (q (w 0x7240da84e11006 0x6f62ea85d1035e 0x2ac065806719cd 0x176427084f31006) (w 0x168c6338845129a 0x20945b081bd0b36 0x15a42ca858104e2 0x1c8425a865104fa))) (q (q (w 0x1b1c06b86fd130e 0x7441fa802d805a 0x15a44bb40d7805a 0x19c20dec6c70baa) (w 0x7263f382ef051a 0x166c4c38b2b0e6d 0xadc1f683a9037a 0x138468241bd8d8e)) (q (w 0x2734328881b0156 0x12d42ca8bfd0822 0x1bf44c387210c76 0x6bc0df81cb03a6) (w 0x35c3638707037a 0x1064295402d805a 0x28c472840d7882e 0x7d605581a8837b)))) (q (q (q (w 0x38221cac26d0581 0xa34060439b8b86 0xfe477e889e8823 0x3a9a20cc87b0722) (w 0x247447a889f133a 0x213c1cd8c888fcf 0x13640d986e50dc2 0x1f9c2ca8eb1105e)) (q (w 0xadc1f783e90752 0x247435b8419119a 0xe6e1ad802d0d8e 0x2c144d186a917b5) (w 0x3d446344198d8e 0x20bc4c3863b123a 0x1b1c37e87210b2a 0x34323f3c02d0736))) (q (q (w 0x36044e183a90b36 0x23bc48f86e10cbe 0x238c3838ddd0236 0x213a431c6fd1242) (w 0x71c0d9880d16fa 0xce44ca41b3835e 0xfb41d484d90dca 0xadc4e684e10366)) (q (w 0x9dc13e886307c6 0x2474328825d04e2 0x261c25a863b0dda 0x1c842ca882f1d62) (w 0x227c1cd86c70dfa 0x1c92016c7e7005a 0x6ce1ad899f1cfe 0xe6e0e583ef1562))))) (q (q (q (q (w 0xd6c3dd84eb131d 0xe6e0e583ef0736 0x1f9e1638109132d 0x37ba431c4eb1d11) (w 0x6024bbc595020a 0x1e4c2bd4987989e 0x2c4a4d1cbcd0f27 0x1b1c0de8895020a)) (q (w 0xb20dec8250b2a 0x23824d7c5c70e82 0x238610488991c26 0x2c6a518c741119d) (w 0x3492582c0730852 0x1bc4964b138456 0x13ac2b985d09657 0x52c0348bce96b7))) (q (q (w 0x2d0a5b7c92d028e 0x2cdc5b78b4380de 0x17542eb856d09ce 0x2d6c3a088d3038a) (w 0x2d6e38386d101ae 0x1d825b7c06f1491 0x51c0a580ef00d2 0x218c2428b43125a)) (q (w 0x1d0446288d3038a 0x2d6e5ad85a10b3a 0x2dee32b844312cd 0x165436381051671) (w 0x2f043368bee9673 0x8244688a6b176e 0x13bc4bb81bd017a 0x17542e887a7035e)))) (q (q (q (w 0x35c38387930f1e 0x209437688d30da2 0x26bc2e3802d16b6 0x6bc4bb80bc96fb) (w 0x139c5bd85d711a2 0xb1c5b68532979f 0x23443e48a6b197e 0x43c44a80bd0676)) (q (w 0x6bc4fa8b848f93 0x211402687c912ee 0x142c2d3852b0a5e 0x2d6c4128bcf16fa) (w 0x26bc2e3802d0dda 0x8240de47c98da2 0x34ec2e881af1346 0x2f3c3e4847f09d6))) (q (q (w 0x1adc4d788d3104a 0xb45ad86ed0e0e 0x28c436880d70b8e 0x23823e4c5c7005a) (w 0x336432a835b18fe 0x205456c863b1bae 0x2f410488d1176a 0x200c5c28b39037a)) (q (w 0x16842cd879318d6 0x209446988c50b3a 0x1d0437e85a3108a 0x2d6c3e487070d6e) (w 0x6f62e3802d0dda 0x23bc59c80bd11a1 0xae46eb8803170a 0x19bc33b86550566))))))))) (q (q (q (q (q (q (q (q (w 0x21140de84eb0c7e 0x1d0446288d3104a 0x1f242d1859b16b6 0xb451885c7005a) (w 0x1a4444c41bd8b8e 0x205607688c68f93 0x37f2462c63f1399 0x6ca477ca1f0512)) (q (w 0x139c4db83ed0f76 0x175c2b4856d056e 0x72c06b8d3b0baa 0x14c20d9c6d11afa) (w 0x24b43b089a38a1a 0x82c4538069135f 0xa3411e824117e2 0x121417787b50512))) (q (q (w 0xfb42ce85a11aaa 0x263c277835f06da 0xadc36889b706b6 0x27d637e81cb0d8e) (w 0x1644475865f1991 0x199c39289670b02 0x211c6608a470c76 0x263c4fa8417115e)) (q (w 0x72c15b89b706b6 0x168c2cd86d11afa 0x218c36386fd0366 0x2f120d9c1bd0396) (w 0x43c3d78d331782 0x14bc496863b009a 0x142c5f787250a56 0x26dc2b4879306b6)))) (q (q (q (w 0x1c1c2ea85d7183a 0xadc36880d70d6e 0x35f40d986c703a2 0x1d6220bc1bd0dfa) (w 0x13ac462475989ce 0x6f43ac8417118b 0xdfc3208c0c882f 0x1eac3ca88ef1782)) (q (w 0x16846aa878f0f76 0xdfe277833f0b3a 0x225c42389eb12ed 0xdfa3acc9db104e) (w 0x26dc1f685d917de 0x1d643c982b70d6e 0x168c37e86c7107a 0x6cc0de8d7d0b42))) (q (q (w 0x74438384170b3a 0x6ce0de88c5037a 0xdfe1b682b107dd 0xe6e2b4856d0735) (w 0xe6c2ea859d0391 0xdb41af898f09ce 0x72c4db83ed06b6 0x239c49586c70e0e)) (q (w 0x6f40d982b70dfa 0x22841b387828393 0x75c1df89770f36 0x169c29788510236) (w 0x1c1c2ea87930a16 0x20c4473892b0da2 0x25dc450439b867e 0x1eec4288dfd03ae))))) (q (q (q (q (w 0xa341cd859d0b46 0x3364273863b0ce2 0x26dc1f6835b131e 0x203c15b88e71256) (w 0x20c437e86c7107a 0x6cc0de81c903a2 0x7260e885d88367 0x6cc27589cd094a)) (q (w 0x1cc21641b3837a 0x27e43bb407388d2 0xe6e3a987a6837b 0x17521dfc2a9133d) (w 0x355220bc59d0ada 0x15b459b47599b56 0x3b223cac5d70baa 0x10e44f048c58f76))) (q (q (w 0x47e08f863491cf 0x2112039c07308d9 0x268a31ac8431ba2 0x109c6aa89f9023e) (w 0x10f431b84690852 0x23be353861e88d3 0x1d824d1ccf51035 0x39ba4edc0f701e2)) (q (w 0x142c56649e189f2 0x80421289a493d7 0x1c9431d8bb70bee 0x26962f686b70d8e) (w 0x100a4fac43d1405 0xc1c4d282010d52 0x17b435b86ed0d8e 0x6cc6ea802c8807)))) (q (q (q (w 0xda466c882e934b 0x3ab4246889906b6 0x287c2f6863b0c82 0x2484471891d1926) (w 0x227c35c889f123e 0x6cc4d286fd1202 0x6e41f6448d8dda 0x291c1d4884f0c83)) (q (w 0x14244a2859b0e76 0x195416a86e51952 0x24743e98c7f116e 0x123437e891f0be2) (w 0x1b1c48089a5056e 0x23d444a448d8366 0x16240d9864d119e 0x6cc6ea848d160e))) (q (q (w 0x12342c489788c9b 0x25ec6de48998c9a 0x1f4c63f88ad0caa 0x226446888c9119e) (w 0x3754326848d0b12 0x82469b464d8366 0xac3b087af085a 0xadc12082430442)) (q (w 0x27d45ee8d39093a 0x10f4522807b1892 0x22660d9870719aa 0x26a420c80f11afd) (w 0x236c44d8903056e 0x16245838d7d1132 0x26da20cc64d091a 0x368c2148b2506be)))))) (q (q (q (q (q (w 0x26e46da81c315b6 0x1ec62489f51a72 0x262244cccd5148a 0x70c1f78a1f86b6) (w 0x35f444c882b056e 0x6cc3638419133a 0x1066326848d0b12 0x106244cc92d0f5d)) (q (w 0x367a20cc48d0e7e 0x90c27482210056 0x1ec4fa8bdd14de 0x24f2110c43d1892) (w 0xd6c45183ef0386 0x1c1c39f898911ea 0x1adc15b85890d8e 0x106432681b31252))) (q (q (w 0xd6c4704419891a 0x324c31d863f0e4a 0xfba246c91d113e 0xd6c1ce864d9d4e) (w 0x3b4444c8bc091c3 0x18ec4178bc5139a 0x100c39280ed020a 0x117c363848d11c2)) (q (w 0x2fbc56c86b70832 0x37541f186fd056e 0x1bb40d988e3123a 0x43c7684403805a) (w 0x18e43c586110ebe 0xfbc1f6835f06da 0x100c2ca882f0386 0x2b646ea82b717de)))) (q (q (q (w 0x238c368891d0bda 0xb60d9802d1242 0xb21afc5111439 0x1062016c4190a8e) (w 0x4bc19544038a8e 0xb4201891e8833 0x2de467d402d8366 0x12360788ee28807)) (q (w 0x14b244cc02908d5 0x32da223c119088e 0x184472548f58a1a 0x182249ec1c31da2) (w 0x2902184ca7b0612 0x1df43c087570c22 0x28760d8814a8c13 0x245c7684a31822a))) (q (q (w 0xce4596882f0386 0x238c37683050236 0x2f40d983e31242 0x2a1c1094917805a) (w 0x85c685832b04ba 0xea41838201047a 0x24241f6806901da 0x14940c181b91a72)) (q (w 0x267a566c2d507c6 0x18441f783ed0512 0x25da4cfc1c31da2 0x4244cf882f03ae) (w 0x203403482170656 0x238c5848243047a 0xf7416a82b71242 0x1fd41178244933f))))) (q (q (q (q (w 0xc1c07f81071c56 0x2b34427899f0402 0x238448b88b705aa 0x1b1c37082b7017a) (w 0x248401685ff0dda 0x23860d989a507c6 0xb2473c8e70a59 0x25e470c4917817a)) (q (w 0x16240d98dd50236 0x148a4cfc8e1122e 0x9dc3548651095e 0x2f4c5798874895f) (w 0x1624363874d0722 0x2a5408a8de090eb 0x21d40d986d11baa 0x26964cf891711c2))) (q (q (w 0x209403d8a311529 0x269408289791192 0x245c2c481b3133e 0x1d7c6a3499f91c2) (w 0x3b4407780f317be 0x33c46be858f0386 0x35ca2c7c5890d8e 0x287c2c749a5856e)) (q (w 0x1b1c7018b2d0b12 0xb418283390236 0x1bb400288e1122e 0x26da002c99f07c6) (w 0x70c4db402d8372 0xd6c01689b90b1f 0x267c0d9899d1312 0x23842c48917000a)))) (q (q (q (w 0x16470873f0d8e 0xb63088a410ebd 0x3b3471d81c31055 0x26e47658796943f) (w 0x6ce0d98909143e 0x6ca113c28b044d 0x267c00280ed020a 0x2382002c8e1122e)) (q (w 0x1062002c0050a8e 0x1f4c49b41b3845e 0x363c4814419925e 0x10644854797920a) (w 0x33d453847d3800a 0x23861648a4511a2 0x18ec7418cd11055 0x238448088c90f2e))) (q (q (w 0x226a3cbc0051ce2 0x1e5e3cb88a3148a 0x3842470c62513ed 0xcc447045d38ba6) (w 0x233445b89178db6 0x174c468499f924a 0x39c44cf89d5126e 0x23822e9c797000a)) (q (w 0x245c45948e18dbe 0x39c42e9890b1192 0x23822e9c797000a 0x22a444a88931d32) (w 0x1473887970ba6 0xcd431289a68ba7 0x174c3e983e3060a 0x174c4a98ee48f2f))))))) (q (q (q (q (q (q (w 0x16544a38a728fa7 0x249403d8b21105e 0x1436386fd0fa6 0x1cf449b47d38ba6) (w 0x23863e9800513aa 0x1f4c470873d1249 0x3b7c1f747d3800a 0xadc0e886c70dfa)) (q (w 0x1cf42e987d31202 0x1f4e00287d31216 0x175c2cd873d1719 0x74418f884109de) (w 0x22a444f889b1126 0x142e987970fa6 0x1446a8e1c8ba7 0x1e5e0028a451182))) (q (q (w 0x8243cb8d6d11ad 0x152403d8005125e 0x152449b47978ba6 0x1e5e2e980050f2e) (w 0x143cb85491215 0x152445447978ba6 0x142e987970fa7 0x175c73c88c08ba7)) (q (w 0x20e42778d63038a 0x267421e8005124a 0x358c50488b68f2f 0x174c312879706aa) (w 0x28244924797887a 0x1e5c39e8005087a 0xd5467388ba8f2f 0x2674666807b0c4a)))) (q (q (q (w 0x247c00289370ba6 0x1e5c49b873d0f2e 0x166c3c44797800a 0x22cc10f811b0626) (w 0x242c2e9862506aa 0x1cf43cb8905000a 0x1e5e00287971216 0x2c9c08a859b1dad)) (q (w 0x23541ea86e510b2 0x3b74460888d12f6 0x1e5c2c48005126e 0x1cfc3cb85490ba6) (w 0x39f442c45d38f2e 0x22340e581bf1072 0x1b8467e8b26837f 0xadc00281bf1342))) (q (q (w 0x166c68741bf89de 0x136446089c30752 0xfe44ee8e070cbe 0x174c0df88d70dc2) (w 0x14485888d124a 0x34a44e3898e837f 0x175c63d859b10b2 0x13bc44686c70396)) (q (w 0x1e5e00286fd056e 0xe7466c863b1399 0x1bf4002892509de 0x23843cb883891c3) (w 0x14492870712fa 0x1448585d3017a 0x17d412141bf837e 0x13bc15b8b1b139a))))) (q (q (q (q (w 0x1e5e03d8ce68beb 0x17d445c48e183a2 0x302a48bc07b11c2 0x1ec48b85f510fe) (w 0x1b1c1c44917817a 0xea455843898dfa 0x16042c88ea109b2 0x21cc60582b70712)) (q (w 0x6fc36e8525122e 0x245e2e980bd07c6 0x21ec6058d3f0711 0x149405e89171a36) (w 0xf8c2e981bf0dba 0x245e4ce80bc8713 0xe260df873d0711 0x6fa4a3c6f11659))) (q (q (w 0x302a4a9c3891dde 0x22b24bdc3e110ce 0x71403d897b19ce 0x2f41f088c9104a) (w 0x6fc4a989170712 0xf8405e49178ba6 0xe2448b8749119a 0x15240dfc5d3037e)) (q (w 0x1b1c17b89888713 0xc1a17bc0bd0b12 0x1b1c6508721095e 0x1d0a1f0c8750b12) (w 0x235c15b83e106b6 0x20e40df82f710ea 0x142e980bd133a 0xd6c2c742f78712)))) (q (q (q (w 0xbdc59f8b2f11ae 0x174c05e899d1072 0xe2400281bf0b12 0x19920dfc1bf0e7e) (w 0x319429d42f789aa 0x1cd439b86a90d3e 0xd6c5cd43e18dca 0x1d1c0f48dd1081a)) (q (w 0x13c449088130b66 0x2292257c3cb09de 0x24ac2fc82090072 0x12bc48385431242) (w 0x18ac5aa8ba3054e 0x12be45e89150c5e 0x12be2578d7d11a5 0x2e8a2a1ce851255))) (q (q (w 0x150448a474389de 0x24ac35b84ae8e93 0x2c72257c7491276 0x2b7c51587bd0a0a) (w 0x229462d88d28e93 0x18bc31686048f7b 0x6140c3814690eb 0x18bc3168602830f)) (q (w 0x254e1988b62922f 0x369a4bdc2b70ce1 0x32b448e49898432 0x19061d88640931f) (w 0xc424cfc63d0ce1 0x3c407b8989166a 0x16e44f849b98592 0x287e00288ca93ef)))))) (q (q (q (q (q (w 0x28ae0a58c2f08d9 0x121408581110ec1 0x29c608481489483 0x2a560fe81ff0d65) (w 0x2b360e681b90ff1 0x2b3442281b71005 0x18e031832a95b7 0xc0a56fc5af1bb1)) (q (w 0x144544303865a 0x151c2e94af39dce 0x2c1e31286f48ba7 0x1d3418180bd0ba5) (w 0x142a4888c8607 0x2bcc07a8b748ba7 0x6bc2e381e71072 0x152400285d30606))) (q (q (w 0x3892181c5891dd6 0x174e3838bcb065a 0x20b2579c53d10ed 0x1b1c07680f50132) (w 0x14f444e89111352 0x90a04cc74d0b12 0x82403d8a4b0506 0x174c57980988e9b)) (q (w 0x1d46ac40998606 0x174e3718c148607 0x371a4d4c009026d 0xde45d5467d8cfa) (w 0x19e438b4a4b86e2 0x160c1af47158e2a 0x116e29c845a86bf 0x14e632f84531419)))) (q (q (q (w 0x51a506c3771d6d 0x248a00fc14b003e 0x1c92491c6e30b66 0x7a406747258dfa) (w 0x2c761ba8ebc95e7 0x181a590c56b0909 0x2f540a580470092 0x2cbe5cb83ec964f)) (q (w 0x52c16780471a29 0x2cbc187830b003e 0x6a023c6d316ce 0x2cbe2b48575103a) (w 0x2ce60768e911865 0x2cfe2b485c91c79 0x1be46778d950621 0x1c3c33e82650df6))) (q (q (w 0x139c59f87151632 0x2cfe35b86d10c3a 0x2d6e38a8df90e1d 0x2d6c2b489870a45) (w 0xacc3ef838f03c6 0x19bc33b89cd050e 0xb8420987d9167e 0x1adc00287e10d96)) (q (w 0x261e00d80390fb6 0x1cca59ec4eb1679 0xc6e355831b0c16 0x2a825adc63d0cdd) (w 0x9b412d89e3069e 0xf2c30c840f0816 0x1bec37c8d5c9543 0x2dd66c5866e96c7))))) (q (q (q (q (w 0x2d3e53d8b4f0a59 0x2de60f38a8d0815 0x26ea5bec0db0271 0x1444e4bb7839a) (w 0x1f6c656886a9797 0x2f4e1b583e8979f 0x2f5636d873d1d51 0x2f6e28786c71529)) (q (w 0x7ca5fec4ef19f1 0x30360ff81fb0026 0x3b0260ac6cb0601 0x38ba625c50b0aa6) (w 0x21b45ff4c4f8942 0x1bf45ed4c65910e 0x2e0c37c8c6497b7 0x1f6c31e89bd0ce2))) (q (q (w 0x5c67c84e909ca 0x319632a8013001a 0x1f6a633c2b7133d 0x4c0068017137a) (w 0x2f6e3718bda9913 0x1b8c26b84dd10f1 0x2f6c3f54c938356 0xd6c5744ca1800a)) (q (w 0x32fe31e887e996f 0x4c0fe8c3305fd 0x1ec2fa4cc183f2 0x3400b87db0beb) (w 0x2e3c4244cc98026 0x5c68181090266 0x7ec009800d03fa 0x1ba43138c0c999b)))) (q (q (q (w 0x117c504843d1106 0x2bac4334c0d90ee 0xcc46064aeb9992 0x33244338ccd15d6) (w 0x5c12687f11b7e 0x2bae6648013001a 0x1b64443886d11cd 0xf3c4484c0d95d6)) (q (w 0x19ec3468429037e 0x1b6422f852f181a 0x22321e7c87f15d6 0xf3a1c4c0050712) (w 0x2f621e7caeb0236 0x10a60768145156a 0x220c25e86271675 0x19542228d8b05de))) (q (q (w 0x19dc3378649050e 0x21ac2b8856b0c7a 0x7ec36386cb1122 0x117c443886d03fe) (w 0x3400b87db09de 0xe3c259467b8026 0x3bec2148a8110be 0x17442b4850f0cf6)) (q (w 0x1f6c35b8c1d035e 0x219c277845f0dda 0xf3c3f58aeb1992 0x19ee0098017001a) (w 0x1fac33d85411119 0x4c0068017079e 0xf4443e8736879f 0x21dc2d1883f0e8a)))))))) (q (q (q (q (q (q (w 0x332443384ef0a82 0x1f6c31e83cf0b36 0x2244009800d002e 0x1bdc2b88a628cf7) (w 0x1b843f4873b0f22 0x20fc441865d07a2 0x221c43685a308d2 0x166c5758cc910ce)) (q (w 0x132432a86bb1b6e 0x19dc3378287079e 0x28aa234c63d09de 0x166c2e5888d80f6) (w 0x1a1c32385ac9677 0x2cec2ec8a630376 0x11a43f5850f0dc6 0x21b4009800d002e))) (q (q (w 0x132435d8db7110e 0x2bac369866f079e 0x19ec47c863d09de 0x4c00680170fb6) (w 0xe2443b43cf9122 0xe2622f83cf17b6 0x4c00b800d1941 0x5c00683cf91f2)) (q (w 0x30ac18044698026 0x7f438a86cb0aea 0x16b607684c983f2 0x15c43c687af0855) (w 0xad401487151706 0x37c41f78a11050a 0x221c2d687df03a2 0x3447c86b50712)))) (q (q (q (w 0x224431e8013002e 0xd6c60a45ad88d2 0x7e40fe885f0b5a 0x355476245ad81da) (w 0x1eac43b892d0cf7 0x1a34215853f0f5e 0x2c642fe85f90ae2 0x1ad4439888710da)) (q (w 0x1eac08c867a95d7 0x3afc29f842b10ee 0x26f438a86890ae2 0x3c457582e51422) (w 0x21b431e85ad01ee 0x22441c48873110e 0x5c00688f908d2 0x15ac61e45ad8026))) (q (q (w 0x16b62d6887e8cf7 0x7f4180835b0991 0x2aba264c6cb03f2 0x2cee3f88aeb865a) (w 0x7ec0fe84c91672 0x4c00b800d0072 0xd841b784108993 0x38ec5edc3ed133e)) (q (w 0x74448482b7136e 0x217c01c84c90fbe 0x21fc31e8887118e 0x3423488910b5a) (w 0x21ca234c013002e 0xe2623483890a96 0x11a61c4854910f5 0x4c00b800d079e))))) (q (q (q (q (w 0x5c3698b3a879f 0x7ec009800d03fa 0x224437b8c888993 0x1b2c28786e3152a) (w 0x2bda2d6c3cf06b6 0x87c2cd88830dc2 0x1a2c34483110a5e 0x1fc408d8c891677)) (q (w 0x21dc1ad83ff065a 0xe9426488910b5a 0x23e41268257079e 0x4c00b800d08d2) (w 0x22441ad8c88981b 0x46c59d4c15879e 0x30543a38aaf0fe2 0x21ec0fd81fd181a))) (q (q (w 0xf3c1d284c90712 0x11a447c824d04ae 0x21dc0098017001a 0xdc42c743a58b5a) (w 0xf3c448801b0993 0xf3e0098017001a 0x1fc4766854710e5 0x3b41e7886716e2)) (q (w 0x7f436583a50602 0x341c4887b03f2 0x21ea1d2c013002e 0x1fac1e7c3890a7a) (w 0x5c00683a50b5b 0x6e442443a58026 0x220c632861e8fd7 0x28bc67d8867886e)))) (q (q (q (w 0x46c3ef81ff03f6 0x343ee88770fe2 0x15e2439c0170026 0x1c446f686430f8a) (w 0x142c574830f19ee 0x151c43986910d12 0x1f7c44387f10236 0x57c36886b5071e)) (q (w 0x1b2c082830106b6 0x1444881f903fa 0x11a447c83cf10ee 0x21ec009800d002e) (w 0x1a388c3a50712 0x1424286852300da 0x33ec433853080db 0x1ec0a4802700da))) (q (q (w 0xcac08485470fba 0x1c4415b83e90752 0xb8443681ff03f6 0x1ad41c787df0b16) (w 0xc041ad815f0da2 0x7e40fe86cb020a 0xf3c43b80051122 0x3400b846911f2)) (q (w 0xe941c4887b0026 0x27d437488828e23 0x10942a387dd0672 0xe3c38886a30a46) (w 0x4142c58cc10602 0x57c1e788770d96 0x21ec0fc81fd074a 0x5c00684690712)))))) (q (q (q (q (w 0x24424c41f98026 0x76c2c58a350302 0x20fc076881f06be 0x33c42838a0d0752) (w 0x14943f8813d1abe 0x4c002889106d6 0x374a1d2c00d002e 0x1ff41d286e50676)) (q (w 0x9341d1836b176e 0xe2443d87df04ae 0x1444881f910d6 0x5c006846911f2) (w 0x1fac1f543cf8026 0x3400b83a907ba 0x1ff41d283cf0026 0x9341d1836b176e))) (q (q (w 0x1444887df04ae 0x11a447c81f910d6 0x21ec0098017001a 0x19ac53d43a38712) (w 0x4246c8822117ba 0x10f44df87f11b86 0x21b40fd81fd049a 0x1444881f910d6)) (q (w 0x5c009846911f2 0xe8c3a383e3001a 0x115a0fec38910f6 0x32fc337422189a6) (w 0x23e40028891049b 0x88430f865508d2 0x1b8429287470b16 0x151c3ee81fd1106)))) (q (q (w 0xe2443d83a303ce 0x7fc00b8013001a 0x32dc0be43a583f6 0x169c048852f1a9a) (w 0x15844248499022a 0x1ff42cd85b90b5e 0x13a427284f105f6 0x187c32f83a509c2)) (q (w 0x7f444186e10442 0x79c2c585470fba 0x95c0ff81fb02be 0x1b44292888710da) (w 0x11a447c80051122 0x1d1c0098017001a 0x8861c4887b0746 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,16979533911),(3,19949194611137382822494212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,2147663877),(19,3221397509),(22,122406432757871135072337926),(23,846777897163235461),(27,7674732831760427630725),(28,12147499094),(35,2454434025279855001540276064092182),(46,67102725648525156399890567),(49,74356280566225577106915463),(54,332152146886732073521945629364070679486468),(57,11953940563712092479558),(65,13422952585),(66,12886352016),(76,139103321989303),(82,1139544861982597308),(89,113260906021007),(91,1116998823279272116),(94,139103724535895),(96,32038858770779428822024222),(105,9224444015624163000482),(107,64877494984771),(110,8191075032088595030158),(111,41543364945224170936755318475294425268),(115,100067639189659),(143,14647106643980540108804),(146,423386199232012295),(147,212945636025492529259076435972),(157,1139537711398051893),(195,52231030431764),(198,67405731857672160349945996),(202,67405731727066671241920652),(204,552184127567573824471785635976),(214,71939609662745419927773329),(217,74357461157846294518292615),(222,1301576577401798660),(223,16980181079),(228,53332488618049),(246,1139547059999326328),(247,6509723665),(248,139104194404535),(249,609136625549358436973267959942),(250,67103020796430335752749201),(251,222108194734179),(252,1482915),(254,89617110589513),(263,10773348927599370608644),(265,11544076420),(266,5369077797),(272,10940031063),(273,56628540219439),(275,10847185470978571689990),(280,75566645376010738036424871),(281,126455515504774),(290,824256599485046934),(292,860289795288826018),(294,89618587172944),(296,7382630445),(298,119989097659022580941733892),(300,47832446869511),(301,102266259734690),(313,66497856833787026402869393),(316,515044718533180521813973803150),(317,869299741912186908),(319,531476439183843350),(353,123159329702032),(354,1071984270166769830),(361,163425616602537183589726994436),(367,837769598330101906),(371,32988905898004),(375,262470492037476332793191841836),(379,131407076188334),(380,846777897163456660),(381,9445746397715199426717),(385,2080555025),(387,74962403692009473789165716),(388,35667370426246371828293687),(389,34088551759894),(393,9335174019656951717910),(397,77380329302886251333312679),(399,53332153016351),(400,855785096552431766),(403,19608263106004520602658591620330676228),(404,106115154485398),(417,9224480044421651202096),(418,29139608338437),(420,35667591764654508688728102),(424,8043649714781443809426),(426,1153058409375260853),(431,14698143901),(441,62871263855894124295209100),(445,136353871233096),(446,307041168638452088749129302044),(447,35737148063773),(449,75564985024913520790331549),(452,1335393),(453,1139532215585505332),(458,105565801291950),(461,1463706163987136516),(463,19608181983793746379245087631119294468),(464,123705527697436),(465,12886237271),(467,1135011022027219100),(476,1432179870104207390),(478,106115690315806),(479,14905446628856040923165),(480,950324398870159382),(489,4503148070054836992469201363058833),(490,105015642783906),(491,105014904504479),(492,8523220018653901873302),(496,9445732883066818846870),(504,531476438915145747),(506,12684107808),(508,1139537712271302818),(512,47833453936695),(513,35667112099764048738312214),(514,40135328849937),(520,33551602487808252008824862),(521,80273342496835),(523,436899197472735261),(524,9150620954450769551415),(525,224307217989731),(526,887298196832829572),(527,896305396087570564),(528,950348591616016516),(529,124804368744580),(532,73752592532202717108772885),(533,1459208065542299652),(534,1459221259950268420),(538,130305551278227),(541,531481387455864905),(546,563013732343963701),(547,56631157776391),(548,12027736546106405347334),(549,12027736550504854511622),(551,9298199462874392264801),(552,252559717282651716904162476036),(555,963883583378350214),(556,1035941177416278150),(557,1035937878813892742),(558,1035945575865442438),(564,2039971),(569,522473088689348653),(572,9150553421901131186296),(578,15053020595190753755202),(580,923326993851793540),(582,47832312840211),(583,932334193106534532),(585,1139532766213562525),(586,986377388634980484),(587,436896996973273119),(597,88859811120687052333809673),(599,7181353014),(601,66498668612138854335643805),(608,6375989296),(612,8389140509),(620,1153060609338237118),(630,563003284902903825),(642,139104932700348),(643,544968543952085012),(650,968373436358566035),(653,9224480056518695600277),(662,51682885550102),(665,55528894382100),(666,1121527164670107874),(668,1044962122311327951),(673,522476937584328757),(674,262474119257666047147497807878),(678,74357461319990176701268134),(683,35667591764660558150385714),(688,1004404982089474194),(689,116010960257179),(691,1013430877135978650),(711,4362567709),(722,436893149621911583),(723,64877293658143),(726,734167012603887702),(745,1139541562709754071),(759,218259904036963),(760,1884387),(762,55531847360577),(772,89160972718468832767918086),(775,9187550532977523703905),(776,1823994134915096582),(778,74357461301979076927676551),(780,9445773403368434622639),(782,68726255394893),(788,14905446628856108064800),(793,43984693362735),(794,9335052387280023371806),(795,56630687752199),(796,531481387455733807),(800,35737819283487),(803,563005485335814217),(804,68726255132717),(805,13429788191944442880044),(806,8264843959344669622320),(807,16913375404),(808,15906472108),(809,16913375373),(814,1648378493358686254),(818,131407076245678),(820,9150553400457030238240),(825,59378996994056),(829,563013732344275035),(830,68726725247027),(833,53332152991775),(834,9187442420738211446838),(844,124809335308436),(847,1130507972356915350),(870,292188910518474554870438731826),(895,163424709834326936883669647364),(896,139103053660188),(900,37783470284472382948671549),(906,68726725247036),(908,88859811120689798562496517),(909,557121078272726585324201902213),(910,9445872513900345000145),(913,4353895510643671613462),(914,1139544861982818492),(915,463922444504735766),(918,9482725463602595774642),(923,140753462083774),(924,1351821),(929,7181443145),(932,77380587629335038781726882),(934,55530236583983),(935,123707943616576),(937,1751936540138848260),(938,67102393472023290916814995),(939,1769950938648330244),(940,2150175607069896751868562370510852),(941,1121500773102297238),(942,1751958533056086060),(943,1823994134176776196),(944,1842008532686258180),(945,55528894365734),(947,3219733),(948,3252501),(949,9445602263833278406813),(950,3350805),(951,7121262956098378498064),(956,3252517),(957,3350821),(959,3252519),(961,1769972931565568044),(962,704579),(963,1783483730447679532),(964,423386197419933718),(965,1819512527466643500),(966,1842030525603495980),(967,14352044320389790793794),(968,14499618272979467206722),(969,307041169708493860410606764060),(970,123314344747336647575863325),(971,47833655205920),(972,563013731270230075),(975,76473561142188486824312989),(977,43984559145005),(978,563013729055580196),(980,2761029),(981,3252549),(982,3318085),(984,3187015),(986,3252551),(987,3318087),(989,14942340130748496445506),(990,7084360440965059412075),(991,14610298737421724516418),(992,1121500773102297223),(993,3318097),(994,3318109),(996,55530907729973),(997,3318111),(1001,123707138703412),(1003,262472306053458110236139733022),(1004,80273342496875),(1005,80273342496868),(1006,900800198816596040),(1008,1134987379439861884),(1010,3285357),(1011,855785096551489559),(1016,819735405523927094),(1017,1035908187637710950),(1018,1008886589873487968),(1021,136904768495797),(1022,657604719426961424),(1027,1747438441694011396),(1034,81920864854069),(1038,990910128676315293),(1044,262472607214889254981667536900),(1051,657599221733957669),(1054,9335178535350804422673),(1060,711649014467035166),(1067,2150185509078721687468452836917285),(1070,1126036810940031166),(1072,9261373532570748764310),(1073,53331481591837),(1074,9002961468658854166676),(1076,6678505075586893078685),(1077,810728206269186100),(1079,98962489540660),(1080,9445872510600199495884),(1082,64878367531046),(1084,74357719556396108056346774),(1086,16039903312),(1088,62870046294216368882516103),(1090,53332488675359),(1092,5838635015),(1093,8301958157414907936913),(1094,74357129229057795260227616),(1095,15053034108739421585474),(1100,328801257114370053),(1107,12027736546106405347376),(1111,1491011),(1112,9334921797192467628192),(1119,4362584081),(1122,2150158270771006118245676462899229),(1123,59380406329364),(1130,139103321907359),(1134,59380406452277),(1136,436896997510225975),(1138,19275956037725488262696618093675855876),(1139,2393586807048070935652602508132356),(1140,2353021977261412141442458263388166),(1142,9002839869819446263945),(1143,9261373541367915528358),(1144,1747451636101980164),(1145,1117012568181407864),(1146,64877494984723),(1148,1116972980930379896),(1150,68726255222837),(1156,47833118138388),(1163,64878367531078),(1169,139103322169534),(1174,1842020080779714564),(1178,69521536486930945859100822),(1182,262463238002848712512457850886),(1184,53803323994527478711566364),(1186,463922444504809545),(1187,1157564209166721181),(1188,6383316631413488566420),(1189,106115691282594),(1190,105563586043937),(1191,1071984270166614182),(1192,544759509646406076895413289100),(1193,75264708938390276567982230),(1194,531458844581601302),(1195,391847256133115935),(1196,139104932954332),(1197,140754468831452),(1198,56826191963905616159858828),(1199,522450545680990237),(1200,8117414157133615865989),(1201,77378373754333815083630737),(1202,869299742987010207),(1203,531485236082286662),(1204,136901277843508),(1205,98964100153396),(1206,105561169920064),(1207,1139544860908855484),(1208,9150310206077084893214),(1209,15100313672),(1210,9298023808193998979227),(1211,139100368928925),(1212,139102986444981),(1213,7382859841),(1214,141295566651456),(1215,828762947891486870),(1216,522473087682773028),(1217,828762948696793238),(1218,1098981675722277045),(1219,17905413476215450338789293627313742922673002086422),(1220,262463237744594294381683556356),(1221,1112492474403037332),(1222,544965795038658580),(1223,1008875042450710581),(1224,1098981675520925843),(1225,53330676514864),(1226,9445872512247319167157),(1227,855785096552530070),(1228,1013416029701980302),(1229,4280099528798711742469),(1230,140754468380829),(1231,68726859538480),(1232,105007722922016),(1233,1139516819200262172),(1234,4899479588),(1235,139104932921528),(1236,819742003734659205),(1237,67103020796430335752716433),(1238,16980385980),(1239,123617018879048883485327364),(1240,1941645),(1241,563017030140600349),(1242,55529364168724),(1243,4362567712),(1244,8052408798537953959296356258775061),(1245,35738154696721),(1246,68727664844860),(1248,68725986828341),(1249,1153060609338491102),(1250,34637837885476),(1251,1139514621721690274),(1252,1098993770953867357),(1253,522450545815232548),(1254,7248412737),(1255,35667112162810045474922528),(1256,563013731270221853),(1257,4612208495364569268260),(1258,56631359103049),(1259,531458844581601318),(1260,1139514621251829917),(1261,1842008535035191302),(1262,9445872512798282973304),(1263,53332488560672),(1264,62569327548896197049720968),(1265,138000387637410),(1266,531454996156563478),(1267,563017031415726125),(1268,53332152672264),(1269,105181121517885617840201756),(1270,1108016365116547231),(1271,4899479590),(1272,77379443679000888247312541),(1273,10133700616),(1274,56630687899716),(1275,77379554359465330504622237),(1276,1787965337157812228),(1277,67102504287595721995239566),(1278,8191196629828961018006),(1279,109959552278600),(1280,2147663889),(1281,4899520580),(1282,109961631989769),(1283,9002857885867559002276),(1284,6510157894),(1285,66497856896837421320347788),(1286,563016477566214173),(1287,4353927053983474966566),(1288,563009333827764284),(1289,869298644079460514),(1290,851279847053607069),(1291,7084401004151520624668),(1292,141303955292260),(1293,75566055071195379098968221),(1294,17044376567816),(1295,1139528366354800704),(1296,68723839205405),(1297,123710025072775),(1298,9002839869819446468756),(1299,109960827248721),(1300,554659404659050867546205044872),(1301,609133602644441458771784630280),(1302,2064451),(1303,47834259308599),(1304,47830836420616),(1305,30238717313031),(1306,68009715161141307633746065),(1307,1153060609338491070),(1308,100066162040855),(1309,7896075746797127647248),(1310,66499000599473590939918484),(1311,100615985537171),(1312,262470492037476332791379714052),(1313,136354475982921),(1314,56630687899703),(1315,1126030763625996447),(1316,29139205685253),(1317,37782842856461102850752541),(1318,8117414157133750182035),(1319,105007723020320),(1320,4612208486565724725268),(1321,1098999269450883093),(1322,121502545084448),(1323,29139205857302),(1324,900806792731754519),(1325,55530236583974),(1326,9224480056518695641235),(1327,4353724365611360108575),(1328,563003286043746333),(1329,68727664844892),(1330,68727664451629),(1331,5111771392894879038909064716451988),(1332,20771337592410081520240230993746149422),(1333,56631627382837),(1334,15905701936),(1335,4899340326),(1336,10133602312),(1337,9445872513900345000140),(1338,113260906135695),(1339,69823804902881143901438114),(1340,531485236082139206),(1341,495452589698629654),(1342,633883637795502616463772221585),(1343,77378373745326614956474513),(1344,544991083940454420),(1345,40136872173576),(1346,932341340871843994),(1347,117658348609669),(1348,13422952457),(1349,869298644079460476),(1350,869298643609600157),(1351,9445859000901164318879),(1352,55617266090229097342738524),(1353,5030641753271088278678013163389048),(1354,1126035163149123747),(1355,995397782700515474),(1356,633883637574137181230851162269),(1357,633901773896676297839133253685),(1358,15638249545),(1359,10847144912192438075398),(1360,633895728566372310847025594528),(1361,4899504145),(1362,77378373727310567179542673),(1363,67405252188283597323616392),(1364,6789217068525882196125),(1365,633883637721715641268445642897),(1366,262474421489161483201370275844),(1367,869295895434641574),(1368,53330676531248),(1369,1153056760510832830),(1370,108307264643080),(1371,1022418282630906004),(1372,1067447680156934276),(1373,1130537661654139028),(1374,68009493737162027396350088),(1375,4353927053985152835622),(1376,9298028312892601024636),(1377,67102393539577835217404049),(1378,9298023808193663434908),(1379,1153058960070656111),(1380,9076874545743393079471),(1381,9445872477612367298735),(1382,86871082803233),(1383,1013416031312847005),(1384,8523251547150365376687),(1385,105562780467249),(1386,59378527240209),(1387,66497856797758229383905413),(1388,544992186539368455),(1389,105563720646689),(1390,8523328117690885988497),(1391,9445858989355889598647),(1392,138548129792049),(1393,126453501706289),(1394,6494006103054195196039),(1395,109960827043889),(1396,68725651431484),(1397,869295345544609958),(1398,1130534910794539170),(1399,1139516821281816738),(1400,563005483657994257),(1401,68009752068149049088393352),(1402,9298059818841827450941),(1403,9445840973301669093398),(1404,77380329253315318612508831),(1405,8486403092793753395252),(1406,1126021964915531887),(1407,122407650373614628820762655),(1408,531472590288748551),(1409,16912425077),(1410,55531847360517),(1411,77380440041904638726308024),(1412,294929),(1413,55529364185141),(1414,53332488560705),(1415,7047444454062500708488),(1416,9002857885867424759941),(1417,1044962120432017583),(1418,66497856883338167377436820),(1419,68727262240860),(1420,563009333827960868),(1421,53331213451272),(1422,563013728652902445),(1423,9445872502903752286414),(1424,1010196854899879905402200621122),(1425,9076766473646993752159),(1426,262474420603587145679784525828),(1427,36574359938870221522337799),(1428,522476937181044741),(1429,1842020080779714569),(1430,139100570427549),(1431,4361203391989789400602839052197981),(1432,869296994543485073),(1433,14462535618802949144606),(1434,1787965339640979460),(1435,15053020599039849799746),(1436,6678392464701125222455),(1438,60479918317645),(1439,182600381593957649307588714584019661608225518490411030),(1440,1459208065542299657),(1441,2147721221),(1442,60480052568119),(1443,436899747496984607),(1444,66498668558093459783843974),(1445,66498668580611457920770182),(1446,283757016315592712),(1447,77380476935315260978020374),(1448,58035117810536889054576670),(1449,2150173129678439523142843855552528),(1450,876592),(1451,7932964725840985636894),(1452,136354542321736),(1453,68726859538512),(1454,1126030763626258622),(1455,869283245479673872),(1456,981897982156210240),(1457,4612240021110173220910),(1458,47832917008403),(1459,64875347238931),(1460,968380035039142047),(1461,68723839180832),(1462,2804229396311583113222),(1463,3557031941),(1465,15906611372),(1466,267426181646271479103239962668),(1467,531472588476923911),(1468,633893309312767021187264168093),(1469,531481387657257039),(1470,963857191810539654),(1471,62871559003799854209179781),(1472,67102393472023290447011975),(1473,563013732343971899),(1474,725166955476254736),(1475,56631426072631),(1476,4899209238),(1477,139102650900639),(1478,1153060607727427743),(1479,53331213148182),(1480,63778855886884),(1481,1139545960554700990),(1482,563016480653590596),(1483,30239858483222),(1484,539803519761609985081052635269),(1485,138546250604604),(1486,4612208495364569530436),(1487,53332488593440),(1488,262462633392378466706752110620),(1489,876624),(1490,531458844581576735),(1491,77379443638467942919012514),(1492,2535588435189964629980699823538204),(1493,32038895686789422668677150),(1494,1004420927289032734),(1495,138552894521416),(1496,14610321265866765189166),(1497,531481387656945711),(1498,522476937315917860),(1499,4362567697),(1500,869298644079050780),(1501,4990022465304342295838578149130278),(1502,522473088689020933),(1503,1135029716073283614),(1504,1459210814321369092),(1505,860252403705200678),(1506,522476937315917892),(1507,77380587498732847067537556),(1508,1153060608667033781),(1509,1139528365549494324),(1510,522473088353935396),(1511,6641485465757173129281),(1512,544968543817842708),(1513,562985691710398512),(1514,1139547610358988974),(1515,1135012121739755550),(1516,1098999269787467924),(1517,2535563674272562600359921233166366),(1518,5369307206),(1519,3691249671),(1520,436892599463755784),(1521,19949194611138482535448580),(1522,108312969494662),(1523,4899209236),(1524,562985691508899871),(1525,2550308869),(1526,119860593524836),(1527,6778388485),(1528,544996034964398118),(1529,73752592545782794016063636),(1530,9297974246605583335548),(1531,36558191927280464109599749622318907532),(1532,522450546083667988),(1533,531454995955236895),(1534,60479649685569),(1535,262470492037476332793661702193),(1536,981902380337037398),(1537,1108016365452378302),(1538,1108007568553853078),(1539,106115154485405),(1540,56628540112904),(1541,1139547607204798626),(1543,1008928926440464542),(1544,1004420927825969182),(1545,968375087236792479),(1547,11207573512),(1548,463906499438460975),(1549,68726255386672),(1550,53332622778400),(1551,122602056654880),(1552,9224480044422792798398),(1553,1008921229187940551),(1554,68725987065885),(1555,56629010030645),(1556,9261364504478491115668),(1558,30238717501448),(1559,9076798001593969074199),(1560,1351697),(1561,99515802632220),(1562,7121271974300132548756),(1563,633885753526367406501044404240),(1564,604171565363310545109981020308),(1565,896315842521899142),(1567,64877025083411),(1568,9002857887516692086932),(1569,74357498236005667501949062),(1570,9445859000901500125390),(1571,66498484090639526938181777),(1572,56630687899667),(1573,544986688310140998),(1574,9445859000902036611231),(1575,51132458672198),(1576,963857187447693335),(1577,17614360195764928077450771906454241284),(1578,7674638256168252850309),(1579,531458295094239270),(1580,6789226075719297662999),(1581,563017030878896181),(1582,1035950524204638342),(1583,9003002015350762578068),(1584,13221855397),(1585,9002898418264071094420),(1587,68726859538497),(1588,59380137852945),(1589,6510313489),(1590,110514140446885),(1591,73751264213560904935178372),(1592,9002839869819446263940),(1593,1098999270055903380),(1594,436899747228942367),(1595,9445854496202495418552),(1596,436896997979717663),(1597,436896997979987999),(1598,4989943235330579381096770515427401),(1599,495452590638293065),(1600,62870636553997930703454343),(1601,74357424264358697190703278),(1602,59380138057776),(1603,77378373727300121617735825),(1605,19608263106005427629073704767975866372),(1606,633883637721724649017456173201),(1607,68726389776452),(1608,463918595744276488),(1609,67103316020913201512439958),(1610,47832446959624),(1611,1153043563149664431),(1612,477902286077402023408285507729),(1613,53198824209243672341971077),(1614,9224471039422762508466),(1615,126455716831366),(1617,4899520529),(1618,563003285842878496),(1619,563003284903239712),(1620,9335151503865019818162),(1621,544969643463712790),(1622,68726255263797),(1623,53332488618013),(1624,2804229396312321228806),(1625,53329870954518),(1626,53330676203540),(1628,16912425027),(1629,77379554490089513994952861),(1630,9445859000899956359327),(1633,9335151506614805348511),(1634,4462669916623847844076646281920645),(1635,1153052361591742654),(1637,4899495944),(1639,1121496924677243037),(1640,1153060608667033757),(1641,1153060609606557853),(1642,598083),(1643,1153052361591603359),(1644,1139548160517439645),(1645,9187347846801680384148),(1646,531458844581601311),(1647,436884901674221599),(1648,56629010030623),(1649,1130540411641463015),(1650,40134120751121),(1651,47832447057928),(1652,562982942461566996),(1653,4279937388216808874004),(1654,6510329873),(1656,35738154885151),(1657,9445746396615687798943),(1658,16980123805),(1659,563017031415767085),(1660,7382630465),(1661,463918595878494230),(1662,122602056712224),(1663,436899747228819487),(1664,66526292500502),(1665,7932955736241568268438),(1667,16980476129),(1668,9445859000902037020887),(1669,262474118335261271873208705030),(1671,51682885484599),(1672,633901773896676362166604251298),(1673,47832312832029),(1674,262463237744553761983627837444),(1675,563000534513369133),(1676,16040902799),(1677,136904230830152),(1678,47832447107091),(1679,1648378493358686247),(1680,10133700628),(1681,51682885427238),(1683,136353804632183),(1684,1126026915335233695),(1685,57430876234641815261855886),(1686,1035941177416278159),(1687,59378997141521),(1688,1126035161873916063),(1689,30830486416546749686530052),(1690,1013429776952729733),(1692,47833118138376),(1693,53332622811168),(1694,117653515968549),(1696,60479649685552),(1697,1008926177124515936),(1698,262470492037476332790507159556),(1700,4353927053983005065238),(1701,8744747577974843482260),(1702,262472305979671133941301526556),(1703,262472305979617089645590052891),(1705,864795044384989340),(1706,119687567288493311217205314),(1707,37783285817029995511898167),(1708,17043906764808),(1709,990907379897245829),(1710,37782953658532082238308398),(1711,47832917008437),(1712,55528894365704),(1713,56630687875127),(1714,14905446623357811671084),(1715,53332622934089),(1716,56630687752245),(1717,56631157776439),(1719,88255274414896243519307780),(1720,4899127316),(1721,4899340324),(1722,123315045764145496331927584),(1723,4990042272347147856988088348958871),(1724,56628540211208),(1725,563013732344012859),(1726,876609),(1728,1153058959534121150),(1729,3221536785),(1730,262474118076966323544475885574),(1731,33551602663459632861003820),(1732,16644907207),(1733,33551491928950896100589612),(1734,2398315446752919068680),(1736,68726389776437),(1737,6510092350),(1739,1117015867253104773),(1740,9298028307393566179382),(1741,17614360195764928077464284904494039061),(1742,563003286044237904),(1744,20771337619641134942900394858547036164),(1745,55529699647496),(1746,5369307204),(1748,531488534885449778),(1750,5838733319),(1751,7248404551),(1752,6641535013599545688116),(1753,436900846203625504),(1755,563013732344258651),(1756,855784546461073558),(1757,292763115857379348),(1760,217710416314417),(1761,6752310066280509128768),(1762,14610298723676822274079),(1764,8302025739449482346655),(1765,126455515504783),(1766,619044376771883155458056511638),(1767,9297870650066969813079),(1768,139103120662711),(1770,141304223498304),(1772,1153058958460068023),(1773,60480052314167),(1775,5192923331761572776900815809593502),(1777,98530332314965985953374214),(1778,1648376844091261006),(1779,138546250604636),(1780,69823767986873899437777020),(1781,981897982156111924),(1782,14905446628856175190060),(1785,1135026966690889852),(1787,869299744128016546),(1789,62569327476838052316414088),(1790,14905446628856040955950),(1791,702640711069343772),(1792,391858252457369607),(1795,1153060606720876727),(1796,140752388079727),(1797,68726255288356),(1798,53199193144132843315757192),(1799,144296506903556983148246651605430898327556),(1802,1013398437381013534),(1803,7121262956101197283358),(1805,6789226077368565104663),(1807,1004414879975858240),(1808,981897982155915292),(1809,531481384569946134),(1811,56630217932847),(1812,35737819275296),(1813,8264965591174996852832),(1814,4503148070659668846165739286274198),(1816,9150409306713055330424),(1817,72241804224151581202047130),(1818,1139547611298758844),(1819,98964436000820),(1820,963870385950048393),(1821,47832447057940),(1823,1117015316825890936),(1824,9224480053219892256927),(1825,2150175607069896720337864199553028),(1826,9076843046387410321519),(1827,463924093772226582),(1828,1157562008867749952),(1830,1013431426018943123),(1831,1126036810940031135),(1833,7248404528),(1834,1126035160665809055),(1835,815249950523097250),(1836,1044962114592628775),(1837,262470492369526738817313333252),(1838,619044377067098614631819894934),(1839,136354475868247),(1840,9297983259302731743356),(1841,32038895686789422534418462),(1842,19608263031720864063334200607175327766),(1843,160630891222355215170900775399415219470358),(1844,2150098845719631791801134055735300),(1845,126456051982423),(1846,66499000473372251483439244),(1849,531481384569970710),(1850,65894242622850078675615876),(1851,47833655287839),(1853,436884901539848214),(1854,9445872503449481109661),(1856,9335151506614470058146),(1857,436896996302168093),(1858,522476937181675573),(1859,1139544860908855453),(1861,423386199232012310),(1862,6509740049),(1863,77378373727266028099174416),(1864,436896996301971476),(1865,633901771793477301443161743505),(1866,8818399452329718177942),(1868,1121502422502916148),(1869,531481386717470773),(1870,131407076245671),(1871,53332152868881),(1872,981897982156275784),(1873,9224480056518695936178),(1874,16712016102),(1875,1008892084880941089),(1876,9445872511700381974702),(1877,62871226944392128122421384),(1879,2150098845719558045365482201071620),(1881,8486312982319238406196),(1882,53331213426708),(1883,544968543952085021),(1884,68009751991577410062631048),(1885,71334740861516989099909265),(1887,3431418694817707868166),(1889,563017031751606364),(1891,563017031751532604),(1892,14905446628855638130717),(1894,47833655205908),(1895,60477233561645),(1897,67103463518288104782012566),(1898,522446697188720645),(1900,65894058146376852752597022),(1901,136352931709024),(1902,9150485846463022293047),(1904,522446696249196563),(1907,136901278040116),(1910,8523301086194899755143),(1912,136902083346496),(1913,121502545027104),(1916,136901412257846),(1919,77380587507724103134396444),(1920,4464607521177263185969),(1921,990907380232790149),(1922,544996035299958885)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743024 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16e412bcd131091 0x78412b43a58bd2 0x2a5212bc747074a 0x3b1c28f85170dee) (w 0x22441bb82570ad2 0x5c009800d000a 0x7ec265854c84af 0x195412643a583fe)) (q (w 0x13841d284570c3e 0x7f444186e104ae 0x88400d85470fba 0xe2443d81ff03f6) (w 0x224429281f910d6 0x3423488f9000a 0x16b41d18013002e 0x7e60098017001a))) (q (q (w 0x1bac09983c90655 0x7fe09983d283fb 0x125429e81d11a85 0x8860fc8489091e) (w 0x51c60e81091645 0x2f6429f80ed0fba 0x7e4210841f083a 0x95e29f8ea0849b)) (q (w 0xdac1f54389961a 0x107459783888747 0x1224247853d1a86 0x9321c4c1f9092a) (w 0x14fc3ee8b0d0ad2 0xe243f086c9049b 0x14f46a186e30442 0x7e424a8489091e)))) (q (q (q (w 0xe96321870e8713 0xf3e16a86c91951 0x9321c4c389179d 0x123c29e8d430442) (w 0x7e437184950912 0x8861c487e10d8e 0x93616a8a1319b5 0x21240dd8c1d04ad)) (q (w 0x16cc6a1859b0b82 0x7e4244848f092a 0x2e2c6e881368713 0x15a434b8bf287a7) (w 0x51c2ec873b01da 0x212409b81bb0796 0x255443541378212 0x3b0c4de8b2f1756))) (q (q (w 0x1cec3f886f70da6 0x4dc0c183d10266 0x19dc32a82870c92 0x1f6422f84ef0cde) (w 0x150447c8109083a 0x1f8431e853d1a86 0x108420f853b07a6 0x8845b083890dc6)) (q (w 0x7e42448495091e 0x125424782570fb6 0x102a09bc1f90912 0x88639b840f15da) (w 0x19da12bc08f02ed 0x231a143c4f30572 0x3b45f683898c7a 0x1a345808b6c87a7))))) (q (q (q (q (w 0x2c642fc84a101e2 0x1f843ed8e0b0712 0x4dc60086d1000a 0x3a842a588f90d72) (w 0x7e4244848f092a 0x115c31e8bec88af 0x300400287e1106e 0x3a842a588f9026e)) (q (w 0x7e4244848f092a 0x15d4619852288af 0x261a234c6cb0ad2 0x2ce408d8b3f195e) (w 0x1f6c31e84130fb2 0x151c6a18c6b0ffa 0x300422b886b1d42 0x10742478489026e))) (q (q (w 0x3272209c1f9092a 0x104c3f8449985aa 0x1f6c53186f70932 0x21ac0fc84210846) (w 0x152c750441388ae 0x7e424a8489091e 0x123c24a841311e6 0x350a209c1f90912)) (q (w 0x107420984690a8e 0x123c24a8ea10842 0x115c43581f90912 0x142a588f28827) (w 0x4dc60084130fc2 0x122424784951d42 0x115c43586cb03f2 0x2d8455288488827)))) (q (q (q (w 0x52c3fe81d10376 0x46c37786f31d1a 0x107c21187f11886 0x4dc600841300f6) (w 0x122424785491a86 0x115e36e81f9092a 0x38846198c6f199d 0x126616a832f0d8a)) (q (w 0x1f840e2846913bd 0x117c22b8499037e 0x3004209841d0842 0x123c2a48d43026e) (w 0x115e0fc84950912 0x13bc22b8c910fe5 0x300403d85491a86 0x1254244848f026e))) (q (q (w 0x21aa22bc41303f2 0x2c62234c457102a 0x107423485230ad2 0x8240fc86c30842) (w 0x2fb431e845710d6 0x7e424a848f0912 0x115c0df87e088af 0x122424781371802)) (q (w 0x104c22f81f9092a 0x115c09b8a4288af 0x1a2c76344698826 0xddc07a8bd10933) (w 0x134e2b4858b0036 0x3b4710858b0a45 0x4240a581490386 0x212410b83dd0656)))))) (q (q (q (q (q (w 0x107415b8d3914de 0x123c09b8c010842 0x1ec0fc84950912 0x1ff228bc6e50826) (w 0x42409c8aa519ca 0xca43a3832d0036 0xb5428b8b61159e 0x1254244848f026e)) (q (w 0x145e234841303f2 0x6c57b81611d8d 0x15a42c585db0bbe 0x1fcc07686e10a46) (w 0x46c5228ecd0296 0x153603d80050fc2 0x21ac26983d30a45 0x10742a687f10a2e))) (q (q (w 0x300400287e10842 0x1254244848f026e 0x104c22b88f903f2 0x189c30d43d388d2) (w 0x11a610b8a5a883b 0x134e2858db70a55 0x36443f984690839 0x1a54365886b0fb6)) (q (w 0x117c20f842307a6 0x4dc60080050fc2 0x7e424a8489091e 0x4de209845711f2) (w 0xf4e33f86890a61 0x31ca209c7031d45 0x17c557441d8d96 0x107e16a832d0652)))) (q (q (q (w 0x1a211c0f10ead 0xc144578b651abe 0x17b431c89ce88af 0x123e03e88808913) (w 0x26ea24ac3710e29 0x82477041d383a6 0x15c42ec451781e2 0x16b631e8b188a9b)) (q (w 0x2a322edc1c513bd 0xadc5e94649857a 0x19fe2d0852c8cd7 0x1a8e35e863d1769) (w 0x3022364c7ab0855 0x12c0a5471180f6 0x160c00747d980d6 0x33f451547dd8b26))) (q (q (w 0xfba230c46308c2 0x28ca131c26904c6 0x3840bb446380d6 0xddc17347df81b6) (w 0x157c0ae47eb81ea 0x1fc61b189888abf 0x272c58e80f101ee 0xb2435a8311131a)) (q (w 0x1ff62be841c8fe7 0x20560b081630e29 0x1c5241bc4c50a89 0x26da1bcc3790c8a) (w 0x25d40c0486786e2 0x3994187486d82f2 0x220624e842c90e7 0x71e1b881c707dd))))) (q (q (q (q (w 0xb9a384c6870e11 0x1662441c26104be 0x226a443c4870922 0x12a46f548f98a7e) (w 0x37aa4aac55b099a 0x33124bac4ff09f6 0x6fa4c3c48b0b1a 0x227445589bb8a96)) (q (w 0x338442049bf8a82 0x21024e7c3a907a2 0xc7c4b54a33822a 0x33b254ac7d3113e) (w 0x321c4f887ff0b36 0x1f4c44f8a951082 0x2274454874510be 0x10e45828c8a8fa7))) (q (q (w 0x228408d86d90a5a 0x15ac4b488a5112e 0x22a44df85d10ae2 0x25a4277896a92d3) (w 0x35024b4c8a91d32 0x1984546840d054e 0x152c44d8a451146 0xf440ec87370caa)) (q (w 0x25a42cd85a31082 0x3a6444e874510be 0x183a3e9c8a90fa6 0x10324b4c6db1566) (w 0x2d8c3894a95951a 0xd6c54682810e2e 0x22a43e98ee69567 0x2b3e16789888fa7)))) (q (q (q (w 0x273e4e78ac71689 0x1f4e45485410fa5 0x176a563c6f91915 0x26fc44f85db8aea) (w 0x1f4c410854912d6 0xae46c147d39152 0x2bde11b85fa95db 0x19da591c1551bd5)) (q (w 0x19245554b2f8566 0x97456746499532 0xea44b2830f0616 0x71e0e388209533) (w 0x197c1e889ed1931 0x22ac26286b51566 0x164c2ca85d11bd6 0xcdc21485690b06))) (q (q (w 0x42429b81330292 0x2254277885f112e 0x20840dd884103a2 0x1ec58d8461038a) (w 0x1bb42878a090dce 0x14f444f853f1136 0x4cc375853a88c3 0x1c403589f88a6f)) (q (w 0x1d040e888948dd7 0x176426789551386 0x2ce644f856909c2 0x133c5e589550ba5) (w 0x174c3718b388ba7 0x69a1c5c38b1796 0x17622e9c13303b2 0x13e444f87ff039e))))))) (q (q (q (q (q (q (w 0x15a42708deb09ee 0x38dc3374b398952 0x1b841e8873b0caa 0x31d40e58841112a) (w 0x157444f88210bb2 0x227459c857d0b06 0x25542b484e10a7e 0x11822aec38b1156)) (q (w 0xb0c287853b0a3e 0x157425489551846 0x15f46f544618dce 0x11862ee84608a3f) (w 0xea41e488bf1129 0x42408d81ab1126 0x25d426887ff19ca 0x162c2be88211bd6))) (q (q (w 0x227425489550bca 0x153c2ae889b08c2 0x11862ae86ed08c2 0x138444f81bb0bb1) (w 0x177423088410ad2 0x15760e4889488c3 0x37aa2f2ce330e75 0x1ffc41084f90b06)) (q (w 0x13842ec8c6b038a 0x147a373c4a90ad2 0x12a4373889f09ee 0xf4419b8c988a3f) (w 0x210429b86e313da 0x143c2ae81bb1566 0x176425e84cf110e 0x227c16185031846)))) (q (q (q (w 0x217c44b851f0bba 0x12a44aa856909c2 0xe2c45586b50dda 0x14c59880c68587) (w 0x217c0e7813d0ffe 0x140e44f8895035e 0x291c37b8ec31141 0x3840a981710a06)) (q (w 0x21041e881ab0352 0x31d426784d1035e 0x160c44f8deb0bb2 0x25542b484e10b16) (w 0x22ac161889d0952 0x11b2267c8950716 0x1ffc44d8afb00f2 0x15f46f5897509ee))) (q (q (w 0xb0c44e84a909c2 0x32bc44f407988c2 0x1384267882100f2 0x13842ae40798ad2) (w 0xb0e03c856907c6 0x25d43ff82bb038d 0xb0c44f858b0afa 0x1e603c838b1156)) (q (w 0x29520e3c5dd113d 0x22540e381d109c2 0x21aa03cc0790fa6 0x2a413c41c78256) (w 0x14ea13cc2bd03ba 0x2f2a15dc6b1063a 0x1c1c4df88a90a7e 0x7fe0eb81fe8587))))) (q (q (q (q (w 0x170409883d11701 0x6ec0e788410ffe 0x40c6d8431d835e 0x71e09881c68717) (w 0x286a230c2650bf9 0x160c73644cf8b06 0x69c0558b2289a3 0x1e406644f78356)) (q (w 0xe4c0bb8181032e 0xf0c4b28b31011e 0x2254420882109ee 0x6bc0e881bb038a) (w 0x2a34505419790be 0x3aca281c2bd1662 0x1cec69488a10caa 0x224c0198bd90d2e))) (q (q (w 0x2a40ff886b018e 0x5e4546839302a2 0x1b8c1e885c10302 0x217c281838b10be) (w 0x227c0dd8841063a 0x65a28fc1af0a7a 0x147c0488089038e 0xe2c0dd88410b82)) (q (w 0x208429e889f063a 0x227c0e787ff038a 0x1c0c62241978a7a 0xe2e0848b88863b) (w 0x10dc29e8a09113d 0xe2c29d451f9136 0x143c29f889b0a3e 0x227a28fc1970dc6)))) (q (q (q (w 0x23e40cb853d183e 0x29a228fc5690a3e 0x2fa455883ef0766 0x74460f455d83a2) (w 0x16cc44f851f112a 0xa844e145dd91f2 0x17f637e87351a22 0x1774373c4ef1119)) (q (w 0x147c44a81d10a1e 0x14f444f88f90dc6 0x21ae29e889e8bbb 0x3452443c4e30b49) (w 0x1b3c2f68bb3164e 0x108e07b8422917f 0x9261a6826d0491 0x1af467b868b1639))) (q (q (w 0x3dc010898c84db 0x123a4aaca49069b 0xf0c695497589fa 0x2bca1e1c1d71662) (w 0x85c7224a0b9662 0x20b250dc2410ce2 0x29a644e8a5581ea 0x39a233dc6bb0cf5)) (q (w 0xac4559c10b0222 0x6e41f583ef0296 0x42c08889f88563 0xecc1d6875c95e7) (w 0x23d42e5814a95f7 0x1447d4b23821e 0x2cee27f8eb89673 0x6ca59fc70514ed)))))) (q (q (q (q (q (w 0x6e440d41b38dd2 0x197c2098014968b 0x3ec08081368827 0x2b4e15b8ad296c7) (w 0x24ba544ca890482 0x2e544554b65995a 0x36b44fc4b719142 0x1a447004b819686)) (q (w 0x252e0fc894a9767 0x6a25e7c5250071 0x140c0684bd182a6 0x2fce3a08e0697d3) (w 0x264222dc06108b5 0x77c51a49918d96 0xfc636c83f0946b 0x111256fc70315bd))) (q (q (w 0x1b7c4a944458d7a 0x245e367891692a7 0x330a267c511099d 0x1b645bb4c098d8e) (w 0x2dee36a8b7a96ef 0xc6a3a4c73d0e91 0x170c649431b8c1a 0x2c7635e8b1c8c1b)) (q (w 0x1c224c3c00b130d 0xf242e946798cf2 0x1c263538b3e8ba7 0x21d23cfc6c70f3d) (w 0x10e433f48758d9e 0x140e0f185028cff 0x3b8259fc1bb18f1 0x1b5c6a44c0d81e2)))) (q (q (q (w 0x266e35f899a982b 0x100a184c6d70611 0x1ec15844038dae 0x239e06b88e68563) (w 0x34406482950169 0x194c6a5886c852b 0x1ef631587bc8ca7 0x24b41698da90909)) (q (w 0xb4e08c810f0236 0x4da436c7471975 0x92c5624c1f801e 0x1be42a98712958b) (w 0x56c1a88c408e27 0x257a1a8c6cb0ffa 0xc3a3fec6bd06ee 0x25d21a0c341067e))) (q (q (w 0x20dc297495f8122 0x20de08d86d9145e 0x340a1d2c4a10749 0x2db457b4975826a) (w 0x1a4434680d90622 0x1ec034811b106e 0x28be1f8800681b3 0x5440bb82490351)) (q (w 0x220423540dd81ba 0x254c42d488188da 0x278e33089e292a7 0x254a1cdc39b1101) (w 0x20624a9c109022a 0x46c1854af7839e 0x30ae35587309847 0x1792619c21f0ec5))))) (q (q (q (q (w 0x2ed22f2c70302aa 0x18e43c58bb1040a 0xc2c302875f13f2 0x87c36c83491a3a) (w 0x16f439a43498bda 0x12dc06646398e06 0x2ec60dd8146896f 0x1d8461ecd550f29)) (q (w 0x1752620c00713f2 0x14ac3ca85d713d6 0x50c4fc87d51aaa 0x23ec49f810f125a) (w 0x14b43ac85308fab 0x1d6647d893f0faa 0x1cda3eac20b0ebd 0x1a5c61449eb8ea2))) (q (q (w 0x219634d88649853 0x310e308810d028d 0x70c5a18ec90ebe 0x2f1635b8bc4988b) (w 0x18f417f82011769 0x51c595814c98cb 0x153659b854c9657 0x35d42d0859d090a)) (q (w 0x2f445988c5498df 0x37ac27b80ab038e 0x160c3ff85c107a2 0x73c42080790b26) (w 0x217c0d781bb032e 0x147c4ef81c51042 0x71407c407991f2 0x1d843b688891b5a)))) (q (q (q (w 0x19ec5f78677166e 0x65e44b88a50c7a 0x2f2c04c8079113d 0x71e45589bf1152) (w 0x22ac16185f51135 0x71c27bc89510d6 0x22ac4df88a91796 0x22543a089ce838f)) (q (w 0x1b8c03d8d79056e 0xb0c44d8bcb0dfa 0x224c4df88a91156 0x162444f41c7838e) (w 0x13dc42f80791d02 0x2f2c36381c71146 0x71e45589bf1152 0x14f444f8b0d11f1))) (q (q (w 0x173c53142c38bba 0x2d041f683e90cf2 0x347c32e8241051a 0x1eec3c787ed0f4e) (w 0x225c452867b09de 0x187426182b70c7a 0x1e3c40344f7838e 0x82c37c86790b9f)) (q (w 0x18f458c8ec30e2a 0xa3442b85f88edb 0x26f41f486870df2 0x267c26186bb1706) (w 0x18f44e6861d056e 0x273427b886e87d3 0x71c31e82b7133e 0x119460b82c4900f)))))))) (q (q (q (q (q (q (q (w 0x119c1204857886e 0xbbc761828b0cf2 0x189c42b84d31a9a 0xd841b7880708be) (w 0x187427b83e906e2 0x267c4e686550986 0x2294161889d0da2 0x228c31e86bb112e)) (q (w 0xb0e37682b7038e 0x18f42a58c851135 0x22a477382b7038e 0x196c4cf42c38586) (w 0x1e9c3d5875d1b82 0x82c37d86790856 0x2c645318715040a 0x1302233c47d0c7a))) (q (q (w 0x17e42958cb10476 0x1c1c343868916e2 0x18f46d7847d0d76 0x13de0e38dad0da2) (w 0x8ec0a68167000d 0x1ebc5a0465b8416 0x36b45b68cb11656 0x196c260852a8cf3)) (q (w 0x19e42fb8e0b0d1a 0x36b461f84f7137a 0x119c28f889d0da2 0x225c452847d1b5e) (w 0x71c3e9863d0d76 0x121430e8de488cf 0x30fc26987610fde 0x18f435d8897114a)))) (q (q (q (w 0x13de0e38dad0416 0x8ec3c8861d0ced 0x43c47a814b1b6e 0x13dc2248d330f66) (w 0x1aec44b88a51b5a 0x225423381c70c7a 0x151211dc20b0586 0x19e461f88f51b6e)) (q (w 0x8ec58c8e0b179a 0x225c45284671b5a 0x117c0e3863d0d76 0x1f4c29f889d0da2) (w 0x298a11dc2c3112a 0x1bdc50d89bd0cb6 0x227c54f8d310d4e 0x210463786090dd2))) (q (q (w 0x4544968be31126 0x225c4528dad0236 0x2ca437686271146 0x52c06a863d0d76) (w 0x8ec44d8be700f6 0x71c16188950fa6 0x119e03c886a8477 0xb0c44a823b113a)) (q (w 0x2ea45918e0e8477 0x2c1459786730872 0x229403d84ef1412 0x1b4433d86bb112e) (w 0x71c44a87d30c7a 0x343c776889289ef 0x29344b0833f026e 0x2274452835b1742))))) (q (q (q (q (w 0x147e410889508ce 0xbbc3448daf0a55 0x172c28f8b83137a 0xacc5d485690ae2) (w 0x1aec44b88a50556 0x18f4368867b1146 0x73c3ff81c70fa6 0x13dc44d81bb1082)) (q (w 0x6bc233889d038a 0x13de16188950476 0x19dc0cb85cd11e9 0x2274368863d09ee) (w 0x22543e9823b08ce 0x1db20cbc1c70586 0x13de3688a63158e 0x1be437d82d30a5d))) (q (q (w 0x1e0411342d38d12 0x50c08d875f0482 0x1554269852f009a 0xb4c4de81651a9a) (w 0x19dc30e84c309ee 0x225c4528bef133e 0x23d40cb863d0d76 0x22743e986d1038e)) (q (w 0xb0c44a823b08ce 0x103405b8a7e844f 0x34c4519852e816f 0xd6c4de86f70d12) (w 0x217c3708747016e 0x1ffc3e986d10dda 0x228c11382a70572 0x8ec0d78467113a)))) (q (q (q (w 0x227c0e382c3112a 0x34c44204227832e 0x1e2c37b84a115fe 0x1c545c189bd1422) (w 0x1b843a380b706b6 0xae415582b30ffe 0x225c452885f054e 0x1bb4451863d0d76)) (q (w 0x8ec0d78467113a 0x71c16188950fa6 0x2de1138197113e 0xb4e4cf8d1f14dd) (w 0x1db427a81c11a99 0x1e3c3f687c705a6 0x19dc260861d0f76 0x65c1138db7016e))) (q (q (w 0x1aec44b88a50476 0xb0c44a87d30c7a 0x3c044cf40b7838e 0x1eb45e041978c7a) (w 0x86c30242278f16 0x7145d4423b8cb2 0x173c24e85710bb2 0x134c6a242c38cf6)) (q (w 0x1aec56c843d1892 0x1d1c68442d38d9e 0x1e4531889f0dee 0xb4c44e86e30bba) (w 0x2f1444b88a5084e 0x1aec31e8bb50416 0x1f4c0cb86570caa 0xb0a03cc0b7038e)))))) (q (q (q (q (q (w 0x18f435d8897114a 0xb0c2a3889e8587 0x82c32b80791136 0x2ed411d8197040a) (w 0xf8c3e986cf178a 0x2dc2f6863d0d76 0x89c4e64079838e 0x2f141f4836106de)) (q (w 0x22944cf86590c7a 0x225415b8bef112e 0x25ac0e380b700f2 0x22740878726832f) (w 0x2c946db8a630bba 0x362c37c88a514de 0x2fbc0cb8647112e 0x1e444a82b70bda))) (q (q (w 0x71c35d863d016e 0x225c45283e8816f 0x89e03c8895038e 0x89c1b080b7133d) (w 0xadc0cb807b1b46 0x1e60e38079112a 0x2de213861d08dd 0x22820cbc43917c1)) (q (w 0xd841f5407980f2 0x89e1568ab0838f 0x176211dcac91905 0x175a156c1cb0aea) (w 0x1a7c39d42c389c6 0xfa63a38ade85a7 0x1cea213c575195d 0x1d42233c53b0c26)))) (q (q (q (w 0x85c169449d8dfa 0x1b9430186070caa 0x23d400f8aac85a7 0x168c0dd8683022a) (w 0x13de08a852c89c7 0x8e011802b0485 0x2ae228fc645165d 0x124418e427d84fa)) (q (w 0x124626b8d2c863b 0x135e0bb81531931 0x2c3c06784ad0135 0x284c1c68249053e) (w 0xf445d2884c853f 0x338442644ad8752 0x1e22e6c3a907a2 0xe4403c45dd9426))) (q (q (w 0x7746e789268723 0x107c3f045f783d2 0x1b2c50989911622 0x230c16a832d1122) (w 0x230c16a8aea8c07 0x39840ee8c9a8c0f 0x184e10b823e8c13 0xca2323c0ff17e9)) (q (w 0x19c148829b0c12 0x80430980751032 0xb54114864705fe 0x31c2148c32d0d96) (w 0x191c16a832d0d96 0x8a41488d99150e 0x149446186030c0e 0xe429e89268453))))) (q (q (q (q (w 0x8a4301c91b0523 0xa4629282908453 0x249c2a38ecd1219 0x3b4148891b1d22) (w 0xa7a303c1051076 0x20640338b0f006a 0xe3c44883030296 0x6c408983f31516)) (q (w 0x28944b2885b1772 0x224436582fd05fe 0xd611486070452 0xa7e187811b0c05) (w 0x1b4c01a82c70752 0x339440c40358452 0x177c2f0890d14fa 0x22442c5883b0a8e))) (q (q (w 0x206413c885a87e7 0x1ec67284e11462 0x2ee4545890d1b4a 0x2d245a58547084a) (w 0x191c36583f30a46 0x161c219852287e7 0xfce32386cb07e6 0x3440d785f70ba9)) (q (w 0x356c03f84fd0ad2 0x1bb4219808d0a9e 0x2cc4493891b0d62 0x216a046c2d71122) (w 0x181e4488c99110a 0xd1c4538683029d 0x1fc01f808702d2 0x21e0e2854f08be)))) (q (q (q (w 0x21c5c484311219 0x3643b887b908fa 0x15444fc87610472 0x7142cc80ef0296) (w 0x2ee41c782f31d22 0x24fc2b4860706b6 0x7416b86ed11f6 0xc4410f8b77053e)) (q (w 0x249c7468819058e 0x21e48d811b0da6 0x2340438d970a45 0xfcc4938e8d1032) (w 0x2c0c148891b0236 0x1f8437686cb1262 0x21e32386b105b2 0x153a046c10d18a5))) (q (q (w 0x3663768927179e 0x3642ef85e1081d 0x3664868d73054e 0x17ec2fc84a30cf1) (w 0x1a342f6839e829f 0x714077814b029e 0x246c493811b1d22 0x36422f853f0a8e)) (q (w 0x23ec00e89311606 0x80417e8bb90da6 0x1b2c323808705fe 0xeec167831081b3) (w 0xe7c2d1821f1846 0x1bc08d86d30a5e 0x348c3d0852702d3 0x364638429f8c22))))))) (q (q (q (q (q (q (w 0x191c1148035010e 0x2cc470640d98d96 0x7040d8881910b6 0x246a179c891035e) (w 0xbcc5ec814b0236 0x23b46388739007a 0x2a2c1c08bb905fe 0x8a401a808705fa)) (q (w 0xf606c86cb0c8e 0x3bc30887a102d1 0x142448d811b028e 0x249c2918bd9038a) (w 0x1a4486854718da 0x23ec1f1803d00f6 0xa045dc8a2505fe 0xd404382fd1516))) (q (q (w 0x36436586470452 0xa34077829e807b 0x308c60a814b028e 0x46c47d821f1ac6) (w 0x21e49381c50f2e 0x1a341888237029d 0x31c41cf82c701b3 0x51c03780ed01de)) (q (w 0x21c4988b030296 0x23ec49381c50f2e 0x29f20a7c11b0da6 0x1d440c81e90e8e) (w 0xb5c50541699122 0x31c4051850100fa 0x704076885b1032 0x5a40a58c951462)))) (q (q (q (w 0x53c08d80351122 0x2402082911236 0xf8c3658229007a 0x6c46f4885a82d3) (w 0x24e403d811b0296 0x53c0b4890d148a 0x10400486cb07c6 0x8a4148891b007a)) (q (w 0x53e5848818807b 0x5a644884071662 0x8040b481e3029d 0x41417e82f905ae) (w 0xd401e8bb91076 0x339c01c40358d96 0x249c40c81cf00ea 0x53e5f58006807b))) (q (q (w 0x5a610f86371a3a 0xe429286ed1485 0x19540d6429f924e 0x6b624d8b3d1be6) (w 0x30fa179c0290b9d 0x20da1a3c0030a8a 0x3e4000820b1302 0x35543b482f3068e)) (q (w 0x16842ce835f035a 0x20ec47d893f0b36 0x1a000c90d1272 0xfc410e868d177a) (w 0xa7c0008d230a5e 0x32540dd816910b6 0x1b4c47d82e10296 0xe408d8b031262))))) (q (q (q (q (w 0x11f42154001924e 0x1d8469985fb0f5e 0xfc429682370d1a 0x1b4c6918d6b0a5e) (w 0x1bc034807b0236 0x6b42a2875882d3 0x6b6486893f1272 0x6b46b185270691)) (q (w 0x168c2ce885b06be 0x1bc0b4859b0b42 0x46c000807b00d2 0x24fc4988b030072) (w 0x20ec49386d311f6 0x2b02000c229007a 0xc3c163830104ea 0xea448d811b1122))) (q (q (w 0x162c0c086d30d96 0xf629e81e7020a 0x55c17d8a230fc1 0x16e464b8868835b) (w 0x2cc406281ac846f 0xc0c40c89610122 0x1034137823710b6 0x6040bd88910e8e)) (q (w 0x46c0f381050b16 0x401e853d1236 0x61148bb91076 0x243201ec21f1829) (w 0x52c03d81ad8a8e 0xa7e0d88c2c846f 0x52c4988b0302d1 0xbce08988fb0b46)))) (q (q (q (w 0x246c1798237124d 0x216c0d881130522 0x21a179c2290002 0x291431b890d0a8e) (w 0x46c11b40879236 0x33ca11bc2291236 0xd1e6f9858709fe 0x4f439c80530191)) (q (w 0x28d40d480e106a2 0x3b3407780f31532 0xc1444888fb127e 0x8a408d815f0da6) (w 0x2ac27d85b71236 0x8dc0e0881905e6 0x17a4290851d0002 0x206417985b709f6))) (q (q (w 0xd2600082370382 0xd461c682bf0819 0xe0637087030e69 0x1ec7668a5308dd) (w 0x14442d885e909c2 0x1b2c1a483470afa 0x2064114891b05e6 0x8de00082370382)) (q (w 0x8da179cbb316ed 0x3620d6c1ad0e8e 0x1bc077839f0d22 0x24c4581814b028e) (w 0x6b449381c50f2e 0xf8c48d80870236 0x411486d311f6 0x17dc0b440018522)))))) (q (q (q (q (q (w 0x46c0a580751032 0x2c0c49881af11f6 0x611480010c06 0x21e00083e312f9) (w 0x22445528e9f1031 0x5a65c7885a81b3 0xccc486808701b2 0x250c2a489270236)) (q (w 0x250c2a582290002 0x152449380390002 0x3aa000c0011286 0x96c3ed8511069e) (w 0x2ac05480a317da 0x96a043c87f0346 0x2fb426780d986a6 0x21fc055819f0152))) (q (q (w 0x2fb2075c091011e 0x6b61af819f8b86 0x21c07582298352 0x75c047808902ea) (w 0x21fc1eb809102de 0x30c26f4087811e 0x5c45428bec8187 0x31426f40eb8b06)) (q (w 0x18402f8663054a 0x29343ed80150326 0x21c0eb80a901d6 0x5be0aa80910112) (w 0x33a061c0570185 0xa4c06180650996 0x5bc0d582990542 0x5ec3ed8155002a)))) (q (q (q (w 0x2440eb80eb149a 0x19605480870112 0x192061c5831479 0x6a2032c091035a) (w 0x96c0a983d70b86 0x2ac047887f00ca 0x75c04380c317da 0x75c11440658122)) (q (w 0x1f6c051816b0122 0xf5c044806501fa 0x2fb2032c08f10fe 0x5e42c9808786be) (w 0x1940eb80ab01fa 0x13345f640eb82a2 0x9242ad80cd0952 0x3f443f817702f2))) (q (q (w 0x1940eb80eb034a 0x13ec72640eb82a2 0x5be1e68a8c82d7 0x5bc46781d10295) (w 0x334033816b123a 0x1f7c06e8179018e 0x4240ce81a101b6 0x1940eb887f01d6)) (q (w 0x156c0cf40dd82a2 0x6a4055808681d7 0x5e42c981d701d6 0x54403281d701b6) (w 0x164c5f6408781ba 0x68c05581a70ab6 0x5e2075c1d702a2 0x75c04380eb01fa))))) (q (q (q (q (w 0x21e06e815100ca 0x2cc415f896517a1 0x3ae1688ace81bb 0xc720b5c5a314c1) (w 0x3f409b416f8b76 0x1b5c71141718206 0x8243f941758592 0x23bc39d41938da6)) (q (w 0x67e0778e42833b 0x1ff41bb85750931 0x1242718d328343 0x1a0c2eb8d3b097e) (w 0x52c36885a3194a 0x1e20d6c1bb003e 0x4b409b4229865a 0x8c5924237826a))) (q (q (w 0x92622282ee8047 0x2fda148cc0700f1 0x15941ab8523086a 0xa4e0bf86970d52) (w 0x244a14ccd3b0f25 0x14487432d800a 0x244469e8bb4868f 0xd2635c832d000a)) (q (w 0x6aa1a7c0051221 0x16f4769435780c2 0xe7e2a48926871b 0x4da1c0c5af0701) (w 0x1e21e6c961149a 0xfce35d863d1d0a 0xccc45685f51df1 0xfce45c83f30857)))) (q (q (q (w 0x1082215c42b1171 0x39c07480910826 0x5ec0c0860f0a46 0x3b4379842512c2) (w 0x2c6446388dd0ad2 0x208c400876f06b6 0x22dc4d98b0911fa 0x1e419a82090a92)) (q (w 0xfcc34385eb0856 0x18f436181f90dba 0x152c45940e99172 0x6fc45a40e981d2) (w 0x3a446185410a96 0x22e42fa88ac81d3 0x20043b78a7e866b 0x23f4584835b06ee))) (q (q (w 0x10944e443f38412 0x20040e78aa30bb2 0x4141c78985191a 0x1b0c3a283f300f2) (w 0x22e42ed882309de 0x168c727884287e7 0x321c42144138b36 0x175c0e781bb1002)) (q (w 0xfcc35484130e8a 0x230c19a85db1046 0x13bc2a088b5037e 0x152c45981f9116e) (w 0x1e32074c54901d2 0x63c5be433586de 0x2a84305824d0e6e 0x107c1e58619155e))))))))) (q (q (q (q (q (q (q (q (w 0xcbc19487450ff6 0xf6c568418f85aa 0xf1e1e38ad0849b 0x24321f9c469155d) (w 0x270449884138bea 0x23fc2fa89108843 0x108603c8421017a 0x1bcc2f5887d0c1d)) (q (w 0x4ec46c863d0bf2 0x1a1435f820909de 0xcc421088cf1192 0x10ae074832f00f2) (w 0x31ba218c76118dd 0x152c21544359656 0xc6c63b442b8a82 0xf2c4cb83210d3a))) (q (q (w 0xe403c431b8e8a 0x5a60b4890c888b 0x90c141804f1b09 0x13bc03d846d14b6) (w 0x1d1474742838412 0x10ac5c481cf038a 0x150448884ef167e 0x11a4084831a88d3)) (q (w 0x10ac07488cf1206 0x11a617085410842 0x23f41b183750505 0xa0e27785ff1746) (w 0x3a3440c897d0c91 0x236407a883b03b2 0x5242778b3f10b6 0x11f603d82e10276)))) (q (q (q (w 0x33445e389b10525 0xa4e1cb859519a6 0x1d2c6b880ed14d2 0x1bb423e88cb1236) (w 0xa0c21580e903f2 0xb842a0842108d2 0x29a43a5829288fb 0xa4e07688cb1236)) (q (w 0xa4c09d831b11b1 0x14ca149c10905c2 0x23644a98499858e 0x232a254c2e10276) (w 0x42414984a90636 0xa0c21580e908fa 0xb842a0842108d2 0x78c3a286488507))) (q (q (w 0x2c241bb88091056 0x23fc09d890d11fa 0x11a410482831192 0x10ac07481f90842) (w 0x246a141c2e10a82 0xa0a149c8cb195a 0x13bc15642838a96 0xab646789031062)) (q (w 0x20aa18dc5750929 0x108631e831b0bea 0x108446485db1049 0x9342a58aa9055a) (w 0xab60fc818f05aa 0x24c446c854b0825 0x7e4605818f055a 0x10ac2a0828300f2))))) (q (q (q (q (w 0x1aec4e9428381d2 0x104e10082ad8c7a 0x281c1ad8a150c99 0x1b140fc89a50402) (w 0x346c15b82d5049a 0x15040fc818f119a 0x10862af8176831f 0x23342a583f31201)) (q (w 0x1b0c29186b1195a 0x3b41048e0b084a 0x82458c88c70ad2 0x18f4074818f00f2) (w 0xfce2a48283123a 0x2f4215c541121d 0x63c1f98469924e 0x63e2a4828301d2))) (q (q (w 0x233403c8cad08d1 0x24740c7832f0662 0x3a607485490506 0x63e2c6857f001d) (w 0x602141c6a71b01 0x2f447f43f3942a 0x3fc1804469921a 0x167413f447d85b2)) (q (w 0x12561998c3484ff 0x12a631e86bb1739 0x1cea24ac1050929 0x1b7432f85c319c6) (w 0x6040c5817e897f 0x89a0c5c593012e 0x22bc637878d075e 0x71a113c1d1060a)))) (q (q (q (w 0x299412441c78756 0xc3c075830a8493 0x331a075c305115e 0x23f448e44cb8cbe) (w 0x133e4c788cc899b 0x6fa280c2c90d99 0xdd43f845098c42 0x29f228ec305115e)) (q (w 0x602290ca7f1bee 0x113456e452797ee 0x198472b872c889b 0x16662778c7a8ab7) (w 0x17f2116c22d14ed 0x165441645b18e7a 0x2a41ef81a88b6f 0x21a450a82568bc3))) (q (q (w 0x3ec0a885e104af 0x554694825681f7 0x23c43442578e06 0x89a2f5c5e102ee) (w 0x89e0e881c716d6 0x39d22fbc11b18a1 0x30e44a645fb801e 0x18447644603835e)) (q (w 0xe641c3822c8c0f 0x1cd2009c013142a 0x20aa0c6c18b031a 0x9bc04d422d984a) (w 0x307a04dc0cf0192 0x17d4428426f802a 0xadc32043879096 0x182e466884f0c13)))))) (q (q (q (q (q (w 0x9ba309cdb70fad 0x15fe2c68e4d0afe 0x270a137c01904dd 0x243a2c6c65f0b7e) (w 0x18662a485411376 0x21941cc855b0a69 0x1b1463b82f9156e 0x156c1008d728ab7)) (q (w 0x156e082890110f6 0x30a450a86611899 0x1bbc6b9820105f2 0x182c43d86dd0ab6) (w 0x13244178105056e 0x3a42a5890100f2 0x15244668619073e 0x190610082428ab7))) (q (q (w 0x21a42c980970319 0x13541af86611a86 0x29bc10b861b0c2e 0x80418086ab0d5e) (w 0x1b1436e835b134a 0x182c37986f110f6 0x13244178105056e 0x152c48088cd0ab6)) (q (w 0x152430c839f01d2 0x164c259418d80f2 0x186c06184d51a86 0x1abc35882f1129e) (w 0x14d2178c1050dba 0x285433083df0506 0x80410b82f10602 0x21ec3628d7314de)))) (q (q (q (w 0x6bc08282b71202 0x1324417818d136e 0x156c37886f30c16 0x152c4668619073e) (w 0x63603c80e90a92 0x2032141c0790ff6 0xa0c3778c8d1612 0xb5c24a820103f2)) (q (w 0x1b14082838f05fa 0xa0e03c818d0666 0x2032178c07b1461 0xbc44278aa519ca) (w 0x6340fc83330dde 0x2404074811b00f2 0x1fec141882f0a96 0x6362158079031a))) (q (q (w 0xa0e15982051ae5 0xe40c6c5490319 0x1fec03c453580f2 0x73c53e87f68ab7) (w 0x632305c1af038a 0x182c5c4461993be 0x3a408d81f90666 0x63429a855b0dde)) (q (w 0x2cfc13d460b80f2 0x182c0c6853509de 0x156c28480010bb6 0x603c818d0a6a) (w 0x272213dc3a9061d 0x6bc135861918c2 0x1ac413d840b0812 0x41424a8cdb058e))))) (q (q (q (q (w 0x156c3778001071e 0xccc29a86d90236 0x603c86c501d2 0x318a135c79701d1) (w 0x25a435786990de2 0x60450b86610c1e 0xd7c5b085930122 0x57c0c686c5097e)) (q (w 0x200c0d78079020a 0x7440dd8845039e 0x9ee000818d04d6 0x1e4439b849b1c3d) (w 0x379433787e90caa 0xc1445785ff11a6 0x431e84ef01d2 0x16746ce4409831a))) (q (q (w 0x9ec37788cf0812 0x65c27781bb108a 0x413581d100f6 0x1bc44ce427b831a) (w 0x9ec46c4409965a 0x9ac0e880790812 0x9ae29a8001031a 0x9aa0b4c11302d1)) (q (w 0xc7c01c427b949e 0x74413d431f908a 0xd6c50a83df063e 0x7e4000826b05fa) (w 0x1b140c6860f0d5e 0x66c398427b80f2 0x1e436286dd0c06 0x1abc353826b0002)))) (q (q (q (w 0x28520cdc18d0c1e 0x2cfc422819b07be 0x238403d84ef19ce 0x41401c827b0de2) (w 0x4135818d00f2 0x2d6a0cdc1f901d2 0x9ee46788d909de 0xf5c1af818b04dd)) (q (w 0x16641c3431f83f2 0xe413d865f063e 0x117c0c681050812 0xa8450a86550002) (w 0x9ee0fc807904d6 0x387c615419b8336 0xf5c1cc818b144a 0x4140e881bb108a))) (q (q (w 0x1bcc13d80390f2e 0x1b740fc819b0dde 0x9ac0c680790d8a 0x17ea0c5c0e90002) (w 0x25345c4419b802a 0x4074811b0316 0x63403c8039031a 0x3ac322867c8003)) (q (w 0x241c1134039861e 0x1fec2a5896d0317 0x63400080790dda 0x78c116422781d2) (w 0x30dc40485a30a42 0x1bcc0c588c91d3e 0x1e411386210dde 0x3a40c681f90002))))))) (q (q (q (q (q (q (w 0x152c2a088fe8317 0x62e000818b031b 0x89e00089bb0319 0x89c116c54b1219) (w 0x14ca000c0010316 0xb24740859514d2 0x244443b86c101d2 0x62e00082e10276)) (q (w 0xb245348ceb1059 0x232c48886bf01d2 0x4170813b0316 0x16546ef85fc8317) (w 0x1b742a4818b1cfa 0xb8409d88770d82 0x4ee37e873d0002 0x62e2c2859704dd))) (q (q (w 0x9ba09dc5410275 0x3a04113c5810b22 0xba428e831084d7 0xa8607b853284f7) (w 0x9ee35e82c904f5 0x370218fc3b10745 0x22bc29982831372 0x2c2a141c2c9060a)) (q (w 0x245433b828306c6 0x4ec48d863d09de 0x243c00080e91222 0x152c2a088ff0a92) (w 0x1af469e85f88507 0xa0c340863d0002 0x1504488813b1236 0xe1e07487970507)))) (q (q (q (w 0xb24150851704f5 0x82435e811b0db2 0x41c3890704f7 0xe1e141854b01d2) (w 0xe1e1c3854b1205 0x22bc3c389b91d99 0x1b641888219060a 0xe1a1d1c2c90236)) (q (w 0x3a4141811b1712 0x19dc251842c870f 0x75415c84f11546 0x1efc321866e8813) (w 0x102427781970cba 0x7dc3d38d570a16 0x1d7c3a987750fd2 0xeac1da842313f2))) (q (q (w 0xc144578d5f16ee 0x1ec35e86d90592 0x91c76680f701e2 0x91e3c788f083ef) (w 0x1ff458e81f70745 0x3a42ff892b0592 0x7de1c380010506 0xd8c0788b911311)) (q (w 0x296c58e82a10a66 0x22bc0fb820911fa 0x1af407482c9060a 0x1a3409241f78002) (w 0x17e407885cb1d7e 0x24044638b1911ba 0x3a414186bd0a92 0x18f42a580010412))))) (q (q (q (q (w 0x152c48181f7070e 0x9fc707412583ee 0x13bc36c8305115e 0x14cc15080f1032e) (w 0x243449f893100f6 0x41648125073e 0xa0c08d854b0276 0x2c741d1400181d2)) (q (w 0x26e43c340e98592 0xc144578b1d19d2 0x127c6c541258592 0x37fa09dc6710cee) (w 0x15fc0c041f78386 0x34405480ab072a 0x75c01d8033006e 0xe3c03c40338112))) (q (q (w 0xee1998078806f 0x1ca141c48b10e1 0x33a150c63d0c86 0x160414143339c72) (w 0x139c2d085d0870f 0x17040958754871f 0x18ca1cac1d907a2 0x4540d643a3972e)) (q (w 0x1e20d6c6d111ea 0x170c6e644099622 0x128e62f854e892b 0x164c0488ae50799) (w 0x14262e189aa897f 0x145e03880f70291 0x2e8228ec6971575 0x168c0d6453398ae)))) (q (q (q (w 0x14d638985aa835b 0x1e22bfc10500f1 0x1af4528458198ca 0xb0e2d082c28b0b) (w 0x1c5a2cbc75b00f1 0xb6403c45998c86 0x16ae2b585d485b3 0x24fa082c10507e5)) (q (w 0x3d46dd43f3800a 0x13a423745db8386 0xe6403c43a5874a 0x84610880788733) (w 0x1e216fc2e105bd 0xbf403c42ff85fe 0xcbe197807885fb 0x1e2180c30100f1))) (q (q (w 0x257403c42f985f2 0x406080807888df 0x1e207fc0ff00f1 0x1b2c03c4107820e) (w 0xb5616a80788bf3 0xcea16bc2d700f1 0xb8419b433b85c2 0xbd617a8078866f)) (q (w 0x1e21cec39d00f1 0x285403c45fb942e 0x39e17080e68c07 0x1e21aac35500f1) (w 0xbc03c43298652 0x182e5128078805f 0x1e2307ca6700f1 0x2a4c03c4619938e)))))) (q (q (q (q (q (w 0xe9e17083a68c37 0x1e228ac51500f1 0x207403c4621932a 0xc1e18380788c8f) (w 0x1e2259c4b300f1 0x25e403c464d96d2 0x197655480788cb7 0x1e233cc7c100f1)) (q (w 0x30e403c4681962a 0x1a3666780788d0f 0x1e2362c99d00f1 0x356c03c46cb9876) (w 0x1b761708d528d9b 0x1e2374cb5100f1 0x386c03c46ef9522 0x1bce43480788de3))) (q (q (w 0x1e2396c98b00f1 0xb8406f4755965a 0x1d664bb807881bf 0x2f23a4c74900f1) (w 0x251c03c40bd85c2 0x1da64c880788eb7 0x1e220fc41f00f1 0xf3c03c441d883a)) (q (w 0x1db617087bc879f 0x194a3b7cb6300f1 0x30a403c465385c2 0x1e0643280788ee3) (w 0x1e201ac03500f1 0x11f403c435186a2 0x1e36781807888fb 0x11a23c7cbc900f1)))) (q (q (q (w 0x148403c42e185c2 0x3ee07d807888d3 0x1e212bc25700f1 0x4c03c45218bd6) (w 0x1e608280788027 0x41645a85f7028d 0xb9a2f5cb350291 0x6c45f347918406)) (q (w 0x160c2c9826e8f43 0x158c2f886b28b07 0xe1415181a301ce 0x14141fe839715de) (w 0x136451b86391802 0xc442e6884d0212 0xb24198887717f6 0x1a1410f86d70076))) (q (q (w 0x1d2c000891307c6 0x39e37e86db0d8e 0x3b52151cd911221 0x30cc48843fd81ee) (w 0x237c48a8b351b82 0x1e941fe80011226 0xb24073891b0d7a 0x5d41f186850076)) (q (w 0x1a1401d80011226 0xee01d8d3d07c6 0x632073c2a714dd 0x34f400089130e22) (w 0x1cec24e87368a0b 0x8c4162449d8dc2 0x14e432f86a70d5a 0x3b62118c4530b7e))))) (q (q (q (q (w 0x244a29cc015001e 0x158e1d8800119c2 0xbba2e6c35b0559 0x273414684c30c3a) (w 0x1bca261c63d18ce 0x1772139c60304e6 0x1aec497427984f2 0x1a163718c048c73)) (q (w 0xcd2353c655133d 0x1784301433586c2 0x15c42cc45218a42 0x3d41bb85848b33) (w 0xc343478b868d5b 0x1cc41fd873a861b 0x27e469d87be87f7 0x25823d9c0f7027e))) (q (q (w 0x19b453747bb86b6 0x1a5435282fe8f7b 0x87c36b830c8d2b 0xea47048dda861b) (w 0x10840c047c1861a 0x87409083108843 0x1f4e3608e348f8f 0xdac1b485b71235)) (q (w 0x165452a89b48b6f 0x152448c47db8b6e 0xa4e14989108fc3 0x1ae41648d3d05d9) (w 0xa2c14689d68fd3 0x1fb615586750da6 0x389a2dbc5b71195 0x15d42c247ef8556)))) (q (q (q (w 0x17dc45a458586ee 0x14440cd47f19472 0x14c195419b8a26 0x18a3f9c47b00aa) (w 0x1a84601406380c2 0x1c3e35a870e8d43 0x1cca3f9c0630fe5 0x2a425b47fb87aa)) (q (w 0x7742ee8279057a 0x24b45c08c3c84f3 0x36b44ed42bd821e 0x169c27144b79656) (w 0x110c53c852a89c7 0x10c23ffc5a10cae 0x111e2238431803e 0x1e52403c5a31a75))) (q (q (w 0xcbc3a44795925a 0x180c10883068e93 0x260c19d857e860f 0x1a5c35486ab0946) (w 0x844180481d8b26 0x20de2c98c469043 0x16c2420c6b919d5 0x99c33845b18db6)) (q (w 0x99e1b382b505d2 0xad41eb86f70685 0xba612e8cf70c8a 0xd0e04481010301) (w 0x118242bc4e50cdd 0x2954283426984d2 0x26b467a865b06b6 0x2c4d444618b12)))))))) (q (q (q (q (q (q (w 0x1429e846090bf 0x242c05e841888c3 0x11843f085470a92 0xe444d644198a7a) (w 0x6fc3f044198832 0x3114416446188be 0x29bc6b0821d0eaa 0x1ec48a8305115e)) (q (w 0xce450f834f056e 0xc1423086ed0832 0x1c820dfc45f037e 0x118637e8ea90dba) (w 0x1c8236ec3b512ad 0x210238fc71f16e6 0x1d4a3f0c2c901ea 0x103a086c10d022e))) (q (q (w 0x22d208bcb3103ba 0x1112420c4190132 0x2196420890f0a0a 0x22d436f8ea50de9) (w 0x1b043a5803b10ca 0x3a944d3474b8002 0x18ec4ac48658002 0x34f435f87db176a)) (q (w 0x232c00089131222 0x1afe432832f0e96 0x16c42dc85631099 0x1d2c46586c110ee) (w 0x158e2c486bf116a 0x1b044888a9b0889 0x4489873d0dfa 0x158c48786bf116a)))) (q (q (q (w 0x1afe2788d2e8ac7 0x22d23a5cbf3044d 0x20b41ad874b1d6e 0x18ec1a44397872e) (w 0x21dc1fc839712b6 0x28ec08243498e82 0x12b40e28c6b0816 0x349c1648a55066e)) (q (w 0x15a41138bf3116a 0x1b1c67a896f105a 0x210448787410dda 0x12d405241058692) (w 0x29636383910cb6 0xd2634b86ab05f9 0xae456a863d1239 0x1d14110885c872f))) (q (q (w 0xddc2ba87148443 0x48e091878887f3 0x2392205c4ab0485 0x1141f585db050a) (w 0x1ae40a6814707de 0x8ca022c0f506d2 0x7fc0d5824b0146 0x1cca0ffc3dd0b82)) (q (w 0x207403c829d0ea2 0x1fc2a7429d8b26 0x12ae0548089018e 0x6562e187dd0329) (w 0x13ec00a85e70639 0xc7659d80cf1446 0x92c14b856501a5 0x1e40bc89511446))))) (q (q (q (q (w 0x162c00880c509fe 0x1c0c00a40c58afe 0xb0414b84df01a6 0x32404780911446) (w 0x56372831d018a 0x31602c806100a6 0xe6404787df0841 0x2a46e5431d849e)) (q (w 0x16e41ee81ab0843 0xc140fb881b1282 0x70c0dc81af05aa 0x212c0338abc895b) (w 0xa6c15b8a6f0482 0x24d410b8233193e 0x1dbc0c044b585aa 0xf541cc808f0b16))) (q (q (w 0x2b340d784b51b72 0xb542568935107e 0x162c03c44b58372 0x15961ea83db011e) (w 0x176e16a8935107e 0x18c02a805b0029 0x20fc25a85db0656 0xf8c16a8935159a)) (q (w 0x12b40dc86e5035e 0xd1c048829c802b 0x14240ff89251a86 0xf74122838d0b2e) (w 0x20bc43d880d109e 0x6bc1f182d5002a 0x6e40e881cd0dca 0x31f448040158386)))) (q (q (q (w 0x2a448e80c700fe 0xb5418c8c9f0466 0x4bc1ee891f0dca 0x4cc4878e2b0112) (w 0x12ac14b89ea80ab 0x1b9416a8323065e 0x180c410405b87ba 0x65402d80638de6)) (q (w 0xcbc49283470bf2 0x1b9416a80550646 0x22408083dd10f6 0x203442781331c56) (w 0x129c3664055905e 0x16e007818f0bd2 0x1aa402d866300c5 0x16e45478cd70d2e))) (q (q (w 0x21202dc101001a 0x1a1c05882a50e36 0xc0410880310de6 0x116a031c101001a) (w 0x34d438d84df00fe 0x2c41528a85010a 0x1a5c39480630c06 0x602031c00d0b72)) (q (w 0x1bcc30180930bbe 0x40400680631caa 0x16e42f2805b07c6 0x193c25d400d835e) (w 0xfa02dc0950866 0x16c27f84a70106 0xbd42a380950202 0x63c04a81810732)))))) (q (q (q (q (q (w 0xb5418c800d001e 0x4dc2f2810111aa 0x16e4372812f0252 0x6e40e1801500aa) (w 0xf8c0d781cd03a2 0x5cc366400d87ba 0x1dc41a481a917ca 0x320c523829b0d52)) (q (w 0x40400683230476 0xf740978129026e 0x15437282d50b72 0x7440dc81c3002a) (w 0x361f181af039a 0x198c26f854708b5 0x180c2da84fb015a 0x222c0bd85670a72))) (q (q (w 0x21245be80e101ca 0x20fc0628a87107e 0x2b3429e83e30b16 0x70c00a8055001a) (w 0x6bc0e681d10372 0xb0462a400d87c6 0x2be44f685e31a32 0x16e440f86e504b6)) (q (w 0x38840ad81f4801f 0xfe12785870afa 0x16e1298a970bc1 0x16e402d803f001d) (w 0x522007c01b07ba 0x20ac03d8cfb00da 0x3c2fc81070a8e 0x4a4416801b003a)))) (q (q (q (w 0x20cc40d8133025e 0x154006882703ee 0x6e40e180150212 0x6bc1f181cd03a2) (w 0xfc3c6882a801b 0xa2c12d86a914de 0x361c4f68a470502 0x35ec6338e530caa)) (q (w 0x1ad431e82b705d2 0x20d441c88311076 0x1b940d781c303ee 0x6cc09b81f90bfe) (w 0x446a85b905aa 0x319a007c00d07ba 0x6e6bd80158822 0xa0412d8697060d))) (q (q (w 0x19546c389ed148e 0x18f46338d7b1ca6 0x1b9417482b707c6 0x189c11581f2807f) (w 0x162c2a380790d32 0x95c0448d350066 0x1b946be803f101e 0x41f181f90bfe)) (q (w 0xf740d985b90ede 0x34a4139405585aa 0x18e28e8d2880b7 0x402a8b030c71) (w 0x147402d405591aa 0x162c1af8d350066 0x1540fc85b91032 0xf7416a81b30ede))))) (q (q (q (w 0x3c0e683e311aa 0x6cc0998129026e 0x340d782d507ba 0xb142a38626801f) (w 0x1442d8c670caa 0x6e442c8851109a 0x17c007800d0002 0xce007813900c2)) (q (w 0xf54301894905f1 0xbe202ac31707b6 0x93430187df0e72 0x16e00b80db05aa) (w 0x393432f85b50e75 0x17e343817b0d2e 0x1a843848d890c2d 0x1e600b80010e76))) (q (w 0x16d400c888b15b5 0x180c33080790b5e 0x16c18c805f0732 0x5c06d80e100aa) (w 0x6bc1f182d50066 0x66007800d0dca 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(2,16979533911),(3,19949194611137382822494212),(6,1035928523971657761),(7,68008829577809227015421985),(9,69823804902882792161992756),(10,2535563674272562609369319913914398),(12,557137701961985985502136139809),(13,20771540461080422854288161752719130654),(15,2147663877),(17,2150190454491575473080290400067602),(19,3221397509),(22,122406432757871135072337926),(23,846777894210412596),(26,9298028309041088766004),(27,106115556941876),(28,309520677044147809166129545220),(29,1121513967912951894),(30,60480052191254),(31,1520401713378798881019732525255135151936613393103051038772),(34,299613528476544795043363528708),(35,2454434025279855001540276064092182),(46,67102725648525156399890567),(49,69823657428013243786584212),(50,716158662146629732),(54,332152146886732073521945629364070679486468),(57,11953940563712092479558),(67,716158662280880228),(70,17614360195764928077450771906454282244),(76,139103321989303),(77,515044717463179285298995593348),(82,139101979811892),(89,113260906021007),(91,563005483926495240),(94,139103723774005),(96,32038858770779428822024222),(97,8080520668986331078804),(105,9224444015624163000482),(107,64877494984771),(108,1130507421997170850),(110,4503172830366779974592985813885070),(111,41543364945224170936755318475294425141),(115,11878866982),(116,37782842964554091782922293),(117,35667222667628603498479620),(125,549694344842077496786124152884),(127,10000425012),(128,86321663090740),(130,9335016377728283361333),(131,10000310324),(134,1751936542622015492),(139,633883637795511625312294396049),(143,14647106643980540108804),(145,423386197419933727),(146,309520677044003691779030687790),(147,212945636025492529259076435972),(155,9798992004),(157,267426181756996974043675885612),(167,19949194656177227588321286),(180,76169706044988039182606367),(181,563003285573984285),(183,1153056759973896407),(184,10537312390),(186,56628540252182),(195,52231030431764),(197,139103053660317),(198,16710811720),(199,1013431426018943109),(201,309521583738553054733680418838),(202,67403481215279180685607045),(203,436896997912944648),(204,552184127567573824471785635976),(205,14161658060),(206,74357719596932352993378470),(207,17614238573116593933007789571059007492),(208,563016480384786461),(214,37783396452457892075339807),(217,8523251546600273862791),(222,1301576577401798660),(223,1139534415144755255),(227,562985691509088288),(228,53332488618049),(233,53330676514833),(246,1139547059999326328),(247,6509723665),(248,139104194404535),(252,163),(254,7932969247040450379935),(263,10773348927599370608644),(264,95118829854772),(265,11544076420),(266,5369077797),(272,75263823494678587202879648),(273,56628540219439),(275,16980353230),(276,106115288719412),(278,138555176222792),(280,127558852731087),(281,126455515504774),(283,118209782145156),(290,824256599485046934),(291,262473514794756239832709087236),(292,20771662155538044358540889757403488302),(294,1040432681274720431),(296,7382630445),(298,119989097659022580941733892),(300,47832446869511),(301,102266259734690),(305,59927746158624),(307,4280140056797311811629),(308,522473086676082733),(309,9335151506613530534050),(310,68723839246381),(311,14631420108),(313,4462560964904438174258791158259764),(316,4482927563801006277222981738569780),(317,4612163455519065301045),(318,130302598029444),(319,531478088451285014),(321,1153060609204125915),(323,7248551953),(328,106115154288692),(329,1135024766727143477),(330,515045321926098099812703469702),(332,20605184110272963916698429520840228892),(335,30238650376200),(336,11954053169645963780166),(337,963839046646939701),(342,68726255222820),(344,32039227741695748285390852),(349,74357129229051205103542439),(350,2150175604651639207684297006964740),(353,436896997912944672),(361,549702808171324472740910219334),(362,12282388532),(363,12550823988),(364,12013690932),(367,837769598262722613),(368,8523359642333554999349),(371,32988905898004),(375,262470492037476332793191841836),(376,47833655009309),(377,47833655205895),(379,131407076188334),(380,846777896022474804),(381,9445746397715199426717),(382,9002857885867223187508),(383,9002839868169239298100),(384,9002857882567748780084),(385,2080555025),(388,4058747614811174461495),(389,34088551759894),(390,56629546958903),(393,9335174019656951717910),(397,563009333559304221),(398,428375616455404435738861903924),(399,4611978782643293782047),(400,855785096552431766),(403,19608263106004520602658591620330676228),(404,106115154231348),(406,1139537163924217958),(407,136901614297140),(409,4340950693250418955957606328443022),(410,15089999660526313381934),(411,136351858475061),(413,136352328261685),(416,531458295094239254),(417,66497856775238581174181940),(418,29139608338437),(419,1139533865389334624),(420,1130506872912248884),(422,544965795038437381),(423,139102583201892),(424,77378373754327766762922036),(426,1153058409375260724),(427,67102725648525156399825031),(431,14698143901),(441,62871263855894124295209100),(444,68725651120157),(445,136353871233096),(446,307041168638452088749129302044),(447,35737148063773),(448,1153048513301143742),(449,75564985024913520790331549),(451,140754468896987),(452,68726255165460),(453,10134036512),(454,8080529676185585819798),(455,53332488675407),(456,139101174472756),(458,968380033428332691),(459,1008875042450776081),(461,247610073336125439753148481540),(462,139100905775156),(463,138555176222816),(464,123705527697436),(465,360322608497287190),(466,4612235521358769496072),(467,1135011021691519029),(476,1432179870104207390),(478,106115690315806),(479,14905446628856040923165),(480,950324398870159382),(481,477898356109135971996419629198),(483,8523265057949247488175),(486,66497856775239681491214470),(487,1139534964633034804),(489,67625804152854),(490,105015642783906),(491,105014904504479),(492,8523220018653901873302),(496,9445732883066818846870),(500,123709756547255),(504,51682885427219),(505,68177841971287),(506,12684107808),(508,563009333559205917),(509,9224480053219892404385),(510,63775231590405),(512,47833453936695),(513,3800421132488084480022),(514,40135328849937),(516,9002857885867223064628),(517,10847144912193243693092),(521,90718098726972),(523,436899197472735261),(524,139103321989175),(525,224307217989731),(526,990912327699300404),(527,106115154108468),(528,1035919734187630735),(529,1769950940997263366),(531,68725986951197),(532,73752592532202717108772885),(533,136904230830166),(534,1459221259950268420),(536,2535563673064448459990437042733062),(538,37782843009597785174704148),(541,531481387455864905),(546,6510264372),(547,20771337624602265603480650423231234066),(548,12027736546106405347334),(549,12027736550504854511622),(550,1040445326866243729),(551,9298199462874392264801),(552,252559717282651716904162476036),(555,26296424220596698611761156),(556,1035941177416278150),(558,1035945575865442438),(560,42540427923887284095435843603856064565),(561,40135865663495),(563,5071211537235903418585006428446870),(564,77378373727300121684746292),(567,56825417196149820548546612),(569,522473088689348653),(572,9150553421901131186296),(574,1098981674178469940),(578,15053020595190753755202),(580,4353895527686773006368),(582,47832312840211),(583,62871558931741709610090631),(584,126457260597391),(585,1139532766213562525),(586,75566940456348175727583382),(587,436896996973273119),(588,98413069115412),(590,74962182506740768702988478),(593,614092012225677363331362037908),(596,68726255484996),(599,7181353014),(601,66498668612138852926332980),(603,1842020080779960352),(607,507612242114533903334986981521),(608,6375989296),(609,2535563674273484960087653168398380),(612,8389140509),(613,1153048513301045438),(614,1008875042450669621),(615,1008911878036652085),(616,8080394567646874599564),(617,37783285817035493674246214),(619,262729560241413001934077090652983817019532),(620,1153060609338237118),(625,35667222852299280850976799),(630,563003284902903825),(635,51682885550111),(640,35667591616024725936332853),(641,544751954487240799467821211788),(642,1121513960731238453),(643,544968543952085012),(644,7637807818416556523665),(650,968361341596360756),(651,40135731363845),(653,9224480056518695600277),(654,138003474841748),(655,8389263405),(656,4503096072946298853675777553211444),(659,4462669912998103529001676059066508),(662,51682885550102),(665,19608263031720259379049951410168053788),(666,866595810711706172487977369630),(667,8191322758108935544991),(673,522476937584328757),(674,262474119257666047147497807878),(678,1010196854899879903752865988640),(683,35667591764660558150385714),(685,136904768495668),(686,20771337609744868921526411570994085919),(687,995397782834733202),(688,1004404982089474194),(689,139104932773974),(690,557130750638545724336495534132),(703,10537312308),(704,4949363559028124375494840501968948),(705,14832746653),(706,563003283292266516),(710,9445872511700449288399),(711,4362567709),(716,563013731605913660),(722,436893149621911583),(723,64877293658143),(725,563003286044237856),(726,68726255484964),(728,9335174031759566930082),(731,8154424756458767228981),(742,103912238260260),(743,262470492037476336092465086468),(745,67103315957858958371430554),(750,869298643609600052),(752,8191142586633432547473),(757,14647012062338702442500),(759,218259904036963),(760,1884387),(762,55531847360577),(763,117658347823127),(764,2007092),(765,7084401000295847854108),(766,77380587615857227866013858),(769,851275997957562420),(771,262463238002848704815876448262),(772,4362526751),(773,9002839868169843277876),(774,7933032301282316247190),(775,5111771392894879038907413972549684),(776,1823994134915096582),(777,20771540461080422669955837252258512926),(778,74357461301979076927676551),(780,1139514621251829812),(781,5030641753271088278661519348006964),(782,68726255394893),(784,9445872512247319167028),(788,14905446628856108064800),(793,43984693362735),(794,9335052387280023371806),(795,56630687752199),(800,11073355784),(803,990910128676118580),(804,633883637574137173534135525521),(805,13429788191944442880044),(806,968380035038961716),(808,15906472108),(809,623993416772075996859885322293),(813,139102986444852),(814,6789203555527171481652),(818,131407076245678),(820,9150553400457030238240),(821,68723839320117),(825,59378996994056),(828,1121500773101920308),(829,563009333828001883),(830,68726725247027),(831,436896997912944662),(832,66497856883326622303944756),(833,53332152991775),(834,122060220711062),(838,1121496923536334900),(842,1112490274037334068),(847,1130507972356915350),(848,130857119236286),(849,563006585048571940),(851,131400028954672),(854,68725651185693),(863,59378527379473),(866,140754468184116),(868,1787970838340345860),(869,896305396288897076),(878,391845606865674271),(883,74357129229057796401078304),(884,58034564336109804059000862),(885,1787969188669833225),(887,55616048501535240717303860),(888,6789226025689974997015),(889,6420241645857945133108),(895,163424709834326936883669647364),(896,139103053660188),(900,9261305965379312730274),(903,563017031751663708),(904,56629748228132),(905,563013731471810620),(906,68726725247036),(908,88859811120689798562496517),(910,9445872513900345000145),(911,9445872513900344737964),(913,4353895510643671613462),(914,1139544861982818492),(915,463922444504735766),(918,1112492474402766900),(923,140753462083774),(929,7181443145),(932,1139547607204642868),(934,55530236583983),(935,123707943616576),(937,1751936540138848260),(938,139100570230836),(939,1769950938648330244),(940,139098959618100),(941,1157564209166524468),(942,1751958533056086060),(943,1823994134176776196),(944,1842008532686258180),(945,55528894365734),(947,3219733),(948,103366442246196),(949,9445602263833278406813),(950,864759856120029237),(951,86321663098932),(952,1130504672546816052),(956,3252517),(957,3350821),(959,3252519),(960,950360687451996212),(961,1769972931565568044),(962,704579),(963,1783483730447679532),(965,1819512527466643500),(966,990907380232396852),(967,1153060608667033652),(968,32988905971732),(969,307041169708493860410606764060),(970,2150175606767665220379519672836100),(971,47833655205920),(972,563013731270230075),(975,9335092956518296076445),(976,40134255026196),(977,43984559145005),(978,563013729055580196),(980,2761029),(981,3252549),(982,3318085),(984,3187015),(985,144295842370696156140246871918623695454214),(986,3252551),(987,3318087),(989,8117288054693976645693),(990,59928820129830),(991,14610298737421724516418),(992,1153043557310316599),(993,3318097),(994,3318109),(995,531454995955179527),(996,55530907729973),(997,3318111),(1001,139104932823228),(1002,14942317599553468121094),(1003,262472306053458110236139733022),(1004,40134791921671),(1008,544971292731154461),(1010,3285357),(1011,855785096551489559),(1012,7895751446385291337748),(1013,68723033800733),(1014,544979539068362799),(1015,6912868399),(1016,117659959279639),(1017,4990047229548098434626918186107015),(1018,1008886589873487968),(1021,77380476935389484456181922),(1022,68723033915421),(1023,531481387388821583),(1027,436896997778391071),(1034,563009329264042005),(1044,262472607214889254981667536900),(1051,7564011834922329342097),(1054,9335178535350804422673),(1056,1139534415145738326),(1060,711649014467035166),(1067,60480387932233),(1071,100066162565253),(1072,9261373532570748764310),(1073,53331481591837),(1075,68723839074333),(1078,8302034753246813757597),(1081,2393586795864289474980583875788822),(1082,66527634972710),(1084,74357719556396108056346774),(1086,16039903312),(1088,11953940559863398596612),(1089,29140346839060),(1091,436892599463444511),(1092,5838635015),(1094,74357129229057795260227616),(1095,15053034108739421585474),(1100,328801257114370053),(1111,1491011),(1112,9334921797192467628192),(1119,164714279950016639465063052577125869699076),(1122,2150158270771006118245676462899229),(1130,139103321907359),(1138,19275956037725488262696618093675855876),(1139,292185889532235221637280219140),(1140,2353021977261412141442458263388166),(1145,1117012568181407864),(1146,64877494984723),(1150,68726255222837),(1156,47833118138388),(1163,66527634972742),(1169,139103322169534),(1174,1842020080779714564),(1182,262463238002848712512457850886),(1186,463922444504809545),(1189,12953575596),(1190,105563586043937),(1192,544759509646406076895413289100),(1194,544965795038625797),(1196,139104932954332),(1197,140754468831452),(1199,61964864567030738534408327),(1200,8117414157133615865989),(1201,77378373754333815083630737),(1203,531485236082286662),(1206,105561169920064),(1208,9150310206077084893214),(1209,15100313672),(1210,7932955736241568268423),(1213,7382859841),(1214,141295566651456),(1215,828762947891486870),(1219,68009641239055924328562821),(1220,262463237744594294381683556356),(1222,544965795038658580),(1225,53330676514864),(1227,855785096552530070),(1228,1013416029701980302),(1229,454903698095767557),(1231,68726859538480),(1232,105007722922016),(1233,1139516819200262172),(1238,16980385980),(1239,123617018879048883485327364),(1240,1941645),(1243,4362567712),(1244,8052408798537953959296356258775061),(1246,68727664844860),(1248,68725986828341),(1249,1153060609338491102),(1250,34637837885476),(1253,522450545815232548),(1254,7248412737),(1256,563013731270221853),(1258,56631359103049),(1260,1139514621251829917),(1261,1842008535035191302),(1262,9445872512798282973304),(1263,53332488560672),(1264,62569327548896197049720968),(1265,1130534913613070498),(1266,531454996156563478),(1267,563017031415726125),(1268,53332152672264),(1271,4899479590),(1272,77379443679000888247312541),(1273,10133700616),(1274,56630687899716),(1275,77379554359465330504622237),(1276,1787965337157812228),(1277,67102504287595721995239566),(1278,8191196629828961018006),(1279,109959552278600),(1280,2147663889),(1281,4899520580),(1282,109961631989769),(1284,6510157894),(1286,563016477566214173),(1287,4353927053983474966566),(1288,563009333827764284),(1292,141303955292260),(1294,17044376567816),(1295,1139528366354800704),(1296,68723839205405),(1299,109960827248721),(1300,554659404659050867546205044872),(1301,609133602644441458771784630280),(1302,2064451),(1303,1906761924259398075710938697220100),(1304,47830836420616),(1307,1153060609338491070),(1308,100066162040855),(1311,100615985537171),(1312,262470492037476332791379714052),(1314,56630687899703),(1315,1126030763625996447),(1316,29139205685253),(1317,37782842856461102850752541),(1322,963856087936049173),(1323,29139205857302),(1324,900806792731754519),(1325,55530236583974),(1326,9224480056518695641235),(1327,4353724365611360108575),(1329,68727664844892),(1330,68727664451629),(1333,56631627382837),(1334,15905701936),(1335,4899340326),(1336,10133602312),(1337,9445872513900345000140),(1338,113260906135695),(1339,69823804902881143901438114),(1341,495452589698629654),(1343,77378373745326614956474513),(1344,544991083940454420),(1345,40136872173576),(1347,117658348609669),(1348,109964048859174),(1350,869298643609600157),(1354,633883637795466583818462560413),(1358,15638249545),(1359,10847144912192438075398),(1363,67405252188283597323616392),(1365,633883637721715641268445642897),(1366,262474421489161483201370275844),(1367,869295895434641574),(1368,53330676531248),(1369,262463238002884740210099412996),(1370,108307264643080),(1375,4353927053985152835622),(1377,67102393539577835217404049),(1378,1135012671898640540),(1381,9445872477612367298735),(1382,86871082803233),(1385,12886081585),(1387,66497856797758229383905413),(1388,544992186539368455),(1392,138548129792049),(1393,126453501706289),(1394,6494006103054195196039),(1395,109960827043889),(1396,68725651431484),(1398,311313),(1400,563005483657994257),(1401,1787965338030366724),(1402,9298059818841827450941),(1403,1134986279256858657),(1405,14352044306644888551455),(1406,1126021964915531887),(1408,531472590288748551),(1409,16912425077),(1411,77380440041904638726308024),(1412,294929),(1413,55529364185141),(1414,53332488560705),(1417,1044962120432017583),(1419,68727262240860),(1420,563009333827960868),(1421,53331213451272),(1422,68723033915437),(1423,9445872502903752286414),(1424,1010196854899879905402200621122),(1426,262474420603587145679784525828),(1427,36574359938870221522337799),(1428,522476937181044741),(1432,869296994543485073),(1433,14462535618802949144606),(1434,1787965339640979460),(1435,15053020599039849799746),(1436,68177841807427),(1438,60479918317645),(1439,53332153073695),(1441,2147721221),(1442,711654507393851420),(1443,436899747496984607),(1446,283757016315592712),(1447,77380476935315260978020374),(1449,2150173129678439523142843855552528),(1450,876592),(1451,7932964725840985636894),(1452,136354542321736),(1454,1126030763626258622),(1455,869283245479673872),(1458,1116961435118215221),(1459,64875347238931),(1463,3557031941),(1466,267426181646271479103239962668),(1467,47832447205383),(1468,633893309312767021187264168093),(1469,56631627538511),(1471,62871559003799854209179781),(1472,14647106643978996654098),(1473,563013732343971899),(1474,725166955476254736),(1475,56631426072631),(1476,4899209238),(1477,139102650900639),(1478,1153060607727427743),(1481,1139545960554700990),(1482,563016480653590596),(1484,539803519761609985081052635269),(1485,138546250604604),(1487,53332488593440),(1489,876624),(1491,77379443638467942919012514),(1492,2535588435189964629980699823538204),(1493,32038895686789422668677150),(1494,1004420927289032734),(1495,138552894521416),(1496,53328394502164),(1498,522476937315917860),(1499,4362567697),(1501,4990022465304342295838578149130278),(1503,1135029716073283614),(1504,1459210814321369092),(1505,860252403705200678),(1513,562985691710398512),(1514,1139547610358988974),(1515,1135012121739755550),(1516,1098999269787467924),(1517,2535563674272562600359921233166366),(1518,5369307206),(1519,3691249671),(1521,19949194611138482535448580),(1523,4899209236),(1524,36557989103176568615828316027817656456),(1527,6778388485),(1528,544996034964398118),(1529,139102114029751),(1532,522450546083667988),(1533,531454995955236895),(1534,60479649685569),(1535,262470492037476332793661702193),(1540,1139537714418565279),(1542,63775231475731),(1543,1008928926440464542),(1544,1004420927825969182),(1545,968375087236792479),(1548,463906499438460975),(1549,68726255386672),(1550,53332622778400),(1552,9224480044422792798398),(1554,68725987065885),(1555,56629010030645),(1559,9076798001593969074199),(1560,1351697),(1567,64877025083411),(1568,144295842228684622966291126048652481576964),(1569,122406174453914507237548038),(1572,56630687899667),(1573,544986688310140998),(1575,51132458672198),(1578,7674638256168252850309),(1580,6789226075719297662999),(1581,563017030878896181),(1582,1035950524204638342),(1587,68726859538497),(1588,59380137852945),(1589,6510313489),(1591,123315045764145495862165536),(1597,436896997979987999),(1599,495452590638293065),(1600,62870636553997930703454343),(1603,77378373727300121617735825),(1605,19608263106005427629073704767975866372),(1607,68726389776452),(1610,47832446959624),(1612,477902286077402023408285507729),(1617,4899520529),(1618,563003285842878496),(1619,563003284903239712),(1621,544969643463712790),(1625,53329870954518),(1626,53330676203540),(1628,16912425027),(1630,9445859000899956359327),(1637,4899495944),(1642,598083),(1643,1153052361591603359),(1644,1139548160517439645),(1646,531458844581601311),(1647,436884901674221599),(1650,40134120751121),(1652,562982942461566996),(1654,6510329873),(1656,35738154885151),(1658,16980123805),(1659,563017031415767085),(1660,7382630465),(1661,463918595878494230),(1662,122602056712224),(1663,436899747228819487),(1664,66526292500502),(1667,16980476129),(1669,262474118335261271873208705030),(1675,563000534513369133),(1676,16040902799),(1677,136904230830152),(1678,47832447107091),(1680,10133700628),(1681,51682885427238),(1683,136353804632183),(1684,1126026915335233695),(1688,1126035161873916063),(1693,53332622811168),(1696,60479649685552),(1697,1008926177124515936),(1702,262472305979671133941301526556),(1703,262472305979617089645590052891),(1706,119687567288493311217205314),(1707,37783285817029995511898167),(1708,17043906764808),(1710,37782953658532082238308398),(1711,47832917008437),(1712,55528894365704),(1713,56630687875127),(1714,14905446623357811671084),(1715,53332622934089),(1716,56630687752245),(1717,56631157776439),(1719,88255274414896243519307780),(1720,4899127316),(1721,4899340324),(1723,4990042272347147856988088348958871),(1724,56628540211208),(1725,563013732344012859),(1726,876609),(1728,1153058959534121150),(1730,262474118076966323544475885574),(1731,33551602663459632861003820),(1734,2398315446752919068680),(1736,68726389776437),(1737,6510092350),(1741,17614360195764928077464284904494039061),(1742,563003286044237904),(1744,20771337619641134942900394858547036164),(1745,55529699647496),(1746,5369307204),(1750,5838733319),(1751,7248404551),(1753,436900846203625504),(1756,855784546461073558),(1757,292763115857379348),(1760,217710416314417),(1761,6752310066280509128768),(1762,14610298723676822274079),(1764,8302025739449482346655),(1768,139103120662711),(1770,141304223498304),(1772,1153058958460068023),(1773,60480052314167),(1777,98530332314965985953374214),(1779,138546250604636),(1782,14905446628856175190060),(1785,1135026966690889852),(1789,62569327476838052316414088),(1790,14905446628856040955950),(1796,140752388079727),(1797,68726255288356),(1799,144296506903556983148246651605430898327556),(1802,1013398437381013534),(1803,7121262956101197283358),(1812,35737819275296),(1813,8264965591174996852832),(1814,4503148070659668846165739286274198),(1816,9150409306713055330424),(1821,47832447057940),(1823,1117015316825890936),(1824,9224480053219892256927),(1827,463924093772226582),(1828,1157562008867749952),(1831,1126036810940031135),(1833,7248404528),(1836,1044962114592628775),(1837,262470492369526738817313333252),(1838,619044377067098614631819894934),(1839,136354475868247),(1840,9297983259302731743356),(1841,32038895686789422534418462),(1843,160630891222355215170900775399415219470358),(1845,126456051982423),(1849,531481384569970710),(1851,47833655287839),(1853,436884901539848214),(1856,9335151506614470058146),(1857,436896996302168093),(1859,1139544860908855453),(1861,423386199232012310),(1862,6509740049),(1864,436896996301971476),(1865,633901771793477301443161743505),(1866,8818399452329718177942),(1869,531481386717470773),(1870,131407076245671),(1871,53332152868881),(1874,16712016102),(1875,1008892084880941089),(1876,9445872511700381974702),(1877,62871226944392128122421384),(1879,2150098845719558045365482201071620),(1882,53331213426708),(1885,71334740861516989099909265),(1889,563017031751606364),(1891,563017031751532604),(1892,14905446628855638130717),(1894,47833655205908),(1895,60477233561645),(1901,136352931709024),(1902,9150485846463022293047),(1910,8523301086194899755143),(1912,136902083346496),(1913,121502545027104),(1919,77380587507724103134396444),(1922,544996035299958885)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743024 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x64019c1c31689 0x178c7554019801e 0x2e9c3018681005e 0xbe04482d5049a) (w 0x157c32f87050e75 0x2241a18177031e 0x1c24229826e80ab 0x180c330873b0e06)) (q (w 0xf54017831900aa 0x2b340808987063a 0xcc0dc883f1092 0x642d9812d026a) (w 0x1b940d783e3001e 0x6e4427400f801a 0xbe099801983a2 0x4044938195007d))) (q (q (w 0x38ac04483470d6e 0x21ec4908925123a 0x40e681d1101a 0x3c00c802f0bfe) (w 0x744753403f801a 0x3e007803f00ab 0x85c2a38a050481 0x70c15b82d5048a)) (q (w 0xfe007803300aa 0xc040c786970929 0x4dc04982110302 0x38b4301876f02a2) (w 0x9142dc81fb034e 0xb541ee81b307b2 0x55c424405b8dca 0x604047825b0686)))) (q (q (q (w 0x1dbc301858b02f6 0x17e41f822f0456 0xb5402f85651b71 0x3c02d883f159a) (w 0xfc00681b9035e 0x1fd4080883680b7 0x14240478d4308de 0x180c0e681d1101a)) (q (w 0x9141c681fb0de6 0x641ee81b307b2 0x6bc16a803f00b6 0x20e2006c00d001e) (w 0x2684491400f8386 0xfe42d800d056e 0x213a02dc5250889 0xfe292803f088a))) (q (q (w 0x2134002874910b1 0xfe41f885b007e 0x3b3a02fccd511b5 0x167c39d82ef0caa) (w 0x139c27585d50b36 0x1445a40798bb2 0x2160f08dc88107 0x168c2d3801f1915)) (q (w 0x148a049c1bb022a 0x1b1c07680f50e02 0x2c60008e48815b 0x1e3a062c5f908f9) (w 0x45ea40c78e82 0x38635282ba81b7 0x257a072c6310ed9 0x1b8c0b7412d83ae))))) (q (q (q (q (w 0x55e35e87a4826b 0xe1a0b7c6e10b19 0x1b042d841778d8e 0x65636989e4831f) (w 0x1b120d3c74713ed 0x78c32441f38eb6 0x7de3168d8683eb 0x1c8a0fdc6e50ff5)) (q (w 0x10542e741ff8dae 0x8ee0eb83cc8423 0x3ea06ec1d901b9 0xdc13c4017802e) (w 0x91636a87fe81f7 0x2fa2126c0010939 0x1b84233424f83ba 0x9e60eb84be84af))) (q (q (w 0x201a14dc1d70a41 0x75c139429d8376 0xa960eb84d684e7 0x2c9a15dc6d509c5) (w 0x1aec2c042c58bda 0x182c06c834885d3 0x1b206cc6ab0d2e 0x984023406d81da)) (q (w 0xbd61f6804787d6 0x3682183c56b168d 0x1d346b081570096 0x55e03d820914b6) (w 0x64e540813f0325 0x6b404981bb110d 0x1bfc12040938da2 0xc5e18288af004e)))) (q (q (q (w 0x20c44288087101d 0x51455a851c810f 0x2fc4498431981da 0xe1e2fc83008687) (w 0xb9a1cccb0108a1 0xda4022814d0042 0x1160e1802181ea 0x2eba1e6c8fb127e)) (q (w 0xf5607a81c517ce 0x2cc5468b3104f1 0x18340d589fd0456 0x14da13cc3dd03b2) (w 0x9e40fe86b1089e 0x7640aa860d1be6 0x249c1ea883b0ba6 0x224432683e10e8e))) (q (q (w 0x7f60c18bbf07ba 0x3e41c800f14ad 0x9e61ef86610499 0x242c48c843d09ed) (w 0xf6632b885687ab 0x1efc3d784e500e5 0x1c403586eb0ec2 0x34402880cc80e7)) (q (w 0x1cdc4f1873480a3 0x10463c08522819b 0x1732074c6dd01d1 0xddc26644158402) (w 0x1a3c5e18b5c889f 0x1b5c6ed8b870caa 0x474757445b843e 0x119e24f87d6823b)))))) (q (q (q (q (q (w 0xaac4cf828b0ec5 0xac014898c8517 0x11be3c18b328053 0x2fe223ec5830475) (w 0x1314297449586c6 0x7dc337449d8a62 0x313c38744ab8a3e 0x3c447244ad8c86)) (q (w 0x44c01e44b58006 0x2fcc4e188b70caa 0x1b8c0528d430b7e 0x2961a38b8b109e) (w 0x5a2091c5a30245 0xe1406f41698306 0x29cc4ad87210962 0x37e36386fd0cb6))) (q (q (w 0x5be363816f04d5 0x22ca135c21f141d 0x11a21c2c4190132 0x7a41a8446983d2) (w 0x24e452288c28963 0x132c1c0826e8977 0x12fe0f38a948703 0x214c40880771ab1)) (q (w 0xff46454077920a 0x13164a286910a16 0x1b942e083dd1cb9 0x137e3af862889af) (w 0x1d0c48344e39566 0xf7409983e089ef 0x9843d1451f8b82 0x22bc5b384de8a43)))) (q (q (q (w 0x44c17a4523860a 0xbd618288af0762 0x337c1d88113008d 0x11e0e88305115e) (w 0xe36306838d04dd 0x155a046cdbb0119 0xf3441d45398aaa 0xbd60dc82f4879b)) (q (w 0x5b405781310349 0x2be0fc86030ede 0x33c04880a704dd 0x1c4559405180a2) (w 0xfbc0a68147056a 0x1fe2053c1b907d6 0x7fa067c1e503b6 0x4862208121044a))) (q (q (w 0x2c6a0b6c65516b9 0x2dd2014c029069a 0x6962b585710e1a 0x16920edc1c10295) (w 0x42472e41ff89ce 0x17242ac8188844b 0x10c32586770276 0x27e43f1814b058a)) (q (w 0x371457d8ab300f2 0x1b3c1d483e50766 0x127c15d404383a2 0x105a03ccc7b19fe) (w 0x6ec42d413b8396 0x1b3c36988ba8313 0xbac3f38146858b 0x34ec15d434d8d72))))) (q (q (q (q (w 0x11060e288628577 0x155e3c38b351279 0x34a2acc59b1915 0x34e12583db1d2a) (w 0x265c5ae82f701c1 0x1cd2069c0d30642 0xea4084843710c2 0x1b8c6138e730f82)) (q (w 0x92e08288ca81c3 0x2ca069c6ab01a5 0x18340d5869f0842 0x2ce1ee813309ae) (w 0xbde46c82f510b5 0x398c5d582ab0479 0x1a7412b8db887b7 0x18ec392869b0843))) (q (q (w 0x1bf412686550ce2 0x197c0c544d79ba2 0xf746e8824d09ae 0x370a0c5c82b1096) (w 0xea41f044d785b6 0x1c1c1f1866b0ea2 0x157e2908baa87c3 0x62e45981330315)) (q (w 0x95e4bf86b104ad 0x14020fec13303f9 0xec410c8cab023a 0x1b4c16487c714be) (w 0x36ec6e28628823b 0x44403789f90ebe 0x6ec0a3814d0216 0x4cc35582568763)))) (q (q (q (w 0xea40b642579826 0x5b610f830b007a 0x23346ea81350149 0x8940b640a5923e) (w 0x6ec5d641358dc6 0x40456b830082db 0x85c18e8a768203 0x1ac416b8bfb0a76)) (q (w 0x60c37182c70d5e 0xed41db8786844b 0xb642b0456581d6 0x20414a42d985ae) (w 0xa561b78dc48103 0x34a2066c94b0199 0x2be30180af0ee2 0x2f7433a86271cb1))) (q (q (w 0x1bb415c84f114de 0x88c12f85328acf 0x87c6bc87111776 0xfb2111c6d300f6) (w 0x33e214ac3ef052a 0x1ec272846d098e 0xec407880428a67 0x2ac419f81d116de)) (q (w 0x10e15b899306ce 0x36342bec06913f1 0x2ac41d88dc501e2 0x264c1b381d116de) (w 0x1d842a687be8b03 0x51c03480f113f2 0xc1c0ff8b6f0296 0x16362b88b9e8a9b))))))) (q (q (q (q (q (q (w 0x7fc1838a410a99 0x15360dd858d16de 0x15940a483b51371 0x9221dac11319ba) (w 0x926145863d1b5e 0x12aa2b2c4b718dd 0x55414d44ab8ce6 0x319c6b745978b7a)) (q (w 0xcd4013828d0512 0x31bc21a836f0ef6 0xadc55881d11326 0x24e14e80928b3f) (w 0x1a2c2e586430e1d 0xc440378431155a 0x35e46b18d231a3a 0x46c13f821f0c6e))) (q (q (w 0x15144d744318da2 0x169627384eb166e 0xc2c18882cf08dd 0x16c66ae86708b5f) (w 0x394c38a84670a5d 0x191434486f9139a 0x119e15b836f19ee 0x16c229ac4c10a69)) (q (w 0x8f420585a90c02 0x27e410788f5187e 0x7c26187790efe 0x4542d382950766) (w 0xdbc15b83ed1b5a 0x83e36889b706c2 0xa5603780271929 0x11241f3807b1699)))) (q (q (q (w 0xfc461f84c10a6a 0xadc10f821d1312 0x37b43e587b70756 0x1d7a1b0c11b08ce) (w 0xd8468e824104b2 0x46c17a84671bda 0x1b4415b82950d6a 0xbd4233829501d6)) (q (w 0x46c36886b5056e 0xdbc00689b681d7 0x187427a426d84da 0xb4406a831086c3) (w 0x10dc084887885a3 0x9ac186830b0caa 0x230a135c6e3043e 0xb2458e430d97ae))) (q (q (w 0xece1b1879886df 0xebc1d5836b0249 0xf9e1b58500824b 0x2e244438ca71481) (w 0x1ec52481bb060e 0x3c426f43078376 0x4245ae81470752 0x10dc33786850caa)) (q (w 0x1c40358c4f094a 0x1ae371850f1456 0x17b413187e50c95 0x15ec21d83d90fa2) (w 0x166c2a9806b0f26 0x2c340e88021183a 0x22ec45688b309de 0x22bc29288b7095e))))) (q (q (q (q (w 0x8616286fd0e0e 0xb2460c808d1969 0x27cc342406b83a2 0x191a046c43708ca) (w 0x12d43af4263884a 0x350413383e51bda 0x38a41d487370caa 0x166c35c82c90a46)) (q (w 0x138a133c1d1183a 0x1c46dd81470216 0x1c60a3814d0222 0x2554283835d00d5) (w 0x23444c406b83a2 0x52c0a68a2b17c6 0x2c7a085c50f0dc6 0x12540d243d98e82))) (q (q (w 0x28a20d2c6b90a0e 0x68441143e583c6 0x14c514440b916e 0xd5c22c405380b2) (w 0x6d477943578922 0x1d0431a85fd1046 0x230c5c586c719ea 0x7e41f186e3116e)) (q (w 0x14ec07182de836b 0x17c41e284d50d66 0x1b1c3a08b931386 0x38e28786e30dfa) (w 0x50444181a513bd 0xa8423686770286 0x43429d87a7086e 0x13bc28786e30212)))) (q (q (q (w 0x34c19241438052 0x8ea069c1f90dc6 0x1f8441541a593b2 0x118c13342a19192) (w 0x99e01486d303a2 0x5be0fc874102dd 0x6541d482170339 0x114c29d81091956)) (q (w 0x67628786e30cbe 0xd7c293809704dd 0x20ec1c98583072a 0xcf407680f504b6) (w 0xa142af846f0a0e 0x34a432a82510cea 0xf441f186e30e76 0x25e0fc816f10b6))) (q (q (w 0x9466a68d1705dd 0x213a142c6eb08d5 0xb7e49088b705ea 0x116a016cc430059) (w 0xbd63718e73185e 0xbd44828bfd11a1 0x1bf4010873b0caa 0xc96162850f0dc6)) (q (w 0x243446c875104cd 0xe4e45786ed1186 0xbd41d48d9311a1 0xe4c37e8021064a) (w 0x86162850f09ee 0x22dc48f86fd05e9 0x38c1ec42f5924e 0x39cc6178a0881c7)))))) (q (q (q (q (q (w 0x38c4618939121a 0x143c37182f50042 0x27044564021858a 0x241413388d081c7) (w 0x39445780e301c2 0x38448f42f5858a 0x1bb43a882f5116e 0x3860108707058a)) (q (w 0xbd645d8d911171 0x212c415849113f5 0x4240a183a90a76 0x143c3718e73184e) (w 0x64c49441438342 0x50c48284ef111a 0xbd428786e30a9a 0x50e16288af09ee))) (q (q (w 0x213c29d860d06ad 0x4241d4882f03c6 0x28341fe880d076a 0xb241b78e73184e) (w 0x22dc48f839700f6 0x3840a189011242 0x1ae428786e30042 0x8629f82c5115e)) (q (w 0x13bc45681d11119 0x143c37188b3036a 0x10a4538853a81c3 0x282403d888d086e) (w 0x1b1c28786e309de 0x50e010819d044e 0x20241ad86150475 0x11c41e89931096)))) (q (q (q (w 0x50c46482a1056e 0xe4c37e86c7044e 0x67427b850f0dc6 0x11e010853f01c2) (w 0x5246558319012d 0x14ec41d81090b06 0x1ec4468437038a 0x243427781691412)) (q (w 0x143c371804702de 0x14fc070819d09ee 0x18540d240478042 0x674380882f04f2) (w 0x233440687e105be 0x249c45b816f0ace 0x143c37180471202 0x11e0fc80210a7e))) (q (q (w 0x34a42f081730a39 0x40c04482a5151a 0x10940e781371002 0x223430a81d9072a) (w 0x38c42183bd1b4a 0x22cc205854d09de 0xcdc457850f0dc6 0x14fc27b80470dda)) (q (w 0x233a04bc1f90042 0x13bc133888d0326 0x2322070c50f0dc6 0x1d4407080e39382) (w 0x11c38388af0dda 0x38629f809709ee 0x2a34081843300c5 0xd7c11d813704de))))) (q (q (q (q (w 0x1b8c2878615072a 0x40e2c1806383f2 0x1bec3d383a50859 0x3c4237821d0ea6) (w 0x4240a48cab032a 0x223421b81930a76 0x153403d8a091b4a 0x1b8c27780290fda)) (q (w 0xdbc27b86b90a1e 0x240a014c3e30a7e 0x18c5138ae71836 0x1534415884b0b06) (w 0x22bc07080290342 0x25c0ce84f7008e 0xf9a014c0210a7e 0x40c4274063824a))) (q (q (w 0xff446683b5105e 0x18c0ce836f141a 0xb2403d8567101a 0x240449088b70da6) (w 0x8429f80470052 0x14ea010c6b9115e 0x10dc0e881bb16ae 0xa62778a09111a)) (q (w 0x212c1d4813301a5 0x1bf415b80431562 0xa4482890d1192 0x143c37186ed0676) (w 0x17c2928305095e 0x14dc0c440438042 0x13bc504888d086e 0x1b8c0218dd1121a)))) (q (q (q (w 0x212a021c0210a1e 0x16041ad83690316 0x243446482b71326 0x12bc28786e30052) (w 0x10c02f8525060a 0x62437340478042 0x11c0b781fd121a 0x8428786e30086)) (q (w 0x1ec6c68be68087 0xbc4bf8018808f 0xadc5378217008e 0x249c6e8833b119a) (w 0x1bb429f80431202 0xa442540198042 0x1bb43a8851f0a9a 0xc14257850f0dc6))) (q (q (w 0x17c00c87070a4a 0x147421040298042 0x3644428404397b2 0x282421b853710a6) (w 0x76405940978a1e 0x25e04b884b1056 0x82452d804f08a1 0x145c0a480f110a2)) (q (w 0x10dc29d85370212 0x143c371807b1412 0x149a059c5ff060a 0x4dc1ff8593012a) (w 0xe341af89fd02e2 0x185412b81d9147e 0x212c415851f0266 0x6842a680970166)))))))) (q (q (q (q (q (q (q (w 0x143c37180290796 0x642928305095e 0xa629f802100be 0x6448f8d911239) (w 0xbc1f740958052 0x1bb415b836b07c2 0xe6a017c0190042 0x52c078811102ae)) (q (w 0x25e03d8be716de 0x11540b885830085 0x1b8c287853b08a6 0x10c227882e8087) (w 0x14ec21b8a03084a 0xf2c00c850f0dc6 0x2404010802f119a 0x1eea017c0950052))) (q (q (w 0x247411888fd0b06 0x3d4406882f0c4e 0x52442781af036e 0x42411b81330296) (w 0x240403d8095005e 0xa401080190dda 0xe8c23740198a7e 0x4ac09b801d0072)) (q (w 0x6402d40218212 0x1540168ec88053 0x29bc3aa821d105e 0x1bb446682b70672) (w 0xb645b88e31242 0xb41f1816f0149 0xa400c853f1202 0x75c05782f8805b)))) (q (q (q (w 0x20bc100891f0afe 0x20345108d731af2 0x240403d8397056e 0x1bb419c80190a7e) (w 0xb449388cd05be 0xbe0fc8029116e 0x22dc47184630215 0x6429f890100f6)) (q (w 0xb440a740398052 0x98a021c21f0242 0x10dc2298a030b06 0xc74109838680ab) (w 0x15429d822510be 0x44c0a48043123e 0x1ec471850f109e 0x78c2bf803702be))) (q (q (w 0x22dc3698397101a 0x14fc48086e3124e 0xbc0148019005a 0x112c5ee404383f2) (w 0x88c07c84e10006 0x4dc2b4801d18aa 0x1d9c3d881490476 0x42409884bd1662)) (q (w 0x54c0c887750ee6 0xa6c0ea838d04de 0x60c1e8851506be 0x78c01c88370086) (w 0x14940af80370afe 0x20341f1807b1242 0x249c45b802f072e 0xb429f89010dc6))))) (q (q (q (q (w 0xe0fc80290032 0x1be42b78ec30859 0x1d842428a030f4e 0x1394274808d021a) (w 0x22340a58b4301de 0x143c3718be708c6 0x22dc49388e31242 0xb429f890100f6)) (q (w 0x760148003105e 0xaac52589bd1239 0x4d46bc826b0dee 0x7741e88921123e) (w 0xc417829f109e 0x1b4c1cb880d00f6 0x14fc4808927116e 0xe60178029005a))) (q (q (w 0x1be40b085eb0f7d 0x298c2d6820b0e2a 0x2f642b4891d0c7a 0x2f7421284e509d2) (w 0x14ec21b86cb1406 0x7447189210bf2 0xa7c42780390c2a 0x240403d8003105e)) (q (w 0xb449380190a7e 0x1b8c2878029116e 0x26243de404383f2 0x27441bc87150042) (w 0x3bc079816302c2 0x185402181090292 0xa7c427801d0072 0xbc1f18003105e)))) (q (q (q (w 0x249c48086b500f6 0x22dc369802d0a7e 0x238c490850f0dc6 0x342c09340038052) (w 0xcfc1328b250fb2 0x35cc1f6802701aa 0x2f9c4db814b14de 0x3744466800d056e)) (q (w 0x1ec18288e31242 0x42c02589ee803b 0xa44466800d0296 0xc03d88e3105e) (w 0x219a010c0290032 0xc00e8927001a 0x8401485250032 0x213c0848a1c803b))) (q (q (w 0x74466864d0652 0x64001807b0042 0x14fc48040038052 0x14f401480030033) (w 0x5bc2f880de8007 0x143c37185910e82 0x3c408887b2803b 0x860dd814d0296)) (q (w 0x166c60e81d102d9 0x268c0c440298006 0xb660e81c50376 0x214447e870b0491) (w 0x13bc50485d10ad6 0x17c27b802d060e 0x9bc24d85c10b36 0x117c00185bf0b76)))))) (q (q (q (q (q (w 0xdc41b40298052 0xa4222402d8afe 0x109405640298a4a 0x55c54f892714d6) (w 0x108c3be891d0412 0x2dbc07881130222 0x16fc2878be70296 0x170442788e31242)) (q (w 0xc2d9802900f6 0x85c0738ae4805f 0x15841ad817c8073 0x25d416382db05d6) (w 0x44c45b83cb0072 0x3b40b880fd0292 0x164c03d85c1109e 0x16fc2dd826f0122))) (q (q (w 0xd6c26640398b66 0x33d44938039106e 0x6dc466882f101a 0xbc0d781b90362) (w 0x16fc2dd826f0d72 0x16cc01485c1109e 0x2c946c2402f8006 0x9c19f82650512)) (q (w 0x26dc5378d7307da 0xca44668be7056e 0x3540898111116e 0x24845f3814b0212) (w 0x1ec2e0884f11c6 0xbc00185b30052 0x20bc016880c8073 0x6e40d881b7119a)))) (q (q (q (w 0x213c0178039035e 0x9bc2e085b30052 0xa600185bf0b76 0x241c46d82b70b01) (w 0xc0148c111192 0x18ec782402d8a7e 0x24144ad86551206 0x740b7874103e2)) (q (w 0x16ec137854d121a 0x236c608802d0b7e 0x17542b48029120e 0x7629f80030b36) (w 0xb60dd853f1821 0xa4016801d00b5 0x16cc01480190006 0x18ec33740038006))) (q (q (w 0x842be87be8033 0x363475a401d83fe 0x242c03d81d1056e 0x9ba010c5410a7e) (w 0x250a014c4fb09fe 0x14f4492402d96ca 0x1e42010c0210a82 0xabc33a402f86ea)) (q (w 0x1aac74e87328073 0x10b2021c9970642 0x3d424c404b8056 0x17c441c86b3125e) (w 0x1b8c7408e870dfa 0x235c2b4850f0d8e 0x1560fc85410042 0x1a1202dc4db154d))))) (q (q (q (q (w 0x76423c813700ba 0x1762e083d1072a 0x10b402580f705d9 0xd6c11d8816811b) (w 0x24bc10488fd1612 0x1a12004c05d0012 0x10dc67e81bb0716 0x2442c81bb1412)) (q (w 0x15a44a1837b09de 0x15d441c802111ae 0x150449280551286 0x106404c88c08043) (w 0x8629e802080ab 0x254202ec8fd125d 0x13ac17740118022 0xd8c1ba8786812b))) (q (q (w 0x2964ef890a8133 0x8441c81c50cd1 0x160c28140ad924a 0x7e41e180bf0156) (w 0x2ce01080a4815f 0x37419b8173080d 0xe3405581330352 0x170400485930b06)) (q (w 0x73c42c881707a2 0x250c05981af0376 0x7e4056892519ea 0x292004c8d70a7e) (w 0x2494004853f03a2 0x96a004c53d0042 0x7e4301402183f2 0x2b60fc85dc814b)))) (q (q (q (w 0x1862059c1f91519 0x7e455540bf83f2 0x3560fc8a7e81a7 0x197206fc1f91661) (w 0x7e445840e183f2 0x3e60fc8c9881cf 0x27c207ec1f9190d 0x7e4749410383f2)) (q (w 0x4360fc8c088217 0x69a089c1f90f3d 0x7e43a4412183f2 0x49e0fc81f4824b) (w 0x93a095c1f907ad 0x7e41e1413183f2 0x4d60fc85fc8267 0x3ea06ec1f901b9))) (q (q (w 0x7e413940fb83f2 0x54e0fc81fa8287 0x3620b0c1f9031d 0x7e411040d983f2) (w 0x45e0fc811682d3 0x12fa0b6c1f916f1 0x7e4234416f83f2 0x3360fc80cc82e7)) (q (w 0x820bec1f90b2d 0x1504004418b8cc2 0xb3402582848013 0x1efc3d587fd0fd6) (w 0x127c6d2404b8aee 0x3d46b8418f8942 0x24b410387ea8323 0x15bc2bb84850322))))))) (q (q (q (q (q (q (w 0xae01582108323 0x3a0c460887d03e1 0x24642b4895b0c76 0x13bc0048cf51072) (w 0x17644858055124a 0x20e449281c509de 0x250c4be8cf500aa 0x1740c9c90b11ae)) (q (w 0x46c1648e66833b 0xdd42778b3f034b 0x6941db875c834f 0x63c2bc87cd1abe) (w 0xddc1b18375034e 0x24ec4608d27033a 0x64c004890b1232 0x1cbc02b861e831f))) (q (q (w 0x1424357840d07ca 0x8bc0d981330356 0x258411d80a31c62 0x15e0ec83cb0dc2) (w 0x205c58482e503dd 0x13bc59f885900ae 0x2448589190b8e 0xddc41c835b0ad2)) (q (w 0xa9c7298d4c80af 0xe040f3840d0936 0x20e402b89250e8e 0x6741ad83770e1a) (w 0x24ec47b818f0796 0x15e49b819311ae 0x2464460811b1d15 0x5c428e41338012)))) (q (q (q (w 0x21435584a70366 0xf2c1c086e11a62 0xb946b9418f8e8e 0x216408a807b0292) (w 0x6d620682a7031e 0x4cc1e5819d06b6 0x249441c874703ce 0x15ac2b785530aaa)) (q (w 0x242c46b891900ae 0x15a449b81930012 0x24ec13d892e80af 0x64c099c0091232) (w 0x242a7419d9182 0x1bdc531892e83eb 0x166c0fa87471bb2 0x242c6b3892483f3))) (q (q (w 0x162c0f381b483f7 0xddc41c81fb0e8e 0x24640fc805d06b6 0xf2c49b80091216) (w 0x15c0c988d7033a 0x6a4094815a80af 0x171c42c89711332 0xf2c39a870507d2)) (q (w 0x17646b87470dca 0x10f402e811514f5 0x195448580091232 0x235c1e587470e6e) (w 0x1ec270846c80bb 0x346402e81e705f6 0x246421e85ff0e6e 0x1d1c1e5890b0012))))) (q (q (q (q (w 0x67446b805703ea 0x16e41ea885880bb 0x240fa805d0b36 0xdd40d2405780ae) (w 0x349c49d88fd00bb 0x2448c85a31182 0x1514024814a8253 0x349c49d805c8093)) (q (w 0x17600489191182 0x56e26384e70cdd 0x14b40dd811b0092 0x1740dd829d194a) (w 0x24bc31e812911fa 0x46c4a1845f1276 0x3b6c00489191182 0x246449b80bd00ae))) (q (q (w 0x12dc24240498012 0x1134776847c80bb 0x2c241ad88170253 0xfe441c820911fa) (w 0x18f402485a310b2 0x2f44a18057125e 0x64e0048919126e 0x205c0ceceed0475)) (q (w 0x82447e8b0906b6 0x15a402b892f0092 0x2f44a185751072 0x1260048919126e) (w 0xbbc03482ab0485 0x454296815b0a8a 0x15ac2b8804910b2 0x18f422f893b11ee)))) (q (q (q (w 0xdd41b182090326 0x250c02b892f11fa 0x2448c8937017a 0x24bc31e82091632) (w 0x246449b80bd1286 0x151c02b40498012 0x2462024c049124a 0x15e02480091ad2)) (q (w 0x19bc2798373102d 0xa5c31d84b90b8a 0x1c7449286551a32 0x3aa44ad828314e6) (w 0x1546e881f117e6 0x250c4be86c70dfa 0x1a637288d70796 0x111a0adcd91125d))) (q (q (w 0x7b20c9c14701e2 0x235c4a1806917e6 0x42429482d280d3 0x6962cd85ed0daa) (w 0x242ff815b00d1 0x12602480571182 0x329c33f8bff07dd 0x3aea02bc11b03a2)) (q (w 0x23cc32984fd085e 0x74c40b844d03ae 0x250c1b583e30ad2 0x24bc31e871706be) (w 0x216407680571216 0x3c0e38ca5028e 0x250c35e836b063e 0x74449d88f7017a)))))) (q (q (q (q (q (w 0x2464460811b0092 0x5d449b400f8012 0x2464460811b001e 0x2f4016400f8012) (w 0x1240048919126e 0x24644ea890a805b 0x2ab44b340578012 0x24ec0a380f701e2)) (q (w 0x24bc00489190daa 0x21645238655167a 0x24bc2cd859d0b46 0x24640e889430dfa) (w 0x9fc3c940698012 0x175473d8e470daa 0x23dc0348d3b03a2 0x2448c81d11276))) (q (q (w 0x56e1ee81a480d3 0xda4496820d05cd 0x1e4c07a8793090a 0x5e403f819882eb) (w 0x4b40488171026e 0x75c2848e5d11e6 0x175c67684e1102e 0x5d42a8856d1072)) (q (w 0x24bc49d88f70ad2 0x216408489430dfa 0x7442ff8245022a 0x7442ea80091232) (w 0x38fc57e866e82eb 0x5d424d863f09d6 0x45442c83dd02b6 0x1b1c37e8a5d00d2)))) (q (q (q (w 0x1b9400489191286 0x17fc02b85f1125e 0x1cd437b8c5a80af 0x166c2d1885907ba) (w 0x18f400489190dca 0x246449d88f70326 0x31ba034c1d10012 0x1d441068069125a)) (q (w 0x24bc02b87070d46 0x171c1f1893b11ee 0xb40e880091232 0x250a007c049001e) (w 0x24dc05e88c10266 0x2302016c0091232 0x151c00489191dba 0xb60078925005a))) (q (q (w 0x2464296843d16b1 0x4d408a859b0012 0x23542c4893710b2 0x246405e86c70e7e) (w 0x1b9400789250012 0x2d94024400f805a 0x14a007c00f1286 0x14841be402d8cc6)) (q (w 0x14e0c5873a8093 0x22ea02bc2330d3d 0x163a034c0010236 0x275445d413386d2) (w 0x195400c8958826b 0x665f981f1044e 0xf7423084d9044d 0x168c5c6863482b7))))) (q (q (q (q (w 0x5820bac3050b36 0x13bc2eb859b1de6 0x4242964161801e 0xcc45f981750086) (w 0x1b6c00083e30796 0x11820bac73d0ac6 0x5820bcc5c3044e 0x1b6c5a74161838a)) (q (w 0x62e21e86fd0e7a 0x5d477f83dd02f1 0x46c08a88231036 0x1cf436086db0316) (w 0x158c0008833087a 0x5860b0800f0012 0x2a1c09c827d1901 0xa5c08582dd12b2))) (q (q (w 0x2b2c11380431a32 0x7c42708a2701b6 0x641e5833117e6 0x6639e86db0002) (w 0x232473d815b14b1 0x20ac74188b30032 0x1b0436d800102c2 0x3c00485630e7a)) (q (w 0x4522891e8033 0x2fcc690804281b7 0x1b6c00083cb0662 0x39a021c00f0e7a) (w 0x23341988043035e 0x3d406d88b70266 0x158c00c8901105e 0x2f9a00cc00f0012)))) (q (q (q (w 0x39e0e2804381ea 0x20ca085c0f50b09 0x24416800113aa 0x19940a94133801e) (w 0xe9c2e182bf06a6 0x34c0b4840f022e 0x39e073813281a7 0x39c486810b1055)) (q (w 0x10c41740e78032 0x34a021c0e71202 0x213c3a283cb0662 0x7040d888cd101a) (w 0x22dc02181af0386 0x2404487882f01b6 0x4004801901ce 0x152c0074019801e))) (q (q (w 0xaf200cc0190087 0x152400c40d390c6 0x158c48d4019801e 0x467a893881b7) (w 0x2432073c00f0032 0x6467a839f13aa 0x39c007800901b6 0x23244ea88d081cf)) (q (w 0x36c00080e7119a 0x3c2a58009001e 0x42e27c826e81cf 0x16540e883f50fa5) (w 0x45e073800f0032 0x45c49c89d50459 0x2400780db0002 0x1bf439e8b4e822f))))))))) (q (q (q (q (q (q (q (q (w 0x10f452288b70dbe 0x36c68d8001123e 0x4ce007839f0012 0x18ec51b865512f5) (w 0x165439e895907ba 0x22dc42786df073e 0x45c099811b022a 0x3c00480db0032)) (q (w 0xa642ea40db81ce 0x3c2a480da81cf 0xec3a28b0681b7 0x428288b50dbe) (w 0x3c361800f0012 0xec4e088ca8077 0xee021800901b6 0x40c19880690295))) (q (q (w 0x2cfc429859b0162 0x1ec00088d109de 0x2ca021c4ef0bae 0x1dac0a8813d005a) (w 0x346406f81a90356 0x40c39b87050662 0x166c05883d11c9e 0xb600088d103b2)) (q (w 0x3c43df8b7713f1 0x359c674857101ee 0x13bc49988eb1b3a 0x65c0d382c9120a) (w 0x3f41988e6b1176 0x73c408802d0162 0x6400488d10086 0x2cfc429807b1266)))) (q (q (q (w 0x406d890509de 0xb606d89c1001e 0xcc4021ce9b1165 0x166c36a87450206) (w 0x38c4ea85a31096 0x1234556406993aa 0x1af45b785990b56 0xcc46b588b28163)) (q (w 0x73c425880901fa 0x241c3a280b10376 0x2dbc2cc8e5a8163 0x73c7468d9d048a) (w 0xcc40938809144e 0x1d140588d631166 0x275446d89070d7a 0x110c02e406980d2))) (q (q (w 0x236c483858d194a 0xb6c6bb80ae80bb 0xf2407c840704a6 0x2c600086df0662) (w 0x73c42588090086 0x1b5402e81af0376 0x10e034835b13aa 0x49c1778a270fdd)) (q (w 0x329412287450b1a 0x22cc19888db120e 0x2c4404405d9ac6 0x6bc0dd81cf1096) (w 0x10c6b188b300ba 0x1a41ad836306ea 0xb44ea80e313aa 0xec06d8019001e))))) (q (q (q (q (w 0x2032016c00f0a96 0xcc43a281271506 0x291445b807b087a 0x24042678001123e) (w 0x24016890f0a96 0x152400780db0032 0xb9438a4009801e 0x13c440400f9632)) (q (w 0xb61308ece8033 0x1eb43af8019047d 0xecc763878b05ca 0x2422f805f0d72) (w 0xee19689388033 0x10e41d80051059 0x2400180050495 0x1bb4001854e80bb))) (q (q (w 0x752034c00908be 0xbcc1fe80f1037a 0xb245068ecd01d2 0x2f72058c0090d72) (w 0x1ab2059c43909ca 0x15bc02540db8322 0x142c123404b8d5a 0xb9a071c51719f6)) (q (w 0x232a074c521042a 0xb8c29c40f99082 0x22040278579047e 0x1eac2f789f90f8a) (w 0x17c35c87870f16 0x3c403d845f0012 0x1ae41d28a650032 0x13e078800900f6)))) (q (q (q (w 0x1e1c6c2834515e5 0x3e448d40fd8222 0x1c40898a5481f3 0x213467881b9116a) (w 0x3e44d6810d06b6 0xc46f89151236 0x48446540718012 0x28340318337105a)) (q (w 0x1ae437683050da6 0x18e0048003122a 0x1c400183891221 0xa4a081c0690012) (w 0x162c03188b5031e 0x1c1c001810314aa 0x18e034800900e2 0xafc06f821709ad))) (q (q (w 0xa04155816f14de 0x202c1e580fd0e8e 0x4243f885f71196 0x5240dc81b7105a) (w 0x1ec5f3802f0f42 0x237c48a86b9092a 0x3f60048003109a 0x24369836f0769)) (q (w 0x112c2728da48207 0x1ebc3dc82e3011a 0x1340ab89db08a2 0x3c435c80970296) (w 0x2407b807b0206 0x460088080809b 0x6dc40580290122 0x132c24d8987009a)))))) (q (q (q (q (q (w 0x79c1e583e90702 0x162c076845f0e8e 0x295403d8103116a 0x18c42680fd01ee) (w 0x237c034891300e2 0x1360048003122a 0x134465836b0561 0x18c42680fd01ee)) (q (w 0x2454034891300e2 0x136004800311be 0x29c45a88d51099 0x3e44d6835b0a0e) (w 0xc46f89151236 0xc03482a30012 0xbea031c009009a 0x1cfc2dc84930052))) (q (q (w 0x22fc488407183ca 0xfac1f783ad056a 0x202c038884d0372 0x26b431d835b0d7e) (w 0x245448d80f91a0e 0xa8c004800311be 0x3dc078800314aa 0x1a4004804d00c6)) (q (w 0x1dfc38c89f8809b 0x7542028a6e80c7 0x17c06d87871b82 0x1c63bb80b308be) (w 0x1c4537828917a5 0x1f22038c7871b82 0x8ec298888106b6 0x18c0208119087e)))) (q (q (q (w 0x3dc00486d10f56 0xbea020c07b01e2 0x383c27084e90ab2 0x1efc12a846a8103) (w 0x1ae41d2808d848e 0x139423640978012 0x29e05b8d4d0872 0x1bec27486430955)) (q (w 0x2cc03d8097011a 0x25e2a988e6811b 0x2dc1b18b1905de 0x266c22840db82ae) (w 0x52408789310412 0x1403d8ecd1112 0x3f6004804d1672 0x40e3a383d119ad))) (q (q (w 0x397405480a300ad 0x216c186859b0356 0x13a40848115098a 0x2f740a481af0dca) (w 0x35a40598be70976 0x10f4651881900f6 0x1b4435c80fd0bfe 0x13459c83f3000a)) (q (w 0x258c0b640578012 0xc146af83370752 0x3f60f280090dda 0x2402680051261) (w 0x3f428583988223 0xadc46c87470102 0x79408882091ac2 0x1ec05985671032))))) (q (q (q (q (w 0x1b44034845f0076 0x3dc59c83f3000a 0x15c07a804301e2 0x446004804d0a4a) (w 0x11c6b0813f01c5 0x166c43688d9056e 0x2f7427084e9098a 0x10f403d89f50166)) (q (w 0x3d4021858b0222 0x1ae41f98b3900ae 0x14368852500d2 0x204a023c009009a) (w 0x15e202bcba309e2 0x120c58b8b9b02ca 0x1c400486b90902 0x43c08a80630f9e))) (q (q (w 0xbc76688890292 0x17c35c849517ce 0xbe03d845f0012 0x117c41985670fed) (w 0x2c440040638012 0x28e403b814b0ace 0x17c37683370242 0x15c1f1807b08be)) (q (w 0x11c01780f500c6 0x13403485c7000a 0x358449440718012 0x23203bc07b15c6) (w 0x1fe4040c5a70102 0x1c403b818f0ace 0x15c031858b03ce 0x1ec22f805f0da2)))) (q (q (q (w 0x3c407a80f70166 0x240028047005e 0x1a43a385c7009a 0x214040885280af) (w 0x3f445d83e90052 0x1b4449988330b16 0x2cc03d845f00be 0xbc07880f501ee)) (q (w 0x1d1c2e38009000a 0x2143f8406383d2 0xa4763852f0ad2 0x154437c850b0e26) (w 0xd6c5cd88fd011a 0x1ae4376833701aa 0x2402f86d10a4a 0xbc07880f708be))) (q (q (w 0x1c60f487470b8e 0x1de41a83271035 0x1dc04889870021 0x161c04285e90b36) (w 0xa41c084cb0936 0x18c03883e90796 0x1b443a3805703d2 0x3b4059845f00be)) (q (w 0x11c01780f501ee 0x171c0268009000a 0x24b420d401180d2 0x142c389852f0d26) (w 0xb94171808d0df2 0x1b4435c8d731ac2 0x1ec22f800900be 0x52a014c0f101ee))))))) (q (q (q (q (q (q (w 0x117c02f811b0162 0x1e741dc405780f6 0xb2c6a780410696 0x13c00c884506c6) (w 0x23423f86f90b4e 0x1ec22f805f0da2 0xacc07880f70166 0x15c07a88250556)) (q (w 0xbc01482b70572 0x6600480e5000a 0x23f4104863d01b5 0x2b4c412858b0032) (w 0xa415b82b30556 0x3d4078801101ca 0x1ec059802f01ee 0x1a42e3845f00be))) (q (q (w 0x2402680050da2 0x12b46a64011808e 0xf4c3898ae90cae 0x1ae43938cfb14f6) (w 0x66004843d122e 0x1964256836304a1 0x64348850b0cae 0x245c67d8a7b07a6)) (q (w 0x2afa00cc009087a 0x199c33683b30046 0x1be42698c4b14ca 0x6426281150fae) (w 0x36445ee804b09d2 0x245c02f89f50166 0x11c008843d1892 0x117c35c804d0da2)))) (q (q (q (w 0x4600480690b8e 0x22d200cc0450011 0xc48d40238006 0x18ac31785428053) (w 0x2132017c0090d72 0xc46540418006 0x11e001890e808b 0x24cc4758093123d)) (q (w 0x210c08188ac8097 0x13e1648d9a809b 0x249a02bc0031229 0x20c461405f800a) (w 0x1a607c890e80c7 0x1a201cc4f30071 0xc48840718006 0x206001800880ef))) (q (q (w 0x22041c4fd0215 0x13cc05d408d8fd2 0x24603a81cf0572 0x1040868829121d) (w 0x23407b80f1023a 0x92c48a88df0d72 0x202a046c009017a 0x10403a882d033a)) (q (w 0x5341ad83690b6e 0x245446f89b70762 0x202a058c1d10012 0x2954020819d1612) (w 0x16041ad85b705ca 0x237c0e889b70162 0x2c600482b7122a 0x26b4086803307e9))))) (q (q (q (q (w 0x22d4058890f0226 0x2f4082824b011a 0x20401d82e10012 0x1e52019c0110012) (w 0x23665981c51686 0x37ec04185830261 0x4dc044807f09a2 0x3bb40ee8a3f02e2)) (q (w 0x216c08a8bb08113 0x23ec04680430112 0x246c0f78819127e 0x2c2c498408d8012) (w 0x1b442d280488163 0x32cc10c80b10682 0x46c1fe819504fe 0x4435c82c916ee))) (q (q (w 0x246c368893f11f6 0x12601980090102 0x32cc0e28b6f01a5 0x168c044885a8177) (w 0x10c0f7808d1032 0x23ec49f891b0176 0x1684447408d8012 0x33b46358c69096e)) (q (w 0x23ec40c8af715c2 0x2f604080331236 0x169c2d18d3b0039 0x2f4044885b0312) (w 0x10c04680f701e2 0x4401d82e10176 0x246c368893f11f6 0x18c00480810066)))) (q (q (q (w 0x236400480810092 0x151c02f401d8066 0xec170801d0093 0x24040891b0022) (w 0xd9c4c4401d8066 0x2c40ca83ab01e2 0x23ec08d8d5f196a 0x240e88b6f127e)) (q (w 0xd6c094885a8113 0xadc05e89b70b02 0x23ec49f80190086 0x74044806303a2) (w 0x4417080331236 0x12400480810076 0xec17080331236 0x7600480110102))) (q (q (w 0x27840d1815504dd 0x4bc03e80a3015e 0x7641e4823b025a 0x1261f984ae8067) (w 0x22bc1b3835d009d 0x2261648c19060a 0x272c12f83ab009d 0x1ac04483ef07d6)) (q (w 0xc1445781d10d72 0x13e00482c91832 0x1c92035c3f31229 0xd74060828d14da) (w 0x16041f6835b06ce 0x10c2ca82b7136e 0x1ac02780190d8e 0x6600481d10102)))))) (q (q (q (q (q (w 0x17400c8b390f09 0x240200cc01d0012 0x1a2027c8c9070a 0x1447f405d800a) (w 0xc1a385470103 0x6600880190012 0x24fc42d81890575 0x249a044c1830b46)) (q (w 0x23ec05d408d8a8e 0x2e6473040a3927e 0x160c2c980df0a12 0xd6c1be8033067a) (w 0x24fc47d86b911d2 0x20ec1af88d903ba 0x355429540338012 0x1a44037860113f2))) (q (q (w 0x90c11e84eb005a 0x3a460682e705da 0x1ae401982031106 0x35a4461893f11f6) (w 0x1b3c0f788191112 0xd0a016c0090146 0x2434016821b0cb2 0x13cc05c402d8012)) (q (w 0xce03a81cf0572 0x2dfc09b807d00a1 0x206404180df00a3 0x1e2c050833d0066) (w 0x23ec211875f0eca 0x76407880f7127e 0x28642d80f51076 0x19da051cad91261)))) (q (q (q (w 0x2cdc3df85d9094a 0x90c0a2814104fe 0x91405082030566 0x276c00486cf127e) (w 0x23ec07b80f113f2 0xa3c01c809e8143 0x28410d86590556 0x1d943cd83b9048a)) (q (w 0xd7c51f80a30846 0x236401680f51076 0x230c47d8011121a 0x35a4044830d10b6) (w 0x640048029003a 0x25840968136805b 0x75c284858304de 0xd3440c810906b6))) (q (q (w 0x28fc1af81ef028e 0x37f44db40398012 0xb9411e409f927e 0x27c10d82a91326) (w 0x2dbc01c80f10ebe 0x7441e6833b1b5a 0x216c186802d07c6 0x4448686ed0112)) (q (w 0x746b488c311f6 0x23400c80090052 0x660088019121a 0x20b200ec00311fd) (w 0x15c4590402d8006 0x2362a3801c8073 0x3c07b84a10d91 0x18f41c48e0b0132))))) (q (q (q (q (w 0x3e47e82090516 0x44004805700ee 0x3c48140578032 0x442a38099920e) (w 0x270448e409f8032 0x4400c809f001e 0x14604180508143 0x37c38282db0705)) (q (w 0xd7c1e88a3f00a2 0x240d088308147 0x123c09e80ae8163 0x28c032808300a2) (w 0x2144043880f06be 0x15940d781cf00cb 0x2c446781a10a4a 0x2400780a1123a))) (q (q (w 0x6402b809f0022 0x6ac04e8032810f 0x28c2cd8109100a 0x35c68083cb03b2) (w 0x2c404388af108e 0x3c48e86d1119e 0x15c04f80a10012 0x233a019c0110032)) (q (w 0x6b448e406580ca 0x64008800f0066 0xbc0048057013e 0x2600880190132) (w 0x3e061883704dd 0x46004839d19b1 0xacc3cd82950ead 0x17c04485af0776)))) (q (q (q (w 0xb3c1d487370e8e 0xc2c32a86590b36 0xf46918d1d0622 0x24fc47d8637043e) (w 0x8a4461811b0da2 0x6600488d9006a 0xdb41d78b430aad 0x2f7c558882d067e)) (q (w 0x74415b8755136e 0x237c3768a1f0672 0xbe0048305000a 0xce0048037001d) (w 0xcca02bc3df1b01 0x2ac28480dd002e 0xd7c01980830b86 0x241e8857f03c6))) (q (q (w 0x4f403080128067 0x2a469481ab0692 0x162c00b814307be 0x240ef85b90afe) (w 0xc3c10c8d648027 0x96462040178616 0x3cc0a58de701de 0x7142ba84411d22)) (q (w 0x1ad418288af0e0e 0xa7a030c0090236 0x142c32b87d700e6 0x245c18483d3095a) (w 0x3124393840319f6 0x46c18288af087a 0x30fc24e8de280e7 0x1ed44fc850d1a3a)))))))) (q (q (q (q (q (q (w 0x21e08d8305115e 0x196421882b30b5d 0x87c01e88750246 0x46c3698305115e) (w 0x204401988528113 0x2414468804b1066 0x7c517404b8a4a 0x6ec2d18bb117be)) (q (w 0x2408d8305115e 0x276004814e8133 0x1bc0ea80870eed 0x27471d8149030e) (w 0x348c68e8aed0616 0xc14457821f0c6e 0x19f2037c11b0da6 0x2d0c6ae8aad0aee))) (q (q (w 0x27622181b10b4e 0x27452589e70b5d 0xc4432c868b059e 0xf443a8d1d0616) (w 0xc14457821f1ac6 0xf608d86d30d6a 0x5ca00bc25d002d 0x310204ec0090e8e)) (q (w 0x13b46d6810f004a 0x3a340488b0903de 0x10d2012c009039e 0x11045a18dad033e) (w 0xfba048c1c5184a 0x26da01cc039066a 0x1a3204fc70715ea 0x2f8a050c0090c82)))) (q (q (q (w 0xae40f78e8d004e 0x1fc09b40278012 0x2417f407d80fa 0x28e00482fc80ff) (w 0xc02054c0090451 0x2417c40ab8012 0x2c6004857e815f 0x41a05cc00901fd)) (q (w 0x242fc40bb8012 0x30e00482d4817b 0xe42069c00905ad 0x241ce40d58012) (w 0x36e00485fa81af 0x2b2052c0090149 0x241aa40ad8012 0x37e004832881bb))) (q (q (w 0x2fa071c0090c1d 0x2430d40bf8012 0x3a6004862081cb 0x1a078c0090965) (w 0x2422240078012 0x38600480e081e7 0x102207ac0090cf1 0x242ad40f78012)) (q (w 0x3f600486e881f3 0x1bc207fc0090ddd 0x2439641058012 0x42e0048758820f) (w 0x2ea2086c0090249 0x240f941118012 0x1b6004806c8227 0x107a08bc0090ed1))))) (q (q (q (q (w 0x2420e411d8012 0x48e00483ce8243 0x3102092c00905d1 0x243b841278012) (w 0xd60048034825b 0x312097c00906a1 0x243c640c58012 0x31e00480c68263)) (q (w 0x1d52099c0090521 0x2419741398012 0xde0048036827b 0x50a07dc00901f5) (w 0x2434a413f8012 0xfe004803e8283 0xd2206cc00901b1 0x2400641438012))) (q (q (w 0x5160048410801b 0xc5a0a6c009070d 0x24258414f8012 0x406004810082a3) (w 0x167a0a9c009041d 0x240be41558012 0x2600482d882af 0x21120adc2010155)) (q (w 0x24620b0c85b0832 0xe7c4a141659dba 0x13e027890c82d3 0x5b615982ab0f15) (w 0x235a0b7c0471249 0x2b141194045808a 0x45c07b813682e3 0x2ec09b40f7817a)))) (q (q (q (w 0x1446c40b98172 0x18c46040bb91ae 0xd601a8942822f 0x4de497834f1261) (w 0x46c5ef801f010d 0x17401a80ba810f 0x20e202ec5250b8e 0xd6c1b880a30162)) (q (w 0x1ac40784173817a 0x53413a821282eb 0x2c405e81810202 0x2940ba80e08203) (w 0x3c4358810081c3 0x2ec02a8168829b 0x3da02ac5c700ba 0x407a832302e2))) (q (q (w 0x17636f813d0186 0x404358854701e1 0x3c601b858b03ce 0x42a07ac0ef024d) (w 0xb0c462410b83ae 0x49e2b685730396 0x105c2eb84e71189 0x23120b4c57303a2)) (q (w 0x105c2b981690b42 0x7442ea416983a2 0x72427588c482e3 0x5c42d081d1082e) (w 0x2dec0158bb482eb 0x2ba015c63d191e 0x1a2057c35b0402 0x1be4531405580aa)))))) (q (q (w 0x9a4347887280d3 0x18f435b8a11172a 0x25e04b80a682f3 0x1a2053c3651705) (w 0x104c0a240698ade 0x3b405e856902ce 0x2c64057871482cf 0x2be076863d02ce)) (q (w 0x5e1d480170255 0x3094213861d1aa9 0x1a0c6d980e68257 0x24fc42d81890b46) (w 0x1cf 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,1761401),(2,16979533911),(3,2435096330065307287556),(4,122607560278171),(6,12281454625),(7,62266616406588479379767441),(8,139105000063133),(9,4685796235351266248364905882427537),(10,2535563674272562609369319913914398),(11,122108555153450922745978902),(12,9297717526030774362176),(13,20771540461080422854288161752719130654),(14,109959283654728),(15,2147663877),(16,12483674284),(17,100063679004726),(18,4612163453320042135569),(19,436885449617842182),(20,138546787590230),(21,2535588434585907715197086531682376),(22,85770027843612),(23,76472454161846499011207223),(25,64684947809795086398759057),(26,1135043458492727420),(27,12953559197),(28,20771337609745775615846085995704729632),(29,1035945570361876582),(30,37783396438941594091446301),(31,824245601549426718),(32,86869539471390),(33,963856090486743068),(34,136352327450688),(35,123153423269974),(36,68177841971254),(37,313096999642853433478940878648362697719824),(38,8781663589061758468126),(39,900788101638062144),(40,65893873552836427145953425),(41,75566940564452160984006828),(42,74961702814811661779337280),(43,9445858996503520338079),(45,8228180198765087563912),(46,9298280515022697717916),(47,1008874494372872279),(48,4612231007314452602909),(49,963870384137904182),(50,4340933355440075706214682133233680),(52,68726255476765),(53,117656066662507),(54,4949452663205492215697563824857092),(55,299612622889083818133365907484),(56,558512880690577472),(57,2535600813079495501304773040594973),(59,8120991830),(60,3911173667720197054495),(62,110510717673609),(63,1098979476094877844),(64,1139528366891671624),(65,119860794826897),(66,1013430876397641887),(67,14647246267115001798688),(68,37783396438947093193162807),(70,123703179001928),(72,4612163453320042135581),(73,37783396452457892075290655),(74,2150175605558518093897895155974188),(75,11419297429910899380497936529037831395580137504772),(76,436896996301987868),(77,515044717463179285298995593348),(78,123708011643025),(79,7379400259749999550496),(80,1121496923065679880),(81,1098981675520901268),(82,12685000861),(83,563013732343963677),(84,12953526455),(85,1098981675118133396),(86,12953559214),(87,7231952407951835373589),(88,1286293),(89,5839118409),(91,563005483926495240),(92,1220742),(93,1116998269026361408),(94,245),(95,16980091054),(96,32038858770779428822024222),(97,1499315),(98,12617810067),(99,16980476097),(102,9445840978256116326572),(103,1013398437380734992),(105,1532083),(106,16980123837),(107,16980091037),(108,138001058742420),(109,864795043981426716),(110,140754200363191),(111,12953510038),(112,8117468213524424818845),(113,623995531359238163929127682196),(114,614092010897349643391298748536),(115,623969536944935865329245503516),(116,1153060609405190328),(117,309521583738530548281153953847),(120,15101075613),(121,794710),(122,17614238553306228389349761080920948740),(123,103366442500230),(124,16712007873),(125,8154397735417671835793),(126,7084297404310278815774),(127,6789068420597563564124),(128,990895284061208733),(129,130856984780959),(130,828762942589108247),(131,135802304004244),(133,139098892509329),(134,16980582583),(136,309520072655024979245288226844),(137,16980582557),(139,1117010367546884150),(142,12953510023),(143,14647106643980540108804),(144,120960977502356),(145,139103389237431),(146,73751264200033610693927013),(147,2150175606465433797019753884606493),(148,69822882520639812010221713),(149,980486293957048795402758275101),(150,138001058660500),(151,9445602264932588716177),(152,120960373563525),(153,12953510045),(154,8486321982370728190006),(155,136353804157028),(156,16980050077),(157,436899197473005597),(158,16711622839),(159,8117351106189076889745),(160,135802035404948),(161,138001327259796),(162,9003002007652771594388),(166,990901881802064029),(167,2029358036284736684040),(168,9445746381771072970897),(169,2535600813985710115549743749005343),(170,4612163453320042135617),(171,986375740105851025),(173,1098981675118002213),(176,8301746470084439105566),(178,9150548940839411572791),(180,262472608211112520201905037341),(181,563003285573984285),(182,222108462825521),(183,136354475016278),(184,53332622934081),(185,74960190019635595149058109),(186,262472608174219032054485934109),(187,17181941979),(188,20771641897887241898361398335662964758),(198,16710811720),(205,14161658060),(206,571994796486362386585175171217),(217,8523251546600273862791),(223,1139534415144755255),(237,15944395137032),(251,4095636594410358423596),(264,32039854985043498058162180),(265,11544076420),(275,16980353230),(294,8781690633759871205566),(310,100613703082029),(311,14631420108),(316,8523404690429020856479),(319,531478088451285014),(323,7248551953),(330,47832447188997),(335,30238650376200),(342,68726255222820),(376,47833655009309),(377,47833655205895),(379,76169410897082861440811063),(385,2080555025),(393,9335174019656951717910),(397,563009333559304221),(419,1139533865389334624),(431,14698143901),(432,831933489058313194882934046736),(444,68725651120157),(447,35737148063773),(455,53332488675407),(464,123705527697436),(478,106115690315806),(479,14905446628856040923165),(480,950324398870159382),(483,8523265057949247488175),(493,32038895686789422534393886),(504,51682885427219),(505,68177841971287),(509,9224480053219892404385),(512,47833453936695),(522,103914922811493),(533,136904230830166),(544,6510190621),(555,26296424220596698611761156),(558,1035945575865442438),(567,32038895686787773401235486),(569,522473088689348653),(580,4353895527686773006368),(587,436896996973273119),(593,614092012225677363331362037908),(596,68726255484996),(605,9298194941127789568073),(612,8389140509),(653,9224480056518695600277),(654,138003474841748),(665,5302198337),(686,20771337609744868921526411570994085919),(722,160630891526673072034161576796431929360388),(723,64877293658143),(726,68726255484964),(727,2393586795864068073516003777298454),(760,1884387),(762,55531847360577),(771,262463238002848704815876448262),(772,4362526751),(776,1823994134915096582),(777,20771540461080422669955837252258512926),(782,68726255394893),(793,43984693362735),(808,15906472108),(829,563009333828001883),(830,68726725247027),(848,130857119236286),(851,131400028954672),(906,68726725247036),(911,9445872513900344737964),(914,1139544861982818492),(923,140753462083774),(935,123707943616576),(971,47833655205920),(980,2761029),(993,3318097),(1002,14942317599553468121094),(1015,6912868399),(1017,4990047229548098434626918186107015),(1034,563009329264042005),(1081,2393586795864289474980583875788822),(1111,1491011),(1139,292185889532235221637280219140),(1146,64877494984723),(1156,47833118138388),(1189,12953575596),(1190,105563586043937),(1206,105561169920064),(1208,9150310206077084893214),(1209,15100313672),(1214,141295566651456),(1225,53330676514864),(1231,68726859538480),(1240,1941645),(1243,4362567712),(1250,34637837885476),(1258,56631359103049),(1262,9445872512798282973304),(1268,53332152672264),(1279,109959552278600),(1280,2147663889),(1288,563009333827764284),(1292,141303955292260),(1302,2064451),(1304,47830836420616),(1311,100615985537171),(1314,56630687899703),(1326,9224480056518695641235),(1335,4899340326),(1338,113260906135695),(1347,117658348609669),(1348,109964048859174),(1358,15638249545),(1367,869295895434641574),(1368,53330676531248),(1377,67102393539577835217404049),(1398,311313),(1400,563005483657994257),(1409,16912425077),(1412,294929),(1417,1044962120432017583),(1428,522476937181044741),(1436,68177841807427),(1441,2147721221),(1449,2150173129678439523142843855552528),(1450,876592),(1455,869283245479673872),(1472,14647106643978996654098),(1474,725166955476254736),(1498,522476937315917860),(1499,4362567697),(1504,1459210814321369092),(1517,2535563674272562600359921233166366),(1523,4899209236),(1527,6778388485),(1543,1008928926440464542),(1549,68726255386672),(1552,9224480044422792798398),(1560,1351697),(1580,6789226075719297662999),(1582,1035950524204638342),(1587,68726859538497),(1599,495452590638293065),(1610,47832446959624),(1618,563003285842878496),(1628,16912425027),(1630,9445859000899956359327),(1637,4899495944),(1642,598083),(1650,40134120751121),(1661,463918595878494230),(1683,136353804632183),(1707,37783285817029995511898167),(1717,56631157776439),(1725,563013732344012859),(1726,876609),(1737,6510092350),(1745,55529699647496),(1750,5838733319),(1751,7248404551),(1760,217710416314417),(1762,14610298723676822274079),(1779,138546250604636),(1796,140752388079727),(1802,1013398437381013534),(1803,7121262956101197283358),(1821,47832447057940),(1823,1117015316825890936),(1824,9224480053219892256927),(1827,463924093772226582),(1833,7248404528),(1839,136354475868247),(1851,47833655287839),(1862,6509740049),(1864,436896996301971476),(1871,53332152868881),(1874,16712016102),(1894,47833655205908),(1912,136902083346496)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743024 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x234c41280870255 0x1bb44a680bb119e 0x734500412b81e6 0x7c47a800682cf) (w 0x36b408a85a31212 0x181c71d417d83a2 0x22bc461806b1076 0xfac1df83ec830f)) (q (w 0x3bc3088b811b8a 0x20ec01f837f1212 0x36b41828b390092 0x2940074049801a) (w 0x230424b8858814b 0x1e5c07940ef81e6 0x1984052418983a2 0x59449b40a58cbe))) (q (q (w 0x62e22f85491182 0x32f20c7c3df0d41 0x75c0078143020e 0xd6c1d4881901da) (w 0x36b40c3875105ee 0x2ac408d8e9f028e 0x74401781551326 0xc45782b701e6)) (q (w 0x35f41f186ed0672 0x11c075805e801f 0x3e6be88af001e 0x22dc03181550045) (w 0x22bc0018d7d001e 0x3cc49d8174801f 0x250c09c883902d2 0x22bc1f1893b0672)))) (q (q (q (w 0x1812017c54b01e6 0x17b41d4859b1c12 0xadc10f83ed1ad6 0x41e07981d10db2) (w 0x9e432f80d90e61 0x3663708e3f04de 0x1ac410081730559 0x10bc2c984a3028a)) (q (w 0xd7c083893701b2 0x18f418d88390162 0x24bc19c80ef0ea2 0x149400780bd07c6) (w 0x176206cc0f30e0e 0x152c06c4095812a 0x5c2017c00f005e 0xc4c415859b02d2))) (q (q (w 0x3cc08d890d0226 0x3660008905120e 0x2ed401c82050129 0x3644ff8ca50d76) (w 0x391c1f683af0756 0x241c4858001120a 0x22bc15b802f1206 0x3cc08d81d1001e)) (q (w 0xe60798046805f 0x1e424484730181 0x302023c33f0bda 0x4ec1bf85a50c66) (w 0xcfc02480430306 0x11c5f78a2d1b5a 0x1458186ed026e 0xadc1f68d7d0da2))))) (q (q (q (q (w 0x126182800d136e 0x9c01f81291031 0xec024815f02fa 0x1bb409b805f008e) (w 0xadc1f683050006 0x1b444db835b1afa 0x2c0c007800d1b5a 0x9e01c8005145a)) (q (w 0x54c13680151239 0xcfc6be830502aa 0x344db82b707da 0x9c48640158072) (w 0xe40028a2d002a 0x14fc4874027801e 0x250a01cc0f31202 0x45a01fc0270a96))) (q (q (w 0xe4292802f0a96 0x1262a58924808f 0x51a023c027008e 0xcfc5db407981da) (w 0xf0409140958182 0x3be2ff86d50be2 0x94c53a82c10195 0x122c27e815d0656)) (q (w 0x2c5438031090e 0x9dc0bf82130ca2 0x165400880ab1362 0x30c05e80b101ae) (w 0x2d402c832a8017 0x11d404d8b1314ea 0x484098847708e2 0x1b94061826f0336)))) (q (q (q (w 0x1c9413b80208023 0x56405f83590156 0x128c12685130cc2 0x89c008848b181e) (w 0x7ac08680c3017a 0x4637e86e50016 0x22c195822b0581 0x16c04d80c9150e)) (q (w 0x197c27c824d09b6 0x7ac37280c3090e 0x8403c80108043 0xea400589e900ce) (w 0x205c07789371b26 0x60c2d181151d1a 0x3437e852507c6 0x11c08689250dca))) (q (q (w 0x2e0138039007e 0x42c0558c31102d 0x4605e80b101ae 0x13cc6d187ef0129) (w 0x24ec492881700ea 0x308422e4021925e 0x20c3f9847b18ba 0x144428c802100fa)) (q (w 0x17c4311812314ba 0x1bf429280bd0bfe 0x21641ee86e5060a 0x2712010c0c3021a) (w 0xdb405580c10402 0x26dc15b835b067e 0x8449b81b30172 0xf746c980111072)))))) (q (q (q (q (q (w 0x249449d800b10b2 0xc14061800d021a 0x9c05e803f008e 0x434459400b8072) (w 0x2404485890d01b2 0x2e013800b11b6 0x9c017854b1181 0x1572008c0270092)) (q (w 0x306c15b84e709d6 0x3cc0068ca5056e 0x845ed89b68043 0xadc49d892f11ee) (w 0x34182800b004e 0x9c02480110a96 0x240401788b28023 0x4f405140218022))) (q (q (w 0x26dc1ad80210186 0x242c0e8809f0162 0x9c00580111202 0x462a3800b817a) (w 0x2434485853d0101 0x8600585490022 0x341f681530035 0x7407588b304da)) (q (w 0x15244ff890b0d76 0x44481890711b6 0xadc00585c70042 0x4603b892e8017) (w 0x6e27781270bb1 0x4e441c81cb1276 0x24944a188c101e6 0x22bc1f18339001e)))) (q (q (q (w 0x86079842a803b 0x247c0e8801b1065 0x6e15b8b55148a 0x44c00d8135116d) (w 0x7400080210976 0x5ba00dc00b115e 0x17d4005401d81e6 0x249c1a389248043)) (q (w 0x7429281370042 0x17d40868926804f 0x4f431286f51432 0x6c01380010dbe) (w 0x6e05e800b08be 0x864928021125d 0x840078ccb0029 0x3e005807b0036))) (q (q (w 0x5607981890269 0x22dc48f8a450855 0x38a00ac001002a 0x28402e872b0a36) (w 0x30c36f813d01ba 0x42f88625002a 0x6c383807b001e 0x117c15b83e3017a)) (q (w 0x6fc08b400f8016 0x4c0c780e0802b 0x4e2dc81df0b16 0xc03181bf0051) (w 0x8629e89188037 0x294009401b8036 0x216c41d80b10027 0x18240d781c31032))))) (q (q (q (q (w 0x46c25d814b02ce 0x6c2928117002a 0xf8c19c807b08be 0x14cc0fb8c66802b) (w 0x81410f82191af6 0xadc01182430482 0x8435d863d00f6 0x4fa00dc0150022)) (q (w 0x20040a0812d1c82 0x2c42c585b90caa 0x208c4218c6715e2 0x39dc6be80eb1172) (w 0xadc12182010992 0x8603d88af0b8e 0x205c05880cf0025 0x132457888591072))) (q (q (w 0x23040b28609126e 0x6c2928021125e 0x117c1f18339002a 0x56a009c00f0016) (w 0xfbc12180ed06b6 0x2f415b807b17ce 0x2c009800d0186 0x2c2a4800e8017)) (q (w 0x47c6e08c1a8017 0x82c108887309d6 0x12a41bc87150cfa 0x15d405385ad071e) (w 0x1adc33d800b02d6 0x19ba006c63d0da2 0x5b40fb87c306c2 0x3e31e82ab0572)))) (q (q (q (w 0x22bc41d803301cd 0x46c13f800b0176 0x4e2928d27022e 0x2d0c2208dad01e9) (w 0x206400981c51d22 0x1402f890d1d3e 0x149408b88af00d6 0xfdc0744013803a)) (q (w 0x136c26e83fb0e6e 0x20c03e80cb01a2 0x9c40628e9f102e 0x277438f89b104ee) (w 0x5dc06a80c70dfa 0x2494485897d1286 0x149405d81170026 0x4e05e800b003a))) (q (q (w 0xd406a811d01ed 0x30c00e80bb0152 0x4fa009c00b0026 0x15a4052851d00ae) (w 0x5e407f8b85084a 0x2c40258803108a 0x3401280890126 0x234c3a883390256)) (q (w 0x22bc00588cf119a 0x149469380130e0e 0x192006c01d0236 0x244012883116be) (w 0x2c495891d0126 0x5600e8525115e 0x394c14a84eb0421 0x115a00dc63d1836))))))) (q (q (q (q (q (q (w 0x325415683db1652 0x16bc10e8239046a 0x5e400d82b30556 0x46c13f863d0016) (w 0x6e3838b030132 0x20d4409803310a9 0x349c74680990036 0x355a010c11b0a4a)) (q (w 0x17cc0a781f70a1a 0x394c0bc8219040a 0x2bb45848c95133e 0x2c03a82b90606) (w 0x18f408d87071606 0x19dc30e8b52804f 0x14a014c63d1ca6 0x1aac06980091296))) (q (q (w 0x5ec0c08101011e 0xacc15581110ad2 0x78c42785a70052 0x1b84013880d0066) (w 0x1bc0588037123e 0x2c0108921105e 0x349c3838b03115e 0x5431e801d0a4a)) (q (w 0x76a004c013001a 0x3704014402180ea 0x29c0d88069010e 0x2c0c08d80210c7a) (w 0x36bc20040278e0e 0xacc155800f08de 0x2f02007c63d0016 0xa5430e84f50f52)))) (q (q (q (w 0x5e40078e530cee 0x29c4908021004e 0x18f40048061007a 0x22bc005800d002a) (w 0x349c00987071606 0x2600e811b0a4a 0x241c48080910035 0x4c45780091206)) (q (w 0x2600e85251a4e 0x210c41180331001 0x22cc0498091004a 0x2445e88b7115a) (w 0x149445780130016 0xfc40034009803a 0x46c6d6801f028e 0x2162003c1bb0b46))) (q (q (w 0x22bc41c80070066 0x242c00588d70a4a 0x2444608e9f102e 0x7400489251276) (w 0x20c2003c013115e 0x672004c8cf0266 0x12a4468835b0ad2 0x13ac108802b1422)) (q (w 0xa9c60d8e5317de 0x55c51f81d700a2 0x200c04980b1108a 0x1c1c58188d3104a) (w 0x2431e82870cf6 0x105403f400d8016 0x2a408e80b901ee 0x6e06180bd002b))))) (q (q (q (q (w 0x2400d800d1191 0x379c048400d8016 0x2c0c65c800d0aea 0x54466400d8e0e) (w 0x2f4005800d123a 0x7400380c30026 0x4941e38936801b 0x47407280b9015a)) (q (w 0x235c49780a901be 0x4c00380c3001a 0x72003c0bd0016 0x1e003845f1cbe) (w 0x5c2dc81510199 0x3b34518861102c2 0x151c027807b05e6 0x10c37080211032))) (q (q (w 0x3c43a3811b0076 0x2ec1f981170032 0x1c429286d1000a 0x22bc00385c70016) (w 0x4e0468006801b 0x103440580fb0109 0x19bc15382b909c2 0x40c1e88655133e)) (q (w 0x1040f080030e8e 0xb4009807b053e 0x4401180f10c7a 0x34003800b008a) (w 0x564b980068023 0x2c3a780f10741 0x2c3a74017800e 0x1a9c0814019800e)))) (q (q (q (w 0xf4013884b001e 0x642a389071166 0x5431e8017014e 0x22bc00385c70016) (w 0x44368800d0d6a 0x233c0788830801f 0x2ca404b80fe802b 0x209408d8ecd0162)) (q (w 0x171c46988ad0672 0x4436886b5115e 0x5431e800f00f6 0x5e006800b000e) (w 0x115c47381850c25 0xbcc766814b1652 0x3c441188350236 0x5431e80b7002e))) (q (q (w 0x22bc00385c70016 0x1ad400780b300f6 0x5600886d1001a 0x1b84066812f101d) (w 0x7842dc83d119ca 0x21443a3811b1252 0x2c46788b900e6 0x1c00a8a310b8e)) (q (w 0x44007807b001a 0x5e421280ae802f 0x22b419c811b1d9a 0x54518800b11a6) (w 0x3c03d86d1001a 0x52a00ec0170022 0x1ec08d8ecd102a 0x1984056840c803f)))))) (q (q (q (q (q (w 0x31fc4cf88bb054e 0x385c1de87470caa 0x18f400e801f009a 0x1ec00a8a31002e) (w 0x2c0068011001e 0x2ea006c0070b8e 0x171c03880550152 0x2c00d8008801f)) (q (w 0x3164010880e8023 0x5605480c3013a 0x31642a380211011 0x640548011013a) (w 0x2c001800f0026 0x4e00680c3000e 0x2740848ce51015 0x2a400880df0006))) (q (q (w 0x171c005804500e2 0xe0038013001a 0x16e45448ac301b5 0x211410b8315029a) (w 0x41408a80fd1c2a 0x162c22f83050212 0x3c0098011104a 0x2c00680030a4a)) (q (w 0x10dc5894017800e 0x33ec29880db11a2 0x6bc594806d029a 0x162c00b814b0292) (w 0x24008863d104a 0x189c66a807b017a 0x3c368801308be 0x2c003800d0a4a)))) (q (q (q (w 0x2600180051606 0x29bc11f87d502d9 0x43c08c80fd042e 0x28c466a83050212) (w 0x18f405388d300f6 0x4c0028b03119e 0xc292800f0012 0x160058007001a)) (q (w 0x140a588150291 0x4c03d88cf0c7a 0x1c0068525001e 0x1600480030016) (w 0x52c0a4816301fd 0x5408e8c590172 0x3c00480050152 0x4c03d80030a4a))) (q (q (w 0x1c005800d0186 0x162a380068007 0x3340978ce5102d 0x25c442c85b907a2) (w 0x62c08d86e105e2 0x20e43a385c71182 0x2464002890b01e2 0x1c00588d70a7a)) (q (w 0xae412040098006 0x2745578817042e 0x1ec00480c30152 0xc46b80051216) (w 0x3bc2001c00b000e 0x16001800b01e6 0x40c68a9d01f1 0x25b2002c0050006))))) (q (w 0x275400186ed0016 0x44688005119a 0xa002c00b0006 0x3e2002c0050a92) (w 0xc00280011d4a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h20 h28 h42 h52 h56 h63 h64 h106 h108 h114 h127 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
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
  have u76 := (R u12 Z565 12)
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
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2743024 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3902,(R u1 Z3 1),(R u1 Z3 1)⟩,Z883,Z1647,Z2613⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4003,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,Z1129,(R u37 Z1876 37),(R u57 Z2920 57)⟩,⟨⟨Z502,Z4105,Z502,Z502⟩,Z1339,Z2055,(R u121 Z3138 121)⟩,⟨Z723,Z1527,(R u106 Z2361 106),Z3505⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3944,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u20 Z946 20),(R u101 (R u65 Z1703 65) 101),Z2681⟩,⟨⟨(R Z326 u5 5),(R Z4042 u114 114),(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1170 85),(R u37 Z1910 37),(R u121 Z2936 121)⟩,⟨⟨Z529,Z4135,Z529,Z529⟩,Z1388,(R u108 (R u106 Z2156 106) 108),Z3207⟩,⟨Z769,Z1547,Z2387,Z3611⟩⟩,⟨⟨⟨Z88,Z3964,Z88,Z88⟩,(R (R (R (R u20 Z1014 20) u28 28) u52 52) u148 148),Z1775,(R u56 Z2766 56)⟩,⟨⟨Z387,Z4062,Z387,Z387⟩,(R (R Z1230 u84 84) u120 120),(R u37 Z1960 37),(R u121 Z2973 121)⟩,⟨⟨(R u12 Z567 12),Z4159,(R u12 Z567 12),(R u12 Z567 12)⟩,(R u21 Z1452 21),(R u108 (R u106 Z2252 106) 108),(R u127 Z3294 127)⟩,⟨(R u12 Z788 12),Z1580,(R u127 Z2427 127),Z3666⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3985,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1078 21),Z1819,(R u127 Z2850 127)⟩,⟨⟨(R u65 Z443 65),Z4084,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1288,Z2011,(R u127 (R u121 Z3036 121) 127)⟩,⟨Z683,Z1504,(R u101 Z2317 101),Z3327⟩,⟨Z813,Z1600,(R u108 Z2474 108),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3906,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u20 Z898 20),Z1654,(R (R Z2619 u52 52) u179 179)⟩,⟨⟨Z284,Z4008,Z284,Z284⟩,(R u21 Z1140 21),(R u101 Z1890 101),(R u57 Z2924 57)⟩,⟨⟨Z512,Z4109,Z512,Z512⟩,Z1358,Z2064,Z3167⟩,⟨(R Z746 u143 143),Z1533,(R u106 Z2367 106),Z3522⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3948,(R u1 Z44 1),(R u1 Z44 1)⟩,Z979,Z1728,Z2700⟩,⟨⟨Z334,Z4047,Z334,Z334⟩,(R u20 Z1187 20),(R u101 Z1933 101),(R u121 Z2940 121)⟩,⟨⟨Z550,(R Z4141 u114 114),Z550,Z550⟩,Z1392,Z2188,(R u127 Z3239 127)⟩,⟨Z774,Z1553,Z2400,Z3633⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3968,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 (R Z1059 u5 5) 21),Z1788,Z2771⟩,⟨⟨Z401,Z4067,Z401,Z401⟩,(R u57 Z1239 57),(R u37 Z1972 37),(R u121 Z2979 121)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u21 Z1462 21),(R u108 (R u106 Z2261 106) 108),Z3302⟩,⟨Z792,Z1585,Z2437,Z3690⟩⟩,⟨⟨⟨(R u20 (R u12 Z149 12) 20),Z3989,(R u20 (R u12 Z149 12) 20),(R u20 (R u12 Z149 12) 20)⟩,(R u21 Z1085 21),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u56 Z2863 56)⟩,⟨⟨(R u65 Z450 65),(R Z4088 u114 114),(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1310 u28 28) u154 154),(R u56 Z2023 56),(R u121 Z3040 121)⟩,⟨(R Z695 u142 142),Z1512,Z2329,Z3415⟩,⟨Z823,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2485,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3911,(R u65 Z25 65),(R u65 Z25 65)⟩,Z926,Z1658,Z2632⟩,⟨⟨Z288,Z4014,Z288,Z288⟩,(R u85 Z1156 85),(R u101 Z1895 101),(R u57 Z2928 57)⟩,⟨⟨(R u12 Z517 12),(R Z4125 u114 114),(R u12 Z517 12),(R u12 Z517 12)⟩,(R (R Z1365 u28 28) u155 155),(R u121 (R u106 Z2096 106) 121),(R (R Z3180 u64 64) u190 190)⟩,⟨Z761,Z1539,(R u106 Z2372 106),Z3557⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3953 u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z983 u84 84),(R u106 Z1753 106),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z346,Z4052,Z346,Z346⟩,(R u20 Z1193 20),(R u101 Z1937 101),(R u121 Z2944 121)⟩,⟨⟨Z556,(R Z4146 u114 114),Z556,Z556⟩,Z1427,(R (R Z2194 u44 44) u171 171),(R u127 Z3258 127)⟩,⟨(R u12 Z778 12),Z1559,Z2412,Z3642⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3973 u114 114),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1064 85),Z1801,(R (R Z2802 u114 114) u120 120)⟩,⟨⟨Z405,Z4072,Z405,Z405⟩,(R u57 Z1251 57),(R u101 Z1988 101),(R u57 Z3002 57)⟩,⟨Z645,(R u85 Z1481 85),Z2276,(R Z3316 u120 120)⟩,⟨(R u12 Z796 12),(R u127 Z1589 127),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3746⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3993,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u85 Z1106 85),(R u108 Z1846 108),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R u12 Z462 12),Z4092,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1315,(R u56 Z2030 56),(R u108 Z3097 108)⟩,⟨Z706,Z1516,Z2343,Z3445⟩,⟨(R u21 (R u1 Z836 1) 21),Z1634,(R Z2537 u114 114),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3916,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u20 Z941 20),(R u37 (R u1 Z1677 1) 37),Z2643⟩,⟨⟨(R Z296 u69 69),Z4037,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1166 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z2932 121)⟩,⟨⟨(R u12 Z521 12),Z4130,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1375,(R u108 (R u106 Z2145 106) 108),Z3198⟩,⟨Z765,Z1543,Z2379,Z3604⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3958,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u20 Z995 20),Z1770,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z378 u136 136),(R Z4057 u114 114),(R Z378 u136 136),(R Z378 u136 136)⟩,(R u56 (R u20 Z1201 20) 56),(R u101 Z1941 101),(R u57 Z2950 57)⟩,⟨⟨(R Z560 u76 76),Z4152,(R Z560 u76 76),(R Z560 u76 76)⟩,(R (R Z1445 u76 76) u84 84),(R u108 Z2205 108),(R u127 Z3262 127)⟩,⟨(R u12 Z783 12),(R Z1576 u63 63),(R u127 Z2418 127),Z3651⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3978,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1073 85),Z1814,(R u56 Z2813 56)⟩,⟨⟨(R u1 Z415 1),Z4077,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u121 Z1271 121),(R u101 Z1998 101),(R u57 Z3015 57)⟩,⟨(R Z666 u69 69),Z1496,(R u37 Z2285 37),Z3321⟩,⟨Z806,Z1596,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3755⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3999,(R u20 Z160 20),(R u20 Z160 20)⟩,(R u85 Z1110 85),(R u108 Z1859 108),(R u57 Z2915 57)⟩,⟨⟨(R Z484 u42 42),Z4098,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1335,Z2044,(R u57 Z3111 57)⟩,⟨Z719,Z1520,(R Z2351 u42 42),Z3491⟩,⟨(R u85 (R u65 Z862 65) 85),Z1641,(R (R Z2563 u52 52) u178 178),Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3903,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u20 Z894 20),Z1650,(R (R Z2615 u52 52) u179 179)⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4004,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,(R u21 Z1130 21),(R u37 Z1885 37),(R u57 Z2921 57)⟩,⟨⟨(R u106 Z503 106),(R Z4106 u114 114),(R u106 Z503 106),(R u106 Z503 106)⟩,Z1340,(R Z2058 u120 120),(R u127 (R u121 Z3143 121) 127)⟩,⟨Z724,Z1529,(R u106 Z2362 106),Z3517⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3945,(R u1 Z39 1),(R u1 Z39 1)⟩,Z954,(R u101 (R u65 Z1704 65) 101),(R (R (R Z2695 u84 84) u114 114) u120 120)⟩,⟨⟨Z331,Z4043,Z331,Z331⟩,(R u85 Z1171 85),(R u37 Z1911 37),(R u121 Z2937 121)⟩,⟨⟨Z531,Z4136,Z531,Z531⟩,Z1389,(R u106 Z2168 106),Z3208⟩,⟨Z771,Z1548,Z2389,Z3612⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3965,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R (R (R u20 Z1015 20) u28 28) u52 52) u148 148),Z1782,(R u56 Z2767 56)⟩,⟨⟨Z392,Z4063,Z392,Z392⟩,(R (R Z1233 u84 84) u120 120),(R u37 Z1961 37),(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨(R u12 Z570 12),Z4165,(R u12 Z570 12),(R u12 Z570 12)⟩,(R u21 Z1456 21),(R u108 Z2254 108),(R u127 Z3296 127)⟩,⟨(R u12 Z789 12),Z1582,(R u127 Z2428 127),Z3668⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3986,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1080 21),Z1822,(R u127 Z2852 127)⟩,⟨⟨(R u65 Z446 65),Z4085,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1296,Z2016,(R u127 (R u121 Z3037 121) 127)⟩,⟨Z684,Z1507,(R u101 Z2320 101),Z3328⟩,⟨Z817,Z1606,Z2475,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3908,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u20 Z899 20),Z1655,Z2627⟩,⟨⟨Z285,Z4011,Z285,Z285⟩,(R u21 Z1142 21),(R u101 Z1891 101),(R u57 Z2925 57)⟩,⟨⟨(R u12 Z513 12),Z4111,(R u12 Z513 12),(R u12 Z513 12)⟩,(R (R Z1362 u28 28) u155 155),(R u57 Z2076 57),Z3168⟩,⟨Z753,Z1536,(R u106 Z2368 106),Z3524⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3949,(R u1 Z45 1),(R u1 Z45 1)⟩,Z980,(R Z1734 u42 42),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z335,Z4048,Z335,Z335⟩,(R u56 (R u20 Z1189 20) 56),(R u101 Z1934 101),(R u121 Z2941 121)⟩,⟨⟨Z551,(R Z4142 u114 114),Z551,Z551⟩,Z1393,(R (R Z2191 u44 44) u171 171),(R u127 Z3241 127)⟩,⟨Z775,Z1554,(R Z2406 u63 63),Z3635⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3969,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1060 85),Z1791,Z2778⟩,⟨⟨Z402,Z4069,Z402,Z402⟩,(R u57 Z1242 57),(R u101 Z1985 101),(R u121 (R u106 Z2982 106) 121)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R Z1470 u157 157),(R u108 (R u106 Z2263 106) 108),Z3303⟩,⟨Z793,(R u127 Z1586 127),Z2439,Z3694⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3990,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u85 Z1103 85),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u56 Z2869 56)⟩,⟨⟨Z455,Z4089,Z455,Z455⟩,(R (R Z1311 u28 28) u154 154),(R u56 Z2025 56),(R u121 Z3041 121)⟩,⟨Z702,Z1513,Z2332,Z3417⟩,⟨(R Z826 u76 76),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2488,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3912,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z932 u84 84) u114 114),Z1659,Z2639⟩,⟨⟨Z290,Z4034,Z290,Z290⟩,(R u85 Z1157 85),(R u101 Z1896 101),(R (R u57 Z2929 57) u185 185)⟩,⟨⟨(R u12 Z518 12),Z4126,(R u12 Z518 12),(R u12 Z518 12)⟩,(R (R Z1366 u28 28) u155 155),(R u121 (R u106 Z2100 106) 121),(R (R Z3181 u64 64) u190 190)⟩,⟨Z762,Z1540,(R u106 Z2373 106),Z3560⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3954,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z985 u84 84),(R u106 Z1756 106),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z349 u69 69),Z4053,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u56 (R u20 Z1195 20) 56),(R u101 Z1938 101),(R u121 Z2945 121)⟩,⟨⟨Z557,Z4148,Z557,Z557⟩,Z1433,(R (R Z2195 u44 44) u171 171),(R u127 Z3259 127)⟩,⟨Z780,Z1561,(R u127 Z2414 127),Z3644⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3974,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1066 85),Z1808,(R Z2803 u120 120)⟩,⟨⟨Z406,Z4073,Z406,Z406⟩,Z1256,(R u101 Z1995 101),(R u57 Z3003 57)⟩,⟨Z647,(R u85 Z1482 85),(R u37 Z2278 37),Z3317⟩,⟨Z797,Z1591,(R (R Z2457 u44 44) u176 176),Z3747⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3994,(R u20 Z157 20),(R u20 Z157 20)⟩,(R u85 Z1107 85),(R u108 Z1852 108),(R (R u56 (R Z2882 u52 52) 56) u184 184)⟩,⟨⟨(R u12 Z470 12),Z4093,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1319,(R u56 Z2031 56),(R u108 Z3098 108)⟩,⟨Z707,Z1517,Z2344,Z3469⟩,⟨(R u21 (R u1 Z842 1) 21),Z1635,Z2551,Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3940,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u20 Z943 20),(R u37 (R u1 Z1678 1) 37),Z2644⟩,⟨⟨(R Z298 u69 69),Z4038,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1167 85),Z1905,(R u121 Z2933 121)⟩,⟨⟨(R u12 Z522 12),Z4131,(R u12 Z522 12),(R u12 Z522 12)⟩,Z1378,(R u108 (R u106 Z2147 106) 108),Z3200⟩,⟨Z766,Z1544,Z2382,Z3608⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3959,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u20 Z1001 20),Z1771,Z2753⟩,⟨⟨(R Z379 u136 136),Z4058,(R Z379 u136 136),(R Z379 u136 136)⟩,(R u56 Z1202 56),Z1957,(R u57 Z2951 57)⟩,⟨⟨(R Z561 u76 76),Z4156,(R Z561 u76 76),(R Z561 u76 76)⟩,(R (R Z1446 u76 76) u84 84),Z2222,(R u127 Z3263 127)⟩,⟨(R u12 Z784 12),(R Z1577 u63 63),(R u127 Z2420 127),Z3661⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3979,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 (R Z1075 u69 69) 85),Z1815,(R u56 Z2816 56)⟩,⟨⟨(R u65 Z434 65),Z4079,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1274 121),(R u101 Z1999 101),(R u127 (R u121 Z3026 121) 127)⟩,⟨(R Z669 u69 69),Z1500,(R u101 Z2304 101),Z3322⟩,⟨Z807,(R u127 Z1597 127),(R u108 Z2462 108),Z3756⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4000,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,(R u85 Z1111 85),Z1867,(R u57 Z2917 57)⟩,⟨⟨Z491,Z4099,Z491,Z491⟩,Z1336,Z2046,(R u57 Z3112 57)⟩,⟨Z720,Z1521,(R Z2354 u42 42),Z3496⟩,⟨(R u85 (R u65 Z868 65) 85),Z1642,(R (R Z2565 u52 52) u178 178),Z3898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3904,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u20 Z896 20),Z1652,(R (R Z2616 u52 52) u179 179)⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4006,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,(R u21 Z1131 21),(R u37 (R Z1888 u5 5) 37),(R u57 Z2922 57)⟩,⟨⟨(R u106 Z504 106),Z4107,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1341,(R Z2062 u120 120),(R u127 (R u121 Z3144 121) 127)⟩,⟨Z734,Z1530,Z2365,Z3519⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3946,(R u1 Z41 1),(R u1 Z41 1)⟩,Z956,Z1712,(R (R (R Z2696 u84 84) u114 114) u120 120)⟩,⟨⟨Z332,Z4044,Z332,Z332⟩,Z1180,(R u37 Z1913 37),(R u121 Z2938 121)⟩,⟨⟨Z532,Z4138,Z532,Z532⟩,Z1390,Z2170,Z3209⟩,⟨Z772,Z1550,Z2391,Z3613⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3966,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1046 21),Z1783,(R u56 Z2768 56)⟩,⟨⟨Z395,Z4065,Z395,Z395⟩,(R (R Z1234 u84 84) u120 120),(R u37 Z1969 37),(R u121 Z2976 121)⟩,⟨(R u12 Z576 12),(R u21 Z1458 21),(R u108 Z2255 108),(R u127 Z3297 127)⟩,⟨(R u12 Z790 12),(R u127 Z1583 127),Z2430,Z3670⟩⟩,⟨⟨⟨Z139,Z3987,Z139,Z139⟩,(R u21 Z1081 21),Z1825,(R Z2855 u120 120)⟩,⟨⟨(R u65 Z447 65),Z4086,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1305,(R u56 Z2017 56),(R u127 (R u121 Z3038 121) 127)⟩,⟨Z687,Z1510,(R u101 Z2322 101),Z3384⟩,⟨Z818,Z1608,Z2476,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3909,(R u65 Z22 65),(R u65 Z22 65)⟩,Z903,Z1656,Z2629⟩,⟨⟨Z286,Z4012,Z286,Z286⟩,(R u21 Z1144 21),(R u101 Z1892 101),(R u57 Z2926 57)⟩,⟨⟨(R u12 Z515 12),Z4112,(R u12 Z515 12),(R u12 Z515 12)⟩,(R (R Z1363 u28 28) u155 155),(R u57 Z2080 57),Z3178⟩,⟨Z754,Z1537,Z2370,Z3525⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3951,(R u65 Z62 65),(R u65 Z62 65)⟩,Z981,(R Z1737 u42 42),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z336,Z4050,Z336,Z336⟩,(R u56 Z1191 56),(R u101 Z1935 101),(R u121 Z2942 121)⟩,⟨⟨Z554,(R Z4143 u114 114),Z554,Z554⟩,Z1421,(R (R Z2192 u44 44) u171 171),(R u127 Z3242 127)⟩,⟨Z776,Z1556,(R Z2408 u63 63),Z3639⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3971,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1061 85),Z1797,Z2799⟩,⟨⟨Z403,Z4070,Z403,Z403⟩,(R u57 Z1245 57),(R u101 Z1986 101),Z2999⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u85 Z1475 85),(R u108 Z2266 108),Z3306⟩,⟨(R u12 Z794 12),Z1587,Z2444,Z3742⟩⟩,⟨⟨⟨(R u20 Z151 20),Z3991,(R u20 Z151 20),(R u20 Z151 20)⟩,(R u85 Z1104 85),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u56 Z2875 56)⟩,⟨⟨Z459,Z4090,Z459,Z459⟩,(R (R Z1312 u28 28) u154 154),Z2026,Z3052⟩,⟨Z703,Z1514,Z2333,Z3420⟩,⟨(R Z829 u76 76),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2490 57),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3913,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z933 u84 84) u114 114),(R u37 (R u1 Z1666 1) 37),Z2641⟩,⟨⟨Z291,Z4035,Z291,Z291⟩,(R u85 Z1158 85),(R u101 Z1898 101),(R u121 Z2930 121)⟩,⟨⟨(R u12 Z519 12),Z4127,(R u12 Z519 12),(R u12 Z519 12)⟩,Z1372,(R u121 Z2106 121),(R (R Z3182 u64 64) u190 190)⟩,⟨Z763,Z1541,(R u106 Z2374 106),Z3598⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3955,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u20 Z990 20),(R Z1761 u114 114),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z352 u69 69),Z4055,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u56 Z1197 56),(R u101 Z1939 101),(R u57 Z2947 57)⟩,⟨⟨Z558,Z4149,Z558,Z558⟩,(R (R Z1441 u76 76) u84 84),(R u108 Z2201 108),(R u127 Z3260 127)⟩,⟨Z781,Z1565,(R u127 Z2416 127),Z3645⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3975,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1068 85),Z1811,Z2806⟩,⟨⟨(R u1 Z408 1),Z4074,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1265 121),(R u101 Z1996 101),(R u57 Z3013 57)⟩,⟨Z648,(R u85 Z1490 85),(R u37 Z2281 37),Z3318⟩,⟨Z801,(R u127 Z1592 127),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3749⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z3997,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,(R u85 Z1108 85),(R u108 Z1855 108),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R u12 Z471 12),Z4094,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1325,Z2033,Z3100⟩,⟨Z714,Z1518,Z2345,Z3470⟩,⟨(R u21 (R u1 Z847 1) 21),Z1637,Z2560,Z3868⟩⟩⟩,⟨⟨⟨⟨Z35,Z3941,Z35,Z35⟩,(R u20 Z944 20),(R u101 (R u65 Z1692 65) 101),Z2645⟩,⟨⟨Z300,Z4040,Z300,Z300⟩,(R u85 Z1168 85),(R u37 Z1906 37),(R u121 Z2934 121)⟩,⟨⟨Z524,(R Z4133 u114 114),Z524,Z524⟩,Z1381,(R u108 (R u106 Z2154 106) 108),Z3205⟩,⟨Z767,Z1545,Z2383,Z3609⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3961,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R (R u20 Z1011 20) u28 28) u52 52) u148 148),Z1773,(R u56 Z2764 56)⟩,⟨⟨Z381,Z4059,Z381,Z381⟩,Z1216,Z1958,(R u57 Z2953 57)⟩,⟨⟨(R Z562 u76 76),Z4157,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1447,(R u108 (R u106 Z2250 106) 108),(R u127 Z3291 127)⟩,⟨Z786,(R Z1578 u63 63),(R u127 Z2424 127),Z3663⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3983,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1076,Z1817,(R Z2832 u63 63)⟩,⟨⟨(R u65 Z437 65),Z4080,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1277 121),(R u101 Z2000 101),(R u121 Z3027 121)⟩,⟨(R Z670 u69 69),Z1501,(R u101 Z2310 101),Z3323⟩,⟨Z811,(R u127 Z1598 127),(R u108 Z2472 108),Z3769⟩⟩,⟨⟨⟨Z174,(R Z4001 u114 114),Z174,Z174⟩,(R u85 Z1112 85),(R u37 Z1873 37),(R u57 Z2918 57)⟩,⟨⟨(R u106 Z492 106),Z4100,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1337,Z2050,(R u127 (R u121 Z3132 121) 127)⟩,⟨Z721,Z1524,(R u106 Z2356 106),Z3500⟩,⟨(R u85 (R u65 Z873 65) 85),Z1644,(R (R Z2567 u52 52) u178 178),Z3899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3905,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u20 Z897 20),Z1653,(R (R Z2618 u52 52) u179 179)⟩,⟨⟨Z247,Z4007,Z247,Z247⟩,(R u21 Z1133 21),(R u101 Z1889 101),(R u57 Z2923 57)⟩,⟨⟨(R u106 Z505 106),Z4108,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1353,(R Z2063 u120 120),Z3158⟩,⟨Z743,Z1532,(R u106 Z2366 106),Z3521⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3947,(R u1 Z43 1),(R u1 Z43 1)⟩,Z962,Z1724,(R (R (R Z2699 u84 84) u114 114) u120 120)⟩,⟨⟨Z333,Z4045,Z333,Z333⟩,Z1182,(R u101 Z1932 101),(R u121 Z2939 121)⟩,⟨⟨Z538,Z4139,Z538,Z538⟩,Z1391,Z2181,Z3210⟩,⟨Z773,Z1551,Z2395,Z3632⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3967,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1050 21),Z1785,Z2770⟩,⟨⟨Z400,Z4066,Z400,Z400⟩,Z1235,(R u37 Z1970 37),(R u121 (R u106 Z2978 106) 121)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u21 Z1461 21),(R u108 (R u106 Z2260 106) 108),(R u127 Z3300 127)⟩,⟨Z791,Z1584,Z2435,Z3689⟩⟩,⟨⟨⟨Z141,Z3988,Z141,Z141⟩,(R u21 Z1083 21),Z1831,(R u56 Z2862 56)⟩,⟨⟨(R u65 Z449 65),(R Z4087 u114 114),(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1309 u28 28) u154 154),(R u56 Z2019 56),(R u121 Z3039 121)⟩,⟨Z690,Z1511,Z2325,Z3413⟩,⟨Z819,Z1609,(R u108 Z2478 108),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3910 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,Z908,Z1657,Z2630⟩,⟨⟨Z287,Z4013,Z287,Z287⟩,(R Z1154 u151 151),(R u101 Z1894 101),(R u57 Z2927 57)⟩,⟨⟨(R u12 Z516 12),Z4124,(R u12 Z516 12),(R u12 Z516 12)⟩,(R (R Z1364 u28 28) u155 155),(R u121 (R u106 Z2093 106) 121),(R (R Z3179 u64 64) u190 190)⟩,⟨Z757,Z1538,Z2371,Z3555⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3952,(R u65 Z63 65),(R u65 Z63 65)⟩,Z982,(R u106 Z1749 106),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z343,Z4051,Z343,Z343⟩,(R u56 Z1192 56),(R u101 Z1936 101),(R u121 Z2943 121)⟩,⟨⟨Z555,(R Z4145 u114 114),Z555,Z555⟩,Z1424,(R (R Z2193 u44 44) u171 171),(R u127 Z3245 127)⟩,⟨Z777,Z1558,(R u127 Z2411 127),Z3641⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3972,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1062 85),Z1799,(R (R Z2801 u114 114) u120 120)⟩,⟨⟨Z404,(R Z4071 u114 114),Z404,Z404⟩,(R u57 Z1248 57),(R u101 Z1987 101),(R u57 Z3001 57)⟩,⟨(R Z644 u5 5),(R u85 Z1478 85),(R u108 (R Z2274 u76 76) 108),Z3309⟩,⟨(R u12 Z795 12),(R u127 Z1588 127),Z2450,Z3745⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z3992,(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,(R u85 Z1105 85),(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R u12 Z460 12),Z4091,(R u12 Z460 12),(R u12 Z460 12)⟩,(R (R Z1314 u28 28) u154 154),(R u56 Z2028 56),(R u108 Z3095 108)⟩,⟨Z705,Z1515,Z2339,Z3427⟩,⟨Z830,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2511,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3915,(R u65 Z31 65),(R u65 Z31 65)⟩,Z936,(R u37 (R u1 Z1672 1) 37),Z2642⟩,⟨⟨Z293,Z4036,Z293,Z293⟩,(R u85 Z1159 85),(R u101 Z1901 101),(R u121 Z2931 121)⟩,⟨⟨(R u12 Z520 12),Z4128,(R u12 Z520 12),(R u12 Z520 12)⟩,Z1373,(R u108 (R u106 Z2144 106) 108),(R (R Z3184 u64 64) u190 190)⟩,⟨Z764,Z1542,Z2375,Z3602⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3956,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u20 Z992 20),Z1765,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z353,Z4056,Z353,Z353⟩,(R u56 (R u20 Z1200 20) 56),(R u101 Z1940 101),(R u57 Z2948 57)⟩,⟨⟨(R Z559 u76 76),Z4151,(R Z559 u76 76),(R Z559 u76 76)⟩,(R (R Z1444 u76 76) u84 84),(R u108 Z2203 108),(R u127 Z3261 127)⟩,⟨(R u12 Z782 12),Z1570,Z2417,Z3649⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3976,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1069 85),Z1813,(R u56 Z2812 56)⟩,⟨⟨(R u1 Z414 1),Z4076,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u121 Z1268 121),(R u101 Z1997 101),(R u57 Z3014 57)⟩,⟨Z650,(R u85 Z1493 85),(R u37 Z2284 37),Z3319⟩,⟨Z805,(R u127 Z1595 127),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3752⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3998,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u85 Z1109 85),(R u108 Z1858 108),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R u12 Z473 12),Z4097,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1326,Z2042,Z3105⟩,⟨Z718,Z1519,Z2349,Z3471⟩,⟨(R u21 (R u1 Z849 1) 21),Z1638,(R (R Z2562 u52 52) u178 178),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3942,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u20 Z945 20),(R u101 (R u65 Z1698 65) 101),Z2646⟩,⟨⟨(R Z322 u5 5),Z4041,(R Z322 u5 5),(R Z322 u5 5)⟩,(R u85 Z1169 85),(R u37 Z1907 37),(R u121 Z2935 121)⟩,⟨⟨Z528,Z4134,Z528,Z528⟩,Z1384,(R u108 (R u106 Z2155 106) 108),Z3206⟩,⟨Z768,Z1546,Z2386,Z3610⟩⟩,⟨⟨⟨Z87,Z3962,Z87,Z87⟩,(R (R (R (R u20 Z1013 20) u28 28) u52 52) u148 148),Z1774,(R u56 Z2765 56)⟩,⟨⟨Z382,Z4060,Z382,Z382⟩,Z1222,(R u37 Z1959 37),(R u57 Z2955 57)⟩,⟨⟨(R u12 Z566 12),Z4158,(R u12 Z566 12),(R u12 Z566 12)⟩,(R u21 Z1449 21),(R u108 (R u106 Z2251 106) 108),(R u127 Z3293 127)⟩,⟨Z787,(R Z1579 u63 63),(R u127 Z2425 127),Z3665⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3984,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1077 21),Z1818,(R u127 Z2849 127)⟩,⟨⟨(R u65 Z440 65),Z4083,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1282,Z2009,(R u121 Z3029 121)⟩,⟨Z671,Z1503,(R u101 Z2311 101),Z3325⟩,⟨Z812,(R u127 Z1599 127),(R u108 Z2473 108),Z3773⟩⟩,⟨⟨⟨Z180,(R Z4002 u114 114),Z180,Z180⟩,Z1128,(R u37 Z1875 37),(R u57 Z2919 57)⟩,⟨⟨(R u106 Z495 106),Z4104,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1338,Z2052,(R u121 Z3137 121)⟩,⟨Z722,Z1525,Z2359,Z3501⟩,⟨(R u85 (R u65 Z875 65) 85),Z1645,Z2594,Z3901⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
