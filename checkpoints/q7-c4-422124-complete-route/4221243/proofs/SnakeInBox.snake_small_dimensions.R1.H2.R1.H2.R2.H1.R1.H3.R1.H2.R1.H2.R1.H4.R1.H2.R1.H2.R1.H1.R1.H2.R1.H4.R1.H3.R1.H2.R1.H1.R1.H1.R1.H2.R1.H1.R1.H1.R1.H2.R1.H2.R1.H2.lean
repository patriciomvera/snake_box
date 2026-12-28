import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2566788 : Store4 := (node (node (node (node (node (lf 286727) (lf 89464347790445215167578120) (lf 12544308438262711091220) (lf 3359055)) (node (lf 7379382255801213173892) (lf 1466419) (lf 1044961022799544484) (lf 109960827043856)) (node (lf 47830836371463) (lf 1564735) (lf 7449944145) (lf 1335363)) (node (lf 8191210140077751713934) (lf 119310502125705) (lf 3187075) (lf 1925187))) (node (node (lf 2483200005) (lf 1433773) (lf 15101272265) (lf 3440993)) (node (lf 114910844559501) (lf 103366241173652) (lf 9076870067985174806694) (lf 13087473688)) (node (lf 18143619751945) (lf 1144019321196232862) (lf 2023651) (lf 17046683683)) (node (lf 88521357598865) (lf 1925339) (lf 3522841) (lf 15435874390))) (node (node (lf 2617434119) (lf 12685025453) (lf 6510321693) (lf 3309933)) (node (lf 14161207443) (lf 9076653868811560468630) (lf 15638241481) (lf 13087506460)) (node (lf 10404369013426366930962) (lf 55530505183301) (lf 17114783927) (lf 12080144436)) (node (lf 1351717) (lf 7449731143) (lf 3260715) (lf 15435915366))) (node (node (lf 40134926082057) (lf 16040468655) (lf 15101272225) (lf 3219847)) (node (lf 86321931657363) (lf 16845856923) (lf 13429720636300764741676) (lf 109961766567966)) (node (lf 8117288054694580748428) (lf 56630687948871) (lf 16980484285) (lf 125356540198966)) (node (lf 56628540153895) (lf 6510223433) (lf 3522881) (lf 56628540153895)))) (node (node (node (lf 1204357) (lf 128104984289445) (lf 1540279456911376406) (lf 3490133)) (node (lf 95118293082253) (lf 12550840499) (lf 13208364209916567371846) (lf 9664552976)) (node (lf 84023517546404981246148614) (lf 8523341871) (lf 7047094321) (lf 1335382)) (node (lf 2214846489) (lf 8560262138234951729288) (lf 3293443) (lf 17046683715))) (node (node (lf 10000343173) (lf 1433763) (lf 123159866572952) (lf 3539297)) (node (lf 7674638247921714299016) (lf 1499191) (lf 57731273498665) (lf 125354526933016)) (node (lf 119307817394327) (lf 401441) (lf 2056371) (lf 11274838056)) (node (lf 123705863905425) (lf 7315497029) (lf 3326235) (lf 17046683734))) (node (node (lf 11208302727) (lf 15906218149) (lf 139103053652125) (lf 3408241)) (node (lf 1677893651) (lf 450585) (lf 1049465172316979368) (lf 125354795368476)) (node (lf 102814874558611) (lf 6778560517) (lf 16510681304) (lf 123157382692916)) (node (lf 99517413531813) (lf 14027448519) (lf 3375413) (lf 2064491))) (node (node (lf 92919001325703) (lf 12819226767) (lf 15504023779) (lf 3408255)) (node (lf 99516339658901) (lf 4094074925) (lf 1067481769849749676) (lf 126454441230366)) (node (lf 1302559) (lf 127007486189767) (lf 1720444884832075838) (lf 16912924726)) (node (lf 100617059377319) (lf 114912858284177) (lf 3211591) (lf 100617059377319)))) (node (node (node (lf 1335431) (lf 1044928033423917192) (lf 5973401673) (lf 3424599)) (node (lf 918828892453707908) (lf 1482805) (lf 13208364209366475784230) (lf 85772107743256)) (node (lf 100615985504407) (lf 69823216672815) (lf 1657385142991847472) (lf 15302156388)) (node (lf 2214830105) (lf 1695949) (lf 3449251) (lf 125357748158536))) (node (node (lf 11074183301) (lf 1925307) (lf 14967070931) (lf 3506533)) (node (lf 1204243) (lf 105015642841255) (lf 7047258185) (lf 16912678936)) (node (lf 7969714099905612644488) (lf 581699) (lf 1126035161941164210) (lf 123156577386536)) (node (lf 303139) (lf 15906480325) (lf 3522847) (lf 15772418144))) (node (node (lf 13355901063) (lf 4228243495) (lf 1843297) (lf 3506545)) (node (lf 1946361877) (lf 3557105689) (lf 1007723) (lf 16912711708)) (node (lf 1286173) (lf 125907840311429) (lf 17114833147) (lf 15772057652)) (node (lf 125906229469349) (lf 13893165199) (lf 3522869) (lf 17047715966))) (node (node (lf 92918464454789) (lf 401455) (lf 107598678076773038304280612) (lf 3539327)) (node (lf 810731505810817156) (lf 139100906021045) (lf 8523735119) (lf 11274616867)) (node (lf 105014166282391) (lf 1035941177349128326) (lf 17114718399) (lf 704579)) (node (lf 127005875314855) (lf 119860928987282) (lf 3408201) (lf 127005875314855)))) (node (node (node (lf 873787397950718084) (lf 483373) (lf 48934106505241) (lf 3277149)) (node (lf 113809185431687) (lf 103915996995749) (lf 9076870068535266394278) (lf 92369177608216)) (node (lf 711652314142883974) (lf 105015642808479) (lf 1007715) (lf 1925155)) (node (lf 6509830169) (lf 1695939) (lf 3326223) (lf 16913072200))) (node (node (lf 1105927) (lf 7315267629) (lf 1810525) (lf 3424615)) (node (lf 10403094675) (lf 1107989974220161190) (lf 128108608659625) (lf 10940022812)) (node (lf 972865490711117960) (lf 1728707) (lf 2089207) (lf 15771959336)) (node (lf 1351843) (lf 1695823) (lf 3326247) (lf 15301697636))) (node (node (lf 40134925950983) (lf 91277957943850287122137102) (lf 1585320401323098144) (lf 3424627)) (node (lf 1946329093) (lf 12685107355) (lf 2056427) (lf 92369580261406)) (node (lf 51131384602653) (lf 1630279) (lf 9372081034554964132026) (lf 13087719478)) (node (lf 6641602578041397330052) (lf 53331750412361) (lf 3350935) (lf 6641602578041397330052))) (node (node (lf 92919001391241) (lf 97318524493969) (lf 128108474179749) (lf 9663963152)) (node (lf 47830433718279) (lf 139100905971869) (lf 131407143362735) (lf 12214255651)) (node (lf 8191075032088930599054) (lf 99135164195684672269221896) (lf 2089185) (lf 15301640259)) (node (lf 6715398561535624495238) (lf 1531287651155116100) (lf 3244363) (lf 6715398561535624495238))))) (node (node (node (node (lf 286739) (lf 97318121824421) (lf 188022394642502) (lf 3375445)) (node (lf 15944059559941) (lf 3691421747) (lf 1062977070777794724) (lf 9664380944)) (node (lf 47832447049751) (lf 8523341883) (lf 7449944113) (lf 13422362659)) (node (lf 1318945) (lf 119310502109321) (lf 3195139) (lf 1925315))) (node (node (lf 4630683653) (lf 1417379) (lf 123709622395033) (lf 3473761)) (node (lf 114910844690577) (lf 99517749035156) (lf 1908841) (lf 109961363914776)) (node (lf 84628054144109948558278664) (lf 516129) (lf 2023635) (lf 17046986878)) (node (lf 123705863954585) (lf 1053962173398220994) (lf 3244315) (lf 876630))) (node (node (lf 4764917767) (lf 15906250925) (lf 6241755165) (lf 3285391)) (node (lf 14161240211) (lf 450613) (lf 15638241449) (lf 109961632350236)) (node (lf 87421711769747) (lf 6778593349) (lf 16577781943) (lf 13087703092)) (node (lf 55528894308389) (lf 5302181903) (lf 3309867) (lf 15772467302))) (node (node (lf 84122371432583) (lf 12819226791) (lf 15101206689) (lf 3416479)) (node (lf 99516071190675) (lf 9224227824150620029082) (lf 139104127590605) (lf 10603905054)) (node (lf 8117414157133615939732) (lf 56630687883271) (lf 1139548160517701820) (lf 126456051843126)) (node (lf 56628540203047) (lf 53331750363153) (lf 3547567) (lf 56628540203047)))) (node (node (node (lf 1335429) (lf 128104447385737) (lf 188022327394326) (lf 3539285)) (node (lf 112710479126669) (lf 12148170899) (lf 13208364209916567371814) (lf 15771762704)) (node (lf 87421443301523) (lf 8523341855) (lf 1657385143260479568) (lf 15033172003)) (node (lf 53328528793625) (lf 8560262142083443769480) (lf 3326211) (lf 17047249022))) (node (node (lf 11074084997) (lf 1532079) (lf 8255152219) (lf 3375461)) (node (lf 7674638256168252850316) (lf 4228309015) (lf 7047274569) (lf 126454038577176)) (node (lf 119307280507017) (lf 1441185969645944864) (lf 1859795) (lf 13087604776)) (node (lf 1008894837821505688) (lf 7315628109) (lf 3522845) (lf 125359358771296))) (node (node (lf 13355786375) (lf 15906349229) (lf 1135030266232520908) (lf 3441009)) (node (lf 29139004465171) (lf 3691323417) (lf 893035) (lf 126454307012636)) (node (lf 120407060603027) (lf 97926681079912863791333380) (lf 2056315) (lf 125356405981236)) (node (lf 95119098552453) (lf 16040730831) (lf 3391797) (lf 2064619))) (node (node (lf 110511187370119) (lf 16040583343) (lf 8634112179769926238370) (lf 3441023)) (node (lf 99516071190661) (lf 4094009373) (lf 1135037413930401964) (lf 15771877406)) (node (lf 10551816850933027127318) (lf 127007083520135) (lf 210015244730430) (lf 139650191573046)) (node (lf 96218610196615) (lf 114912724066449) (lf 3293511) (lf 96218610196615)))) (node (node (node (lf 1597575) (lf 1044931881915957384) (lf 5973401625) (lf 3473751)) (node (lf 1171471) (lf 4094074901) (lf 128108608413863) (lf 86871619387416)) (node (lf 100615582834823) (lf 69823216672799) (lf 1657384043480219696) (lf 15435874339)) (node (lf 53328528777241) (lf 1679555) (lf 3514795) (lf 126457259802696))) (node (node (lf 13221666949) (lf 1053944579064430754) (lf 14967070875) (lf 3539301)) (node (lf 1543675923) (lf 100617327796375) (lf 57731139051561) (lf 139648178307096)) (node (lf 972865490711134356) (lf 811075) (lf 958565) (lf 125355600674856)) (node (lf 319523) (lf 14832738445) (lf 3211559) (lf 16913268832))) (node (node (lf 13356032135) (lf 3154436111) (lf 53332555735073) (lf 3539313)) (node (lf 1677893637) (lf 335897) (lf 1941739) (lf 139648446742556)) (node (lf 51129237069845) (lf 918844288368394372) (lf 16980599003) (lf 16912908340)) (node (lf 125905424130181) (lf 16040845519) (lf 3506487) (lf 125905424130181))) (node (node (lf 92919001325701) (lf 401453) (lf 107598678058756990325784612) (lf 83572547584016)) (node (lf 1237015) (lf 139100906021021) (lf 8523735087) (lf 11275624488)) (node (lf 87421577519247) (lf 1646665) (lf 140204578824383) (lf 1597526)) (node (lf 127004935774343) (lf 6241853461) (lf 3424585) (lf 127004935774343)))) (node (node (node (lf 1089541) (lf 385059) (lf 6510288969) (lf 3318163)) (node (lf 927837191354310790) (lf 103915996995733) (lf 8781695141208057757862) (lf 98966247473176)) (node (lf 819738705199775878) (lf 140200551833775) (lf 1007667) (lf 1925283)) (node (lf 6509830161) (lf 1794255) (lf 3178773) (lf 139651399532616))) (node (node (lf 1006706695) (lf 4094009381) (lf 6510321755) (lf 3457383)) (node (lf 14161191059) (lf 1107989974220161174) (lf 15638257865) (lf 92369446043676)) (node (lf 17044376608787) (lf 1859779) (lf 2023655) (lf 16912810024)) (node (lf 1368227) (lf 5436465223) (lf 3375401) (lf 15772450916))) (node (node (lf 40134925950981) (lf 11879702695) (lf 1585320401323032608) (lf 3506547)) (node (lf 3557007381) (lf 16845873339) (lf 1941613) (lf 98966650126366)) (node (lf 85837127663781805736230924) (lf 47834058006599) (lf 16980599005) (lf 109963377180726)) (node (lf 8412490009117514285188) (lf 5436465225) (lf 3375425) (lf 8412490009117514285188))) (node (node (lf 110511187435657) (lf 97318390276241) (lf 130307497435301) (lf 92368640737296)) (node (lf 47832447000599) (lf 139100905906333) (lf 1144045712696787118) (lf 12215148598)) (node (lf 8191210140627843104918) (lf 99135754527523827993837576) (lf 2072801) (lf 15302418532)) (node (lf 8486285992611741450374) (lf 1531274456746983444) (lf 3260747) (lf 8486285992611741450374))))) (node (node (node (node (lf 9518817198302440767492) (lf 128104447402149) (lf 1540279456911376406) (lf 3391829)) (node (lf 42333143965709) (lf 3959857203) (lf 1892455) (lf 123154966773776)) (node (lf 47832446984199) (lf 8523341879) (lf 7449747505) (lf 13423108168)) (node (lf 2214846493) (lf 7969930299079227113608) (lf 3227907) (lf 2064451))) (node (node (lf 4630814725) (lf 1532077) (lf 15101272217) (lf 3490145)) (node (lf 6493974569610265067656) (lf 846776247694688404) (lf 7047274597) (lf 10201251864)) (node (lf 84122774184073) (lf 4228259873) (lf 2023603) (lf 98967321215016)) (node (lf 88521223381137) (lf 6241787981) (lf 3277083) (lf 1925206))) (node (node (lf 4765048839) (lf 12684992677) (lf 12839366271999406604316) (lf 3309935)) (node (lf 7748434236364146507923) (lf 3691421721) (lf 128108474212521) (lf 10469687324)) (node (lf 102815008792731) (lf 4899512325) (lf 2023641) (lf 109963242962996)) (node (lf 55528894341157) (lf 7449731087) (lf 3326251) (lf 16913317990))) (node (node (lf 92918464454791) (lf 11745419407) (lf 1859683) (lf 3359103)) (node (lf 99516339626131) (lf 1548349) (lf 139104127590573) (lf 123155906297886)) (node (lf 8117414157133615939724) (lf 98530627489893313900199942) (lf 2089087) (lf 12214689846)) (node (lf 88858040197222780681601030) (lf 5436416017) (lf 3178821) (lf 88858040197222780681601030)))) (node (node (node (lf 1597573) (lf 792726454291169416) (lf 1777753) (lf 3359063)) (node (lf 95118293049477) (lf 12550856883) (lf 13208337187768711561254) (lf 16912613392)) (node (lf 100615582834835) (lf 69823216705591) (lf 1657385143260479536) (lf 15033720928)) (node (lf 53328528793617) (lf 8560262142083443753096) (lf 3350935) (lf 13422477384))) (node (node (lf 13221568645) (lf 1925295) (lf 6241869851) (lf 3391845)) (node (lf 7674638256168252850312) (lf 3691307031) (lf 7047274537) (lf 10201423896)) (node (lf 119307280490633) (lf 1597507) (lf 1859763) (lf 109962437656616)) (node (lf 1008894837821505680) (lf 14027432133) (lf 3359007) (lf 126458870415456))) (node (node (lf 11208351879) (lf 1433647) (lf 1144037465621479630) (lf 3457393)) (node (lf 1946329107) (lf 434217) (lf 909419) (lf 10469859356)) (node (lf 981886983818403986) (lf 125907840344261) (lf 8523833435) (lf 126455917625396)) (node (lf 125905692598437) (lf 14966972615) (lf 3473717) (lf 17046683755))) (node (node (lf 110512261111943) (lf 16040452239) (lf 1876069) (lf 3473791)) (node (lf 99516339626117) (lf 11658617006051033448476) (lf 1957999) (lf 16912728094)) (node (lf 10551816850933027127310) (lf 127007486173319) (lf 210015244632126) (lf 13422362691)) (node (lf 127005338443943) (lf 1008921229322191048) (lf 3342663) (lf 127005338443943)))) (node (node (node (lf 1335443) (lf 1044931881915941000) (lf 53332287348809) (lf 3490135)) (node (lf 9961593105863934074886) (lf 3557072917) (lf 127008828350631) (lf 10200834072)) (node (lf 100615985488019) (lf 105015911309471) (lf 1007733) (lf 15436374118)) (node (lf 2214830097) (lf 1794253) (lf 3547567) (lf 13422649416))) (node (node (lf 13221798021) (lf 1417261) (lf 14698569883) (lf 3359079)) (node (lf 1812111379) (lf 105015642742935) (lf 7047028777) (lf 86871887822876)) (node (lf 972861642219094152) (lf 1614019) (lf 7852564533) (lf 126455112319016)) (node (lf 417827) (lf 15906480269) (lf 3227943) (lf 139653010145376))) (node (node (lf 7305658333200028598407) (lf 7449468967) (lf 1585320401323098192) (lf 3359091)) (node (lf 3556974613) (lf 1531963) (lf 1958123) (lf 10603487262)) (node (lf 51131384569883) (lf 1026930679425286276) (lf 16980598971) (lf 139650057355316)) (node (lf 125906229502117) (lf 16040714383) (lf 3522871) (lf 125906229502117))) (node (node (lf 110511187370117) (lf 401449) (lf 107598678076773038304034852) (lf 85771570872336)) (node (lf 47830433718291) (lf 103915996946589) (lf 110621361574202983892762670) (lf 12080021539)) (node (lf 105014032031895) (lf 57729259987013) (lf 9408965512754617893054) (lf 15033172035)) (node (lf 127005875364007) (lf 5973254165) (lf 3457353) (lf 127005875364007)))) (node (node (node (lf 1409359877) (lf 483363) (lf 6510288921) (lf 3375457)) (node (lf 44531361898505) (lf 103915996881045) (lf 9076843046387410583718) (lf 100065759117336)) (node (lf 1253401) (lf 140200551833759) (lf 1666398940121808946) (lf 2064419)) (node (lf 88521357631641) (lf 1925327) (lf 3211543) (lf 15033172054))) (node (node (lf 4764803079) (lf 7315365933) (lf 6241869853) (lf 3506535)) (node (lf 10403111059) (lf 1107986125593821334) (lf 15638257833) (lf 98966515908636)) (node (lf 32437673631771) (lf 1613893) (lf 2023607) (lf 139649252048936)) (node (lf 1466531) (lf 7449747535) (lf 3195179) (lf 16913301604))) (node (node (lf 40133852274697) (lf 12819243183) (lf 1585320401054597152) (lf 3252619)) (node (lf 3556941829) (lf 12819325083) (lf 7315693645) (lf 100066161770526)) (node (lf 88521223348365) (lf 56630687899719) (lf 16980598973) (lf 12214517814)) (node (lf 8412526040113556504708) (lf 6510223439) (lf 3408193) (lf 8412526040113556504708))) (node (node (lf 110512261177481) (lf 97318457409704) (lf 1062977070778040516) (lf 98965710602256)) (node (lf 47830836371475) (lf 1135011022429913260) (lf 7449976913) (lf 548899)) (node (lf 8191210140627843104910) (lf 99135754527527676485877768) (lf 17047716064) (lf 15435874371)) (node (lf 8486322024707295297670) (lf 1531287651155116052) (lf 3293515) (lf 8486322024707295297670))))) (node (node (node (node (lf 1106053) (lf 128104984289447) (lf 188022394642454) (lf 3473749)) (node (lf 86321394720901) (lf 12282405043) (lf 57731273252903) (lf 126453501706256)) (node (lf 84022336846697872777953286) (lf 4228243487) (lf 7315529777) (lf 704547)) (node (lf 53328528793629) (lf 8560226109437932765320) (lf 3252619) (lf 2064579))) (node (node (lf 9463472261) (lf 1925293) (lf 14564270233) (lf 3514795)) (node (lf 7674566190327676371080) (lf 103366241058964) (lf 57731273498697) (lf 123155503644696)) (node (lf 119307280507029) (lf 499745) (lf 2056419) (lf 100066832859176)) (node (lf 123705863938201) (lf 6241755205) (lf 3293467) (lf 2064470))) (node (node (lf 10134560903) (lf 11611185293) (lf 139103053766813) (lf 3375473)) (node (lf 1220629) (lf 450601) (lf 15638012073) (lf 123155772080156)) (node (lf 120407194837147) (lf 6778626117) (lf 1908953) (lf 12080300084)) (node (lf 55528357404677) (lf 12322920481182758518798) (lf 3457327) (lf 139653412798566))) (node (node (lf 110510650499207) (lf 16040452263) (lf 6913040483) (lf 3383707)) (node (lf 86321931657349) (lf 4094124085) (lf 139104127393965) (lf 125354929586206)) (node (lf 8117414157133615890572) (lf 98531217785703672605851654) (lf 210015244730478) (lf 15772074038)) (node (lf 88859811084653856798556166) (lf 6510223377) (lf 3227973) (lf 88859811084653856798556166)))) (node (node (node (lf 1204359) (lf 1044931881915957412) (lf 6510288983) (lf 3408215)) (node (lf 918828891648401540) (lf 12282388627) (lf 13208364209916567142438) (lf 139647641436176)) (node (lf 87421443301511) (lf 69823216705567) (lf 1657385143260282928) (lf 15301640227)) (node (lf 6509830175) (lf 12175328519692063703106) (lf 3416479) (lf 123158724870216))) (node (node (lf 11074117765) (lf 1532067) (lf 14967087323) (lf 3457381)) (node (lf 7674638256168252833928) (lf 11437260579116744491030) (lf 57731273269289) (lf 15771828248)) (node (lf 720660063086346376) (lf 565315) (lf 1728691) (lf 11274993704)) (node (lf 1335331) (lf 14027432077) (lf 3440927) (lf 15033262176))) (node (node (lf 11208417415) (lf 7449485359) (lf 1144037465621381278) (lf 3482023)) (node (lf 3556941843) (lf 434201) (lf 876643) (lf 15771861020)) (node (lf 981886983952621714) (lf 125907571875973) (lf 8523833403) (lf 12080472116)) (node (lf 99517145063557) (lf 16040714439) (lf 3506485) (lf 17047576702))) (node (node (lf 84122371432581) (lf 1450033) (lf 107598678076773038304280644) (lf 3506559)) (node (lf 702645114753925252) (lf 103916399665309) (lf 8523735143) (lf 139648580960286)) (node (lf 10551816850933027094542) (lf 927851487757353094) (lf 17114816703) (lf 13423370312)) (node (lf 100616656707719) (lf 14698569875) (lf 3375433) (lf 100616656707719)))) (node (node (node (lf 1597587) (lf 385069) (lf 53332287348761) (lf 3539287)) (node (lf 87420906365063) (lf 93091568025196665124454420) (lf 9076870068535266394310) (lf 10939990040)) (node (lf 100615985488007) (lf 140200551866551) (lf 958563) (lf 876579)) (node (lf 6509830173) (lf 1925325) (lf 3383707) (lf 15772221512))) (node (node (lf 7231862348606289805445) (lf 3288703013) (lf 9224371956933029675162) (lf 3408231)) (node (lf 10134659219) (lf 855784546461073558) (lf 15638257893) (lf 10469269532)) (node (lf 972865490711134344) (lf 1630403) (lf 958517) (lf 11275165736)) (node (lf 811043) (lf 8707854109071898083468) (lf 3309863) (lf 126459138850916))) (node (node (lf 1122313) (lf 7449468943) (lf 12986944727638820388896) (lf 3391859)) (node (lf 29139004465157) (lf 12819341499) (lf 1925347) (lf 10940039198)) (node (lf 51129505521685) (lf 1026932878448541828) (lf 17114816699) (lf 12214362166)) (node (lf 125906229436549) (lf 1712209) (lf 3277117) (lf 125906229436549))) (node (node (lf 110512261111941) (lf 401425) (lf 130307766132901) (lf 86871082516496)) (node (lf 47830836387863) (lf 139100905971885) (lf 140203773452463) (lf 12080930868)) (node (lf 7010483411371519295630) (lf 99135754527527676485877828) (lf 2089213) (lf 15033983072)) (node (lf 127005875298439) (lf 6241689621) (lf 3195211) (lf 127005875298439)))) (node (node (node (lf 4630585349) (lf 10994736881380318609442) (lf 53332287234073) (lf 3408225)) (node (lf 44533509398543) (lf 103366241173668) (lf 9076870068535266164902) (lf 10201096216)) (node (lf 18143619768341) (lf 1144019321196298414) (lf 2056439) (lf 2064547)) (node (lf 88521357631633) (lf 1794243) (lf 3326231) (lf 15301640278))) (node (node (lf 1543626759) (lf 11879686309) (lf 6510321741) (lf 3539303)) (node (lf 12013723795) (lf 1107989974220062870) (lf 128108608430249) (lf 100066027552796)) (node (lf 50029859676187) (lf 5167980613) (lf 17114783975) (lf 100067638165556)) (node (lf 1859747) (lf 5436465167) (lf 3244331) (lf 139653278580836))) (node (node (lf 40134926016521) (lf 11879702671) (lf 12986944727638820388896) (lf 3449251)) (node (lf 83417800140907063963435012) (lf 16845889723) (lf 7315693613) (lf 13087522846)) (node (lf 6936696433977169445004) (lf 47833655336967) (lf 16980484317) (lf 123157516910646)) (node (lf 1368103) (lf 6510223437) (lf 3506497) (lf 1368103))) (node (node (lf 110512261243017) (lf 97318457409680) (lf 1062977070778040484) (lf 100065222246416)) (node (lf 47832446984211) (lf 1135011022429847708) (lf 7449976881) (lf 1597475)) (node (lf 8191210140627843072142) (lf 99135754527527676485861384) (lf 3162371) (lf 15436636262)) (node (lf 1384489) (lf 1531287650886516756) (lf 3342667) (lf 1384489))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f4e1ae84150805 0x623eac3610805 0xafa3ebc06300de 0xaea15bc2b70a4a) (w 0x73c15342bf850e 0x12fc1c347d981da 0x18b6331862c8fb7 0x1f762cb860d0809)) (q (w 0x17bc3efc6670c19 0xecc21783a28fc3 0x12621d9c15f02c6 0x15a2217c5250a5a) (w 0xb640a747e389de 0xff216cc16102ce 0x3ac00c47e58822 0x199c33247e781c6))) (q (q (w 0x42c08780188fd3 0x1d523f6c0870fd7 0x1fc63a987ef8aee 0x12223f9c1a3026d) (w 0x10943c747f588ce 0x108435347f7884e 0x1d4a3fbc7f70d46 0x1fee3a487f98af6)) (q (w 0x18343fec6670c05 0x1872400c4030fff 0x201633288038cce 0x195428e480788ba) (w 0x193c30946558b2e 0xc7415b48098c76 0x150418e82ba9017 0x203e3318604901b)))) (q (q (q (w 0x115c1fd88118c3e 0x200c3064457881e 0x1892409c4031007 0x11742ef86258c4e) (w 0x1eec11948158656 0x205e0dc81c903a2 0x176a40cc3050ad5 0x1674083481b8cce)) (q (w 0x207e0e48232903b 0x1d12410c5250541 0x6740bc4823884e 0xed61da8562904b) (w 0x158a413c4ef0ad9 0x1442414c43909b6 0x199c323482b8946 0x1444417c635105b))) (q (q (w 0x20ce29e85489063 0x14642394835898e 0x20e60e88214906f 0x17f241dc61d08b9) (w 0x87c1c785c30c36 0x20fe0f782bc907b 0x100a420c28b0541 0x131c2a448438786)) (q (w 0x87c2c685c4908b 0x117440883fe8b8b 0x150415d4847881e 0x1560f780549093) (w 0xe2a098c19d0261 0x167a1d6c389075a 0x8fc119459f8b1a 0x172e33185ca9097))))) (q (q (q (q (w 0x181a426c4270f19 0xffc427c62f0c9e 0x204422f485188e6 0x7c42a1849e90a7) (w 0x215e17c82a090ab 0x8ca42cc1e9056d 0x206c332485b862e 0x100642984009037)) (q (w 0x1b92304c6270c11 0x84242ec1a7033a 0x18d242fc1b90376 0x218631586358cce) (w 0xaf2431c54d0ad5 0xe8a291c5230a5e 0x170c10f452f888e 0x20b6416866490cb))) (q (q (w 0x219e25f81f30425 0x52e1f7814b086d 0xfbe36b86df0031 0x1c243b987eb0dc5) (w 0x1b5e1438856886f 0x1b7e089810d0031 0x1522434c78b0ed6 0x21ae20684930a76)) (q (w 0x62436c41b0d45 0x1cb2437c0e701c2 0x39c09c48718836 0x21d61d884ea90e7) (w 0x5dc1e684330899 0x63c349417782fe 0x164c30a840290ef 0x21e632f86108b27)))) (q (q (q (w 0x21f6201887b8cd6 0x188443fc65f0be5 0x1174441c37d1103 0x221e32e8584910b) (w 0x11f4240824909d5 0x90c12482149113 0x1564298488b89d6 0x223617b82328ab3)) (q (w 0x223e2cb860d0805 0xa84446c2f11119 0x1444385f89123 0x189422e4887871e) (w 0x207e40f82a29127 0x152244ac2870545 0x124c228853b0852 0xa24119489786e6))) (q (q (w 0x226e271847e9133 0xbce17982fb0465 0xeda297c4490a5d 0x8cc00c84e70066) (w 0x51c0a280b90746 0x14bc179816702ca 0x642a9814a89cf 0x139c04580870746)) (q (w 0x20142b5414b8a5e 0xc7a273c30b08ba 0x14be0bf817905ba 0x21d22c5c58d0b15) (w 0x11fc10a84810486 0x914119424383a2 0xafc15182a1062a 0x39400c458d850e)))))) (q (q (q (q (q (w 0x2276146853090eb 0x46a44fc6270c29 0x7d40bb817d017a 0x1a4c0a5826504c6) (w 0x65c0c786730d22 0x11641eb83e70306 0x6ec228833708aa 0x210205ec6af00a6)) (q (w 0x1f6400c814b81ca 0x1a6434d82f91143 0x228e19b82c70586 0x1a6a452c0e50dad) (w 0x1a7445288a7859a 0x22a61468232914b 0x229c455c0ed0dad 0x7c434c88a50032))) (q (q (w 0x110434888a30d3a 0x18342cb861d017a 0xcdc35885770806 0x1a941b480530376) (w 0xd6443588970d46 0x1a740fa82f2817b 0x65c34888a30766 0xff422c80c70306)) (q (w 0x18342cb86030c3a 0x15dc22684330806 0x14c0dd8451066e 0x1a9405e83cd0d5e) (w 0x1a6a1d9c35910d6 0x1ac2219c69d057e 0x206434e43b38766 0x1644298866b050e)))) (q (q (q (w 0x113430884310aa6 0x15dc35286b30806 0x145429b869b0d62 0x10ca2c8c3cd06b2) (w 0xac41598699059a 0x154c34e853103e2 0x15dc22688a30862 0xecc22086910d62)) (q (w 0x14ec05e83cd0b22 0x125402981bb08a2 0x36c1fe40bd90d6 0x11621d9c5370882) (w 0x204422c44319026 0x16461f0845e8867 0x168244bc5570465 0xf9c22e45a18b2a))) (q (q (w 0x22961a183f89147 0x12453c0d10d79 0xff22c2c5870b0a 0x18141fe45879002) (w 0x1d141a1874a915b 0x1d841a1875a915f 0x7d445482ba9163 0xd41aa48b38376)) (q (w 0x22de143829e916b 0xa3445cc2df0a61 0x7d40dd82331166 0x17562ca85d49177) (w 0x8ca45ec28b0031 0x12d41be48bf83da 0x18603088c187c2 0x22da2cac5950ba1))))) (q (q (q (q (w 0x220422f45d183aa 0x23161f083769187 0xe3a2dfc5bf043d 0xbbc11945f98bf2) (w 0x73c45e42ef85ea 0x207a45ec2a70542 0x207e26c852905b6 0x188c326c64f0c99)) (q (w 0x232622f8513118f 0x232e1a184b106ed 0x23363de85770f7d 0x17c2467c4410801) (w 0xc415048d18c5a 0x235612282a091a7 0x235e16782c90e7d 0x229a46cc64f0be9))) (q (q (w 0x139423f48a781aa 0x120419e83fe91b7 0x237e28d856a91bb 0x12470c43b110d) (w 0x1cea2bfc5810afe 0xb14168876903e2 0xb462c788ac858b 0x22dc150803110e9)) (q (w 0x1da22c0c28705de 0x21d60f8858f8592 0x1b44220819308b1 0xb2c3b481f50b02) (w 0x1f2c0dd88750e76 0xcdc40982c50ea6 0x2f4435805306b2 0x136444b41938f4e)))) (q (q (q (w 0x6ec0fa8580858b 0xb2416987268597 0x18740cc84588b03 0xd64201860d0b2e) (w 0x1c9416586ba912f 0x7c416782d30e72 0x225c169872e8597 0xcdc0f882cb0882)) (q (w 0x2282165c86b00a6 0x116422086bf05e6 0x100c30685970c3a 0x664164875d0ece) (w 0x16040f68359066e 0x14c0dd82cb11ae 0x10cc1fe42cb90d6 0x225e22084308b2f))) (q (q (w 0x64a456c53307f9 0x1afa05ec0bd0596 0xf5c1c641938882 0x7b444688bc8597) (w 0xa1c44848bd8376 0x2282448c1bb03f2 0x22860dd81ed05de 0x1014471c80308b9)) (q (w 0x239e0a180c491cb 0xafc298810d07e1 0x91411982d705b6 0xa1c0fa88950542) (w 0x3cc0f6852e91d3 0x1cfc16382af0e4a 0x30c1f848eb83be 0x23ac08888bb02f2))))))) (q (q (q (q (q (q (w 0x186c2e1821f046a 0x17f4279851b0a9e 0xe3c36d856d0ad6 0x10fc0c1818f0646) (w 0x174c22a845d0876 0x197c313861d0cd6 0x183430886150cce 0x15dc3aa83e10806)) (q (w 0x1bd43a0874f0e8e 0x12541ac88230ea6 0xee41cd839d10d6 0xcdc1b783d1079a) (w 0x124c29d8549084e 0x1b620bcc053017a 0x5dc1dcc6dd058e 0x146e2288183031e))) (q (q (w 0x40c39683e111c9 0x1f8446045c3858e 0x170c3ad87270806 0x5dc09780570772) (w 0x22ee28d845106b2 0x230620183e111c5 0x110435d48e38eb6 0x170c36c819d0862)) (q (w 0x146c45d88e3058e 0xabc33f451b86b2 0x10e422c819b0646 0xa84017828102ce) (w 0x42c0a682f9054e 0x6ec0ef817d0fd6 0x170c471417d81e6 0x174c0be83b9031e)))) (q (q (q (w 0x185433386270c3a 0x4ac20280ad0c1a 0xd6428d80f30252 0xf441e483cd0736) (w 0x2244131825b0456 0x6ec3f3836f073a 0x109c2bb8053066e 0x1cbc163875c82fb)) (q (w 0x22440fa817d0773 0xdbc1ce886b117a 0x124c29d8549084e 0x14c0dd81790fce) (w 0x10c20bec337017a 0x1b4428dc441032e 0xd64163873b1142 0xcdc1b7839d10d6))) (q (q (w 0x1e9c213817900a6 0x124c29d854902fa 0x23a40be8769017a 0xe741cd81790fce) (w 0x6ec2a4842706de 0x124c02983370a76 0x161a0bcc0bd092a 0x1b4406d817d8882)) (q (w 0x1e9c22581630a6e 0x11442aa82db05c2 0x112e166873a85c3 0x1b6435d818f112d) (w 0x58a2c3c2cd0e5e 0x112c2ad85870aba 0xfc429882e1029e 0xacc0948111021a))))) (q (q (q (q (w 0x139401581d8829f 0x1ccc19e847d0902 0x199c2f788cb06f2 0x1cb41f084030c1a) (w 0xa4402b82cd0e5e 0x1cbc460872c83b3 0x7640978183059a 0x1ef419e888883b3)) (q (w 0x12d42f788cb06ee 0x100c306866707c2 0x7643d387990e76 0x5f20a7c1bb029e) (w 0xb34397417d8a6e 0x5f416686ba83b3 0x53c063886f03b2 0xe441cd85490376))) (q (q (w 0x14c19b835906de 0xace22086d0829f 0x193c170c6130805 0x1bc053455b8bea) (w 0x5f606d817c8b0f 0x5260a181490641 0x5e40f88495029d 0x2f4249853b10d6)) (q (w 0x12562138548829f 0x170e29d8493017a 0x170c0a7839d06dd 0x1c9a0a7c053066e) (w 0x1fb405345c38586 0x1afc33f852f00f2 0x63c0cb819b0dba 0xb0c3ae88e30306)))) (q (q (q (w 0xf241e683590376 0x14c19b836f07a2 0x2f443581ed0aca 0x20522e9c14f02f2) (w 0xb342e145f58616 0x174e0a781790ba6 0x5e42bb82c30ed5 0x12522e9c5d3029e)) (q (w 0x174c24986158a76 0xb0c3b440bd817a 0x2f40bc814f0927 0x110442983b2817b) (w 0x11520bcc3e1029f 0x1fc09c45d39006 0xbfa3f5c4270c4f 0x3041f847ed848a))) (q (q (w 0x21be2bd87d090d7 0x1522444c0bd0f6a 0x199c31548a1884a 0x22f60ce87ea9177) (w 0x15dc460c5790f65 0x222605e888911c7 0xaea474c30b0ad5 0xda421448eb8222)) (q (w 0x1e0c435853091db 0x21ae26c83a109ae 0x4600a80110231 0x159a477c0d10d7d) (w 0x4fc41e48f189de 0x20b4288413d827a 0x23ce32f866a827f 0x974190822504f9)))))) (q (q (q (q (q (w 0x884112832084fb 0x12dc234849c91eb 0x1c08c48f78a76 0x234c45b48f98012) (w 0xd0c1ff48d3850e 0x1ffc1fe48fb8a66 0x202420448fd880e 0xa7a480c48f11ff)) (q (w 0x896112828903b6 0xaf2481c6630c6d 0x13ea482c05100a6 0x1f841bd4907879e) (w 0x2426234849886f7 0x242e21084bb0a91 0x1442325c65f0c95 0x1ffc204490d8c8e))) (q (q (w 0x1f961ae84110fca 0x3ac09c802b0545 0x213e427846e8fff 0x1992479c8f30c71) (w 0x193c31d47fd8ffa 0x181648186048c77 0xdcc457841107fd 0x243e03a88729207)) (q (w 0x101c0ef80f30579 0x197c2dd86110402 0x806332866b0cce 0x4ca2ddc64f0c5d) (w 0x1522317c1370052 0x1fb2332c53b096e 0x1fb615182a105ae 0x1f5a488c0e9054d)))) (q (q (q (w 0x6a409b813301c6 0x17ce32585f28353 0xb8a325c1f50571 0x21ec20347d7828a) (w 0xa401582a690f7 0x245627684969227 0xce419d839f0ab1 0x11cc45d860c8ab3)) (q (w 0x119c1ae83430812 0x212e12e884a9177 0xa8a48bc52d053d 0x162c00249198a5a) (w 0x246e0fb82bc8b17 0x216a48ec2d70641 0x75c151485b8636 0xfe40a9816a923f))) (q (q (w 0x197c30185af07fe 0x101c30686110cce 0x16be29984110686 0xaf2306c2670571) (w 0x184614382bf04c6 0x13bc195881b0ad9 0x155430882329037 0x17cc1be49218a3e)) (q (w 0x17ce1f284ef0a22 0xafa491c4670915 0x184448e49258a86 0x2354151491d857e) (w 0x19bc44f840a91ab 0x24a613a881a924f 0xada495c30b1035 0x15b4496c1df0602))))) (q (q (q (q (w 0x68c48e82a0925f 0x16ba498c2870266 0x1bb43de87990616 0x7ec25b890b0da2) (w 0xbfc11582d70572 0x15ec0ff8183034e 0x444079853d0a92 0xa1c15088d50226)) (q (w 0x156416d85308457 0x1b7c3c183390676 0xa1c150822b0ffe 0x8ae29e857b0af2) (w 0x15ec11587870fcd 0x15ec2bc87d10226 0x17c100856c8457 0x1a343cc84ef0822))) (q (q (w 0x76c0e084c10f8a 0x1fcc48e88f5053e 0x6a402481f704ea 0xaf42a484a30fce) (w 0x3ac15f8301050e 0x6a60ff853d1262 0xce419d88b90ab1 0x6a43e842018f06)) (q (w 0xa1c11582bf0402 0x6a629e857b0af2 0x6a4100c57b0f4d 0x8ae2f185e08353) (w 0x6a42bd82c70ed1 0x156618082b88353 0x12322f0c85b057d 0x247236fc35d08ce)))) (q (q (q (w 0xa1c15086110b1a 0x17862a085e08b1b 0x24020d4c4250351 0x2923f3c4ef06ba) (w 0x14c2498c049009a 0x1c07749338176 0x13c15c4935801e 0x24e6479856c926f)) (q (w 0x24ee1ae84ef091e 0x18e249ec411080d 0x15ec35846398cbe 0x6a616981a9127f) (w 0xa8c074857b05fd 0x8bc1698697053e 0x6a411181bd0372 0x24561ac89148353))) (q (q (w 0x1d4a4a0c4ed0941 0x178c2d841a98352 0xb342bd81a88b63 0x250e1ac83848353) (w 0xa1c4a2c1111019 0x1bb40818768928f 0x1ba408187629293 0x1e641a187bc9297)) (q (w 0xbc12381da929b 0xcdc1b842478372 0x11ae19d846a86e3 0xfc21b7c33706dd) (w 0xcd41ab43f18672 0xd4e19a835286af 0x7e21aac33506a9 0x6ec0fe41f98376)))))))) (q (q (q (q (q (q (q (w 0x7ee0dd81fa83fb 0x13a227dc4d509f5 0x134c27544e989a6 0x76e0dc81da89d7) (w 0xafa0eec1b903b9 0xcd445a494f8a7a 0x212e0dc884a916b 0x1382483c4d5120d)) (q (w 0x6cc0f244e18996 0x79e0d981e683cb 0xd921a5c32f0695 0xcc41b343658662) (w 0x13d626684f486cf 0x21a2433c06d10cd 0x103c20148698e46 0x23ae29e88ea92a3))) (q (q (w 0x1b7a485c53b1215 0x107c03046df894e 0x22ce2a188b280c3 0x892445c4d31115) (w 0x103c0a74225845e 0x24ee255893a829f 0x17ca3f3c4ab0fcd 0x162400245f38956)) (q (w 0x162c180048b13 0x87a2c1c5bd043d 0x171c12c421f8b82 0x16f62fb838e84b3) (w 0xe3a2e0c5fb071d 0x17fc1c745c78bfa 0xf1e30083c6871f 0x14722fbc6570a39)))) (q (q (q (w 0x196c28e45fb8cb2 0x16b633385ac8a3b 0x17da1e3c667078d 0x193c12c45f78cc6) (w 0x17ee32f85fa84b3 0x122d5c5e30b55 0x19842c140058cc2 0x16f633085bc8b07)) (q (w 0x179a2dac65d0b69 0x190c10f45e38cba 0x170632185c0843f 0x17aa2d3c61b0b4d) (w 0x186c2c445e78c36 0x171e30d85c68b13 0x16a22ccc5d90b31 0x17642dc45a98bb2))) (q (q (w 0x17663c180188b73 0x621ccc3990031 0xcd400c43398672 0x17ae37f8018866b) (w 0x62196c32d0031 0xcec00c4337866e 0xe4e1c980188677 0x621cfc39f0031)) (q (w 0x1dec00c45fd8e56 0x18063b780188bff 0x6230dc7870031 0x1dcc00c46438f16) (w 0x195e3ac80188c9f 0x6232cc77f0031 0x1ddc00c465b8d42 0x197e3a180188cbb))))) (q (q (q (q (w 0xe8a00cc6c10031 0x341d14017802e 0x4e00983a2801b 0x11aa1d1c71b0bb1) (w 0x6bc2f5446b837e 0xcb6380832c8bb3 0x17f20dfc1bf0675 0x1c442ff433b8de6)) (q (w 0x17f638286008bd7 0x190a2ffc71f0c35 0x1c2432746018e46 0x190e37d86568c37) (w 0x196a327c7150cb1 0x1c3432e46578d2e 0x196e37b865e8cb3 0xada00cc6b90031))) (q (q (w 0x103c0be465d9166 0x139e0c784e682fb 0x22ea121c4c30485 0xac0ed465f894e) (w 0xcd2330c2a311aa 0x1272331c113021a 0x1a860f886678a86 0x248a35cc7ed0571)) (q (w 0x9fa360c4ef125e 0x8fc0ee46ff84ba 0x7cc25f88670422 0x235417f82a08e37) (w 0xa8a2abc5290aae 0x2122395c1d10516 0xea441e474390b6 0x11c423984cb0472)))) (q (q (q (w 0x1d141ae874c8eb3 0x1dce277874c8edf 0x1dde3df83430f35 0x1dee14381cf0545) (w 0x148e29181ef0671 0x1dfe089810d0675 0x1e0e089810d0cb5 0x16423c3c2770d01)) (q (w 0xa7a2c8c199083e 0x894144878b8062 0xa9c1238166844b 0x21261f0837e848f) (w 0xffa459c8c306fd 0x89415048bb901e 0x78424548c38512 0xe3a497c46709de))) (q (q (w 0x142a4a9c3dd07be 0x20a4289495589ba 0x1904270482988be 0x201422c44e18b8e) (w 0xfe2320c43b10c6 0x10ec22c49578876 0xb46168861e92b3 0x175a4adc4ed0a21)) (q (w 0x248a176c2ed043e 0xc4c2b645d789de 0x153c21f883c92bb 0x15b42b5845509e2) (w 0x136c285495f90c6 0x119c277848892c3 0x25c04480a492c7 0x25961ef845e812f)))))) (q (q (q (q (q (w 0x1c3a187c30f0ad5 0x259e0d881b708e2 0x22322cfc59f071d 0x133c238496983ea) (w 0x1f3c4b487c692d7 0x99c44649698376 0x12324b6c1bb09aa 0x16124b7c0410086)) (q (w 0x159a4b8c5f90192 0x11ba4b9c4d1099a 0x5040b543ab8756 0x25ae265896a92eb) (w 0x25de26584cf08dd 0x5c00680130c35 0x22041bf49798f4a 0x220c22f488188ba))) (q (q (w 0x25ee2aa85629107 0x159a4bec7e90ad5 0x76c45b497f89da 0x76a4c0c8ab05f2) (w 0x23d44c1c8b711a6 0x59248ec94f123a 0x6e414f49858872 0xcf41654987837a)) (q (w 0xeb41ab83888597 0x11ae26b846a875b 0x225445b82f901dd 0x1e2e3c582a09313) (w 0x201622c88050acd 0x165a325c3190c95 0xf2c27d498b8882 0xd9602283648797)))) (q (q (q (w 0x1826318860907f1 0x11741de83bb0911 0x263e1ac8376931b 0xcc419783770ed9) (w 0x264e0f482b89323 0x159424b88890931 0xf341b748898a72 0x3041f843cd80a2)) (q (w 0x265e0818406932b 0x2424ccc53d0e4e 0x9e05580ad004e 0x1cea055c0e90541) (w 0xc642e1499b8af6 0x267e03d8138933b 0x4dc070806b0675 0x1dfe487877f0266))) (q (q (w 0x1d603a80eb0271 0x246a4d0c66f0ad9 0xd742f949a38a86 0xdf41f1867a8be7) (w 0x15b24d2c05700c6 0xd743f487351282 0x105422e88850c3a 0xaf402481349283)) (q (w 0x26a64018406934f 0xd7421849ab88b2 0x26be0638296935b 0x262a4d8c0630675) (w 0x23824d9c6bb01b6 0x211c1fc80cf087e 0x1cd433287330686 0xd741ad835f101e))))) (q (q (q (q (w 0x1bc422e88e50c3e 0x103c29b87370e52 0x3741a2884691c3 0x101a423c53711c2) (w 0xf8442348e18fbe 0x10ec1ad85f8908f 0xd0c1fc8379087e 0x1f4c39a86650e66)) (q (w 0x188440787df10fe 0xf8c22e861f0c3a 0x161402b81a50cf6 0x37409981350d76) (w 0x1ca437880c701b6 0xde620d85370e6e 0x1cd44dac7df0fa5 0x1ccc22e86650c3a))) (q (q (w 0x106c1ff834307c2 0x26e61f0845c936f 0xde44db880f0c3e 0x211c079810101fa) (w 0x63c397841b0a6e 0x19ea1bcc99b0e62 0x1aec1f3877f034a 0x1cbc20783b308ba)) (q (w 0x19a4337880f0c4a 0x1cf418584ef0ada 0x152425d85770e6a 0x14f41bc872d0e76) (w 0xde64cd8731031e 0x4dc39689a50675 0x6743bf88d90c5e 0x5f420186bb0c26)))) (q (q (q (w 0x26ca0bec40f0222 0x1dfe29b8183033a 0x19ec1f1819b1281 0x15c03580630e5a) (w 0x1dfc31781370676 0x1524251817d06b2 0x1cf4296828f0602 0x14f440582bd056e)) (q (w 0x5f6397840f0222 0x202e22081970b2d 0x31c19d80e10d76 0x18bc09b81330092) (w 0x1dfc397840f0222 0x1b64397840f02fa 0x14dc4cd873106f2 0x101c155856a82fb))) (q (q (w 0x170a1bcc7df0fd2 0x103c397417d82fa 0x1cb41a188808b87 0x244c19d83e700d6) (w 0x128c2e1873b05f2 0x19ec292828b0a92 0x60c0d280570cc2 0x266c3988133026a)) (q (w 0x1ccc0be872501d2 0x11c489833a8eff 0x94c26f82ec908f 0x18b4157816f08e2) (w 0x18a430f85d50b62 0x14642a7881508ba 0x20aa176c30509ce 0x1cd4277895d105a))))))) (q (q (q (q (q (q (w 0x21c4176482b8976 0x9dc1f381831056 0x6740d286d90cf6 0x15dc39e88470272) (w 0xa0414585490946 0xa9c15081c10a4a 0x1cec36b82f90e4e 0x3a40a887370de2)) (q (w 0x1dfc07985330e4a 0x5f44cd87310e66 0x1cbc20789aa85db 0x1dfe17c873a8e6f) (w 0xf84415c35d11c9 0x130439688710e5e 0x1dfc15085250a92 0x199439a80f30336))) (q (q (w 0x1c944cd873101d2 0xa82423c2ed02fa 0x3a4292877f8efe 0x1cbc081882a9227) (w 0x75442d482b8e5a 0x1c9c4a788950b1a 0x1cb443883e11056 0x1cd448985490982)) (q (w 0x66c37987390cca 0x3a4099819d0db2 0xbb44cd8731108e 0x1dfa176c17d0e4a) (w 0x11c037833b0516 0x19ec0d281330272 0x5f439280e905da 0x1104079873685db)))) (q (q (q (w 0x26b4397477f832e 0x4d403d872d10e2 0x1cd40cb84410efe 0x1bc19d477f8cca) (w 0x4cc09c810b021e 0x43c09b482b8342 0x20ca031c0630342 0x1cb439388478982)) (q (w 0x10c44d5835d0206 0x1cbc3328735081e 0x38c19d80630db2 0x65c220877f01d6) (w 0x21c61f084e68eff 0x1cea489c30b104d 0x1fa4489873d0aee 0x1cb425d87350c3a))) (q (q (w 0xfe44cc83430a92 0x187c30e880f0fbe 0x1104397840f08b2 0x1dfc3998533032e) (w 0x1c9417686bb0cf6 0x1dfe4cd873102fa 0x3ac4a0c0e30675 0x1dfc36c80631056)) (q (w 0x5f60be87250cf6 0x15dc39e84ef1009 0x1cec28a872f081e 0x14cc39986650e6a) (w 0x266c39881970882 0x165a3bfc2ed0d76 0x1104063872f081e 0x3cc09a482b832e))))) (q (q (q (q (w 0xd74441840900ae 0x199426087350e5a 0x128c22f861d0fbe 0x1cf427787349107) (w 0x1cec39685770976 0xfe444187330686 0x144430f880f0e5e 0x117c311864d0946)) (q (w 0x209a441c3e704ee 0x1c9c39a873d0556 0x14f429d85390e6e 0x18743f488830a92) (w 0x20ac1f385c308be 0x266c39881970882 0x1dfc0be82ed0d76 0xd423c81da82fb))) (q (q (w 0x4cc023813883b7 0xbb648c84808557 0x11e62bf85e50695 0xf04279854f1079) (w 0x1fa4201856d0ad6 0x109c0be45c38fbe 0x1cde28a856a8bcb 0x25023bfc51512f9)) (q (w 0x65c0a7482b91a6 0x384073833a829f 0x20ac392814f0d76 0x220e0c7845c9057) (w 0x19bc41286250db2 0x13b427d856d07aa 0x524062852b092e 0x19ea062c3010e7a)))) (q (q (q (w 0x60c0cd812f00de 0xffc14a84728293 0x1ccc1a184b1052b 0x1464276849708d2) (w 0x18b43f4856b0ada 0x117430f861d101e 0x1aec062833b0292 0xa843928537029e)) (q (w 0x1cd405e81f71056 0xc040ef82631276 0x1cf420682bb057a 0x1cb41f0817d0e5e) (w 0x3164cd87310bca 0x1b643ef818f1075 0x20960798111080e 0xf5436c819d02fd))) (q (q (w 0x99c2b684fb0616 0x125c24e84ed0562 0x1f4c4a8873506b2 0x14b439e87df0fd2) (w 0xa1c392814f0d76 0x2f424c42b187c2 0x13bc39a80bd892e 0x158c26d850f09da)) (q (w 0x117422a83290872 0x14b4158861d0c8e 0x103441280c50a52 0x15dc39e85450a8e) (w 0x1cb41f0817d0e5e 0x3164cd87310bca 0x3a40a489b1025d 0x65c0cd86bb0cf6)))))) (q (q (q (q (q (w 0x245439a41498306 0x1fa43e984030ada 0x52422e861d0fbe 0xac6182852d0516) (w 0xca630e851506f1 0x524220845d0b2e 0x31c07480e30d76 0x266c39882b10542)) (q (w 0x1794396817d081a 0x1cd20a4c2c30e4a 0x77c27684ef0932 0x175433782af0ada) (w 0x185c44f82810a5a 0x3cc09384070542 0xb0c18287250292 0x1cb41f0817d081a))) (q (q (w 0x5264cd87310bca 0xac6277889f1341 0xc6432e467b8fa6 0xf4c27d844f0442) (w 0xc8c41d444f817a 0xf843e9867b0fbe 0x203c31682949077 0x60c09742958a66)) (q (w 0x187c1bf845d00ae 0xa8439282950be2 0x7dc1a184b11056 0x119423482bd0e66) (w 0x20ec39a844f0a5a 0x5243938825018a 0x1514397873d07c2 0x1cc439c85770a8e)))) (q (q (q (w 0x1cb40be840d1336 0xc6447540c58bca 0xd0c25882948293 0x1f4c39a84690e66) (w 0x220c30f861d0fbe 0x1aec17981490db2 0x1ce4161814f0e4e 0x5f4062840d0de6)) (q (w 0x1cc42f2872d07c2 0x113e232852d1336 0x1cd22a2c5331149 0x151439984690fa6) (w 0x187c30e880f0fbe 0x1aec220819708be 0x1034227872505f2 0x1cb41f080c502fa))) (q (q (w 0x113e4cd87310bca 0x99c24e835912a1 0x1cd429d84b7017a 0x223430e87df0fa6) (w 0xecc0cb872508be 0x20ae37987390882 0x197425b826b0179 0x1ce441d88250e6a)) (q (w 0x1cb41f0817d081a 0x14f44cd87310bca 0x24562bb873c914b 0x1c941618727114a) (w 0x1aec17c82f305f6 0x103437987391056 0x1cb41f0817d018a 0x113c4cd87310bca))))) (q (q (q (q (w 0x1cf427386d8889f 0x1cd432e831b0632 0x1c9c28c8467104a 0xbec39282c3052a) (w 0x110435d82f905e6 0x1ccc1a184b10a8a 0x1bcc39c880f089e 0xf840be80c5081a)) (q (w 0x266c39885e50e5a 0x1c9c088865c889f 0xbec392899d0586 0x110435d82f905e6) (w 0x1ce43e984550e6a 0x1b6430780c50de6 0xf84227861f1106 0x5f420685e50e5a))) (q (q (w 0x316397899b0e62 0x1be073806f025d 0x5f625b846908f9 0x1832062c0c50e75) (w 0x101c397444f84d6 0x183630e87df0bcb 0x3cc0cc841d08b2 0xa1c150888d0c22)) (q (w 0x14f4379873b0e72 0x1a6416787250b02 0x1b5c35d8441018a 0xb3c3928581104b) (w 0x20ae39d80c50d32 0x184422c80f30c19 0x234c35d888d0882 0x66437987391156)))) (q (q (q (w 0x107439d85810a7a 0x31434c82cf0e4a 0x1cf439b85968c1b 0x18743f48577114b) (w 0x1aec180844108b2 0xcec05b80e5129e 0x20ac063841d0c1a 0xb3c39285810332)) (q (w 0xcee39d80c50d32 0x2292306c1f711ed 0x1ce44a785e10602 0x116430e87e90de6) (w 0x20ac07985e49057 0x116430e87df03aa 0x179445687328bcb 0x66422c861f101e))) (q (q (w 0x16044c480c7083a 0xcec00780070e76 0x31434c82cf0e4a 0x14f449b894e8bcb) (w 0x23cc245482b850e 0x13bc25287e3114b 0x77c0fb873508ce 0x152c47a8117057a)) (q (w 0x15dc124873d0ac6 0xa1c29e87331306 0x1cb2399c82b0602 0x11741eb83e1070e) (w 0x11ec489866f0c4a 0xc542b186d908ee 0xaf4119804905be 0x1cf414389050c22))))))))) (q (q (q (q (q (q (q (q (w 0x1ce437981d510b6 0x227c33789128093 0x45c39786d9080e 0x1cd439e804901e6) (w 0x1ccc0ea860d10b6 0x1ce414e85e50872 0xa1c48281990de6 0x262420e882b0a7a)) (q (w 0x1cec2c082cf0e4a 0x3c00380c50d32 0x1c942c088250676 0x1cec0628699059e) (w 0x3164d4845c8093 0x14ec25b84690179 0xd6c42183c68677 0x12221e3c7df09e2))) (q (q (w 0x1016202841d9012 0x214223bc82d0a15 0x1742f9447b8686 0x17961eb851080bb) (w 0x5aa2f9c5ef06f9 0x213c1ff46d982aa 0xbd617a85d08de7 0x1cc22e8c2770a21)) (q (w 0x1022024c0491336 0x1cc439472d81f6 0x1cd62bd87848e67 0xcbc19884a31189) (w 0x15dc3c2482591b2 0x13b419d482d8f12 0x232c2b687791087 0x19ec46c866f0efa)))) (q (q (q (w 0x11040cb8458909f 0x7441534873881e 0x24de2078770915b 0x25060d08079025d) (w 0xcbc198841b1189 0xc1449c8488918b 0xcc42bb878909de 0xd4c240497d8666)) (q (w 0x209417049899136 0xcc425d876d082a 0x13bc182856c85c3 0x21162138844904b) (w 0x18e420582ad0921 0x13bc412866b10f2 0x17da156c3330662 0x11a424042838506))) (q (q (w 0x102e31d89628667 0x1522412c24b09d5 0x9d42884999897a 0x14ec156877c9337) (w 0x213a156c5490eae 0x1db4309889f07c2 0xcc420684270806 0xb844be877c909f)) (q (w 0x1a7c42782ad0946 0x1594182857d0592 0xab63ab87350eea 0x1f4c25587e11321) (w 0xb863b683e1082a 0x15b2156c2ad1059 0xab43b84757900e 0x20b603f8660855b))))) (q (q (q (q (w 0x8424bec1f30421 0x1ac09b499183e2 0x20cc156499d8226 0x15ec17087749343) (w 0x269e08989a6934b 0x1df43b889a50f09 0x26864d086650982 0x1ca423481d30901)) (q (w 0xb8425184b50efa 0x109c3ba876d118a 0x102430988d9084a 0x2684079840d0662) (w 0x44c086832d0ee2 0x216c32e432d855a 0x269615687810e02 0x5f44d282490901))) (q (q (w 0x2696234832d096e 0x92432e8301109d 0x5f424087750ee2 0x26843c08425096e) (w 0x1e2423482ad065a 0xb843b84249934a 0x1df421284270eea 0x2312124c9a10492)) (q (w 0x1de419884b10ab6 0x102c30942e1881e 0x1e2425d84030efa 0xcc43c285770a92) (w 0x103c156853d0ef2 0x1522196c2e10eda 0x109c196840b8946 0xab429e82e10eda)))) (q (q (q (w 0x1dd2124c7710492 0xaf2124c2490e6a 0x24dc3ba42e183e2 0x14b415e455b8e6a) (w 0x23143ba47898d42 0x156c1988402909f 0x236439a884e8ab7 0x1dc43b6855b0c26)) (q (w 0x156c213832c8ab7 0xcb639a87750ee2 0xcb439ac427108d 0x102c196c2ad0ab6) (w 0x1ca2205c2ad0a7a 0x12cc016855b9322 0xab43bc8355116a 0x12ac3be84a30492))) (q (q (w 0xcb420584270eda 0xd425a855a86ab 0x156e25182ad005a 0xadc146826b0465) (w 0x1c040f881cd057a 0x1ca23c0c2ad0f02 0xec423f8781096a 0x11a42ad866306a6)) (q (w 0x12ac3be83550676 0x109421387750eda 0x14f419684a30816 0x92612482ad0e02) (w 0xcb60e880e30545 0x4d21aac07f026d 0x74444a440b905a 0x198e03b82108ab7)))))) (q (q (q (q (q (w 0x10443d34701897e 0x98427d47298f32 0x744144829e8edb 0x1e061b089508efb) (w 0x10ca416c5430571 0xece22083b3030e 0x20f2219c5431139 0x792188c30d0622)) (q (w 0x956244848d04aa 0x1a72423c4690d41 0x21da427c2cf0586 0xbcc4bd48778332) (w 0x3742c5489d8466 0x5c32b48b5819e 0x2316357800d0026 0x24de01880290419))) (q (q (w 0x2352098c10f0261 0x12e4423497b81d6 0x1ac14585d8908f 0x109c09c80750cc2) (w 0x147444f84069343 0x14760db81b5081e 0x10ec08384f10b3d 0x115440c8567087e)) (q (w 0x17ec28e861d0cd6 0xc00081b50caa 0x139c38b86fd036e 0x19e403c86f08a3b) (w 0x3122fdc27704ea 0x26960c7865587c2 0x109c38186550e0d 0x1b7a32ac18f081a)))) (q (q (q (w 0x176236fc35d11fe 0x223446982a1016e 0x253c41582b903d2 0x14f41438719035e) (w 0x136c280896691ff 0x223414f856303a2 0xcaa4b3c719035e 0x2540a08155013e)) (q (w 0x1b540b7816b013f 0x16642d889670632 0x17041c786170b4a 0x152c28a83bd080e) (w 0x42b5856d10c6 0x1bf410e821b0006 0x23fc18082870e2e 0x11741d2862b0bb6))) (q (q (w 0x238430e84590872 0x16942cc809e82ab 0xefc21685c1071e 0x422e8459074a) (w 0x1bf410e821b0006 0x175c389409f8e2e 0x128c26184bd0e1e 0x5ac04f840d0a92)) (q (w 0x16c431c862502de 0x19c4335866f0456 0x1dea04fc18f0366 0x106436f421b926e) (w 0x12f438787030e26 0x84c38384c3098e 0x6cc08980470d2a 0x27c0aa421d81e6))))) (q (q (q (q (w 0x27e29e857b0e16 0x105c0aac57b0e15 0x1c1c34a8189013e 0x86c10e85d9021a) (w 0x106c381421b81e6 0xb9449487130976 0x44c20f8694874b 0x2dc26085d90e06)) (q (w 0xe9446982a11306 0x15242bd870b031e 0x1bc429e8287081a 0xefe075891e874b) (w 0xa1c089810d0bb2 0x107e1698694882f 0x2684381454b882e 0x2a433c81ad07c6))) (q (q (w 0xf5c44a8661005e 0x1c1c2ec80c501d6 0xb4c34a8113021a 0x1adc0c2857b0e16) (w 0x1bc41d2854b1302 0x3cc36a87210436 0x98c134825d0636 0xa1c11086110632)) (q (w 0x152210dc3010a7a 0x87404f8209081a 0x14f40c483211186 0xad4079829f0602) (w 0x45c36a81130d2a 0xa8405b85d90e0e 0x86c44688d3050e 0x27e2b281af0e32)))) (q (q (q (w 0x11ac104c2df1265 0x7bc0f882330bb2 0xa1c38c81af0392 0x38c20f421d8a7a) (w 0xaf410e86f10bb2 0x14f42bb8721013e 0x223414f88d30542 0xa1c0d787190436)) (q (w 0xa8446980ee84c7 0x10342cb454b850e 0xf9c41889228baf 0x18c33c827509de) (w 0x65c22085330bae 0x1adc2a5857b0e16 0x1c4c25480c70366 0xc8438786f103ee))) (q (q (w 0x8741128263001e 0x14f4390809f057a 0x223415088d3053e 0xa1c0d787190436) (w 0x3a420f42258aee 0x874378822504c7 0x15dc390809f057a 0xa7c15088d30a7a)) (q (w 0x6bc38c821b111a 0x98c150409f850e 0x223414f81d10de2 0xa1c0d787190436) (w 0x1fa4489421d813e 0x1164389861d044b 0xaf4220841b03ee 0x105c38585d90e06))))))) (q (q (q (q (q (q (w 0x107c2bd80e30e6a 0x1b5410e86b7030a 0x216c37883150e42 0x27c0ea81d10466) (w 0x223446982a1053e 0xa1c38c81af0436 0xb4c378409f8a7a 0x253c20b869511fe)) (q (w 0xf5c054421b813e 0x6b4132825b005e 0x223444a8661018a 0x3ac45583a50ffe) (w 0x63c32a88d312f6 0x1b5438385d90616 0xb4c34a8111021a 0xae4415857b0e16))) (q (q (w 0x253c079853d050e 0x86c2bb87210de2 0x27c47f8719035e 0x6b61208936813f) (w 0x2a6056815d0151 0x6dc0d9835d0919 0x86e18088ea82bb 0x11ca04fc09f0e39)) (q (w 0x8760db81b10686 0x1762131c0eb0ef5 0x842132c0e301d6 0x24221d2c1cf0052) (w 0x61c2cb441783ea 0x75446d41878882 0xa840e48898883f 0x6be38c81af054e)))) (q (q (q (w 0x122a2a5c66d0ad9 0x195627785d79272 0x19e60db81b3060a 0x20e22a5c3050a95) (w 0x1444387826f0bf6 0x211438183e1043a 0xb1c34a86f1097a 0x1c2c04f86f90592)) (q (w 0x16ec326853b0af6 0x152e04f86f90a96 0x1bc4422821d0e05 0x1be416482c70d2a) (w 0xcec387853b013e 0x15ec385854b09da 0x1adc07488568bf7 0x2f4296870710e6))) (q (q (w 0xb1c34a86f1097a 0x17ec31886250592 0x1be429d854b09da 0x152e2bd870b013e) (w 0x7b40f98265035d 0x19e42a58712835f 0x27c37c85770e42 0x1f8c27788a484cb)) (q (w 0x241a0d9c1b70366 0x1c3c19d88f704c2 0x1a5437881af0a66 0x27c37c82c9058e) (w 0x6cc389857b0e16 0x1be42bb8721060a 0x6de1328515013e 0x83c0e885330e1d))))) (q (q (q (q (w 0x1a5437884bd035e 0x6cc38982c9058e 0x27c37c8721060a 0x9940db85770a2a) (w 0x21cc1bc861c835f 0x1adc2bb87210e0e 0x27c37c81af05f2 0x99428a857b0e16)) (q (w 0xd4c07582a6835f 0x11fc240889b0ac2 0x12c4387846903a2 0x6ce25186150e06) (w 0x149423f8561053d 0x1c3c42281d10a42 0x1c4c25584a50e06 0xb1c34a86f10366))) (q (q (w 0x128c04f86f90592 0x103c383409f835e 0x27e04f857b0e16 0x117a0d7c3b106a5) (w 0x27c38e41b387c6 0x12641e7836e813f 0x44c034812e836f 0x1cc14785d884cb)) (q (w 0x7c4132812f057a 0x6dc35043798a86 0x62e0c584588a97 0x189a10ec8610439) (w 0x10fc4b245d98846 0x1c0c10e815c8bf7 0x130c26387130e1e 0x1bd429b84a3097a)))) (q (q (q (w 0xb3437a415d813e 0xb3c34a421d813e 0x167a313c09f0dea 0x220c22a8107087e) (w 0x1f7c1e38625080e 0xc00085c90b9e 0x14742a687170dfa 0x14f4422870307c2)) (q (w 0x87437882c30df2 0x1bd429b8627023a 0x1c842bd870b013e 0x1e22000c71d0aee) (w 0x2544203835901e6 0x26bc1bc400383e2 0x1b540c183270222 0x1f7c30e888308ba))) (q (q (w 0x20ec38980010006 0x14f4422870307c2 0x57431382c30df2 0x1c2c390821d0de2) (w 0x6c40da857b0aee 0x1c7404f86f50a6e 0x1c7420781548003 0x150c20b40018002)) (q (w 0x27e14687d68007 0xd4a083c33d02f9 0x15542194155806a 0x6000870682bb) (w 0x2f20d8c2490d3d 0x150c32540bd8a76 0x87625d8614836b 0x258a124c4ad125d)))))) (q (q (q (q (q (w 0x15442ab4327894a 0x105e208865e86f3 0x138228ec0070e35 0x10443f344e18996) (w 0x126c290849e8aaf 0xcb6145832c8937 0x147220bc533082d 0xf6c1e3449f80da)) (q (w 0x147629e891c878f 0xe261c480330759 0x167e21d843f071d 0x119c0e1853508e5) (w 0x11e600084788387 0x12222e4c4c3041d 0x189e233861586ba 0x192e2a885410a61))) (q (q (w 0x1da43e889470dd9 0x84232fc7530d62 0x221a33cc06903de 0x101c20180f506c2) (w 0xd7420446958002 0x6040ce814c8d3f 0x166c06f414d82fe 0x126a06fc0010afe)) (q (w 0x41406f417f89ee 0x13820c0c0fb01fe 0x8e628585110472 0xa82285c80711e1) (w 0x4fc2b6457f850e 0xea426f883c827f 0xea6000847308e2 0xd9a2cdc54d0acd)))) (q (q (q (w 0x409e45ed8bda 0x1ade000895e827b 0x1236ac0010eb1 0x42c540058002) (w 0x161600085848b17 0x21922c4c0010b11 0x42e246f18002 0x16fe00085be8b8b)) (q (w 0x87a2c1c0010b05 0x441e421f8002 0x1be600089708deb 0xc422e1c0010b85) (w 0x445a43118002 0x1bf626188328003 0x116a381c50508b9 0x141427885c50b3e))) (q (q (w 0x1c1e12784cd04e6 0x1c2e03481ef0425 0x1c3e25e84c30f6d 0x20cc2a4853b0ec5) (w 0xe9c237870f0e27 0x13c427f845b0dea 0x9cc28189130a0a 0x145443184cd031e)) (q (w 0x93c2b5854f0a32 0x1034281c30b0ada 0x18942ee832b0e06 0x17342e785cb0b76) (w 0x6c4185856d031e 0x153c0c787068b97 0xc2c2b681b10ad6 0x1bd41a0846e8b9b))))) (q (q (q (q (w 0x13c427f870f0f26 0x145443184cd1226 0x93c2b5854f0a32 0x12f4251830b0ada) (w 0x173430f862d098e 0x13bc38943418362 0xc2c2b6840d0682 0x13c42cf85968683)) (q (w 0x93c11b85c50682 0x6c42a7856d099a 0xb3402485cb052e 0x237c0c782c3059e) (w 0xd06185856b0a2a 0x942f181c50695 0xffc1f085f90dea 0x1c4c20688150bf6))) (q (q (w 0x133440d84f309e2 0xb0c2a788630ada 0x15ac28a82cf0362 0x177c31285dd101e) (w 0xf843c940258656 0x1e4a0e2c8151036 0x131c0e2841b1036 0xa5c1a08025097a)) (q (w 0xb3c16680490b96 0x145446f818f0586 0x162a012c30b0ad6 0x32c0b5816d007e) (w 0x5b2065c0d702a6 0x50401fc16b007e 0x32c067800101af 0x17ec1de838f0b52)))) (q (q (q (w 0x16b4266845908ba 0x32e2ef86250bb6 0x7920a9c2cd0091 0x2d40b5416d8b6e) (w 0x254c22d40b58166 0x13340a083f30b52 0xfc06d81c58362 0xd062ef8625016a)) (q (w 0x1674084c10902d5 0x103c06e8005038a 0x177c312834101b6 0x6c42a788630ada) (w 0x2d42b582c3059e 0x716185818f004a 0x168c2ce81410211 0x4260d88585000a))) (q (q (w 0x5042d28273043d 0x36c06e8109007e 0x93c0c780b5081e 0x15b426681c50656) (w 0xb0c167854f10c6 0x63c01285ad0ad6 0x1734195403f8616 0x18cc318822b0c4a)) (q (w 0xcaa084c30b031e 0xfc2ed861d0a06 0x6c416181530212 0xc2c0c7840d059e) (w 0x169c06b8588807f 0x9cc31486f10b62 0x36c06780dd0e0e 0x153c43184cd031e)))))))) (q (q (q (q (q (q (q (w 0x15b412781b10ad6 0x40420340d78616 0x32c06b832a8213 0x15b40c782cf0362) (w 0xc2c2b5854f10c6 0xaf2012c03f004a 0x12e424c403f885e 0x1a72065c46903e2)) (q (w 0x1fc10a40d781aa 0x25443ae4141898e 0x131c03f838b06b2 0xf5c1f0875b084e) (w 0x103c3ae41c588ba 0x19ac43c884f038a 0x54c161866f0c4a 0x26e20e2c18f004a))) (q (q (w 0x9433786250836 0xfdc14b421f831e 0x160c283828508b6 0x7042d9847108e6) (w 0x77c022820d03ca 0x9cc27780791246 0x14d4233832704e2 0x1e543c987910f0e)) (q (w 0x19a43168595043e 0x19bc312866b0c72 0xb34161832b04de 0x131c26184bd0946) (w 0x94338822b02a6 0x1a9210fc18f0616 0x1aa4351832706ba 0x130c263821f0d56)))) (q (q (q (w 0xb3c3358639097a 0x26e210fc02502a6 0xa5a127c37310da 0x171400081c1050a) (w 0x254c4a88363042a 0x19cc22e86a500fa 0x9c41398277081a 0x1a8c29b843b1066)) (q (w 0x19ac43c8595049e 0xcac137866f0c4a 0x87c0e281b102a6 0x19c411582cf0d5a) (w 0x93e0c7830b004a 0x1164142c40d1065 0x1a8c03e8672852f 0xa1422e83e104ee))) (q (q (w 0x93c35581f10426 0x54c0e2821f052e 0x8ac195826f059e 0x19bc312830b0ce2) (w 0x2112127c18f004a 0xb5419043418a7a 0x43421d82bb0dea 0xf743ca85fd051e)) (q (w 0x6c41f0827104e6 0x7bc2b283410a7a 0xb56137821303d2 0x1e4c3c884670bad) (w 0x74c1f085050a12 0x84c0ef81f105aa 0x5a41678297042a 0x189422e83410bf6))))) (q (q (q (q (w 0x71410f824f0cde 0x8ac195826f02a6 0x63c18580250ce2 0x1e41f08786852f) (w 0x189422e8341052e 0x54c0e2824f0cde 0x94338822b0656 0x87c142818f0616)) (q (w 0x7a415e4025838a 0x158c44e851f0a52 0x13bc25285d6838b 0x1e409b421f88ce) (w 0xf8409f424f834a 0xa5e1f08510850b 0x189c1a182950c6d 0x10ec2cb42d588ce))) (q (q (w 0xd2e233847a8683 0x5c00680130cb1 0x162c1c743bd8f62 0x2cc02183bb07e7) (w 0x101c22a8023068e 0x18941fe83f90806 0x19ac337880f10f2 0x231222dc5330cd2)) (q (w 0xdda23dc449088e 0x195a27fc3d906b6 0x12fc433821300ee 0x84c015820e8a07) (w 0x149425f84988057 0x6ec45f45078a5a 0x165620984068b07 0x37a002c0051039)))) (q (q (q (w 0x7a445440df8166 0x14f415b82bb0b3b 0xadc2ce87428b47 0x15d642d85748b3b) (w 0xb822d2c33f07e5 0x55423f42e18a86 0x135c269839708fa 0xe5e2a180ca82ab)) (q (w 0x4e2025c04b06dd 0x17b223ec137016e 0x15ec3e545a78b16 0x172e073812e8b5b) (w 0x3c027804d0299 0x13e0d48048809b 0x11fa0a6c5ad0f61 0x8c411687bb102e))) (q (q (w 0xada2d6c4d709a6 0x1441b845cd8222 0x175e14382b88b9f 0x8ee11d823d08e1) (w 0xaf211ec5770f95 0x11c629e828710d6 0x10222efc1110641 0xe8a2f1c363020a)) (q (w 0x1ccc1d145ed81c2 0xa7a318c47d00c6 0x14c1b846338a4a 0x81c10184828e07) (w 0x1eec3f088ca8407 0x5541f0835d0fa6 0xe8a0aac40f0f2e 0x4dc31780b900d6)))))) (q (q (q (q (q (w 0x1bac0ce817b0266 0x21cc07981030d9e 0x19bc43c8625080e 0xc7c182856d0cd6) (w 0x109c2a4853d0ece 0x8c4116840f02aa 0x135405e87c309de 0xe841ce844d09ae)) (q (w 0x1ec42bb87cf0f4a 0x18d430a40b98af6 0x1174285861d0a32 0x55627783e10956) (w 0xc040fd821f0b59 0x77c1f8894f001e 0xa1c238853110d6 0x1f3c1d0822d09b2))) (q (q (w 0x1ec405e87c30aee 0x14f426b84d50af6 0xb3c3a882c90ece 0x2e63e580b90d5e) (w 0x5ee1f0841508a9 0x11bc103c8d106ed 0x1b3c03c8630863f 0x65c357868b0dd6)) (q (w 0x60c0cc819b031e 0x16b620a815488e3 0x1ec423886318f4a 0x1e5c25e87c30af6) (w 0x2e439c8547098e 0x11c63e5823d0f9e 0x18c487847d0745 0x1a2c37586cf00f6)))) (q (q (q (w 0x60c0cd818f032e 0x11f616984708747 0x92407986c10ecd 0x187431a87e91356) (w 0x1340fd424988b2 0x1bac3b38111056e 0x24a44958301060a 0x92421c856305ca)) (q (w 0x113423e86af0746 0x151c11e87cf0afa 0x8c411684d90f4a 0x128c26983a1073a) (w 0x1144238827503fe 0x13043dd84bb0f86 0x1363d2840f0172 0x4444a782cd0ea1))) (q (q (w 0xc1418587670dd6 0x11f435784710602 0x1f0a0fdc23d0f9e 0x1f3c02687970c62) (w 0x7ec40a4231847a 0x1343cb83e104ea 0xb343a8898305ca 0x8c425b82c70ece)) (q (w 0x11c40ff82270172 0x137c26e86f483f7 0x1e5c20d81fa844f 0x18bc2f641fb809a) (w 0x12840fc81110266 0x8b426a806306de 0x2e42a384d7073a 0x1abc026847103fe))))) (q (q (q (q (w 0x66c345818308fa 0x65c367818f0dd6 0x2e4264853b03f6 0x18e026847103fe) (w 0x13bc14b89b50c8d 0x128c03184b70f86 0x1e5c23882750172 0x8f43e787a5009a)) (q (w 0x21f4478404d829a 0xa5a05cc35d00c7 0x3e42c5414d918e 0xc0c37841f981ea) (w 0x146424541fb8612 0x172a116c4ef11e2 0xf5c1c2423180e6 0x3942f5423d867a))) (q (q (w 0xeac1fc424981da 0x18642224347868e 0x15043e3439d8b82 0x17821d0c2bd0a86) (w 0x13414383a10376 0x7dc07186588747 0xe8c1d0897b11aa 0xe863d687b5050e)) (q (w 0xfca1d1c0e90dad 0x1daa1d5c34506b6 0x209a222c6d30746 0x2482226c22d125a) (w 0x7dc24e4459809a 0x10f422183f288e3 0x1114359447d81b2 0x134e19f838e8943)))) (q (q (q (w 0xe3a187c54f061d 0x15b42b583c10a9a 0x134e26983f88783 0xeae19f835f0755) (w 0xae226ac1a30d69 0x196226bc1bd0376 0x44c2ff44d98226 0x1706066847c89bb)) (q (w 0x1972119c04d0465 0x13412145cb809a 0xbce02682f28487 0x2242177c04d05dd) (w 0x13442545ed809a 0x18be026885a8c33 0x1632318c04d1119 0x1342f0458d809a))) (q (q (w 0x197602687428bc3 0x4a006c04d0019 0x13400b4013809a 0x1a2e026889c802f) (w 0x7122d1c04d0b45 0x1342ba41c5809a 0x160e02685828aeb 0x1362026c04d0b39)) (q (w 0x2cc00244d9821a 0x42c2ff40b38362 0x45c15b459d8266 0x6c408080de8d5f) (w 0x1b0613a851281bf 0x1b3e1d1819d0db9 0x84200bc0170bfd 0x35c39f46eb83a6))))))) (q (q (q (q (q (w 0x1a4c06a86da81af 0xde04380368de3 0xbb60e884c505d9 0x144e13984df0a25) (w 0xe1a383c0790d01 0x12e4199471780fa 0x3400980168667 0x4e0d385d8801b)) (q (w 0x5e35380d50e91 0x7a42ff82ef0fb1 0x135c15c8117022a 0xa1c2a0831d101a) (w 0x1c661af84088bb3 0x1c6e0de81b90545 0x229c34880db0d35 0x1d2c06a86a88e3b))) (q (q (w 0x22404584e88e43 0x1f6a39cc1670ac6 0x190a3a1c3e906d2 0x190a3a8c0150016) (w 0x5140a18233011a 0x5163a8816702c6 0x1b1a38cc1050e31 0x19d226ac85d09aa)) (q (w 0x19da3a8c19d0342 0x1d663a886b5034a 0x126c1eb826f12b5 0x7c425f87db0056) (w 0x1bb42ec86d08ecf 0x1e1e0e883328bb3 0x5cc17982790149 0x5ce043816102ce)))) (q (q (q (w 0x1e261ac88470edd 0x1e5e07080e70cb1 0x51637d82f30289 0x8ca3d2c1d1116d) (w 0x1f1a18ac319062a 0x74439c47b1908e 0xbe415082a70a52 0x2ce06e80b28e73)) (q (w 0x19fa026c62f0099 0x72445b47bb87ce 0x59c13c82f28f87 0x1f2e1f5808b015e) (w 0x195a3e7c8ef0d39 0x1f5e34880e501da 0x1da23f3c4230fe5 0xf942e844dd89ba))) (q (q (w 0x1746023820c87cb 0x1b4a3ffc28f05c1 0x201e06380d10dae 0xdcc1ae87b10eed) (w 0xa1c17047b186b2 0xb8429686a0902f 0xeec1c7481d897e 0x11744ac85fb03f2)) (q (w 0x47e198811f01a6 0x72404785290769 0xa9c0b382a10e72 0x7c4416408f8fb2) (w 0x7e60f786ae82cf 0x134a171c2e30465 0x4ba1dac5c10b16 0xed21ddc069021e))))) (q (q (q (q (w 0x8ca1dac0d9019a 0x209c3a644d38aaa 0xd161a285a48a53 0x19620f3c5b903cd) (w 0x195a2d2c115022e 0xc540fc8859022a 0x1dec2bf88d50c62 0x170614386970d62)) (q (w 0x1abe3de86d70d91 0x17322e0c5c10d25 0x18c43d24739862a 0x20c63db87150f8a) (w 0x12e60f984b90421 0xd1a3f3c07f0fcd 0x20e6316880f08ce 0x150c42389070195))) (q (q (w 0x20ee3c488ae8197 0x5160f681f30289 0x31c06d84d5025d 0x20f6279850c89ab) (w 0x1c521bdc37b0805 0xdea0dec1bd05c2 0x1a42fe437b86ba 0x7942da85f89097)) (q (w 0x4e07480128b6b 0x1bda2fcc2870d71 0x264a35cc1b9112a 0xa8446a82ef062a) (w 0x1d12427c2870a7a 0x6dc24e48578dbe 0x10842a441b7897a 0x1b5c3764859898e)))) (w 0x1ccc3c1485b8db6 0x1a7a430c1a7084a 0x1d343b787f51012 0x7f586e6))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1842008535035191302),(1,8781695141208258961583),(2,163424406791147737239764647940),(6,138553096519884),(8,89620802109591),(9,8301940156211544694937),(11,1008905282778824725),(12,702641815212294172),(18,572010483016966175),(19,515044718053547161499015979150),(21,1044931881915957381),(27,59243416400319521383055493),(31,74357719601440899416244374),(36,1376296),(37,113263121064073),(38,9408663730893022838934),(39,1843368),(42,59848580340445931772117127),(46,314467903065360476801484398609),(48,12101501001654193168409),(49,4686022490507520434246),(55,5903665252851260727429),(58,7969898762884168753285),(71,626464157735272239870382416020),(75,435807185773826451725500874887),(79,75564874335441879613825181),(84,62870636581021727692275848),(85,846776247694631065),(89,16322454054790491575328774),(90,10551816850933027086355),(92,4686022490507520434249),(94,1071984270166999137),(98,3579064714900986396694),(101,9371986446864738533545),(107,819754098428919829),(111,215417284015135404566960578564),(131,129757876101189),(132,1540279456911056903),(143,7139670653093414634311643356651541),(152,65287861030954679141466247),(158,2150128559605231334346751075393563),(159,4685968447861210726448),(160,905320293467455641),(162,344404141244948788531710383740337301651510),(164,824256600089026713),(165,103366241001619),(166,13023896769179068997680),(167,436896997979889693),(169,1376309),(170,38387195238941208670183456),(174,9335092957069864034487),(179,1040435979809603753),(182,14905212431228647825414),(185,2821343744180241810753128682455294829202047109),(187,628941247145531512119742349454),(188,3579064707202593062941),(189,1585320401323089993),(190,129757876101316),(191,9408884439712303276198),(192,215421516141055859897210675204),(195,4280081522645063147540),(197,12986944727638819987481),(201,819740900598718518),(212,1843241),(214,6973648475517619445893),(215,130305551278212),(216,548888),(217,106389051208817216156074001),(218,1040432131183337631),(219,74357461319985226348544134),(222,824251651481321574),(223,124804368744580),(225,107598235332395619655786537),(226,42041622560114869826175201392704331926),(236,11274993717),(237,1049447026616762533),(238,1026919682631049348),(242,10846928735012546469894),(243,15089896044747857125382),(252,855784545857036423),(253,1819524075560099884),(254,1035927981531652230),(256,1843286),(257,8707894634869595381927),(259,107900466719733738002497604),(260,74357276694911356073320595),(269,824256599015235647),(270,15503794329),(271,572013784303386662),(274,227057674805279),(275,269902968825080357342314709038),(277,3547457),(278,14094924830806664601638),(280,6235720159176139391109),(281,102266259734690),(284,7464199112388218563836118896836674),(285,107598678058756990325727277),(286,7969898772228406386757),(289,9298190461721243885704),(291,564567155771003225575670390932),(292,8412530535465772695652),(295,7969754634501483577489),(298,7261830578286269596025549368918022),(300,128452426897000134244352014),(305,824258248953766021),(306,6752269527285920596103),(318,1144019320592203934),(321,15385134060406556778549),(322,38387453524888384858210352),(330,126034354072509867390173237),(331,13577299091390355546160),(341,972865490711117959),(342,1491011),(344,188574767833150),(345,138548934877277),(347,104465886920854),(351,1107989974220185750),(354,1148555905367113890),(357,8560262138230790037573),(360,1589834446310932500),(362,272378244514577831967232434229),(364,544759509646406076895413289100),(368,1040432131183288470),(369,619027450555899340452879679642),(374,8449514117048363720852),(375,851279847053607069),(377,1139514621251829917),(378,1031424932129906845),(391,210015244214303),(392,2576128490155799620174094440783916),(394,860288145685758111),(399,19275996696640531701773554442528407620),(403,1612358492500041798),(404,13023973337518956011575),(406,1031423831812808851),(409,1040457421158686884),(410,887298196832829572),(411,896305396087570564),(412,950348591616016516),(413,130857387728993),(416,4280081524298155819028),(418,262470492037462823644113813510),(419,881516070945971054201803571277),(421,287233524986002395265082097684),(425,112163609419908),(426,7969898756287098986646),(427,125358017388676),(434,12027664488512367419431),(435,12027736546106405347334),(439,113263121064070),(440,126457663250566),(444,1148555905836744852),(445,31435871735624143573909512),(452,70126110225834137407889544),(455,15053020595190753755202),(457,923326993851793540),(459,1071983720276615337),(460,932334193106534532),(462,262472305979671133941301526556),(463,986377388634980484),(464,554652452634508220337224466528),(465,1139511323186667673),(466,8560104494653659848837),(468,3969690553971082799482829887041415022196932644),(469,262470492369504218070599090194),(470,70126110225834137407783044),(473,436897545923584029),(474,462803294968573465383741057093868472934406),(476,12215189590),(477,6235720160275651002503),(478,1008926177124515936),(479,1031423832416788613),(480,1010274529158593919472804315198),(483,15237582610421116428361),(485,139654017458350),(486,122608969900183),(498,1657385142991790097),(503,711649014467035166),(504,14631461010),(505,262470492037476332790507159556),(512,287231408959931148848878321684),(514,272378244514564321168350298134),(517,564565947324798962360032346260),(523,3800484190580187103254),(526,12654961887705280823366),(527,9335097462319832539309),(535,1071984270166614182),(536,3579082729849721765920),(537,9224412492627606724791),(539,689133764974657566),(546,76776124413265903276703772),(549,16912810037),(550,115465624466195065927958631),(551,1108016912255041711),(555,29319845718421472654131220),(556,76473819180408546650243222),(557,7768425352015874300990411818852418),(565,15436906723),(568,74357498236005667501957255),(571,1724939137671037008),(572,247610980104290664207699984388),(573,9335047910074916995096),(574,262471398731795987425350795270),(585,16912924725),(586,135255501119641),(589,1071984270166769830),(591,8523422693281852891271),(592,76776124413251055037677592),(604,8523427179288220205191),(617,1139548706112372898),(618,46246947236024008235532309),(619,135252682399907),(620,8264965587876461969504),(622,9297848146915528572982),(624,32946918338680239438708780),(627,4686022487208985493535),(628,130307430383788),(629,138554371571884),(634,13503584176538181550126),(637,139654017433774),(639,812120101421584155593287475268),(641,571989053166296435671879008280),(643,8781690621112601616550),(645,38387896242242555266859040),(649,1657381844255637549),(653,436897548205604893),(654,76775202085084813036077206),(657,63777589254200074196631684),(660,14094348399192962482228),(663,628940642055360348704992313486),(674,1531279404817907785),(677,4990047236500344252625270697410694),(683,4685936913317500338198),(684,1107986125593821247),(685,1031424932129874068),(698,631424986976139917556459077794),(703,103366375415956),(704,12215189529),(705,1040433780048076967),(706,1787965337157812228),(707,62870046267194771252543621),(708,1823994134176776196),(709,1842008532686258180),(710,76775866167871466177216660),(711,16912924697),(712,1585320401322975257),(713,235851150450758),(714,188022327025686),(715,4280081524847911632916),(716,3350799),(717,210015244632155),(718,623987067697765108574973902980),(719,15053020599040051101762),(720,3547417),(721,7010587001310781128854),(722,8264965591174996852832),(723,252563344724350999821138575364),(724,3350811),(725,3547421),(726,4685936918815998287904),(727,250090184765727309246931116054),(728,3547423),(730,17614096554156082120619037040904036358),(732,3350823),(733,3481957),(734,14499618272979467206722),(735,1783483730447679532),(736,55315034729915877442175000),(737,68623971410886438107263640149265203244),(738,1842030525603495980),(739,14942340130748496445506),(740,1031421083033845924),(741,1040435979809554582),(742,855784545655709849),(743,126457663250583),(744,6494015113553259978887),(745,1544788004676763728),(746,3547447),(747,1107989974220185766),(748,77078318983704008454291484),(751,76773837039535257325609111),(752,9408663735841026490518),(753,12618036865563303010311),(754,1657439569220272176),(755,3318087),(757,1026900988382969956),(758,76471236595698683505442950),(761,124523196739434889154707464),(762,314466089676599522513505222687),(763,1878068122608222258),(764,76171403258064151858348180),(765,1585320401054572576),(766,900800198816596040),(767,138548264091780),(768,1143994578694602878),(770,2941269),(772,1607848844820414532),(774,1040457421293019271),(776,1107986125795221654),(778,108202919607636519910301769),(780,105015844151461),(781,80273342496854),(786,3514721),(787,108202919607636520111628361),(790,3416421),(791,1148522920622260386),(792,1139514621721690274),(793,135802303979684),(794,3383655),(796,3449191),(797,3481959),(800,4685909893919766200352),(801,819735405523927094),(805,9408979012556504359090),(806,3481969),(807,1035908187637710950),(810,4685941425714898649126),(811,684627416702812184),(812,1008886589873487968),(813,810728206269186100),(814,9408663734191759048854),(815,9297726496392966553624),(816,8412530547011919970441),(817,8560194566646207381637),(818,15504023768),(819,8560329705973257527462),(828,8560113501852780404871),(829,4685936918815998287934),(837,76473265944715673285705885),(842,465523892308099013135983967826780899819524),(847,12618036865563303157782),(848,8560329705973257527465),(855,8412539555859099582492),(859,520009945263137000742232925061962292117548),(860,100616253898804),(864,1657384043480219689),(871,76471236537145840095379486),(874,3969690553638714945877731433676775144420655140),(875,1139511323186667668),(876,708129812284214559682131632150),(879,31133566493744191441780758),(885,8560320667435773526149),(888,810734804546076693),(889,287234733948715503540240941076),(890,262470492037476332793191841836),(892,2150158270771006118223683948429316),(894,125908578394281),(895,105015240130704),(896,8523301078498788278405),(897,126457663250599),(899,7379458821942680289296),(901,8560113505701406646407),(903,128104446869604),(905,127557845172278),(907,70125372288515545213771921),(908,12617969311018197114887),(909,12148039828),(910,98966516727829),(912,1026919681288339477),(916,16913072217),(917,1031423831812767891),(918,12617969311017995788313),(921,7969754636151019479173),(922,125907571761305),(923,210015244689470),(924,6752283041383941660825),(929,69823103940122639177228424),(936,725166961448943632),(939,38387453493358240134053920),(940,725163654659670032),(947,61149173540436318542184779785352290408),(950,139654017433777),(951,8486403092793753395252),(953,1035926878865449012),(955,1144039663100477509),(957,824258248953725061),(958,1031427681311695017),(959,227057674919998),(960,1540287703919812687),(961,6752319063033396625460),(963,1040457421158785193),(964,567036991036003969187728384052),(965,103366241173637),(971,8264848494286016135264),(978,1031427681043259561),(984,628928854548787547234030379077),(989,819734303528853558),(993,846777347407716521),(997,344402313252265481938918461655029602459784),(999,819740904289386517),(1001,1540287703919812681),(1002,1540287703315832911),(1003,6678405983748827086872),(1004,846776247090651269),(1005,69823140833611887920095368),(1006,1860035030454681622),(1007,3383639),(1008,2810185),(1009,1720444884832018494),(1010,35062649212482429607133204),(1011,8301940149613803806870),(1012,3383679),(1013,905316444572688532),(1014,9298019300196190748820),(1015,139100301541428),(1016,12080627764),(1017,8302007698110253547656),(1018,38218955984923233087393071814834290710),(1019,119303454654488),(1020,15100969012),(1021,12080382004),(1022,3137877),(1023,1040432130579153043),(1024,187472638828614),(1025,2892119),(1026,38387896273767752926953504),(1027,76776124422288495693996053),(1029,522470888994742292),(1030,1148518522240098454),(1031,3416405),(1032,2892117),(1033,194069708595270),(1034,29319698112933789444735008),(1035,1040432131384615062),(1036,210015244730423),(1037,4685936899572732657696),(1038,8523301094442847772822),(1039,75867068865325044331724948),(1040,135802303979668),(1041,977380085454143540),(1042,138554371571901),(1043,210015244574782),(1044,500954135271504611083361378598769813487648),(1045,104465887043719),(1046,1040435979809603750),(1047,3023207),(1048,69519986951419356649406564),(1049,15571026103),(1050,118760746180777),(1051,107598936367218867256721444),(1052,126034796807881184953172045),(1053,495231330711988501950377795636),(1054,13577375654783513657391),(1055,9076622340864785694855),(1056,103366240927891),(1057,127008961847393),(1058,135253420482713),(1059,1040457421293019305),(1060,99135754568064471178706952),(1061,60452526669359389095264328),(1062,119307279974472),(1063,55315034729921375739551892),(1064,287233524912201908171026235412),(1065,12581116358017210253344),(1066,8781695141206178586793),(1067,4056927610278043315432603974418454),(1068,135255031357609),(1069,6752219986040415748126),(1070,725165861937872926),(1071,127554691555464),(1072,557128332676257554183744577588),(1075,1040442026653720711),(1076,9371635123209427206198),(1079,17047494782),(1080,4686022487208985436191),(1081,193520556761117),(1082,1135034111033139225),(1083,86871619936289),(1084,3449175),(1085,210562383011862),(1086,210562383011910),(1087,3449161),(1088,257520847869472037016313266184),(1089,1585320401054597151),(1090,257520847869472037016447483912),(1092,1148548762434330850),(1093,9298226493818341236872),(1095,227055057428550),(1097,1932097572362125344),(1098,100617461989524),(1099,3579064714900315308061),(1103,3514711),(1104,135255501316249),(1105,1585320401054203921),(1109,1139511323186667653),(1110,1031427680908943508),(1111,1026930678283411508),(1112,1026930678417629238),(1113,2109610786955935926285395390889992),(1115,103366375415972),(1116,9076816013242425368754),(1117,1878064822194044948),(1118,7416352313389977116820),(1120,17114824800),(1121,1026924081684324520),(1122,981897982155882520),(1123,3023201),(1124,267426484136034849586005016608),(1125,12101519024299711209542),(1126,15301853284),(1127,287231408812321160862697234452),(1128,2924873),(1129,103366375415941),(1130,99517749108884),(1131,12215287833),(1132,3481929),(1133,9335097462319832473764),(1134,841869352861222924866036629524),(1135,210015244238899),(1137,2089056),(1138,29319698144468883111936022),(1139,63475173286816934754680979),(1140,210015244730399),(1141,855784546461016217),(1142,8523404687681248616600),(1144,210015244730471),(1145,3137895),(1146,139650795937950),(1147,127008962560166),(1148,86871620378757),(1149,1531279404549349396),(1150,4280059004650684334100),(1152,272378244514519284621179666454),(1153,841868142127126952720231464980),(1154,1107994922022486151),(1155,139654017376430),(1157,15503990985),(1158,1855543526596149296),(1159,7969898751339095335045),(1160,846776246755106969),(1161,210015244574751),(1162,139099496235048),(1163,124807187701924),(1164,124806717800596),(1165,9076838516396282527879),(1167,1031423832416747653),(1169,13208364209916567396390),(1170,1040435979809628310),(1171,210562315763734),(1172,4685936899572732600352),(1173,4685936898472415592479),(1176,6494006103054195196039),(1178,85772108734599),(1179,792726454291046533),(1180,197370860912702),(1181,4685936913317500534822),(1182,188022327418902),(1183,15100739608),(1184,6235715653377287422097),(1185,7969930299079092404295),(1186,1148518522240098457),(1188,1135007172259405847),(1189,8486322015906839584791),(1190,138553767559237),(1191,104465887043734),(1192,188022998622278),(1193,15053020599039849799746),(1194,13577299091390624038989),(1195,12544308441011691651140),(1196,1585320401255989280),(1198,1720444884026318879),(1200,1657454962383061072),(1204,628950011488757323055085109350),(1205,13134604256868827963428),(1206,1139542110049312935),(1207,13208337187768711176199),(1209,25636626539),(1210,47525620711666919788909576546628583442),(1211,13134604256868827963460),(1212,119860593524822),(1214,8560329674634894049415),(1215,210022760964218),(1217,8412562074958963245224),(1218,6936696433977169379421),(1219,12617949347),(1220,76473118411324069437014148),(1221,4280081522645130256404),(1222,7261974179330826700152283356323872),(1223,99139259480963673854910532),(1224,8560329682331811217544),(1226,14631461015),(1227,1540279456911253535),(1228,135255434133673),(1229,1657385142991847465),(1230,7969898763983680381063),(1231,7969898751338826858641),(1233,1040432131183132807),(1234,3579064714900516626454),(1235,74356907723996135383269511),(1237,3579082729849721454614),(1242,1860043277463117897)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2566788,get4 s2566788 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2566788 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1442404c33d070d 0x9043174863918e 0x21962a082b9041a 0x21ae36980d10d65) (w 0x31c154858d10d2 0x1ac40c587b290db 0xfdc4a6884510b2 0x216c3de851908e6)) (q (w 0x7a415c83010ad6 0x1ae436b884f05de 0xa1c150853d0ab6 0x62e06388950382) (w 0x44c086857b0bfd 0x1ef44a68472910f 0x224628c857b111b 0x20ac00c81150d69))) (q (q (w 0x15ac2e0830101a2 0x2164443889111d2 0x22540e781c10ab6 0x187444f866f0316) (w 0x101c307862d0fbe 0x1ae42b2858d01e6 0x1eca2e0c0c70a7a 0x1b92443c6d110e6)) (q (w 0x62448c6b510e6 0x44c086865910e6 0x1b1c06886a69133 0x220c282832a9137) (w 0x224444c889b10ee 0xae418083190ada 0x1704443863103d2 0x18b430e866f0316)))) (q (q (q (w 0x183c3ef889f0456 0xb9407984070c2e 0x2254150858d039e 0x31c35c82870a7a) (w 0x14163fc818b8aca 0x1d1436d83e11105 0x170629e88450222 0x4540cf81730cb5)) (q (w 0xc2c1878974910f 0x1f401c88870db6 0x19f437c87450b52 0x10e41f083dd12a6) (w 0x17ec22e88a312b2 0x32406981991356 0x187433785c10d36 0x185c3ef889f0b62))) (q (q (w 0x1d0406380f3080e 0x22022d4c75302a2 0x15c0cd88851076 0x6744a0812f0cfa) (w 0x8c42445c18e8a 0x188406f887f003a 0x1b6c0c78883018a 0x21143a283e10b82)) (q (w 0x54429e80c7023a 0x152425e874c8047 0x1d243a2842902aa 0x1706135890682ab) (w 0x20741708507056e 0x47c20145fb83e2 0x47e44f8625080e 0x47c337863d0899))))) (q (q (q (q (w 0x6640aa85fb0e9a 0x1d242d480230d36 0x159406386b90a0a 0xfe2011c18b0a7a) (w 0x10c440788451076 0x21cc22081970c3e 0x1af438e87f90e92 0x8e0c5853d0046)) (q (w 0x7a415c831b0fa1 0x1b5c29e82a105de 0x30419c4155850e 0x7c40c5c46b0a62) (w 0x1784317882b0572 0x23540e7886d06f2 0x156c0aa853d112a 0x8c3f880c7050e))) (q (q (w 0x17e2011c0c70d72 0x14f42bd88a1040a 0x19bc2b54205912a 0xc6e2038301113e) (w 0xc6418a82ef0f85 0x21cc22082d08a0b 0xf1428c86d485a3 0x184408684dc8b53)) (q (w 0x1ae444a82ef039e 0xaa407483a30156 0x16a2310c53d050e 0x23a4187856d085a) (w 0x19bc195816b02de 0x227c11585b10c5a 0x16540c486170c1e 0x1ef43c2885b11fa)))) (q (q (q (w 0x7a415c83010d62 0x70417282ef049a 0x1b5c44a82a1109e 0x14f414386b90ab6) (w 0x174408c45a98c42 0x7a415c850504ba 0x174629e828705de 0x39417c829d0e3e)) (q (w 0x14c40f484d28dab 0x6fc2ff83390572 0xea2269c117062a 0x14642a684f309e2) (w 0x1f0e474830f0ada 0x183c44f862d0cde 0x6c43548693080e 0xf5c137813e8ff3))) (q (q (w 0xcf426383870426 0xd2c42886e109de 0x207637386e908ce 0x1664062809d0129) (w 0xcbc1d3838f073a 0x15b42168257078a 0x48c0b5816f07fe 0x16842d8880f0cde)) (q (w 0x165430b860f113e 0x1d0a04ac18911fa 0x1bfc3b6839106ae 0x84c24d857b0852) (w 0x207404ec4bd0a92 0xc043fc80950dda 0x20ac0f78905008e 0x72426981190072)))))) (q (q (q (q (q (w 0x22dc3d289870382 0x16a407280ed0daa 0x14f4143802301e6 0x134e2b2862102a2) (w 0xc8429181bf1171 0x163428280e501da 0x184415e81bb03de 0xa1c2b284d3129e)) (q (w 0x1ae40aa44d38a7a 0x39414e85d082ab 0x14c40f482c48a47 0x18040df83390572) (w 0x15f2162c117062a 0x16661a5879b10b2 0x15f442888590eed 0x1f1c25e849d08ca))) (q (q (w 0x23f22ccc7bf0b32 0xb7405180a1130a 0xe1c10986190dfe 0x21443cd833d098e) (w 0x2860e084670696 0x1664050809d0f8d 0x2414023862f0f7e 0xb1408c882b03de)) (q (w 0x22dc3d281c10392 0x39429e82870a46 0x135a04ec0f301da 0x2743918011063a) (w 0x7242f040118a7a 0x7bc1778601116e 0x4430882bd0376 0x134c0aa80e501da)))) (q (q (q (w 0x14f414380230c42 0x640c386588023 0x434089820507de 0x27644a81cf0222) (w 0x286235855d0a61 0xa1c150855b0a7a 0x23b41c0836e8147 0x1524109849b0af6)) (q (w 0x3040518155897a 0xfca051c53d0232 0x7c09d83c5065e 0x5ac0b783ff0ada) (w 0x16c4407866f0246 0x185c307889f0b42 0x23f42ca8443087a 0x12f440e8189012a))) (q (q (w 0xe448280470426 0x18643fc844f0146 0xc543f682d70c62 0x3cc29e8301056a) (w 0xa1c46a82a10ab6 0x4404e88950382 0x207c0c5401f8046 0xae404ec1e903e2)) (q (w 0xa840e7801f1056 0x14f4143855b112a 0xef42bd800c803f 0xe7c1c9839905a2) (w 0x44c075800d8032 0x6b418a4019816e 0x155c3cc40a3856a 0x1f1416887b310b2))))) (q (q (q (q (w 0x7a40f886310da2 0x23e405182b903be 0x2dc00c80ef11a6 0x14f41438023003e) (w 0x3ba00cc0f30022 0x8bc38d84d70bbe 0x6400a800b0452 0x662b280110a7a)) (q (w 0x3607580e30019 0x1ecc42c893b0f31 0x14f436887c505a2 0x2ec22c8530803f) (w 0x1e9407781c908d6 0x7c31888d3116e 0x6ec0f7858d001a 0x184415e830103be))) (q (q (w 0x159400c8817129e 0x4429e82870046 0x6fc19c8530801b 0x21a4086811306f2) (w 0x28200cc2870552 0x3040aa853d050e 0x18c430c8601089e 0xae42fc82d70c5e)) (q (w 0xa1c46a82a10ab6 0x14f444a81cf0032 0xa842ad853d013a 0x6644a81cf050e) (w 0x131c3e3834b0f35 0x18643df8213097a 0x7bc02382d70c5e 0x23540e080191056)))) (q (q (q (w 0x1ae42ad88950542 0x21943004019850e 0x2dc14380eb024a 0x28c08c401f853a) (w 0x7e05b801f01de 0x22dc30081c90c5d 0xa1c15c801f11a6 0x230200fc0b70a7a)) (q (w 0x26aa04ec7e50882 0x21643d980a18882 0x1f140c8809d0f32 0x5a43e8865f0bb2) (w 0x18c42ff80eb11f2 0x2dc079853d0552 0x6400f81f103d2 0x7e008800d0046))) (q (q (w 0x6fc19c864b0bfd 0xa1c00f88d30c02 0x440068019016e 0x44c077401f8046) (w 0xbfa04ec0b7000e 0x8bc39189870aee 0x6404e801f0446 0x6600680110046)) (q (w 0x7e15086310fd9 0x152410a83830851 0x28e26185790906 0x1bb43cc80f70dbd) (w 0x49635887c50f7a 0x28c235856f0a61 0xa1c07180bb0fa2 0x7bc2ff413b8a7a))))))) (q (q (q (q (q (q (w 0xc740924155857a 0x85426184c70fa2 0x4ec0aa80eb0052 0x18c411982410496) (w 0x77c40b829d05ae 0x184415e81bb003e 0x496143894f0a7a 0x13411982090c01)) (q (w 0x22dc3d281c908d6 0x7bc00f812511a6 0x253c30882bd0376 0x440068019102e) (w 0x5ba006c2870a7a 0x16842d881230076 0x62404a84070c2e 0xc0437b83150db6))) (q (q (w 0x6617d87528023 0x21843a289a50e91 0x4436d869b108a 0x14f437b8019062a) (w 0x18ba008c0f302a2 0x1bdc00887550032 0x19ea008c023001a 0x1b6c3a4874d0616)) (q (w 0x44c4308745036e 0xee29e88450222 0x180c26181d311b9 0x1dbc3fa87dd0e96) (w 0x200c45141238e8a 0x9e40cc867d080e 0x131c42c802b0e92 0xc2c04a41258246)))) (q (q (q (w 0x3cc01c81170db6 0x4963b98124812b 0x12f421782610055 0x25432d8125824a) (w 0x8c119803b0d36 0x544006853d0dee 0xa34147852d01e6 0x1dcc3fa87448277)) (q (w 0x172425e84c70e96 0x4ec1228241041e 0x34079853d0572 0xbcc3a9413b8022) (w 0x1bdc09d815583d2 0x15dc17e413b801a 0x14f415c828d0032 0x4409d875502aa))) (q (q (w 0x1d2a008c00d0dee 0x6626184c710ae 0x63c11d82730655 0xe5c1ce86f50e96) (w 0x13c427985190856 0xc3c1d384ed0ee6 0x19bc1ff856d0ad6 0x227c115880f0c5a)) (q (w 0x23f420386170c1e 0x2340af413b8e82 0xc540ba81710cb6 0x4ec36d8117022a) (w 0x3437b80230602 0x4600880f302a2 0x198a046c52d0249 0x1dcc0914125898e))))) (q (q (q (q (w 0x8cc0e58125036e 0x1a6c04a865b011a 0x14b4147828d0076 0x1bdc01180110572) (w 0x3cc0a8800d0a7a 0x8b2008c00d0fe2 0x184c44f863b0cde 0x1fc40798407011b)) (q (w 0x440ef81f10e9a 0x17433e4011801a 0x494137827b0e8a 0x1a6c07881cb126e) (w 0x4ec36d8111062a 0x3cc37b80230602 0x48a02ec00d016e 0xec0788031024a))) (q (q (w 0x1dcc02e82b90a5a 0x3cc0a8853d0e9a 0x340118011016e 0x10a401887008077) (w 0x1524093857b01e2 0x14f43a9803b097a 0x1fc400880b7001a 0x2342ca403b801a)) (q (w 0x39c3f8869b0e9a 0x77c0f781f10cb6 0x3cc00880b70076 0x6741324011801a) (w 0x12e02582128077 0x12f421785c10d41 0x14f415e852d056e 0xf5c38b867c80bb)))) (q (q (q (w 0xcf41ac845d1146 0x1a6c1ff84030332 0x211440788790c4a 0x19a4335866f098e) (w 0x23633d88270e8a 0x23404ac57b0e91 0x1d343a983010a7a 0x34011856500ba)) (q (w 0x10ba078c011056e 0x3c43f841238ae2 0x109c1aa40f1801a 0x168c11a86f48277) (w 0xc041848303087e 0x66404689ab0682 0xd842bd869b0e92 0x155c48085491046))) (q (q (w 0x14f437b87410032 0x77c3a987730e9a 0x3c40f880230022 0x25443a44019801a) (w 0x123c31e889f0af6 0x1dcc3a681df0ede 0x6c2c4415583e2 0xa3c11a865b03f6)) (q (w 0x23418082bb0b46 0x1a6c3a480f501f2 0x640aa884510b2 0x1bdc3a080230ea6) (w 0x1d340f780110a7a 0x1fc400680f103e2 0x18141934011801a 0x1af416887fa8033)))))) (q (q (q (q (q (w 0x36011800d0022 0x131c3c7857b0e51 0x103c206853d0a92 0x1aba006c00d0822) (w 0xbe438f40118ab6 0x6e0e887a50ba2 0x15ec37388710f55 0x6c3de85eb022e)) (q (w 0x54400880ed01ca 0xbbc3d282488047 0x184415e81bb03de 0x18840088023011b) (w 0x8e29e828702a2 0x20c2076c57b0f79 0x77c0f481f10aae 0x228405b80ef074a))) (q (q (w 0x14f407684c30ab6 0x65c4d540ed81e6 0x14cc36487ab0882 0x1524093842881e3) (w 0x3b407884c30ab6 0x3b6299853d01e6 0x123431d866d0fc5 0xc0441881df06ba)) (q (w 0x205c4a78611057a 0xa1c28b802301da 0x8e28a85330a7a 0x98c1968679037d) (w 0x15ec2b0842908fe 0x130c0e887a50a92 0x14f401187910f32 0xc6c41540238a66)))) (q (q (q (w 0x394079801b0492 0x4404681510022 0x4629e828702a2 0xe940f486310af9) (w 0x1e9405b80ef0016 0x159407980f10ab6 0x20c40ef8654811b 0x253c30882bd0602)) (q (w 0x2114008808d102e 0x145c01184c710b2 0x1454299853d050e 0x8e2bc886e8023) (w 0xe441f58371070d 0x18c4120827f09d6 0x7a40f882150406 0x2c1d280770066))) (q (q (w 0x6c214809d01de 0x1e942a480b7024e 0x2334261855b03a2 0x28a005c0230a7a) (w 0x9041258215025a 0x18c417782ff0fa2 0x7443d2854905ae 0x6ec46684c30ab6)) (q (w 0x2c4a78611057a 0x44005c53d050e 0x130c3c840118a66 0x104429e8549106a) (w 0x462998011081a 0x23c42b388430e99 0x8e0e688da8037 0xaf415b83150a5a))))) (q (q (q (q (w 0x122c07b81df0db6 0x21143a687730d36 0xd643c480f3108e 0x21e431c8403080e) (w 0x1d243aa801b0cd6 0x1524206857b0aee 0x1d4c3a5853d0986 0x145c29980110dee)) (q (w 0x2142006c00d0a2a 0xa7c15081c1018e 0x2360cd81b28023 0xffa051c3590479) (w 0xf1c4078719076a 0xcac2ed85dd0fbe 0xf8442940ed860a 0x20e41e040f18a8a))) (q (q (w 0x190422d84310c3e 0x65c220830510e6 0x18b41a383c081eb 0x187c28c858b101e) (w 0x116c218856b01b2 0xc1416888730c82 0x4f20aac1970882 0x5ac2b68273078a)) (q (w 0x16c4337832b02de 0x101c30b889f0456 0x694047413d830a 0x167a0afc2f901d2) (w 0x13c427982af03ce 0x5c62b688df104e 0x17ca032c065012d 0x244204bc3c706b6)))) (q (q (q (w 0x236c119417585f2 0x62625f897c830f 0x18c43be8917030d 0x61e108821504b6) (w 0x62e0e8807f098a 0x1fca085c10b0c85 0x1f7c4cb86ed021e 0xffc2ff860300d2)) (q (w 0x64606380e301d6 0x6b62778939064d 0x1f140d9c30506ba 0xa8c2928549097a) (w 0x1e644a687d10322 0x79e212857908da 0x14ec3cc84170f89 0x4e4079820b0a92))) (q (q (w 0x10940d380e90266 0xeec2ce41a78382 0x6142d741a38346 0x68c37689490626) (w 0x25343e886d10322 0x79c0e781a70f32 0x3421285790ed2 0x343b4419188da)) (q (w 0x12f427b88888347 0xe3c2f1858a834f 0x1a42ff41e78faa 0x15942be420380e6) (w 0x1a7c0108180840b 0x18b43ef83ff08e6 0xddc2f885ef101e 0xbba010c46706ba)))))))) (q (q (q (q (q (q (q (w 0x6061538919034e 0xbbc11982890155 0x22341ac82068413 0x69c0f6846502fe) (w 0x6040e081c90412 0xf8401087c5097a 0x54407482050fa2 0x25343cc871f055a)) (q (w 0x5ea0bfc7b308da 0x203c30f81818882 0x1b440d3c4410a8a 0x68c3cc87b302fe) (w 0x1b9a0bfc00d0322 0xec427541918776 0x2464240847f0496 0x81e0e884c3115a))) (q (q (w 0xa9a105c1af08fd 0x90a111c0e905de 0x8a626188a10a42 0x18d424684650485) (w 0x1ecc22083fd0c06 0x12e43e2835d0452 0x81c06380eb0bfe 0x77c12d82230da2)) (q (w 0xcb410182150422 0x1e643de84c303a2 0x18f20bfc17f0e3e 0xd7424682238b26) (w 0x3ac2ff84b90f8a 0x80c10881df040e 0x1ef426181d1065a 0x5fc28b85330f32)))) (q (q (q (w 0x80e1ab838c82ff 0x7f2009c0130af9 0xa8c12d838900a6 0x1fc26381410422) (w 0x211429d8525084e 0xe441e48202840f 0xcf41c64203875a 0x119c3d9885108c6)) (q (w 0x1ef43e2853305a2 0x102c09b80c70da2 0xeb4101837100a2 0x4c10381c1039e) (w 0x149429c853b0486 0x211403f84270a42 0x4e006817f098e 0x1d8c3af81970b59))) (q (q (w 0x1eb20bfc75b0d7e 0x3c20d9c78f0366 0x1b2c114c441032e 0x184c31d8326845f) (w 0x8ee117835d0fa6 0xc14320845b104d 0x1b0c3c98441032e 0xab40bf81b30476)) (q (w 0x1afc114875e82ff 0x15dc3da41b38eb6 0x9162bb86d28477 0x20042a242738882) (w 0x9ce117835d04e6 0x9cc157c5770f35 0x5d425e817f0476 0x1a40db42b58af6))))) (q (q (q (q (w 0x1e6a162c1ed0422 0x5fc11dc23b04e6 0x15ec15a8577058a 0x246415186310a4a) (w 0x9ce0ba871b054e 0x661ae801907fd 0x14cc3ad87631162 0x6fc3b68496856b)) (q (w 0x8440f983370732 0x1524096885f042a 0x38c0ba817f097a 0x5fa16ec56501d6) (w 0xb760ba82dd0a76 0xdda117c22f0f59 0xbf6313846f09fa 0x16ec117846706ba))) (q (q (w 0x180c303863511b2 0xabc299834307fe 0x7cc30042ff818e 0x152409685770422) (w 0x38c0ba82ff097a 0x14ec11d42ff81d6 0x15ec16e82ff0a72 0x1eda11dc17504e6)) (q (w 0x1f7c3e9870f058a 0x65c1f0845f0c3a 0x14942bd87ab0882 0xa9c48c82a30c62) (w 0x5d436487110f22 0x1c3c4be87b684e7 0xb764da861c858b 0x11041f0819708be)))) (q (q (q (w 0x5d4364857b0f56 0x3ac2f58069058a 0x8ec3c8827301c6 0x11cc46888ca8477) (w 0x9ce299846706ba 0xbfe13080690425 0x7b42968499036e 0xc0e17c82090156)) (q (w 0x9cc3b184bd0366 0x1d6c458875f07c2 0x60c06242738af6 0x4c609882ab1296) (w 0x18b42e184df08e9 0x190430f861d087e 0x1a1c0cd88a301e2 0x4c42a3821304f2))) (q (q (w 0xd0c29982ad060a 0x3c60f5806907c2 0x193c07885770f8d 0xbe410480ab0516) (w 0x7040dc87ad045e 0x18aa078c1cf0392 0x119c1ae8473111e 0x3c4098c3430a66)) (q (w 0x3c60e08013001a 0x153c2a687d50751 0x19ac2fb862d10f2 0x15b412682810cd2) (w 0xc1417c82090156 0x6e4156817f09de 0x119c29981c90382 0x14cc304847282ff)))))) (q (q (q (q (q (w 0x9cc0bf82ae83d7 0x8ec0dc81c10392 0x15ec07887930af6 0x6e40e081c904e6) (w 0x3c600680130476 0x12f40e481b90605 0xf1c38c847c82ff 0x2144239862b0fbe)) (q (w 0x6dc32c84650162 0x1a12104c3430a66 0x9bc13c80ed032a 0x10f410480690426) (w 0x3b61a184bd0a66 0x6562b484ed0931 0x180c28c84650fd2 0x160c076854503d6))) (q (q (w 0x6e417282f10c62 0xd0c0e781c90382 0x1ed4182817f0d8e 0x3b62bd84bd0aee) (w 0x10ba0f5c2610425 0x8cc2c1865905fe 0x3b415082890516 0x15ec0e781c90372)) (q (w 0x20442a240ed897a 0x170c32485128413 0x263a117c62b0c5a 0x11942e1849d0bde) (w 0x8bc23a847309be 0x14cc21f843b060a 0x5ea155c3e10686 0xc0e2a282ff9022)))) (q (q (q (w 0x8a436942ab8556 0xbc42c182aa8637 0x1272155c1c90382 0x160c13084f90096) (w 0x14b414480bd0466 0x3b418d82ab0542 0x12f42bb81c90372 0x4140aa404b82fe)) (q (w 0x65c16889ab019a 0x1b0c3c7879b0882 0x3c42bb817f0096 0x6e4156857b04e6) (w 0x4c11d81c90382 0x1eb2025c533001a 0x4c4365857b034e 0x208417c853b0382))) (q (q (w 0x15ec3c740ed8026 0x3341b1858a81e3 0xb4407a843101b2 0x1b0c0788441032e) (w 0x3b43ad87930f36 0x14e429d882105f2 0x4c11d82ad0096 0x1eb2025c533001a)) (q (w 0x652076c6cb0302 0x1ed432c830503e6 0xc6c4bf80bc81eb 0x187c07684bd01ea) (w 0x1194301880f0fd2 0xd2c42883ff0a32 0x1e3a07ac5330686 0x3d4098c6c305a2))))) (q (q (q (q (w 0x15ec29982730aee 0x1b2c16887ac81eb 0x4c429d85330696 0x3a4071857b01ea) (w 0x6e4299804b018e 0x8ec0e781c90382 0x642025c00d0026 0x19ec2d683130306)) (q (w 0xa2c3db87bf0bd6 0xbe4055817f0aee 0x15ec3d58791039e 0x4c6409817a81eb) (w 0xd141fd87370769 0x190407f880f0fd2 0x65c4d5861f0c3a 0xd7c466817b060a))) (q (q (w 0x606220813106b6 0x60436480e901e9 0x3d63c8857b0f56 0x1b242bd851b0f55) (w 0x1edc1ae882105f2 0x110409841818a76 0x3a4364857b0f56 0x14ec3db835d0302)) (q (w 0x12c3c8876101ea 0x4c00682ad0476 0x24642b0847e8097 0x217c0c34181854e) (w 0x6fc4c4418783a2 0xcb40c3807300d2 0x4c02584c303a2 0x191c2f2838c8097)))) (q (q (q (w 0x13bc4288635067a 0x1eb43da8467064e 0xc9c36541918a66 0x10c430984410c76) (w 0xf5c41441958806 0x203c1c6864d0c3e 0x21441fe833d0c0e 0x1f1c36984670882)) (q (w 0x15ec2998191032a 0x1eac44b86c88323 0x3a414e81830322 0x102c09b826f018e) (w 0xdc402980510426 0x73c1d6820306b2 0x61c103857b0382 0x87428f85250a72))) (q (q (w 0x131c422807f084e 0x4e00680130096 0xc9a025c0731095 0x119c239862b0c6a) (w 0xcf43e885330f8a 0x4dc2638463071a 0x1443de87b300fe 0xeb4101835906e2)) (q (w 0x90c10381c1039e 0x1fc29085390a76 0x103439484c7108a 0xb2c2884191881e) (w 0x18b4323826f08e6 0x14c31b86350426 0x80c1ac8371064e 0x14cc23384ef075a))))))) (q (q (q (q (q (q (w 0x1ed43d681c1039e 0x61c2bd82070f56 0x3c4263807f043a 0x103c20881910aee) (w 0x4e0068013081a 0x6629983430031 0x14e0f68279041d 0x1da40c8c2c90d61)) (q (w 0x6e6009800d034f 0x1c4a11dc5330de5 0xad2139c763097a 0x12142d6837b0242) (w 0x1d7c2bb876b04e6 0xd0c34e857b0852 0xa7629d89988243 0x10fc069835f0df1))) (q (q (w 0x255c1ff837709fe 0x184c40788d90a8a 0x3ec1f084070c1e 0xd0c29987ad0d56) (w 0xf840ab80208557 0x1acc00c85ad0262 0xd741a185330d4e 0x236431d82fc8033)) (q (w 0x1cb430786130c5a 0xaac233835d0032 0x15ec2148577053a 0x3415683430242) (w 0x6629981b90026 0xea426f82370a19 0x166c0f1830d0622 0x1934337848b104e)))) (q (q (q (w 0xd8431688390c76 0x10143078613113e 0x1e4c2778467080e 0x10a42bb829d0f36) (w 0x1d6c35180fb0af6 0x3415685330032 0x101200cc1b90026 0x13bc1ae80b90a32)) (q (w 0x15dc14e87bf0f6e 0x1aa407d857b0852 0x6e400c87910ec2 0x6ba00cc013001a) (w 0x86240847f0066 0xce29085250546 0x1524214857b034d 0x6426181d10066))) (q (q (w 0x1da200cc013001a 0x1ac4164800d0af6 0x622090c0130af6 0x4c358413180da) (w 0x25b4130820e82af 0x246415380bd0c62 0x55408289aa8313 0x14cc22080cd032e)) (q (w 0x69e130850282ab 0xa2c05e82330b06 0xbe4150852d0512 0x6240e481550d22) (w 0x2f634b84c7018e 0xf2c1c883570fb5 0xdac24d82610eda 0x6be03681f310ce))))) (q (q (q (q (w 0x6bc32b87d71081 0x78e34882f90fb2 0x14cc26380bd05a2 0x116a05ec5650d52) (w 0x17dc239854d07ee 0xa0441386690c5a 0xbe415382a10382 0x14cc06381550d22)) (q (w 0x79a0aac30508ce 0x101c21d834901fe 0x20e443c83fd07fe 0x209c334866b101e) (w 0x1aa4299830502aa 0x1aca05ec0bd0d56 0x1a9c0ab80bd0aee 0x4c00682ad0d3a))) (q (q (w 0x8ca05ec1210032 0xa8415382890392 0x68a0abc2ef02ab 0x1d7a0d1c0bd0592) (w 0x5b411641e78592 0xe40d785890ec6 0x52c0ab8643049a 0x7fc3e782f90fb2)) (q (w 0x1c6c2b284c7055a 0x19bc31e82c9018e 0x32406981e7023e 0x52c0d7865882db) (w 0x6ba11bc2f90fb2 0xd6412a4261898e 0xf5c2cf83870b72 0xffc22e898d067a)))) (q (q (q (w 0x1f7c407863b0c3a 0x170a12ac60f0c26 0x214430181c703f6 0x1a542e3834907fe) (w 0xd0421f82550f02 0x165c23381990a66 0xe403682610ec6 0xbe43ec814b0c86)) (q (w 0x1d8429982d10d7e 0x159426382ad03fe 0x5b40f382c90332 0xe4164876a8073) (w 0x48405e81a30aee 0xe600c8013001a 0x120423f834d1049 0x131c42c85210c66))) (q (q (w 0xca416840bd83a2 0x31c3eb86a710e6 0x1a7435986570e56 0xbb439583348243) (w 0x39435f416d8e36 0x11e2072c2c90c86 0x56c1fd80850106 0x187c07c85ab101e)) (q (w 0x19fc43989ab0c52 0x20e2208199055a 0xb9404180fb1355 0x3bc058828b053e) (w 0x66407281510882 0x4840f3816d018e 0x1b403b807d0af6 0x7440dc81870aee)))))) (q (q (q (q (q (w 0xdcc263803908da 0x66009800d0032 0x104c207893f0d4d 0x1d4c009c0130032) (w 0x5c2041c57b0033 0xf8418288cb06be 0x203c46c866f0a8a 0x183c309889f0baa)) (q (w 0xab40ff84070c2e 0x1d143a5800d0e7e 0x21600980830e92 0x2504440819b0cf9) (w 0xea200ec0c7003a 0x86410b81c70a32 0x180c3f485c31032 0x167c2c5801d1206))) (q (q (w 0x3fc07988af0a66 0x21408186db020a 0x1d141f0843b045e 0x20c3a4843f060a) (w 0xab4009874b0e7e 0x17bc27f401d801a 0x741814085878e 0x1a6c0418749010a)) (q (w 0x4c45787450e96 0x7600980190fde 0xd6407983890269 0x19ac43c8951080e) (w 0x1d343aa8305104e 0x1fc213821d0aee 0x3439f801d098e 0x1a6c04187490032)))) (q (q (q (w 0x13b411c401d8026 0x1dbc21f843b0676 0x193430e837702f6 0x11b430987df11b2) (w 0x2163a2808507c2 0xa140d082770cf9 0xf4c1ea83050a5e 0x1b6c0f684ed09f6)) (q (w 0x3cc08188f70676 0x254420383590ede 0x3fe3aa87450e7e 0x5463a687730c29) (w 0xcec0be84ed12c1 0x6c28c815102b7 0x18ec326866f067a 0x3fc309889f010a))) (q (q (w 0x1d141f082ad0eaa 0x4dc0ce86da810b 0x21cc07981030d7a 0x19bc43c8625080e) (w 0x1d3418288270cd6 0x21403f8427043a 0x1a6c00e85770eaa 0x1d2400c800d0e7e)) (q (w 0x4c46b80130106 0x103c3fd4019801a 0x20f2009c0130032 0x21643cc401984e2) (w 0xa743e284ef05aa 0x1f4416187690a7a 0x17200ec013084a 0xd84202408383e2))))) (q (q (q (q (w 0x3fe16786b0810b 0x1ef42bc8013003a 0x1ca441a8492803b 0x76009801d081a) (w 0x11a40a8c1f1036d 0xc542d141718a7a 0x20cc21280fe8347 0x6e600984930986)) (q (w 0x2e428c82230c29 0x720e3c4ef06ba 0x1484240401d8372 0x42a0dcc1d3069e) (w 0x22f435f410b821e 0x48c15b410f8eb6 0x79e0f882e10247 0x1bd210bc1a50fd5))) (q (q (w 0x241419b421984ae 0x8e642287988447 0x95629b80db05a1 0x1a3212bc01d0af9) (w 0xf841f38799042e 0x1f7c073861d08ba 0x63c1d984070da2 0x44408686ed09ba)) (q (w 0x79a10bc2a901e6 0x220c0594271897a 0x188c1ff840912de 0x236440787df0c6a) (w 0xd7446585f10bde 0x119c29b834307c2 0x9c43e282390503 0xaa429e8257042e)))) (q (q (q (w 0x1ef400e87b30026 0x66c4424239823a 0x13fc3f0840684af 0x4a144c0010b3e) (w 0x8e43b482a38586 0x1ac416780128473 0x5c437442398472 0x14f442281110226)) (q (w 0xad60ce82308557 0xcd41d880731115 0x14b4147848108fe 0xb7444142cb8cf2) (w 0x734165880d0dda 0x130c2be804d07c2 0x1cd43cc871f0f66 0x1f140f38082809b))) (q (q (w 0x130c0098217009a 0x3fc00e87b30472 0x13600984930026 0x74026840f0f65) (w 0xf842e987d2803b 0x4bc3f58706809b 0x1f4c28c841c81ff 0x2e627780b906ba)) (q (w 0x227c31d866f0899 0x14f40a841e78c26 0x43408985fc82a3 0x8e618b8618842f) (w 0x84a0dbc53b036d 0xb2e0f886a10702 0xb5645188030b29 0xb761b1836107e5))))))))) (q (q (q (q (q (q (q (q (w 0x19bc239851911d1 0x183c44f81c10c5a 0x3cc095893d1322 0xc042e642fd8686) (w 0x123c28c81df0fc6 0xd7431a87e90c2a 0x9ec106430d89de 0xc4603c8739039a)) (q (w 0xc4e1ae81e70805 0xe5c065826b056d 0x9442da42b783e2 0x8b4042859b06c6) (w 0x13bc41c8327104e 0x4c29b81ff08ce 0x19bc309863b0c1e 0x8a042c407113e))) (q (q (w 0x7162b181c50a4e 0x9461ae887d104d 0xc5e13d82790465 0xc6e0b4811109a9) (w 0xa241bf803d06ed 0xf61a1854507c6 0x228a000c0010b3d 0x11243e5418d831a)) (q (w 0xca613b881a8513 0x6e20acc1590db1 0x7343d541b9898a 0xffc2a38343042a) (w 0x68413d831b026e 0x191c1f2868500f2 0x1eb418684ef0c06 0x211404181a30f1e)))) (q (q (q (w 0x1ed438685370222 0x5c43d5430d8a7a 0x20c14e82fd0226 0xc2c12887ad097a) (w 0xc3442286e50f1e 0x94629e87b50a6e 0x4c12882cf0d4d 0x94600e857b0aee)) (q (w 0x94417ec2c30ebd 0x94600e857b0026 0x25043c9803d0d0d 0x15dc00981110106) (w 0x203c0638251003a 0x101c30988d90c1e 0x1aac214829c807b 0x6c400e857b007a))) (q (q (w 0xda43b68506807b 0xd418a87670572 0x195c03b87010396 0x7c424f81150a06) (w 0x211434b86ab0106 0xa442368085007a 0x6c400e85770026 0x14f420386130c9a)) (q (w 0x2160cd88a2807b 0x11344a080830d0d 0x19bc309863b0222 0x4540d3430d913e) (w 0x20c0f883970196 0x77c3758656834f 0x79c1168117022a 0x10a403e81a70d56))))) (q (q (q (q (w 0x1c8433984c31066 0x4c148803d061a 0x31c00e85770af6 0x227c33786130c76) (w 0x119414a403d880e 0xaac1fb81510dce 0x99405c817b0dd2 0x1e40d286e1025e)) (q (w 0x1a4c35a8677108a 0x1874307853d007a 0x4c06d84070fbe 0x5ca01ec251018e) (w 0x43c085817b0872 0x1b7403c81a11282 0x19fc37d869d0d7e 0xa4c0128085007a))) (q (q (w 0x36c0638251003a 0x101c3ef861d0026 0xc3430e8084807b 0x2cc02184030fbe) (w 0x1ba2087c0c702d2 0x5ee37080b90106 0x5ea0d3c2930049 0x3cc29e810f108a)) (q (w 0x1b744a0867e821f 0x21407980c7021e 0x10c20187df0c3a 0x20c06b410f8166) (w 0x19bc116810f0d56 0x100c309889f0c76 0x69c05980430082 0x94400e85770522)))) (q (q (q (w 0xf601e80f30026 0x2e41a182ab0dcd 0x862020c1110dc2 0xba40b7856d07ba) (w 0x9418580c5061e 0x1c3c38540b3831e 0x3841a1827b0c9e 0x1b2c3c98687056a)) (q (w 0x6f418681a30106 0x211402081e702f6 0xa7435540418a7a 0x43e35184290172) (w 0x26440ef822d0d55 0x1c40b98031024a 0x1a5c08b81150cae 0x1aaa038c4c7033e))) (q (q (w 0x43c03885fb03ce 0x10434886930ce6 0x227c33786130c76 0x42c07381728083) (w 0x1d8a038c0790df6 0x22c405c83e102b6 0x1d44038813b0eb6 0x1a7435f86dd0cfe)) (q (w 0x15ec04280b30082 0x10e40d8801d0aee 0x23f421d843f0882 0x193430b85b104a2) (w 0x19bc3ef861d0c26 0x203c1ff833d113e 0x4c29b84070c1e 0xeac4424041807a)))))) (q (q (q (q (q (w 0x66c05888810682 0x4bc343864f00ae 0x4c29b89410076 0x15dc041879304a2) (w 0x67429e801d108a 0x8fc33c4071856a 0x1a409b85470e16 0x1c4070864f0167)) (q (w 0x1e4c0ce82b507c2 0x6f404181a30d96 0x7442282510aee 0x86c09f40718a7a) (w 0x17f41f38277051e 0xad40ce803b01fe 0x38405985fc81ff 0x68c0ce82b501fe))) (q (q (w 0x13bc18987050d86 0x4c128825500e2 0x62059c53d108a 0x162c2e2834909c2) (w 0xffc22e895307ba 0x170c301861d0c8e 0x165c17482e7087e 0xc2c08080fd0682)) (q (w 0x4c29b818f004a 0x2cc0bd401984a2 0x94400e8577108a 0x218c04240b38a7a) (w 0x59207ec3e704ee 0xfa432b847b0286 0x19410a80af0396 0x67c03e808904f6)))) (q (q (q (w 0xbec27780fd0ce6 0x20c0d184c70d56 0x1a5c3488693021e 0x742bb857b0166) (w 0x4c12882550362 0xd04021834480cb 0x25c44088850162 0x19fc02b86430336)) (q (w 0x14dc4a0812f0776 0x4ec3ad83e1056a 0x4c12a86bf033a 0x94407980190dba) (w 0x23dc1b6876c8087 0x84411f81dd0676 0x4b432181f30426 0x9cc25e804301c2))) (q (q (w 0x4ec3ad80b90ec6 0x1afc36e819d056a 0x95400c80650d3a 0x742bb80130522) (w 0x3cc01e81b104a2 0x41fc40198082 0x1ec41af835b101e 0x63c44188e50c3e)) (q (w 0xd7412b40018a6e 0x4bc3e3868f00ae 0x4440ce80831282 0x1b4c06380010dde) (w 0x21143cd83e1029e 0x15dc00982510a7a 0x1ec445d4001803a 0x63c44188e50c3e))))) (q (q (q (q (w 0x130c27281c48083 0xa0417d8439119a 0x44403881a30fca 0x14dc00080410dde) (w 0x53c36987230362 0x14f4422879b07c2 0x4c12886b30ed6 0x600e85770032)) (q (w 0x9ec18889310c01 0x1a3c0d180e10112 0x66c377812f0462 0x117444180570306) (w 0x1f7c46c861d06fa 0xa043e988cd0c26 0x3cc04187c706ba 0xf840a786d30002))) (q (q (w 0x1dac29e88450f36 0x4c00c87230d66 0xb0c128801d0aee 0x77402940018026) (w 0xbec179808702fa 0x51c0b181610ac2 0x67c34b8289118a 0x1f43a1847b098e)) (q (w 0x4c16780008033 0x762bd87ac8003 0x106081887b12b9 0x10e361821d0d95) (w 0x13e41e983d50a5d 0x9b40bb88f680a7 0x19627d826704d6 0x1fa420380f30899)))) (q (q (q (w 0x1152038c7df0c6a 0xbfc1fe40898412 0x1d6c2608760812f 0x1d3405c87488167) (w 0x14b429588e681ff 0x14c0324101837e 0x157c08383f880a7 0xd0c11d40658872)) (q (w 0xa0a083c7b90207 0x1ff42b6413f8a6e 0xd3c0eb84808287 0x1c1403f885e828f) (w 0x56e27b8498829f 0x5861a781d30665 0x14fc119858302b5 0xfe2a1803e82b7))) (q (q (w 0x1ed204fc09f0465 0x158a0b1c79b0842 0x172a0b2c553088e 0x6944cf4173862a) (w 0x139418a809e82ef 0xcec355409f8ac6 0xcea0bdc4ed09de 0x6f6085805380a6)) (q (w 0x13b4277833b0ec5 0x165c28a8804838b 0x243c3c1813683cf 0x1ec43986bd034a) (w 0x3f4038867d0c3a 0x15243b9874d0946 0x1a6c29e821d1046 0x1d5416382d30e7e))))))) (q (q (q (q (q (q (w 0x1c942bd85770e92 0x1eda0f9c1530e8a 0x5ca10cc4b5038e 0x13c448641738222) (w 0x240a10dc3db078e 0x1fba116c46d0a66 0x7ec35b423b82a6 0xa5c36084f309be)) (q (w 0x171c3f4864d0c3e 0x10ec3018607101e 0x1d3c181822d087e 0x9d425a821b0e82) (w 0x5cc39f422d87c2 0x17ba0b9c69b0dee 0x15c0fd88490b86 0x5cc088812f046a))) (q (q (w 0x1a6c3a0874f0e7e 0x1944191889282e7 0x7ee1f08297050a 0x5ce34d819d02e5) (w 0x314440805b01bd 0x171c0b986db031e 0x10fc21d80c70d7a 0x22bc181822d0882)) (q (w 0x7ec276833b0e96 0xf8407f82c705a6 0x1d043a7837308a2 0x25413a84b50436) (w 0x7cc0a987250476 0xfac04583b6812b 0x22e271834d0892 0x30e061843507e1)))) (q (q (q (w 0x42a06fc287077d 0x12a40e140ff8222 0x5ce03e87428217 0x120e1c5410ae9) (w 0xcc42d340058362 0x2f62bd80bc83e7 0x5520abc71b02ad 0x63c0624155930e)) (q (w 0x8ee20782d0845b 0x89a128c4bf0595 0xcc416e42278996 0x99638d858c84af) (w 0x23a00fc71b003d 0x1054026408f85f2 0x71e25581c6809b 0x52a0a2c1f10289))) (q (q (w 0x103c1a0414b85f2 0x9b620a80b884cf 0x27a0c4c4bd0311 0x45c190409f85e6) (w 0x8840fb882b057a 0x230c2bb89830c02 0x52c45582870a76 0x2414306427785f2)) (q (w 0x52c13b85770c02 0x9de143853b1156 0x1acc3da81991315 0x1b4c299821d1216) (w 0x9dc2bb87bf0f36 0x8cc05d815c8503 0xcec39a844f01de 0x19942bb81630f36))))) (q (q (q (q (w 0x261c140846903aa 0x14ec150878b116e 0x1c8a077c277050e 0x113c001415d8aee) (w 0x3bc1408631096e 0x3be0ae82870a76 0x15ec43482290741 0x1efc36982d30d66)) (q (w 0xa1c154878b0aee 0x8ac0c2832a82bb 0x6d4180860b0dde 0x14cc31882b907fe) (w 0x1c8c36989690eee 0xb9414384850f7e 0x12140ae82750aee 0x5761b982770a76))) (q (q (w 0xf84276814d08bd 0x9d40cb833b0882 0x15ec36987b5096a 0x245413b815d0aee) (w 0x1daa077c09501de 0x24542bb814d858e 0x1282077c0ef02bb 0x1efc29982d31016)) (q (w 0x15ec3da873d0552 0x6d616986b282c7 0x1cf43cd81630e6a 0x1ed4220804c82c7) (w 0x58c0da857b088a 0xaa42bb87c70e7a 0x2082026c0ef012a 0x1cf2077c2f901d2)))) (q (q (q (w 0x1340ae414d829a 0xaf408b88f4809b 0x260c3eb81f71056 0x8ec34882f90dae) (w 0x14f42b286a90a66 0x14cc11d415d850e 0xe8c3c8804302c7 0x6d6242815d043a)) (q (w 0x155421980bb0731 0x17b44b6823311a6 0x13ec30688f70376 0xcec20f844f120e) (w 0xb4c0da84b708d2 0x6d6143853d0aca 0x15242bd84bb0f1d 0x1340da82d30fee))) (q (q (w 0x10a0dac53d012a 0x1aac29983a30476 0x151c1c240438f6e 0xcf40338905070e) (w 0xffc33983d70fae 0x191c07e899b0dae 0x1c427786910c06 0x1aa429984a90476)) (q (w 0x9de143853d0d46 0xa063c881630d85 0xcf41eb89430329 0xffc4cd807b08a6) (w 0x180c323867507fa 0x8ec277807101fa 0x187443941958a66 0x654364828380e2)))))) (q (q (q (q (q (w 0xa0421385490946 0x14f402182770746 0x1e4c39a86aa8087 0xc5413e80a8832b) (w 0x231441580670132 0xbd404581650fae 0x136c1eb82f90dae 0x21cc286899b0d22)) (q (w 0x3f430e86470ce6 0x12b413a817b00e2 0x19e2b286a30d2e 0xe8c36184ad0505) (w 0x10c0ca80670e6a 0x20bc491404385a6 0xf5c033c1df1336 0x2740358385057a))) (q (q (w 0x38c19e8659120a 0xa1c46982a10022 0x1eac23385330946 0x4629e85490982) (w 0x52437281851255 0x44038c2e50c62 0x9d427783a30d8e 0x15ec3c7870d0d4e)) (q (w 0x10c00e82d30fee 0x13404a8287036a 0x874169869c8023 0x5dc33f40438eb6) (w 0x1afc07484ef01fa 0x109c29984a90476 0x65c22081e68117 0x152407786bf09de)))) (q (q (q (w 0x1a74213808b0166 0x10c3b1875b05a6 0x10c2bd875e8087 0x1edc0b186ca8087) (w 0xc1410f408b8f5a 0xb1c021409983c2 0x12402680950022 0x10e0ae86a68023)) (q (w 0xc042f681270575 0x241c142860d093a 0x159419d84ed089e 0x11a425b82870a7a) (w 0x12bc136409d8cca 0xc0a054c6a70d56 0x2ce3b082470872 0x5d405981d70379))) (q (q (w 0x1d8c17c86cf01d2 0x1b742b2875f038e 0x153411381028167 0x15b42b584f30a32) (w 0x52647d86030fd2 0x1382021c0430d39 0x190440a88c905d6 0xf8410d81970882)) (q (w 0xcfc1d187ab0d92 0x5761b988b10686 0x15ac1ad854f0291 0x180c3ef87e90806) (w 0x110422b414991f6 0xe8c1f086c9032e 0x5740a487610f56 0x253c05981b282bb))))) (q (q (q (q (w 0x180c3ef840701e6 0x13c163837311f6 0x23aa0b1c30b0602 0x58c3b086e7050e) (w 0xb4c02183010616 0x5720b2c2c7009e 0x6c4021816504ea 0xb1c02784b505a6)) (q (w 0x8640b181488087 0x6c425a80430152 0x1962021c04f05a6 0xa1c07181271236) (w 0x49c26c858c824f 0x49e3af870d01be 0x49c04e81c503f5 0x199421484b504ea))) (q (q (w 0x13c1b985650a76 0x8ea021c043058e 0x3b4365861d0efe 0x71c00e87630746) (w 0xa1c47586e8813b 0x2743b183010616 0x13c02180a9038e 0x4402482d3058e)) (q (w 0x1aca008c095009a 0x1e6c2138043859e 0x1362bb829d0eaa 0x2027c7950001) (w 0x23343e687c7094a 0x1cd43b5409d8aee 0x27604e85770f36 0x2742bb80430ea9)))) (q (q (q (w 0x1d52021c011009a 0x1aca026c577059e 0x14ec2bb879b108a 0x128c263804e813b) (w 0x15dc1618754809f 0x2022021c0430153 0x203c34483ff00fa 0x19a41eb83e706b2)) (q (w 0x1f044b9850b00c6 0x13e43b6406389a2 0x20b4146842f0466 0x1c0401581cb062a) (w 0x1c340f885fb0b4a 0x1554011823281db 0x156204fc09f0a4e 0x1404119856d051a))) (q (q (w 0x84c22e827b04f2 0x227c03e861d0cde 0xb54203867d0fbe 0x15940f885fb01e6) (w 0x49e3a780130dee 0x196c092c1d30249 0x7a40d181f9022a 0x1bdc04f82210632)) (q (w 0x244c07b887a8293 0x1b6c0a486bc82bb 0x1d2c21c815d0882 0x1d343b984a503ce) (w 0x664009853d024e 0x1d243a787450e7e 0x58e027857b059e 0x7e408a81250cad)))))))) (q (q (q (q (w 0x88418c81e90346 0x643394125813e 0xd430e8031010a 0x101c32b87df0e02) (w 0x17ec0798115022e 0x14f4422856503e2 0xff419181428033 0x10e4092403183ce)) (q (w 0x13bc25286a90062 0x434b80190d56 0xc629e88450d5a 0xd64335887912a1) (w 0x1f41c3856d006b 0xcf433983d70a02 0x18741ff80851106 0xba421f85c30c06))) (q (q (w 0x9418582670b2e 0x4018869310ee 0x6c442286ad0d22 0xc629e82550a6e) (w 0x139422483530905 0x12943c8809f039a 0x20c0d187930442 0x4963828111056a)) (q (w 0x38404980550bf9 0x121c097823104b2 0x4241ac836701e6 0x19b443c8403080e) (w 0x1e40d285e90cd6 0x1a042de86f50ada 0x2141ee85010a12 0x10fc2e1861d1106)))) (q (w 0xba417382670b2e 0x1b84012818f0616 0x1a8c3618001024a 0x159402780310f2a) (w 0x95429b81630362 0x4b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,761166618121928791),(1,8781695141208258961583),(2,16321605477540953080250372),(5,824258248953544804),(6,6752269497595817812020),(8,1139503070607761428),(9,761166618121920564),(11,1008905282778824725),(12,23112570649982765427158918819105889270269454508056),(13,115460865192700605262209076),(14,139103656788064),(15,7047471485557815869588),(16,8560320698774136848533),(17,9335097462319832473769),(18,2821293384217767901209237500971018034981806100),(19,515044718053547161499015979150),(21,1044931881915957381),(25,9113736533433573089444),(26,210569832177751),(27,59243416400319521383055493),(28,564555368042947902978996756532),(29,55314591963024861254811783),(30,3428041691827482327156514149826581),(31,8781695141205171814550),(32,4685968439065587408927),(33,76471199485993768138113044),(36,1376296),(37,7379458821943284801608),(38,139100301541401),(39,1049431627816165448),(41,5152304036844942267395251136282721),(46,9371986421575031505046),(48,12101501001654193168409),(49,2587199536207400983595390838571390028952633364),(50,102768029760202199719116888),(51,50476711721037977019351081),(55,5903665252851260727429),(56,23112492581041016978077570628755551874856021000221),(58,7969898762884168753285),(65,1144041311227420822),(66,193520556769297),(68,3726679202636625477705),(69,69521647352030874384916500),(70,12986944727638820331537),(71,76472675473262179528188052),(74,1139509673046245463),(75,35062427851554095788269588),(76,572013784303329321),(78,9335092925728144556056),(79,42041541452769047333196274784535830685),(80,3579064714897765146646),(81,7969898738139854856261),(84,139100301541431),(85,846776247694631065),(89,23112492571512778133569026372648634958209767358494),(90,10551816850933027086355),(92,38387232159455901723058249),(94,1031448023216332969),(97,1728667),(98,3579064714900986396694),(101,9371986446864738533545),(107,819754098428919829),(111,1031424932129742981),(114,55012803184930330922680345),(118,5152306513329483833544153496805472),(119,1139546507558756505),(120,139101643472968),(122,189339549223527011648039229474079077539620794566983735),(126,495453140125679633),(127,716156463525953590),(128,68612407034893260104450180),(129,32644834507279763644162068),(131,564533302859334660358784229396),(133,13134545706772720951337),(135,37222440782368051920936698378342555672),(143,129661205300310153617416213),(144,2832506376083564447318454662690636426084278296),(145,77077581330114942369841302),(146,345768926333054436220762837539541071241288),(147,184100248574852870308937528623083824317659222710157337),(152,1040442026183917703),(157,905316444572688534),(158,1416241614453541758852454413483432673821302806),(159,1878068121399910453),(160,905320293467455641),(162,42041521148061108579830053115740192822),(163,8560320698774204096645),(164,344404307581084041194042162237519774851124),(165,139100368904339),(166,139650191917182),(167,1044928033222500424),(168,8523413685533043662982),(169,1376309),(170,846776247426293908),(171,815247201408360596),(172,86441627476100410050322454),(173,631419546256495266526410383522),(174,4685936913868195618841),(175,76472675473262179326828689),(176,1040457421494231173),(177,42040486618888741701509315905303289876),(179,1040435979809603753),(182,69218419579299602711494788),(184,8523427196331925774470),(185,8523328117690751852689),(186,1139510222534189209),(188,3579064707202593062941),(189,8449293402728773197848),(190,129757876101316),(191,5132058766046046619972675965264025),(192,9335097462316812501140),(195,9335097462316812542088),(196,626467482022967717124505763937),(197,76473007604734096521314457),(198,1585320401054195729),(200,16912678967),(201,819740900598718518),(209,6752283043033209102486),(211,572010482547023893),(212,1843241),(214,572013784303452222),(215,628943666177933521422002479236),(216,548888),(217,67707225415789618471305270),(219,8523413685532104114310),(220,1112515015532159109),(223,124804368744580),(225,77078245444448234050519202),(226,8449428510717594312758),(227,572013783431176265),(236,11274993717),(237,1049447026616762533),(238,1026919682631049348),(241,345768926333131202104794692487669247868952),(242,10846928735012546469894),(243,38387453493360439693934612),(245,8818588598565325815944),(249,30830486416546749686530052),(252,855784545857036423),(253,38387453524888385864933424),(254,1035927981531652230),(256,1843286),(257,70126110225837436143992964),(258,16913268863),(259,68916188128906143524487321),(260,1589826199973724233),(261,70126147164357731277897860),(267,7379521872338403491912),(270,15503794329),(271,572013784303386662),(273,74356280534697629862477956),(274,227057674805279),(276,454916894584545309),(277,3547457),(278,3579064714900986388502),(279,3980855898994492632343572209274800741999460414),(281,102266259734690),(283,345768926333131202105643332793650646327392),(284,1148522920622301349),(285,522470888927633428),(286,7969898772228406386757),(289,9298190461721243885704),(290,139098690928668),(292,8412530535465772695652),(295,7969754634501483577489),(296,69823804988457783896965289),(298,436897548205465629),(299,262474421489161483201370275844),(304,76775312968222233708257412),(305,824258248953766021),(306,9372053975570247237780),(312,1148544910854791318),(313,972877586412388406),(320,68916151118278220801703956),(322,38387453524888384858210352),(334,15503917225),(337,761166618121920567),(341,69217755442460957747232798),(342,1491011),(343,139101643718728),(344,188574767833150),(345,138548934877277),(346,6235715655576512020613),(347,9371986446864738492566),(351,1107989974220185750),(354,68915007456195891526680676),(364,544759509646406076895413289100),(368,1040432131183288470),(369,619027450555899340452879679642),(374,8449514117048363720852),(375,851279847053607069),(382,123157516910645),(385,3726679202636625535049),(394,860288145685758111),(395,837766848812695697),(399,19275996696640531701773554442528407620),(403,1612358492500041798),(404,4685936899572732526609),(406,1031423831812808851),(410,887298196832829572),(411,896305396087570564),(413,130857387728993),(427,125358017388676),(434,12027664488512367419431),(439,113263121064070),(440,126457663250566),(452,70126110225834137407889544),(457,923326993851793540),(459,1071983720276615337),(460,932334193106534532),(463,986377388634980484),(465,1139511323186667673),(470,70126110225834137407783044),(476,12215189590),(477,6235720160275651002503),(485,139654017458350),(486,122608969900183),(504,14631461010),(512,287231408959931148848878321684),(527,9335097462319832539309),(535,1071984270166614182),(536,3579082729849721765920),(539,689133764974657566),(549,16912810037),(551,1108016912255041711),(565,15436906723),(568,74357498236005667501957255),(571,1724939137671037008),(585,16912924725),(586,135255501119641),(622,9297848146915528572982),(627,4686022487208985493535),(628,130307430383788),(629,138554371571884),(634,13503584176538181550126),(637,139654017433774),(642,57732960210173972947656861),(654,76775202085084813036077206),(660,14094348399192962482228),(677,4990047236500344252625270697410694),(703,103366375415956),(704,12215189529),(706,1787965337157812228),(707,62870046267194771252543621),(709,1842008532686258180),(710,76775866167871466177216660),(711,16912924697),(712,1585320401322975257),(715,4280081524847911632916),(717,210015244632155),(719,15053020599040051101762),(727,250090184765727309246931116054),(728,3547423),(733,3481957),(734,14499618272979467206722),(735,1783483730447679532),(739,14942340130748496445506),(743,126457663250583),(747,1107989974220185766),(752,9408663735841026490518),(755,3318087),(757,1026900988382969956),(762,314466089676599522513505222687),(765,9371986431471575703702),(767,138548264091780),(768,1143994578694602878),(774,1040457421293019271),(776,1107986125795221654),(780,105015844151461),(781,80273342496854),(786,3514721),(790,3416421),(791,1148522920622260386),(792,1139514621721690274),(794,3383655),(796,3449191),(797,3481959),(801,819735405523927094),(805,9408979012556504359090),(806,3481969),(807,1035908187637710950),(811,684627416702812184),(812,1008886589873487968),(814,9408663734191759048854),(815,9297726496392966553624),(816,8412530547011919970441),(819,8560329705973257527462),(828,8560113501852780404871),(829,4685936918815998287934),(837,76473265944715673285705885),(848,8560329705973257527465),(875,1139511323186667668),(888,810734804546076693),(894,125908578394281),(895,105015240130704),(896,8523301078498788278405),(897,126457663250599),(901,8560113505701406646407),(905,127557845172278),(909,12148039828),(910,98966516727829),(912,1026919681288339477),(916,16913072217),(917,1031423831812767891),(921,7969754636151019479173),(922,125907571761305),(939,38387453493358240134053920),(940,725163654659670032),(950,139654017433777),(953,1035926878865449012),(957,824258248953725061),(963,1040457421158785193),(971,8264848494286016135264),(978,1031427681043259561),(989,819734303528853558),(993,520010609877159654721628569089856938213407),(999,819740904289386517),(1001,1540287703919812681),(1004,846776247090651269),(1007,3383639),(1011,8301940149613803806870),(1012,3383679),(1013,905316444572688532),(1019,119303454654488),(1021,12080382004),(1023,1040432130579153043),(1027,76776124422288495693996053),(1030,1148518522240098454),(1031,3416405),(1040,135802303979668),(1041,977380085454143540),(1043,210015244574782),(1045,104465887043719),(1046,1040435979809603750),(1049,15571026103),(1050,118760746180777),(1051,107598936367218867256721444),(1055,9076622340864785694855),(1058,135253420482713),(1059,1040457421293019305),(1062,119307279974472),(1066,8781695141206178586793),(1068,135255031357609),(1070,725165861937872926),(1073,1589831148581290032),(1075,1040442026653720711),(1077,1144000077460652053),(1081,193520556761117),(1082,1135034111033139225),(1083,86871619936289),(1084,3449175),(1088,257520847869472037016313266184),(1089,1585320401054597151),(1093,9298226493818341236872),(1096,12987516721079943618590),(1098,100617461989524),(1101,1008892088639291413),(1103,3514711),(1109,1139511323186667653),(1110,1031427680908943508),(1112,1026930678417629238),(1113,2109610786955935926285395390889992),(1115,103366375415972),(1126,15301853284),(1127,287231408812321160862697234452),(1129,103366375415941),(1130,99517749108884),(1131,12215287833),(1132,3481929),(1137,2089056),(1138,29319698144468883111936022),(1141,855784546461016217),(1144,210015244730471),(1145,3137895),(1146,139650795937950),(1148,86871620378757),(1149,1531279404549349396),(1150,4280059004650684334100),(1154,1107994922022486151),(1155,139654017376430),(1157,15503990985),(1159,7969898751339095335045),(1161,210015244574751),(1163,124807187701924),(1164,124806717800596),(1167,1031423832416747653),(1169,13208364209916567396390),(1170,1040435979809628310),(1171,210562315763734),(1172,4685936899572732600352),(1178,85772108734599),(1182,188022327418902),(1186,1148518522240098457),(1188,1135007172259405847),(1190,138553767559237),(1191,104465887043734),(1192,188022998622278),(1194,13577299091390624038989),(1205,13134604256868827963428),(1209,25636626539),(1211,13134604256868827963460),(1212,119860593524822),(1219,12617949347),(1221,4280081522645130256404),(1224,8560329682331811217544),(1226,14631461015),(1230,7969898763983680381063),(1233,1040432131183132807),(1235,74356907723996135383269511),(1237,3579082729849721454614)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2566788 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xc60ce80ff026d 0xffc20180a31105 0x19bc40788790c4a 0x1b7448986690cd6) (w 0x12943b081b90062 0x2114213807f0ec6 0x1a7435f8001043a 0x95401287650eb6)) (q (w 0x20ca012c53702c6 0x20d2018c75f0fee 0x1a6c3a2873f1046 0x15ec0b18031004a) (w 0x960218011009e 0x9202ac57b0d4d 0x1d6409d40938586 0x101c439808501e6))) (q (q (w 0x19ac33788790c4a 0x8743b9856d0082 0x24c34d87450ff6 0x10c01283050592) (w 0x6bc08c40258022 0x17ec455814b0a0a 0x10c4c582448087 0x12943e381f10572)) (q (w 0xa1c0cc846d0a66 0x1ed4009800b0a7a 0x1c8c3e6879b0ed6 0x13c2bd85770522) (w 0xe544ca400b823a 0x1554345853109d2 0x165c30c825d0872 0x20ac2998213057a)))) (q (q (q (w 0x4a049c06d03de 0x11744b9856d0a02 0x1f7c44f861d0cde 0xae40798301080e) (w 0xa4414381f10bf6 0x1b40c381ae8147 0xbe40a587d90c86 0x79c0e2876081ff)) (q (w 0x1afc11d84410a66 0x15dc29d80a301fe 0x1edc049864e8213 0x52c45582870a7a) (w 0x11ac45b81c9130e 0x68a049c2f90f4a 0x50e3738249022e 0x14cc25280630019))) (q (q (w 0x724049815d0286 0x1b5c45b89870f4a 0x18e0cc829105f2 0x12940f384410d91) (w 0x120a049c08b09de 0x61c0e885610706 0x110436641438f4a 0x24c277800d03ce)) (q (w 0x20cc03181430116 0x5b2006c1990522 0x61c036807701ca 0x12940f387610882) (w 0x1d943b1801309de 0x6641488109001a 0x1d6c2148832801b 0x564126813c80c7))))) (q (q (q (q (w 0x110c05b85b1003e 0x101c47e81190c2e 0x3cc15c830b035e 0x7c437288f90d8e) (w 0x7407682370106 0x50c3d58533094a 0x14f414388330026 0x343af87750f5e)) (q (w 0xa4408e800b00c6 0x2e027857b0aee 0x1a440f880430571 0x14cc252823b0d56) (w 0x20cc00981430d52 0x1a5c356853d050e 0x362bb82910d3a 0x1d9400fc4a50025))) (q (q (w 0x62c29e82730ec2 0x340a78845084e 0x4b40c3400d8522 0xe8c10b82810b1a) (w 0x1a8c131853d1066 0xc400687050eb6 0x13c2bb857b0016 0xb24005c011004a)) (q (w 0x62c25288cc801b 0x3404e86b30f8e 0x1c8c3e6879b0026 0x4401285770522) (w 0x1b403b8120801b 0x8ec0f186aa8087 0x1aa40098533094a 0x209a049c2910d5a)))) (q (q (q (w 0x73c04583ad006a 0x109c03f820701de 0x15dc049821d108a 0x1fc021403588a2) (w 0x13c2bb8035030e 0x12943c9403588a2 0x1e440ba80ef02fe 0xa443ca80130502)) (q (w 0x61c196804a8087 0x13c01a86a30086 0x10e25287aa806b 0x1a9c3d680130316) (w 0x15ec3c787af0e1a 0xb2401a87f7053a 0x2c154800d060a 0x2e00880250522))) (q (q (w 0x426584cf020d 0x962bd8428801b 0x201ac9770001 0x22e3e6804b8962) (w 0x44c0b840938aee 0x12ac3e3809d8106 0x1dac3df86b30002 0x15dc072c3730f9a)) (q (w 0x2c02680a90126 0x12ac389404d8022 0xdcc00080250127 0x9441940a9823a) (w 0x4741b980a90eca 0x128c261800c8153 0x2a415488d6801b 0x8b437340a9801a)))))) (q (q (q (q (q (w 0x1edc04180f30222 0x1d843d581c707c2 0x88404f40838aca 0x3cc076c6e90346) (w 0x1f7c30f893d1106 0x41e38a8603101e 0x187444182ab01d9 0xffc1ba89510fbe)) (q (w 0x25c3658439020e 0x1c5400683e104aa 0x12ac1b98565013a 0x2743a6801d0a6e) (w 0x24c21480830956 0x15941b984b1001a 0x1d6402986dc812f 0x24f4042888301e6))) (q (q (w 0x180c40787df0c3e 0x3b63af83e10aca 0x143c22e83250ad9 0x227c326861d0cde) (w 0x254426d86130fbe 0xffc19e837502fa 0x7141f0876301da 0x1d7c29b82550956)) (q (w 0x10a404180970e7e 0x12c4006809306e6 0x2e43e040978af6 0x1ee43d7809d0173) (w 0x1ab43b281030af6 0x25c00084cb099e 0x25e054856506e6 0x181c2dd84b10069)))) (q (q (q (w 0xd61a1853311f6 0x10a414e84ab0d55 0xb142f5410386e6 0x426161874a820f) (w 0x21cc079875900a5 0x21e4312893d010a 0x15b436d866b0cde 0x10619d84ed0082)) (q (w 0x159408482c30e9a 0x1d22029c3050552 0x40c25580530586 0x13401a80970152) (w 0x25ca029c0110016 0x133c3a7813f0cd2 0x25c029800109a2 0x15ec008800b009a))) (q (q (w 0x15240968024809b 0x61c0e880330302 0xce04587be804b 0xdcc04980830851) (w 0x38c096810680a7 0xa7407a818901d6 0x1c443dc87b70a76 0x40c25580978ef2)) (q (w 0x1ee400080530592 0x9401980350f56 0x15ec006857706e6 0x2e008800b009a) (w 0x4444ce87970265 0x1d22006c6e510ba 0x15ec2078731059a 0x104c02a40118016))))) (q (q (q (q (w 0x1360058035881e 0x1b1c143870d00e1 0x8f428840718746 0x18d4316864708e6) (w 0xaf40ef89230c6e 0x1964482806b0226 0x234c15081c101c6 0x14f41438071116e)) (q (w 0x119c2bb87b509de 0x1d7a054c21d0f5a 0x1ed429980a90132 0x1eb4256840d0aee) (w 0x10443c78275043a 0xb1c3af4099881e 0x2643d587350153 0x1cc420784110f1e))) (q (q (w 0x1342bd8099881e 0xc2008c00b0022 0x1e3c018c4c70586 0x104400887fb0826) (w 0x1362bd800b081e 0x1eb40c380430025 0x15ec263807f0f5e 0xa7402a80f10522)) (q (w 0x103c008804d0087 0x2c20684110826 0x13c427781f28017 0x34416986ba8023) (w 0x1a42026c0c70dae 0x31c36b804d0142 0x65c0cc8690809b 0x3cc44d804d00ab)))) (q (q (q (w 0x2861638698809b 0x346209840f0d4d 0x2862c080a10d39 0x14f436b804d04c9) (w 0x25405080d1018e 0x1c2026c00b01a2 0x1cc43da801d04ea 0xdc41c283d7018a)) (q (w 0x14c40c183f10736 0x4340ed855d0272 0xa8433089a701e6 0xa1c44a826511aa) (w 0x20cc00580c7012a 0x1cd410e846b0a7a 0x32038c04d084e 0x42c363862b044a))) (q (q (w 0x1eac00e874901b6 0xfd404c87310f6a 0x1cd410e8071081e 0x3602684270016) (w 0x60c0d281931355 0x1ec09a813901e6 0x12b427780fd0cfe 0x12200ec7270ec6)) (q (w 0x53400e8071858e 0x7610e8427018e 0x7403dc0a90e61 0x76006804d0016) (w 0x103c04c82fd0e91 0x36026800d003a 0x224444183e10d85 0x101c3ef861d10e6))))))) (q (q (q (q (q (q (w 0x99408880f30746 0x1eaa00ec0c70a7a 0x61406f830b0b5e 0x1ed436386590dca) (w 0x44c088801d0f1e 0xe8c13280f3021a 0x3400580c7012a 0x1e3a04cc04d0a7a)) (q (w 0x20da050c40f0822 0x70418584e7045e 0x5d4059843b087e 0x14cc0d9830307c2) (w 0x1d943b088b1096a 0x28408e81b10eb6 0x7ea054c049058e 0x1d6c0e284b504ea))) (q (q (w 0x2a402482c70142 0x25404c807b029a 0x15dc026800d0142 0x1cfc06d86be801b) (w 0x1b0c06d8744809b 0x1d3406d86ca80f7 0x362bd800c812b 0x15dc35980d50ea9)) (q (w 0x12943a640998016 0x664093874f0026 0x129435540a981aa 0x2a4356803d0032) (w 0x1c7400680d70a7a 0xb0c34d403d8016 0xaa4059c8d70153 0x1c8400b8099007a)))) (q (q (q (w 0xf6006804f0016 0xf435180d50e89 0x12c4009403d8016 0x346006874f0133) (w 0x34406a86ad0095 0x340058721007a 0x161411a85be807b 0x3cc07c83090346)) (q (w 0x1d344d5854f104e 0x19bc09384390036 0x235c08f853d0292 0x1d3c37b85770eaa) (w 0x3540cc80c90e82 0x130c005871d01a6 0xd8c002401b801a 0xc5a002c403080e))) (q (q (w 0xae4109804b851a 0x10e41ef84548193 0x7a4248809f04ae 0xc0403e80c903be) (w 0x209c2cd86730a32 0x187433780850ace 0x184c3ef889f0c76 0x64355817b000a)) (q (w 0x1acc05480d70a7a 0x1a6c2bb80cf01ba 0x1c7400d86970d5a 0x3426181690016) (w 0x20cc05980d6800b 0xf426180050852 0x160058017001a 0x1a6c2bb81a70d65))))) (q (q (q (q (w 0x2c00b80050de2 0x49c33785288033 0x1d5429e811f0616 0x1bc443b857711ae) (w 0x4c2518017000a 0x6406a874f001a 0x20cc46b40058016 0x4c25180050852)) (q (w 0x2c00c80d50e9e 0x1601a857b001a 0x1340d287bb0189 0x211429e82c30ebe) (w 0x4d407987eb0306 0x2c063800d00fe 0x101a00bc005084e 0x1d5439f83050562))) (q (q (w 0x4d407980170e9a 0x1fc10e85770a7a 0x2c0638427108a 0x39200bc00d000a) (w 0x4742bb879b0116 0x5c00680050586 0x4940d386e08033 0x1e54027875b0002)) (q (w 0x14006878f00f6 0x642b2800b002e 0x5141dd81b68037 0x3b436e8065033a) (w 0x31c04e8469009a 0x36c00b800d000a 0x642b285370016 0x40401140358036)))) (q (q (q (w 0xaac01d81a3056a 0x2543b187150dd2 0x1400580c7006a 0x2743af4023801a) (w 0x14c01181a70f5a 0x5c002800d0962 0x6c00c85650016 0x25ca011c01b0956)) (q (w 0x13343d783e108ee 0x8a01ac0010996 0x3400d80350946 0x1d2a00cc2c30032) (w 0x12ac258874d013a 0x1d2a00dc5770e8a 0x12ac258874d0082 0x1d5400d873f060a))) (q (q (w 0x1d3c00987450aee 0x1400b80190e92 0x28200bc57b001a 0x10443fd857b0062) (w 0x1408e8017081e 0x201c3b54005801a 0x1f434340178d66 0x84c04288270146)) (q (w 0x97430e866f10ee 0x1f7c44f83010632 0x3cc0f484070572 0x1b5c13286311136) (w 0x1c6c29e857f050e 0x142bb800b018e 0x7c3b04019801a 0x3fc153876303a2)))))) (q (q (q (q (q (w 0x643e7876505f2 0x2c0638063002e 0x1402785770522 0x12943e34019801a) (w 0x18040e881af0f7e 0x52c00987d9054e 0x31c43587cd05f2 0x142bb82910016)) (q (w 0x442b6401b801a 0x26ac21887e9020a 0x21cc0cb84410c3a 0x52c34880d90023) (w 0x7e16483050162 0x7c0e882610cad 0xb243558189039e 0x15dc00580c70e36))) (q (q (w 0x8da00fc00d000a 0x226c3d682f9115a 0x6c00580c7003e 0x3402780050aee) (w 0xb24354401b8032 0xd3c0368334803f 0x8e176872b030e 0x129401c82c90d59)) (q (w 0xa4400d8023003e 0x13c00580c70e36 0x6e00c800d000a 0x6400d82c90d45) (w 0xd425180928033 0x10a42bb800b002e 0x34002801906e6 0x226c164810e802f)))) (q (q (q (w 0x7c41082f90962 0x31c01285490066 0xdcc21485770016 0x5c00680050032) (w 0xcc05c87ae802f 0x5c25184c30072 0xdcc2148577053a 0x3400282910032)) (q (w 0x80c2e783ac802f 0x20d409a8207039e 0x109c10e807f0316 0x33400840198e36) (w 0x6240bf86c301b2 0xc1425287930a76 0x7400987910eb6 0x1e3c3ca82af004a))) (q (q (w 0xa4402785770032 0x2c063800d0e36 0xd2008c017000a 0xcc00b80830962) (w 0x15dc0088373004a 0x62200cc00d000a 0x1f04366853b02fe 0x25c25882290072)) (q (w 0x2c063871b0522 0x441b980250032 0x19ec0068005002e 0x940198019060a) (w 0x142bb801106e6 0x2643d5400b801a 0xa44012800b0f5e 0x441b9800d000a))))) (q (q (q (q (w 0x14cc1a1831e8017 0x1f043dc83e106ba 0x426584cf0f5e 0x2c25184bd0986) (w 0x2e2bd800d0022 0x104c20784110085 0x34002800b081a 0x2e3188154800b)) (q (w 0x36290852d0575 0x56a008c0e902ad 0x18bc416852d051a 0x9ac065401783e2) (w 0x6e431845c8033 0x760f8827100b9 0x12f40a880510d41 0x8e12e8232803f))) (q (q (w 0x960f885430a95 0xc60df83370d41 0xc418a81cb1321 0xe5a019c117022a) (w 0x4343ff40198032 0xe647a86fe806b 0xee0f885430bad 0x84a01ec0050e8d)) (q (w 0x15b2020c02b0102 0x143ae404389e2 0x13e1ef8954809b 0x462029c415038d) (w 0x12f44c8405d816e 0xb6016888a80c7 0x84433c80730061 0x1c7a032c03503e2)))) (q (q (q (w 0x186a03dc709000a 0xd94244407d800a 0x142ff40818916 0xe7c1c9839912f2) (w 0x3ac30d408380f6 0x44c30d408581c6 0x1cc30d408b821a 0x2c2be406980d2)) (q (w 0x1ce1ec88e48017 0x23c201ec03d0ea5 0x24e2f485bd0a9a 0x2561f084ef0ead) (w 0x11fc24083b10059 0x24c040402d83a6 0x25e11f80168127 0xc9a04cc26b09f5))) (q (q (w 0x8a04ec91311e6 0x834011c2d70482 0x150c1b58470813f 0x11fc12588b68143) (w 0x9ac16040a383aa 0x2a62a181f50006 0x2492058c2d70afd 0x2c605d80b10182)) (q (w 0xb7c2bf80b71249 0x150c058853105b6 0x8ca058c28708d2 0x5423481f50146) (w 0x15cc04c40a38162 0x2dc05d82c10a62 0x126433383cf050e 0x2ce2a184690146)))))))) (q (q (q (q (q (q (q (w 0x75423f824b0549 0x2e422782328173 0x2c405184990166 0xa1c2348543002a) (w 0x51c010891e802b 0x2a427d40a383ae 0x199c24c805106da 0x11a4143854303ee)) (q (w 0x199a03ec01500fa 0x7d400184f906de 0x51c01082a50c62 0x11a403e800703ae) (w 0xbc4119407d850e 0xd4405c82a509d6 0x51c240847f0042 0x6ec0fb833703ae))) (q (q (w 0x150c24c84970006 0xe00a828708d2 0x18bc061863105c5 0x1f4325855109ee) (w 0xc1438469083e 0x7dc48286668007 0x17fc14384690a86 0x11a40518003002a)) (q (w 0x992001c07b050e 0x5614388d50cba 0xa010c0050d49 0x18340414003896e) (w 0x12dc091890480fb 0x1f402881f70a86 0x1ec0c5407d8106 0x1ce1ad80728147)))) (q (q (q (w 0x1f0a00ac71b0029 0x97c04d40a992d6 0xe2a04dc0af014e 0x20b2057c07f0846) (w 0x640508337017e 0x11a442382b703e2 0x1c03e401980f6 0x3e2348025001e)) (q (w 0x11a43c381d10415 0x46c0198166804b 0x203ec00911f2 0x1ca43e280a18956) (w 0x10943f3829d0f32 0x2c63d3873b0f92 0x1f1420680a10f31 0x14f400e883310b2))) (q (q (w 0x2c435880fb0ed2 0x2c63d3873b0f92 0x1ca439d87c90001 0x1cec05884a3098e) (w 0x1ca40e340b18f4e 0x1f142bc87990fa2 0x252429e801d10b2 0x2c63d3873b0162)) (q (w 0x1d4a050c7c90141 0x2e605e80b38586 0x43b484a50f7a 0x131c48588330f8a) (w 0x2ee39d87c90842 0x2ca05ec0a10f31 0x1ef4234802d004a 0x743b480010962))))) (q (q (q (q (w 0x1f2405e87c5097a 0x1e9c05d87990e76 0x244c1ac89268177 0x1f9c23186ed015e) (w 0x1ac439484c70276 0x238c3e880b10826 0x103414e87c508a2 0x2be3d3873b0176)) (q (w 0x7c01280b30ed1 0x12c43de8469005a 0x2f400087c50946 0x2bc39d87c90832) (w 0x1f12057c7990f4e 0x109414e87290142 0x1cec3cc80af0d62 0x129415140a18f4e))) (q (q (w 0x1f143e480b90f7a 0x131c48588330ed2 0x1cec3d380a10842 0x251437640a18352) (w 0x105402988830fa2 0x14e05087b307c2 0x1ac2057c2c70e75 0x1e6424a80b185a6)) (q (w 0x14e4251873b096a 0x15f2059c0a10afa 0x2ee2b280b98142 0x1ac205ec3e10111) (w 0x236430e806100a6 0x1da439d86130fbe 0xd7405087b3015e 0x14e05087b30fa6)))) (q (q (q (w 0x1cec030c2d30cbd 0x3a41598596817f 0x3dc00a86b1018e 0xf429e840f01e6) (w 0x1ecc0c780af0ed2 0x3a405840c38142 0x2c601e853d002a 0x694086890f09b9)) (q (w 0x2c416986b1084e 0x187444183e70d1a 0x101c22087df0da2 0x2fc0c780c31356) (w 0x1e6426087bd0a66 0x2843d9840f00a6 0x112c01e82870e76 0x13d2058c0af0ed2))) (q (q (w 0x23ec32280b5060e 0x16c440785c70b16 0x10fc2cf805900b6 0x1cc314861f0876) (w 0x220c05e88810036 0x1e143e4818f0186 0x1cec13a80b3081e 0x1f1400187bd0a66)) (q (w 0xf8401e80af0ed2 0x18400dc0a10f66 0xc25d8799129a 0x112c01e80b10f8a) (w 0x81405787690e76 0xb4c39d40598142 0xb343a9405b8d62 0x1da439d8053050e)))))) (q (q (q (q (q (w 0x253400d4053815e 0x112c01e865f0006 0x16c08e80530f8a 0x2ec057876906e6) (w 0x1524213805a8037 0x16405787690a7a 0x200dc01b0f32 0x1ecc00d87c9081e)) (q (w 0x3c24940018142 0x12ac25887c50f7a 0x2842be84a30f32 0x14e442280010036) (w 0x6c35880a10afa 0xa3c01685fe8003 0xc7440681f9001a 0x3607980f70dda))) (q (q (w 0x92000c2cf0001 0x1f143de8469005a 0x128c3cc84ab0962 0x128c43a8212801f) (w 0x1f2400d80010026 0x3c10e8190804b 0x401e87c90026 0x8e44c8402d8036)) (q (w 0x9401687690076 0x3c10e86b10946 0xf42be87c90026 0x9605080010036) (w 0x163c01d857110a9 0xa7425180250702 0x3c10e86b10afa 0x401e87c90026)))) (q (q (q (w 0x26aa012c0a10036 0x24d422081fd001a 0xbbc35886d100aa 0x14e448c8917108a) (w 0x103c38f857d0486 0x96c00780a10f66 0x1ef40e882150422 0xf401287c5094a)) (q (w 0x6c00080130946 0x17843b4400d8f92 0x120c14f824b0592 0x1ac41c1828b016e) (w 0x1fc2a4808302da 0x3429c807700da 0x12943de81d10afa 0x1c7c00780250f8a))) (q (q (w 0x2843e480130946 0x600d8001007a 0x1fa4054400d8f4e 0x63430f861d0c5a) (w 0x17c25988b2801f 0x1a9442683e30686 0x10340cd879f05a6 0x6e0e587008027)) (q (w 0xafa012c3af0121 0x2016c0df0116 0x840064001800a 0x1e7400287b28077) (w 0x156026876880a7 0xf200fc01f0039 0x6202cc00302a6 0x12dc02c81610aee))))) (q (q (q (q (w 0x11a400f4019801a 0xc01e801902a6 0x15ec050400380aa 0x16605087b28033) (w 0xe043b6809700c5 0x1a8424c8251079e 0x7c425e807b0a76 0x4c408a81be80b7)) (q (w 0x7c400d823f11ea 0x5ca00dc52d02ce 0xc5413f88f906ae 0x13ec1c8807b0036) (w 0x14b422781670ae2 0x1ec00581dc8037 0x45405b88f50017 0xac1078867037e))) (q (q (w 0x7c422785710036 0x74485821d0a76 0x20cc02d852d02ce 0x5c005401b897a) (w 0x84c05b823f04ba 0xe0403e803100c6 0x59c00d885506d6 0x242c00e805b0a5a)) (q (w 0x12f403d8833043a 0x14b400f400b83e2 0x14ec2b880178572 0x14ec00b401b83e2) (w 0x64214401783e2 0x12f4001800b1066 0xe40178586803b 0x4ac08982130062)))) (q (q (q (w 0x19401a81110252 0x1a8429682e1003a 0x26448383cb07aa 0x7c403d801b04d6) (w 0x2c00b84bd1066 0x29c01c401b8006 0x4ac1118213005e 0x19401a81110252)) (q (w 0x1a9200ec1f100f6 0x642be8005059e 0x2dc2bf801f807a 0x5c03d80230232) (w 0x235400f402f8016 0xcc18a82230052 0x7403d802f022a 0x1441b783c907a2))) (q (q (w 0x12f40058833002e 0x52c05c401f8a76 0x52c2be4027804e 0x77401384610356) (w 0x10419b811511ea 0x7400f802b041e 0x5c0f8807b0a76 0xdbc1e883c90722)) (q (w 0x14400584bd1066 0xcdc01a8428803b 0x2c25e883300f6 0x23e40e58064803f) (w 0x70c2bc831d003e 0xf340288527003a 0x215424c803f085e 0x7c400580170036))))))) (q (q (q (q (q (q (w 0x12f403d80030a76 0xc02687690007 0x22c4d180828007 0x2e14380eb01c6) (w 0x3200bc0050d89 0xc0a9401b8aee 0x7e20d8088803b 0x106c371818f0be9)) (q (w 0x1e34172811107c2 0x2c10e82a1002a 0x1ea416982750d4a 0x12400082870a76) (w 0xc00e801b007a 0xe00c805300aa 0x2e352884d1065 0x843ce84250539))) (q (q (w 0x1a200dc059000a 0x5a00ec187065a 0x1a4459814b0882 0x232013c00500ae) (w 0x7ac217402b8412 0xbe400880ab03da 0x9c0158441002e 0xd0c25883e10336)) (q (w 0x46002801d0f3e 0x10e4220815f002d 0x1e7c1f0801e804f 0x1a0c0138005003a) (w 0xf2008c0050022 0x1442680110586 0xc14e840d001a 0x1c401d801b097a)))) (q (q (q (w 0x65c467400d8006 0x6e163872e8023 0xe00182c90019 0x36021804f0125) (w 0x7641a82c30099 0x73c10187030759 0x131c00181410426 0xd640d6402f80fe)) (q (w 0xcac17282a10712 0x5c0cb802f04de 0xb24010807f01de 0x7401e85490a4a) (w 0x134182846d098e 0x3200bc22b106a 0x5c31f86530ce2 0x1402687a3060a))) (q (q (w 0x642be8835055a 0x129423384ef0aca 0x67c088806e800b 0x5e074803c801b) (w 0xf200cc94f0079 0x72401e401d91a6 0xbe3ec803c8043 0xf2018c0eb0079)) (q (w 0xa1c01e4033839e 0xe614c803c806b 0xf201dc29b0079 0xbe401e403f83a2) (w 0x10e17b803c8083 0xf2026c8b70079 0x18c401e4051912a 0x156308803c80a7))))) (q (q (q (q (w 0xf202bc82b0079 0x1d401e40598a3a 0x17e2bf803c80b7 0xf2030c3a30079) (w 0x23c01e40638f4a 0x1a6051803c80cb 0xf2036c1750079 0x5401e406f81de)) (q (w 0x1ce3bd803c802b 0xf2016c02d0079 0x9c01e4075810a 0xf6045812e804f) (w 0x4cc09b806b00e9 0x119c277808080d7 0x45c08a861a80ef 0x1f6182809480f7))) (q (q (w 0x1f403fc5770f51 0x20600187a1032e 0xfc00fc01f0f3d 0xf8404086c500da) (w 0x8043ce840d109a 0xbc21b8132810b 0x60c0c78041002e 0x106c040807d0d8a)) (q (w 0x8043ce80030f42 0xbe04285770f52 0x1e3400280690f3d 0x2142bb87a9005e) (w 0x8043ce80030f42 0x1b8c20d800e800b 0x1e3429984a5060a 0x21143cf87a9033a)))) (q (q (q (w 0x70401f857700ca 0x1a0c036801700de 0x10e422080270d8a 0x8043ce8771000a) (w 0x1e9c16180030f42 0x14f4422878c800b 0x22a007c0050eba 0x5e12781a50e66)) (q (w 0x1b1400b80fd0d05 0x36c00840278882 0xac34180170d8a 0x13bc20d8343004e) (w 0x1e9c2bb87a907c2 0x1bf43cf84a70a6a 0x8043ce80030f42 0x4600780050eba))) (q (q (w 0x83200bc19702f1 0x186c0f782bd0096 0x1c24045803d01c2 0x1002013c1a500f2) (w 0xcf4371802b831e 0x9c0738037001a 0xd0c015402780f2 0x74c006879f0dc6)) (q (w 0x1c2c261801e8057 0x7bc15e828d062e 0x22c01e80e10c36 0x14dc38480270056) (w 0x1e400b86c5034a 0x1d7429e8011081a 0x8043ce83e1000a 0x244c03f401f801e)))))) (q (q (q (q (q (w 0x63c22f861d0fd2 0x31c01e800d0dc6 0x5c36281a5003e 0x1d74008840d00f2) (w 0x8043ce83e1000a 0x1e9c00187a1001e 0xe541f6809a803f 0x3404382d90736)) (q (w 0x694004800701ce 0xc5c2a3870a800f 0x186c0f782bd051a 0x1c045803d01c2) (w 0x1b140d2801f0872 0x1e743848079002e 0x143ae853d0402 0x44206800f06e6))) (q (q (w 0x1ea427780fc800f 0x1e843d384ab0aee 0x1a0c008840d0006 0x8043ce800f000e) (w 0x1d4045883e800f 0x52004c0350062 0x1c00480730116 0x16002875d0a7a)) (q (w 0x22c02c40078036 0x7643c6801d0e6a 0x24a413a82e5050a 0x12b42b281690616) (w 0x1e8427780050e5e 0x26100879d0006 0x1fc0c180070eba 0x1104009400d8f4e)))) (q (q (q (w 0xc2648548801f 0xb1c29e875c8023 0x8043ce800f0022 0x1a0c1b9819d0d8a) (w 0x1cbc00686e30342 0x140a9400f800a 0xc0420d80948023 0x15dc01687a90027)) (q (w 0x44038875d0a7a 0x1e7400187a1001e 0x1e9c0c180050402 0xf9c2778066801f) (w 0x1cd415e84a30f3e 0x14f408880350016 0x1cbc100879d023a 0x1b8c0d08683000a))) (q (q (w 0x15dc3d4878d001a 0xc3d087a7001e 0x2c003875c8017 0xee2003c00502a6) (w 0x2134035805b0116 0x1400880070f1a 0x1b8c00988ea800f 0x1ea436281970012)) (q (w 0x1e842bb8061006a 0x44100879d0006 0x141dc87a7000e 0x1e04f82b8800b) (w 0x2600282c90d49 0x1435282d30091 0x6400e807a8017 0xc14185875d0dc6))))) (q (q (q (q (w 0x45402e400d8602 0x3e02b80190106 0x179c216859100ed 0x7942d985b70b7a) (w 0x5ac0b782530786 0x189415e804f01e6 0x1142d886390c9a 0x19ac336866f03be)) (q (w 0x244c04e821f0ce2 0x129400783150dc6 0x7402f879f0042 0x14f40318035009a) (w 0x1c243b887a30eba 0xc3d084ef03fe 0x3400286a50332 0x15ec3ce82c90f52))) (q (q (w 0x14352800b0aee 0x2b401280a4801b 0xca408c8683008e 0x304180802304d2) (w 0x1ec29882b90356 0x1d7429e81e900aa 0xfc01c846b0592 0x1ea400187a10e12)) (q (w 0x1e7400286a50332 0xb243ae400385ca 0x4600286a500a2 0x172001c0330005) (w 0x1540038315008e 0xec29e81e9001e 0x3c0148006801f 0x243ae853d03d2)))) (q (w 0x10400180110076 0x342ae804300a6 0x2c00287090af6 0x1435282cf0aee) (w 0x10f4e 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  intro h28 h32 h41 h42 h47 h56 h59 h62 h107 h122 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2566788 := ⟨⟨⟨⟨⟨(R u1 Z10 1),Z1012,(R u42 Z2143 42),Z3680⟩,⟨Z189,Z1235,(R Z2591 u122 122),Z3906⟩,⟨Z530,Z1553,(R u56 Z2865 56),Z3991⟩,⟨Z776,Z1853,Z3318,Z4092⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1060 85),(R u124 Z2266 124),Z3760⟩,⟨Z395,(R (R Z1337 u92 92) u122 122),Z2646,Z3927⟩,⟨Z576,(R Z1603 u96 96),(R u121 Z2936 121),Z4015⟩,⟨Z808,(R u101 Z1901 101),Z3439,(R Z4126 u107 107)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1104 85),(R u42 Z2342 42),Z3816⟩,⟨(R u65 Z447 65),Z1393,(R u124 Z2687 124),Z3948⟩,⟨(R Z643 u5 5),Z1724,(R u121 Z3038 121),Z4036⟩,⟨Z883,(R u37 Z1970 37),Z3522,Z4148⟩⟩,⟨⟨Z161,(R u85 Z1159 85),(R u128 Z2480 128),Z3868⟩,⟨Z486,(R u85 Z1493 85),(R Z2778 u62 62),Z3969⟩,⟨Z719,Z1782,(R u128 Z3199 128),Z4057⟩,⟨Z945,(R u56 Z2028 56),Z3619,Z945⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1028,(R (R Z2194 u41 41) u59 59),Z3713⟩,⟨Z287,(R u121 Z1268 121),(R Z2615 u59 59),Z3912⟩,⟨Z536,(R u32 Z1562 32),(R u56 Z2878 56),(R Z3998 u107 107)⟩,⟨(R u32 Z783 32),Z1868,Z3325,Z4101⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1065 85),(R (R Z2271 u106 106) u107 107),Z3764⟩,⟨Z402,Z1341,Z2651,Z3932⟩,⟨Z598,(R u32 (R u28 Z1623 28) 32),(R u121 Z2941 121),Z4020⟩,⟨Z821,(R u37 Z1911 37),Z3449,(R Z4132 u107 107)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1109 85),Z2375,Z3827⟩,⟨(R u42 Z463 42),(R u32 (R u28 Z1400 28) 32),(R Z2696 u120 120),Z3953⟩,⟨Z650,(R u42 Z1732 42),(R u124 (R (R Z3102 u92 92) u122 122) 124),Z4041⟩,⟨Z920,(R u101 Z1985 101),Z3563,(R Z4158 u62 62)⟩⟩,⟨⟨Z175,(R u85 Z1169 85),(R u121 Z2516 121),Z3882⟩,⟨Z497,(R u32 Z1511 32),(R Z2802 u120 120),Z3974⟩,⟨Z724,Z1797,(R (R Z3233 u59 59) u64 64),(R Z4063 u62 62)⟩,⟨Z967,Z2044,Z3644,Z967⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1039 u92 92),(R u42 Z2225 42),Z3719⟩,⟨(R Z298 u69 69),Z1288,(R Z2620 u59 59),Z3918⟩,⟨Z544,Z1571,(R (R u56 Z2884 56) u64 64),Z4002⟩,⟨(R u32 Z789 32),(R u101 Z1889 101),Z3333,Z4106⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1073 85),(R u101 Z2313 101),Z3782⟩,⟨Z406,Z1378,(R u56 Z2659 56),(R Z3938 u62 62)⟩,⟨Z613,(R u37 (R u1 Z1672 1) 37),(R (R u121 Z2945 121) u122 122),Z4025⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1937 101),Z3467,Z4136⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1140 21),Z2435,Z3831⟩,⟨(R u42 Z472 42),(R u28 Z1408 28),(R u37 (R u21 Z2720 21) 37),(R Z3959 u62 62)⟩,⟨Z671,Z1757,(R u121 Z3132 121),Z4045⟩,⟨Z924,(R u101 Z1997 101),Z3570,(R Z4167 u62 62)⟩⟩,⟨⟨Z179,(R u56 (R u32 Z1191 32) 56),Z2563,Z3886⟩,⟨(R Z509 u106 106),Z1533,(R u56 Z2814 56),Z3981⟩,⟨Z756,(R Z1817 u107 107),(R u128 Z3246 128),(R Z4083 u107 107)⟩,⟨Z971,(R (R Z2112 u106 106) u107 107),Z3653,Z971⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1046 21),Z2232,Z3746⟩,⟨Z333,Z1319,Z2642,Z3922⟩,⟨(R Z560 u107 107),Z1596,(R u57 Z2923 57),Z4006⟩,⟨(R u32 Z796 32),(R u101 Z1894 101),Z3390,(R Z4112 u62 62)⟩⟩,⟨⟨Z88,(R u21 Z1080 21),Z2329,Z3787⟩,⟨(R u65 Z437 65),(R Z1389 u92 92),Z2677,Z3942⟩,⟨(R Z617 u92 92),(R u101 (R u65 Z1703 65) 101),(R u124 (R u121 Z3026 121) 124),Z4029⟩,⟨(R u85 (R u65 Z862 65) 85),Z1958,Z3506,Z4142⟩⟩,⟨⟨Z151,Z1154,(R (R Z2458 u47 47) u64 64),Z3837⟩,⟨(R u42 Z477 42),(R u85 Z1481 85),(R u101 (R u85 Z2746 85) 101),Z3963⟩,⟨Z687,Z1765,Z3155,Z4052⟩,⟨Z930,Z2016,Z3613,Z930⟩⟩,⟨⟨Z184,Z1214,Z2583,Z3898⟩,⟨Z521,Z1545,Z2851,Z3985⟩,⟨Z772,Z1840,(R u128 (R u124 Z3296 124) 128),Z4087⟩,⟨Z983,(R u42 (R Z2138 u41 41) 42),Z3665,Z983⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1016,(R (R (R Z2191 u41 41) u47 47) u59 59),Z3707⟩,⟨Z258,(R u57 Z1239 57),(R Z2593 u122 122),(R Z3908 u107 107)⟩,⟨Z531,(R u32 Z1557 32),(R u56 Z2866 56),Z3993⟩,⟨Z777,Z1859,Z3319,Z4094⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1061 85),Z2267,Z3761⟩,⟨Z399,(R (R Z1338 u92 92) u122 122),Z2647,Z3928⟩,⟨Z587,(R u32 (R u28 Z1612 28) 32),(R u121 Z2937 121),Z4016⟩,⟨Z810,(R u101 (R Z1904 u69 69) 101),Z3445,(R Z4127 u107 107)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1106 85),(R u42 Z2347 42),Z3823⟩,⟨(R u65 Z450 65),(R u32 (R u28 Z1395 28) 32),(R u124 Z2688 124),Z3949⟩,⟨Z645,(R u42 Z1726 42),(R u121 Z3040 121),Z4037⟩,⟨Z898,(R u37 Z1971 37),Z3524,Z4149⟩⟩,⟨⟨Z172,(R u85 Z1166 85),(R u128 Z2481 128),Z3875⟩,⟨Z488,Z1496,Z2796,(R Z3971 u107 107)⟩,⟨Z720,Z1785,(R Z3209 u122 122),Z4058⟩,⟨Z954,Z2029,Z3620,Z954⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1031,(R (R (R Z2196 u41 41) u47 47) u59 59),Z3715⟩,⟨Z288,(R u121 Z1271 121),(R Z2616 u59 59),Z3913⟩,⟨Z539,(R u32 Z1563 32),(R (R u56 Z2880 56) u64 64),Z3999⟩,⟨Z784,Z1869,Z3327,Z4102⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1066 85),(R u37 Z2284 37),Z3775⟩,⟨Z403,(R u28 Z1347 28),(R u56 Z2653 56),Z3933⟩,⟨Z600,(R (R u32 Z1630 32) u64 64),(R u121 Z2942 121),Z4021⟩,⟨(R Z826 u96 96),(R u37 Z1913 37),Z3458,Z4133⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1111 85),(R Z2376 u106 106),Z3828⟩,⟨Z465,(R u28 Z1402 28),(R u37 (R u21 Z2710 21) 37),Z3954⟩,⟨Z651,Z1735,Z3105,Z4042⟩,⟨Z921,(R u101 Z1987 101),Z3564,(R Z4159 u62 62)⟩⟩,⟨⟨Z176,(R u85 Z1170 85),Z2537,Z3883⟩,⟨Z499,(R u32 Z1514 32),(R Z2803 u120 120),Z3976⟩,⟨(R Z747 u47 47),Z1801,(R (R (R Z3234 u47 47) u59 59) u64 64),Z4064⟩,⟨Z968,Z2050,Z3649,Z968⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1040 u92 92),(R u42 Z2227 42),Z3721⟩,⟨Z300,(R u28 Z1300 28),Z2630,Z3919⟩,⟨Z546,Z1572,(R (R u56 Z2885 56) u64 64),Z4003⟩,⟨Z790,(R u101 Z1890 101),Z3337,Z4107⟩⟩,⟨⟨(R u65 Z70 65),(R u85 (R Z1075 u69 69) 85),(R u101 Z2317 101),Z3783⟩,⟨(R u1 Z408 1),Z1381,Z2663,Z3939⟩,⟨(R Z614 u92 92),(R u37 (R u1 Z1678 1) 37),(R u57 (R u42 Z2954 42) 57),Z4026⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1940 101),Z3500,(R Z4139 u62 62)⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1141 21),Z2450,Z3832⟩,⟨(R u42 Z474 42),(R u32 (R u28 Z1411 28) 32),(R u101 (R u85 Z2736 85) 101),Z3960⟩,⟨Z678,(R Z1760 u106 106),(R u121 Z3137 121),(R Z4048 u62 62)⟩,⟨Z925,(R u101 Z1998 101),Z3578,Z925⟩⟩,⟨⟨Z181,(R u56 (R u32 Z1197 32) 56),Z2565,Z3895⟩,⟨Z512,Z1536,(R u56 Z2815 56),Z3982⟩,⟨Z761,Z1818,Z3252,(R Z4084 u107 107)⟩,⟨Z972,(R u42 Z2130 42),Z3654,Z972⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1049 21),(R u42 Z2234 42),Z3756⟩,⟨(R Z352 u69 69),Z1320,Z2643,Z3923⟩,⟨(R Z562 u107 107),Z1597,(R u57 Z2925 57),Z4008⟩,⟨(R u32 Z797 32),(R u101 Z1895 101),Z3412,Z4113⟩⟩,⟨⟨(R u1 Z89 1),(R u21 Z1081 21),(R u42 Z2330 42),Z3789⟩,⟨(R u65 Z441 65),(R Z1390 u92 92),(R u124 Z2681 124),Z3943⟩,⟨Z619,(R u101 (R u65 Z1704 65) 101),(R u124 (R u121 Z3027 121) 124),(R Z4032 u62 62)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1959 37),Z3508,Z4143⟩⟩,⟨⟨Z157,(R u85 Z1156 85),(R (R Z2459 u47 47) u64 64),Z3840⟩,⟨(R u42 Z478 42),(R u85 Z1482 85),Z2753,Z3964⟩,⟨Z697,Z1770,(R u128 Z3187 128),Z4053⟩,⟨Z932,(R u56 Z2017 56),Z3614,Z932⟩⟩,⟨⟨Z185,Z1220,Z2586,Z3900⟩,⟨Z522,Z1546,(R Z2856 u120 120),Z3986⟩,⟨Z773,Z1842,(R u128 (R u124 Z3302 124) 128),Z4088⟩,⟨Z985,(R u42 (R Z2139 u41 41) 42),Z3666,Z985⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1019,(R (R Z2192 u41 41) u47 47),Z3708⟩,⟨Z262,(R u57 Z1242 57),Z2594,Z3909⟩,⟨Z532,(R u32 Z1560 32),(R u56 Z2869 56),Z3994⟩,⟨(R u32 Z780 32),Z1866,Z3321,(R Z4099 u62 62)⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1062 85),(R u124 Z2268 124),Z3762⟩,⟨Z400,(R Z1339 u122 122),(R u56 Z2648 56),(R Z3930 u107 107)⟩,⟨Z593,(R u32 Z1614 32),(R u121 Z2938 121),Z4017⟩,⟨Z814,(R u37 Z1907 37),Z3446,(R Z4128 u107 107)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1107 85),(R Z2353 u62 62),Z3824⟩,⟨Z455,(R u28 Z1397 28),Z2689,(R Z3951 u107 107)⟩,⟨Z647,(R u42 Z1727 42),(R u128 (R u124 Z3084 124) 128),Z4038⟩,⟨Z901,(R u37 Z1974 37),Z3525,(R Z4152 u62 62)⟩⟩,⟨⟨Z173,(R u85 Z1167 85),Z2488,Z3880⟩,⟨Z491,Z1500,Z2797,Z3972⟩,⟨Z721,Z1787,Z3211,Z4059⟩,⟨Z957,(R u56 Z2030 56),Z3632,Z957⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1036 u92 92),Z2223,Z3716⟩,⟨Z290,(R u121 Z1274 121),(R Z2618 u59 59),(R Z3916 u62 62)⟩,⟨Z541,Z1566,(R (R u56 Z2881 56) u64 64),Z4000⟩,⟨Z786,Z1870,Z3328,(R Z4104 u107 107)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1068 85),(R u37 Z2285 37),Z3776⟩,⟨Z404,(R u28 Z1349 28),(R u56 Z2654 56),Z3934⟩,⟨Z606,Z1659,(R u121 Z2943 121),Z4022⟩,⟨(R Z827 u96 96),(R u101 Z1932 101),Z3460,Z4134⟩⟩,⟨⟨(R u65 Z126 65),Z1129,(R Z2429 u107 107),Z3829⟩,⟨(R u42 Z466 42),(R u32 (R u28 Z1405 28) 32),(R u37 (R u21 Z2716 21) 37),Z3955⟩,⟨(R Z669 u69 69),Z1750,(R u57 Z3117 57),Z4043⟩,⟨Z922,(R u101 Z1995 101),Z3568,Z4160⟩⟩,⟨⟨Z177,(R u85 Z1171 85),Z2541,Z3884⟩,⟨Z502,(R Z1525 u62 62),Z2806,(R Z3979 u62 62)⟩,⟨(R Z748 u47 47),Z1810,(R (R (R Z3236 u47 47) u59 59) u64 64),Z4079⟩,⟨Z969,(R Z2058 u120 120),Z3651,Z969⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1041 u92 92),Z2228,Z3722⟩,⟨(R Z323 u5 5),(R u28 Z1302 28),Z2636,Z3920⟩,⟨Z550,Z1591,(R u57 Z2915 57),Z4004⟩,⟨(R u32 Z791 32),(R u101 Z1891 101),Z3339,Z4108⟩⟩,⟨⟨(R u65 Z71 65),Z1076,(R u101 Z2320 101),Z3784⟩,⟨(R u1 Z411 1),Z1384,(R u56 Z2666 56),Z3940⟩,⟨(R Z615 u92 92),(R u101 (R u65 Z1692 65) 101),(R u57 Z2955 57),Z4027⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1941 101),Z3501,Z4140⟩⟩,⟨⟨Z139,(R u21 Z1142 21),(R (R Z2456 u47 47) u64 64),Z3833⟩,⟨(R u42 Z475 42),Z1447,(R u101 (R u85 Z2742 85) 101),Z3961⟩,⟨Z681,(R Z1762 u106 106),(R u121 Z3138 121),Z4049⟩,⟨Z927,(R u101 Z2000 101),Z3579,Z927⟩⟩,⟨⟨Z182,(R u56 (R u32 Z1200 32) 56),Z2567,Z3896⟩,⟨Z516,Z1543,Z2832,Z3983⟩,⟨Z762,Z1821,Z3263,Z4085⟩,⟨Z980,(R u42 Z2132 42),Z3656,Z980⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1053 21),(R u42 Z2236 42),Z3758⟩,⟨Z360,Z1331,Z2644,Z3924⟩,⟨Z565,Z1598,(R (R u57 (R Z2929 u41 41) 57) u59 59),(R Z4013 u62 62)⟩,⟨Z804,(R u101 Z1896 101),Z3424,(R Z4124 u107 107)⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1085 21),(R u42 Z2336 42),Z3791⟩,⟨(R u65 Z443 65),(R Z1391 u92 92),(R u124 Z2682 124),Z3944⟩,⟨Z621,Z1712,(R u124 (R u121 Z3029 121) 124),Z4033⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1961 37),Z3519,(R Z4146 u62 62)⟩⟩,⟨⟨Z159,(R u85 Z1157 85),(R (R Z2460 u47 47) u64 64),Z3854⟩,⟨(R u42 Z479 42),(R u85 Z1487 85),(R u56 Z2765 56),Z3965⟩,⟨Z708,Z1773,(R u128 Z3188 128),(R Z4055 u107 107)⟩,⟨Z934,(R u56 Z2019 56),Z3615,Z934⟩⟩,⟨⟨Z186,(R (R Z1230 u96 96) u120 120),(R Z2588 u122 122),Z3901⟩,⟨Z525,(R Z1548 u96 96),(R u56 Z2862 56),Z3989⟩,⟨Z774,Z1843,(R u128 (R (R Z3314 u96 96) u120 120) 128),Z4089⟩,⟨Z988,(R u42 (R Z2140 u41 41) 42),Z3668,Z988⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1022,(R (R (R Z2193 u41 41) u47 47) u59 59),Z3712⟩,⟨Z284,(R u121 Z1265 121),Z2604,Z3911⟩,⟨Z533,(R u32 Z1561 32),(R u56 Z2875 56),(R Z3997 u107 107)⟩,⟨Z781,Z1867,Z3322,(R Z4100 u62 62)⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1064 85),(R u124 Z2269 124),Z3763⟩,⟨Z401,(R (R Z1340 u92 92) u122 122),Z2650,Z3931⟩,⟨Z595,(R u32 (R u28 Z1618 28) 32),(R u121 Z2939 121),Z4018⟩,⟨Z816,(R u37 Z1910 37),Z3447,(R (R Z4131 u62 62) u107 107)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1108 85),Z2365,Z3826⟩,⟨Z459,(R u32 (R u28 Z1399 28) 32),(R u124 Z2693 124),Z3952⟩,⟨Z648,(R u42 Z1729 42),(R u128 (R u124 Z3095 124) 128),(R Z4040 u107 107)⟩,⟨Z902,(R Z1983 u47 47),Z3540,Z4153⟩⟩,⟨⟨Z174,(R u85 Z1168 85),(R u57 Z2490 57),Z3881⟩,⟨Z496,(R u32 Z1501 32),Z2799,Z3973⟩,⟨Z723,Z1788,(R (R (R Z3232 u47 47) u59 59) u64 64),Z4060⟩,⟨Z959,(R u56 Z2031 56),Z3635,Z959⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1037 u92 92),(R u42 Z2224 42),Z3718⟩,⟨(R Z296 u69 69),(R u121 Z1277 121),(R Z2619 u59 59),Z3917⟩,⟨Z543,Z1569,(R (R u56 Z2883 56) u64 64),Z4001⟩,⟨(R u32 Z787 32),(R u37 (R Z1888 u5 5) 37),Z3331,Z4105⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1069 85),(R u101 Z2304 101),Z3780⟩,⟨Z405,(R Z1367 u59 59),Z2657,Z3935⟩,⟨(R Z612 u92 92),(R u37 (R u1 Z1666 1) 37),(R u121 Z2944 121),(R Z4024 u107 107)⟩,⟨Z830,(R u101 Z1935 101),Z3463,Z4135⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1133 21),(R Z2433 u107 107),Z3830⟩,⟨(R u42 Z469 42),(R u32 (R u28 Z1406 28) 32),(R u37 (R u21 Z2719 21) 37),Z3956⟩,⟨(R Z670 u69 69),Z1754,(R u57 Z3118 57),Z4044⟩,⟨Z923,(R u101 Z1996 101),Z3569,Z4161⟩⟩,⟨⟨Z178,Z1182,Z2562,Z3885⟩,⟨(R Z507 u106 106),Z1532,(R u56 Z2811 56),Z3980⟩,⟨(R Z749 u47 47),(R Z1813 u107 107),(R u128 Z3241 128),Z4080⟩,⟨Z970,(R u121 Z2109 121),Z3652,Z970⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1044 21),Z2230,Z3724⟩,⟨Z331,Z1313,Z2641,Z3921⟩,⟨Z555,Z1592,(R u57 Z2916 57),Z4005⟩,⟨(R u32 Z793 32),(R u101 Z1892 101),Z3341,Z4109⟩⟩,⟨⟨Z87,(R u21 Z1077 21),Z2325,Z3786⟩,⟨(R u65 Z434 65),(R Z1388 u92 92),(R u124 Z2675 124),Z3941⟩,⟨(R Z616 u92 92),(R u101 (R u65 Z1698 65) 101),(R u57 (R u42 Z2956 42) 57),Z4028⟩,⟨(R u21 (R u1 Z849 1) 21),Z1957,Z3505,Z4141⟩⟩,⟨⟨Z141,(R u21 Z1145 21),(R Z2457 u47 47),Z3835⟩,⟨Z476,(R u85 Z1475 85),(R u101 (R u85 Z2745 85) 101),Z3962⟩,⟨Z684,(R Z1763 u106 106),(R u121 Z3144 121),Z4051⟩,⟨Z929,Z2011,Z3602,Z929⟩⟩,⟨⟨Z183,(R u56 (R u32 Z1202 32) 56),Z2580,Z3897⟩,⟨Z519,Z1544,Z2850,Z3984⟩,⟨Z771,Z1839,(R u128 (R u124 Z3291 124) 128),Z4086⟩,⟨Z982,(R u42 Z2135 42),Z3663,Z982⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 (R Z1059 u5 5) 21),Z2241,Z3759⟩,⟨Z363,(R (R Z1336 u92 92) u122 122),Z2645,Z3926⟩,⟨Z566,(R Z1601 u96 96),(R u121 Z2935 121),(R Z4014 u62 62)⟩,⟨Z805,(R u101 Z1898 101),Z3430,(R Z4125 u107 107)⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1103 85),(R u42 Z2340 42),Z3792⟩,⟨(R u65 Z446 65),(R Z1392 u92 92),Z2683,Z3945⟩,⟨Z622,(R u42 Z1723 42),(R u121 Z3036 121),Z4034⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1962 37),Z3521,Z4147⟩⟩,⟨⟨Z160,(R u85 Z1158 85),(R Z2461 u64 64),Z3861⟩,⟨Z480,(R u85 Z1488 85),(R u56 Z2766 56),Z3968⟩,⟨Z718,Z1774,(R u128 Z3198 128),Z4056⟩,⟨Z936,(R u56 Z2025 56),Z3618,Z936⟩⟩,⟨⟨Z187,(R (R Z1232 u96 96) u120 120),(R Z2589 u122 122),Z3902⟩,⟨Z528,(R Z1550 u96 96),(R u56 Z2863 56),Z3990⟩,⟨Z775,Z1844,Z3317,Z4090⟩,⟨Z989,(R u42 (R Z2141 u41 41) 42),Z3670,Z989⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
