import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2613888 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11274838056) (lf 57349) (lf 57349)) (lf 3020201997) (lf 16040845519) (lf 811059)) (node (node (lf 92918464454789) (lf 16107044936) (lf 92918464454789) (lf 92918464454789)) (lf 12550824083) (lf 122610110881991) (lf 69827176415294)) (node (lf 10256777044238822162438) (lf 12685107381) (lf 140202699612375) (lf 3178801)) (node (lf 12148121765) (lf 127008023109831) (lf 15638257833) (lf 9663963152))) (node (node (node (lf 1089541) (lf 12080185396) (lf 1089541) (lf 1089541)) (lf 7449485359) (lf 101553310987325458780586000) (lf 1859763)) (node (node (lf 6493974569610265067656) (lf 15772336214) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 9002857884217955877012) (lf 1794139) (lf 16980582625)) (node (lf 2147647496) (lf 17114325175) (lf 53332488618016) (lf 3350935)) (node (lf 88859811120685952352403462) (lf 647245) (lf 62129722466349) (lf 11274616860))) (node (node (node (lf 13221798021) (lf 126456051843126) (lf 13221798021) (lf 13221798021)) (lf 1450033) (lf 14430150867) (lf 16712130743)) (node (node (lf 14161207443) (lf 16913317990) (lf 14161207443) (lf 14161207443)) (lf 9076653869361651925142) (lf 53332555817045) (lf 3326211)) (node (lf 999903581619568782) (lf 1597507) (lf 61029942616135) (lf 3342667)) (node (lf 57727112241189) (lf 1679437) (lf 69826438291503) (lf 11274616867))) (node (node (node (lf 13355901063) (lf 1925187) (lf 13355901063) (lf 13355901063)) (lf 11879653521) (lf 119311307415701) (lf 17114816731)) (node (lf 29139004465157) (lf 8254890043) (lf 1826911) (lf 3195173)) (node (lf 417827) (lf 14295867589) (lf 9076843046387410583718) (lf 3162467)) (node (lf 483373) (lf 1695823) (lf 62129856946225) (lf 15435874339)))) (node (node (node (node (lf 286739) (lf 117659019165736) (lf 286739) (lf 286739)) (lf 11879686285) (lf 53331750412361) (lf 2056437)) (node (node (lf 112161729912964) (lf 117661971955796) (lf 112161729912964) (lf 112161729912964)) (lf 32988906012692) (lf 8191327264458147414166) (lf 17114816703)) (node (lf 12282159239) (lf 16980091061) (lf 17114587351) (lf 3326257)) (node (lf 1368103) (lf 963883583311200390) (lf 16712016041) (lf 100065222246416))) (node (node (node (lf 2483200005) (lf 126455917625396) (lf 2483200005) (lf 2483200005)) (lf 4228243471) (lf 132505178595473) (lf 2040053)) (node (node (lf 7674638256168252850312) (lf 139652339056726) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 34638307581975) (lf 6376087635) (lf 2072801)) (node (lf 14698111123) (lf 140200551866551) (lf 13060772241828601151522) (lf 3293509)) (node (lf 100616656707719) (lf 876623) (lf 16175177901) (lf 1597468))) (node (node (node (lf 4764803079) (lf 136351656640566) (lf 4764803079) (lf 4764803079)) (lf 62125695672361) (lf 14430134419) (lf 16577781975)) (node (node (lf 1946329107) (lf 16643981419) (lf 1946329107) (lf 1946329107)) (lf 12416639157) (lf 53332555767837) (lf 3326217)) (node (lf 2214830097) (lf 811075) (lf 61029808136231) (lf 3162451)) (node (lf 468396903785332744) (lf 6241755205) (lf 132507192058063) (lf 12214255651))) (node (node (node (lf 4899020807) (lf 16643981379) (lf 4899020807) (lf 4899020807)) (lf 1466419) (lf 9003002018649834406036) (lf 16980599005)) (node (lf 117110136283283) (lf 4501284810151336230938) (lf 69825498701911) (lf 3162407)) (node (lf 1466531) (lf 1630279) (lf 66528037642343) (lf 3342691)) (node (lf 1433773) (lf 6375989319) (lf 508967238281003056) (lf 1335403)))) (node (node (node (node (lf 1335429) (lf 15771959336) (lf 1335429) (lf 1335429)) (lf 15906218149) (lf 53331750395977) (lf 2056439)) (node (node (lf 11745239183) (lf 15772319828) (lf 11745239183) (lf 11745239183)) (lf 99517816152213) (lf 9076798001593970114710) (lf 9408965512754617893054)) (node (lf 963870385950048390) (lf 69823216705591) (lf 53332690051153) (lf 3277117)) (node (lf 56628540153895) (lf 44535120453641) (lf 909419) (lf 117657408552976))) (node (node (node (lf 10000343173) (lf 136351522422836) (lf 10000343173) (lf 10000343173)) (lf 12819243183) (lf 1080987069898653840) (lf 16980549845)) (node (node (lf 5570224147) (lf 131956428636256) (lf 5570224147) (lf 5570224147)) (lf 34088551759894) (lf 14967087323) (lf 1144052860462170336)) (node (lf 33537319477275) (lf 17114325167) (lf 15906414757) (lf 3227975)) (node (lf 127005875364007) (lf 1679555) (lf 9298240007368015970476) (lf 15033171996))) (node (node (node (lf 2582715319200744800263) (lf 1597512) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 11879702697) (lf 50583239802948) (lf 16712114393)) (node (node (lf 46731190509587) (lf 17046683755) (lf 46731190509587) (lf 46731190509587)) (lf 16711622839) (lf 12839352759550854397980) (lf 3227927)) (node (lf 1297089471455658000) (lf 1859779) (lf 495453140528185382) (lf 3178845)) (node (lf 101716168319113) (lf 14027432077) (lf 131407143362735) (lf 1335363))) (node (node (node (lf 4899020805) (lf 17046683715) (lf 4899020805) (lf 4899020805)) (lf 3959873587) (lf 1761367) (lf 9335178535360133824700)) (node (lf 1237015) (lf 16845889723) (lf 12913153249393756520526) (lf 3309863)) (node (lf 29139809902597) (lf 47833655336967) (lf 66527500754985) (lf 3211631)) (node (lf 1532079) (lf 7449731087) (lf 16175194349) (lf 16643981347)))) (node (node (node (node (lf 1597575) (lf 139649252048936) (lf 1597575) (lf 1597575)) (lf 8707709976289488437388) (lf 62128917192777) (lf 2056419)) (node (node (lf 927837190414786694) (lf 139652204838996) (lf 927837190414786694) (lf 927837190414786694)) (lf 6936804533563976614036) (lf 123159866687700) (lf 17114800353)) (node (lf 2214764553) (lf 12819325111) (lf 53332622934096) (lf 3244351)) (node (lf 56628540137479) (lf 468418346611163204) (lf 1958123) (lf 16912613392))) (node (node (node (lf 11074117765) (lf 12214403126) (lf 11074117765) (lf 11074117765)) (lf 16040452263) (lf 5704933395) (lf 16443416757)) (node (node (lf 12013707411) (lf 15435915366) (lf 12013707411) (lf 12013707411)) (lf 105015642742935) (lf 14698569883) (lf 3227907)) (node (lf 51131384602653) (lf 1548465) (lf 1099005867595432100) (lf 3195211)) (node (lf 8486285992611741450374) (lf 1794255) (lf 62129856897071) (lf 16107044892))) (node (node (node (lf 10134610055) (lf 14362894422) (lf 10134610055) (lf 10134610055)) (lf 11879686313) (lf 121510330785989) (lf 8523833403)) (node (node (lf 5704491029) (lf 139654083887216) (lf 5704491029) (lf 5704491029)) (lf 136901614280873) (lf 139103322218709) (lf 3244315)) (node (lf 15100813457) (lf 46734143692805) (lf 131407143297191) (lf 3211615)) (node (lf 8560118005452542083208) (lf 15906611405) (lf 9372026984762365821102) (lf 14228414548))) (node (node (node (lf 40134926016521) (lf 15033172040) (lf 40134926016521) (lf 40134926016521)) (lf 12550840499) (lf 51682885648406) (lf 69827243532351)) (node (lf 5838659591) (lf 1548349) (lf 15101321435) (lf 3244331)) (node (lf 11611218085) (lf 98531217821735768226848834) (lf 62129453998121) (lf 3252619)) (node (lf 3288703013) (lf 16040730831) (lf 1007715) (lf 17046683683))))) (node (node (node (node (node (lf 155653) (lf 13087604776) (lf 155653) (lf 155653)) (lf 7315234853) (lf 16040714383) (lf 679987)) (node (node (lf 79174032212100) (lf 16643981384) (lf 79174032212100) (lf 79174032212100)) (lf 6863008549520194945170) (lf 119311441649815) (lf 69826371108926)) (node (lf 12282159251) (lf 16980091067) (lf 14967070935) (lf 3211569)) (node (lf 11611185285) (lf 118211393151111) (lf 132506789404841) (lf 10939924496))) (node (node (node (lf 1409359877) (lf 116560312827956) (lf 1409359877) (lf 1409359877)) (lf 4228243495) (lf 101553901283135817486237712) (lf 1728691)) (node (node (lf 7674566190327676371080) (lf 131955757547606) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 9002857885867424645268) (lf 6376104027) (lf 2072825)) (node (lf 1270064574820999186) (lf 1564847) (lf 15101305041) (lf 3178821)) (node (lf 100617059377319) (lf 745549) (lf 1639370194860736556) (lf 12080021532))) (node (node (node (lf 1105927) (lf 12214689846) (lf 1105927) (lf 1105927)) (lf 26941189333009) (lf 14698586323) (lf 17114783975)) (node (node (lf 14161240211) (lf 139653412798566) (lf 14161240211) (lf 14161240211)) (lf 9076626847213796245654) (lf 53332555816989) (lf 3350935)) (node (lf 999903581619536014) (lf 565315) (lf 61029808365639) (lf 3178833)) (node (lf 26940786663433) (lf 5436448837) (lf 110620845065368920025317422) (lf 11275624488))) (node (node (node (lf 13356032135) (lf 1597547) (lf 13356032135) (lf 13356032135)) (lf 16174686377) (lf 121510330671253) (lf 17114816699)) (node (lf 46731190509573) (lf 4228341811) (lf 53332690034775) (lf 3227941)) (node (lf 811043) (lf 13758931077) (lf 9076870068535266164902) (lf 3195235)) (node (lf 876591) (lf 5436465223) (lf 62129856716849) (lf 15436374118)))) (node (node (node (node (lf 9518817198302440767492) (lf 123156577386536) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906250925) (lf 62127843434569) (lf 2007267)) (node (node (lf 1216014783430656015) (lf 123159530176596) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 29140413874196) (lf 9076798002144061571222) (lf 17114783983)) (node (lf 14429642887) (lf 16980091053) (lf 17114587343) (lf 3277107)) (node (lf 30239724216359) (lf 1035941177349128326) (lf 1117024664621465768) (lf 13087408144))) (node (node (node (lf 4630683653) (lf 12080472116) (lf 4630683653) (lf 4630683653)) (lf 7449600047) (lf 123709085556881) (lf 16712114389)) (node (node (lf 7674638256168252833928) (lf 126458870415456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 34088551858214) (lf 8255168603) (lf 2040049)) (node (lf 14698373275) (lf 12819292335) (lf 1892579) (lf 3342661)) (node (lf 127005875314855) (lf 876635) (lf 16980484301) (lf 589852))) (node (node (node (lf 2617434119) (lf 16912924726) (lf 2617434119) (lf 2617434119)) (lf 62125695639569) (lf 8043744303020015894674) (lf 16577781943)) (node (node (lf 3556941843) (lf 16644923512) (lf 3556941843) (lf 3556941843)) (lf 101717107974313) (lf 53332555702301) (lf 3178765)) (node (lf 6509830173) (lf 1614019) (lf 495453140528414790) (lf 3277139)) (node (lf 468400752277372936) (lf 7315497029) (lf 132507192058031) (lf 12215148598))) (node (node (node (lf 40134925950983) (lf 16644595832) (lf 40134925950983) (lf 40134925950983)) (lf 3691421747) (lf 9002984002601856041108) (lf 139105067180221)) (node (lf 117110136283269) (lf 12819341499) (lf 69825498701903) (lf 3211559)) (node (lf 1859747) (lf 47834058006599) (lf 62129454243913) (lf 3178861)) (node (lf 1417379) (lf 7449731143) (lf 4169459615997977296944) (lf 1925283)))) (node (node (node (node (lf 1597573) (lf 131952670539816) (lf 1597573) (lf 1597573)) (lf 12684992653) (lf 62127843418185) (lf 2023651)) (node (node (lf 13892722831) (lf 131955623329876) (lf 13892722831) (lf 13892722831)) (lf 103916265447589) (lf 123709622509781) (lf 17114833145)) (node (lf 2214780949) (lf 69823216672815) (lf 53332690051105) (lf 3309885)) (node (lf 56627600613383) (lf 57729259986953) (lf 876643) (lf 123154966773776))) (node (node (node (lf 11074084997) (lf 16912908340) (lf 11074084997) (lf 11074084997)) (lf 16040468655) (lf 1728595) (lf 16980549813)) (node (node (lf 3025491222364862709779) (lf 136354475212896) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 105015777091751) (lf 16846135515) (lf 3162371)) (node (lf 51129505521691) (lf 1564857) (lf 1099008067021586628) (lf 3293511)) (node (lf 127005875298439) (lf 1794253) (lf 1957999) (lf 15435874332))) (node (node (node (lf 10134560903) (lf 14227767363) (lf 10134560903) (lf 10134560903)) (lf 97318524493969) (lf 50583239802900) (lf 9187586568371679461560)) (node (node (lf 46732801122323) (lf 17047576702) (lf 46732801122323) (lf 46732801122323)) (lf 136901614297257) (lf 123709890978005) (lf 3277079)) (node (lf 1319057) (lf 1613893) (lf 495452590436827174) (lf 3277149)) (node (lf 6789194545579406164104) (lf 14832738501) (lf 140203773255855) (lf 1597603))) (node (node (node (lf 40134925950981) (lf 17047249022) (lf 40134925950981) (lf 40134925950981)) (lf 3691405331) (lf 52232641470535) (lf 2089087)) (node (lf 3691175955) (lf 12550824091) (lf 12913288357932669026382) (lf 3326247)) (node (lf 10773096719422698307588) (lf 56629748359175) (lf 57731273269289) (lf 3244399)) (node (lf 1925295) (lf 4058707078566841466894) (lf 16175177961) (lf 16644333688)))) (node (node (node (node (lf 1335443) (lf 100067638165556) (lf 1335443) (lf 1335443)) (lf 1433647) (lf 53331750363153) (lf 2056403)) (node (node (lf 26940249612297) (lf 123159664394326) (lf 26940249612297) (lf 26940249612297)) (lf 9002857885867424759972) (lf 136354006221012) (lf 2089209)) (node (lf 2147663892) (lf 1564859) (lf 436900847076114464) (lf 3277119)) (node (lf 88858040197222780681601030) (lf 468414498119122952) (lf 1925347) (lf 139647641436176))) (node (node (node (lf 13221601413) (lf 116560447045686) (lf 13221601413) (lf 13221601413)) (lf 16040583343) (lf 6107619411) (lf 17114800375)) (node (node (lf 14161191059) (lf 15772467302) (lf 14161191059) (lf 14161191059)) (lf 135801968320663) (lf 16846119067) (lf 3252619)) (node (lf 855771900466610318) (lf 1548449) (lf 1099008066618687652) (lf 3244363)) (node (lf 1384489) (lf 1794243) (lf 69826572574799) (lf 16643981340))) (node (node (node (lf 11208351879) (lf 15033172035) (lf 11208351879) (lf 11208351879)) (lf 97318390276241) (lf 117112149942421) (lf 17114833147)) (node (node (lf 3556941829) (lf 16913465464) (lf 3556941829) (lf 3556941829)) (lf 16711622825) (lf 139103053717709) (lf 3211553)) (node (lf 1335331) (lf 46734412128261) (lf 9076870068535266394310) (lf 3293535)) (node (lf 8560118009301034123400) (lf 14832738445) (lf 9372022478413690945710) (lf 14362632278))) (node (node (node (lf 4899282953) (lf 15435874376) (lf 4899282953) (lf 4899282953)) (lf 12148170899) (lf 47834259308566) (lf 69826438225983)) (node (lf 5838921751) (lf 33539064504349) (lf 123710025162959) (lf 3260715)) (node (lf 99517145063557) (lf 98530627489893313900199942) (lf 66527500509225) (lf 3187075)) (node (lf 4094042157) (lf 14966972615) (lf 1007699) (lf 17046986878))))) (node (node (node (node (node (lf 548869) (lf 11274879016) (lf 548869) (lf 548869)) (lf 7315365933) (lf 8781650092566125265038) (lf 67076786634802)) (node (node (lf 92368171745412) (lf 2064456) (lf 92368171745412) (lf 92368171745412)) (lf 1482805) (lf 135804250415255) (lf 572024230268092478)) (node (lf 14429642899) (lf 139100906021045) (lf 140202699579599) (lf 3244337)) (node (lf 12148056197) (lf 127007486173319) (lf 136904835915945) (lf 92368640737296))) (node (node (node (lf 2483101701) (lf 117659824472116) (lf 2483101701) (lf 2483101701)) (lf 3154436111) (lf 101553901350691461298487312) (lf 9224480056518695862450)) (node (node (lf 7674638247921714299016) (lf 136353804124246) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1499191) (lf 6241869907) (lf 16980517089)) (node (lf 1270064576834273307) (lf 2089151) (lf 8302034753247350751392) (lf 3227973)) (node (lf 96218610196615) (lf 876621) (lf 16980517101) (lf 12214255644))) (node (node (node (lf 1543577607) (lf 15772074038) (lf 1543577607) (lf 1543577607)) (lf 62125695688745) (lf 14295916691) (lf 17114783959)) (node (node (lf 7748434236364146507923) (lf 16107044971) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 9076653869361651826838) (lf 51133398294557) (lf 3211529)) (node (lf 999903581216882830) (lf 581699) (lf 61029808365607) (lf 3260753)) (node (lf 26940786647049) (lf 6241787981) (lf 110621361578709332567638062) (lf 12080021539))) (node (node (node (lf 1122313) (lf 16107044931) (lf 1122313) (lf 1122313)) (lf 132503030800529) (lf 9003002018649834406084) (lf 16846119099)) (node (lf 46732801187861) (lf 4228341787) (lf 69825498701915) (lf 3309861)) (node (lf 1351843) (lf 14295801989) (lf 9076870067985174806694) (lf 3228003)) (node (lf 876603) (lf 6376005711) (lf 62129722499121) (lf 876579)))) (node (node (node (node (lf 1106053) (lf 126455112319016) (lf 1106053) (lf 1106053)) (lf 12684992677) (lf 62128917192783) (lf 2007251)) (node (node (lf 1216014783430647814) (lf 126458065109076) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 32988905898004) (lf 9076770979996205891734) (lf 17114718399)) (node (lf 14429905047) (lf 139100905971885) (lf 9371954918371161194702) (lf 3309875)) (node (lf 56628003282983) (lf 44535120453701) (lf 1925227) (lf 9664266256))) (node (node (node (lf 4630814725) (lf 15772057652) (lf 4630814725) (lf 4630814725)) (lf 4058562945784431820814) (lf 1080987069898670284) (lf 16712114357)) (node (node (lf 1204243) (lf 15033262176) (lf 1204243) (lf 1204243)) (lf 34088551858198) (lf 6376087579) (lf 2040033)) (node (lf 119859250946194) (lf 140200551833775) (lf 15235326117) (lf 3162439)) (node (lf 127004935774343) (lf 12175328519692063703106) (lf 16980484269) (lf 14227767324))) (node (node (node (lf 4764917767) (lf 139650191573046) (lf 4764917767) (lf 4764917767)) (lf 11215841098488869093392) (lf 1744981) (lf 16577650871)) (node (node (lf 5704425491) (lf 2064491) (lf 5704425491) (lf 5704425491)) (lf 136901614297269) (lf 51132995575837) (lf 3162383)) (node (lf 53328528777233) (lf 1630403) (lf 495453140528414758) (lf 3293523)) (node (lf 468400752277356552) (lf 7315628109) (lf 140203773452495) (lf 548899))) (node (node (node (lf 1140924421) (lf 2064451) (lf 1140924421) (lf 1140924421)) (lf 3959857203) (lf 9003002017000365523092) (lf 16980484317)) (node (lf 98966046916740) (lf 16845873339) (lf 69825364451415) (lf 3227943)) (node (lf 1351717) (lf 56630151028807) (lf 62129454243881) (lf 3309933)) (node (lf 1532077) (lf 5302181903) (lf 508967238012370992) (lf 16107044899)))) (node (node (node (node (lf 1204359) (lf 136350717116456) (lf 1204359) (lf 1204359)) (lf 15906349229) (lf 62128917192781) (lf 2023635)) (node (node (lf 11745222791) (lf 136353669906516) (lf 11745222791) (lf 11745222791)) (lf 101716973625493) (lf 136903762043093) (lf 17114833121)) (node (lf 1543675913) (lf 1432179320012849198) (lf 53332689952801) (lf 3326269)) (node (lf 30239724199943) (lf 44535120437257) (lf 1007723) (lf 131951059927056))) (node (node (node (lf 13221568645) (lf 139650057355316) (lf 13221568645) (lf 13221568645)) (lf 12819226791) (lf 5839167571) (lf 2007253)) (node (node (lf 10134659219) (lf 16913268832) (lf 10134659219) (lf 10134659219)) (lf 101717107859607) (lf 16846151899) (lf 3187075)) (node (lf 33537319477269) (lf 1564849) (lf 1099008067021586596) (lf 3342663)) (node (lf 6715398561535624495238) (lf 1925325) (lf 69826572574823) (lf 876572))) (node (node (node (lf 11208302727) (lf 14228676692) (lf 11208302727) (lf 11208302727)) (lf 11879702673) (lf 46734747664404) (lf 2056315)) (node (node (lf 1946329093) (lf 136355548954736) (lf 1946329093) (lf 1946329093)) (lf 12416622761) (lf 139103053766869) (lf 3326231)) (node (lf 15100813457) (lf 46734412161093) (lf 128108608413863) (lf 3293533)) (node (lf 8560118009301034123428) (lf 15906480325) (lf 9372026984762366017710) (lf 589859))) (node (node (node (lf 2751602697) (lf 14227767368) (lf 2751602697) (lf 2751602697)) (lf 92484965266054652776169490) (lf 52232641372183) (lf 69827243663455)) (node (lf 5838659603) (lf 16845856923) (lf 12913288357382577635406) (lf 3162411)) (node (lf 10773132750418740527108) (lf 56630687948871) (lf 66528037642313) (lf 3285391)) (node (lf 1053944579064430754) (lf 14027448519) (lf 16175177905) (lf 2064419)))) (node (node (node (node (lf 1597587) (lf 12080144436) (lf 1597587) (lf 1597587)) (lf 3288719399) (lf 62127843385361) (lf 2056371)) (node (node (lf 44533509529617) (lf 126458199326806) (lf 44533509529617) (lf 44533509529617)) (lf 9002857885867424759956) (lf 136354476007638) (lf 2089201)) (node (lf 1476558856) (lf 12819292335) (lf 53332622934048) (lf 3309887)) (node (lf 88859811120685952419553314) (lf 468418346611163144) (lf 2056427) (lf 286748))) (node (node (node (lf 11074183301) (lf 117659958689846) (lf 11074183301) (lf 11074183301)) (lf 16040452239) (lf 5839151123) (lf 16712130791)) (node (node (lf 10403111059) (lf 131956831289446) (lf 10403111059) (lf 10403111059)) (lf 7010591510958326464662) (lf 9224371956933029675162) (lf 3260675)) (node (lf 999887088542466190) (lf 1515697) (lf 1099008067021340836) (lf 3260747)) (node (lf 26940786663461) (lf 1925339) (lf 69826572574767) (lf 2064412))) (node (node (node (lf 13355835527) (lf 15033983072) (lf 13355835527) (lf 13355835527)) (lf 132503030833321) (lf 121510599237829) (lf 16980599003)) (node (node (lf 5704425477) (lf 139654620758136) (lf 5704425477) (lf 5704425477)) (lf 4228358203) (lf 1008927827197329612) (lf 3326241)) (node (lf 303139) (lf 11953832472922519257092) (lf 9076870068535266394278) (lf 3318163)) (node (lf 8560118009301034107016) (lf 15906480269) (lf 1974385) (lf 15033172003))) (node (node (node (lf 79791760605864921497911300) (lf 876616) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12550856883) (lf 51682885550102) (lf 69827176546398)) (node (lf 47832446984211) (lf 33538661785629) (lf 140202833862871) (lf 3309867)) (node (lf 12148088997) (lf 98531217785703672605851654) (lf 16175145191) (lf 3219847)) (node (lf 7315267629) (lf 16040714439) (lf 1007667) (lf 98967321215016))))) (node (node (node (node (node (lf 155655) (lf 116559507521576) (lf 155655) (lf 155655)) (lf 11879686309) (lf 1712209) (lf 2023669)) (node (node (lf 9887797121271134789636) (lf 17046683720) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 32988906012708) (lf 9076798002144061571270) (lf 17114816751)) (node (lf 118209782145171) (lf 12685058221) (lf 14967038159) (lf 3309873)) (node (lf 6641602578041397330052) (lf 127008023044231) (lf 16175145129) (lf 98965710602256))) (node (node (node (lf 4630585349) (lf 123157382692916) (lf 4630585349) (lf 4630585349)) (lf 7449468967) (lf 123709085573265) (lf 16980582645)) (node (node (lf 7674638256168252850316) (lf 16913186902) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 34638307680279) (lf 8255152219) (lf 2072817)) (node (lf 12550627475) (lf 12819325111) (lf 1859683) (lf 3260741)) (node (lf 127005338443943) (lf 745551) (lf 16175177933) (lf 548892))) (node (node (node (lf 2617319431) (lf 131953610063926) (lf 2617319431) (lf 2617319431)) (lf 26941055115281) (lf 14698602707) (lf 17114783927)) (node (node (lf 1220629) (lf 16108052592) (lf 1220629) (lf 1220629)) (lf 9076653868811560468630) (lf 53332555767885) (lf 3227913)) (node (lf 1318945) (lf 680003) (lf 56631493189671) (lf 3342673)) (node (lf 468400752277372964) (lf 7315529805) (lf 140203907735783) (lf 12080930868))) (node (node (node (lf 2751537159) (lf 16107724912) (lf 2751537159) (lf 2751537159)) (lf 16174686353) (lf 8117540287063797563540) (lf 9372081034554964132026)) (node (lf 46732801122309) (lf 8254906427) (lf 53332690001999) (lf 3326245)) (node (lf 1368227) (lf 954875284410613892) (lf 1908841) (lf 3309923)) (node (lf 10994736881380318609442) (lf 7449747535) (lf 508967238281003088) (lf 1925155)))) (node (node (node (node (lf 1204357) (lf 11275165736) (lf 1204357) (lf 1204357)) (lf 11611185293) (lf 62127843434513) (lf 2007219)) (node (node (lf 9731956871) (lf 14227955796) (lf 9731956871) (lf 9731956871)) (lf 103915996995749) (lf 9076798002144061472918) (lf 140204578824383)) (node (lf 118209782145159) (lf 1564735) (lf 1843297) (lf 3178813)) (node (lf 30239321546759) (lf 40136939708425) (lf 893035) (lf 116557896908816))) (node (node (node (lf 9463472261) (lf 131953475846196) (lf 9463472261) (lf 9463472261)) (lf 11879702695) (lf 1080987069898670224) (lf 2072821)) (node (node (lf 1543675923) (lf 15772418144) (lf 1543675923) (lf 1543675923)) (lf 30239925518358) (lf 4501428942933745877018) (lf 1974497)) (node (lf 18143888236565) (lf 17114325175) (lf 15637979301) (lf 3211591)) (node (lf 100617059360903) (lf 1695949) (lf 15906480301) (lf 14362001436))) (node (node (node (lf 4765048839) (lf 589891) (lf 4765048839) (lf 4765048839)) (lf 11216124826914795126800) (lf 51132995510293) (lf 2039929)) (node (node (lf 29139004465171) (lf 2064619) (lf 29139004465171) (lf 29139004465171)) (lf 12416639145) (lf 12839366271999406604316) (lf 3211535)) (node (lf 6509830161) (lf 1728707) (lf 468430992672604198) (lf 3342675)) (node (lf 128104447402149) (lf 14027432133) (lf 140203773452463) (lf 1597475))) (node (node (node (lf 2751537157) (lf 2064579) (lf 2751537157) (lf 2751537157)) (lf 3557187603) (lf 9003002018649834291348) (lf 16980484285)) (node (lf 116558232961156) (lf 12819325083) (lf 69825364418639) (lf 3260711)) (node (lf 29140078370853) (lf 56630687899719) (lf 66527500755017) (lf 3342701)) (node (lf 1433763) (lf 7449862223) (lf 508966138500743216) (lf 16107462768)))) (node (node (node (node (lf 1335431) (lf 16912810024) (lf 1335431) (lf 1335431)) (lf 15906218125) (lf 53331750395921) (lf 2023603)) (node (node (lf 13892968591) (lf 16913170516) (lf 13892968591) (lf 13892968591)) (lf 103915996881045) (lf 136904298930389) (lf 2089213)) (node (lf 2214780937) (lf 1432213954964701230) (lf 53332555735073) (lf 3211583)) (node (lf 56628540203047) (lf 57729259970569) (lf 1941739) (lf 136349106503696))) (node (node (node (lf 10000375941) (lf 13087719478) (lf 10000375941) (lf 10000375941)) (lf 11745419407) (lf 6107603027) (lf 2007221)) (node (node (lf 10403094675) (lf 139653010145376) (lf 10403094675) (lf 10403094675)) (lf 100617327796375) (lf 14967070875) (lf 3195139)) (node (lf 51129505521685) (lf 12685090993) (lf 1062977070576468132) (lf 3162443)) (node (lf 8486322024707362447522) (lf 1695939) (lf 62129856897103) (lf 1925148))) (node (node (node (lf 13355786375) (lf 14362001475) (lf 13355786375) (lf 13355786375)) (lf 132503030849681) (lf 50583239688212) (lf 8523833435)) (node (node (lf 3557007381) (lf 16913399920) (lf 3557007381) (lf 3557007381)) (lf 16711622837) (lf 123709890928845) (lf 3195163)) (node (lf 1843361) (lf 42336097181701) (lf 127008828350631) (lf 3342685)) (node (lf 8560081976655523119240) (lf 13758931085) (lf 8855513644349823500462) (lf 1335368))) (node (node (node (lf 4899086345) (lf 14362001480) (lf 4899086345) (lf 4899086345)) (lf 12282405043) (lf 51682885648454) (lf 69827243663423)) (node (lf 3691175943) (lf 9224227824150620029082) (lf 123710025195735) (lf 3195179)) (node (lf 99517413531813) (lf 56630687883271) (lf 66528037642281) (lf 3342703)) (node (lf 1417261) (lf 14966989007) (lf 8892402629997261095088) (lf 2064547)))) (node (node (node (node (lf 873787397950718084) (lf 13087703092) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228259887) (lf 62128917192721) (lf 1859795)) (node (node (lf 2951695233922430500872) (lf 14362173526) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 9002839869819446395028) (lf 136354476007636) (lf 2089185)) (node (lf 2147663880) (lf 1564855) (lf 53332622835744) (lf 3326271)) (node (lf 88859811084653856798556166) (lf 468418346611146760) (lf 1941613) (lf 1335324))) (node (node (node (lf 13221666949) (lf 123157516910646) (lf 13221666949) (lf 13221666949)) (lf 8781505959783715618958) (lf 102157552558725185994768402) (lf 16712130775)) (node (node (lf 12013723795) (lf 136354877866086) (lf 12013723795) (lf 12013723795)) (lf 9076653869361651925158) (lf 1810525) (lf 3293443)) (node (lf 999903581619568790) (lf 855787295642878112) (lf 1892455) (lf 3293515)) (node (lf 22542605918217) (lf 1053962173398220994) (lf 69826438291535) (lf 17046683676))) (node (node (node (lf 11208417415) (lf 15436636262) (lf 11208417415) (lf 11208417415)) (lf 11879686289) (lf 121510599237781) (lf 16980598971)) (node (node (lf 5704687637) (lf 17047715966) (lf 5704687637) (lf 5704687637)) (lf 4094124083) (lf 1135030266232520908) (lf 3178789)) (node (lf 319523) (lf 11953868503918561476612) (lf 8781695141208057757862) (lf 3342687)) (node (lf 385069) (lf 8707854109071898083468) (lf 62129856946257) (lf 15033720928))) (node (node (node (lf 92918464454791) (lf 1925192) (lf 92918464454791) (lf 92918464454791)) (lf 12282388627) (lf 119311441748167) (lf 69827176546366)) (node (lf 47832446984199) (lf 1423171021246398492) (lf 15101321431) (lf 3326251)) (node (lf 11342749829) (lf 98531217821735768159698950) (lf 16712016103) (lf 9663905808)) (node (lf 4094009381) (lf 13893165199) (lf 811091) (lf 100066832859176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x211a470c36f08ed 0xb12471c8410ad2 0x46a15ec2bd0c2e 0x183c15142c581be) (w 0x9dc16042998532 0x239621a84788547 0xa22473c5fb0d01 0x23ae13588e981be)) (q (w 0x14f2476c36f08f9 0xaaa29bc5370c16 0x5cc0f383130316 0x1ad435d86df0df2) (w 0x14f600586b30d72 0x23be30b86210ab9 0xa82478c0fb0235 0x23ce311845b02fa))) (q (q (w 0x11e247ac5fd0559 0x183423348f78c06 0x9ac156446788de 0x23e621a845288df) (w 0x122424586490715 0x122430a848e91f7 0x9fc13e812c8913 0x1bbe3ba86ee891f)) (q (w 0x23f641785a51065 0x1a8c47fc6ad1169 0x240e0ab88b49203 0x241618d832303e9) (w 0x237a483c17d03b1 0x242e34d89098d46 0x17b2486c77d0e71 0x1a5c46e490f8ad2)))) (q (q (q (w 0xb02488c90b11b6 0xb02489c647065e 0x17ec33e49158c9a 0xbda48cc477122f) (w 0x1df436b491b8cbe 0x247630b829c8daf 0xaaa48fc25903e9 0xa2a114c229044a)) (q (w 0x1d7439f492184d6 0x248e0f383ad0dfa 0x2496074827b0539 0xfb61f683f11231) (w 0xfc60f386c30dfd 0xaf237fc6470581 0x1b4248cc31f0352 0x1b0c36a46d18ef2))) (q (q (w 0x81e10381f48dab 0x21ae3f9886b003d 0x7d2493c1a30579 0x10d422a43298652) (w 0x24ae32b86809253 0x24b630a86230585 0x1152497c65d0979 0x1bf40f349318c06)) (q (w 0x24ce1fe85da8dfb 0x7a49ac64d0585 0x12cc31280bf06ca 0x11a423583d3077e) (w 0x24de315887f02ce 0x7c01f803d0a71 0x59c47d8937016a 0x14ca47dc62b0882))))) (q (q (q (q (w 0x12c41df83d907a6 0xefa49bc87f0c56 0x2e431284b506c2 0x11a4232803f003e) (w 0x110431588fb126e 0xd3443f838910ea 0x155403181670c7a 0x1a8c45348fb8aae)) (q (w 0x24e61b08464926f 0xa1a49dc6290ca5 0xf542d8493d84d6 0xfec25b850c927f) (w 0x189225bc1430276 0x180c144450d8cca 0x250627484768ccb 0x13a44a1c4190a3d))) (q (q (w 0xeb44868770928b 0xd4c1cc47718b86 0x252613582aa928f 0x1be44a5c7790d71) (w 0x8442d8494d8016 0x7724a7c5330a72 0x25462d8820b0422 0xc36182830d03e9)) (q (w 0x1cea4a9c3690731 0x252e1d6800b1296 0x5124aac02d0391 0x6241574957825a) (w 0x256e1b2894e92b3 0xa6a4aec5ab0a69 0x1b0c360495f8302 0x1b0e13d80c48d83)))) (q (q (q (w 0x14e410585f5127d 0xb640be853503ba 0x24fe16d89508beb 0xb024b0c27d0c49) (w 0x1c8c1ae4963863e 0xeb439b89658d6a 0x25a613e81f492cf 0x18924b5c4190a31)) (q (w 0x394229496d8cba 0xd4c29c496f8992 0x25ce2fe82aa92e3 0x114c06f86030515) (w 0x25de20c852092eb 0x7d24bcc1890561 0x10641ce46638cc6 0x25f603d897b8af2))) (q (q (w 0xaba4bfc0fb08f9 0x13a44bf498184d6 0x260e2bc81ca92ff 0x147a4c2c0d70f7d) (w 0x3643d14987883e 0x1aec35c800a9313 0x1aee31485328d73 0x11ea4c5c075023d)) (q (w 0x263e21a898d81f6 0x14324c8c50f0931 0x3c408d450d888e 0x6c44b482c09327) (w 0x3643d2499582ce 0x266613b829a932f 0x1e924cdc1a703e9 0x37c490499d8296)))))) (q (q (q (q (q (w 0x26860a587a2933f 0xe724a6c94d03cd 0x37c4ba49a380f6 0x25c60b68970934b) (w 0xe624d3c26b0511 0x1be40f349a98832 0x26ae30082aa8df3 0xeb24d6c07b0735)) (q (w 0x54c04c473b8e76 0x26be18081f48133 0x24fa4d8c14b0f7d 0x14e41ea8367006a) (w 0xa2a49fc6290a6a 0xf414e49b39262 0x26de26487a0936b 0x26e626480d908ad))) (q (q (w 0xa2a106c20d0539 0x37c4c449bb81be 0x26f613482a09313 0x1ec0a580d90241) (w 0x27061668998937f 0x1e124e1c5ad0ce1 0x4824e2c07b00ee 0xb3415149c780ea)) (q (w 0x272e2d685349393 0x11424e6c5fd0d01 0x1acc00549cf898e 0x13243de46b58d6a) (w 0x274e35588d693a3 0x49c09f80990289 0x5e400f81f5120a 0x59c1a6893f02fe)))) (q (q (q (w 0x11342ab855500c6 0x274c2ee88cf0702 0x194c2418481034e 0x205a04cc5550c7a) (w 0xda404c814592fa 0x51204cc9d3110a 0x22141b4809905b6 0x266351862913a6)) (q (w 0x1ef20a2c4c908a5 0x263442545578296 0x194a49fc43506d2 0x143c31e82cd0932) (w 0x24fc04c844d0aaa 0x1aca49fc099114e 0xcfa359c00b12ca 0x274447c496585f2))) (q (q (w 0x229c49f883301be 0x132428e40998132 0x27560a5851c927f 0x11f204cc6290131) (w 0x37c47c49d781e2 0x198e2ce866293b3 0xcfa4edc0f7023d 0x1c5c18a49dd82a6)) (q (w 0xeb439c877d13bf 0x266351809893c3 0x11ea4f1c4c90f45 0x25bc3df49e5886a) (w 0x13243d249e7886a 0x27ae0a287a293d3 0x1ee21c4c34d0711 0x36c09049ed81ae))))) (q (q (q (q (w 0x27c6038812093df 0xaba4f9c9431009 0x180c15749f581f6 0xd9429c49f788f6) (w 0x27ee07d89f693f3 0x13844fec32f0d21 0x1a8c04c889693ff 0x205c4be88d69403)) (q (w 0x280e1b482db0d56 0x194a502c4e10915 0xe0424a88fb1406 0x1a8c04c85550c7a) (w 0x212a04cca010c56 0x1a8c04c88a712fe 0x275a04cc90b06d2 0x25f444248fb86d2))) (q (q (w 0xda440b86ab11ae 0x26604c81ab0d46 0x242e40484e91031 0x275e222827f0c49) (w 0x280607284c911f1 0x2a405083d10859 0x280e05b813c87a3 0x1892503c4410915)) (q (w 0x1d62179c2f505e6 0x13d417ac3ad121a 0x282620f8520921b 0x26ba505c2f30259) (w 0x61414f49af860e 0x283e03a8792941b 0x24a24c1c07b1305 0x26141444a1181be)))) (q (q (q (w 0x28561ea85349427 0xfd42924a178a72 0x26435688b69433 0x287620e85ee9437) (w 0x1ec250fc07b0395 0x1a6c50d4a2181ae 0x288e220846a9437 0x194a512c1891301)) (q (w 0x152a513c62b092a 0x28ae23d8a298bfe 0x19f2516c0910151 0x14ac2b04a2f8b6a) (w 0x7d2518c63d0afe 0x13ec2434a338b9e 0x9dc4da89c0946b 0x111c27b8486936b))) (q (q (w 0x41c224848c946f 0x1d43c64a398c9a 0x233c4d74a3b80f6 0xff42ec4a3d8612) (w 0x16fc2e08922947f 0x290e2ff854e9483 0x1542522c52b0ab9 0x14bc2354a478322)) (q (w 0x292e1b485649493 0x24ea526c0f10585 0xe7a527c63d0afe 0xc640fa4a51883a) (w 0x191c19082be94a7 0x281e2498a0694ab 0x295e2bd857110f5 0x296644985b51119))))))) (q (q (q (q (q (q (w 0x1582103c231040d 0x15942c5423180ae 0xce619c8a2c94b7 0x28b630586210535) (w 0xa7a52ec353073d 0x159252fc60b0c42 0xf740444a618c92 0x1b06360800a87bb)) (q (w 0x1582531c6430ab9 0x2996295857d0c92 0x2832533c079073d 0xdbc23d4a0d8c6e) (w 0xca6196832894d3 0xb0a196c239057d 0x8d613b82a3046a 0xa7a535c64b0545))) (q (q (w 0xc3c15e420d841a 0x16d42f44a6d8312 0x29c6176862494df 0x29ce2cf86550ce1) (w 0xa8e19086470545 0x11a253ac05f057d 0xc0c0fa4a7789b2 0x14ac2ad4a798616)) (q (w 0x29f618f82bc94f7 0x29fe2bd85771101 0x6da540c6190a75 0x5a414141b782ce) (w 0x199e2ce86668507 0x175a2edc5990bb5 0x16642ea45d78b32 0xe2e1a6838a8bab)))) (q (q (q (w 0xd9a225c34f0895 0x59c0da43678696 0x6e60b381b8836b 0x16c22ecc5990bb1) (w 0x5940c345b18b2e 0x24ce2cc8932830f 0x27224e0c62d1381 0x18fc51349c98c82)) (q (w 0xa8e16482a2944f 0x28fa103c165040d 0x163c2d14a3f8b32 0x66e0af819a8b47) (w 0x6720d0c15f0341 0x57c0cf419d82be 0x9d60b08274833f 0xd7a21fc347087d))) (q (q (w 0xd0c1ae435f8686 0xdee1a2837a86bb 0xde21bfc34506fd 0xd141be4379868a) (w 0x17162c885c486fb 0x14a22e1c5910b85 0x5740b945298b26 0x5d60ae817482e7)) (q (w 0x257248cc1091231 0x18bc4e5495d8c5e 0x26d616689b49397 0x26524fcc63513f1) (w 0x165c4a849958c96 0xfb627783ec92a3 0x29024adc63512b5 0x18b42fa4a418b22))))) (q (q (q (q (w 0x14f60ae853c8beb 0x2a35fc6bf0015 0x1af400546b78d6e 0x1af637a81e68017) (w 0x79a37ac6f703cd 0x1c2c13a41e78df6 0x9d638682748def 0xeb237dc7370759)) (q (w 0x1cf41d6470b8e72 0x1cde39f83ac8e1b 0x10fa1d6c7410759 0x1d2c21f47398e9a) (w 0x1cfe3a7843e8e7b 0x14a221fc749087d 0x1da429447418eca 0x1d2e3b185288e93))) (q (q (w 0x14a23a6c7670a51 0x1dec36645298ec2 0x1ba63bd86e88d9b 0x1af2396c77b0e59) (w 0x1dec37d46bd8ef6 0x10fe3bd843e8df7 0x1b82294c77b0a51 0x1df435b46e18efa)) (q (w 0x1bd63be86f48d6f 0x1d2a385c77d0e15 0x1de4363474b8efa 0x1b8e3bc86e28d8f) (w 0x1c92376c7790dd9 0x1de439847258ef2 0x1d063bc87408e63 0x1d12393c7750e4d)))) (q (q (q (w 0x1dd400547458eea 0x79e3ba81e68017 0x1ca2386c7750e19 0x1d7439947298eba) (w 0x1d3e3ae87548e67 0x1afa3aac75d0eb5 0x1d7439b46bf8eba 0x1ce63ae87388e6f)) (q (w 0x1b9a38fc7210e3d 0x1c8437946e78e42 0x1b2639086c88de7 0x1b7238ac7210e29) (w 0x1c8438446dd8e42 0xede1db801e8e13 0x7a1a7c34f003d 0x1f3c00f434b8696))) (q (q (w 0x1d6e431801e8e43 0x7a1a0c341003d 0xd4400f434d869a 0xec61d8801e86a3) (w 0x7a1ddc3bb003d 0x214400f475d9006 0x1d8e42a801e8ec3 0x7a3b2c86f003d)) (q (w 0x219c00f476790e6 0x1dd642c801e8ed3 0x7a3bcc837003d 0x217400f477b90be) (w 0x1f3e40f801e8efb 0x7a3c5c78b003d 0x741df401f8f52 0x1ea63e983be803b)))))) (q (q (q (q (q (w 0xefa009c013077d 0x1fac3d440198032 0x1c860ad8720877f 0xd023adc7e90eb5) (w 0x5ac1a843418fa2 0x1ea6167891886a3 0x1d223e9c62d1369 0x58c3a6474982c6)) (q (w 0x14a60b185288e9b 0x1d023a5c1630e95 0x1f0c3ae474182c6 0x1fae3eb87608ebb) (w 0x1d923b1c7d90ec5 0x1fec3b347658fee 0x1da63f787688ecf 0x1de23bac7db0ee9))) (q (q (w 0x1f8c3bd47798f96 0x1df63ef877c8ef7 0x1e2a3e5c7c70f9d 0x1e7c00f47838f06) (w 0x1e2e4ca82bc803f 0x17d23e7c60d11e5 0x180414545f58b12 0x9bc136894c9007)) (q (w 0xa341448171103f 0x6400e886a906f 0x1582428c8cb0026 0x21660d588558c96) (w 0x21760be827b053d 0x1ae237fc3290dfd 0x11e423e843d06e2 0x20bc2da882890bf)))) (q (q (q (w 0x219e0bd829e90c7 0x21be2e3858311dd 0x732439c5751439 0xab2479c24b00ea) (w 0xf414d491984d2 0x10e421b894a932b 0x26d620c839e9297 0x2532498c9310511)) (q (w 0x7d24a6c18d0326 0x1ae250ec25f04aa 0x13944954a8381e6 0x103420a83ac9257) (w 0x2a1e06a8120950b 0x2a262c785910bd1 0x2a2e0af815d038d 0x2a3622481050189))) (q (q (w 0x1b4e080800b0da5 0x31c08989190541 0x1cdc3b685a29233 0x2a461e58456951f) (w 0xab2549c43708a5 0x2a5e0798a9584e6 0x9dc164810d12c5 0x2a6e4248a998c9a)) (q (w 0x147254ec4c108a1 0x2a862608a9f89ca 0x2a8e18f83251099 0xab2552c2c91331) (w 0x130c54f4aa78c06 0x2aa61eb8088953f 0x2142555c1910a9d 0x1afa556c5070a06))))) (q (q (q (q (w 0x29cc33e4aaf8192 0x2ac60c782ae94e7 0x152a559c59f0bcd 0xb2419f4ab58b6a) (w 0x2ae616482c0956f 0x148255bc31f156d 0x16442f34abb882a 0x3dc5414abd8b1e)) (q (w 0x2afe03d811e9507 0x1c6a560c5b50bcd 0x2b0e16e831703ce 0x1b92562c2710c09) (w 0x21aa563c1750d7e 0x19fa564c1050216 0x1a0a565c21f0442 0x722566c21f0442))) (q (q (w 0x25cc5654acf82da 0x1c024b9c21f043a 0x1d0a568c24f0d7a 0x2b4e21187438df6) (w 0x2b5613b82c90539 0x1d924dec16d1379 0xac256bc10f020e 0x72256cc21f043a)) (q (w 0x1c1a56dc15f02ba 0x1342a747078e52 0x1bc06e812095bb 0x2b861f7854a95bf) (w 0xc243de4ae387d2 0x18cc1848ad495cb 0x2b760258adc95cf 0x722574c50911bd)))) (q (q (q (w 0x102439d4aeb80f6 0x18cc184899895db 0xe8c2114aef8592 0x1a9c42343a7874e) (w 0x1342578c84b0847 0x1ae43a980cd0192 0x19fa579c73b0e1a 0x1a9c4324af5862a)) (q (w 0x164433e4af790da 0x19643404af98b2a 0x233434b88d095f7 0x1a5c35388d895fb) (w 0x235c34e88de95ff 0x11042364b0195fe 0x147c1f3867c9607 0x9dc55c4b0589d6))) (q (q (w 0x2c1e020834a9573 0xe7a584c07b0241 0x19c4ed4b0b8836 0x2c3601481c893b7) (w 0x2c3e06680b108a5 0xaba588c3531605 0x193455c4b13837e 0x2c5e0758764962b)) (q (w 0x2c6618487f71479 0x2c1a58dc30f0d01 0x18c2484b0782ca 0x2c7e2708488963b) (w 0x2c7a590c6230915 0x1dcc2e14b1f86d2 0x1e6c13388d89647 0x2c9632c867e84cf)))))))) (q (q (q (q (q (q (q (w 0x2c9e2e581b10ab9 0x7400980190ee9 0x11042484b299142 0x2cb60c481c89657) (w 0x2cb2597c43708a1 0x6440e44b3182da 0x137e1dc84de9667 0x2c1a59ac3530735)) (q (w 0x139439b4b378032 0x139439d4b3989d6 0x10dc54e4b3b89d6 0x110424a8468953b) (w 0x2cfe1fa842c967b 0x2d060b481650535 0x12425a1c61d053d 0x2d1e0788b4586d2))) (q (q (w 0x42c5a4c0eb003d 0x2d36074834c9697 0x2d225a7c507090d 0x25b41df4b4981d2) (w 0x2d461a8834d02d2 0x15842ad82390369 0x2d56270851e96a7 0x199a4cac9950539)) (q (w 0x11241a74b578966 0x2d6e04880a696b3 0x2c2a5aec4630541 0xfa428f4b0b80ee) (w 0x47a5afc4090732 0xdb45704b6180d2 0xe64034837e95c3 0x2b8c28f4b63873e)))) (q (q (q (w 0x2d96027837a95c7 0x2d9e1ae87290ed9 0x1afc5418199055d 0x152a5b4c6fd0df2) (w 0x2b8c5b5c3e707c6 0x2a401780a695c7 0x156c50d855c96db 0x199a31dc63b0ce6)) (q (w 0x147a344c68905e2 0x22250dc14f0836 0xbe05380a9005e 0x82401b83db0111) (w 0x11aa01bc0a30152 0x1541184b6f8c56 0x2dc631a846a8463 0xe2a5b9c4e10a31))) (q (q (w 0x2dd6246848b07f6 0x2dde2db836d0a95 0x20325bcc5b50d05 0xcfa5bdc8050ade) (w 0x290c470425f84be 0x3c415e81891487 0xa625bec8ed061e 0x60429a4b7f8302)) (q (w 0x15d44094b818b52 0x156c04c855c9707 0x2e1e2958534970b 0x167c2bf852b0d75) (w 0xcb611d832c8d77 0x12325c4c0eb1419 0x6cc5184b8b8882 0x190453a89c8971b))))) (q (q (q (q (w 0x17c0dc4a7584ee 0x15fc2958b84971f 0x37c2294b918c7a 0x2e562dd867c9727) (w 0x217c07a80f90d81 0xfca5cbc73b075a 0xfb62dd836b07da 0xe721f9c6e30e75)) (q (w 0x6044e04b9986de 0x54c50e833e9383 0x2e7603b8a509737 0x2e7e15e805b0285) (w 0x114a5c5c10f1715 0xaaa5d0c4a30952 0x26325d1c15f02c2 0x11525d2c347068a))) (q (q (w 0x2e9e1a1834701be 0x18925d4c6a910d9 0x2eb63148bab8a56 0x2ebe232803f08d1) (w 0x52c08d4bb18c56 0x52c2904bb381b2 0xa7413d8b06976b 0x35c08d4bb78532)) (q (w 0x11b25ddc14b1773 0x9ac3024bb7976e 0x2efe2d98b90977b 0x11a25e0c63508d1) (w 0x26a25e1c48b0c0e 0x2f161a183450aea 0x2ea442d884f15ee 0x2f1e0aa85249753)))) (q (q (q (w 0x2862562c2e11589 0xd1423d4a1989f6 0x18dc42e4bc9868e 0x2f2e2bd839a90bb) (w 0x2aaa5e6c343068a 0xa62555c349068a 0x2f325e7c17d05aa 0xe045a94bcd80f6)) (q (w 0x2f365e6884e97a3 0x5ca5e9c6371329 0x18c453b4bd58dc6 0x2f6603b812097af) (w 0x2ea65d486a310d1 0x2f6e24583fb0919 0x2f7631f84950915 0xa725efcba710a5))) (q (q (w 0x52c4784be185ae 0x11a41e9846a97c7 0x2ea65d4886c97cb 0x2f9e24380610915) (w 0x2fa608583830911 0x18fc220849517cd 0x2fb6085849097d7 0x14e25f7c5a50a69)) (q (w 0x17c2464bf186ce 0x2fd62d7818697e7 0x2fde1a3834508ed 0x2fe6006801501d9) (w 0x2f825fdc077023d 0x3ec1564be18c5a 0x2ffe07d811e97fb 0x1242600c14f130d)))))) (q (q (q (q (q (w 0x12ec0964c038706 0x14ac29c44bb8cbe 0x24e63188938980b 0x2eb2603c2150b61) (w 0x16143294bad8c7a 0x19bc01f82989813 0x14e429a895d06ce 0x189c16c817d144e)) (q (w 0x257627086828cdf 0x302e22385030915 0x122a606c30f058d 0x6ac0ec4c0f888e) (w 0xd241a28ab49823 0x304e32682c6956b 0x27f258dcb1b0579 0x18c423249fd8c8e))) (q (q (w 0x6ac1614c1589b2 0x9dc31b829e982f 0x306e2b7854a9833 0xa7260ec12705ed) (w 0x5f460c4c1f8596 0x118429c4c218596 0x309647b82ae9847 0x64009801d0ec5)) (q (w 0xe1c5ac4c279122 0x2d6632484890916 0xa6a614c2330bb1 0x247a615c17d04f2) (w 0x192c15f491f84a2 0x30be321855a985b 0x30c61e684a30759 0x248a4b0c64b12c1)))) (q (q (q (w 0x2392619c3110626 0x1040c34c3581f6 0x153c113819a986f 0x14ac42c4c398a96) (w 0x2dde2b58b769877 0x30f622280e90d85 0x4b2501c0b51405 0x15d445e42ef85de)) (q (w 0x23dc1564c3f8ade 0xc40e948f781f6 0x207c1444c41807a 0x4f6177813c903f) (w 0x30ea177c5af0a75 0x13c23d45af8b02 0xdf261dc0ff055e 0x6045294c4387c6))) (q (q (w 0x56c195830d0536 0xb3431682770fce 0x1c8418487d294a7 0x294c4e48a75016a) (w 0x40c3904c45859a 0x9dc53a8c45141a 0x28361668a531392 0x2b6a529c1090e41)) (q (w 0x31163ea8adb80f6 0x14da506ca0d0fe9 0x16d42a64c4786a6 0x16042c387ed0fc2) (w 0x57c3ea8adb0f82 0x219a3f0c56702c6 0x1f0256dc63901d6 0x159c1658c45988a))))) (q (q (q (q (w 0x312e4d7829a9893 0x1f9c0ad81a3039e 0x1f843fc8c4914aa 0x159c31b8c4504ee) (w 0x1f860be8aee839f 0x56c0be86371895 0xb2c13b82350fce 0x5ec01881d89893)) (q (w 0x73c15c8a531897 0x2f4a15cc0b50596 0x17c0d18721135e 0x312405a82b9057e) (w 0xb2c13b87e702b6 0x1c8402989068573 0x73c05a82bb1896 0x249a0e7c2b90596))) (q (q (w 0x5f414d89af063a 0xb2c13b87e702b6 0x30840e782b90c0e 0x73e0d88a4482b7) (w 0x56c3e0857b0fa9 0x11e215cca0d0fe2 0x56c62242bb922e 0x57c157415b8572)) (q (w 0x6141b3415f82c2 0x1c860c089ca8573 0x31123f3c30f1745 0x1c3439e490785aa) (w 0x24fc54f83c5122f 0x240a5851d0a3e 0x3ec3ce87e50f9a 0x1aa43ee815b0f92)))) (q (q (q (w 0x57c33d86770c0a 0x58c0b085bb1746 0x1a5c3fc86a70fda 0x1e020afc15b0f92) (w 0x90413085ed083e 0x54c4c38780935f 0x2a2c3e04a0d828e 0x1f223e0c241135e)) (q (w 0x18123f3c15b0fce 0x19e426483cd122e 0x107c5d185e70a42 0x1e0427284e909d6) (w 0x51c0a98a0d0f3a 0x57c3e087e7067e 0x241c18486a70fda 0x240b086970ff2))) (q (q (w 0x1f243f287cd02c6 0x2635487dd02b6 0x1fb43f885750fa9 0x2600486a70d46) (w 0x1fd20adc3d506cd 0x138451740098012 0x58e2b8854c82bf 0xb5431b83011855)) (q (w 0x1f060a481208f03 0x15743e4c3fd0711 0xa2c06b879c8f9b 0x1f563e688588f3b) (w 0xafa3eec0fb1849 0xb4c32947e584fa 0x131c55d46538c82 0x1f43648a848fcf))))))) (q (q (q (q (q (q (w 0x5740b0879c8d93 0x25f2004c0090f8a 0xf14268415d86de 0xf8c2fd894082c3) (w 0x192c0e7479d960a 0x1f160208366839f 0x1104318849314ed 0x1d361a4874c8fdb)) (q (w 0x1d223a0c3490e81 0xd2429447498692 0xd261a4874a8a53 0x29d23a5c62b1679) (w 0x11045ee47f1859a 0x1fe631e8b848feb 0x30c2483c64d1715 0x2d45a549178b1e))) (q (q (w 0x28362c78a8e935f 0x137a522c639176d 0x13bc1f644df875e 0x19be2c4866e87db) (w 0x10be21883af085d 0x10c62af86130ac5 0xeb21f6c40b07d9 0x2aba2afc4c1098e)) (q (w 0x2cda2b1c00901aa 0x295c5bd4a53803a 0x64c03381c894af 0x1ace00486b294eb) (w 0x47242ec0e910b9 0x11ea53bc0fb00f6 0x2a2e1b7843d01ea 0x2a3e16e82df0555)))) (q (q (q (w 0x87c4d5c9ab0a99 0xdbc2a54aaf8442 0x2cde07d811c9577 0x2cf632d86470c49) (w 0x11e25a5c5ff08a5 0x1d642794b7b81ea 0x3ac5a64b858e16 0x2e2e0fc8174969b)) (q (w 0x37406f80cd158d 0x72c0e4811d03f2 0x1892563c00900f6 0x28ca343c68b0d0e) (w 0x1a2e32185650b32 0x28ce18f82cf0579 0x2e8e25284a90a31 0x2ede10e82270bd9))) (q (q (w 0x30525cac5fb1729 0x7f45064bd38926 0x1cf25eec5e70bda 0x9dc60f473d8952) (w 0x14c02b8488983f 0x13fc0828b589857 0x19f2618c01b001e 0x19fa622c65709da)) (q (w 0x1cd41be4c4991ea 0x31361ad84549897 0x1472474c26d11d1 0x2902627c51f078a) (w 0x2441b4a418012 0x2536004894c906f 0x2a35ac0090d69 0x2435b400b8012))))) (q (q (q (q (w 0x252e004894a8d6f 0x1ae2360c0090d81 0x2435f46b98012 0x1bf600486fc8d7f) (w 0x1be21f8c00907e1 0x2435e46f98012 0x1bd600486f48d7b 0x217a0f3c00903cd)) (q (w 0x24369485f8012 0x248e00489228da7 0x2bca568c00915a1 0x245614af38012) (w 0x2a0e0048a829587 0x2e5a5b4c00916d1 0x246194b978012 0x26004881e9867))) (q (q (w 0x67a329c5890ca5 0x1d4a40fc6bf0de2 0x5860b08c518e1a 0xb0a629c3730a9d) (w 0x16042ae4c5591de 0x1e6262bc52b0356 0x1b9262cc8850836 0x66a62dc1730d7e)) (q (w 0x17b262ec6f90dda 0x13a43414c5f8832 0x4c00c877c98c3 0xeb2631c8af003a) (w 0x18042a64c658d82 0x31a60c882af18cf 0x31ae06f80d70f59 0x12224cdc1671335)))) (q (q (q (w 0x316a636cb590716 0x31be14382890052 0x179a0c1c1830a6d 0x31c62dd867d07ca) (w 0x31ce277836b08ed 0x15824ccc2cb1331 0x19240d68c75870e 0x139c271873a98ef)) (q (w 0x1bfc0d1896898f3 0xca434846ff857a 0x31ee1aa8c6492d3 0x2b6a60bc64b182d) (w 0x3ac2364c7d8596 0x6245254c7f8c72 0x320e1358bfc9903 0x1f1629987c50a69))) (q (q (w 0x16644d18c811305 0x315a640c87f0b36 0x15c1c44c858c96 0x254e1a98952990f) (w 0xdf2644c57d0ab9 0x1cea645c73b0e62 0xe1c5f647418e82 0x32360c882aa97db)) (q (w 0x3232647c1910395 0x53c5044c8d84d6 0x324e06f811c9923 0xb0264ac1911301) (w 0x1eda5c7c2bf171e 0x32661448c9781ae 0x189264dc697119d 0x166c2ce84410c9a)))))) (q (q (q (q (q (w 0x327e1b48430993b 0x72a623c16d188d 0x1ec52e407580ea 0x312e3608c4a9943) (w 0x14ca47dc8fb058d 0x181261bc535186e 0x3f423c46798cf2 0x18cc26e86709947)) (q (w 0xed42ce88cf0d52 0x11421dac597077a 0x163427585111296 0x15ec50f43bd90c2) (w 0x16642ce89fe89bb 0xfc05b834c8a23 0x287e1f28c6493ff 0x2632652c9cd0555))) (q (q (w 0x2f4a4c6c0fb154e 0x11045d74bd38882 0x122a653c4d90c62 0x43415e492d925a) (w 0x32ae47388e09953 0x14d2656c10d0911 0x1b0439a4caf8c6a 0x290e1b78a429963)) (q (w 0x32ce30386170535 0x241a65ac07b0399 0x6de0dc81b700c6 0xe2a5f9c06317e5) (w 0x16e44914cb780c6 0x6de24a81b69973 0x1bc265dc6a3119d 0x32fe61c8cbd8d7e)))) (q (q (q (w 0x1eda660c14b0241 0x17fc55d4cc38296 0xc7c6544cc591c2 0x10642748518998f) (w 0x24c606f89309993 0xe2a665c14b12ed 0xbe464c405d80ba 0x33360388a829933)) (q (w 0x46a667ca830df1 0x1a9c4674cd181e6 0x16fc33e48c7918e 0x1cac1af4cd389d6) (w 0x124c2924cd58d82 0x1af43b54cd789fe 0x336e13786d299b3 0x472212c7430849))) (q (q (w 0xf242904743819a 0x11da66ec411073e 0x1b4a66fc3e3172a 0x9cc3024b0f961e) (w 0x211454c882c99c3 0x339603d839e99c7 0x22be45786a9119d 0x1eda673c93f0f6d)) (q (w 0x71a674c5210992 0xef4675c1cd008e 0x105450689670406 0x339c2758ce90832) (w 0x16346618aa115be 0x232c463857710c2 0x330c45743bd9976 0x22bc674c51f19cf))))) (q (q (q (q (w 0x1be40c786b899db 0x211418882af19df 0x17ec416867f15ce 0x33406f80dd0c06) (w 0x115c22880c70226 0x33c6430858d0a26 0xf2c67883cd0a41 0x33b427284eb17ba)) (q (w 0x91412485e10bca 0x15dc4578861077a 0x32ec46588c71022 0x326441643bd919e) (w 0x19c433e8b190bfa 0x147428f84bf0bbe 0x231c2cb81f30b3a 0x177e4678cc30c62))) (q (q (w 0x16d445d86491901 0x232c46385770bda 0x106443f4c819976 0x13a44508c8119db) (w 0x320644888c70bbe 0x2c9441682e31931 0xf3433889231632 0x17842f28521097e)) (q (w 0x13ac64082450492 0x18c466185df09ca 0x7cc2ce83bd1122 0x22bc43085970b1a) (w 0xef646788c71022 0x231c2bb8ced0bdd 0x248a2efccbb1196 0x178c33e86570cb2)))) (q (q (q (w 0x21842c68415081a 0x177c124824519d2 0x2cc429d45e1918e 0x33941b483530aca) (w 0x192443f807b1346 0x16642f385b51176 0x231c2bb859b0b2e 0x338a2cdccbb1196)) (q (w 0x2c9416e831111d2 0x166c20a85e31246 0x13ac27488a10c5e 0x91412485e109ca) (w 0x231c430858d0bbe 0x166c45045df919e 0x18c42f084e919da 0x233c1de85df1122))) (q (q (w 0xef64638811115e 0x166e472811311f1 0xef61de8c9b11a5 0x177e07a80f90d81) (w 0xe222f0c5bd0df1 0x166462b45e580c2 0x7f42f34599877a 0x21fa598c5ed1023)) (q (w 0x330c4a14c818aea 0x326e46388af10fe 0x234a671c4c71245 0x191c2884ce98d2e) (w 0x1482288c4e911a6 0x2d142a84ced898e 0x16d416081890c46 0x22ec086831f1466))))))))) (q (q (q (q (q (q (q (q (w 0x2284469864d0b32 0xef428882cf0d2e 0xef64638c9b09c2 0x2cec6198a830559) (w 0x326c27588610b1a 0x7cc58c83b48b1b 0x942c68ce8876b 0x9ac5d0812103fe)) (q (w 0x20b406f88eb1242 0x211467387e7076a 0x233c64d844d077a 0x27da1dac8c7115e) (w 0xef607d8049008e 0x19c425f897710fd 0x7cc2ce8b190b33 0x330c31888c70b2e))) (q (q (w 0x22bc46783b51122 0x3ec64b811a83e7 0x326c4508511108a 0x1662288c82d1986) (w 0x167464e82691932 0x330c31888c70b2e 0xbf4012858c8b33 0x269c0908921082a)) (q (w 0x12fc06b84e50a42 0x1a5c33887b711a6 0x1664422826b1932 0x330c0f9882d0a22) (w 0x22bc1da88910c62 0x326c46385970b3a 0x32ec4658c81119e 0x1bd437541f3918e)))) (q (q (q (w 0xf941f48398876b 0x434503451186a6 0xed61da819e8b1b 0xb1a2c6c64d0b19) (w 0x12fc66445978c96 0x16762fc854c8b33 0x17b23dbc5b5145e 0x2f5437c482d8456)) (q (w 0x88c115854c908b 0x21fe10285ee90c3 0x224603380f90239 0x2286024804f0395) (w 0x22be1f783e50bd9 0x11ea45dc02d0399 0x231e2ef86c106ee 0x16540f286f70c09))) (q (q (w 0x232e25386048def 0x1c363868753099d 0x11ea467cc4308ed 0x22862ef86c11142) (w 0x2bca37bc5930ded 0x192c55c48d38946 0x192c18f8ab893ef 0x73410e81a097ab)) (q (w 0x177c2af4c818392 0x114c28984e70236 0x19c08e4c97886a 0x11ec02781c89933) (w 0x1e9264dc0f900ce 0x1aa440b4c9d95ce 0x9d2661c80b1977 0x3204302817503c2))))) (q (q (q (q (w 0x2e5c37586e5094e 0x1afc3a4807b06d6 0x3ec2ef86b30d6e 0x11dc1a280f901ea) (w 0x3ec00586f70792 0x11dc1a280f901ea 0x72c0ef81a084eb 0x5d66408b8b02ea)) (q (w 0x1e9455bc309156d 0x33a6354883e99cf 0x90467384c9156e 0xb456f81cd028e) (w 0x3ec1b786b3004e 0xd1447280f901ea 0x114c22a83c908ee 0x2adc41c4ce7886a))) (q (q (w 0x7340a3824119e3 0xd64013802d15be 0x3ec1428ce704ea 0x10d4229845511ca) (w 0x9d41b786b299cf 0x11dc1a280f901ea 0xb2453e42758792 0x7240c48a7d9096)) (q (w 0x339c13a8027005a 0x3c4142845308aa 0x339e21a88e501f6 0x36464ecc9d0f79) (w 0x3ec6738cf3818e 0xf941d64ce791ca 0x2c35986f71346 0x3d407d83430bbe)))) (q (q (q (w 0x16d45ee46f788ea 0x9046788a7c99eb 0x7240e681470312 0xd64013802d15be) (w 0xa1407880fb0dee 0xf244488ce71742 0x33c621a845308aa 0x259a67bc5e71189)) (q (w 0xfa403d806f10fa 0xf24678847b023a 0x114c22a8ba10686 0x1482678cce7086a) (w 0x33ca67cc4510786 0x326a679ccf101f6 0x1b9c45086c11716 0x33ee3ab84ce9143))) (q (q (w 0x26f661d89bd1935 0xac4157867b18cd 0x18dc4de8c4b0322 0x319e2798c9d15ca) (w 0x1d7c23d83e90946 0x10d41428bc91142 0x33941e28cfa9937 0x31c22784a31936)) (q (w 0x3345e488a101b2 0x326e21a828501ba 0xfa41ae83a318cd 0x22843af872b08f6) (w 0x10d422882851792 0x33ee3da83ac98cf 0x80404f4cfd89da 0x9c437e8247039a)))))) (q (q (q (q (q (w 0x13cc1d584ab0c0a 0x5d40c5808d19fa 0x1b6c37586e502a2 0x1adc35f8ac70d9e) (w 0xe341b8811f0e92 0x319c03d836f06aa 0x3640638c9b08a2 0x22843af847b07d2)) (q (w 0xa1406e80cd1792 0x1494456408d886a 0x7245c581ca8403 0x13ce57e855e848f) (w 0x9c42a6822b062d 0x64415882af0c02 0x26f435b8c4b0e2e 0x11ec5728c9d0c6e))) (q (q (w 0x33ea18bcbc9018e 0x13cc228831706aa 0x228404684e909c6 0x33cc5e4847b07d2) (w 0x33c406c80dd019a 0x236142843519ce 0xc5e013838f0d65 0xfa4013838f12cd)) (q (w 0x482279c47b023a 0x114c64b8513004e 0x13ca367c43508aa 0x11541e488e51742) (w 0x330a450c43508a6 0x10d422987a10992 0x3643d049bd811a 0x23604689bd158f)))) (q (q (q (w 0xb0c32586471185 0xbfc0f38710937b 0x1c4609c828c83cf 0x90c0e58225013d) (w 0x129c302826d0dfa 0x133c04381510756 0x1a5434288d0810f 0x164445688cd062a)) (q (w 0x2e5c474859503c6 0x5bc04384c50272 0xe341b5874d1902 0xc5c359812106de) (w 0x1d5c35f80fb04ea 0x1c5c37586db0bbe 0x3d435a86cb0d6e 0x239407c8477068a))) (q (q (w 0x10d422984550792 0x27e1158314810f 0x133a043c989010d 0x1c4c35e874f0756) (w 0x4e40fd82ff0e1e 0x20844dd828d04da 0xb40e481cd043a 0x114c22a83c906b2)) (q (w 0x21c06e806f15be 0x13ca043c08d086a 0xd0c448882b0dee 0x164c1378604844b) (w 0x47445083170b2a 0x8041d6424388f6 0x48420383e5028e 0x1acc03d89a30936))))) (q (q (q (q (w 0x11c407a84750bbe 0x90c1a1889109c2 0x2e84448844d044a 0x11541e48343097e) (w 0x193c046843508a6 0x8060468989010e 0x37422a83591041 0x896100808d086a)) (q (w 0xfbc375854b1901 0x73410e89230dea 0x165c45c42438392 0x1644421854b063e) (w 0x180413681fb0486 0x8944dd828d04d2 0x11d40e481cd0312 0x4741e4802d01e2))) (q (q (w 0x114c22a8ba1166e 0x1400080dd00de 0x1621a80870402 0x1aca043c43513d5) (w 0x157c228851b0786 0x1b940ba836f06ea 0x177c35b86bf0dd6 0x21c06e8113022a)) (q (w 0x3e407a80fb1056 0x10d423b834511ca 0x1acc1b583ac810f 0xd1407c80f50bbe) (w 0x7ec10e81e682eb 0xa340e481cd04da 0x1ed40ba802d1376 0x115426084c7062e)))) (q (q (q (w 0x21c4b780df08a6 0x11dc07a80f9068a 0x1b3a043c43511ca 0x21c40e882b1312) (w 0x1b3a100c005011a 0x25bc5d380df0f6a 0x10d400280870402 0x13143d04005811a)) (q (w 0x21e1e4880f02ea 0x80614681390f41 0xc5c0908087005a 0x239423b80f501f2) (w 0x114c22a83c91002 0x23421a87fd01be 0x8044f74087800a 0x20042ef8027005a))) (q (q (w 0x1a7c40c420181be 0x228410083ad09de 0x200440580871742 0x114c22a83c9101e) (w 0x10d400287fd01be 0x8ac4f04087811a 0x206433e89cd07d6 0x26ec2fe826d0d2e)) (q (w 0x205c07d8175005a 0x1b3c26088e508ee 0x114c22a83c9010e 0x1ff4400880f01be) (w 0x21e21a808d000a 0x2361ac836b18c9 0x22ea0bac2e10c09 0xfac6454201804e))))))) (q (q (q (q (q (q (w 0x1edc5368b78844b 0x9d60d985608487 0xc6418e816703e9 0xc5e0f982c10586) (w 0x181224dc0231619 0x179a279c5950b26 0xeb228dc3e307d6 0x1a0c34083eb0cae)) (q (w 0x1a161888afa8b2f 0x1b2e135816f0a79 0x1ec236dc5ad0a75 0xb7434046f781ca) (w 0x89c2f5474f8cb2 0x30ba2f5c2450396 0x1d5e2be85c70a56 0x1bec393836b06b9))) (q (q (w 0xf2426787510ea6 0x1bee3a68604899f 0x1be2393c647058d 0x168a3a6c249048a) (w 0xf243594751879a 0x24823a9c45308aa 0x23245dc0e702e2 0x1ef2046c35506e2)) (q (w 0xf2c2f749e181ca 0x28324f5ca85075a 0x1aa445b4a6d8796 0x5a40b382be95f7) (w 0x2e2e34b8afa961b 0x2f260b782fd0519 0x14e2059c0fd0165 0x171c6444c678c5e)))) (q (q (q (w 0x209a644c6430a56 0x325e45a883f15de 0x139c2778b8b1169 0x19d42da86fa9937) (w 0x1bee34b88348ceb 0x2a5264ec57d0a65 0x322441740fd81fa 0x61a54ac8351052)) (q (w 0x14ac64e4ce78b5a 0x23f4417862f193b 0x7cc0fa4cf19052 0x24160f9890483eb) (w 0x1e2a4adc1f312b5 0x7cc2fa478b83e6 0x253e0f9894e8beb 0xca2103c1f3040d))) (q (q (w 0x7cc53c432983e6 0xc360f9830c94f3 0x2872009c1f30025 0x7cc00c4a1d83e6) (w 0x760f9801c8033 0x247a5cdc1f31735 0x7cc529491f83e6 0x25a60f9896894a7)) (q (w 0x1bfa4cdc1f31335 0x90419f41f383e6 0x33ce00987ca8dff 0x1267dc3e91709) (w 0xcb44b440058376 0x33f66198b8492d3 0x1d9267fc6fb1065 0x54c3bf4d01803a))))) (q (q (q (q (w 0x30ee1358c3a9a07 0x34165e780d915c9 0x3412683c0d90f61 0x23e40438d05818e) (w 0x7400c8cf29a13 0x23e4684898899e7 0x342607287a091f3 0x7ca685c0e50f7d)) (q (w 0x743ae41f3865e 0x4f40a14d0d8026 0x2476303891c827b 0x21a687cadd1871) (w 0x16046024d118596 0x4c00c8d00980b 0x344e06f88269a03 0xa7a68ac37108f5))) (q (q (w 0x25a268bc16902ca 0x20ba4b4c65b0c8e 0x3fc68a4d1981be 0x47c1de8af29a2b) (w 0x2ea442580fb01ba 0x131c28984a30d2e 0x1b3a68dc8f909ce 0xc3268dcd1b1752)) (q (w 0x307c68b820d12d2 0x26624b4c63304ee 0xd0c367499982fa 0x1ef44b480c708aa) (w 0x13242708435010e 0x25a668d8d1111f2 0x212c4c7ccfb131d 0x23e425187bd099a)))) (q (q (q (w 0x1a5441f4cfb9752 0x1a543d84d1799f6 0x346c266898e9a37 0x2ea447c84a31a2e) (w 0x1ef24c7c96919f6 0x5f46024cfb8d2e 0x15444554d178c6e 0xfbc15f81890356)) (q (w 0x191c5c2832f07d2 0x128c3d884cd10b6 0x263c688827711f2 0x1a7c4b480051016) (w 0x3ec4c488a092d3 0x28604880a09313 0x263e4b489e311f1 0x1a5641386951065))) (q (q (w 0x22aa4b4c969131e 0x37c4b4498f8b5e 0x34445d386ce9a23 0x3ec45046cf92d2) (w 0x216c64d8b849a23 0x1b3c68984550792 0xa1447c84a3086a 0x1ea43b246cf92d2)) (q (w 0x1a7c3674969902e 0x2e1634b884a8d9f 0x7d24ccc6371331 0x230a193c32b064e) (w 0x13243df4c9b8b5e 0x23e446f8afb1a37 0xf2422a46cf8d9e 0x166e2cd851c91f3)))))) (q (q (q (q (q (w 0x166e2cd84c919f5 0x347616a82cf1035 0x1d4a2cdc6cf0b35 0x6400f4d1f805a) (w 0x1f2a00fc013003a 0xdbc4c74d2184fe 0x20fc23b836910f2 0x202c3678435186a)) (q (w 0xa2a2cdc59b000a 0x166a68fc4551a3e 0x10ac680459b8d3e 0x646864d01884e) (w 0xda41b78c9a9a1b 0x34962dc85ec9a47 0x30d44268d23110d 0x10d423b80051032))) (q (q (w 0x305a2cdc6cf0b36 0x26dc22946cf84ee 0x348e111819e936f 0x313c2ef83e30759) (w 0x44c06e851f1542 0x2394693c34509d2 0x10d42cd894109d2 0x2b944cc87a49a53)) (q (w 0x10d469484530992 0x114c26487a3010e 0x13a461a84351a52 0x2d43e54d298b36) (w 0x23c40ab883e9a57 0x20fc57388b49a5b 0xc5c08189689a5f 0x5ec354884b04ee)))) (q (q (q (w 0x247614c891d02ee 0x40c303886712d1 0x68c13b8a7d057e 0xc2458c884b063a) (w 0x3442433cd2f123a 0x14433891d9752 0x240c3f08d2c90cf 0x2dc48d4d2d828e)) (q (w 0xc240bd877d123e 0x1ea418f8277156e 0x1f7c41f88b5192e 0x2ade354884a9237) (w 0x34c60b28aef0fed 0x29f462080b512d1 0xc0458c891f0346 0x2adc69886a91332))) (q (q (w 0x219c69680051236 0x24740438d291a0a 0x20ca002c0871a0a 0x246e41388678d52) (w 0x2622002cd29000a 0x1468e8ba905aa 0xbdc0fa4005810e 0x25a603281d2923b)) (q (w 0x1df24c4c35918f5 0x1b02620c1030212 0x47263dc0cd01ba 0xd0c4b34d05871e) (w 0x34762de867e92cf 0x34a60d6858103b1 0xdd451786570e19 0x16bc51f8c569a5b))))) (q (q (q (q (w 0x28440024c578c96 0x34c62de85e89423 0x9c016871113dd 0x113c00288a10bbe) (w 0x13bc27683c9075a 0xf2438683430b36 0x166c27784ed09d2 0x2764388ca110686)) (q (w 0x6ac3d94d33800a 0x5a460b87e29a6b 0x34d432b8b1a9a6f 0x133e2878343099e) (w 0x2e5a58dc6a70f71 0xdbc16784cf098a 0xf241a1835918e6 0x133e21a847701e2))) (q (q (w 0xfc269ccb1b0f79 0x7d42de865903ee 0xc7434186810b2e 0xaf469b830f0632) (w 0x34e46968d35059e 0x143c1e483430b36 0x10d423b88e501e2 0x1aa435788d68633)) (q (w 0x277e37a89de9a5b 0x1a0c56681fd0cb2 0xfac28d85ed0cfa 0xb3c1218c8b07c6) (w 0x133c18c84c51a5a 0x23940788477009a 0xd0c699859b086a 0x2e5a18cca110792)))) (q (q (q (w 0xda41b7898f0982 0xd6421a847718e6 0x1eaa267c3c90686 0x133c43c8c738992) (w 0x166c69983191422 0x133e376873a8633 0x8ac645c26d0629 0x165c3a487190c0a)) (q (w 0x177c35c8657188a 0x10d41ac808d06de 0x23607c80f50686 0x20e22cbc71f1915) (w 0x28441e4859b011a 0x1418c847711ca 0x144ec8d33086a 0x7fc0b94087810e))) (q (q (w 0xc661e28398811b 0x2e4c04387111869 0x2332002c005086a 0xf1645680878d52) (w 0x16442ca867d09d2 0x153445c459b800a 0x164c2c881890356 0x142cd8afc8e23)) (q (w 0x424081886a800b 0x1c663e685608b37 0x28fc2ae47cd8b0a 0x2394693847693b3) (w 0x321c0ed4a11886a 0xff40fa825d1727 0x23bc42c823b147e 0x9f431082bd0b0a)))))))) (q (q (q (q (q (q (q (w 0x20ca12ec6410586 0x5e44e54c878d46 0x172e2e5855c9397 0x322e2d285870a69) (w 0xd9a693c6a911b5 0x8c469443d387a6 0x34ce0ad85349a53 0x19fc03885bd103d)) (q (w 0x302631e8c089a6b 0x14e429a803f02b5 0x34e62da8aba82b7 0xa6413c817703e9) (w 0x65c2a64177853a 0x89c33f4d3b8b72 0x34fe5db881e9a7b 0xf9e2f783e70bd1))) (q (q (w 0x253a2e9c5d30d21 0x5fc1b34d4186ce 0x322e2958c8a9a87 0x35165e78a2d02b5) (w 0x4726a3c17d1965 0x16cc2184d4980d2 0x35360d587cc9a97 0x305c15e868d11dd)) (q (w 0x1d92346c5850356 0x304260bc1030212 0x162449d4c118b02 0x353e48088da9277) (w 0x3362500ca010f75 0x1f9266cc5a30cb2 0x146219ac91f066a 0xcac16347e5919e)))) (q (q (q (w 0x3532195c1ab18ae 0x1f32467c1090c82 0xda46a547cd8c7a 0x280650088b29a97) (w 0x35362768657145d 0x244435484e91165 0xcae325832a9aa3 0x15926a9c6a91165)) (q (w 0x1b44f74d558712 0x9f42e581f49aaf 0x192c19382c70c42 0x356e0ff81e69ab3) (w 0x28fc5c84d5d85ba 0x1c36209870c9abf 0x358607c83771455 0xe7a365c1710d95))) (q (q (w 0x3c41214d638822 0x279c45b4d6588f2 0x359e3e48b5293cf 0x271a4c5c14f1315) (w 0x1bb43a649c7829e 0x26226b4cc81039a 0x29dc41049898686 0x35b65e488369ad7)) (q (w 0x27026b7c07b1925 0x272411a8327061a 0x1aa450049c1859a 0x14cc67385389403) (w 0x17c2b04ce78c5e 0x2fbe3178bee9ae3 0x1ee26b9ca7f1009 0x15726bac7a10aee))))) (q (q (q (q (w 0x15dc3fe4d778b9e 0x5f46454d79905e 0x266c0ea4c8b8c6e 0x1e040be89cb123e) (w 0x15dc45e4d7b8a56 0x6443db4d7d901a 0x280650088309aff 0x15826c0c233039d)) (q (w 0x52c3dd49d993b2 0x361635188829b07 0x29aa500c6a31401 0x19f22cdc31f0b36) (w 0x25041ad84c1044a 0x347c3a984530bfa 0x89621a8ba71252 0x7400980190fd5))) (q (q (w 0x3d401086b286b7 0x239467383c901f2 0x14ac494835308a6 0x20043fe8d7d01be) (w 0x1d4e0028567086a 0xb542b38d7b11c5 0x2344754d7d9332 0x2ef44154d87933e)) (q (w 0x2e9468885950b26 0xc7c5864bbd886a 0x224407a8224961b 0x22c468c84e911ca) (w 0x15dc2b88d79118a 0x1d4a68cc0050376 0x204c405856909d2 0x344a3a9cd19000a)))) (q (q (q (w 0x2ef65de8c3509d2 0x20fa689c0df1041 0x19f42a08225131e 0x3d41b48d1f0bfa) (w 0x239423b8af901f2 0x8965d38005086a 0x208411284e910f1 0x36145de87531a26)) (q (w 0x27da112c6a90d4e 0x2284578831f01e2 0x22f42748a11186a 0x15c457b88c51162) (w 0x34422a0c0050aee 0x2e9427488ad1a0e 0x2d046be4753986a 0x15043a9880505aa))) (q (q (w 0x361400282250c66 0x221a2a0c6a90d4e 0xc242a047538d2e 0x2e4a112c753044a) (w 0x32140d58d810ba2 0x2bc442c82cf18ae 0x2ef42b388130a56 0x142bd8575187e)) (q (w 0x11c435386a91402 0x35122a0c673044a 0x166a450c2d502fa 0x21241648277132a) (w 0x10d447088bf186a 0x1a8c6a883090c66 0x204a2cdc541044a 0x15d42b386a71142)))))) (q (q (q (q (q (w 0xc242cd80050af6 0x89422685410c66 0x2c022cdc9110a83 0x15042cd80050aea) (w 0x266c6bb4225844a 0x31522a0c64303ea 0x6246a5459b8c96 0x197c59381f49143)) (q (w 0x15f45c3498f8c32 0x28062068a0c93ef 0x2832508c0e50f55 0x1ac4bd4b87878e) (w 0x2e962bc8c5e9727 0x112a5dec5b71971 0xa22061c0c30972 0x30c17b44b9939a))) (q (q (w 0x72a17bc27d12c2 0x8f46aa496180d6 0x2aa261ac097012a 0x9dc63e4aa98076) (w 0x31f62498ca698ab 0x2c9a367c2cb0d9d 0xd1c4a54b278c96 0x29be2b48a6e9297)) (q (w 0x323a359c3430d65 0x19344964c8f8ae2 0xd161a28c4a925b 0x1a32059c2730165) (w 0x2d040bb468d85a6 0xcd619e833482ef 0x2ef25a0c5811af5 0x8dc61a4bbd8b22)))) (q (q (q (w 0x2abe0cb8aae986b 0x27aa625c3e519bd 0x10f405943438686 0x27ae16a8b408167) (w 0x25da1a1ca890685 0x4e422b4b418992 0x32e64c48454994f 0x337e2bc85731179)) (q (w 0x34462dd85b50689 0xa2a689c2050bd1 0xf0c3594d1982e2 0x142c19885d29a3f) (w 0x1ae463c851c8a17 0x35164bb88828ba7 0x14ac2bf85cd0c75 0x352e07287b28c77))) (q (q (w 0x354640585771161 0x2e0e53f8b831ae5 0x12f21e7c3cf06cd 0xc3c341412b8256) (w 0x10c431085b3058e 0x11e41b480f10ac2 0x3556274864b1282 0x35ce414856f1041)) (q (w 0x5ac3fd85c714c5 0x9f42a04a6382ce 0x6ac1948c2d0c42 0x20bc2b488289aef) (w 0x211c2ba88389af7 0x20bc2ba88209afb 0x22042b4887a9b03 0x3626137828a9b0b))))) (q (q (q (q (w 0x46a6c5c0f50235 0x129423b4d8d81f2 0x310e39987371886 0x682688c43d1a21) (w 0x2c244414d8f808e 0x364e25f89769b23 0x242a6cac4e90df5 0x364440a4d978d2e)) (q (w 0x119a6ccc6a31b06 0x366e1b289f9007a 0x36663518d991aa5 0x1b040e28a891509) (w 0x180c1a3843b0516 0x147c206834508ee 0x10ec3608a849513 0x10341a28941068e))) (q (q (w 0x36762748af90a3e 0xe445cb843b1281 0xb0a6cfc0710812 0x174a6d0c16902ce) (w 0x23444388b01082a 0x174e28e852109d2 0x21c435c8c791511 0x2a262bb8d9d106a)) (q (w 0xeb46d1c79d0a3d 0x130c26586c109d2 0x1ee443288c51602 0x1efc2658a889b4b) (w 0x174c6d28d9d11a2 0x48408d806f01ea 0x1a9c29f8b091122 0x27c33e45d38d2e)))) (q (q (q (w 0x1d3c2fe89cd013f 0x9438e828d0516 0x1142068d9d1886 0x46c28e8c4f0a3e) (w 0x20646c589430242 0x203c3fe8d971026 0x1a9c34b85d31002 0x174e6cc853f08e2)) (q (w 0x2a26146874f1ad1 0x33244da83c906bd 0x35a4136828a9b2f 0x1f9421d8a849ad3) (w 0x1d3c41b47e58a32 0x1d442f785eb0e9a 0x1cbc3b587e50a2e 0x1adc35a86c10d72))) (q (q (w 0xb1a2f5c4e915f2 0xfac1a247e584d2 0x17ac3958d969b4b 0x2a240b781710bbe) (w 0x13a411280f5022e 0x1ec0378d108bd7 0x47423c847d0576 0x1ed43d384e90bd6)) (q (w 0x1ee43df8d750f46 0x1a9c34b88910296 0x17ae2e98d990a7e 0x17ac544c14b0f41) (w 0x6c43f245d38ba6 0xc2c53c8289064e 0x7d22f5c64b05f2 0x5c464047e58362))))))) (q (q (q (q (q (q (w 0x344604981429903 0x365e11286a91115 0x369e4058b0910f1 0x24c312848f0275) (w 0x136c29d8c6308b2 0x18c4334866d09aa 0x50c1fb80a888b3 0xd8429d46698126)) (q (w 0x2aa26d4c6310b56 0x2ac3388465042e 0x318c216865d0886 0x2126d5c6310cd2) (w 0xfdc2b28b6d0366 0x24c25b81430802 0x3b42344b6d8c96 0x197422189d7175e))) (q (q (w 0x2db46d54dad8c62 0x4ec24782c1067a 0x36a46d68c630126 0x5b4295849d08b2) (w 0x1a5c4588d511ad2 0x192c29f87930d4e 0x1f7c2f588ad1016 0xcf618f864f104e)) (q (w 0x45c19e81490f61 0x365c23880f11b4e 0x36642e9880b1122 0x47403d8878867b) (w 0x54c507812088b3 0x202c22c833d028e 0x7e42f7433d8ba6 0x1aa419e44598406)))) (q (q (q (w 0x97219ec5d319d2 0x14fc169868d1a6e 0x136c428425d8356 0x30a40eb448f89aa) (w 0x6ac32587d48ba7 0x14ac0bf89f88bd7 0x10c447788fa8fab 0x239c33e830f0b66)) (q (w 0x192c2748d550bf6 0x5b41fe85d291f7 0x1884477828b10b2 0x17aa2e9c1ab04d2) (w 0x192c31085d30462 0xd441a688588ba7 0x10ec32b84ae8bd7 0xbf437e485989da))) (q (q (w 0x293408e48ef85f6 0xcd40ed80650ba6 0x6ac32586a70d2e 0x23ec41a4335859e) (w 0x6ac2388335104e 0x18469043358d52 0x1f5419382bd185a 0x6ac29585af1396)) (q (w 0x1a5c19a45d3859e 0x192c1678b0d0b02 0x1a5c4264335867a 0x29364ce811a867b) (w 0x2c36354899d107d 0x17f44e6871d013d 0xa341458c430e9e 0x14746278025081a))))) (q (q (q (q (w 0x2bc42748d9d0a3e 0x48428f8c4f1b3e 0x3e419e84e9161a 0x1aa441f8a4d01ea) (w 0xcd45d4881b1086 0x1b5c092409f8a7e 0x160447d4125895a 0x188461643358356)) (q (w 0xda42d9830f0aca 0x11e423e82bb11ce 0x292c23b433d8c96 0x12b634188e70b66) (w 0xac407e8d35166d 0x23d45d4898d06e2 0x327c4c640fd81f6 0x25e407d8c490b66))) (q (q (w 0x3f4417858301f6 0x11e4098812481fb 0x67c21e80b30dd6 0x1a403882dd103e) (w 0x2cdc08d89a70446 0x2ea41358c83055e 0x6ec07e80b381f6 0x10f440f40fd8a7e)) (q (w 0x36546128479024b 0x3f418986a9104e 0x2ea459b806900e2 0x27c0dd80b301f6) (w 0x14fc05986fb0a7e 0x1bd2059c1bb013e 0x207c375843d09e6 0xef40ff82dd033e)))) (q (q (q (w 0x2cdc4d38223004a 0x9ac4908c83055e 0xaea07ec0fb1752 0x1b5e4bf8c251142) (w 0x27c0dd80fd1041 0x3f2059c0b30a7e 0x3ec13589211626 0x1c746b587fc8e3b)) (q (w 0x27c29f80b3166e 0x11e41898124813f 0x3ec5d488f7184a 0x13a407d86d68167) (w 0x1eaa36bc911024b 0x13c23e471d8296 0x23d607f82af1143 0xd2a47dc5750bcd))) (q (q (w 0xd841df8019003a 0xfac591497986ca 0x292e23e82bb10be 0x17a2526c0610579) (w 0x1241a24b0d878e 0x11b42098ca09627 0x217c219843b0e76 0x332408984bf08f2)) (q (w 0x2be4063894307da 0x27a42fc7ab09d2 0x217a591c6a91442 0x1e9c19a87a11aea) (w 0x36c06b87a50f72 0xd7a19ac6a70c62 0x339435a83c90e46 0x25f420c8cc906e2)))))) (q (q (q (q (q (w 0x1e9e2bb80cb01b6 0x89459183350f59 0x35c3dd809f01ae 0x19c6d24335813e) (w 0x47c23e82bb00f6 0xfac21d8ad290bf 0x11f44c584790576 0x1aa44134b2389d2)) (q (w 0x208264fcd9516db 0x327c35488271286 0x327c0a58b6c993f 0xcd43d18335105e) (w 0x208c2c185d2993f 0x239a2e9c2250f8e 0x292c15d84790456 0x2bcc20488209497))) (q (q (w 0x147c54f885f01f2 0x3540a5851d189e 0x1ff440e882b0192 0x1e8c29f8d950ba6) (w 0x206c64f86a5104e 0x1ec219ac09f066a 0x13c4bf85d38d52 0xabc5d481bb103e)) (q (w 0x320c189826b01f6 0xd143d38a4a993f 0xaec47a83eb0166 0x8942e984e912fe) (w 0x35c1358ba901f6 0x25fa2e9c0cb01b6 0x3ec61280b3009e 0x174c3dd47a789d2)))) (q (q (q (w 0x27c06b83350a7e 0x309445080b28ba7 0x26d441040b381f6 0x49401580230ace) (w 0x209c0dd853f0f4e 0x209a3d3c82f0d52 0x1e9c2c181250d4a 0x3540a5885e8f4f)) (q (w 0x365423c843d0f46 0x1e9c3fe8b6d01f6 0x27c29f83350ba6 0x15e467243358d46) (w 0x35c19a87be8ba7 0x139c589409f813e 0x27a23dc47908f6 0xf8c579409f8d2e))) (q (q (w 0x27c19a86fa8f4f 0x135426d8cf2866b 0x228621d847890bf 0x17bc2f685a10bc1) (w 0x178639d874d0826 0x2bb247ac43d1945 0x292e627851f153e 0x2522576c3110bc1)) (q (w 0x28a589c3130316 0x3fc5584b6d811e 0x328e193878a9563 0x23bc06780e10d7d) (w 0x38631789f6819f 0x23c2664c2fd1585 0x15bc44348f181ae 0x34862ff847699d3))))) (q (q (q (q (w 0x21341678993124d 0x241406b814b11e2 0x1fec1858a790f7e 0x264e5ae853a91e3) (w 0x18925aec2d51a8d 0x136c6314d358886 0x5245fd4d3789aa 0xc2416a829a97f7)) (q (w 0x1dca6a3c16502d2 0xc245ae4d518dda 0x6441b789fa96bb 0x35ae61f8d849aab) (w 0x21ea6c2c0b501d9 0x337e66f88810ada 0x14826cac14b0f65 0x36662088d978996))) (q (q (w 0x1b026cec0d50bbd 0x36341d68ad300da 0x2a7c06b81211b16 0x1b6274851f189e) (w 0x271a6c5c14b0f3d 0x84c0174d8d9b3a 0xdbc4d64213814e 0x363e6c781c6935b)) (q (w 0x1e8a6cec14b0f71 0x106452e4da58612 0x28bc17383149b4f 0x17ec6b24dab96f2) (w 0x17ec4704d65945e 0x6cc6164dad945e 0x36c6203802e9b5f 0x51c0a98a0f023d)))) (q (q (q (w 0x31a62da8c68941f 0x367e6cf8a87172d 0xe9a6d9c4151b2d 0x314426843a79aae) (w 0x2c8c6c68ad289a3 0x147c3ce8d9f075a 0x13a40a58a9f189e 0x2bca3cec8c51602)) (q (w 0x177c08d811f00ce 0x2a1e0378a8695a7 0x1bc4f74ad395a6 0x32403386c09647) (w 0x2a1c2ef811b023e 0x23440a58db3075a 0x3146580869710e2 0x36aa6abcaf911a1))) (q (q (w 0x36363db8b790446 0x11c434b890b13e5 0x170a4f9c6a71026 0x17ec473867d0456) (w 0x14742618c508b87 0x2be456983ac9b3f 0x1e74261840d1b3e 0x2b4e5fb851d0a3e)) (q (w 0x13a427384e318a1 0x1a5c3df4ad395a6 0x147c20c87b898a3 0x367e4f986a715a6) (w 0x177c0d0806f0395 0xdf4378873501f6 0x1ee451785e31886 0x11e4115804d1b3e)))))))))) (q (q (q (q (q (w 0x195c4958c4508ee 0x2be46d181610876 0x2fdc28e851f18a2 0x27cc3538ad3044a) (w 0x310e2748c508343 0x27cc3538ad30342 0x2c046d98c428343 0x6860d08c4f09d2)) (q (w 0x6860d086a71705 0x14ec29b852b0b15 0x7341a9859f02da 0x92c03c8a670bde) (w 0x2bdc3ce87b893e7 0x11923cec6a71026 0x12fc20c84331942 0xcd455c87a494cf))) (q (q (w 0x1854495830f0f66 0xd4c1e4846509a2 0x11e40788ce501f6 0x1efc1f68dad14ce) (w 0x8946ab8519097e 0x1a5c54484190c62 0x143c238864f093a 0x2b4e27487be94cf)) (q (w 0x1e745e2814b14ce 0x204a3cec1a10d2e 0x1e7438e4a678d4e 0x52c6ba471d8342) (w 0x6860d0871d0d4e 0xdbc2ff8d0f08f9 0x4dc4d3471d91c2 0x130c542479d8272)))) (q (q (q (w 0x1cea57bc51f0a3a 0x17ec21d86ed19a6 0x1c7657c88e10e3a 0x33da628cc9b1099) (w 0xd7a64dc58f0b22 0x32861ce8399004e 0x5ca67bc6190ac9 0x32c3604d758052)) (q (w 0xe4423e4d9f81b6 0x36d66cc8c790a3e 0x11f41f184c315e5 0x36de28f851d189e) (w 0x36dc63c84171b2d 0x1adc3628db500fa 0x105e01180c90d72 0x2cdc385802b1ac5))) (q (q (w 0x207c0cf80710dd6 0x13c5d4836f06d6 0x313c21d87a68d8b 0x11f423c851f0a3a) (w 0x105c3df47a79aae 0x8c3d384e911a2 0x3ec08d811f077a 0x1a5c5d481a10376)) (q (w 0xd1406d80fc877b 0xd1602783eb0a92 0x6ec1a282bb1601 0x3ec23e88f50342) (w 0x170c6a8819e868b 0x26c415d83eb0a92 0x13c23c81a10376 0x1bc220bc0fb08fa))))) (q (q (q (q (w 0x28bc0cf837d0e66 0x1b1420b87bf172a 0x88c02785fb0876 0x309447a847d08f2) (w 0x6840dd88f71aae 0xef40a580fb0d2e 0x1a5c1de814b15a6 0x17fc239854a86fb)) (q (w 0x6ec38e8b00877b 0x105e5fb837d0342 0x1c6c35b8745074d 0x181413683150e2e) (w 0x8ac2a180f901ea 0x24ac622847908ee 0x1b40b0843b094e 0x313c20b8aff1b46))) (q (q (w 0x2fdc6ab851f0a3a 0x1b61be8697044a 0x16d438b8c450e15 0x23c419f41619b1a) (w 0xb3c1d3c26102a6 0x5844268aa30f36 0x313c036840d083e 0x6845fb8d570a3e)) (q (w 0x20ba036c69706fa 0x20d416786a71aca 0x68434b806d1036 0x250c43d406d86fa) (w 0xcd403686a7117a 0x944018d0e80db 0x46c09084750bbe 0xeb426886ed01ae)))) (q (q (q (w 0x58627184e718f2 0x14840b08db30f7d 0x13a443888d1044a 0x107c1d3879a82c3) (w 0xb3c5518aff02c2 0x6ec67f8697109a 0x1b4274837d0342 0x58434b88c282c3)) (q (w 0x1b619a806d09d2 0x108a0b0c3690aa1 0x1f840d043a786fa 0x20e21d3c06d074e) (w 0xe9c1be884d128a 0x1f8403643a78d2e 0x1e92036c3a70342 0xdf6036814b06fa))) (q (q (w 0xe9e036814b1635 0xe9c1678d650f7d 0x1b40a581a10d2e 0xcd46218d9506fa) (w 0x2d221d3c06d0296 0xe9c1848c1f0f52 0x18c4036814b06fa 0x15d4443406d8342)) (q (w 0x15a41a28c2486fb 0x13a407d806d0ade 0x1a9c46c8d7b11c6 0x1a5c19a806d0ad2) (w 0x68b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,66527433515093),(4,2150098844208105591415719610859524),(5,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,119860593524764),(23,62871669684270893737582734),(27,66800826099900788803485832),(46,126457663250575),(54,9335011834545096630359),(58,468400752277372945),(67,1843307),(70,1315084628981489668),(76,1121523314164293729),(79,1139537711398051893),(80,6494042131851214160008),(89,38387158331941710465400836),(97,117661972979867),(103,262463237855265752723526688774),(112,1139543212715466916),(126,3763527634444456624148),(146,8560329651540653170743),(149,9224371956933029675195),(158,8191336241416805433486),(162,436895898602283028),(173,9003056067342853505173),(174,4169428084752130842665),(175,1004372544080191591),(176,896276805966422054),(177,4464607518428148080678),(185,1315075283132653572),(186,441397847553171506),(187,73751411801025943365296276),(193,1062977068563013765),(195,810742502202318980),(205,10846928735012546469894),(206,10847144912193109426215),(207,10847144907794660253702),(208,9335011860384760733783),(218,819750800968704134),(219,75264118741675602070536359),(220,1035923583082487942),(231,1071984270166646959),(243,3910984495092619116572),(249,77075810226505036154028182),(250,102266259734690),(256,468412297619251205),(259,105015844151461),(262,9002839869819446468756),(265,62871669742819887916654734),(274,16979255381),(276,30239925592079),(280,9076843046387410083975),(282,9076626847213997645974),(289,455617248347862551842549194846),(291,88255421988844984502124548),(302,9187518997881305768086),(303,7010609525906256167057),(307,1144011620587798544),(314,74357498236005667501957255),(321,837769598330101906),(332,846777897163456660),(337,140200014946454),(348,954875284410507429),(349,572017632124526614),(350,855785096552431766),(354,46732801212438),(375,9003029034199143522468),(377,9076897086833086128283),(378,12950091770787864870978),(379,41543324348218522390642658449754120375),(390,1139514621721690274),(395,9076626847213796294806),(396,3837341644433029382212),(403,105015642783906),(404,1148522920622260386),(405,76775645023116464361906326),(406,9076874545743393079471),(410,139103724535895),(412,7674696811210752532616),(414,571983915489803958286568579094),(416,80273342496835),(417,1010193228048634083570570797104),(418,626462041893722455393079926871),(420,26374619235),(421,887298196832829572),(422,896305396087570564),(423,950348591616016516),(424,124804368744580),(429,119860593524808),(430,1459208065542299652),(431,1459212463857246212),(435,116561924366468),(444,12027736550504854519879),(445,12027664488512367419398),(446,1143983582705754217),(447,12027736550504854511622),(452,117661570228358),(453,126457663250566),(470,15053020595190753755202),(472,923326993851793540),(474,262474118076930293647676858374),(475,932334193106534532),(477,986377388634980484),(478,4058752127208572772435),(479,119860593524899),(482,876640),(487,116562259910788),(488,594278926303732231058777817224),(489,121510263562372),(494,130303671771268),(499,508966138500735024),(502,572019280922140745),(504,1842030525603495980),(505,10810269458237556883522),(530,2271892347914856037619194541916176),(535,131956429430928),(536,1071984270166769830),(543,14351972260597132320786),(549,981902380739747986),(556,508963937866588197),(563,990910679573102740),(567,34088551882774),(573,2069045966237253913933491984211972),(580,999917878962077846),(583,9335169515514951745656),(589,468396903785209861),(598,609136323133165828765366542398),(603,628941247698974383220416757902),(604,4685896367176086364180),(605,139105066508434),(615,10884056434532395089986),(616,262471399174598936929398964252),(622,544975690307805222),(623,138553499295951),(633,7181320242),(645,1148555360443424943),(646,74357940935341591244529842),(648,887266307572621385),(653,508966138500735047),(660,26106183779),(667,129757942939812),(670,172881056005563541084852520398541734068228),(672,631419546256495266526410383522),(683,16912228385),(687,123314344747336099095494722),(689,1823994134915096582),(710,1013431976379195575),(715,15089720408761308700718),(716,8154032899861215109193),(717,71939646596753318401589398),(718,554003234286264358),(721,200118431744044),(727,127006882062505),(728,1135039063399170220),(738,13503584177088541343790),(741,74357830281905344559308966),(745,508950743257481257),(746,1144046262788341934),(747,1080995317645164718),(748,1144046262788145326),(749,1144045712428351662),(751,1842020080779714564),(752,539028372989374371601827059867854607695913),(754,117661570228375),(757,574474000446768720772995268740),(762,9298280533713791295624),(797,140204444541135),(809,1121530462130856105),(817,1148555905367113890),(818,45633759518740),(819,1144052860663316666),(820,62568921720526574835605640),(823,9335174021863492198569),(826,122106193763040056035655730),(828,4685914399718014181426),(834,69825297080375),(835,9408938487307757568178),(836,138555311210687),(837,631419243840446821342454792354),(838,9408961000904961892502),(842,140199812923444),(857,2804229396311381688324),(858,1751936540138848260),(859,1769950938648330244),(860,1787965337157812228),(861,136904701411437),(862,1751958533056086060),(863,1823994134176776196),(864,1842008532686258180),(865,7748447747163028619411),(867,3252489),(868,1260136399559269751729759626670037723579990020),(869,21103644531929143198848045331077283846),(870,3186959),(871,1040432131384615062),(872,3252503),(873,25994340335139282386731012),(874,3350807),(875,8560329647692362473527),(877,9335151503864080212132),(878,3350817),(880,3219749),(881,3252517),(883,3350821),(884,3186983),(886,3252519),(887,3285287),(889,3350823),(890,1769972931565568044),(891,1008859098793811989),(892,1783483730447679532),(893,139100301541428),(894,1819512527466643500),(895,855787295642746929),(899,2662705),(900,3350833),(901,14499618272979467206722),(902,18777495613592522170709033767429226524),(904,824251651749404776),(906,3350845),(908,74357498236005668575559814),(911,3350847),(912,1139538264241643693),(914,3252549),(915,9408695262138332397718),(916,3318085),(918,3187015),(920,3252551),(923,14942340130748496445506),(924,14942268070955837972498),(925,14610298737421724516418),(926,14757823148216879308818),(927,15052948535398095282194),(928,32040297801484556246286402),(929,46730720731144),(932,27381252195),(933,1121517267924459668),(934,14610330271413866733609),(935,69825297096763),(936,200118431883308),(937,16979574856),(938,3318111),(939,140203907670214),(941,80273342496875),(942,756685010740740136),(944,729663412976517192),(945,954843394345042004),(946,138548264091780),(947,1143994578694602878),(948,1080944183911415920),(952,2271904730338006202848682145497134),(954,963850593599782998),(956,819735405523927094),(957,1035908187637710950),(958,1008886589873487968),(960,12550840489),(961,657604719426961424),(965,8523251547150365327510),(974,418865005472260125),(980,12282306695),(987,4685981958661636603942),(992,15944260919304),(994,9003074085040837787852),(996,131406002446470),(997,810728206269186100),(998,75264155684703894810968198),(999,7859263343236157448361),(1001,1121499673590669445),(1002,1044962121438535813),(1006,51682885427238),(1010,8523233532201361793186),(1011,508960089911697440),(1013,80273342496840),(1014,1139534415213011092),(1016,1121500773102297223),(1018,1121518367436087446),(1020,9187550532977523703905),(1032,4169459613797343174701),(1039,252559716987521837668862312452),(1046,4169432579004298559535),(1051,2150098844208105591415721020260358),(1058,32038674249289998237212676),(1064,1117012568181407864),(1066,8560329705973257527462),(1068,572007736318550042),(1070,959367887847760019),(1071,9335047913926496256052),(1072,468430992672546863),(1073,8855473082259450224692),(1075,15100969012),(1077,1116972980930379896),(1079,9408924972107674493094),(1081,4464621031974131597329),(1087,4169432579004164341805),(1096,47831507435527),(1104,51683154124822),(1111,508963938873499696),(1117,382836208453361669),(1123,123616465476733269268643844),(1125,441403896880578610),(1127,75264155684703895750516887),(1129,2150170654704944627616123445100548),(1136,463922444504809545),(1138,51682885672982),(1139,69825297276990),(1140,46733271195701),(1141,46733271162933),(1142,463922444504735766),(1143,14905446626656480772125),(1145,508963935249268753),(1146,51682885427219),(1148,418881500093194260),(1149,4464621033075992297545),(1150,130304208404532),(1151,16913473632),(1152,2039904),(1153,16912752736),(1154,12819202210),(1155,7969961830873688367239),(1156,17047691390),(1157,9371909852130196578344),(1158,311992929939422362203222278210),(1159,4464621033075656753200),(1160,1032312),(1161,1148519072331612310),(1162,7932955736791659724950),(1163,15053034108739421585474),(1164,604171565363247440832281976853),(1165,12080382004),(1166,619027450555899340452879679642),(1167,102266461036706),(1168,30240126828564),(1169,262470492037476332793191841836),(1170,9002970478057333629075),(1171,7010591510958125162646),(1172,47834460618772),(1173,69825498669118),(1174,67103352950426848959185046),(1175,9335052421375286984858),(1176,46733808074805),(1177,1144045712428294318),(1178,7932928714643804045462),(1179,16711860310),(1180,9335043411976606335181),(1181,1121531561642492073),(1182,32989040255012),(1183,436900846605959197),(1184,572010484829143110),(1185,508960090515644448),(1187,887266306565939270),(1188,34088551882790),(1189,32039670540121858879045636),(1190,2150190453584585897409895756611588),(1191,76171329727821077353693380),(1192,623994324093810174514053849224),(1193,896324634722041929),(1194,3837233538248413872133),(1195,67103426624814250410000526),(1196,91812912316438),(1197,76171182117836391251017861),(1198,122604070223934),(1199,9002857885867424759981),(1200,3837251556495415623687),(1201,1107986675685277846),(1202,855785096082620477),(1203,32039854985043498058162180),(1204,6789194545579406163977),(1205,508960090515800137),(1206,76473634987712128990462130),(1207,436895898602479645),(1208,1099005867594391589),(1209,69822679752751),(1210,414377898519330836),(1211,508960090381426720),(1212,119861063303365),(1213,4169401049959085973512),(1214,508960089106333737),(1215,572010484829044791),(1216,30240126844950),(1217,508946893288841254),(1218,139646432878613),(1219,508960090515308561),(1220,262470492295739760873408970758),(1221,53329065590801),(1222,47833453936695),(1223,5132071149981424160061995609325730),(1224,119311374647393),(1225,4949492319302013511410096564224164),(1226,9002857885867424759941),(1227,100061262823445),(1228,103366375415977),(1229,1040433780048076967),(1230,100062068129825),(1231,46732935602212),(1232,98962556485665),(1233,468418346611163177),(1234,50583239565348),(1235,32989040254996),(1236,4169432588350818664516),(1237,4058752127206357917734),(1238,3837386685926861209641),(1239,7933059317931674083356),(1240,139646433239073),(1241,382843355278901268),(1242,4169432588350818648072),(1243,6198542904665011716116),(1244,53332018757661),(1245,46732801359908),(1246,55617340012335922936791142),(1247,436895897998401565),(1248,76473745677160128451985558),(1249,9335178535359059820717),(1250,92368641007625),(1251,53329065574417),(1252,1121500773102297238),(1253,1139538264241578153),(1254,69825297104947),(1255,436895898602676292),(1256,138544975421525),(1257,16913473648),(1258,53332622934045),(1259,75566940623001156706558099),(1260,628947897750361596845895303334),(1261,30239321489415),(1262,855787295642878097),(1263,3910993502292410744876),(1264,138544169787413),(1265,810701265482457140),(1266,47834460635158),(1267,9371954865036054929461),(1268,819708464737198134),(1269,1139537711465832610),(1270,131948911960085),(1271,29139205685253),(1272,40134322061317),(1273,41211017371537680978440387379891347473),(1274,47832447205414),(1275,1099010816069132452),(1276,1044959372659425413),(1277,47833453879334),(1278,1148555359906676919),(1279,7342691439533838475398),(1280,279807395686154159573650915372),(1281,999887088206897294),(1282,9076770979996205498463),(1283,9076811516241478590614),(1284,508960090381090833),(1285,74357940935341041152909458),(1286,4021795574921199894572),(1287,1008894833659813910),(1288,46734076452885),(1289,1143983578611621938),(1290,9003056067342384013476),(1291,1099005867595505828),(1292,68010194893611054185111712),(1293,53332622778385),(1294,102266460979345),(1295,2150170653798360943369593620054020),(1296,123151745196053),(1297,9002984003701568995476),(1298,91812912341014),(1299,1121523864994226360),(1300,495453140528291910),(1301,4058752127208035762198),(1302,1022420481855627428),(1303,572024230469492830),(1304,136904701427878),(1305,100616656699542),(1306,74357239914028594649227462),(1307,9076811514592278274246),(1308,972895730301067411),(1309,9664012297),(1310,103915996954786),(1311,1144046262788087982),(1312,314470321470415540720478142508),(1313,3837386689776091471910),(1314,544758000333941088814342766726),(1315,4058752127206894788649),(1316,73753072152125359902728340),(1317,8032148671856153285989410246230045),(1318,7342659926432953974919),(1319,136904701575352),(1320,4169432575156343152648),(1321,981897982156251301),(1322,1148519072331612326),(1323,126455112474729),(1324,8855473099851636269140),(1325,5030646720749273548753976197185702),(1326,887266306565939208),(1327,1022418282630906004),(1328,8781690634858913120422),(1329,1085495069048594558),(1330,1085494518219325606),(1331,139099496120360),(1332,463918595878494230),(1333,8523251547150365401238),(1334,4021795574920730132524),(1335,4686017992406793510960),(1336,74357940935336641697374386),(1337,626471412470813050467133530206),(1338,468430988847120391),(1339,391853303446970388),(1340,139100905914530),(1341,1108016365787996358),(1342,1135006623040978998),(1343,131949516365865),(1344,1130537662727880868),(1345,1787965339640979460),(1346,123314603042287727034376258),(1347,22542136090629),(1348,92365486620705),(1349,56630687899667),(1350,968371786755506323),(1351,33539064520742),(1352,490942942623146004),(1353,50583642480660),(1354,6641575533350331662388),(1355,4161200147),(1356,14429905077),(1357,1117010917235556406),(1358,53332421550148),(1359,572010485097168925),(1360,572010485097603104),(1362,1098981675453816996),(1363,45633893752854),(1364,13221855373),(1365,468430990592106537),(1366,1117015317564457080),(1367,468430989786751023),(1368,391843407506776071),(1369,1067415241476603984),(1370,572019282063188035),(1371,15100985398),(1372,1107989974220185750),(1373,4058752127208774099017),(1374,62129588469840),(1375,40134926139414),(1376,4685981960860727042128),(1377,4649056922774018572332),(1378,441397847553171511),(1379,92364681314325),(1380,1117010915222388856),(1381,69827176046639),(1382,69825296998447),(1383,743151115872550920),(1384,33853833920188962826453008),(1386,1098981675453816980),(1387,1135025315879510148),(1388,30239858483222),(1389,7859141737249454235781),(1390,468430992672219143),(1391,46731995906053),(1392,3837386691975651647561),(1393,3837386691975785865248),(1394,12685058076),(1395,139100503318676),(1396,138553432137854),(1397,468414496172720164),(1398,4415720431528954852162167274437464946580578345),(1399,139100503318692),(1400,12214730806),(1401,2150165702038093121384051967574020),(1402,96114288681857373186736174),(1403,1010193228122421062063626649629),(1404,8523702366),(1405,139654956302432),(1406,1032299),(1408,1032304),(1409,9003002018100078477460),(1410,572024229395554336),(1411,108312969494662),(1412,40134926139412),(1413,468427692459982865),(1414,4169459613797410512944),(1415,227806962269875444903082770436),(1416,9003002018100078084165),(1417,571987392802971689),(1418,968378385771700374),(1419,9298118379386046660742),(1420,12685058222),(1422,74357129229057801099329671),(1423,972895727079120967),(1424,9076798002144061317270),(1425,29139809861637),(1426,69826370846779),(1427,8892375605650314944687),(1428,981902380337037398),(1429,9076798001594171441302),(1430,752158315127275528),(1431,50583642480708),(1432,508967238012370989),(1433,3837386668332527419400),(1434,887266306096152584),(1435,47832446959624),(1436,122408425186410819356295234),(1437,119688342092277903713206338),(1438,77078356151936474907336882),(1439,1080987069898653895),(1440,4169401056556356993053),(1441,9261364504478491115668),(1442,9076798001593969721415),(1443,9076798001593969074199),(1444,959366236432547868),(1445,54432000286740),(1446,7859209291242790887558),(1447,9076770979996205965510),(1448,42041825443638678169279933591151755396),(1449,609136625549358428175966994566),(1450,122602056712224),(1451,1144052860663341242),(1452,69823657410009289765077124),(1453,7674638264415596716172),(1454,139104798285993),(1455,3837359659931050475552),(1456,40134322077703),(1457,807168341448901064183173947460),(1458,12027664488512367419431),(1459,1643855650264489988),(1460,17614360195764928077450771906454241284),(1461,468430992672694351),(1462,7674566190327542120583),(1463,9187451443338951557268),(1464,972894631594852500),(1465,122602056810576),(1466,74357424381469331744276614),(1467,508963389319012425),(1468,572019281996005438),(1469,51682885648403),(1470,3732416484562157569832648654241855),(1471,846777897163530388),(1472,9003096603038974386349),(1473,131952670613609),(1474,17114251318),(1475,4021795576570601553964),(1476,959367887847833733),(1477,16979574880),(1478,1121523314097315975),(1479,609136019573626447386241253544),(1480,136905171460193),(1481,4169401049959085973511),(1482,572019281391935567),(1483,2150168177918503742550628840783876),(1484,3837386685927331012616),(1485,7010609527006506008721),(1486,508963937397014545),(1487,67102393580122876314566791),(1488,52232909922324),(1489,53332421533776),(1490,4169459609948582707241),(1491,5704802357),(1492,67),(1493,9224480056519031406770),(1494,1126036811544150194),(1495,9003002018649834406021),(1496,9187469459386929922181),(1497,53332018438166),(1498,53332488618013),(1499,508963937866604583),(1500,29139205857302),(1501,53329870954518),(1502,279808000370424893023302664236),(1503,136904700715105),(1504,990910679573217428),(1505,549711876332749477534313398420),(1506,544997683828957251),(1507,8302034753247350751377),(1508,238715522013962260),(1509,4464440867097980248072),(1510,8120721449),(1511,103366241099924),(1512,4990047236500344320192460119933062),(1513,1139534415213011140),(1514,127005875413142),(1515,9335065929974743187604),(1516,40134322061329),(1517,9076770979996205965462),(1518,279807698175863479713256800322),(1519,14227628085),(1520,1121499673456427156),(1521,436896996301971476),(1522,9002984002601856114836),(1523,9076798002144061571207),(1524,999917878962151559),(1525,1121518367436087431),(1526,9076838537839242788999),(1527,1139543212446990500),(1528,73753035303672658598854788),(1529,9076770979996205637767),(1530,8744680027829260558468),(1532,12080816263),(1533,40134120751121),(1534,47832917008434),(1535,47832447057928),(1536,62128917299217),(1537,74357129229057803783684231),(1538,1099005315826131108),(1539,1135039063399170237),(1540,9187577554024525136041),(1541,1108005919353659542),(1542,9076622340864584368191),(1543,9076798003793396162710),(1544,8523224525001905701000),(1545,7932955736241568268438),(1546,9335065929974743187652),(1547,138550747259012),(1548,828762948898160788),(1549,4464607518428148342854),(1550,9224227824150620029075),(1552,100617462030484),(1553,73753035303675407981904021),(1554,423386197419933718),(1555,981901280825409620),(1556,1144046262788145329),(1557,999917878961578119),(1558,8523251547150365376678),(1559,9408911461862038323398),(1560,1040455223477985427),(1561,2576128490155799620174094440783916),(1562,9076838540038198648975),(1563,73753182904654541010337960),(1564,727940178971584252433408524294),(1565,391858251249393671),(1566,959366236768223379),(1567,1080990362527146057),(1568,1008906931979452512),(1570,69826371084375),(1571,129757941899301),(1572,572017629976780822),(1573,572019280922157135),(1574,382851053470777349),(1575,53332622811168),(1576,9371837795087860678710),(1577,3837386691974174916615),(1578,959367338091946117),(1579,9372026980360896495785),(1580,138548129570897),(1581,19948899517284195091136516),(1582,262460819745340580137078677510),(1583,4169459613798484222000),(1584,572017632325853246),(1585,1008926177124515936),(1586,262470492037476332790507159556),(1587,1139538264241766564),(1588,38387564205356124442271766),(1589,14227513365),(1590,549710667369995814319500083332),(1591,163426221028544491710826299398),(1592,4686022496006420889679),(1593,53332555767880),(1594,74357498236005668642668679),(1595,8560329705974398263431),(1596,119687567288493311217205314),(1597,1842018981268070406),(1598,1139534415213011077),(1599,8117526774614708363397),(1600,5963285945831363350983996258435077),(1601,47832917008437),(1602,130857387352233),(1603,16711581748),(1604,140203907670182),(1605,1139543212379513001),(1606,463904850171043881),(1607,4464575966839121977352),(1608,62128917282833),(1609,46732801130504),(1610,463901001746030614),(1611,1008896482927362100),(1612,22541464928263),(1613,131948576833616),(1614,1099010816069132484),(1615,42040263408388582409752504179070484484),(1616,97926828689898649003040838),(1617,8523224525002107011222),(1618,572008833883758630),(1619,3136252770842604445716),(1620,968378385838825638),(1621,4685936917166730846270),(1622,999917878962077879),(1623,1062977070576607396),(1624,1472713363241877508),(1625,1112492474403037348),(1626,468414496642506788),(1627,126457663250599),(1628,2150158272886847717547753259286534),(1629,15100870696),(1630,1328598175166021636),(1631,17282053276050488806794382342292029444),(1632,53328260268040),(1633,11275075624),(1634,4058752127208505663561),(1635,118209849516198),(1636,38085074311364760614322205),(1637,508960090381426717),(1638,14647043593585756921865),(1639,262463237744594295481530769412),(1640,30238717411347),(1641,572024229798355023),(1642,25390246427791075900964868),(1643,8302025743299115614368),(1644,38387933162757247446925356),(1645,212945636025596127444004290564),(1646,3837359658831538552840),(1647,131956831232041),(1648,549493036112338963),(1649,17614238568165740802326436309092384812),(1650,468418346611146793),(1651,76473118397796776538341508),(1652,1143983582705688679),(1653,468400752277356551),(1654,436895898468458528),(1655,17613609726801645310645872814238875652),(1656,9334935305787561263156),(1657,981897982156111924),(1658,2576145825548512384410922988961858),(1659,9261373541367915528358),(1660,3579082728200118837280),(1661,2088988),(1662,17614218290707897049534109230584750124),(1663,12080627764),(1664,1135030815786934417),(1665,10804756496),(1666,328801810091524116),(1667,123151745458197),(1668,756651470199521301),(1669,1143983580289343509),(1670,981897982156013608),(1672,8191286718314249896081),(1673,4169459613796068098093),(1674,391858252457369607),(1675,127006747828393),(1676,238718270792957957),(1677,1143983581094977621),(1678,572024230469156911),(1679,2988696837048477204484),(1680,54432134520902),(1681,10847144917140509089798),(1682,4169432591649823129647),(1683,16644841592),(1684,609136625549358420478513152135),(1685,6641507992001781465140),(1686,1843312),(1687,1008905832266203190),(1688,4685981960860726591535),(1689,73753035303672658129092740),(1690,75566940623001157109457074),(1691,9335061429123894853728),(1692,38387564205356127328329801),(1693,4169432591651031146543),(1694,572024227046481959),(1695,18777455063624665444250617059949461508),(1696,623995533130310265681993105540),(1697,954875284410409125),(1698,9150125554644139343904),(1699,1139544858291413155),(1700,40133650972679),(1701,1035883995092918293),(1702,572019281995980887),(1703,16912416864),(1705,139104864895072),(1706,463918595274367017),(1707,17046528094),(1708,596757225156310956348273868950),(1709,3910984495092619059228),(1710,3910993503941141241884),(1711,76775977105068577468563553),(1712,495453140528324615),(1714,455617247499249269109257125975),(1715,4990064567963310287404147288637574),(1716,153825244228831490491003344005985845968902),(1717,131956831363177),(1718,2150098844208105591414070947512326),(1719,382846104058011670),(1720,74357498236005667501695111),(1721,1035926878462746676),(1722,1315075283132653589),(1723,631419546256306113692793381026),(1724,8855247895680609230900),(1726,1080963974248079414),(1727,38387564205356127059632169),(1728,1080962874736451636),(1729,136347495702561),(1730,98966181159044),(1731,10773281375254831497220),(1732,29139474219027),(1733,10939539489),(1735,5963285945831363328468749115490313),(1736,1116958681037275156),(1737,995357646566006816),(1738,126450683093025),(1740,436891499951816733),(1741,8560307184677793996933),(1742,131948912320545),(1743,1842008535035191302),(1744,1107986675685154966),(1746,139100904914972),(1747,7268526128980571004936),(1748,1139534964834541732),(1749,96114288641321130665623598),(1750,4685981958111276752969),(1751,8523251547150365376647),(1752,61661710828967140242079825),(1753,508960089374457885)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613888,get4 s2613888 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613888 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36c06b80cb193d 0x210441480fd1186 0x6840dd8697068a 0x35ac0364345866a) (w 0x9e43e78624874f 0x196c3218541060a 0x18c43f788d9082f 0x1f5c20b88868847)) (q (w 0x1c8409284230aea 0x18c41d38d170a56 0x35f403685670342 0x1b603683450d4e) (w 0x1ee21a2c37d11b1 0x230a1bec7ab0aea 0x15bc3d9441799d2 0xe9e35383a68847))) (q (q (w 0xe2403086cf0669 0xe9c64285af07fa 0x1b623881a100da 0x14cc673866d1b35) (w 0x149c24e89ad06a6 0x193c31884711576 0x2e2c43c85b51016 0x51c5cf41a180da)) (q (w 0x3a45848c410efa 0xc7c16480c701d6 0x684523883f1a5e 0x2e2c6d685b509c2) (w 0x1b443c836f1016 0x2e0c03688ab1162 0x1aa432786a70b16 0x42608482c68343)))) (q (q (q (w 0x269a1d3cd470f8d 0x19cc3d880d71992 0x11d6641806d115a 0x29ba253caa714d1) (w 0xddc23e454183f2 0x10f45bd437781f2 0xdbc5458cbe887b 0x190e55a88648b87)) (q (w 0x1b1651582a90aa1 0x154407881891465 0x151c23986788d9f 0x22dc2da86c50576) (w 0x9ac157819708ea 0x11ce03680fb1906 0x29a223ac06d1715 0xef443c836f0d9e))) (q (q (w 0xb3c23a85b51aca 0x1a9c4588473107e 0x6244b4447380da 0x21e41b789fb166e) (w 0x325c48f8bcf018e 0x5f43c0830905aa 0x1b43ef8473104e 0x11cc2b7887888e7)) (q (w 0x11f2239c6a900da 0x3ec4c68a2b0cf6 0x68623981a088eb 0x1b40d086a91155) (w 0xf46d7877c88e7 0x34bc13b831f0592 0x3a4142883f192e 0x10040a046799a5e))))) (q (q (q (q (w 0x62418785650806 0x9e415782ad025a 0x185c134862104f6 0x1b1613089dc8807) (w 0x1b3e2b189f10d7d 0x11ca084c1b30211 0x14c4150471b866a 0x119c30d86230ce2)) (q (w 0xc24318849d08d2 0x1ae4576891888cf 0x260c0e6818f02da 0x36c4672471d80f6) (w 0x11ac15083530302 0x44230ac6150c2e 0x50c2b280bd00be 0xfdc59f83f90282))) (q (q (w 0xbe0498905005e 0x9ec20183850695 0x8644c9853b0076 0x14ac30a802f0302) (w 0x216438e402f8126 0x354064812f0482 0x11c45fd8793005e 0x22c43ef88ad10b6)) (q (w 0x1ec08f8a0f097e 0x1ec443c8a7701f6 0x136c69b866d093a 0x2b9c1f6846709aa) (w 0x193c31884711a5e 0x2e2c405857b08e6 0x22c443c871b0612 0x19e2017c06d0d4e)))) (q (q (q (w 0x11cc01780c714ee 0x1b443c871b1016 0x11cc4f58334805f 0x1aa4017806d0fbe) (w 0x6141b2853a805f 0x2f635e870080db 0x231464d841910f9 0x231420c8c9a8223)) (q (w 0xfe620c85e687ef 0x152a233c0b10da5 0x124c24344738ae2 0xffc4ab46158882) (w 0xc3c4ae466d8772 0x58a33cc2bd125a 0x1ed20b1c5930b22 0x172453d471b81ae))) (q (q (w 0x1ec2bd8ace8e3b 0x155443e880f0a72 0x6242a988b90356 0xda43068623058e) (w 0x164c2c884890916 0x1c7c3af460d8c9a 0x7941d484f1062a 0x19fc6ab83ab03c6)) (q (w 0x143c33985910b2a 0x25e423241e395fa 0xea6264888e83cb 0x19fc187810d0581) (w 0xb0632685910b2a 0x203c45c8c8b1189 0xeae2bd856f0aea 0x15f4390898f0c49)))))) (q (q (q (q (q (w 0x152c1fb88b90a56 0x164c2c887e90756 0x6da399c63304ee 0x8d41618a4f0b12) (w 0x19341668495144e 0x13846ab41b784ee 0x232439983690922 0x19cc3268441036e)) (q (w 0x1ec59a860c836f 0x1224407861f06d2 0x138418782cb0916 0xeac6ab867f0582) (w 0x16442ca88c9093e 0x6dc13b86730c9a 0x19343f489c1115a 0x21f4466889f021a))) (q (q (w 0x1c442b788b8836f 0x164460d42c18356 0xb0451943ab8b26 0x2c22160c87d021a) (w 0x355c4d185150e36 0x127a306c57b0ce6 0x122424887118882 0xb04407860d06d2)) (q (w 0x355c270810d10fa 0x22b4339864d0c9e 0x227c0f181b71056 0x258a0dbc84315fa) (w 0xea428e42c185a2 0x124424684e1092a 0xb043da86230296 0xea6464864d021a)))) (q (q (q (w 0x62404c85531171 0x1644168831f057a 0x114a04cc3690b26 0x43404c45538cca) (w 0x32b204cc8c90752 0x6dc04c43a989c2 0x210c44f81e3115a 0x6de06d86b88133)) (q (w 0x14920c5c18b19dd 0x34820f1c4f909a6 0x194a27ccb6b07ca 0x18c0da460d8c52) (w 0xe720dac55d0ab6 0x249a329c11f168e 0x9ac66d4665859e 0x484144804500e2))) (q (q (w 0x5ac312471b8236 0x18c163473382d2 0x208c112882480c7 0x1e3c03b88748e8b) (w 0xbc11287628efb 0x31f40768bd68f4f 0x1eba3e7c4410926 0x1df409047e181ae)) (q (w 0xda42d98a5a8efb 0x15940b387e49007 0x28ec40247e58a56 0x89461348b9938a) (w 0x187c2b248e39652 0x14f230fc649090e 0x16ec34148f185f6 0xe0461748f789d6))))) (q (q (q (q (w 0x8c08d49198b9a 0x128c4864927823e 0x14e401a81d6925b 0xc7c48a494582fe) (w 0x197c1818c1c922b 0x25e426b84648607 0x61452f89f892af 0x114013894a92bb)) (q (w 0x46c090845708a6 0xd341a7848692c7 0x20f4112883a92d3 0x264e20e89f2931b) (w 0x1dbe1f8876f0b45 0x14e24e0c4e91b59 0x8ec2cd49c58afe 0x27760f481b10f16))) (q (q (w 0x27c621d84ed11c1 0x1e4a4a8c03512a1 0xbc44549f3883a 0x28f40bb49fb844a) (w 0x5ac2b0417785aa 0x14046794a0f82ce 0xbc3a245018a0a 0x2afc3ae4505904a)) (q (w 0x5ac0b38a608e8b 0x59c6af8a3094b7 0x16940704a6183de 0x1104318873281c3) (w 0x59c00b87188e67 0xf2418c471982d6 0x1cce32d87328633 0x32ba17ac2f509e1)))) (q (q (q (w 0x1cca53dc16b02ca 0x111c1df47338c8a 0x6641b98550877f 0x2a9e21c84529547) (w 0x16243e14abb81a6 0x14642708486959f 0x5ac0b28a1695a7 0x2bb629a85b1142f)) (q (w 0x2bf608d8ccd0241 0x15941c083bf16a1 0x1f8c3ba8649077f 0x1a4c3fd85b509d2) (w 0x5c008801b0b66 0x189e313816b02ce 0x5c008801b077d 0x1d721dfc16b02ce))) (q (q (w 0x1a1c3fc4aff9aaa 0x1104315816b02d2 0x5ac3fc8a0f147e 0x304a58dc63d03de) (w 0x2d1e0b38169021a 0x16cc31a8ab30a75 0xd4c3f1864b0aca 0x25f4672836906de)) (q (w 0x59c0b282cf0eba 0x143b1841902d6 0x4443587db0aea 0x1fea5a8c0170036) (w 0x30b452a877b1382 0x5c00881690036 0x5a65a387db02ce 0x2d1c0b482d116a1))))))) (q (q (q (q (q (q (w 0x4400d8779063e 0x18ec1c44169802e 0x59c00b8a611462 0x5940f58aec94ab) (w 0x297458141eb82d6 0x250a52ec0c70232 0x251c29d4a619b16 0x1e7a4a3c5ab06d2)) (q (w 0x2f4126479f8992 0x1f8c58d8366817b 0x159c2b58a170a72 0x5ac0b280110bba) (w 0x2bfc3bd47e38c52 0x362c3a24aed8b12 0x283c248858101e2 0x177432483bf147e))) (q (q (w 0x36a431884e103de 0x11043fb816b02ca 0x29843fd84e90eea 0x7be00b801b0022) (w 0x312438182dd0de9 0x45c12683a7134e 0xe7c672858b0232 0xf2c4bb8c9114f6)) (q (w 0x2abc1e685a10b3e 0x193c4878bdd11f6 0x10643f487d10bba 0x13943fb863102d2) (w 0x16d42b58a6109d6 0x4400d81ef0ef6 0x1fca0f7c7fb002e 0x7be3fb81ef0d46)))) (q (q (q (w 0x1f6c01786930fe5 0xc4459245a18e66 0x1fdc2d081ee8e67 0x15944a383be83df) (w 0x7bc3cf87d8877f 0x59c0b283be8b43 0x13d21dfc62f02d6 0x1d641df877b0b6a)) (q (w 0x1f445ee870b0b66 0x1dd453084190fd2 0x1fdc00b801b0022 0xd5408c8456877f) (w 0x16842908005077e 0x7bc3ec85750832 0x13d634b87fa877f 0x139427a470b89d6))) (q (q (w 0x13d438583be89eb 0x2f721dfca610fee 0x16d408c85e71522 0x19143bd87fb09d6) (w 0x1fdc27a83bf0c92 0x16842908a610fa2 0x4400287750832 0x1f642ba80170036)) (q (w 0x4400d886b03de 0x1ec56743bf802e 0xefc31486a303d6 0x2bb40f543bf8bba) (w 0x4400d862914aa 0x122d0c471002e 0x8942d0886b0aea 0x5c008801b0bba))))) (q (q (q (q (w 0x16860f787d902d2 0x162c0dd8d87074d 0x2f7437185b314b6 0x18bc27a85390e76) (w 0xd641b483e90fee 0xe7c1ce835306aa 0x5942ee886b0aea 0x10643f487d102d6)) (q (w 0x7bc3ec8a6102d2 0x442d08775077e 0x369a0b4c0170036 0x1dd40b487e3077e) (w 0x5c00d80110b42 0x1dd43f183f883df 0x16ac313859f0b42 0x5940f78a610a76))) (q (q (w 0x6c0b4816b0c52 0x1fea0f7c0170022 0x1dec2cf8ac10d36 0xe9e00b80110036) (w 0x15fc1d38da70a75 0x18a43f181ef03d6 0xefc2d0877502d2 0x5c008801b0bba)) (q (w 0x1f5c20c816b02ca 0x15345b2854a82d3 0x7ae27e8a0682d7 0x1fda0f7c0f708dd) (w 0x5a60b487df0d52 0x1934086831f058d 0x6242b2877a874f 0x312415885b30b6a)))) (q (q (q (w 0x1244078810d0ef2 0x5a41a7834d06a2 0xfe6324877a877f 0x1faa27ac0d9003d) (w 0xd3424884e11286 0x2cf22d0c169069e 0x17aa313c2770c66 0x2ddc49145eb8b0a)) (q (w 0x88c2fc82e703fa 0x1edc4878a2f0bce 0x932385c5750b6a 0x1c0c48b81bb1922) (w 0x14cc37a83f10b16 0x317c2f3859f03fa 0xd442ee87eb0832 0x5a41a583410eb6))) (q (q (w 0x21ac3bd85690b6a 0xc44303874589d6 0x192432687790626 0x1dc126479f8c7e) (w 0xfa438189a3073a 0xf340fe8cfd0dea 0xc4c18885e7121e 0x1f4625185690b6a)) (q (w 0x1f44209840b05e9 0x5dc3ae47d18946 0x37c1c687cb148e 0xbd45d08b2f018e) (w 0x107420587830122 0x11c41a0875b0826 0x1afa0bbc56902d2 0x13c23c1c0cd01ba)))))) (q (q (q (q (q (w 0x1e0c5d08b4b16ee 0x243c0fe86fd0eaa 0x2a8c3e881770bce 0x55c3f587630286) (w 0x12143cf8c630926 0xedc23883410eb6 0xc3c0b483b10776 0x15a418983110c0e)) (q (w 0x1dec2da863f10d6 0x138432687790c92 0x4741c7854a82af 0xeec27a84571696) (w 0x1d920bbc3b1076e 0x1f440bb876317a6 0xd043ad874518c6 0xeec1db84710696))) (q (q (w 0xc4c18886070762 0x16d431f886b0ad2 0x19343bc86490ef6 0xd340ab848901e2) (w 0xedc1ad84e102d2 0x55e0b483b10776 0x318a0bbc1690ec1 0xec41db83bb0d52)) (q (w 0xf3428c47458eca 0x1d1420c85e70e16 0x55c0bb8a2f0cae 0x21ac3bd85690b6a) (w 0xd043ad863f0c92 0x13ac48b415782d2 0x2a0a1e6ca1b1922 0x64403d8ce512aa)))) (q (q (q (w 0x1c0c1e6824d18d2 0x7f437c86f507e2 0x16d420c8c5f0bce 0xd043ad8745079b) (w 0x1c2e189831102d2 0x1134227849f15a5 0x52c00f47458a1e 0xedc1dd811f003f)) (q (w 0x14f23b0c1690762 0x260c0e48249005a 0xa9c15480f701e6 0xd043ad83110ec2) (w 0x1d863f5807b136a 0x1c8c28d872d06fd 0xb429d835f0b3e 0x44c1e48d6902da))) (q (q (w 0x11342d086350a32 0x2ae424f84e10f96 0x3c4026848d0922 0xd341a5875b06a2) (w 0x1ec0b48471069e 0x1de43f584190a1e 0x12fc5b984908a37 0x1d8c31a8a5d021a)) (q (w 0x146c08e811f0e8a 0x25f44da87610ef2 0x5a41a7834d0832 0x1fac03d8157061e) (w 0x1d162498b708a37 0x1d1427ac4f50ec5 0x13fc2484761818e 0x318c3b0811d01e2))))) (q (q (q (q (w 0x1fac3ae807b0a36 0xd2c2b3857f0b02 0xeec1db834f069a 0x14fc0ab81690762) (w 0x156c11c85d88a37 0x28f45f047618ac2 0x146c3b0479f84ee 0xedc1a683510bba)) (q (w 0x146e0ab867302d2 0x1faa3e8c6a90ec9 0x1d923ebc7790e16 0x1cc40b547d98d46) (w 0x1c2c1ad416b8e76 0x15a43eb435b8ef2 0x1244086851b0ef6 0x5a40ab834f069a))) (q (q (w 0x2a14124890e82af 0x1c5c38f875d0dea 0xa940868dab1466 0x195c2da83410eb6) (w 0x88c173835b145e 0x13843db8a2f0312 0x15a43e88c6302ae 0x5a41d883b70776)) (q (w 0x35fa0abc51b0ef6 0x1f6442842e78ada 0xec41dd83b702ae 0x15fc3b0415782d2) (w 0xd442ee894e86b7 0x19241df451b8696 0x19fc27085b50ef6 0x1d72385c1570d02)))) (q (q (q (w 0xaac3bd819116ba 0x2a641df87790c92 0x17f40ab876509c2 0x32943bc47d78e16) (w 0x1594312818904ee 0x1a0c3bd85b30c92 0x1c2c32a87d716f2 0x55c1a7834d06a2)) (q (w 0x19560b487650c66 0x1dea385cd170eb9 0x17742b385690ec2 0x5a41db834d06a2) (w 0x21ac339856907f2 0xf343f543f98fb2 0xd043ad849318c6 0x12242fc8d3b164a))) (q (q (w 0x19fc2fe82ad01e2 0x13841a6864d0ef2 0xec41fc85b516f2 0x1dec0b483bb076e) (w 0x338a1e6c1570c92 0x37c65c47d783fe 0xf343b187eb152e 0x25242a5819907d2)) (q (w 0x1f2c2fc85fb0cae 0x16d432a8b790cfe 0x193432487790ef6 0xf361fc81570eb6) (w 0xfe61e68157077d 0x16f44dd87d70511 0x1a0c4e6865908a6 0xfe4270868111ce)))))))) (q (q (q (q (q (q (q (w 0x1f2c1a0875b01be 0x318c49588f70caa 0xeec1d883b70fa2 0x16821a0c15702d2) (w 0x25243bc810d003e 0x1dec2d985650312 0x19545bc86830f96 0x13843b28bd318c6)) (q (w 0xedc1a6834b06a2 0xd043b183b10776 0xefc0b48157079a 0x1d9a0abc157079a) (w 0x11b21a0c1570a12 0xd2c31a87eb1b26 0x31c27a8169069e 0xec41dd83b70236))) (q (q (w 0xd341a0849101e2 0x1d9c3228169069e 0xedc00f434182ae 0x5a41a083b10776) (w 0x7c34f8c62803f 0x5a41dd83b70762 0x2d4a00fc1570ece 0x1c2c3bd41578afe)) (q (w 0x5a41a5856b0af2 0x9a44fa434182ee 0x1d843bc81890d0e 0x1f3431e85850ab6) (w 0xd341a885dd0bd6 0x7c594862d069e 0x5a41dd83b1076e 0xec4316851a877f)))) (q (q (q (w 0x253a1e6c58902d2 0xfe61a885dd0b12 0x13d64e086930ecd 0x1dec1e686a118c6) (w 0x7c5948177077e 0x5a41dd83b1076e 0x199c0f88b8e877f 0x9dc34c86250d12)) (q (w 0x35543bc8641059a 0x1d7431683510a7e 0x55c1668a4e879b 0x30541e6877b0c7a) (w 0xefc1a68351092e 0x2ca40bb834b069e 0xeec1d883b7003e 0xd440ab43cd82d2))) (q (q (w 0x18f40b483bf069a 0xcb619687e482af 0x1d9431e862706b5 0xd341a885dd02ae) (w 0x55e0b483b7069e 0x10640ab8b990ef5 0x2ca403d83cd18c6 0xeec1d883b7003e)) (q (w 0x1d741a0817702d2 0x5740bb43cd877e 0xec41db801f1652 0x2e3a28dc1690776) (w 0x199a2d0c1f105e2 0x146c63185a10d32 0x238c1df875d0ef6 0xec41dd801f079a))))) (q (q (q (q (w 0x9dc31282cd076e 0xd440b4834f0c82 0x2efc2f343cd8c5a 0x1a641ad451b8832) (w 0xf3435d851b18c6 0xd2c1a885dd0c82 0xeec0bb8341069a 0xd060b483b70762)) (q (w 0x1de40ab8d550ef5 0x2ca41df875d0682 0xeec1d883b7003e 0x1d920abc17702d2) (w 0xedc00f8b29044a 0xd060b483bb0762 0xd6e63184971829 0x5a41d8834b07f1))) (q (q (w 0xefe1a087630c56 0xefc19a84f50ef5 0xedc00f8b2902ae 0x5dc0b483bb0762) (w 0xd2c1dd83bf06b6 0x5a41a783b1076e 0x2dba1adc3410ec6 0x1d8c24b815701da)) (q (w 0x5a41a5834f0682 0x15fc0ae877a8683 0xd04631876519ce 0xd440ab835b0eba) (w 0xedc00f8b290696 0x5dc0b483bb0762 0x2ca43d3876482af 0xeec1d883b7003e)))) (q (q (q (w 0x55e0ab886b02d2 0x34d20aec4f717cd 0x15e446a41778cc2 0xb2c0d481d28683) (w 0xd6e06586b6869f 0xec603880690b85 0x1c721ddc07b17fd 0x31c58443bf8702)) (q (w 0x1ec06b8cc0879b 0x125e2d3853287f3 0x13d6082810b0ecd 0x7d228dc17f0ecd) (w 0x20622d0c31704fa 0x105c2bd852b18ee 0x20622e1c8870ace 0x221c2bd85c30a36))) (q (q (w 0x7d41788c128a37 0x2c9c13f89d70356 0x1bfa2e1c649020e 0x2c240a381cd120a) (w 0x221c03d816d0ff6 0xa5414b88190a36 0x22640be818101d2 0x3b214bc911018e)) (q (w 0xb3c18b45eb807a 0x52c584881902f2 0x2d43df86a9116e 0xa2c13488df0bd6) (w 0x20d4490884d0c9a 0x31c443816d052e 0x12c41fd8978852f 0x19242208b59091a)))))) (q (q (q (q (q (w 0x12cc1df8978862f 0x192418b80bf0c4a 0x1fec20b83450a36 0x14b402086350882) (w 0x17ae4a188d887f7 0x1104235804109e9 0x189e44c8635052e 0x99e2ee82670bed)) (q (w 0x19561fe84010911 0x10a63cd842904cd 0x1a061cc8b1f0a31 0x31b40448c2b0149) (w 0x12c40f48257047a 0x99c32a8a530bb6 0x1a04203841911b2 0x2f944438b0b0f36))) (q (q (w 0xfec25f853106a6 0x189c18b89111492 0x110423584690082 0x1fec44c8635052e) (w 0x22dc5eb88de814b 0xa5c44c8441014a 0x8f603d8b32814b 0x104425080ad18c9)) (q (w 0x1d9c03480710812 0xe1c1cd839914a6 0x192424883690702 0x1041a9887111a2) (w 0xd4c4da8b0084af 0x221c0528493116e 0x261449042679132 0x66c25084ce87f7)))) (q (q (q (w 0x24cc2a88a530436 0x9942fb85b307fa 0x102420c841111b2 0x12441b48399080e) (w 0x21c4468884d0c9a 0xfec40c88c306a6 0x1a440c817d106a 0x14c40b6826700f6)) (q (w 0x95c1a98b0b0f36 0x29424988b706c2 0x66e44c8441110e 0x294a12bc4010851) (w 0x17aa12bc2570a06 0x2c2c29882571362 0x66c45b84e106a6 0x22641b08493110e))) (q (q (w 0x1874062419b814a 0x170c1fd884c818b 0x5f40bc8257906a 0xd1428d857b1032) (w 0x1fec296819b082e 0x2444443863502da 0x5f412b419b9132 0x14ac64e88190422)) (q (w 0x105c1a2851b0af6 0x221c31a816d0ff6 0x95e2d288de8423 0x99e034804b023d) (w 0x24840dbc0cb036d 0x1dcc37982671872 0x152c11385c50eee 0x2b8424883690a9e))))) (q (q (q (q (w 0x20d44d8851d09c2 0x5b443881bb02fa 0xfee2ee84bf0882 0x213460983330585) (w 0x1ec0e481890322 0x149c46183fb1032 0x14cc64e86130c42 0x844443816d04ae)) (q (w 0x66c14b86351606 0x24440528493116e 0x26c429042119132 0x12fc10888d90832) (w 0xa5c31a819b1606 0x29424988b7110e 0x26c445b419b9132 0x226405284930423))) (q (q (w 0x161c4bb88d884af 0x21342b3823d1032 0x5b4324864d1186 0x29424988b7110e) (w 0x66c2978b03097e 0x95c14b88990c6a 0xac0578cd487f7 0x2c2453a839b023e)) (q (w 0x124440c836900f6 0x104446c84e10b0e 0x21c429089770a3a 0x22dc443844102da) (w 0x12fc2b380a50926 0x18d40cd852f1606 0xfec12b82971132 0x105e03d8652852f)))) (q (q (q (w 0x206420c842989c2 0x15f42c088d90bd6 0xa5c46144a18ace 0x66c12b83fb0942) (w 0x124c45b88870882 0x20620cdc899014a 0x5fc4268835192a 0x3c427a810d030a)) (q (w 0x28942b042578336 0x5f42c08c51106a 0x66c241848501e2 0x95c461852b014a) (w 0xfee6b88b52852f 0x11041fd89b10941 0xa5c086852b116e 0x121424182571186))) (q (q (w 0x221c05284930336 0xe0451a40a59132 0x134c5e1419b8c92 0x194a12bc44109ee) (w 0xa5e1c7838d16aa 0x237a1c6c52b10a9 0x294454838f805e 0x221a052c8991222)) (q (w 0x15ec65a43fb8af6 0x12861078aa8890b 0x3272258c3c306bd 0x133e31780e11a86) (w 0x303a27ac40b0e19 0x14ac4e2451b89ee 0x140c4bc45c38c52 0x2dc30884bc8b8b))))))) (q (q (q (q (q (q (w 0x110412b851b09ee 0x176e1848c0684af 0x17ae0fd81f90519 0x2ebc6c2825701d9) (w 0x18d4269849308d2 0x109c67940ed888e 0x17e433f42578856 0x1f9c571816a8c27)) (q (w 0x189e1c08b4e82d7 0x120c4ee8a3f0b35 0x42c08289688b37 0x1b8c59d465596b2) (w 0x3343694681848e 0x1761ff805c8d0f 0x14d429c83d512a1 0x92c03a468982fe))) (q (q (w 0x1a4e0638be280eb 0xb022e2c5070b89 0x33ca160c641021a 0x189234cc63512ae) (w 0x2d405c848b096a 0xc5c05f86248173 0x2e4234846b0966 0x14ac32486350882)) (q (w 0x2fe32483be8173 0xc5e4bc85a71939 0x1f2c05c80bf19e6 0x1ff44178c770faa) (w 0x35cc2bd85750a56 0x18d42b387c71042 0x4a406284bc877f 0x118422e89790a06)))) (q (q (q (w 0x33c441940c58882 0x2fc2b780c508bb 0x31dc3ea87cb020a 0x20bc2bd87fd0ace) (w 0x35cc29588210aea 0x2ebc69543bf877e 0x134c28d815d08d2 0x18d4220819b0d32)) (q (w 0x3c05c44b38c92 0x17640f882828d33 0x14042b289070c4a 0x2fcc5f38387096a) (w 0x12d61d986490882 0x20840a58b090ff9 0xf43d18c050a03 0x1f2c1b2846b018e))) (q (q (w 0x11043e38699096a 0x12cc413852b0c6a 0x11ae0a58b08807b 0x1e8c29985810a01) (w 0x2f9423280c707b2 0x110401e8cf312f2 0x12cc413852b0c6a 0xf632484410c4e)) (q (w 0x25f44da89a1052d 0xefc22087fd00f6 0x124c41388210c92 0x176214bc82f007a) (w 0x156c0d384010a12 0x14ac32484810ac2 0x143467944818b02 0x266c65082810782))))) (q (q (q (q (w 0x16cc35a855d0e46 0xe7447d807100d2 0x10641df844d103a 0x5e41b480ad105e) (w 0x314299859f180a 0x110432484910702 0x124c4138481020a 0x31dc3ea87cb1042)) (q (w 0x160431a852b007a 0x414062403d852e 0x177429f845d018b 0x31dc3ea87cb017e) (w 0xa5e295803d0afa 0xa5c05c897908b9 0x1f2c05f85dd0a7e 0xf42be8c770faa))) (q (q (w 0x1a6205cc7c70a56 0x14e467980c5818a 0x1f1c61b81870b4e 0x15f405f852b0c6a) (w 0xa5e00780b9007a 0x16a429980c512f1 0x14ac31a87c7052e 0x31601e857d017e)) (q (w 0x1ec0e489710735 0x1d5c0c4882106d2 0x14ac29f8835152a 0x117214bc57d0bba) (w 0x1be222ec5dd0a7e 0x1ccc39881f912e6 0xdfc0e581c91036 0xf8c0c481b30b66)))) (q (q (q (w 0xe6c6728a650ab6 0x2084021838700f6 0x11741a983650f96 0x192429f84711056) (w 0xa5c062857d0a56 0x18d401e80b90ffa 0x1934248403d877e 0x1a435c40b9821a)) (q (w 0x133c3fe40c580e2 0x20846b9857b0b4a 0x1254220848683f3 0x16a464e42978c7e) (w 0x12062f8867088bb 0x12ce281850719e5 0x84a25ac4c91769 0x84e12a81530122))) (q (q (w 0xade31182b70921 0x17fc24383690a95 0x2a840b544878866 0x97e12f878a82d7) (w 0x2fa267c355139d 0x102428c40bf8afa 0x160463b450189d6 0x141441945a78a56)) (q (w 0x1a66353882e8c4f 0xb0a350c9a10a3d 0x1aee326827f020e 0x122a379c6a71065) (w 0x2d41a646ff96aa 0x1c2e14b8beb0fea 0x2a3201ec03d1061 0x106434c4127824e)))))) (q (q (q (q (q (w 0x12fc41987a3176a 0x11045e088271042 0x11045eb88328d33 0x136c41946998d32) (w 0x110449c88328e1b 0x2a0c39d470d8e1a 0x20846cc80710e3b 0x20ac40e8cf307c2)) (q (w 0x217c41947318296 0x193440d87310772 0x48407884410916 0x2a7c34c80c70236) (w 0x1d5e38687a30296 0x1d6e23289ff0979 0x193440d87310eae 0x122424586070c22))) (q (q (w 0x2a7c38684410f8e 0x52c08d80f10242 0x1a645fc80c70f46 0x33ca259c70d0966) (w 0x335a398c4f709f6 0x1e1c12b8093006e 0x4740a3814900ca 0x286212bc0c70236)) (q (w 0x1dc3c38155006e 0xde1ff83f500ca 0x4840a38a030279 0x12241ff8821006e) (w 0x33cc063825701e2 0x12cc41387310d32 0x12cc41380ed0e1a 0xda40858488806f)))) (q (q (q (w 0xdc3d140ed8732 0x36645af871c806f 0x1e8c0a58a9f0236 0x1c41b480b91036) (w 0x20ac40e839f0732 0x20c41df88210882 0xdc2498827092a 0x160c0d581d6827b)) (q (w 0x1c4392835e83af 0x3664090851f1676 0x1134415881d0296 0xdc24988271042) (w 0x75a09ec7a3027a 0x24c3e5838b0072 0x99405580a9011e 0x2b440d80b902a6))) (q (q (w 0x19403886b91506 0x48439d87fd008a 0x52c54f8b090236 0x1104415881d0f46) (w 0x20bc2048411080e 0x4f420d87870832 0xdc4108493104e 0x9fc336838a8157)) (q (w 0x1ea448a81ab04fa 0x292a09eca33063e 0x366435c81d79676 0x47c03487a30192) (w 0x20ac40e89a1124e 0x124c41380ab1042 0x12c41cd4257806e 0x1ae40268265873a))))) (q (q (q (q (w 0x20ac40e8b3b0e4a 0x45466e80af089a 0x209c05582570226 0x125441883bf0926) (w 0x2c0a1fac0371042 0x1ae4318804d166a 0x147452584bf1066 0xefc410882b103a)) (q (w 0x12544188493104e 0x31c06a83f5006e 0x95c0898115015e 0x2c0a055c7a30156) (w 0xb3c09e42578c6a 0x106447b8bdc827b 0x24ac40e882f10c6 0xfd6379882e877f))) (q (q (w 0x208424988270832 0x2ac27086a1006e 0xde01b8493104e 0x1c2c3a540ab99fe) (w 0xffe22084951762 0x1762259c10b1805 0x16044e5466d8476 0xf5c1b346998a56)) (q (w 0x36c1ad403b8076 0xf5e1f184f886b7 0x13e606d80251241 0x52c3d646a193de) (w 0x1c3666c867c8e17 0x214a38ec8b90239 0x1b0a398c86d005e 0xad613b829d056a)))) (q (q (q (w 0x6c40e7823b058d 0x1f2442a46c38c96 0x1d2e22480150a56 0x9dc17582b30539) (w 0xa4c69985388567 0x18dc29582f714d6 0x1124222861b001e 0x1d2c2ae40c18182)) (q (w 0x192c05d80c10566 0xe22060c6370a56 0x157416383fd020e 0x1894178801510aa) (w 0x192c29582770182 0xa540ad42938c6e 0xad407480b514d6 0xbcc17682f10526))) (q (q (w 0x14ac32580c10c4a 0x56a060c63704ee 0x14d410a82a101d2 0x14ac0d881f50302) (w 0x30400d863704ee 0x14d42d4866c8527 0x18940fa82950d1e 0x2ec36182c70586)) (q (w 0x6c31b8277016a 0x157442a83fd0182 0x2ee325852b0526 0x60429a82150541) (w 0x40c36142158c6e 0x30405d821503ea 0x2ee13b852b0036 0xa840fa844b14e1))))))))) (q (q (q (q (q (q (q (q (w 0xe240ad85a90772 0x18dc00681850a6a 0x12041e985328183 0x176418685a5131e) (w 0x157403083850d86 0x9dc32581b310aa 0xa4e29587210c6e 0xa4c3b182250ee9)) (q (w 0x3843f742938176 0x12159c16502d2 0x1fda15ac8dd07f6 0xe2442a42eb8566) (w 0xc340d881cf0ba2 0x340c2815b0542 0x18dc13b852b0526 0x16c418281f48527))) (q (q (w 0x56c1b182150542 0x61406085390a6a 0x73c0b381b3069a 0x14ac325855d0ab6) (w 0x30605d863704ee 0xca4061830d1239 0xa4c59e865b0b9e 0x18dc13b852b0e42)) (q (w 0xae429a40c38182 0x112c1d985b1129e 0x14ac32586630c4a 0x30c05d863704ee) (w 0x852149c0c10b8e 0x9dc295818102b6 0x17c429942b98c6e 0x112c1d9836705db)))) (q (q (q (w 0x28fc16382f10c4a 0x192c0d9885500c2 0x2ec31b82770a56 0xbb43b042f78182) (w 0xbdc1a683b70696 0x2ec31b852b0c96 0xae414981f50182 0xd8c2f885b08527)) (q (w 0xa4c0c285390a6a 0x30c06086370a56 0x179442a40c38572 0x30c0d885d10d86) (w 0xbac06082770a56 0x30e31b8b808183 0x110c4bc84970031 0x18416382f10c4a))) (q (q (w 0x18dc13b85590712 0x14ac59380c303ea 0x172432580c10e32 0x14e44fc834a8527) (w 0xbac58382ec85d7 0x14ac14985610366 0x30438c80bb0c6e 0x61417542938c96)) (q (w 0x15742ad81b3069a 0x1c6405d86370a56 0x1da2176c64b0182 0xbac0c282f782ae) (w 0x116c29c430d8c6e 0xca43128181042a 0x1b0c1638a3f0d1e 0xc340d9885500c2))))) (q (q (q (q (w 0x2ec31b82770a56 0xbb432580c10e32 0x156a060c2ed0526 0x2c1c1a685330be2) (w 0x2ec175830d030a 0x85631b864b0a56 0x1572149c07b1795 0x5a43f78a7b0be2)) (q (w 0x192c295821502ce 0x192c1c3827482cf 0xc142e485b0842b 0xd8c15085350026) (w 0x14ac1a5803f160e 0x17c43b4403f8c6e 0x14e42998185003e 0xae40fa850d007e))) (q (q (w 0x15842ad8a0f0362 0x2ec31b82770c96 0x14ac060821502ce 0x172c33585b0803f) (w 0x111c0fa86250362 0xd8c15080130a1a 0x61429c853502b6 0x9dc32582b9069a)) (q (w 0x8540b380bb0c6e 0x30400f83810a56 0x59450b8bf0803f 0x8540b3801f0022) (w 0x7e31b852b0182 0x25b201fc1690fdd 0xc7c61640bb888e 0x7c2aa82770592)))) (q (q (q (w 0xc041968a3c8183 0x192c1648ad5041a 0x15f401f863704ee 0x17620b2c0c1003e) (w 0x4220b3c6670772 0x60417741098c96 0x60455241698c6e 0x83631b8327147a)) (q (w 0x15942be803f0476 0x304295864b0366 0x42613b8109003e 0x5de2e681770031) (w 0xc0451e83070659 0x2f5405a82f7132a 0x192c16481650212 0x15f401f863704ee))) (q (q (w 0x1b6a00fc0c1003e 0x14ca060c6370302 0xd04441410992f2 0x4220b2cb83102a) (w 0x89445241098c6a 0x2fd42e14275912a 0x15fc29589790212 0x28fc0f886668213)) (q (w 0x134c26b8d0c8573 0x81e13e820685d7 0x55a176c0d70f81 0x18dc0c2829d04f6) (w 0x180c68a41578532 0xc1631a8baa85df 0xaba0f5c64503d5 0xfa194c2ad1a46)))))) (q (q (q (q (q (w 0x136469b432d94c6 0x68629f81a08683 0x16321c2c6391249 0xa0409343d389fe) (w 0xfee18e8664824f 0x1b2159c2b313d5 0x3ac4ae406d8c6e 0x116e08689148897)) (q (w 0x572181c31b0605 0x11043a2415d888e 0x83618e820c8637 0x195218ec58f0edd) (w 0x15cc4d644818c92 0x16362b58d38892f 0x8f22c7c571148d 0x32c6c4423d8ae6))) (q (q (w 0x17c62b68c688bcb 0x17821d8c07b0761 0xee420145e18af2 0x100e0dd89928773) (w 0x186e442856f1181 0x15a646b85691181 0x17dc2ae822f0369 0x108e21187aa845f)) (q (w 0x17de442857511ad 0x181232ac01305ed 0x17da279c4f30e82 0x34ca32dc005044a) (w 0x14ac31b8d1702fa 0x22142bd88168ccb 0x20e400f88208cdb 0x1ffc00f87fc8d1f)))) (q (q (q (w 0x196a347c68f0af6 0x3dc63d46c38d5e 0x33b236dc121023e 0x31ec66847198822) (w 0x1b6c03880690d82 0xb2419382be8db7 0x3c00a8084857f 0xb7c16e82ac801f)) (q (w 0x191427e8be68e43 0x5f41e7822e8e83 0x27dc2958649030a 0x8be31b857d193a) (w 0x22321e7c2d7149d 0x179a3a2c225005e 0x2e8417a474b863a 0x109c27d85248eaf))) (q (q (w 0x13ee3538d6a884f 0x1ef2292c7150759 0x201a0d0c7ad0342 0x154238ac817005e) (w 0x24023aec2230456 0xf4c42547638a1e 0x1da606b87bc87a7 0x7523b7c3650635)) (q (w 0xb540be8781123e 0x1dd62a482ba8ee7 0x236a3bbc9d10a39 0x22123bcc7630d86) (w 0x144948121072e 0x1304579439791b6 0x239428e804d07c6 0x233423b8c4f0a3e))))) (q (q (q (q (w 0x1de445a843510da 0xe4c23d43e381ba 0x177c463811f13ca 0xeb21c9c005086a) (w 0x138c1c9855f19f2 0x37406683e309ce 0x10d443688cd072e 0x155c46d8779116a)) (q (w 0x12da066c779116a 0x30d411d838900c2 0x35021c9ca3f07fa 0x1d845a983af001a) (w 0x13a43db43978a56 0x33634d80cc87c7 0x1ddc3bc85571169 0x22d406688df09d2))) (q (q (w 0x270444240cd8ef2 0x259a23dc8c1086b 0xf6c05344b78fce 0x24f40678920814f) (w 0xf6e5dd87bc819f 0x2bda3b0cb191549 0x2df4655477798f2 0x2d0a3bcc36f09d2)) (q (w 0x10e44c4477b8c12 0x1e9e22b8453086e 0x225a3d4c2771269 0x14c1a747c193a2) (w 0x5a21a7c3fb0eca 0x3224460416986c2 0x33421fdc1890322 0x11c431345638ac6)))) (q (q (q (w 0x16e40c6854c8f93 0x1a3424185ae8b73 0x1a36204851e8907 0x175e2eb86630d21) (w 0x27da331c3351065 0x15ec4d147cd8c6a 0x9fc4a287ca8fa3 0x169c19582330c1e)) (q (w 0x14ac6428c570b02 0x198c412810d0356 0x189431788328467 0x41c13f82c705e2) (w 0x5e43e581f50892 0x20ca163c7c702fe 0x172c16382f181c2 0x8cc2c1852b0b4e))) (q (q (w 0x198c412864b0356 0x3564307845c8467 0xe6c1a9810d074e 0x2084347836900f6) (w 0x20c415287c7071a 0xb1e2be8c870ffa 0x2c1c352849f1471 0x14fc6438cf101c2)) (q (w 0x14ac2be82150bba 0xdc16385591066 0x9241d4870c858f 0x179c1b48355048a) (w 0x10644be89b518be 0x208c4158827093e 0x208403d8c87006e 0x20bc6bc88670657))))))) (q (q (q (q (q (q (w 0x198c41285b3058e 0x8cc3fe8831106a 0x1b9c2af42c7990e 0xea40c48519048e) (w 0x16ec1b483590aca 0xcac20c897d136a 0x20cc3548827093e 0x192c40e882b105e)) (q (w 0x20843fe807b0a56 0x208c15282c70d1e 0x20d43318825006e 0xcae64382331062) (w 0x6240e4816d05e1 0x1ec195857d0aba 0x14ac16388210d1e 0x1ff4418864b054a))) (q (q (w 0x270a119cc870466 0x34a43e542c78c5e 0x160434c868902f2 0x183c310827f10de) (w 0x14fc3e389bd03e6 0x6ac11986730c96 0x20c01a818283e7 0x754608825b0416)) (q (w 0x16040308d7702f2 0x1f1c0f981ab0b5e 0x1a52041c2cf0466 0x20c20c1c36912fa) (w 0xf20f9cc870c4e 0x60c417403d990e 0x20c3fe82331042 0x60e34f82328107)))) (q (q (q (w 0x60c24f85091959 0x7cc01e8c870106 0xf6119869d0466 0x19c201dc03b0431) (w 0x132441140838c1e 0x106c31385210156 0x54c3c387a31042 0x60e6438831028e)) (q (w 0x20cc0f9c0ab0a09 0x20c43d184c91046 0x1f24418420b990e 0x127c2444219990e) (w 0x24c047838b0467 0x2094055810d0286 0x138420d87870432 0xf4105851d0a42))) (q (q (w 0x60c18f8c870a1e 0x339201ec8211342 0x5fc2c5409386aa 0x246a055c5330a76) (w 0x1044049403d807a 0x63c03586808127 0x115c3d3835506b2 0xf440d881d1056)) (q (w 0x63c03582468307 0x206c40e86e30d72 0x9c4174406b807a 0x1784105c6590622) (w 0x38c097806b0433 0x13940c1813501a2 0x20ac26485010a32 0x106401e881b103a))))) (q (q (q (q (w 0x1ff46bc88230f46 0x20bc4138c871062 0x1b6c2af406b8de6 0x1ac4a1852109d6) (w 0x206c40e882b0832 0x209c379882f1046 0x1ae67f8821007a 0x20cc64381f31061)) (q (w 0x254c299406b80d6 0x218c324852b0ab6 0x17ec26740d18b66 0x3445ee80e38cfe) (w 0xdc411881d0c5e 0x20bc20c88331256 0x218c07183be81a3 0x1ac6c080d10b02))) (q (q (w 0x208401b85011046 0x167c4138c871062 0x2b744c440e38de6 0x9cc4c44183815e) (w 0x60c15882ad0332 0x33c4299856f0a4e 0x23f41a985870c5e 0x206c415845308a2)) (q (w 0x20c4411806b007a 0x60e2ee8833190e 0xe6c20880231295 0x299441441998732) (w 0x7ce0c483690a92 0x7e42b783c10ee1 0x321c418881d1056 0x6620fcc5dd1042)))) (q (q (q (w 0x26243d381f903e6 0xab433f82270096 0x180c2fd84390556 0x1404411882b0306) (w 0x209c01b892b1042 0x60e419803d1036 0x33cc15582690175 0x15742d583810312)) (q (w 0x160431780d10ab6 0x16cc43186490a56 0x20bc6c0841911f6 0x206c41980e30306) (w 0x2084280806b007a 0x3464138c871062 0x1c0c4da809b0499 0x7f418e86f506aa))) (q (q (w 0x146433d8c5f11f6 0x20ac1fa84190a42 0x321c418806b0376 0x206c18983111042) (w 0xfd201ec827007a 0x2084068803d0aea 0x321c41880371046 0x209c01b882313c6)) (q (w 0x1bec64388310c4e 0x85c1ee40379066 0x1ae038839e807b 0x187a04dc0f71a91) (w 0x7f405e40d18312 0x115205ec5e70bda 0x219c01b40e39296 0x60e19c8a3c806f)))))) (q (q (q (q (q (w 0xda0ccca3d006d 0x3a41a741f38612 0x18e46108c550ec2 0x7e63fb8781123e) (w 0x16cc46f86170d21 0xef423a829f0ef6 0xdbc063830f09c2 0x2cdc2538a6911da)) (q (w 0x160403288851182 0xb5407d877303a6 0x1fdc3c0891f02fa 0x3a40d28764842f) (w 0xa6c14f8adb1632 0x85c0c482af04d2 0xb5401780fb0c72 0x21743b2421782fa))) (q (q (w 0x112c3b981dd00aa 0x1e0448f82170ace 0xb5401787f702fa 0x85c0fc884a842f) (w 0x22120fcc02f02fa 0x5b440b866d15d6 0x85e31c81890ec2 0x96e4258c1714f9)) (q (w 0x18e451e8995042e 0x212c13b82c90fee 0xb245c4825a842f 0x221212dc84b04ee) (w 0x2cb440b827180f6 0x9ce336881702da 0xa7a158c0e9162d 0x9dc0d782b104e6)))) (q (q (q (w 0x85c12d82c90c72 0x2e2460b41af9096 0x190413b82c9046a 0x8343f8421791b6) (w 0x1fdc10b879f0562 0x6be42581af11b6 0x22d410bc46b1109 0x8d63de80c70926)) (q (w 0x8d44538a771109 0x9c408e4235818e 0x241451e895e84b7 0x9ce31c87f70646) (w 0x241460581690031 0x8d412d80f117b6 0x2dfa0b4c7f7018e 0x1fdc1918905147a))) (q (q (w 0x229a0b4c169046b 0x5a6187816917fa 0x188c0b482b10469 0x9cc30b82690c42) (w 0x301a0b4c1af102e 0xa6463f83d90be6 0x6141b2844b00da 0x1884311827b0eca)) (q (w 0x8d65c4806d8562 0x29242498ccb1169 0x6241fd855d11ae 0x724324852b110a) (w 0x19241828b570b9e 0xa7458c830115ca 0x12fc31c829f02da 0x60a139c88500f6))))) (q (q (q (q (w 0x52445a87990a46 0x2b943fb81470296 0x9cc45380fb023e 0x3c03d823d1182) (w 0x8d43b28445110a 0x1b414e829f02da 0xac440b81af0cda 0x287405042358c72)) (q (w 0x1fdc0a381490f32 0x19245e889788143 0x3ec61e88a70252 0x2304050811f01e2) (w 0x14bc29684a1047a 0x11142368885001e 0x2b941528b890eca 0x2c6414f816d0602))) (q (q (w 0x205c0d7806d053a 0x9c411a86390562 0x13fc0a1400f902e 0x96c0788903012a) (w 0xa6c14f8b19018e 0x2304442823d02da 0x205c31c86170c92 0x3c2878169035e)) (q (w 0x1b427f8be680db 0x1b6220800f0926 0x22d406382170f79 0x28666e81d6812b) (w 0x1914248836904c9 0x1cac05088df15d2 0x2c2406a8a830d82 0x21b4466844d0296)))) (q (q (q (w 0x221403d84410086 0x1ef407980f1116a 0x299434586b082d3 0x7244608189070e) (w 0x9e40b68181047a 0x1fdc14e82990c42 0x2afa11ac07b0c9e 0x5a411a8ae50296)) (q (w 0x1b445a8095110a 0x6bc33688170c72 0xeec442406d801e 0x5a645a814b012b) (w 0x216410c4235902e 0x235c35c83ed0433 0x4bc09b813511be 0x1a7c35780c901aa))) (q (q (w 0x21b4466811f14ee 0x8d4442807b01f6 0x229c0078043102e 0x3e3de81af00da) (w 0x10e295857d0185 0x1b64538095102d 0x10ec2f04095835e 0x1a140c780d50d72)) (q (w 0x1f7453b88f508f2 0x21b446688d707da 0x2ac2061c8df01f6 0x178435c818f85de) (w 0x35409781350416 0x13bc2768a770192 0x1abc46f80c311ae 0x6bc43688cd0d3e)))))))) (q (q (q (q (q (q (w 0x25445387bd102e 0x205c4538169110a 0x2afa04ac7bd035e 0x28458480d51506) (w 0x194a050c07b0296 0x2ba434e88d70832 0x1ec05088df0c8a 0x233445a814b110a)) (q (w 0x50a061c44110da 0x1224324805d0666 0x5a627f8493140e 0x42c3b282b10edd) (w 0x2540618169020a 0x3c0d7866d102e 0x191432940958f7a 0x316405088df15d2))) (q (q (w 0x240c0a988851476 0x51c43688cd0882 0x6bc33687bd012a 0x2540a3806d102e) (w 0x15fc36b406d835e 0x230446d8763116a 0x1b440b88851aaa 0x13841734095835e)) (q (w 0x23044be8369052e 0x237c2bf888511ae 0x229c34d8a270d56 0xb5c3b188b5012a) (w 0x205c0d7806d11b6 0x28b4611829880db 0x2e5461940958c72 0x7c01b40c391ce)))) (q (q (q (w 0x229c066889682d3 0x8d611280cc835f 0x72212dca831675 0x3dc3658921022a) (w 0x252464a831101e6 0x2abc11642738322 0xc4c11485c1032e 0xa763508a82852f)) (q (w 0x65c116c9730459 0x65e18982290b82 0xab439082231ab5 0x33dc34842ef855e) (w 0xf0c07b8a1e85e3 0x48421c8437004e 0x26e449f811b0a42 0x52c26480d9028a))) (q (q (w 0xc066ce8520828b 0xbda164c2c9006d 0x116a083c10f020e 0x1b0c44c43099642) (w 0x2a6401b43239152 0x4f6086813c8657 0x2212199c0d70f55 0xd3e44083398d4e)) (q (w 0x229c0d781f9001d 0x7e63a2889c801f 0x17621d4c9fb1135 0x16c21ddc6ab0d36) (w 0x18a42e1853506c2 0xef60c3857f0a56 0x212a1dfc57f0cc9 0x29345c643d98d46))))) (q (q (q (q (w 0x32c63741b38366 0x233c12e43dd8512 0x18ec084801c84bb 0x18f44eb81670cc2) (w 0x7b40f4852b0c52 0x166a00fc01f077a 0x18342d7825d0906 0x15fc29582d30356)) (q (w 0x256c00f83b682cf 0xeec51f83af171a 0x1a8c01f857f0a56 0x6cc1c4401f8d36) (w 0x6c42e8823b1462 0xb445278495003e 0x6cc2cd8388803f 0x6c42e8823b1462))) (q (q (w 0x1fe4168869b149e 0x293a0d8c57f0a56 0xb020d9c2d11322 0x10042b081b3056e) (w 0x7c0d883bb147e 0x15fc29587f90c7a 0x59c1ec869b0d56 0x4a00fc3d90d56)) (q (w 0x89444d416786c6 0x7e00f89008363 0x6ce1c085070921 0x8ee37f80f1157d) (w 0xcd443b425d8832 0xd42fa42d1910a 0x14ac3328d170cde 0x3a415042d38afe)))) (q (q (q (w 0x138c450436384f6 0xede16d8c08875f 0x18ac220849508c9 0xd8460380948777) (w 0x18b429585350b86 0xefa1ecc17d012b 0x19442c2852b0d12 0x3fc1b8847c877f)) (q (w 0xdc6284848081ff 0x222a1fac1530285 0xecc08441b18362 0x28542e1410982ee) (w 0xc14147867082ef 0xa3e32e84d50886 0xfee28f84a309a1 0xda200c24b0399))) (q (q (w 0x82404443cf879e 0x1952044c0a90146 0x6d2051c01d0032 0x2eb415c866703e2) (w 0xbdc6a0827b0766 0xa9431683970a56 0xbd2054c63d003e 0x14ac0bb41b58cae)) (q (w 0x5b404a41778afe 0x1aac2bf86a305ae 0x157204ac3cf006e 0x11c459685610726) (w 0x54c295857900f6 0x15e404a84010f26 0x21e435588b100f6 0x2562bf869b0c7a)))))) (q (q (q (w 0xf3c04a83d91015 0x1a8c01b86ab05ae 0xf641e740958afe 0x7c601b86ab05ae) (w 0x2540d880cd1115 0x301c14c409588e2 0x6140ad81770a6a 0xe5c23f83870152)) (q (w 0xb4c351869b0153 0x226c24a852b0afe 0x7c152863d012a 0x1aac16b83cf0c5a) (w 0x126204ac6ad006e 0x7c152863d0152 0x25428783cf0c5a 0x15fc34d852b0d56))) (w 0x2a601b82d70d46 0xdc0dd86a300da 0xdb 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,66527433515093),(4,2150098844208105591415719610859524),(5,1805979735667294212),(7,1135024766191050873),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,16711999542),(23,139102516093015),(27,1474612),(29,71334445664062866655125668),(30,15905955972),(31,1966243),(33,132506654777517),(46,15436669071),(49,74356280566225577106915463),(53,468418346611146757),(54,136904700231721),(58,508963935249285137),(65,9335178530961013309619),(67,1843307),(68,62871669612198455084646532),(70,1315084628981489668),(73,3837359663229853835305),(74,136904700592180),(76,7181353014),(77,40135865565191),(79,1139537711398051893),(80,2576128494387740951589298096119837),(81,131956026753228),(82,139649050722388),(83,66800826302577616448790670),(84,1121523315036717108),(85,614092012816045240081272307845),(89,38387158331941710465400836),(92,999917328870719671),(93,76473634987712128990503090),(94,2292184664061653044441381033279504),(95,132506655056079),(96,1139534963693494445),(97,21103786607842453527155179008228253740),(98,1787969188669833225),(103,262463237633904823839481896966),(104,71939609662750368669941799),(112,139104396042404),(113,262468980880201815603684622340),(118,549710667369676026855421452356),(126,3763527634444456624148),(127,423386198628032519),(131,1080982120351064196),(132,190836401132477461902091289259966555978208987222958212),(136,131948576833633),(146,8560329651540653170743),(147,118210050556051),(149,9224371956933029675195),(158,999917328132399273),(162,3911146639523953696797),(171,6936804533561963102321),(173,9003056067342853505173),(174,9076811514592278274183),(175,1004372544080191591),(176,896276805966422054),(177,544994385696464934),(178,136355549347945),(179,119860593467525),(180,15503646772),(181,11601929388159614719231963237096852506630597132320),(185,1315075283132653572),(186,441397847553171506),(193,62871116304461183029747848),(195,810742502202318980),(197,2150098843603716459575852614696964),(199,391853303446970375),(203,572013781216280623),(204,103915527094324),(205,8523409190731657134287),(206,10847144912193109426215),(207,10847144907794660253702),(208,544992185599819804),(215,16913187028),(217,9076838533990616522902),(218,2576170584953502769928000296812610),(219,1787965339506745350),(220,1035923583082487942),(231,1071984270166646959),(235,8032148671856153204924616953561117),(241,8302021240249244057760),(242,73752592545788292178264270),(243,3910984495092619116572),(245,1148541614467752086),(247,34088551882759),(248,76171514159232466801729588),(249,16980090932),(250,102266259734690),(252,1139537163924217958),(256,468412297619251205),(259,860288146155643045),(261,571990141984759834),(262,105015642857634),(264,139653010145313),(265,936860885364105361),(266,8560329705974398378119),(267,1134960435163013140),(268,36173581775085197905516131428135955471722420183066),(274,16979255381),(276,30239925592079),(278,38387453335714109019439118),(279,596759038729724015453832396981),(280,9076843046387410083975),(281,74961665957369359715844246),(282,712789),(285,4990007617582793082260205609492512),(286,463910897484898340),(289,455617248347862551842549194846),(291,88255421988844984502124548),(299,990910129817288852),(301,2576128492272046993798201084141572),(302,4990007617582793154327145496256544),(303,571985729063081916551474102417),(306,97926828689894800309157892),(307,40134791921671),(312,16911769609),(313,314468810350093051878288302121),(314,1139547059529613432),(321,837769598330101906),(327,5132058769976383924501000251416741),(329,544975691784421417),(331,4685941425712012869679),(332,846777897163456660),(334,14647012062340917231639),(337,140200014946454),(344,1135024216233648262),(345,139103724544169),(346,9372062951427111821353),(347,74357129229051205103542439),(349,572017632124526614),(350,855785096552431766),(351,74355690229880072573337762),(352,136903627563186),(354,46732801212438),(355,1139548159443697837),(356,12416639028),(360,127007955779656),(371,4685981958111276490793),(373,8302030245798761267240),(374,29139004432392),(375,32038784970290135474339862),(376,631423777755140872551546732710),(377,9076897086833086128283),(378,262472306053458114634320543810),(379,131951194325124),(384,1080925489730388048),(385,139100771729555),(386,9224480049370997866674),(388,74357129233564150646890646),(390,594281344893407867997734977670),(395,73753367367587282646843597),(396,468425493705203782),(397,1013428127954141332),(398,490934144717930540),(401,9371959417022582866041),(403,105015642783906),(404,88859811125191751070040070),(405,14429904948),(406,127558852305022),(409,4832272405),(410,139103724535895),(412,1974344),(414,571983915489803958286568579094),(416,1139532216055480416),(417,1010193228048634083570570797104),(418,1144046255204147305),(420,26374619235),(421,887298196832829572),(422,896305396087570564),(423,917576),(424,124804368744580),(429,1769950940997263366),(430,1459208065542299652),(431,1459212463857246212),(433,9002970478057132163219),(435,116561924366468),(440,9408879927867479441540),(443,56631157776391),(444,12027736550504854519879),(445,12027664488512367419398),(446,131949516365852),(447,12027736550504854511622),(450,959370087072440467),(452,117661570228358),(453,126457663250566),(454,1044962120432017574),(455,1144031411797172311),(467,118209782366374),(468,1139533865389334624),(469,544994385696727110),(470,15053020595190753755202),(471,53332421566486),(472,257522661627167865631523913737),(474,262474118076930293647676858374),(475,1121530463137759401),(476,571990867366736647201751490582),(477,1121517267924459716),(478,5111783786803857598217099603673220),(479,5111783786803857616249091104612521),(482,876640),(486,81918515552288),(487,136904701575220),(488,594278926303732231058777817224),(489,1135030815585640502),(491,468430991934496847),(493,138544975093782),(494,19949489871648497523294214),(497,38387564205356127261220902),(499,508966138500735024),(502,572019280922140745),(504,1842030525603495980),(505,10810269458237556883522),(506,999903580948406414),(507,1080922741421121609),(508,436889299586457629),(509,17614238568163927229129579126329704476),(511,9187478468785342161058),(512,4169432557562009624584),(513,614092012815491228047604260881),(523,4990022472863264538348701790576672),(529,126451958226972),(530,2271892347914856037619194541916176),(531,68010194893611054184792209),(532,4990005140187646518230543663177760),(535,131956429430928),(536,1071984270166769830),(538,9297731032431610044503),(542,6308945939),(543,14351972260597132320786),(549,1044952223887827077),(556,508963937866588197),(557,118209849516210),(563,25994967578498026805706756),(567,34088551882774),(569,4464607518428148318249),(570,4685941425714160517175),(573,9298194910890481688663),(576,8523395679932774629508),(578,544975690307805220),(579,609133602681357481412095959123),(580,999917878962077846),(583,9335169515514951745656),(587,463918595274473513),(589,468396903785209861),(598,609136323133165828765366542398),(600,1459212464192790532),(601,9076798001593970188423),(602,53332018855965),(603,18777495616067495370434128510565220356),(604,4685896367176086364180),(605,139105066508434),(615,436895898602676297),(616,262471399174598936929398964252),(622,544975690307805222),(623,138553499295951),(633,302088200514816231442559287346),(634,2292174757518618429041629762961436),(636,30240126607365),(637,139103656943721),(640,572010485164662857),(645,1148555360443424943),(646,74357940935341591244529842),(648,887266307572621385),(653,9076811514592278274198),(658,11695713173775615361090),(660,26106183779),(667,129757942939812),(670,172881056005563541084852520398541734068228),(672,38387859393796452441759781),(681,414377898989232148),(683,16912228385),(687,123314344747336099095494722),(689,122406174453914507237548038),(692,1135039062928728169),(710,4685981958111545188425),(711,4464607518426269147177),(715,15089720408761308700718),(716,8154032899861215109193),(718,554003234286264358),(720,74355727132373220223893654),(721,200118431744044),(728,1135039063399170220),(732,4169432591651031081001),(738,122609976647877),(741,74357830281905344559308966),(745,508950743257481257),(746,1144046262788341934),(747,42374132432687432042625728914939805858),(748,1144046262788145326),(749,1080994216388567221),(751,1842020080779714564),(752,65799361937179488204363274760380432425),(754,3557064723),(757,29140346839060),(760,4685981958108659130390),(763,138554572218473),(777,69826371149886),(778,9076811516241478590662),(781,138553901129833),(801,1080933736537448515),(809,4990022472863264538348701790502920),(813,131949516218453),(820,62568921720526574835605640),(822,138549740380265),(826,122106193763040056035655730),(828,534855083523314634201018392686),(834,69825297080375),(835,212951378865965642907943747588),(838,436900846203641888),(841,671089676631072797),(848,30240126795781),(857,2804229396311381688324),(858,1751936540138848260),(859,1769950938648330244),(860,1787965337157812228),(861,968375087236694163),(862,1751958533056086060),(863,1823994134176776196),(864,1842008532686258180),(866,855787295642820753),(867,3252489),(868,1260136399559269751729759626670037723579990020),(870,3186959),(871,122406432757871135072337926),(872,3252503),(873,25994340335139282386731012),(874,3350807),(878,3350817),(880,3219749),(881,3252517),(883,3350821),(884,3186983),(886,3252519),(887,3285287),(890,1769972931565568044),(891,1008859098793811989),(892,1783483730447679532),(894,1819512527466643500),(899,2662705),(900,3350833),(901,116554742792225),(904,1117015867454578899),(906,756671263690883112),(908,436895898267099168),(909,25994598643619853163036692),(910,92368640589844),(911,3350847),(914,3252549),(915,9408695262138332397718),(916,3318085),(918,3187015),(920,66526292639811),(921,69826370822199),(923,14942340130748496445506),(924,14942268070955837972498),(925,14610298737421724516418),(926,14757823148216879308818),(927,15052948535398095282194),(928,9408852906269715611783),(929,46730720731144),(932,27381252195),(933,279807698175818441516617416748),(934,14610330271413866733609),(935,69825297096763),(936,200118431883308),(937,16979574856),(938,3318111),(939,2150173131189781296628164591108116),(941,2787925302296982284059550938786404027631575174),(942,468430990793498671),(946,138548264091780),(947,1143994578694602878),(948,16911867925),(954,38387195225429858958237718),(955,67798659899040244571357978239244173341),(956,455617247499208736162452267081),(957,1130504673687797908),(958,954842291477151764),(961,1824004582758588422),(965,8523251547150365327510),(974,418865005472260125),(979,32039928803546089866297350),(980,7932928714644005372054),(987,4685981958661636603942),(992,138552692973661),(994,9003074085040837787852),(998,1085497268072259748),(999,9335065929424987127954),(1000,544979540276461609),(1001,1121499673590669445),(1006,51682885427238),(1008,117653515968533),(1011,508960089911697440),(1014,1139534415213011092),(1016,1121500773102297223),(1025,5030646720749089049756153724919879),(1032,4169459613797343174701),(1039,252559716987521837668862312452),(1046,4169432579004298559535),(1051,2150098844208105591415721020260358),(1058,32038674249289998237212676),(1068,572007736318550042),(1072,468430992672546863),(1077,1116972980930379896),(1081,4464621031974131597329),(1087,4169432579004164341805),(1096,47831507435527),(1111,508963938873499696),(1117,382836208453361669),(1125,441403896880578610),(1129,2150170654704944627616123445100548),(1136,463922444504809545),(1139,69825297276990),(1140,46733271195701),(1141,46733271162933),(1142,463922444504735766),(1143,14905446626656480772125),(1144,11601851275654245382527629048818083659219818561540),(1145,508963935249268753),(1146,51682885427219),(1147,572019281593229374),(1148,418881500093194260),(1149,4464621033075992297545),(1151,16913473632),(1152,2039904),(1153,16912752736),(1154,12819202210),(1156,17047691390),(1157,9371909852130196578344),(1158,311992929939422362203222278210),(1159,4464621033075656753200),(1160,1032312),(1161,1148519072331612310),(1163,15053034108739421585474),(1164,9408884439714182652111),(1168,30240126828564),(1169,262470492037476332793191841836),(1173,69825498669118),(1174,311992929939435873002104389698),(1175,9335052421375286984858),(1176,46733808074805),(1179,16711860310),(1181,1121531561642492073),(1182,32989040255012),(1183,436900846605959197),(1184,572010484829143110),(1185,508960090515644448),(1188,34088551882790),(1189,32039670540121858879045636),(1190,2150190453584585897409895756611588),(1196,91812912316438),(1200,3837251556495415623687),(1201,32039928803546090067722260),(1202,855785096082620477),(1204,609133602681357510002217107588),(1205,508960090515800137),(1207,436895898602479645),(1209,69822679752751),(1210,414377898519330836),(1211,508960090381426720),(1212,119861063303365),(1213,4169401049959085973512),(1214,508960089106333737),(1215,572010484829044791),(1216,30240126844950),(1217,508946893288841254),(1219,508960090515308561),(1220,262470492295739760873408970758),(1221,53329065590801),(1222,1139528367697477686),(1227,100061262823445),(1228,103366375415977),(1230,100062068129825),(1231,46732935602212),(1233,468418346611163177),(1234,50583239565348),(1235,32989040254996),(1236,4169432588350818664516),(1237,4058752127206357917734),(1239,7933059317931674083356),(1240,139646433239073),(1241,382843355278901268),(1242,4169432588350818648072),(1243,6198542904665011716116),(1244,53332018757661),(1245,46732801359908),(1247,436895897998401565),(1248,4685981958111478079561),(1251,53329065574417),(1252,1121500773102297238),(1254,69825297104947),(1257,16913473648),(1258,53332622934045),(1260,628947897750361596845895303334),(1261,30239321489415),(1263,3910993502292410744876),(1264,138544169787413),(1267,9371954865036054929461),(1268,819708464737198134),(1270,131948911960085),(1272,572013783632502857),(1273,8264789925497070559305),(1276,1044959372659425413),(1277,1139533859148005463),(1278,1148555359906676919),(1280,279807395686154159573650915372),(1282,9076770979996205498463),(1283,9076811516241478590614),(1284,508960090381090833),(1285,74357940935341041152909458),(1286,4021795574921199894572),(1288,46734076452885),(1289,1143983578611621938),(1293,53332622778385),(1296,123151745196053),(1297,9002984003701568995476),(1300,495453140528291910),(1301,4058752127208035762198),(1302,1022420481855627428),(1303,572024230469492830),(1304,136904701427878),(1305,100616656699542),(1307,9076811514592278274246),(1311,1144046262788087982),(1312,314470321470415540720478142508),(1313,3837386689776091471910),(1314,544758000333941088814342766726),(1320,4169432575156343152648),(1323,126455112474729),(1324,8855473099851636269140),(1326,4949452701895914736444149948751893),(1327,1022418282630906004),(1330,1085494518219325606),(1331,139099496120360),(1334,4021795574920730132524),(1335,4686017992406793510960),(1337,626471412470813050467133530206),(1338,468430988847120391),(1339,391853303446970388),(1340,139100905914530),(1343,131949516365865),(1344,1130537662727880868),(1345,1787965339640979460),(1346,123314603042287727034376258),(1347,22542136090629),(1348,92365486620705),(1349,56630687899667),(1351,33539064520742),(1353,50583642480660),(1355,4161200147),(1357,1117010917235556406),(1358,53332421550148),(1359,572010485097168925),(1360,572010485097603104),(1361,4058752127207096115207),(1363,50583239294995),(1365,468430990592106537),(1366,1117015317564457080),(1367,468430989786751023),(1369,1067415241476603984),(1370,572019282063188035),(1371,15100985398),(1372,1107989974220185750),(1373,50583239565331),(1374,62129588469840),(1375,40134926139414),(1377,4649056922774018572332),(1378,441397847553171511),(1379,92364681314325),(1380,1117010915222388856),(1381,69827176046639),(1382,69825296998447),(1384,33853833920188962826453008),(1387,1135025315879510148),(1388,30239858483222),(1390,468430992672219143),(1391,46731995906053),(1394,12685058076),(1395,139100503318676),(1399,139100503318692),(1400,12214730806),(1401,2150165702038093121384051967574020),(1402,96114288681857373186736174),(1403,1010193228122421062063626649629),(1404,8523702366),(1405,139654956302432),(1406,14647043593585756995604),(1408,1032304),(1409,9003002018100078477460),(1410,572024229395554336),(1412,40134926139412),(1413,468427692459982865),(1414,4169459613797410512944),(1415,227806962269875444903082770436),(1416,9003002018100078084165),(1417,571987392802971689),(1418,968378385771700374),(1422,74357129229057801099329671),(1425,29139809861637),(1426,69826370846779),(1429,9076798001594171441302),(1432,508967238012370989),(1436,122408425186410819356295234),(1437,119688342092277903713206338),(1439,1080987069898653895),(1440,4169401056556356993053),(1442,9076798001593969721415),(1444,959366236432547868),(1445,54432000286740),(1446,7859209291242790887558),(1452,69823657410009289765077124),(1453,7674638264415596716172),(1456,40134322077703),(1457,807168341448901064183173947460),(1459,1643855650264489988),(1460,17614360195764928077450771906454241284),(1462,7674566190327542120583),(1466,74357424381469331744276614),(1467,508963389319012425),(1468,572019281996005438),(1473,131952670613609),(1474,17114251318),(1475,4021795576570601553964),(1476,959367887847833733),(1480,136905171460193),(1481,4169401049959085973511),(1483,2150168177918503742550628840783876),(1485,7010609527006506008721),(1486,508963937397014545),(1488,52232909922324),(1489,53332421533776),(1490,4169459609948582707241),(1491,5704802357),(1492,67),(1495,9003002018649834406021),(1497,53332018438166),(1498,53332488618013),(1499,508963937866604583),(1500,29139205857302),(1501,53329870954518),(1502,279808000370424893023302664236),(1504,990910679573217428),(1506,544997683828957251),(1507,8302034753247350751377),(1508,238715522013962260),(1510,8120721449),(1513,1139534415213011140),(1515,9335065929974743187604),(1516,40134322061329),(1517,9076770979996205965462),(1518,279807698175863479713256800322),(1519,14227628085),(1522,9002984002601856114836),(1523,9076798002144061571207),(1524,999917878962151559),(1526,9076838537839242788999),(1527,1139543212446990500),(1532,12080816263),(1536,62128917299217),(1539,1135039063399170237),(1541,1108005919353659542),(1542,9076622340864584368191),(1543,9076798003793396162710),(1545,7932955736241568268438),(1547,138550747259012),(1548,828762948898160788),(1554,423386197419933718),(1556,1144046262788145329),(1558,8523251547150365376678),(1560,1040455223477985427),(1565,391858251249393671),(1567,1080990362527146057),(1570,69826371084375),(1571,129757941899301),(1572,572017629976780822),(1573,572019280922157135),(1574,382851053470777349),(1575,53332622811168),(1577,3837386691974174916615),(1579,9372026980360896495785),(1581,19948899517284195091136516),(1582,262460819745340580137078677510),(1583,4169459613798484222000),(1584,572017632325853246),(1585,1008926177124515936),(1587,1139538264241766564),(1589,14227513365),(1592,4686022496006420889679),(1593,53332555767880),(1594,74357498236005668642668679),(1597,1842018981268070406),(1598,1139534415213011077),(1599,8117526774614708363397),(1600,5963285945831363350983996258435077),(1601,47832917008437),(1602,130857387352233),(1606,463904850171043881),(1607,4464575966839121977352),(1608,62128917282833),(1609,46732801130504),(1610,463901001746030614),(1612,22541464928263),(1614,1099010816069132484),(1616,97926828689898649003040838),(1617,8523224525002107011222),(1619,3136252770842604445716),(1620,968378385838825638),(1621,4685936917166730846270),(1624,1472713363241877508),(1625,1112492474403037348),(1626,468414496642506788),(1627,126457663250599),(1629,15100870696),(1630,1328598175166021636),(1632,53328260268040),(1633,11275075624),(1634,4058752127208505663561),(1635,118209849516198),(1636,38085074311364760614322205),(1637,508960090381426717),(1639,262463237744594295481530769412),(1641,572024229798355023),(1643,8302025743299115614368),(1646,3837359658831538552840),(1647,131956831232041),(1648,549493036112338963),(1653,468400752277356551),(1658,2576145825548512384410922988961858),(1661,2088988),(1664,1135030815786934417),(1665,10804756496),(1666,328801810091524116),(1667,123151745458197),(1668,756651470199521301),(1669,1143983580289343509),(1670,981897982156013608),(1672,8191286718314249896081),(1673,4169459613796068098093),(1676,238718270792957957),(1677,1143983581094977621),(1678,572024230469156911),(1679,2988696837048477204484),(1682,4169432591649823129647),(1683,16644841592),(1686,1843312),(1687,1008905832266203190),(1688,4685981960860726591535),(1694,572024227046481959),(1695,18777455063624665444250617059949461508),(1698,9150125554644139343904),(1701,1035883995092918293),(1702,572019281995980887),(1703,16912416864),(1705,139104864895072),(1706,463918595274367017),(1707,17046528094),(1708,596757225156310956348273868950),(1709,3910984495092619059228),(1710,3910993503941141241884),(1712,495453140528324615),(1714,455617247499249269109257125975),(1715,4990064567963310287404147288637574),(1717,131956831363177),(1718,2150098844208105591414070947512326),(1719,382846104058011670),(1722,1315075283132653589),(1726,1080963974248079414),(1729,136347495702561),(1731,10773281375254831497220),(1735,5963285945831363328468749115490313),(1736,1116958681037275156),(1738,126450683093025),(1740,436891499951816733),(1742,131948912320545),(1743,1842008535035191302),(1744,1107986675685154966),(1746,139100904914972),(1748,1139534964834541732),(1753,508960089374457885)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613888 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf3c40484950151 0xefc1e7406d80da 0xdc35186ab05ae 0x1b42c286a303e2) (w 0x1a6c092890880db 0x7c04a806d0153 0x36cc4b1406d8afe 0x1a8c442409589d6)) (q (w 0x135426d80a2819b 0x12f405b834a82ef 0x14820d8c465175e 0x22140908457072a) (w 0x52c44b84c90d46 0x23fc03680d70d46 0x8ec40b41f18d46 0x18ac31e8419076e))) (q (q (w 0x221422084950296 0x240449b89d30d46 0x1ef20f8c6a303e2 0x1dc68142098d46) (w 0x8ee19f81470242 0x46a0f8c1f10411 0xff408442b98196 0x7a43148a3113b2)) (q (w 0x341de81ed0506 0x5403682850d46 0x7c4238857f1ace 0x7c152863d0a56) (w 0x7c2c280a8801b 0x2564006401583e2 0x3ec036826b0376 0x11c40d785dd003e)))) (q (q (q (w 0x1a8c47f8b9103e2 0x3400a8816801b 0x274a006c6a311fe 0xda006c00d0d46) (w 0x1d6c234401585b2 0x7e32e84d50c62 0x1b622385030255 0x17b2054c225102d)) (q (w 0x17141ff41099596 0x7b65bb87a68257 0x205a0f8c6a3102d 0xb4e40c82838d2e) (w 0x20b216bc7110911 0x36c08e42d995b2 0x5143d0434b80e2 0x16f456685ec8727))) (q (q (w 0x2bcc5418b60872f 0x32821d9cafd01aa 0xecc3ff80b906d2 0x36cc2908b3b0e4a) (w 0x113440788010296 0x201420c85dd1706 0x13ac27081f1102a 0x19cc485844109ca)) (q (w 0x2fc52b43b385a6 0xef60028714876f 0x26da1dfca891285 0x13ac1d6894b18f6) (w 0xd6403483bf09ca 0x10641cc839d06aa 0xf3e1698801101e 0xf6640986a7102d))))) (q (q (q (q (w 0xf3e1b48805079e 0x1a321ffc6311605 0x272401b444389ce 0x9ee13d8036888b) (w 0x2a02223c7d3006d 0x18d418b44498c12 0x4262de8108862f 0x223a22ec26d07b9)) (q (w 0xea2235c8cd005e 0x120e238847f8d52 0xd5c10082490185 0x178435c8073136a) (w 0x624218857d1126 0x30941b483eb0b66 0x11e423e83af0576 0x14398846b005e))) (q (q (w 0x13a434288f501fe 0x1a5c44c848301f6 0xef207fc005005e 0x3fe19a80ff0566) (w 0xace1b7856f08e9 0xda19ac20314dd 0xa7c01b429b8536 0xb361668036853f)) (q (w 0xda183c307006d 0xa6401b42a18542 0xd5e31b80368533 0xda074c0e9006d) (w 0xa5401b40eb81d6 0xebe3198036852b 0xda1dec639006d 0x5ec01b42d585aa)))) (q (q (q (w 0xb2e165803682f7 0xda13bc277006d 0x9e401b42918522 0x5f60be803684f3) (w 0xda0c0c181006d 0xa140c34185830a 0xa8e1518036830f 0xda218ca2d006d)) (q (w 0x2a6c01b447594be 0x11f655c803688f3 0xda24ccb15006d 0x2bbc01b44a195ce) (w 0x12f65728036894f 0xda271cb49006d 0x26bc01b44ed8fe2 0x1416522803689df))) (q (q (w 0xda291cc19006d 0x31fc01b452d969a 0x156665980368a5f 0xda2b2cd2f006d) (w 0xa1404f457f9332 0xee61dc8036813f 0x1f3a225c44b006d 0x176c01b4585850a)) (q (w 0xe161c280368b37 0xda106c20d006d 0xa145fc430d861a 0x55e0ab80368b4f) (w 0xda2d7cb89006d 0xafc01b40c18182 0x8be1178036857f 0xda2e1c7a9006d)))))) (q (q (q (q (q (w 0x3c01b45db8ef6 0x60e0c18036801f 0xda1b1c363006d 0xa1416842b18562) (w 0x10e0218036850b 0x26ca01bc28f006d 0x2232013c027004a 0x1002147c895001a)) (q (w 0x3dc64c42d18aee 0x17ce35481ae8803 0x182c0c488030a6d 0x5b42cf85ed073a) (w 0x107420181cb06a6 0x1e452882d110e6 0x15d42ee864f0496 0x1dc17640798376))) (q (q (w 0xabc5898cce8497 0x36c68c42d184d6 0x252418882d08beb 0x2272168c17102de) (w 0x662147c28f044a 0x191459542138426 0x2d45f389688c13 0x19142208c7d17ae)) (q (w 0x13f624981eb09fa 0x44c35c8c4f0e75 0xf4c453460b81b6 0x1e4a1e9c897116a) (w 0x202c20e82cf0d8a 0x18362ba89830bda 0x21e430686a71161 0x1aa43ef883f14f2)))) (q (q (q (w 0x15d4696460d87a6 0x17b46258b868c1f 0x18343988c450bd2 0x183424188b51a5a) (w 0x1abc62b85688c3f 0x22d4425861f0cda 0x120e339860d0906 0xada2b4c60f1109)) (q (w 0xb3c519845b027a 0x4f627f810d0c9a 0x4f440b82710395 0x6bc45a884b0ad2) (w 0x10e435a413d889a 0xd7437b806708aa 0x168c3b5876d0e52 0x17a42f68171078e))) (q (q (w 0xd3c2bb81cb038e 0x202c086849909ba 0x1aa442d889b107e 0x2f6443c4067846a) (w 0x96419f814701be 0xb3c36285a10f26 0x29e4326810d0932 0x1aa43ef889b107e)) (q (w 0x120c09e823500ce 0xc4c10f82230456 0x19e187821b03be 0x252209ec14d1411) (w 0x17b40a6c2270456 0x14ba0e3c577048a 0x1a74451422786ca 0x2862bd80a08457))))) (q (q (q (q (w 0x5c430085b90011 0x26146828902de 0x18a138c2451a49 0x1dd4059406380c2) (w 0x13a407d87dd12fe 0x29a1aec0db0167 0x66410982550122 0xb2415e40a782a6)) (q (w 0x41c24c4213841a 0xdd4514847684ab 0xaea1bac4e70b6e 0x205215dc4e90b6a) (w 0x8d438a41f183e2 0xedc18b8d0c88ef 0x2d44b4431794ae 0x57427b8baf08d2))) (q (q (w 0x192431a82eb0a36 0x295c5c183b7062e 0x2d624984410f86 0x3b20aec407178d) (w 0x184423281b106a6 0x205a076c4410c0e 0x3b430a8be7003e 0x335c203842b0146)) (q (w 0x1f0c08d871d028e 0xbac40284930882 0x1e1200fc4ff018e 0xd4c5ce839902ba) (w 0x281c1b4860708ca 0x13fc00f80f10912 0x204c40284930882 0x2f0435780b505d6)))) (q (q (q (w 0x7e249844105d6 0x2e743c28155084d 0x205c5e984d906a6 0x2d43578813003e) (w 0x202200fc493100a 0x1b0200fc01f08ee 0xecc4a140b58092 0x202c3d0814b100a)) (q (w 0x1c6a00fc3d9003e 0x7c2076c0d70296 0xefc405401f803e 0x1a9c40288131976) (w 0x5944d44155902e 0xf043e2415d9026 0x106447d8bdd0b3e 0x1394275881302ca))) (q (q (w 0x55440082d30d4e 0x18bc00f8815100a 0x6c620c88fa82cb 0x3429585b302c9) (w 0x8bc0ae4165902e 0x132422b80e502d2 0x18bc29983530f42 0x594295855b06d2)) (q (w 0x344028649102e 0x1ffa0aec01f100e 0x7d433d81cf0556 0x197403681b104d2) (w 0x169468688130176 0x5742cf85ad0b56 0x15741c0818905a6 0x205c31781650ab6))))))) (q (q (q (q (q (q (w 0x192429581550f86 0x330c0068815100a 0x188c1e780b880db 0x2ee00f8807074e) (w 0x202c05d85550465 0x159c00684e1003e 0x1b40aa810d1976 0x1aa41c9880a80db)) (q (w 0x7c4038801101e 0x1b640b806d0ffe 0x26d205dc43919c1 0xd5438c84570232) (w 0x13942758bdd098e 0x7c40388010832 0x57640685b50ad6 0x17b42f381fd0de9))) (q (q (w 0xbd427884130eb2 0x15ac2388801101e 0x2b1c5d041658b6a 0x73e00f880702aa) (w 0x20340aa815d02ca 0x7f418e415d80da 0xe8420588af0bce 0x16d42b5815502ba)) (q (w 0xa220aec06d101a 0xb74171832b1a12 0x201c3998b250ffe 0x59640685b5003e) (w 0x7c60848bb70b39 0x20342da856b0832 0x7c62da81f083fb 0xf9420981cf05e9)))) (q (q (q (w 0x11c4400880f03e2 0x5740fe880d0ad6 0x1b60aa806d02ca 0x5561aa84110731) (w 0x1b640b806d14cd 0x576565821d0b39 0x5961f28811115d 0x1b6169806d1009)) (q (w 0x202400f80a9100d 0x614150406d80da 0x10dc1aa83f28153 0x115c0e7c02d02e6) (w 0x7f606f89a508a6 0x65618981951291 0x10e402480e71961 0x55422b89b516c6))) (q (q (w 0x55620c8355099e 0x25bc22b8501039d 0x3944ba855303fe 0x12fc400880f0f42) (w 0x201465d880b00da 0xa0c40c801f100e 0x51419587fe80db 0x8d44048801101e)) (q (w 0x201c65d880b00da 0x121a00fc7a1003e 0x1b62da85fb02be 0x13d20afc5b502d5) (w 0x15ec4b0416b8832 0x1a0c25584f0839f 0x1a8429e421d8cfe 0xa0e2d98404845f))))) (q (q (q (q (w 0x252201dc03b0181 0x7a155c3131a7a 0x15fc00f42d3990a 0x244a68c5285c7) (w 0x1804136826f02e2 0x262b98289051a 0xe7c1cc80230169 0x3cc07b86b48047)) (q (w 0x324c0238328816b 0x1b7c37480b51302 0x27a441d40479b0e 0x226411288a885d7) (w 0x11e1358046862f 0x75a194c04d0da5 0x46c6cc80711506 0x5f400f41d78242))) (q (q (w 0x111408182f682fb 0xc03e410389da 0x77400f407d8202 0x956106825483bb) (w 0x21d21c9c27b053d 0x24ec00f43a798e6 0xede2bb80048767 0x7a1dfc69b116d)) (q (w 0x76400f43cf8b12 0xf6616e8b2483b3 0xf96283850318c5 0x7321f9c0671a39) (w 0x15d445f44279b1e 0xbc18b442b8ad6 0x20f4017898c888b 0x31456e811c88cb)))) (q (q (q (w 0x10e41aa873b0f4e 0x114c22b8ba116ee 0x148221cc5751696 0x11de1758419133a) (w 0x3032224c4490ce1 0xb5400f44838c9a 0xbdc353876485ab 0x126611a8730890f)) (q (w 0xc0a235c23508d5 0xef41b142818502 0xd8e27187ac8607 0xa3a255c50717d1) (w 0x13fc1f2428f83f2 0xade30b82b687cb 0xafa0d0c2350341 0x36842d042bf84ee))) (q (q (w 0x9c62b68270899f 0x57201fc03f0619 0xcec0c1415d8442 0xde1d780368307) (w 0x30a013c0dd004d 0x96400f40c3868e 0x886128801e81bb 0x7a128c261003d)) (q (w 0x161c00f425984c6 0x98e2c0801e84c3 0x7a186c583003d 0xb3c00f42db85b6) (w 0x94e129801e859f 0x7a040c081003d 0x5ec00f407f80fe 0xb2e165801e82f7)))))) (q (q (q (q (q (w 0x7a0d1c1a3003d 0x69c00f41a5834a 0x6b60d6801e834f 0x7a0d5c1ab003d) (w 0x5fc00f417982f2 0x7460e8801e82ff 0x7a0d4c1a9003d 0x75400f4015802a)) (q (w 0x74e0e9801e83ab 0x6e200fc1db003d 0x6ec0c341b98376 0x76e0dd858a830f) (w 0xae2042c1bb0109 0x177420141bb81e6 0xcee106847c8573 0xd1e1ab817d0a71))) (q (q (w 0x15821d7c259003d 0x218433f44038356 0x9841a3447d8b82 0x100e325840289b3) (w 0x171c196834d0ab5 0xcb63b3835105ee 0xd360d582cf0579 0xcb617b830d0659)) (q (w 0x7e21a8c6350a75 0x178207fc47101fe 0x1ae410c44dd90b2 0x35409a812f0192) (w 0xb5400740c99752 0xdbc1a5881e81ab 0x94145412f809e 0x75209ac0db023a)))) (q (q (q (w 0xb3c12c8ca302f2 0x74435d84868433 0xb3c1d740338066 0xbbc09c8aa683a3) (w 0x26c05a86b50236 0xa861de82a08697 0x85e3de80d7042d 0xebe3c18aa70d7d)) (q (w 0x148428f84eb0abd 0x139e084892289c7 0x13b6451802f11ad 0xb3c1c480610f15) (w 0x992193c403064e 0x94c5ad44f58e56 0x83c01c818689ef 0x32201cc53b07be))) (q (q (w 0xc404240c9826e 0x27c017828e8063 0x1884256408588e2 0x3c415e82c3061e) (w 0x4de32581ab067a 0x7520c3c02f10e9 0x134c051420f82fe 0x6a408782bc851f)) (q (w 0xc6e063831a867b 0x126024804d0239 0x98c295817f13f1 0x122402e814282ff) (w 0x12b6209831c87bf 0xa7e13d817d053d 0xaf41618207003d 0x81e0be8522803f))))) (q (q (q (q (w 0xae016802b1241 0xb0e0d582630719 0xdda00fc01f03b1 0x68c15f437789d2) (w 0x8ca15fc3070332 0x316a119c38b0c12 0xe841bd430786b2 0x2534359872f0a9e)) (q (w 0x115c55386b70bfe 0xbec4ba817112de 0x15c4072855305fa 0xe364df87bc86f7) (w 0x134e18681a70b95 0x14da28dc1911355 0x212a291c26102fa 0xa3a297c8c11aaa))) (q (q (w 0xa3e296846917ca 0x7400c8013090d 0x10ec2fa8b968027 0x2b5a00cc8e10c06) (w 0x16a43e6401d8b5e 0x5e429a443b82f2 0x211a29bc62f0b5a 0x153e41f883908ee)) (q (w 0x188c1fe80630465 0xcbc24589fd0912 0x170a031c6470a12 0x6a616581a9021e) (w 0x8e069844f0045 0xe7a069c1fb10fd 0x1154012843702d6 0x39c015892108ae)))) (q (q (q (w 0x5f40e940259752 0x361c1a586de81cf 0x8ce0a287aa82d7 0x232a197c1450f79) (w 0x1874031434b894a 0x153c167845b021a 0x22d2031c64f093e 0x1a5c44243fd8d2e)) (q (w 0x4440a28cfa894b 0x18c6b58ba907fa 0x8ce43e823280c7 0x18a2aac02b08ad) (w 0x2ea40b540638d3a 0x5ae4cf88eb04d6 0x18a2adc79d08ad 0x13e44da40638d3e))) (q (q (w 0x1f0466544f98056 0x1a5c44985618f5a 0x1a7403188751116 0x1a5c0d740638d3e) (w 0x1eba031c0630ad3 0xa7408d456b828a 0x5c243429d9752 0x212a008c01b0022)) (q (w 0x2ea445a88cd065e 0x6e0a58db2802f 0xc8416781ab1951 0x34fa197c063170a) (w 0x15b65d484f90832 0x44434b89e102d5 0xcbe197857509f2 0xcbc2b9c69711ad)))))))) (q (q (q (q (q (q (q (w 0x1a742b483fd094a 0x942ad86a0865f 0x22142fb816b005a 0x278449088d7119a) (w 0xcbe34f832e804b 0x56c1ea859b0531 0x5f41ab85350a72 0x129616a852b04c6)) (q (w 0x18e34e8063065e 0x18c197c697112d 0x244129823e80c7 0x69e2e781a70662) (w 0x73a11fc4ad0bd1 0x311c22b41cf8326 0xdcc5c942538516 0x12b65de874a8663))) (q (q (w 0xff434b821700c5 0x8dc0dc42178d3e 0x8de0698ac28373 0x268c149840b1311) (w 0x10861f384208ab7 0x28342d18b671539 0x317c2f4840d040a 0xcac00b4205921e)) (q (w 0x56a206c2170d2e 0x1a7c206415b8862 0x221403d8c8e881b 0x9e428645699182) (w 0x15fe4df87b88a1b 0x2ecc3d745819102 0xedc44d82a301e2 0xedc2068217107a)))) (q (q (q (w 0x215c44d856b00c6 0x103403183b7113e 0x228a031c40d0be6 0x18e2068063046a) (w 0x43c08383630151 0xcba054c35704ee 0x1b7c123406380c6 0x43e24d80b5022a)) (q (w 0x6e210bc6a9112d 0x1a7403141b980b6 0x1fc04082f68547 0x20626a801280ff) (w 0xcbe65b805f0921 0x175a206c105090d 0x4406e8221064a 0x32dc02b80e68937))) (q (q (w 0x14c073456b8716 0xcbe2b58491065e 0x94462f842f0505 0x16402980e70482) (w 0x19141c1849100be 0xb546b582a30882 0x1e640a983d080a7 0xe2c1ce805700ee)) (q (w 0x22d420c836900ba 0x3c41ed40579ad6 0x110445a80570922 0x191424d86970546) (w 0x1a5c46b8697110a 0x250c496897680af 0x23343de814b1b66 0x2ea43398471116a))))) (q (q (q (q (w 0x235c02b869707c2 0x1a7c34b88850d2e 0xef4074829e80af 0x167c01a80aa80b3) (w 0x16cc11c85e703a6 0x176c23a81990d22 0xbdc075817b0532 0x15ac1978491020a)) (q (w 0x1104322864f0936 0xb5415183bd1ad6 0x26a201ac011064a 0xef41b4852d1622) (w 0x142c0cc405f8022 0x3ac0bd85050bb6 0x17c248810505ee 0x106401a805309be))) (q (q (w 0x1a7c6b584410c8a 0x15c15182d50d2e 0x1fc0c140538022 0x3ac0bd87930532) (w 0xd417b8407083a 0x1104322849b065e 0x4415182d50d3e 0x137c11382f6806b)) (q (w 0x14c02c80350966 0x1a5c34f84410c8a 0x235c151805705aa 0xd634b88850d2e) (w 0x2a5c4a481ef0ad9 0xc3c0c482f080a7 0x1244078846f1302 0x110432285cd0702)))) (q (q (q (w 0x1da44d340578546 0x16cc2f6821f046e 0xc9432286730d22 0x87c45740598d2e) (w 0x269c261890d1992 0x52c06b89771286 0x198405183c10f7a 0x221420c805300b2)) (q (w 0x44434b867308e2 0x235c01a853f00ae 0x22d434b8ba9170a 0x1a5c2fb40578d2e) (w 0x5fc1b8405780ae 0xd424980110546 0x121a02bc2a300ae 0x1244393838704fe))) (q (q (w 0x5fc0d58645020e 0x17e03281d280b3 0x162055c3fb0a41 0x15c01a84410642) (w 0x144448640578546 0x128c25f84cb1606 0xac40a589430a42 0x19cc23888cd0f7a)) (q (w 0x10645d482a3077a 0xd45f6869700ae 0x16632282a30882 0x54c0d38199067d) (w 0x4419282d504a2 0x1a5c02c888481cf 0x52420e865280b3 0x21e43d8879300ee)))))) (q (q (q (q (q (w 0xa8c220864500b2 0x235c01a805701ce 0x66c14740598d2e 0x191424987410c2a) (w 0x39e00883bd0882 0xcb4083c1ad18e9 0x25e4330830504f6 0x5f429589190a72)) (q (w 0x39c02c856702fe 0x19cc01a8057077a 0x1a7415184410c8a 0x15e2b186ce806b) (w 0x221420c8557082d 0x29fc22086450d2e 0xff42b980350546 0x39e4f68b0880b3))) (q (q (w 0x1b4a02cc69d00b1 0xc6c08e417b84ce 0xd4149807b06a6 0x18541b481eb01e2) (w 0xd6151864500b2 0x22120c1c01109f9 0xa8c02c8183006a 0x25e412b40358a12)) (q (w 0x60e59c894280b3 0x1eca0cccd1b1131 0x106438c84c919ea 0x2cc42658a0c834f) (w 0x69c52c87ad0362 0x250c290819909d6 0x6644bb41a78832 0x5cc2f241eb91b2)))) (q (q (q (w 0x1b9c01380d3018a 0x138c090871b1676 0x2f1420c80df0fce 0x2342f242279286) (w 0x9c59d86e3018a 0x10241ca80e2811b 0xb3c18440e38a3e 0x2cec541854f0c9a)) (q (w 0x143c327849f09c2 0x3c401a8887109e 0x261c364851e8473 0x48401380450472) (w 0x37c16287e71542 0x21d442788871102 0x28a013c111006a 0x12243248381181e))) (q (q (w 0x250c27084a3034e 0x3c401a8bc512ee 0x1c6a051cc6b0236 0x1ee438c893f011a) (w 0x7ac051889310ca 0x4440138c6b0242 0xd4238864f093e 0xc7c19e40a38a1e)) (q (w 0xb3c0d586788473 0x69c477854f0b7a 0x13943d6871b053a 0x250c1138b3b1672) (w 0x28c1e08471178a 0x3c4287864f093e 0x7ac0888c6b0236 0x132458740a3806a))))) (q (q (q (q (w 0x224c43287b9028a 0x1c403481110146 0x11c4635811b0242 0x356c4d34027804e) (w 0x11c04c40a39242 0x1c6c1b4808d0756 0x2e9c23884e10912 0x1c416280f10e32)) (q (w 0x38a046c0df0242 0x1482046c08d1aae 0x23440cc87a70812 0x1c40348719011a) (w 0x193c635849f0242 0x225a046c50f006a 0x9c04680e38d4e 0x9e01385dd069e))) (q (q (w 0x236189814d0d05 0x1d3c47441a78146 0xc5406984b883d7 0x37c2af871f1246) (w 0x7ac26384c1174e 0xd640b54227872e 0x145c1778117073e 0x267c475826b01be)) (q (w 0x2aec1838456822f 0x1a140d3416b974e 0x5e40ee41a78a26 0xc442da805282f3) (w 0x6ac5ba42418e66 0x193408682bd0c46 0xb3c18f845b0472 0x193c0a5849f0f4a)))) (q (q (q (w 0x5aa11cc0270a1e 0x1ed408b809b03fe 0x31ac47589bb0f56 0x9c11c826b0296) (w 0x752013c0270e16 0x9640e882150066 0x5e2019c52b059e 0x68c6b584cf04b2)) (q (w 0x194167801f0356 0x159c08d812101e2 0x6ac663401f81be 0x2bc204dc2cf1ad6) (w 0x86208bc8390aea 0x26c21181ab021a 0x45c326801f0296 0x7e00880270ace))) (q (q (w 0x17dc1a9816d18cd 0x132407284571242 0x159c6b5837d0a56 0x94c2d2861a8137) (w 0x159c21184c901ca 0x11c3e08554822f 0x31ac4dd816d01c2 0x2ea404d81170a7e)) (q (w 0x7e013801f04d6 0x21d42ba80e31125 0x115200fc027003e 0x252c1d684510046) (w 0xe7c1e0836d00e6 0xd4c1b38a9d0732 0x8e29a85330082 0xb9427284c1095d))))))) (q (q (q (q (q (q (w 0x28344a58659164a 0xe7c1aa8359063a 0x149c5bb854d0386 0x6c4598859f0046) (w 0xcc42da8271174a 0x79a011c419179a 0xcc40f6402787b2 0x342c46c88c31696)) (q (w 0x8a020c8870332 0x27843d340238c5e 0xcc401187c10a02 0xbec1aa84e68047) (w 0x115c28085fb086e 0x13245e4896f0aa6 0x106401187b31a96 0x10432781db179a))) (q (q (w 0xd5423e89228047 0x2d2c2fd843705f6 0x25bc280855308ae 0x22f426480e51792) (w 0x1045e680230f72 0x17fc0c9854c8047 0x21ec4b7837b0b6a 0x8c3d583a71102)) (q (w 0x11c404c8041179a 0x6c2011c035003e 0x120c4e6404194e6 0x6645da407384d2) (w 0xbec273409b8f7e 0x154c2fd843702aa 0x3945e4896f0a02 0x79a072c4190992)))) (q (q (q (w 0xe5c0f5828902de 0x1b4c270826f0bca 0xda402483590912 0x35bc4be85d3021a) (w 0x143c327849f01be 0x26c29f80e50f4a 0x11c404c80230832 0x15fc01a801f179a)) (q (w 0x52c25b409b803e 0x18bc29d859f18e2 0xd4c0b681710a56 0x25d444285fb086e) (w 0x2844440896f08ae 0x26c44387ab074e 0x26400f80350046 0x5bc17f402388e2))) (q (q (w 0xdb42fc84728137 0xa2a072ccd30b7e 0x2c0204dc2890136 0x1a9c1c641178bba) (w 0x8c19c801f0046 0x17bc1f58a0c8047 0x6fc0de897b174a 0x248405180d3151e)) (q (w 0x55620c81c7134e 0x32340f7894b09e5 0x69c32c8311160a 0x130445d826b0146) (w 0x5ae06f8b13098e 0x115c5d0835502a9 0x55606f84190a32 0x66426487b502d5))))) (q (q (q (q (w 0x7c0118bcd006a 0x5560aa87b882d7 0x5540bcc6a70f79 0x1a9c4664199828a) (w 0x5ac0cc83f7034f 0x8cc00f8023179a 0x8e00f8bcd0046 0x5ae2de82451749)) (q (w 0x6661448d5d0515 0x20a0decb310959 0x98c29a40838c3a 0x4409583ba8387) (w 0x53c5ec412b897e 0x7463e088fe838f 0x7420f6c2db0765 0x3642095c6a30256))) (q (q (w 0x22cc3dd814b01ae 0x75c44141d18256 0x35c0a588691192 0x8ce016835e8433) (w 0xb1a10cc2191165 0x9f40d181f514f2 0x43422d82bd0c3a 0x68e00882cf063e)) (q (w 0x1eec0d182191091 0x244409581d1097e 0x2fb40bf848683a3 0x2fb210cc4410c92) (w 0x36c14542398c92 0x236a129c35f0466 0x349c095c12b03a2 0x121c614820e83a3)))) (q (q (q (w 0x85435d855d0702 0x193429581ab0806 0x1ae1ac806a841f 0x277a107c263041d) (w 0x1ab40e84215831a 0x2441e8412b8256 0xa0433481f503a3 0x5fc29b8487120a)) (q (w 0x4412882630a56 0x8a45db822c84cf 0x4ac6a242298626 0x22cc3dd88d50296) (w 0x9c635388da845b 0x2b440e5422d845a 0xa0e027839c84ff 0x304a116cd270459))) (q (q (w 0x17405c86230372 0x6e600881f480bb 0x29e20fac0111209 0x445cd428f8022) (w 0xb160088b58853f 0x120216dc0111ab1 0x4410642e58022 0x29e00880a6841b)) (q (w 0xcea109c0110425 0x4419342ef8022 0x956008825485e3 0x792008c011057d) (w 0x11045ed8c0b02ee 0x17602e814282ef 0x8b20f2c7330179 0x158443a42bf8d46)))))) (q (q (q (q (q (w 0x4ac2ab897685ef 0x4ae15f88d7110a 0x283215fcccb0f59 0x5740e5430789ca) (w 0x8545bc4309831a 0x64e0c98550842b 0x4a18dc63f03d9 0x4ac480432189ae)) (q (w 0x704168412b845a 0x8b4355812a8383 0x7a42e882f08257 0x192c0d589d90aba) (w 0x22ca0f4c52b04c6 0x27c35488bf1382 0x236c441812b114a 0x244204fc8dd11aa))) (q (q (w 0x70a04fc09f0ce6 0x15720e1c52b0c6a 0x8b629581ab04c6 0xb6a04fc271013d) (w 0xda416142db8356 0x14d406e85b085e3 0x1a8c04f432583ba 0x3423d88d6864f)) (q (w 0x237c09588a7013e 0x27c19388ff064e 0x34c2095c09f0d36 0x1dda193ca0d048a) (w 0x3e407a85df0d72 0x279c44c40f99b66 0x27c355812a865b 0x1940828266813f)))) (q (q (q (w 0x86411c8d030efe 0xd4c2e28b0b136a 0xdf4131852b0a72 0x18d422087b90f66) (w 0x1ec43de809f0257 0xa24327849d01ae 0x27c49e816d04d6 0x26d408c897684cf)) (q (w 0x12fc09588d70bee 0x1104511846906a6 0x35c3d88635018e 0x5b413387e1013e) (w 0x99e1358289127a 0x22d2197c3131089 0x11a446b88df0b32 0x88c40f8c3b0866))) (q (q (w 0x3ec641849d055e 0x18d41338471010a 0x24f40148ba90c9e 0x9ac14480cb018e) (w 0xa0c1574267813e 0x1be454180c50d72 0x90420c80530626 0xcba141cba904d6)) (q (w 0xcbe02984f90482 0x54c0a180910371 0x8643ca81050502 0xd4c2e281f51616) (w 0x98c29585390a6e 0x44419788bd1146 0x75a198c16d0c6a 0x23143dc81d78296))))) (q (q (q (q (w 0xa2c0ff83310aea 0xcc604f8ba904d6 0x36c20c80d30505 0x15d408882838196) (w 0xcc604f833113da 0xa0c069832f0515 0x23342fb88d70832 0xcbe04f826b0662)) (q (w 0x8dc2cf821f0bdd 0x14c131852b0a6a 0x230c46880a50832 0x29604f834511b2) (w 0x99210fc35d01f9 0x2a0c06282af009e 0x44437c87250d72 0x87c197404f9752))) (q (q (w 0x2962268635014a 0x22d427b85370371 0x1244093803d167e 0x1e4c082846102a6) (w 0x17145ce821905ca 0x14d429c83d506a6 0x226c0b684410c92 0x15d413580fd0516)) (q (w 0x14ac0bf82631162 0x288404f86351156 0x2ea40eb40a5814a 0x60e6cc8182824f) (w 0x8a6135814d0451 0x2ca052c0a504cd 0xa2444488990052 0x2ce13588eb127a)))) (q (q (q (w 0xa0c0a282290331 0x22242ba841900a6 0x9ac10f88a3113e 0x87e04f801f1752) (w 0x2cc10f832d1151 0x2ce052809f003e 0x104c27084370185 0xac03582e508aa)) (q (w 0x226c0ff80470042 0x15d432d88eb1376 0x22dc37b88ab115a 0x9ac05988b11116) (w 0x193c052849f1752 0x2cc45b44021813e 0x2ea420c82410b6a 0x24f4014856f052e))) (q (q (w 0x27c13582890196 0x48c54186d8808f 0xc4417484e508de 0xa45d486590d0a) (w 0xa2406580d7127a 0x11c3dc40a584d6 0x15bc088828901ae 0x79a023c09f04d6)) (q (w 0x16d406980bd0496 0x15bc14b84190482 0x75a059c09f04d6 0x2cea061cba901ae) (w 0x1ee2091ca8319ba 0x44406180470166 0x284a023c09f0ade 0x2abc62f40b384d6))))))))) (q (q (q (q (q (q (q (q (w 0x53604f856f029a 0x2a5c35f88ef0f7d 0x2cc0698ac303de 0x236420c84f9029a) (w 0x15bc0888ba9008e 0x80c2a04047813e 0xa2401480cb16d2 0x2ea404f826b127a)) (q (w 0x2f4126823e8167 0x1af438080a30496 0x1ccc135856f052e 0x1be40db809f0b6a) (w 0x2a8c13582971752 0x27c2da87330ade 0x6de0fd8d12829b 0xa5c39980b3029a))) (q (q (w 0x22c445b88ad0b6a 0x842b7826b008e 0x1240804021813e 0x314274811d073a) (w 0x2f14144826f139a 0x11e368809f0832 0x53c0ebc24d0685 0x32c0628cdd136a)) (q (w 0x24ac47b8737008e 0xfc435e89df0e02 0x27c5e286f90dfa 0x23041678136808f) (w 0x27c04284e91096 0x18145d1843e826f 0x80e0b986df0a52 0xa1c14480290196)))) (q (q (q (w 0x11c32c826d11d2 0x13ac33e421f8832 0x4dc10f42378b76 0x1a453689b4843f) (w 0x139427585fd07ba 0x16f41cb81090362 0x106404f8bc5043e 0x1ecc16987a4843f)) (q (w 0x22740f4883c847f 0x8fe06b823e8483 0x2cc42d98459051a 0x60a10fc419043e) (w 0x2f1437e81e70296 0xdfc39686de8307 0x2ac038831902e6 0x10645e2812112ee))) (q (q (w 0x1c401689b484cf 0x53c0eb8b628507 0x1b8c133872d0e0a 0x5cc00386df0dce) (w 0x90400f844d0406 0xa0c2dd85bd0832 0xe72003c09f0516 0x1a00fc0690092)) (q (w 0xb7417d82df1256 0x34c09b81830cb2 0x16f404f8419043e 0x1b7c3968b62800f) (w 0xa0c50681730796 0x139427585fd0516 0x4dc0c183970212 0x6c420c80d3178a))))) (q (q (q (q (w 0x87c003809f07b2 0x1262d9823f000f 0x2ce439683cb16c5 0xe5c387871309d6) (w 0x2f1409b818305fe 0xf6404f841901a6 0x1c06b80490362 0x228a003c09f043e)) (q (w 0x211c1678137041e 0x1e0108007117a 0x1260f482cf041d 0x1a069cd6b1afa) (w 0x27c01080d30222 0x286c2708652800f 0x213402488c281a7 0xe72003c0070042))) (q (q (w 0x4de1b9810980d2 0x2cc40f8845d008d 0x15bc20c81370b6a 0xf640c14047813e) (w 0x16d40f88b31008e 0x11e04f856f0832 0x4de0d184bf0601 0x29042a5875d0c25)) (q (w 0xbec17e839111de 0x2a7c07681210e6e 0x10243dc80d70296 0x235c45181370822) (w 0x11c42382cf0ef2 0x27c2b786430222 0x25dc25f81a2808f 0x237c3df88d90296)))) (q (q (q (w 0x3b422288a881db 0x11c426809f11be 0x20fa003c021000e 0x22ac00380210092) (w 0x58415b4047800e 0x90c15e84e10312 0x16d418f845b021a 0x27c2ba83a901db)) (q (w 0x11c45a82cf1162 0x84003883f116e 0x2afc0918942800f 0x8603d8bcd0af6) (w 0x19ec0658b310315 0xabc156811d0622 0xafc220849101e2 0x1ec270851302aa))) (q (q (w 0x9ac4be83690832 0x13e40108bcd0142 0x11e04f857b0222 0x28c06383ff18d5) (w 0x11c4b58685097e 0x26d41a987b30c92 0x2f34050816b00f6 0x1ebc04f857b0222)) (q (w 0x4445e680a101fe 0x2843de809f0af6 0x1c2bd8111179a 0x10a44a14047813e) (w 0x11044ce84190af6 0x27c23b84650c92 0x1c02388411096 0x139427584d0808f)))))) (q (q (q (q (q (w 0x25dc66e80df01ae 0x2f342bd8b091286 0x2e2051c07b013e 0xa3a05cc10d05ae) (w 0x66207fc33703a2 0xdfc49587350b2e 0x3fc02085bb09a2 0x2c0c00f85a70062)) (q (w 0x2f34226863114ba 0x51c0b5835312fa 0x53c3bf8419010a 0x12fc08880a30296) (w 0x15ec4da896b0792 0x1eb2018c09f00f6 0x97a07fc09f0046 0x3fc018878b0616))) (q (q (w 0x43405c84e10a0e 0x193c3d9877f063e 0x51c152897d06d2 0x444051814f0296) (w 0x2143d7809f0af6 0x15ec08880a30296 0x28c0a587bd013e 0x27c003857b0222)) (q (w 0xfa42684031808e 0x337406f80d70946 0x15ec584894312ee 0x27c4be807b179a) (w 0x44401889b1008f 0xc604f80070af6 0xc4051cd9d01cd 0x195c2684031800e)))) (q (q (q (w 0x1064517896b044e 0x11c0a5897d06da 0x6c41e58bcd04e6 0x1ec2bd89b50b6a) (w 0x2cc41e58307013e 0x26d45e685b50362 0xdb42bd807b0832 0x52c3df809f12fa)) (q (w 0x27c2bd8111008e 0x1c05180070062 0x11e5108b088063 0x3cc07b85f511e1) (w 0x2f2413589a71242 0x2dc25d40a381ae 0x6e41a982c71606 0x2441498341051e))) (q (q (w 0x50c1b4838105e6 0x192432780b9027e 0x1104318852b063e 0x62403940918752) (w 0x36a40b6828b0392 0xea404884e107ca 0x474051883f01e2 0x22b43d8807b01ae)) (q (w 0x14ac04f857b179a 0xd54205875680e7 0x2e41b482930fa2 0x22b45e6864f09c2) (w 0x24604f83a913f6 0x101c2d584bf0071 0x10cc3e8801308a6 0x122c1b4838102ce))))) (q (q (q (q (w 0x14ac32780b9058a 0x3c43248c0b0c5e 0x2de04f807b023a 0x20dc36981391575) (w 0x2f2400f839700d6 0x1ec06b811d0146 0x7e04f857b179a 0x2e606b8ca71261)) (q (w 0xe40b684bf12e9 0x101c05c83530a76 0x2dc1f285ab003e 0x18bc24f888b0122) (w 0x28c41f852b00e6 0x193c3d880d7023a 0x27ec456807b179a 0xea432480790f26))) (q (q (w 0x11c0a388b11156 0x22dc00388b5013e 0x8543db40398062 0xbec18f805d09c2) (w 0x474004814701e2 0x1ec06b8b091792 0x15ec139883f0a7e 0x1ec404f8bcd115a)) (q (w 0x1c45a83a90072 0x27c01888b71162 0x15b40978108800f 0x3ec06582af05b2) (w 0x229c135805301fa 0x15d401a86971096 0x2604f8419178a 0x2eec090807101f1)))) (q (q (q (w 0xc604f8bc501ae 0xc405582f10631 0x2f142ba89770886 0x229c2ab809f0832) (w 0x113400486971182 0x444003803500c6 0x235a004c09f0aea 0xd400488a3010a)) (q (w 0x2302004c09f000e 0xbc3d7403983f2 0xd403180478f7a 0x27c00483f9000e) (w 0xd434b88a68013 0xc640554053813e 0x15bc1b783750062 0x27c4bb8419178a))) (q (q (w 0x1c031844d00a6 0x27c004856f0222 0xc60a580468013 0x1c01a80630012) (w 0xd403184ed013e 0x11a004c09f000e 0x102c3e8405387f2 0xea445a405d86d6)) (q (w 0x27c00380350012 0x335c0f18320800f 0x1e640cd800982b2 0x110424986a91182) (w 0x1ce3f687bc80c7 0x230461884ff0431 0x212a048c4930d52 0x28e35488c10092))))))) (q (q (q (q (q (q (w 0x1a048c091000d 0x9444b40b78d52 0x28c04f80070d52 0x229a012c091000e) (w 0x1c01280918d52 0x1f441b48a36804b 0x18c051c4071a02 0x192403c87990926)) (q (w 0x18e04f88c1114e 0x1f4400f83e90ead 0x2c2405c8355179a 0x248a00fc09f01be) (w 0x13145494079864e 0x102c3ab81eb00f2 0x2f2405c8355003e 0x2f3406f8b090aea))) (q (q (w 0x225c3de801f813e 0x9446f850f00c6 0x9605b8007010e 0xf4c36980ad0b09) (w 0x4840a6806900e2 0x113428780d71772 0x16d4013871a80c7 0x1fb40a683d280e3)) (q (w 0x143c0318071018e 0x31c3f64063889a 0x6dc059871b07a6 0x15d4287806303c2) (w 0x18e22685b5013e 0x102c20981b516f1 0x15d40f8806707e6 0x31741c8855080f3)))) (q (q (q (w 0xbec4778057017a 0x1c6c5ec85b500e2 0x27c09080690aea 0x85c06f871b036e) (w 0x15d4287807900c6 0xa32031c5b5013e 0x1a604f85eb066a 0x1a406380d700e5)) (q (w 0x16d404f8575036e 0x1c031809080e3 0x9404f85750c86 0x113435483d280c7) (w 0x211414640738a1e 0x102c05e40ad91d2 0x2b409c83d903fa 0x1cc10b80b906b2))) (q (q (w 0x16d42ba824b029a 0x2b604f850f00f2 0x17f413689df0cfd 0x16d40a680270512) (w 0x27c2878079015a 0x85c3f683d2815b 0x31c06f850f029a 0x31ac03440ad815a)) (q (w 0x15d405681b700e2 0x992038c5b5013e 0x1c404840ad86e6 0x27c2ba8643000e) (w 0x1a2031c063004a 0x1aa446f4069836e 0x18e003806300e3 0x85a059c3730325))))) (q (q (q (q (w 0x7e2878073003e 0x1a2039c027106d 0x7c03940698b6a 0x1e42da80b304e6) (w 0x15d4034850f179a 0x1fb410b401f813e 0x37c1e980b38122 0x9cc287801f018e)) (q (w 0x1c404f8575179a 0x21c0318025000e 0x1a7c003401f800e 0x1e6200fc01f004b) (w 0xa2403b82f9053e 0x3c4134827d023a 0xb3c18f834d185a 0xe407e884b0356))) (q (q (w 0x27c00f808508e2 0x35b42fe83f280c7 0x1ae2038c09f0512 0x1372043c6ed1902) (w 0x1c409c813105f6 0x1ef404f849908d6 0x224408e80f5010e 0x18c03d8b0914ee)) (q (w 0x143c04288df07da 0x7c24c8575000e 0xacc46f4063813e 0xe3c19140718d52) (w 0xf644ef408788e2 0x17e414483f30cfe 0x16d42c680690c02 0x11ac0318071010e)))) (q (q (q (w 0x7c2ba80070a1e 0x2143de4063813e 0x27c00f806301ae 0x367c08a84f480e3) (w 0xdbc2da8d611456 0x1c24c808700e2 0x27c2ba801f000a 0x7e012806301b6)) (q (w 0x121a012c0d7008d 0x1aa446b40638472 0x1e00f800700e3 0x7e45580c30f65) (w 0x38445a80c30f79 0x34a043c92102da 0x5e205bc14f0836 0x7c04380b981ae))) (q (q (w 0x1a9c425401f800e 0x230200fc007003e 0x1abc00f40878d52 0x1abc003401f800e) (w 0xd435388de81a7 0x8ac45440e7813e 0x7c2ee80e701eb 0x1a9c460401f800e)) (q (w 0x6ac186803281cf 0x47c194839a8067 0x1c01980e681ff 0x1a9c453401f803e) (w 0x1c0d3801f000e 0x237c01a88a6803f 0x27c01280fc81cf 0xb6a012c471035e)))))) (q (q (q (q (q (w 0xb0c2e4838900c2 0x94425864b045a 0xe418681af0876 0x1c042809f08e2) (w 0x1eca00fc09f003e 0x22aa012c01f07f2 0x960128061810e 0xa4c0c4836914c9)) (q (w 0x32740b683530392 0x15ec31785a501c2 0x27c00f800700f6 0xfe43d74025804a) (w 0x7c04f80250752 0xfe43de40258d52 0x34c00f8025116a 0x6bc029809e804b))) (q (q (w 0x1abc45a405388e2 0x214003805301fb 0x7e04f8025003e 0x22da012c077016d) (w 0x5e2029c89b006a 0x22d203bc0070186 0x1c03b80858d4e 0x54c4b2871a80ef)) (q (w 0x1e640a582cf063e 0x1a9c43687bd1096 0x1c05c8259038e 0x1de003808500ee) (w 0x15341548bbb0f69 0x164c04c88ad0cfe 0x15bc03b85950b22 0x2c04069809f003e)))) (q (q (q (w 0x2b203bc0070bba 0x1be439486bf018a 0x1efa056c56f0dfa 0x66205bc7af006a) (w 0x17fc11183b11982 0x25045218cab0c06 0xeac159856f09d2 0x22d205cc09f06de)) (q (w 0x2e4061c6af13f6 0x16fc30540b9813e 0x13a41bb8cc511da 0xdbc1d58a8b0ade) (w 0x27a062c09f13e2 0x2e605c80c50186 0x45a061c4651095 0x1c03b84990172))) (q (q (w 0x9ca03bc09f003e 0x2e604f819102c6 0x9b40ae85eb03cd 0x5c42fa8cb5051a) (w 0x31604f83f90ade 0x9c0f3854302e9 0x2c4144816f01a7 0x314369826f0bca)) (q (w 0x2f3405c8099023a 0xfe42b7807b0612 0xa22058c373013e 0x2b7456886010e9e) (w 0x31604f856f039e 0x31441b874f03cd 0x5bc2f58cb4818b 0x1f4428a80c48213))))) (q (q (q (q (w 0x2c241fc81c70162 0x2e404c8109023a 0x15bc03d8309179a 0x152410e40b1813e) (w 0x2b444ef87550396 0x2c412582fb11de 0x4241b9883706da 0x2e404c807b0612)) (q (w 0x31604f856f179a 0x9b42fa846701a5 0x20dc08e80c503ce 0x1ec184810906e6) (w 0x15bc5e680b90132 0x180456e40c5813e 0x8ca069c8370512 0x12140e78201075e))) (q (q (w 0x23bc09c8ad10e52 0x34c584824b05f6 0x2f3403d811d0212 0xa4c3e883c30ade) (w 0x2740e5410d813e 0x181436e854502a2 0xbd425884a90e56 0xb843a785f50eae)) (q (w 0x9c0f385bf04da 0x34c0588b09021a 0x42405c80990612 0x15bc5e6807b023a) (w 0x31414987d10786 0x1aa4108409d813e 0x27c2ee80f5006a 0x177404e8b0901ce)))) (q (q (q (w 0x1dc00f8007013e 0x94c383824e813b 0x1b4c07f841b039e 0x2b466e826d0156) (w 0x26403d8309157e 0x3942b78bcd0172 0x253413f40ab813e 0x19f439e8604815b)) (q (w 0x93c0e585490a8e 0xdcc1ad800b0e06 0x2b432c826d01be 0x32c18480b90132) (w 0x15bc5e6807b01b6 0x93c0e7400b813e 0x1c8c39586b50e12 0x2ac0a7800b04ca))) (q (q (w 0x32c06b80db01be 0x15bc5e6807b0612 0x2cc3d8400b813e 0x35c06f80c707a6) (w 0x2f3405c85dd0016 0x2bd2005c09f0ade 0x1c5c2fe82650a92 0x367c1ad82870e56)) (q (w 0x32d453a81c903f6 0x37c00581e102de 0xc245e680b901b6 0x2e04f856f00f6) (w 0x27c00580d7016d 0x1dc00f8007013a 0x109417681a08017 0x1ec2ee89f109d2)))))))) (q (q (q (q (q (q (w 0x2f3424b83c30032 0xeac2b787d107ae 0x2c08b809f06de 0x1e003801f00ee) (w 0x2a7c59c868d0e6d 0x7fc490400b9b32 0x136c0404019934e 0x24f46ba89a6803f)) (q (w 0xd2c4ea81e680ef 0x24ac4ef826b00ee 0x300412685ef150a 0x1d2437e831d1672) (w 0x1b8c37a870307e2 0x245c64840818df2 0x27605e86830bce 0x16cc055c2d31071))) (q (q (w 0x277c3d9809d015b 0x105400d81e700ee 0x1be437180810742 0x1ce4562408187e2) (w 0x1bc4289834908ae 0x1a8401580db0dd6 0x25240f7881f033e 0xc4405284e5152e)) (q (w 0x44c028409d8d0a 0xde41a5851d0232 0x2a140458b39033a 0x1b34374872d0a52) (w 0x1b94373841f082a 0x32c0b982030dbe 0xa1c14483dd0052 0x196411b826d11d2)))) (q (q (q (w 0x9c05687b28053 0x20404e802905f6 0xc7421085ee8053 0x19dc58680bc80a3) (w 0x1441d1873f0c0a 0x93422b83b51292 0x1e7400180010056 0x248414e81730292)) (q (w 0x9ac03b81e701ae 0x1c0c1f887490e8e 0xae37c86e30dea 0x103c491865715e9) (w 0xc742f385e9049a 0x14637a87170e06 0x1de18a84f10d05 0x18641c82d300c1))) (q (q (w 0x1441d083a300ed 0x1c5c01580610b66 0xa41f886f50ebe 0x13c421b873c8057) (w 0x1bbc1a487550c0a 0x7bc0cf86eb0de2 0x1ccc1f78a971292 0x196413686850622)) (q (w 0x31c059887880a3 0xf64474828907a6 0x9b402880610b66 0x2832014c0290056) (w 0x195c27585e9082a 0xaac04689730452 0xb4c43d402b8b7a 0x107c03e40519072))))) (q (q (q (q (w 0x1cec5ee86c70da2 0x177402885d907c2 0x6c54f8121008a 0x19cc06b814b1776) (w 0x1de16187a480a3 0x1443d980ab147e 0x86c33985dd0056 0xbd2015c0290b7a)) (q (w 0x8a42f488af078e 0x4d2028c5bd12e6 0x5cc00180010202 0x1d643af86e10daa) (w 0x1dc06b828b09e2 0x17542ec8a3f07c2 0x195c341805100c2 0xac1f980670bfa))) (q (q (w 0x1774014821b0b7a 0xa22000c09f0ce6 0x2bda001c26d05f6 0xc1f886fd1672) (w 0xa606b814b0036 0x35c5dc80450241 0x116048889a8057 0x2028c2171115)) (q (w 0x1d4c0734001800e 0x2bea033c09f00c3 0x1de0738045006a 0x6003800100cd) (w 0x20e2033c00710f5 0x1c1a740338066 0xb468f40018002 0xac4ba85211576)))) (q (q (q (w 0x37c0a584c91372 0x228c01a88d8805b 0x27c01a888680fb 0x1c43e80008103) (w 0x6ec0ca853c8003 0xa400189210d42 0xdf413580d70296 0x177401a80491072)) (q (w 0x662045c84f013e 0x22c1a7408d8bfa 0x19c003884f0002 0x19e35488788003) (w 0x1c000808b910a 0x1efa000c00710fa 0x44434091828a 0x6003809f006a))) (q (q (w 0x6000800710ed 0x11c404ec2850071 0x604f8001000e 0x29600383330031) (w 0xd441c80330091 0x443d80a5013e 0x27c003809d000e 0x1a1439f86748003)) (q (w 0x1cc35f86c11256 0xa407982a903ce 0x3840df8881023a 0x1004144816d05a2) (w 0x21e443e8ba91242 0x9ac2fa8b130d52 0x221c238844d0666 0x267a019c09f006a)))))) (q (q (q (q (q (w 0xcc43a80230382 0x21ec5d486a910f2 0xd4443887d0002 0xce0528007013e) (w 0x17b2024c5071a21 0x9142de8d311402 0x52c0148db3153e 0xa604f85770132)) (q (w 0xd3c42784710f56 0xcc00086a910f2 0x8c43a4073800e 0xbfc11b85248047) (w 0x1cc04040a58982 0x1bc65e4073800e 0x15dc0e6842719d6 0x5bc0ef809f0492))) (q (q (w 0x1794003884f069e 0x1cc019800102de 0x292000c007110a 0xa342fe826d0792) (w 0x37c14589a51366 0x27c000809c8067 0x2c8c07c4001800e 0x8ba037cbbb0296)) (q (w 0xc067801901e6 0x35c5dd814b0056 0x21f413582970f56 0x27c29f84fb109e) (w 0xd3c16780ec8007 0x13ec44380031072 0x27c29f8877006a 0x61a001c0070002)))) (q (q (q (w 0x27c0038003046a 0x2aac05c88868007 0xa200cc09f0ae2 0x1eac014c0d71792) (w 0x1a5c00c8571156a 0xbc00380010006 0x221c003834f013e 0x26a00cc0070d2e)) (q (w 0xb4475870f05ba 0x17d444c80b501be 0x9ac6468c950172 0x27c5ef82a30ae2) (w 0x8e011809e8057 0x18040e282050511 0x15c40af87e70242 0x5c406f85b5013e))) (q (q (w 0x7c420a8204805b 0x16d42b88027048a 0x17f42898a2e804f 0xb401382890aa6) (w 0x37c034803302e2 0x27c2b88022804f 0x1c00080030032 0x222401480268047)) (q (w 0xac04f8bdf0ae2 0x28bc0c6808c804f 0x3534630843d0c16 0x1bc1f182bb06ea) (w 0x15c401384e906ee 0x9e2da809f17be 0xd3a014c46b0131 0xa40118317004e))))) (q (q (q (w 0xc00c82a30056 0x60008007013e 0x21da001c46b113d 0x40334019830e) (w 0x60038885000e 0x1de2003c2a31131 0x428640238ade 0x134c26c89790372)) (q (w 0x19242958043017e 0x1ef2013c00106ae 0x16bc60b40298142 0xae00082771226) (w 0x17dc30d857b004d 0xe4c2434027910a 0x7540ee80550562 0xd5c13082590896))) (q (w 0xb600082d502fa 0x2a7c00d81f10379 0xce2da814b0832 0x42c05382b102ad) (w 0x10741ef8cd70f32 0x7dc59881f5080e 0x427f8493110a 0x87)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,53),(1,14362288235),(2,66527433515093),(3,116556689252436),(4,68010047315153765436866705),(5,1002769819127077420071471284253),(6,2040039),(7,1135024766190559284),(8,1107989424463314984),(9,14631420108),(10,136901613223976),(11,138553498976341),(12,1139528361589768264),(13,62128917159965),(14,623986767421777683216264781876),(15,139103053717710),(16,21103948884454070326182107811460415492),(17,455617247499285297356117565513),(18,74356870952064492214231057),(19,1135025317892530281),(20,5111481693464116623399991120420905),(21,1148556457740271799),(22,138554640080936),(23,139102516093015),(24,963887426366611489),(25,2576145825548512415932271284404253),(26,17114521721),(27,626472017524212373508851015732),(28,126458199482470),(29,5132034005734546391235706762854452),(30,15905955972),(31,72544109484058575287402548),(32,344406301240456781605056858885596885270601),(33,343042845725259326923035164586742416998445),(34,14362083414),(35,117662039351324),(36,7933032301282316173457),(39,2676230997406907239440675845245752810745774084),(40,14227865684),(41,1008875593884500054),(43,122406432757883779657474054),(44,8117549295362765340820),(46,4464621020429662363689),(47,6789194543930003488777),(48,69277353427016),(49,8523395679382683140228),(51,16979329096),(53,468421095860019205),(54,609131789255338256202973634643),(56,16107970672),(58,508963935249285137),(59,69277353508950),(60,21103948884454070547646636531982549039),(62,1080933187922559062),(63,1080944184649654312),(65,1139540462862303411),(66,16175071328),(67,15436882022),(68,62871669612198455084646532),(69,786504),(72,76771438602470419920863287),(73,3837359663229853835305),(74,21103786607843360406027868059371544596),(80,2576165633193382422804859657199645),(81,41875671897125655913115810842628661289),(84,594276205556586831735085760540),(91,69277353426972),(93,549493036313665555),(94,2292184664061653044441381033279504),(96,1139534963693428788),(97,117659958976566),(100,1416251145350578540599367620991860777800605702),(102,2039880),(104,71939609662750368669941799),(106,1135024761962135592),(110,11879686184),(113,16174973012),(115,138546921807958),(116,117107988783156),(117,117107988668468),(126,16913408096),(129,9187559517083812266036),(131,74357498236005668642414632),(135,257511477476758796391613128725),(136,131948576833633),(146,8560329651540653170743),(147,38387305919397402442440724),(149,2821370975909113055783649910308581808972038172),(158,508960090381066257),(162,3911146639523953696797),(173,604184864691069487791777947700),(178,4169459613798350053421),(180,15503646772),(187,626472017819400809435717345430),(189,1744467985109047769638920094105604),(190,11073388584),(191,127007888285736),(192,11611185204),(194,11074052148),(199,391853303446970375),(203,572013781216280623),(205,8523409190731657134287),(210,96218475716648),(212,968374534258720808),(214,127004801294376),(215,16913187028),(216,4464621033075992436809),(217,9076838533990616522902),(220,12483674284),(225,1062976519947976744),(233,6789194543930004275240),(236,8560118003803140194344),(237,1117024664621465641),(242,21103786617749601135392376813716307984),(246,136905708208168),(249,16980090932),(250,1564844),(259,828762946682650664),(260,2039836),(261,571990141984759834),(262,12819292212),(265,100616455241780),(272,11879702568),(274,16979255381),(280,9076843046387410083975),(282,712789),(284,1040453574143393927),(285,57430913236225693948542996),(286,463910897484898340),(289,455617248347862551842549194846),(291,88255421988844984502124548),(296,11879456808),(298,1080982120350908468),(299,990910129817288852),(301,2576128492272046993798201084141572),(302,4990007617582793154327145496256544),(304,16175145000),(305,15638257704),(312,16644972664),(314,1139547059529613432),(315,12282388532),(316,12550823988),(317,12013690932),(320,16980074643),(321,4169432588350818394117),(328,98417364869172),(329,544975691784421417),(330,101715899752500),(332,846777896022474804),(333,9002857885867223318580),(335,855787295777161361),(336,7859159749997756579892),(337,17114497145),(346,9372062951427111821353),(348,74962403336178916489764881),(352,136903627563186),(355,1139548159443697837),(356,12416639028),(357,101717106917416),(358,136901614297140),(362,12415565864),(369,103366374359080),(371,4685981958111276490793),(373,954863183070994486),(375,135252212367412),(378,262472306053458114634320543810),(379,1135023661914005588),(385,959370085729984564),(386,9224480049370997866674),(397,136903694934056),(402,41875631369449485897420702778634862632),(405,14429904948),(412,1974344),(419,1044959371517657128),(423,917576),(424,1062973771169169572),(427,2007092),(433,671110017394835484),(450,959370087072161844),(467,116554742865992),(475,544997683157966889),(476,571990867366727629550089830422),(479,136904231075936),(482,876640),(486,81918515552288),(487,16712015912),(498,122609976574048),(499,508966138500735024),(506,999903580948406414),(507,1080922741421121609),(512,30239321391111),(518,118207634522244),(533,1117019159009239113),(536,1022420481855488052),(538,9297731032431610044503),(540,20106865611006486890079434710675111956),(547,1121499673590276148),(548,76473561164703737054724260),(572,1117010913141375028),(575,139102583201888),(579,9798992004),(580,999917878962077846),(583,9335169515514951745656),(592,139100503048244),(594,1080990918389432360),(595,139100503179316),(597,118761685901447),(598,18777455066103568354041392679228915756),(601,9076798001593970188423),(602,53332018855965),(606,12684001308),(631,7933059301438864654364),(640,572010485164662857),(653,4058752127206357917737),(657,1085497265722130472),(663,9298194941125306425385),(683,16912228385),(684,1112492474402897972),(685,164715443085367614972193716930235439661062),(690,1008887686834339892),(692,9298194907588054089769),(693,69520835582717038608941096),(704,1080925489730330665),(711,4464607518426269147177),(718,554003234286264358),(721,200118431744044),(727,959367887646138420),(738,122609976647877),(745,508950743257481257),(760,4685981958108659130390),(761,15101247700),(835,212951378865965642907943747588),(841,671089676631072797),(857,2804229396311381688324),(858,1751936540138848260),(859,1769950938648330244),(860,1787965337157812228),(862,1751958533056086060),(881,3252517),(890,1769972931565568044),(894,1819512527466643500),(921,69826370822199),(929,46730720731144),(934,14610330271413866733609),(936,200118431883308),(939,2150173131189781296628164591108116),(958,954842291477151764),(979,32039928803546089866297350),(992,138552692973661),(1000,544979540276461609),(1077,1116972980930379896),(1129,2150170654704944627616123445100548),(1139,69825297276990),(1145,508963935249268753),(1148,418881500093194260),(1151,16913473632),(1152,2039904),(1153,16912752736),(1160,1032312),(1175,9335052421375286984858),(1179,16711860310),(1183,436900846605959197),(1185,508960090515644448),(1205,508960090515800137),(1211,508960090381426720),(1213,4169401049959085973512),(1214,508960089106333737),(1217,508946893288841254),(1220,262470492295739760873408970758),(1221,53329065590801),(1227,100061262823445),(1242,4169432588350818648072),(1244,53332018757661),(1247,436895897998401565),(1248,4685981958111478079561),(1251,53329065574417),(1261,30239321489415),(1273,8264789925497070559305),(1282,9076770979996205498463),(1285,74357940935341041152909458),(1303,572024230469492830),(1335,4686017992406793510960),(1339,391853303446970388),(1343,131949516365865),(1347,22542136090629),(1355,4161200147),(1361,4058752127207096115207),(1366,1117015317564457080),(1369,1067415241476603984),(1371,15100985398),(1374,62129588469840),(1375,40134926139414),(1380,1117010915222388856),(1391,46731995906053),(1404,8523702366),(1409,9003002018100078477460),(1412,40134926139412),(1422,74357129229057801099329671),(1432,508967238012370989),(1437,119688342092277903713206338),(1439,1080987069898653895),(1440,4169401056556356993053),(1442,9076798001593969721415),(1462,7674566190327542120583),(1468,572019281996005438),(1488,52232909922324),(1492,67),(1510,8120721449),(1518,279807698175863479713256800322),(1523,9076798002144061571207),(1527,1139543212446990500),(1539,1135039063399170237),(1567,1080990362527146057),(1572,572017629976780822),(1574,382851053470777349),(1597,1842018981268070406),(1637,508960090381426717),(1647,131956831232041),(1666,328801810091524116),(1667,123151745458197),(1683,16644841592),(1703,16912416864),(1705,139104864895072),(1714,455617247499249269109257125975),(1717,131956831363177),(1726,1080963974248079414),(1729,136347495702561),(1738,126450683093025),(1740,436891499951816733),(1746,139100904914972),(1748,1139534964834541732)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613888 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x2f453784130b45 0x1c0c3b58149049a 0x1bf437a86bd00ae 0x22d448180790086) (w 0x16d455187330066 0x39c466886d0a7e 0xb5444280270f7a 0x401688d7114e)) (q (w 0xe141188486804f 0xd1c1ea8c07064a 0x14ac13181c302fe 0xb540be83570c92) (w 0x4417140338002 0x2304013884b0c9a 0x4453802d0066 0x23344368028804f))) (q (q (w 0x39c44280fd0053 0xa0c0274033804e 0x15a445a823d0492 0xc4c2448493110a) (w 0x3cc15384e106d2 0x1ccc2c7851b01e2 0x14fc2da85f105ce 0x10e46b8577089a)) (q (w 0x124c0cd80a30011 0xae43cc8029116a 0x10c4608649110a 0xd5c01988d70aee) (w 0x229c22080e70c9e 0x72004c001004e 0x193413b82ef0592 0x445380091096)))) (q (q (q (w 0x237c09280fc8013 0x2214297857d0d3a 0x3c164884b01aa 0x76000800908e2) (w 0x63c46680c9008d 0x1ec08f8a7700ba 0xb2442580fb01aa 0x9e0008471001e)) (q (w 0x3ec03d8031023d 0x3c16488851096 0x4004847101aa 0x3c34f88b4801f) (w 0x235c442802711be 0xa82004c009003a 0x1a9c004400f88c6 0xc0c3358304803b))) (q (q (w 0x69402f402784f6 0x3040dc81210442 0x121c085817708c2 0x9e406380eb0296) (w 0xa6c2ac82990f56 0x7cc16a83030862 0x241ab801d00ce 0x19c2014c00102fa)) (q (w 0x18840f98001001e 0x148c1308bef0c32 0x41ab817d0b4a 0x9e0008026801f) (w 0x70c0138107007d 0x159c61f86490a56 0x9e000844102fa 0x16d40cb841903c9))))) (q (q (q (q (w 0x31c093812b0f72 0x156414c8269004a 0x4440f982d50536 0x11040be83570a1e) (w 0x6e2018c001004e 0x11842b580c10442 0x42c5f384b30922 0x36a42ac844107ca)) (q (w 0xd5c14d82790862 0xb5414c80eb090e 0x40be81f30606 0x6b411881d88067) (w 0x121c019804384c6 0x10c42ac829901d6 0x5f40f982d50606 0x2400780310002))) (q (q (w 0x2c740e940318052 0x94403f84e101e2 0x1e6c24389430236 0x9406380eb0296) (w 0xc0c2ac8299016e 0x1f403b81f305aa 0xa400780270062 0x11040be8009005e)) (q (w 0x121a013c001006a 0x6a410385af01d2 0xa600082770596 0x2242708b3f0921) (w 0x23c4a1807f01e2 0x1e2408d848702a6 0x9406380eb0296 0x156414c87a51b52)))) (q (q (q (w 0xb5441f83030862 0x211c6be86a903e6 0x9c00780291072 0x40be80090882) (w 0x3c2268018801f 0x1a5c45440278012 0x1ebc06381270053 0x11fc0f982d50532)) (q (w 0x5f4004802f004e 0x9e000800f0006 0x3c01384a70185 0x3e000800902fa) (w 0x2ea42f8825b05cd 0xd942e28062804f 0x101c20240318882 0xe0428380970ba2))) (q (q (w 0x12fc00f81b90a42 0x415082791606 0x2db4283842c8067 0x1e34032823902a6) (w 0x271c0908487007a 0x30401980c701d6 0x14ac6d4803106a2 0x6c543802710f6)) (q (w 0xd5c18187ab0296 0x7cc43e850f0882 0xce000802f00c2 0xdc08280490025) (w 0x19241b085310062 0x8e420640138002 0xa7a01ac5070092 0xa4414a83050cbe)))))) (q (q (q (q (q (w 0x4c01a801f04ae 0x2a1c013887b0c92 0x54c3d5814b0036 0x61447981f50f1a) (w 0x7cc019816d0302 0xbc440806110fa 0x43538a7f0882 0x4e007800900ce)) (q (w 0x121c00f845f0955 0x6e00080e901d6 0x1284019c0eb04a9 0x2400988390672) (w 0x140c50540138002 0xf2c01340378276 0x16d44da82830362 0x28403d823d0f72))) (q (q (w 0xf65e6857b0222 0x61407883b90541 0x2c0c00f80350092 0xd6000844106ae) (w 0x124401bc08f006d 0xd407484ef06c6 0xda41a980c103ea 0x1dfc4be89b502a6)) (q (w 0x192429580250f72 0x2846d2803d0f66 0x1ec220844d06ae 0x42bd8111179a) (w 0x2a432682ee804b 0x91a01ec0010f4a 0x2afc37280af02f6 0x52c543800b1612)))) (q (q (q (w 0x113401281f3007a 0x4445e6807b005e 0x234a005c0010af6 0x250c4bb804d07d2) (w 0x2a1c6cc8b09157e 0x1f44be80b70296 0xbc00e81110016 0x4c2bd8bcd0012)) (q (w 0x23c01f400b801e 0xc3c29383030286 0x15340b680f109c2 0x17c417381db0a36) (w 0x14fc2da8191047a 0x96000857b0c9e 0xc414981051689 0x192422083530b8a))) (q (q (w 0x3c401b8238807b 0x3a4075811d090e 0x43248441018e 0x2c0c1c0801e806f) (w 0x3040fa8037006a 0x94455852b007a 0x22c415c879302a6 0x193c1ab86a903e6)) (q (w 0x4c2bd807b0012 0x400e800b001e 0x20fc01985648027 0x2c00986a90002) (w 0x2c03b801d0012 0x1eba005c009005e 0x13841fa40138142 0x3c4109824300b6))))) (q (q (q (q (w 0x121c0a587910236 0x31c07487af11e6 0xb24106816d030a 0x5a401c84a70942) (w 0x3c00e88a30aee 0x4004802f0016 0x30c0098018803b 0x215c001844d003a)) (q (w 0x24017800b001e 0x2c004802f0052 0x24017800b008a 0xa6c55980828007) (w 0x40be835703e6 0x235c2ab825c8013 0x221447f84410d56 0x236c24a863f03da))) (q (q (w 0x125418d400b8006 0x16d400d8008801f 0x22fc215869711ba 0x220c35388d50832) (w 0x7cc00782d50532 0x21ac021800102fa 0x10c42ac829901d6 0xc0f982d50606)) (q (w 0x4007817d0016 0x2c001800f1aa6 0x42c55684908013 0x185c310803f1b52) (w 0xa82007c0010882 0x5b4181800f079a 0x7cc4be8369047a 0x1a9c46a88bf03b6)))) (q (q (q (w 0x2444186a91166 0x3e00080030016 0x4253818504a9 0x22cc6c1800e8027) (w 0x1a9c00988490d52 0x502007c0030016 0x4b404b879702a6 0x7c0fa81b9027a)) (q (w 0x11b406084bf09aa 0xa840188aad04f2 0x11041ab83031b52 0x14ac35488b303e6) (w 0x162009c0010f76 0x19240d94019891e 0x24bc09480308037 0x123c00c82570a06))) (q (q (w 0x4c0c28ac90036 0x23541e680010882 0x3c6c188830d4e 0x2c00486a91166) (w 0x2600586a30006 0xa6442486930f75 0x7cc0be82d505c6 0x2e00086a91166)) (q (w 0x22fc07d81691091 0x244400089c1157e 0x1a9c46a87bb0296 0x229435488b30016) (w 0x2400188db1106 0x235c21a88de8007 0x2449b802d0d36 0xc00688c111fe))))))) (q (q (q (q (q (q (w 0x14bc166802a8017 0x340048937110a 0x2e000800b0006 0x237c355843511ad) (w 0x3447f88c10016 0x260048003126e 0xe00486a30005 0x1aac10684470205)) (q (w 0x2372004c00103e6 0xa0c013400b8d3e 0x38a007c577047a 0x2843d640138006) (w 0x6644c888f10ea 0x4c00bc50f002d 0x234404840138d4e 0xa8c28786b08037))) (q (q (w 0x1e3c0a7877c803b 0x31c00181f5053e 0x5f414d82790532 0x7e00082d506ae) (w 0x7c2d680dd0075 0xb5400e81f30862 0x64000800302fa 0x2ea400182a30026)) (q (w 0xe9a00bc0170033 0x6e411081f50476 0x31c30e8279058e 0x369416a82990536) (w 0xc1ab84bf0992 0x1eca00ec00102fa 0x5143dc87af00da 0x159c1318111093e)))) (q (q (q (w 0x115c2298353068e 0xa642ac8431018e 0x143c00e81f305aa 0x40be82250006) (w 0x7600182a30036 0x3cc02085bb1311 0x84200811d0a26 0x10642e9806b089e)) (q (w 0x15dc26084bf00f6 0x36943da87b9074e 0x400183570992 0x16cc0688246803f) (w 0x3c5ee86e30f66 0x13842728b3b06d2 0x1404049849f00d6 0x1ec20c896b12f6))) (q (q (w 0x143c0a287af0f56 0x7c2c08577044a 0x640018017003a 0x3e0008ba90026) (w 0x2a1c4dc89db0d65 0x2be43da80bb0a2a 0xe942c98abd07ee 0x16042bb800f0b2a)) (q (w 0x4c00c8017003a 0x2ea400c801b1752 0x1a1a007c0030546 0x271c4c58adf0096) (w 0x24fa00bc14f00ea 0xbac4cb814b012a 0x210c42688470f4a 0xa8c009800f1076))))) (q (q (q (q (w 0x9c446a400f8006 0x12d43dd4019801e 0x225400c88830832 0xa62007c00f0006) (w 0x1a8c46b401982b6 0x62009c00f0026 0xf3c000800306ae 0x56000817d002a)) (q (w 0xbda00cc235126d 0x221200dc0030d46 0x1f0400084bd1996 0x4c00180150d46) (w 0x1a8c3e0401d801e 0x1e9c06c8208803f 0x3344be836d06e6 0x337c0018111003e))) (q (q (w 0x7e00d85dd001a 0x21ec3d98d951681 0x7400d800d003e 0xa6a006c013001e) (w 0x4164400f8002 0x6e00082988027 0x9da00ec00106ad 0x413c401f8002)) (q (w 0x9600081848043 0x10c2013c00103e5 0x423c40298002 0xb600084a08057) (w 0x1562017c001094d 0x410640318002 0xd600080c08067 0xcaa01bc00102d1)))) (q (q (q (w 0x40be40398002 0xf600082d48077 0x4201fc00105c5 0x425240118002) (w 0x6000810e8083 0x22c2021c8f908a5 0x222a022c00d010a 0x1abc0224047846a)) (q (w 0x12403880448093 0xa7c4f985e6808b 0xd422481f50b3e 0x11542298353097e) (w 0x10ac24f85b500da 0x21e402080151156 0xc400780c70042 0x9c01e80290036))) (q (q (w 0x1142ee801d0076 0x3e00680031116 0xfa42ff804305e9 0xb9c2c7854d1742) (w 0x17c400085770b6a 0x281447340018322 0x2cc43a840158866 0x1d3420585bb07ce)) (q (w 0x1ae410589890ed6 0x4e409984c50d6a 0x15e422a845306b2 0x19f42f187d08037) (w 0xaa427083691306 0x10cc00a848b091a 0x3c4079801b0bf6 0x341c5848401023a)))))) (q (q (q (q (q (w 0x445586490f62 0x222c5d4864f093e 0x1ec23888ad0006 0x3c02288790af2) (w 0x22ca000c00d116a 0x600680011202 0x400680471135 0x59425640018006)) (q (w 0x1adc63d8c4c801f 0xbd427887590ebe 0x17ec32b854b07d2 0x2a5c5bc80f70bf2) (w 0x562da8c490cfe 0x7606c8d0508a9 0x13343ab840b001d 0x3e06c8ba10872))) (q (q (w 0x152c154801d0f79 0x16d42fc85fb0b3a 0x28bc00787bc803b 0x16d43998885003a) (w 0x1aa41e280150626 0x40068ba900a2 0x1142ee8d6b0006 0x349c000808708e2)) (q (w 0x104007c0010d5a 0x5602285dd0006 0x1d0a00ec6a91a9d 0x1aa43de402181e6) (w 0xda42ad40298002 0x3c421984370922 0x2c24200811d0036 0x13fc010802901b2)))) (q (q (q (w 0x2ea42bb83c500f6 0xc0288649002a 0x114000800f0116 0x4006801d001a) (w 0x6bc00c8274801f 0x3c2f98000802b 0x8d444a40018006 0x1e0038894801f)) (q (w 0x1da00cc0531165 0x64005800d0002 0x1a005c001001a 0x2c0018001046a) (w 0x2c00083be8017 0x600586ad001a 0x340008ab7107d 0xfc32680108003))) (q (q (w 0xbc000400b8002 0xc00581af0076 0xc00382b50017 0xc01c8888800f) (w 0x26fc3d7400d8002 0x17cc44d800b001a 0x4600080390006 0x9414f828101dd)) (q (w 0x1ac40178027005a 0xd3c2ee80170f22 0x17cc2b8889b0022 0x4c01c8857113a) (w 0xdc15280030066 0x19cc006800b0002 0xa9401588a48023 0xe445440178002))))) (q (q (q (w 0xc00b82a30022 0x8c44540118002 0x4c449834f0d5e 0xc44682a3000e) (w 0x5e0088001006e 0x5c6b284e900a1 0x4c01b888d0ae2 0xa8c003800b0002)) (q (w 0xd3a003c0110006 0x1c1db80050af6 0xc00780110016 0x5400640058022) (w 0x1432780030582 0x6ba003c001003e 0xc00384710012 0x1000a))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h44 h58 h59 h62 h64 h76 h78 h79 h96 h100 h114 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613888 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4020,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1082 21),(R u101 Z1998 101),(R u57 Z2927 57)⟩,⟨⟨Z179,(R Z4110 u100 100),Z179,Z179⟩,(R u121 Z1280 121),Z2201,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z538 u15 15),(R u96 Z1527 96),Z2420,Z3545⟩,⟨(R u114 Z927 114),Z1808,(R u114 Z2677 114),Z3898⟩⟩,⟨⟨⟨Z35,(R Z4038 u100 100),Z35,Z35⟩,(R u21 Z1133 21),Z2033,(R u121 Z2943 121)⟩,⟨⟨Z400,Z4128,Z400,Z400⟩,Z1339,Z2276,(R u128 Z3302 128)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u96 Z1586 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3613⟩,⟨Z962,(R u37 Z1873 37),Z2769,(R Z3943 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4058,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1182,(R u121 Z2093 121),(R u121 Z3029 121)⟩,⟨⟨(R u65 Z447 65),(R Z4152 u62 62),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1390,Z2330,Z3327⟩,⟨(R u79 Z774 79),Z1659,Z2600,Z3670⟩,⟨Z993,Z1905,Z2824,Z3981⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4092,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u96 Z1225 96),Z2158,(R u121 Z3143 121)⟩,⟨Z476,(R u21 Z1456 21),Z2382,Z3489⟩,⟨(R u21 (R u1 Z847 1) 21),(R u114 Z1755 114),Z2644,Z3765⟩,⟨(R u21 Z1046 21),Z1958,Z2863,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4024,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1105 85),Z2016,(R u121 Z2931 121)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4114,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2218,(R u128 Z3241 128)⟩,⟨(R u79 Z555 79),(R u96 Z1539 96),(R u79 Z2427 79),Z3551⟩,⟨Z936,(R Z1813 u100 100),(R u114 Z2688 114),Z3902⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4043,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1143 21),Z2047,(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨Z404,Z4132,Z404,Z404⟩,Z1358,(R u37 Z2287 37),(R u128 (R u96 Z3306 96) 128)⟩,⟨(R u79 Z657 79),Z1592,(R Z2511 u50 50),Z3639⟩,⟨Z970,(R u37 Z1880 37),(R u114 Z2792 114),(R Z3948 u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4062,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1195,(R u121 Z2106 121),(R u121 Z3039 121)⟩,⟨⟨(R u12 Z460 12),Z4156,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u96 Z1421 96),Z2342,Z3359⟩,⟨(R u12 Z788 12),(R u37 (R u1 Z1678 1) 37),Z2613,Z3697⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1910 37),Z2838,Z3985⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4097,(R u12 Z150 12),(R u12 Z150 12)⟩,Z1235,Z2166,(R u128 Z3187 128)⟩,⟨Z495,(R Z1470 u157 157),Z2388,Z3498⟩,⟨(R u85 (R u65 Z873 65) 85),Z1765,Z2652,Z3774⟩,⟨(R u85 Z1060 85),(R u37 Z1969 37),(R (R Z2881 u64 64) u184 184),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4029,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1109 85),Z2022,(R u121 Z2935 121)⟩,⟨⟨(R u79 Z334 79),Z4119,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1322,Z2222,Z3263⟩,⟨(R Z562 u76 76),Z1566,Z2437,Z3602⟩,⟨Z945,Z1825,(R u37 (R u21 Z2716 21) 37),Z3908⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4047,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1157 85),(R Z2063 u100 100),(R u121 Z2978 121)⟩,⟨⟨(R u1 Z421 1),Z4137,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u101 Z2304 101),(R u128 Z3311 128)⟩,⟨Z674,(R u79 Z1599 79),(R u114 Z2586 114),Z3645⟩,⟨Z980,(R u101 Z1890 101),Z2803,(R Z3952 u78 78)⟩⟩,⟨⟨⟨(R Z113 u131 131),(R Z4080 u100 100),(R Z113 u131 131),(R Z113 u131 131)⟩,(R u96 Z1213 96),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u128 Z3090 128)⟩,⟨⟨Z466,Z4160,Z466,Z466⟩,(R u96 Z1427 96),(R Z2354 u62 62),Z3425⟩,⟨(R (R Z801 u15 15) u32 32),(R u101 (R u65 Z1704 65) 101),(R (R Z2619 u59 59) u179 179),Z3742⟩,⟨Z1029,(R u101 Z1935 101),Z2851,Z3991⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4101,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u57 Z1248 57),Z2170,Z3209⟩,⟨Z512,(R u85 Z1488 85),(R Z2404 u15 15),Z3505⟩,⟨Z897,Z1774,Z2656,Z3820⟩,⟨(R u85 Z1066 85),(R u37 Z1974 37),(R u128 Z2887 128),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4033,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1128,Z2028,(R u121 Z2939 121)⟩,⟨⟨(R Z349 u69 69),Z4123,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1335,(R (R Z2271 u76 76) u100 100),(R u128 Z3296 128)⟩,⟨(R u12 Z576 12),(R u96 Z1580 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3609⟩,⟨Z956,(R (R Z1839 u44 44) u164 164),(R u101 (R u85 Z2742 85) 101),(R Z3916 u62 62)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4053 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1168 85),(R u57 Z2074 57),(R u121 Z2982 121)⟩,⟨⟨(R u65 Z440 65),Z4148,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1384,(R u101 Z2320 101),Z3321⟩,⟨Z687,(R u128 (R u96 Z1647 96) 128),(R u114 Z2591 114),Z3663⟩,⟨Z985,(R u101 Z1895 101),Z2813,(R Z3957 u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4084,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u96 Z1219 96),Z2148,(R u57 Z3118 57)⟩,⟨⟨(R u12 Z472 12),Z4164,(R u12 Z472 12),(R u12 Z472 12)⟩,Z1435,Z2367,Z3445⟩,⟨(R u96 Z823 96),Z1727,Z2639,Z3752⟩,⟨Z1039,(R u101 Z1939 101),Z2856,Z3996⟩⟩,⟨⟨⟨Z160,(R Z4105 u100 100),Z160,Z160⟩,(R u121 Z1268 121),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3227⟩,⟨(R u12 Z521 12),Z1500,(R u79 Z2412 79),Z3521⟩,⟨(R u114 Z922 114),Z1786,Z2666,Z3854⟩,⟨(R u21 Z1077 21),(R u101 Z1987 101),(R u57 Z2923 57),Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4021,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1083 21),(R u101 Z2000 101),(R u57 Z2928 57)⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z4111 u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,Z1282,Z2205,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z550 79),(R u96 Z1530 96),(R u79 Z2421 79),Z3546⟩,⟨(R u114 Z928 114),Z1809,Z2680,Z3899⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4039,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1140 21),Z2034,(R u121 Z2944 121)⟩,⟨⟨Z401,Z4129,Z401,Z401⟩,Z1340,(R u37 Z2278 37),(R u128 (R u96 Z3303 96) 128)⟩,⟨(R (R Z640 u5 5) u15 15),(R u96 (R u79 Z1587 79) 96),(R u128 Z2475 128),Z3632⟩,⟨Z967,(R u37 Z1875 37),(R (R Z2778 u50 50) u62 62),(R Z3944 u78 78)⟩⟩,⟨⟨⟨Z88,Z4059,Z88,Z88⟩,Z1188,(R u121 Z2096 121),(R u121 Z3036 121)⟩,⟨⟨(R u65 Z450 65),Z4153,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1391,Z2333,Z3328⟩,⟨(R u79 Z775 79),(R u37 (R u1 Z1666 1) 37),Z2606,Z3689⟩,⟨Z995,(R u37 Z1906 37),Z2829,Z3982⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4093,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 Z1226 96),Z2161,(R u121 Z3144 121)⟩,⟨Z477,(R u21 Z1458 21),Z2383,Z3491⟩,⟨(R u21 (R u1 Z849 1) 21),(R u114 Z1757 114),Z2645,Z3767⟩,⟨(R u21 Z1052 21),(R u37 Z1959 37),Z2869,Z4004⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4025,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1106 85),Z2017,(R u121 Z2932 121)⟩,⟨⟨(R (R Z324 u5 5) u15 15),Z4115,(R (R Z324 u5 5) u15 15),(R (R Z324 u5 5) u15 15)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2219,(R u128 Z3242 128)⟩,⟨(R u79 Z556 79),(R u96 Z1541 96),(R u79 Z2428 79),Z3559⟩,⟨Z941,(R Z1814 u100 100),(R Z2698 u100 100),Z3905⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4044,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1144 21),Z2052,(R u121 Z2975 121)⟩,⟨⟨Z405,Z4134,Z405,Z405⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u37 Z2290 37),(R u128 (R u96 Z3308 96) 128)⟩,⟨(R u79 Z660 79),(R u79 Z1596 79),(R u121 (R u114 Z2516 114) 121),Z3641⟩,⟨Z971,(R u37 Z1885 37),(R u114 Z2796 114),(R (R Z3949 u78 78) u100 100)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4063 u62 62),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1201,Z2112,(R u121 Z3040 121)⟩,⟨⟨(R u12 Z462 12),Z4157,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1422,Z2344,Z3372⟩,⟨(R u12 Z790 12),(R u101 (R u65 Z1692 65) 101),(R (R Z2615 u59 59) u179 179),Z3703⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1911 37),Z2839,Z3986⟩⟩,⟨⟨⟨Z151,Z4098,Z151,Z151⟩,(R u57 Z1239 57),Z2167,Z3193⟩,⟨Z505,(R u85 Z1475 85),Z2390,Z3500⟩,⟨(R u85 (R u65 Z875 65) 85),Z1770,Z2653,Z3810⟩,⟨(R u85 Z1061 85),(R u37 Z1970 37),(R Z2882 u184 184),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4030,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1110 85),Z2023,(R u121 Z2936 121)⟩,⟨⟨(R u79 Z335 79),Z4120,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1325,Z2250,(R u128 Z3291 128)⟩,⟨(R u12 Z566 12),Z1571,Z2439,Z3603⟩,⟨Z946,Z1828,(R u37 (R u21 Z2719 21) 37),Z3909⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4048 u62 62),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1159 85),Z2064,(R u121 Z2979 121)⟩,⟨⟨(R Z429 u137 137),Z4138,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1372,(R u101 Z2310 101),Z3317⟩,⟨Z675,(R u128 (R u96 Z1639 96) 128),(R u114 Z2588 114),Z3649⟩,⟨Z982,(R u101 Z1891 101),Z2806,(R Z3954 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4081,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1214,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3102⟩,⟨⟨Z469,Z4161,Z469,Z469⟩,Z1429,Z2356,Z3427⟩,⟨(R u96 (R u79 Z811 79) 96),Z1712,(R (R Z2620 u59 59) u179 179),Z3746⟩,⟨Z1036,(R u101 Z1936 101),Z2852,Z3992⟩⟩,⟨⟨⟨Z157,Z4102,Z157,Z157⟩,(R u57 Z1251 57),Z2181,Z3211⟩,⟨(R u12 Z515 12),(R u85 Z1490 85),(R Z2406 u15 15),Z3506⟩,⟨(R Z906 u50 50),Z1775,Z2657,Z3821⟩,⟨(R u85 Z1068 85),(R Z1983 u167 167),(R u128 Z2896 128),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4034,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1129,Z2029,(R u121 Z2940 121)⟩,⟨⟨Z370,Z4124,Z370,Z370⟩,Z1336,(R (R Z2273 u76 76) u100 100),(R u128 (R u96 Z3297 96) 128)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u96 (R u79 Z1582 79) 96),(R (R Z2457 u44 44) u176 176),Z3610⟩,⟨Z957,(R (R Z1842 u44 44) u164 164),(R u101 (R u85 Z2745 85) 101),Z3917⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4054,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1170 85),(R u57 Z2076 57),(R u121 Z3026 121)⟩,⟨⟨(R u65 Z441 65),Z4149,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1387,(R u101 Z2322 101),Z3322⟩,⟨(R u79 Z771 79),(R u128 (R u96 Z1648 96) 128),(R u114 Z2592 114),Z3665⟩,⟨Z989,(R u101 Z1898 101),Z2814,(R Z3958 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4085,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1220,Z2152,(R u121 Z3132 121)⟩,⟨⟨(R u12 Z473 12),(R Z4165 u62 62),(R u12 Z473 12),(R u12 Z473 12)⟩,(R u96 Z1438 96),Z2372,Z3470⟩,⟨Z830,Z1730,Z2641,Z3755⟩,⟨Z1040,(R u101 Z1940 101),Z2858,Z3998⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4107 u100 100),(R u12 Z161 12),(R u12 Z161 12)⟩,(R u121 Z1271 121),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3231⟩,⟨(R u12 Z522 12),Z1506,Z2413,Z3522⟩,⟨Z923,Z1787,Z2667,Z3866⟩,⟨(R u21 Z1078 21),(R u101 Z1995 101),(R u57 Z2924 57),Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4022 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1085 21),Z2009,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4112 u62 62) u100 100),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,Z1288,Z2206,(R (R Z3237 u59 59) u191 191)⟩,⟨(R u79 Z551 79),Z1533,Z2425,Z3547⟩,⟨(R u114 Z929 114),Z1810,Z2682,Z3900⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4040,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1141 21),Z2035,(R u121 Z2945 121)⟩,⟨⟨Z402,Z4130,Z402,Z402⟩,Z1341,(R u37 Z2281 37),(R u128 Z3304 128)⟩,⟨(R (R Z642 u5 5) u15 15),(R u96 (R u79 Z1589 79) 96),Z2483,Z3635⟩,⟨Z968,(R u37 Z1876 37),(R u114 Z2790 114),(R Z3945 u78 78)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4060,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1189,(R u121 Z2100 121),(R u121 Z3037 121)⟩,⟨⟨Z455,Z4154,Z455,Z455⟩,Z1392,Z2336,Z3352⟩,⟨(R u79 Z776 79),(R u37 (R u1 Z1672 1) 37),Z2607,Z3692⟩,⟨Z1001,(R u37 Z1907 37),Z2830,Z3983⟩⟩,⟨⟨⟨Z141,Z4095,Z141,Z141⟩,Z1227,Z2164,(R u121 Z3150 121)⟩,⟨Z478,(R u21 Z1461 21),Z2385,Z3495⟩,⟨(R u85 (R u65 Z862 65) 85),(R u114 Z1758 114),Z2646,Z3769⟩,⟨(R u21 Z1057 21),(R u37 Z1960 37),Z2875,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4027,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1107 85),Z2019,(R u121 Z2933 121)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4117,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2220,(R u128 Z3246 128)⟩,⟨(R u79 Z557 79),Z1544,Z2429,Z3560⟩,⟨Z943,Z1819,Z2700,(R Z3906 u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4045,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1154 u151 151),(R Z2058 u100 100),(R u121 Z2976 121)⟩,⟨⟨Z406,Z4135,Z406,Z406⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u37 Z2291 37),(R u128 (R u96 Z3309 96) 128)⟩,⟨(R (R Z669 u69 69) u78 78),Z1597,(R u114 Z2577 114),Z3642⟩,⟨Z972,(R u37 (R Z1888 u5 5) 37),(R u114 Z2797 114),(R Z3950 u78 78)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4064,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1203 u32 32),Z2117,(R u121 Z3041 121)⟩,⟨⟨(R u12 Z463 12),(R Z4158 u62 62),(R u12 Z463 12),(R u12 Z463 12)⟩,Z1424,Z2347,Z3382⟩,⟨Z792,(R u101 (R u65 Z1698 65) 101),(R (R Z2616 u59 59) u179 179),Z3704⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1913 37),Z2849,Z3989⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z4099 u62 62),(R u12 Z152 12),(R u12 Z152 12)⟩,(R u57 Z1242 57),Z2168,(R u128 Z3198 128)⟩,⟨(R (R Z506 u76 76) u78 78),(R u85 Z1482 85),Z2394,Z3501⟩,⟨Z883,Z1771,Z2654,Z3816⟩,⟨(R u85 Z1062 85),(R u37 Z1971 37),(R (R Z2884 u64 64) u184 184),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4031,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1111 85),Z2025,(R u121 Z2937 121)⟩,⟨⟨(R u79 Z343 79),Z4121,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1328,Z2252,(R u128 Z3293 128)⟩,⟨(R u12 Z567 12),(R (R Z1574 u15 15) u32 32),Z2444,Z3604⟩,⟨Z953,Z1831,(R u37 (R u21 Z2720 21) 37),Z3914⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4049,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1166 85),(R u57 Z2067 57),(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨(R u65 Z434 65),(R Z4139 u62 62),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1375,(R u101 Z2316 101),Z3318⟩,⟨Z683,(R u128 (R u96 Z1641 96) 128),(R u114 Z2589 114),Z3651⟩,⟨Z983,(R u101 Z1892 101),Z2811,(R Z3955 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4082,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u96 Z1216 96),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3105⟩,⟨⟨(R u12 Z470 12),Z4162,(R u12 Z470 12),(R u12 Z470 12)⟩,(R u96 Z1431 96),Z2361,Z3430⟩,⟨(R u79 Z812 79),Z1723,Z2630,Z3747⟩,⟨Z1037,(R u101 Z1937 101),Z2854,(R Z3993 u100 100)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4103 u100 100),(R u12 Z158 12),(R u12 Z158 12)⟩,Z1256,Z2188,Z3225⟩,⟨(R u12 Z516 12),(R u85 Z1493 85),(R Z2408 u15 15),Z3517⟩,⟨(R Z908 u50 50),Z1782,Z2664,Z3823⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1985 101),(R u128 Z2900 128),(R Z4013 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4036,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1130 21),Z2030,(R u121 Z2941 121)⟩,⟨⟨Z373,Z4126,Z373,Z373⟩,Z1337,(R (R Z2274 u76 76) u100 100),(R u128 (R u96 Z3299 96) 128)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u96 Z1584 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3611⟩,⟨Z958,(R (R Z1843 u44 44) u164 164),(R u101 (R u85 Z2746 85) 101),(R Z3941 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4055,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1171 85),(R u57 Z2080 57),(R u121 Z3027 121)⟩,⟨⟨(R u65 Z443 65),Z4150,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1388,Z2325,Z3323⟩,⟨(R u79 Z772 79),(R u128 (R u96 Z1650 96) 128),(R u114 Z2593 114),Z3666⟩,⟨Z990,(R u101 Z1901 101),Z2815,(R (R Z3959 u62 62) u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4086,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1221,Z2154,(R u121 Z3137 121)⟩,⟨⟨(R u12 Z474 12),Z4166,(R u12 Z474 12),(R u12 Z474 12)⟩,(R u21 Z1449 21),(R Z2377 u78 78),Z3475⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1735 u50 50),Z2642,Z3756⟩,⟨Z1041,(R u101 Z1941 101),Z2859,Z3999⟩⟩,⟨⟨⟨Z164,(R Z4108 u100 100),Z164,Z164⟩,(R u121 Z1274 121),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z528,Z1517,Z2414,Z3524⟩,⟨(R u114 Z924 114),Z1788,(R u114 Z2674 114),Z3868⟩,⟨(R u21 Z1080 21),(R u101 Z1996 101),(R u57 Z2925 57),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4023,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1103 85),Z2011,(R u121 Z2930 121)⟩,⟨⟨(R Z272 u5 5),(R Z4113 u100 100),(R Z272 u5 5),(R Z272 u5 5)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2217,(R u128 Z3239 128)⟩,⟨Z554,(R u96 Z1537 96),(R u79 Z2426 79),Z3550⟩,⟨Z930,Z1811,(R u114 Z2686 114),Z3901⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4041,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1142 21),Z2046,(R u121 Z2973 121)⟩,⟨⟨Z403,(R Z4131 u62 62),Z403,Z403⟩,Z1353,(R u37 Z2284 37),(R u128 (R u96 Z3305 96) 128)⟩,⟨(R u79 Z656 79),(R u79 Z1591 79),Z2488,Z3637⟩,⟨Z969,(R u37 Z1879 37),(R u114 Z2791 114),(R Z3947 u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4061,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1194,(R u121 Z2102 121),(R u121 Z3038 121)⟩,⟨⟨Z459,Z4155,Z459,Z459⟩,Z1393,Z2340,Z3353⟩,⟨Z777,(R u37 (R u1 Z1677 1) 37),Z2610,Z3696⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1908 37),Z2837,Z3984⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4096,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u96 Z1228 96),Z2165,Z3155⟩,⟨Z479,(R u21 Z1462 21),Z2387,Z3496⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1760 u100 100),Z2647,Z3773⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1961 37),(R (R Z2880 u64 64) u184 184),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4028,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1108 85),Z2021,(R u121 Z2934 121)⟩,⟨⟨(R u79 Z331 79),Z4118,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1319,Z2221,Z3252⟩,⟨Z558,Z1553,Z2435,Z3598⟩,⟨Z944,Z1822,(R u37 (R u21 Z2710 21) 37),Z3907⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4046,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1156 85),(R Z2062 u100 100),(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R u1 Z408 1),Z4136,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2299 u173 173),(R u128 (R u96 Z3310 96) 128)⟩,⟨Z672,(R u79 Z1598 79),(R u114 Z2583 114),Z3644⟩,⟨Z979,(R u101 Z1889 101),(R u114 Z2798 114),(R Z3951 u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4079 u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1206 u32 32),Z2135,Z3052⟩,⟨⟨Z465,(R Z4159 u62 62),Z465,Z465⟩,(R u96 Z1425 96),(R Z2353 u62 62),Z3384⟩,⟨(R u12 Z795 12),(R u101 (R u65 Z1703 65) 101),(R (R Z2618 u59 59) u179 179),Z3706⟩,⟨Z1019,(R u101 Z1932 101),Z2850,Z3990⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4100 u62 62),(R u12 Z155 12),(R u12 Z155 12)⟩,(R u57 Z1245 57),Z2169,(R u128 Z3199 128)⟩,⟨(R (R Z507 u76 76) u78 78),(R u85 Z1487 85),Z2399,Z3503⟩,⟨Z894,Z1773,Z2655,Z3817⟩,⟨(R u85 Z1065 85),(R u37 Z1972 37),(R (R Z2885 u64 64) u184 184),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4032 u62 62),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1112 85),Z2026,(R u121 Z2938 121)⟩,⟨⟨(R u79 Z346 79),(R Z4122 u62 62),(R u79 Z346 79),(R u79 Z346 79)⟩,Z1331,Z2261,(R u128 (R u96 Z3294 96) 128)⟩,⟨(R u12 Z570 12),(R (R Z1577 u15 15) u32 32),Z2450,Z3608⟩,⟨Z954,Z1834,(R u101 (R u85 Z2736 85) 101),Z3915⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4052,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1167 85),(R u57 Z2070 57),(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨(R u65 Z437 65),Z4140,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1381,(R u101 Z2317 101),Z3319⟩,⟨Z684,(R u96 Z1643 96),(R u114 Z2590 114),Z3661⟩,⟨Z984,(R u101 Z1894 101),Z2812,(R Z3956 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4083,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1218,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3117 57)⟩,⟨⟨(R u12 Z471 12),(R Z4163 u62 62),(R u12 Z471 12),(R u12 Z471 12)⟩,(R u96 Z1433 96),Z2366,Z3443⟩,⟨(R u96 (R u79 Z813 79) 96),Z1725,Z2636,Z3749⟩,⟨Z1038,(R u101 Z1938 101),Z2855,(R Z3994 u100 100)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4104 u100 100),(R u12 Z159 12),(R u12 Z159 12)⟩,(R u121 Z1265 121),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3226⟩,⟨(R u12 Z520 12),Z1496,Z2409,Z3519⟩,⟨Z920,Z1785,Z2665,Z3825⟩,⟨Z1076,(R u101 Z1986 101),Z2908,(R Z4014 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4037,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1131 21),Z2031,(R u121 Z2942 121)⟩,⟨⟨(R Z376 u136 136),Z4127,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1338,(R (R Z2275 u76 76) u100 100),(R u128 (R u96 Z3300 96) 128)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u96 (R u79 Z1585 79) 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3612⟩,⟨Z959,(R (R Z1844 u44 44) u164 164),Z2753,(R Z3942 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4056,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1180,Z2086,(R u121 Z3028 121)⟩,⟨⟨(R u65 Z446 65),Z4151,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1389,Z2329,Z3325⟩,⟨(R u79 Z773 79),(R u96 Z1653 96),Z2594,Z3668⟩,⟨Z992,(R u101 (R Z1904 u69 69) 101),Z2823,(R Z3960 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4090,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u96 Z1222 96),Z2156,(R u121 Z3138 121)⟩,⟨⟨(R u12 Z475 12),(R Z4167 u62 62),(R u12 Z475 12),(R u12 Z475 12)⟩,(R u21 Z1452 21),(R Z2379 u78 78),Z3488⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1737 u50 50),Z2643,Z3757⟩,⟨(R u21 Z1044 21),Z1957,Z2862,Z4000⟩⟩,⟨⟨⟨Z173,(R Z4109 u100 100),Z173,Z173⟩,(R u121 Z1277 121),Z2198,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z532,(R (R Z1524 u32 32) u62 62),(R u79 Z2415 79),Z3525⟩,⟨(R u114 Z925 114),Z1791,(R u114 Z2675 114),(R Z3896 u78 78)⟩,⟨(R u21 Z1081 21),(R u101 Z1997 101),(R u57 Z2926 57),Z4018⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
