import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2614025 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 12214689846) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8486322024707295297670) (lf 7449862223) (lf 141304359002305)) (node (lf 112710479093893) (lf 106114751766673) (lf 53332555816989) (lf 3277117)) (node (lf 819738705199775878) (lf 106115557187765) (lf 9445746397715736690848) (lf 3473791)) (node (lf 35736342732817) (lf 1597507) (lf 1076488969238724782) (lf 15033171998))) (node (node (node (lf 4630683653) (lf 14362001475) (lf 4630683653) (lf 4630683653)) (lf 1433773) (lf 6510223437) (lf 3326211)) (node (lf 14161191059) (lf 103915996995749) (lf 1008927827197264028) (lf 3539273)) (node (lf 119307280507017) (lf 7084401006900703232156) (lf 13208364209916567142438) (lf 15771762704)) (node (lf 123708011454609) (lf 5839052807) (lf 137454121795762) (lf 1597603))) (node (node (node (lf 10134560903) (lf 876628) (lf 10134560903) (lf 10134560903)) (lf 12684992677) (lf 188022797295686) (lf 3490073)) (node (lf 29139004465157) (lf 100617327796375) (lf 123710025195735) (lf 3375457)) (node (lf 120409073868947) (lf 34638307647519) (lf 860201) (lf 126454038577176)) (node (lf 95119098552453) (lf 1477237857751449608) (lf 2072701) (lf 98967321215016))) (node (node (node (lf 1677860873) (lf 15772467302) (lf 1677860873) (lf 1677860873)) (lf 8781505959783715618958) (lf 123709622509721) (lf 3457321)) (node (lf 30238247673863) (lf 12819325107) (lf 1585320401457250336) (lf 3342703)) (node (lf 52231030431767) (lf 1441187619047702560) (lf 16980484269) (lf 123155772080156)) (node (lf 56628540203047) (lf 14027432133) (lf 210015244501054) (lf 13087703092)))) (node (node (node (node (lf 1597573) (lf 12885450816) (lf 1597573) (lf 1597573)) (lf 10920940888539839889416) (lf 16040730831) (lf 17249050849)) (node (lf 113261375774854) (lf 864788446912544912) (lf 68725987057741) (lf 3440961)) (node (lf 18143619768341) (lf 139100906021045) (lf 15906709669) (lf 85771570872336)) (node (lf 53328528744465) (lf 1630403) (lf 1657385143260479568) (lf 16912449566))) (node (node (node (lf 13221568645) (lf 15435874371) (lf 13221568645) (lf 13221568645)) (lf 1532079) (lf 6510223377) (lf 3482023)) (node (lf 14161240211) (lf 99517749035156) (lf 53332690034719) (lf 3342667)) (node (lf 720660063086346376) (lf 9298023808193998979228) (lf 128108608413863) (lf 10200793112)) (node (lf 303139) (lf 127008023109831) (lf 17248887001) (lf 14362632278))) (node (node (node (lf 11208351879) (lf 123159664394326) (lf 11208351879) (lf 11208351879)) (lf 1433647) (lf 119311441748167) (lf 3391773)) (node (lf 99516339626131) (lf 100617260679318) (lf 140202833862863) (lf 3490145)) (node (lf 1286173) (lf 106115691405495) (lf 1908905) (lf 139648178307096)) (node (lf 11342749829) (lf 1679555) (lf 139105067180221) (lf 13087604776))) (node (node (node (lf 84122371432583) (lf 16913358972) (lf 84122371432583) (lf 84122371432583)) (lf 35737416605737) (lf 6376104027) (lf 3244331)) (node (lf 47832446984211) (lf 1548349) (lf 123710025179297) (lf 3457393)) (node (lf 18144022470681) (lf 106115691421873) (lf 1957999) (lf 138548935098396)) (node (lf 88859811120685952352403462) (lf 14832738501) (lf 141304358985919) (lf 126455917625396)))) (node (node (node (node (lf 1335443) (lf 123158187999296) (lf 1335443) (lf 1335443)) (lf 128104447402121) (lf 16040845519) (lf 1157564759124213952)) (node (lf 7674638247921714299016) (lf 12148170899) (lf 105181121517887267174711324) (lf 3547567)) (node (lf 1261025489527685140) (lf 139101174472885) (lf 129757540286628) (lf 92368640737296)) (node (lf 106113677893785) (lf 5704884293) (lf 1657385142991847472) (lf 12080021539))) (node (node (node (lf 13221666949) (lf 1925315) (lf 13221666949) (lf 13221666949)) (lf 3288703013) (lf 14698602707) (lf 3211529)) (node (lf 46730922074131) (lf 34638307581975) (lf 69825498701903) (lf 3359063)) (node (lf 972865490711117960) (lf 35738356211759) (lf 1071984270166999206) (lf 98966247473176)) (node (lf 1466531) (lf 963883583311200390) (lf 1900760) (lf 15436374118))) (node (node (node (lf 13356032135) (lf 138552827412566) (lf 13356032135) (lf 13356032135)) (lf 11879702671) (lf 119311441649815) (lf 3178789)) (node (lf 702645114753925252) (lf 4228358203) (lf 1008928926708973774) (lf 3408231)) (node (lf 85837127663781805736280084) (lf 140200686117039) (lf 1958123) (lf 92369446043676)) (node (lf 12148056197) (lf 1794255) (lf 1153060609606910140) (lf 126455112319016))) (node (node (lf 92919001325701) (lf 4362477609) (lf 14967070931) (lf 3391797)) (node (lf 84023517546408279781031942) (lf 35738221977629) (lf 123709890961569) (lf 3252619)) (node (lf 18144022437905) (lf 141300197728417) (lf 8523735119) (lf 11274616862)) (node (lf 127005875314855) (lf 14832738445) (lf 140204578824383) (lf 139650057355316)))) (node (node (node (node (lf 2483101701) (lf 138551351017536) (lf 2483101701) (lf 2483101701)) (lf 1044931881915957384) (lf 6510223439) (lf 3227907)) (node (lf 1543675923) (lf 6863008549520194945170) (lf 139103322218701) (lf 3408201)) (node (lf 88520954929301) (lf 103915996946589) (lf 1612349146718330950) (lf 9664364560)) (node (lf 123708011454621) (lf 1630279) (lf 2056371) (lf 12885426211))) (node (node (node (lf 2617319431) (lf 17047249022) (lf 2617319431) (lf 2617319431)) (lf 7315365933) (lf 51132995510293) (lf 3375385)) (node (lf 46731190542357) (lf 170427993604118) (lf 69825364451359) (lf 3539287)) (node (lf 10404368998033204142098) (lf 69823350956063) (lf 1908841) (lf 13087473688)) (node (lf 29139809902597) (lf 7046995977) (lf 16980598971) (lf 16912449571))) (node (node (node (lf 22541666164741) (lf 15772418144) (lf 22541666164741) (lf 22541666164741)) (lf 16040452263) (lf 972895731106496662) (lf 3309863)) (node (lf 47830433718291) (lf 12819341499) (lf 1585320401457348688) (lf 3539303)) (node (lf 8117288054694580748428) (lf 1144019871287689390) (lf 8389501005) (lf 10469531676)) (node (lf 56628003282983) (lf 6241787981) (lf 2089087) (lf 139649252048936))) (node (node (lf 9887797121270329483268) (lf 97318524493969) (lf 9224371956933029675162) (lf 3473719)) (node (lf 118207768879239) (lf 68723570810909) (lf 9445746397716005191888) (lf 3416479)) (node (lf 53328528793617) (lf 1153027620231151776) (lf 140203773452463) (lf 548894)) (node (lf 127005338427527) (lf 6376005711) (lf 1153061708313116862) (lf 12214501430))))) (node (node (node (node (node (lf 1106053) (lf 15772074038) (lf 1106053) (lf 1106053)) (lf 1384489) (lf 100949364644900102929432590) (lf 17249067233)) (node (lf 918828892453707908) (lf 106114751733905) (lf 53332555767885) (lf 3309885)) (node (lf 963853893275631750) (lf 106115557187741) (lf 9445746396616225063072) (lf 3506559)) (node (lf 53328528777233) (lf 565315) (lf 1144045712696787118) (lf 15435874334))) (node (node (node (lf 9463472261) (lf 14362894422) (lf 9463472261) (lf 9463472261)) (lf 1417379) (lf 794705) (lf 3350935)) (node (lf 10403111059) (lf 99517816152213) (lf 1826911) (lf 3244363)) (node (lf 88520954912905) (lf 9298023808194401697948) (lf 1612349146650951718) (lf 138548129792016)) (node (lf 1008911880453062808) (lf 6912794631) (lf 1024085) (lf 688163))) (node (node (node (lf 11208302727) (lf 1925204) (lf 11208302727) (lf 11208302727)) (lf 11611185293) (lf 188022797295638) (lf 3522841)) (node (lf 46732801187861) (lf 105015642742935) (lf 140202833862875) (lf 3408225)) (node (lf 102265051635858) (lf 69823216672815) (lf 1908967) (lf 10201423896)) (node (lf 11611218085) (lf 1477237857751433224) (lf 1711436585126035516) (lf 100066832859176))) (node (node (node (lf 2751602697) (lf 138553901154406) (lf 2751602697) (lf 2751602697)) (lf 1450033) (lf 14564384921) (lf 3506473)) (node (lf 47830433718279) (lf 16845889723) (lf 1585320401323032608) (lf 3375473)) (node (lf 86441664369572614550798358) (lf 11806208975238779502624) (lf 15906480301) (lf 126454307012636)) (node (lf 56628540137479) (lf 14832771277) (lf 1720444884026638398) (lf 12080283700)))) (node (node (node (node (lf 1204359) (lf 13087801408) (lf 1204359) (lf 1204359)) (lf 10920940892388331929608) (lf 14966972615) (lf 17249050817)) (node (lf 26939175854089) (lf 864788446912512144) (lf 53332555702301) (lf 3473729)) (node (lf 13745439023113) (lf 139100906021021) (lf 129757943185604) (lf 9663922192)) (node (lf 53330676293657) (lf 1728707) (lf 1657385143260479536) (lf 17046683678))) (node (node (node (lf 11074117765) (lf 15436636262) (lf 11074117765) (lf 11074117765)) (lf 1925295) (lf 123709085573265) (lf 3514795)) (node (lf 1220629) (lf 846776247694688404) (lf 53332690001999) (lf 3359055)) (node (lf 972865490711134356) (lf 1564735) (lf 127008828350631) (lf 10200834072)) (node (lf 319523) (lf 118211393151111) (lf 17181769944) (lf 15033172003))) (node (node (node (lf 13355835527) (lf 126458199326806) (lf 13355835527) (lf 13355835527)) (lf 4228259887) (lf 119311441748119) (lf 3522845)) (node (lf 99516339658901) (lf 104465886920854) (lf 140202699612375) (lf 3514795)) (node (lf 33537319477269) (lf 140200686117051) (lf 893035) (lf 10469228572)) (node (lf 99517413499013) (lf 1794253) (lf 141304224653533) (lf 11274977320))) (node (node (node (lf 92918464454791) (lf 17046683755) (lf 92918464454791) (lf 92918464454791)) (lf 3288703017) (lf 14967087323) (lf 3260715)) (node (lf 30238650327047) (lf 35738222026805) (lf 141302345490641) (lf 3482023)) (node (lf 18144022470673) (lf 141300197744829) (lf 8523735143) (lf 139648446742556)) (node (lf 100617059377319) (lf 15906480325) (lf 141304358887615) (lf 12080472116)))) (node (node (node (node (lf 1597587) (lf 126456722931776) (lf 1597587) (lf 1597587)) (lf 792726454291169416) (lf 16040714383) (lf 3162371)) (node (lf 7674638256168252850316) (lf 12550856883) (lf 139103322218715) (lf 3227975)) (node (lf 1261021641035644936) (lf 106115557073053) (lf 129757942939812) (lf 100065222246416)) (node (lf 123705863938201) (lf 5704818693) (lf 1657384043480219696) (lf 12080930868))) (node (node (node (lf 13221798021) (lf 16912449603) (lf 13221798021) (lf 13221798021)) (lf 4094042157) (lf 14430134419) (lf 3293453)) (node (lf 46731190509587) (lf 1396149973036613654) (lf 53332689936415) (lf 3424599)) (node (lf 17044376608787) (lf 35738356211743) (lf 1044962122311188646) (lf 100065759117336)) (node (lf 1859747) (lf 1035941177349128326) (lf 17181769944) (lf 1925155))) (node (node (node (lf 1122313) (lf 139652339056726) (lf 1122313) (lf 1122313)) (lf 16040468655) (lf 118211661586583) (lf 3227941)) (node (lf 1237015) (lf 4094124059) (lf 1144037465621479630) (lf 3424615)) (node (lf 85837127663781805736230924) (lf 140200551866551) (lf 1925347) (lf 98966515908636)) (node (lf 6641602578041397330052) (lf 1925327) (lf 1153060609606779068) (lf 11275165736))) (node (node (lf 92919001391241) (lf 3288670225) (lf 14967070875) (lf 3522869)) (node (lf 100615582834835) (lf 68723839311925) (lf 141302345474209) (lf 3449251)) (node (lf 35736342749209) (lf 141300197630113) (lf 8523735087) (lf 12080021534)) (node (lf 127004935774343) (lf 15906480269) (lf 1153061709118554334) (lf 105565330604086)))) (node (node (node (node (lf 4630585349) (lf 139650862661696) (lf 4630585349) (lf 4630585349)) (lf 1044931881915941000) (lf 663631) (lf 3252619)) (node (lf 1812127763) (lf 1482805) (lf 123709890863261) (lf 3424585)) (node (lf 119307280507029) (lf 139100905971885) (lf 1612349146718330918) (lf 117657408552976)) (node (lf 106113677861009) (lf 5839118407) (lf 1859795) (lf 12886237248))) (node (node (node (lf 4764803079) (lf 14362001492) (lf 4764803079) (lf 4764803079)) (lf 11879686309) (lf 1531274456545656852) (lf 3408153)) (node (lf 29138736029701) (lf 1396149973036613654) (lf 69825364418639) (lf 3277149)) (node (lf 10404369013426501148690) (lf 34638576148511) (lf 860263) (lf 10201235480)) (node (lf 10773096719422698307588) (lf 1477237857751449668) (lf 17114816731) (lf 16912769148))) (node (node (node (lf 1677795333) (lf 138553498501216) (lf 1677795333) (lf 1677795333)) (lf 12819226767) (lf 999917878962077846) (lf 3326247)) (node (lf 17044108140551) (lf 12685107379) (lf 12986944728738600452128) (lf 3309933)) (node (lf 8117414157133615939732) (lf 1581121) (lf 8389500973) (lf 13087506460)) (node (lf 30239321546759) (lf 7315529805) (lf 69826438225983) (lf 100067638165556))) (node (node (lf 86321394720901) (lf 106114751783057) (lf 1810525) (lf 3506487)) (node (lf 118209782161559) (lf 68723570745373) (lf 8302034753247350751392) (lf 3359103)) (node (lf 53330676293663) (lf 9445602264933595480224) (lf 131407143362735) (lf 1597470)) (node (lf 127005875298439) (lf 7449747535) (lf 1148555359906676926) (lf 117659958689846))))) (node (node (node (node (node (lf 1204357) (lf 138550679928886) (lf 1204357) (lf 1204357)) (lf 10920688686960707141640) (lf 14027448519) (lf 17249067201)) (node (lf 113809185431687) (lf 864788446912544936) (lf 68725987057749) (lf 3350935)) (node (lf 963870385950048390) (lf 139101174472891) (lf 1892579) (lf 3539327)) (node (lf 53330676293661) (lf 581699) (lf 7449944113) (lf 876574))) (node (node (node (lf 10000343173) (lf 15033172035) (lf 10000343173) (lf 10000343173)) (lf 1532077) (lf 6510223377) (lf 3416479)) (node (lf 14161207443) (lf 103366241173668) (lf 53332690034775) (lf 3260747)) (node (lf 119307817394325) (lf 9298023808194401632412) (lf 131407277777095) (lf 139647641436176)) (node (lf 1008911880453062800) (lf 56630687883271) (lf 1024053) (lf 1335380))) (node (node (node (lf 13355786375) (lf 16912449620) (lf 13355786375) (lf 13355786375)) (lf 15906218149) (lf 188022327394326) (lf 3244315)) (node (lf 83418980840616371454885892) (lf 104465887019174) (lf 123710025162959) (lf 3440993)) (node (lf 119857237680274) (lf 69823216672799) (lf 15638257833) (lf 15771828248)) (node (lf 99517145063557) (lf 12175328519692063703106) (lf 141304224768237) (lf 105564391079976))) (node (node (node (lf 2751668233) (lf 139653412798566) (lf 2751668233) (lf 2751668233)) (lf 3288719401) (lf 15101272217) (lf 3522857)) (node (lf 47832447000599) (lf 12550824091) (lf 123710025212121) (lf 3408241)) (node (lf 86441664369572614550765582) (lf 1441187619047604256) (lf 139104127393965) (lf 10469859356)) (node (lf 88858040197222780681601030) (lf 15906513101) (lf 1720444884026638398) (lf 117659824472116)))) (node (node (node (node (lf 1335431) (lf 12885590080) (lf 1335431) (lf 1335431)) (lf 10920940892388331913224) (lf 16040714439) (lf 141304224555201)) (node (lf 6493974569610265067656) (lf 12282405043) (lf 68725987057693) (lf 3506497)) (node (lf 10330320810210796666888) (lf 106115557138605) (lf 129757943185572) (lf 9663963152)) (node (lf 53330676293649) (lf 1859779) (lf 13577299093589848621104) (lf 11274616867))) (node (node (node (lf 13221601413) (lf 1925187) (lf 13221601413) (lf 13221601413)) (lf 1532067) (lf 123709085556881) (lf 3547567)) (node (lf 15944596496403) (lf 103366241058964) (lf 69825498701911) (lf 3391829)) (node (lf 972861642219094152) (lf 35738356244535) (lf 131407143297191) (lf 10939990040)) (node (lf 1351843) (lf 127007486173319) (lf 2097384) (lf 15033720928))) (node (node (node (lf 11208417415) (lf 14362173526) (lf 11208417415) (lf 11208417415)) (lf 11879702695) (lf 122610110881991) (lf 3490079)) (node (lf 99516071190661) (lf 855784546461073558) (lf 140202699579599) (lf 3539297)) (node (lf 51131384602653) (lf 106115691372719) (lf 909419) (lf 10469269532)) (node (lf 12148121765) (lf 1925325) (lf 141304224653501) (lf 117659019165736))) (node (node (node (lf 92919001325703) (lf 17047576702) (lf 92919001325703) (lf 92919001325703)) (lf 4362477613) (lf 14832853203) (lf 3309867)) (node (lf 47832447049751) (lf 35738222026781) (lf 141302345490593) (lf 3506545)) (node (lf 35736342749213) (lf 141300197744801) (lf 7449927759) (lf 286750)) (node (lf 127005338443943) (lf 13758931085) (lf 141304358756543) (lf 15772057652)))) (node (node (node (node (lf 873787397950718084) (lf 12885778496) (lf 873787397950718084) (lf 873787397950718084)) (lf 1044931881915957412) (lf 8781650092566125265038) (lf 3187075)) (node (lf 7674638256168252850312) (lf 12282388627) (lf 123709890977949) (lf 3342663)) (node (lf 1261025489527685128) (lf 139101174472877) (lf 1892455) (lf 105562780467216)) (node (lf 106113677893777) (lf 13758931077) (lf 2056419) (lf 12214255651))) (node (node (node (lf 1105927) (lf 16913031292) (lf 1105927) (lf 1105927)) (lf 7315267629) (lf 14698569875) (lf 3277077)) (node (lf 15944596496389) (lf 170428463505446) (lf 69825498701855) (lf 3473751)) (node (lf 32437673631771) (lf 69823350956087) (lf 1071984270166769830) (lf 105563317338136)) (node (lf 1351717) (lf 1035945575395639430) (lf 17114833147) (lf 1335403))) (node (node (node (lf 22541666164743) (lf 126458870415456) (lf 22541666164743) (lf 22541666164743)) (lf 12819226791) (lf 999917878962176198) (lf 3211559)) (node (lf 17044108140563) (lf 4228341787) (lf 1843297) (lf 3457383)) (node (lf 88521223348365) (lf 140200551833775) (lf 2056427) (lf 100066027552796)) (node (lf 1368103) (lf 1794243) (lf 1139548160517701820) (lf 15771959336))) (node (node (lf 684626317392527492) (lf 4362477585) (lf 14698569883) (lf 3359031)) (node (lf 118207768879251) (lf 35738221912093) (lf 141302345441489) (lf 3219847)) (node (lf 53328528793625) (lf 869299194305052832) (lf 110621361574202983892762670) (lf 12214255646)) (node (lf 100617059360903) (lf 1695823) (lf 1153061709118554302) (lf 12214362166)))) (node (node (node (node (lf 2483134469) (lf 688195) (lf 2483134469) (lf 2483134469)) (lf 385069) (lf 6510223439) (lf 3260675)) (node (lf 10134659219) (lf 33538661720085) (lf 139103322218653) (lf 3457353)) (node (lf 88520954929289) (lf 139100905971869) (lf 13208364209916567142438) (lf 123154966773776)) (node (lf 123705863905425) (lf 6912860231) (lf 1859763) (lf 1597475))) (node (node (node (lf 2617434119) (lf 15033172052) (lf 2617434119) (lf 2617434119)) (lf 12685025453) (lf 1761367) (lf 3424537)) (node (lf 46730922074117) (lf 1396149973036613654) (lf 69825364418591) (lf 3293533)) (node (lf 120407060603027) (lf 69823216705591) (lf 7047274537) (lf 117657945423896)) (node (lf 10773132750418740527108) (lf 1477224662940811272) (lf 17114816699) (lf 17046683683))) (node (node (node (lf 2751537157) (lf 139653010145376) (lf 2751537157) (lf 2751537157)) (lf 16040583343) (lf 999917328870719638) (lf 3375401)) (node (lf 30238650343447) (lf 12685107355) (lf 1585320401457348640) (lf 3342701)) (node (lf 8117414157133615939724) (lf 35738221944865) (lf 13429788191944845393964) (lf 10469670940)) (node (lf 56628540153895) (lf 7315497029) (lf 210015244632158) (lf 105565196386356))) (node (node (lf 95118293082253) (lf 106114751766697) (lf 53332555817045) (lf 3522871)) (node (lf 118209782145171) (lf 95509714816837451367415836) (lf 9445746397716005191840) (lf 3383707)) (node (lf 35736342732825) (lf 1153027620231053472) (lf 140203773255855) (lf 688158)) (node (lf 6715398561535624495238) (lf 6375989319) (lf 17249067261) (lf 123157516910646))))) (node (node (node (node (node (lf 1335429) (lf 139650191573046) (lf 1335429) (lf 1335429)) (lf 10920940892388331929636) (lf 14966989007) (lf 141304358772929)) (node (lf 113811198713999) (lf 797232803100295312) (lf 53332555767837) (lf 3375425)) (node (lf 1253401) (lf 103916399665309) (lf 15906709731) (lf 83572547584016)) (node (lf 35736342700049) (lf 1614019) (lf 7315529777) (lf 1925150))) (node (node (node (lf 11074084997) (lf 15033983072) (lf 11074084997) (lf 11074084997)) (lf 1433763) (lf 663569) (lf 3449251)) (node (lf 12013756563) (lf 103366241173652) (lf 69825498701915) (lf 3293515)) (node (lf 119307280490633) (lf 9298010295745849426076) (lf 131407277777063) (lf 85772107743256)) (node (lf 1335331) (lf 98531217821735768159698950) (lf 696373) (lf 14362001443))) (node (node (node (lf 10134610055) (lf 17046683732) (lf 10134610055) (lf 10134610055)) (lf 15906349229) (lf 1540282755446259734) (lf 3293467)) (node (lf 99516071190675) (lf 104465887019158) (lf 140202833862871) (lf 3473761)) (node (lf 119859250946194) (lf 69823216607263) (lf 15638257833) (lf 138548666662936)) (node (lf 12148088997) (lf 1695949) (lf 141304224768189) (lf 11274838056))) (node (node (node (lf 79790579942186610048679940) (lf 16912449643) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4362477615) (lf 123159866687640) (lf 3195179)) (node (lf 30238650327059) (lf 9224227824150620029082) (lf 123710025179345) (lf 3441009)) (node (lf 1318945) (lf 1441187618913386528) (lf 1135037413930401964) (lf 15771861020)) (node (lf 88859811084653856798556166) (lf 14027432077) (lf 141304358985967) (lf 123157382692916)))) (node (node (node (node (lf 1597575) (lf 117660629778496) (lf 1597575) (lf 1597575)) (lf 97318121824421) (lf 13893165199) (lf 17248821441)) (node (lf 7674566190327676371080) (lf 12550840499) (lf 105181121531399715726917660) (lf 3522881)) (node (lf 10330320810210796666888) (lf 106115557138589) (lf 127558517031076) (lf 10939924496)) (node (lf 88521223381137) (lf 1613893) (lf 1657385143260282928) (lf 11275624488))) (node (node (node (lf 11074183301) (lf 1597547) (lf 11074183301) (lf 11074183301)) (lf 1053944579064430754) (lf 123159329751244) (lf 3383707)) (node (lf 29138736029715) (lf 1499191) (lf 53332690001951) (lf 3473749)) (node (lf 972865490711134344) (lf 69823350956091) (lf 1071984270166999238) (lf 92369177608216)) (node (lf 1368227) (lf 127008023044231) (lf 2097368) (lf 15435874339))) (node (node (node (lf 13355901063) (lf 15772336214) (lf 13355901063) (lf 13355901063)) (lf 12819243183) (lf 122610110881943) (lf 3522847)) (node (lf 99516339626117) (lf 1531963) (lf 9371954918371161194702) (lf 3359079)) (node (lf 85835946946058649289785356) (lf 140200686117047) (lf 1941739) (lf 10940022812)) (node (lf 11611185285) (lf 1695939) (lf 1153060609606910172) (lf 123156577386536))) (node (node (node (lf 84122371432581) (lf 139654889193596) (lf 84122371432581) (lf 84122371432581)) (lf 35737416572945) (lf 14832853147) (lf 3326251)) (node (lf 47832446984199) (lf 35738221977645) (lf 141302345474265) (lf 3539313)) (node (lf 53328528793629) (lf 141300197728433) (lf 7449927727) (lf 1335326)) (node (lf 100616656707719) (lf 15906611405) (lf 140204578824415) (lf 138550545711156)))) (node (node (node (node (lf 1409359877) (lf 15772155968) (lf 1409359877) (lf 1409359877)) (lf 1044928033423917192) (lf 1712209) (lf 3195139)) (node (lf 7674638256168252833928) (lf 12550824083) (lf 139103053766813) (lf 3375433)) (node (lf 1261025489527668744) (lf 139101174472861) (lf 61029808136231) (lf 13087408144)) (node (lf 123705863938193) (lf 112163408068740) (lf 2056403) (lf 12215148598))) (node (node (node (lf 1543577607) (lf 17046683715) (lf 1543577607) (lf 1543577607)) (lf 4094009381) (lf 981902380672499858) (lf 3277079)) (node (lf 29139004497941) (lf 170428463505430) (lf 69825364451415) (lf 3490135)) (node (lf 50029859676187) (lf 69823350956079) (lf 1071983720075411622) (lf 10201096216)) (node (lf 29140078370853) (lf 5436383241) (lf 16980599003) (lf 1925283))) (node (node (node (lf 1677795335) (lf 15033262176) (lf 1677795335) (lf 1677795335)) (lf 11745419407) (lf 999917878962176150) (lf 3227943)) (node (lf 30238247673875) (lf 1414164371881811994) (lf 53332690051153) (lf 3506535)) (node (lf 6936696433977169445004) (lf 864796144299327662) (lf 1941613) (lf 105563585773596)) (node (lf 30239724216359) (lf 1053962173398220994) (lf 1153060608667254972) (lf 138549740404776))) (node (node (lf 756688309476966532) (lf 106114751783081) (lf 16846119067) (lf 3424567)) (node (lf 100615582834823) (lf 68723839311901) (lf 141302345441441) (lf 3391869)) (node (lf 35736342749201) (lf 1153027620231151792) (lf 140203773452495) (lf 12885426206)) (node (lf 127005875364007) (lf 5436465223) (lf 1153061709118423230) (lf 13087719478)))) (node (node (node (node (lf 2483200005) (lf 1597524) (lf 2483200005) (lf 2483200005)) (lf 10994736881380318609442) (lf 663629) (lf 3293443)) (node (lf 12013707411) (lf 1387141674136010772) (lf 139103053652125) (lf 3490121)) (node (lf 119307817394327) (lf 139100905906333) (lf 1612345848116068390) (lf 126453501706256)) (node (lf 123708011454617) (lf 6912925767) (lf 1728691) (lf 1335363))) (node (node (node (lf 4765048839) (lf 15435874388) (lf 4765048839) (lf 4765048839)) (lf 15906250925) (lf 52232641372183) (lf 3473689)) (node (lf 46732801155093) (lf 105015642841255) (lf 69825364353055) (lf 3318163)) (node (lf 120409073885339) (lf 69823216705567) (lf 7047274537) (lf 123155503644696)) (node (lf 99517413531813) (lf 1477237857080344584) (lf 9372081034554964132026) (lf 17046986878))) (node (node (node (lf 22541666230281) (lf 15435915366) (lf 22541666230281) (lf 22541666230281)) (lf 16040452239) (lf 15101272279) (lf 3424553)) (node (lf 47830836387863) (lf 16845873339) (lf 12986944728738600452128) (lf 3285391)) (node (lf 8117414157133615890572) (lf 1441187619047702576) (lf 16980484301) (lf 117658213859356)) (node (lf 56627600613383) (lf 7315628109) (lf 210015244632126) (lf 12080144436))) (node (node (lf 112710479126669) (lf 97318390276241) (lf 68725987057755) (lf 3391803)) (node (lf 118209782145159) (lf 95509714830349899516968988) (lf 9445746397716005126304) (lf 3441023)) (node (lf 53328528777241) (lf 1153027620096835744) (lf 1144045712696983758) (lf 14362001438)) (node (lf 8486285992611741450374) (lf 5302181903) (lf 141304359002337) (lf 126456051843126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b12438c39f0881 0x21d631e88738de6 0x1214088887789ba 0xc641564879817e) (w 0xb1a43dc0cf0396 0x714156487d851a 0xd142f0487f819e 0xd2c1a8822e9103)) (q (w 0x18bc35884468697 0xa9a441c1150c72 0x133422a4885861e 0x222637e86b0910f) (w 0x1b5428f488b8d2e 0x111c446c6b50c52 0x223e1cf853f03ba 0x18e4448c6fd0ce9))) (q (q (w 0x44444ac2b71127 0x220244cc0bf112f 0x1be437b489b896a 0xd0c0eb82b48def) (w 0x19a40dd821f03af 0x186430a861b0ca2 0x14c2309c0010c26 0x39408846158b3a)) (q (w 0x22762b585de8ca3 0xf5c04180850121 0x22862cb85f2913f 0x5640af82dd028d) (w 0x229644486389147 0x1bfc2f048a78886 0xada454c6b30c4e 0x16d42e748ab81da)))) (q (q (q (w 0x31c0668014915b 0x22c637e86fa915f 0x12f4459c8a90885 0x17f445648b581da) (w 0x22e63f787f1116f 0x22ee30586091021 0x22ec42d860f1031 0x192637c8648917b)) (q (w 0x22fe2da86010ba5 0x230630285fd1031 0x2304437860b1035 0x23160cf87809187) (w 0x22fa463c5b50ba5 0x1bf436048c98622 0x1384466c6fb1197 0x23462fe85aa919f))) (q (q (w 0x234e36a86eb0d69 0x1b0c46ac6f90d59 0x236646586b091af 0x7c429944db89b6) (w 0x237636586c891b7 0x238627088df8d1a 0x237426f48e386c6 0x16d42e848e58e06)) (q (w 0x23a619a85e091cf 0x231a475c6fd0d0d 0x224434348ed8bfe 0x23c61b282b511df) (w 0xad2479c27d045d 0x1bf437148f58cea 0x138247cc6cf11ef 0x1afc35348fb8d82))))) (q (q (q (q (w 0x23f610f83c50cda 0xa9a47fc1ef0591 0xffc22049018522 0x240e0df82ac87ff) (w 0x19ba482c3110ba5 0x174a337c21f0c46 0x16e41174907863a 0x242e19583649213)) (q (w 0x24363ae80cb0fc5 0xd92487c28d054d 0x8ba488c4e111be 0x1be433849138476) (w 0x245e46b84e2922b 0xb2a48cc31d054d 0xd4c117491b83d6 0x23ae47586fa923b))) (q (q (w 0x17f42d6491f86ca 0x248e24287469243 0x24960d681af042d 0xb22493c6fd0d9d) (w 0x16dc23c49298b3e 0x24b624b83d69257 0x1bea336c66d043d 0x127448348f791ee)) (q (w 0x10d409e8478925f 0x10d6475889c827b 0x1b0431786b10885 0x24ce06581309263) (w 0x1dec00a49358322 0x3e407a877b8ede 0xb243cb49378efe 0x246249cc1af0362)))) (q (q (q (w 0x3cc00a4919851a 0x24ee41c880701ee 0x23c249ec8ef06c1 0x17f4429833504e2) (w 0x6d42ab850c927f 0x250e0c184de9283 0x142a159c8ef0565 0x251621783e107ca)) (q (w 0x250610389410b25 0x23c247ac62f11e9 0xcd415a48f1866a 0x9541268374928f) (w 0x2034302884686eb 0xcd449e82b49293 0x197c3798688927b 0x25361f585669297))) (q (q (w 0xbe439a860b0e8d 0x5ec39442f985e2 0x18ac35b8440929f 0xcd425682b50cf6) (w 0x254e37986b292a3 0x255e22089558dfe 0xd924acc5290b61 0x25760bd895b8672)) (q (w 0x1ba44a0495f8e52 0x1a2c31386290cbe 0x1bcc34d49418d12 0xf044b1c6c512c3) (w 0x18c4b3c4e112cb 0x16d42f94969831a 0x19de379867692d7 0x178415a896d8dfe)))))) (q (q (q (q (q (w 0x25c6031870692df 0x142c28782450acd 0x8fc122821a92e7 0xc6c11749758ace) (w 0x25e6379865e92ef 0x25f6103897b8dce 0x143c2ab81b50b26 0xc244bb497f8a16)) (q (w 0x1ca24c0c2a712ef 0x237427049838672 0x16842f482c6930b 0x232c33a4987852a) (w 0xccc25782bd09c2 0x19d415c42bd82f6 0xa3415448cb8c5e 0x262e25684409313))) (q (q (w 0x1cec4c6c5a30e8d 0x1ab437c8698931f 0x264e23385b09323 0x265629484d5087a) (w 0xa24107823f0a19 0x24f2107c24d0516 0x125c0bd872705f2 0xa3c23c87310e52)) (q (w 0x9fc399822f05ca 0x1d140ea81af03e2 0x17f43a4860b0e6a 0x14ac21885b70b42) (w 0x25044af428b849a 0x83c145872f05f3 0x1cd429481d504c6 0x108c2fe87490c16)))) (q (q (q (w 0x83e29589950e7a 0xa2e13881d505f1 0x172c00a813d0105 0x143c28581c90386) (w 0xf041c780530122 0x16dc1cc83890776 0x4f447a8696827b 0x1cbc0f88733066a)) (q (w 0x1440ea81af0516 0x4f6211852b0a52 0x7540f888f10e65 0xbe625a87288517) (w 0x634145872f12d2 0x83c09e870704ea 0x1d2430587350732 0xea41eb84230bfa))) (q (q (w 0x265439e83890e8a 0x83e17c84e0827b 0x253c10788f50d81 0x1cbc0f88733066a) (w 0x1cd40ea813d0a82 0x108c2fe87490c16 0xe3c2af850a827b 0xa2e2af850c841f)) (q (w 0xbe629484490b61 0x23d614b85b90b41 0xe540e18015045e 0x25062af850b0a1a) (w 0x1440d7838903da 0x257e294852b0e8a 0x1c1c393807f011d 0x59c0c6818500a6))))) (q (q (q (q (w 0xa924b4c3650416 0x260c4b44997839a 0x189c31586890cc6 0x9c41dd869b0d3e) (w 0xbe44af872f0a82 0x7541cc813d041e 0x265439e852b0a52 0x17f43a4860b0e6a)) (q (w 0x14a426a89450846 0x265439e83a90a56 0xc2c18f822e827b 0xbe624f892c841f) (w 0x14409e82570111 0x4f64ca873d0752 0x1384185c8cd0bc1 0x1882496c339096a))) (q (q (w 0x8fc4a646218c46 0x71c286821b0a1e 0x253606480148c47 0x13624afc2930b41) (w 0x12d44b4c70311ba 0x4f44c749839136 0x265636586b6827b 0x54480c0c91201)) (q (w 0x32448c499990fe 0x2676149822e9337 0x1cc24cfc0cf1231 0x23a439949a190fa) (w 0x189c2d086ff051a 0x133c35984710b6e 0x1d24251843d0882 0x189e22685b0899f)))) (q (q (q (w 0x17f439a84cf0e7a 0x168c39887470c16 0x4f420583990b4e 0x1cec295852909aa) (w 0x133e2db85a0827b 0x16e41eb8565045d 0x83c2eb85d30b6e 0x169c39d46b385f2)) (q (w 0x26962d1873a9347 0x16b24d3c38f0a1d 0x4f609e89a98a52 0x25be25a834512dd) (w 0x1c524d5c8df06c1 0x108c27149ad812a 0x26c62d287e2935f 0x19ec31586b70889))) (q (q (w 0x19ec15c49b38576 0x168235bc6b70c56 0x16f411749b585c2 0x26e631686a0936f) (w 0x198c4ddc6cb0d3d 0x108c10583c1137b 0x190a4dfc2710a82 0x270608b86438c5a)) (q (w 0x1d4a4e1c42909c1 0x186400049c58172 0x9341bb46198c36 0x9341bd461b84aa) (w 0x267416349c784aa 0xa924cec1af03ee 0x21cc32f49c9851a 0xa4c17185a08cbf))))))) (q (q (q (q (q (q (w 0x7dc0d7822f133a 0x272e316866490e7 0x5233ec62d0cf9 0x7b411749cd8522) (w 0x108c2a083c0939f 0x19ca4e9c06513a3 0x7444e6462d8c5a 0x2722339c2ad054e)) (q (w 0x21cc1b589d5839a 0xfac1cb436b90fa 0x188c286850f0052 0x26fc3ee49d7838e) (w 0xa5c2d049d980ca 0x108c1dd49db8b7a 0x19a6334821e93bb 0xf124efc065077d))) (q (q (w 0xc0411746a38d46 0xc64183822e93c3 0xa9c0e289cc93c7 0x1bac37449cd855a) (w 0x164c4f2c6c70dd3 0x1944df49e789c6 0xe5c014897493d3 0x27ae286850f07d6)) (q (w 0x70c00a89db045d 0x16c422489eb0392 0x230c4f487d703da 0xe24434886f0b5a) (w 0x1440ea81af0732 0x23d24edc52b0a52 0x70c00a822f0866 0x169c3f848f58392)))) (q (q (q (w 0x10c42d0828f13d7 0x15842af822f07ae 0x7b447a850d0b8a 0x17f443689e90fb2) (w 0x6bc1cc83891186 0x14ac294805103aa 0x18ea4edc9db0752 0xe5a31dc6710df2)) (q (w 0x276c2d646718066 0x272c10449db8a52 0x1942a089d10d42 0xbc15349ed8f8a) (w 0x27c625a877093df 0x19d431786c109c2 0x7543e18335056a 0x27d6013807693e7))) (q (q (w 0x5414a8359058d 0x21cc1128389039e 0x27a43ea89f303ee 0x6bc1cc89ed0316) (w 0x182c0da85d903aa 0x16c422884490846 0x4f42d189db1352 0x27ce02885290a56)) (q (w 0x142a4fbc241054d 0x23d41e6854f072e 0x14a402881af0712 0x27cc0e481ed0a56) (w 0x3741a2889891eb 0x27ce30585ac9133 0x27e63178675128d 0x171e15285c70b41))))) (q (q (q (q (w 0xc6c49e8803045d 0x27ee0ea81af05d2 0x27f64e680310a1d 0x1440d7838913f6) (w 0x8bc13f871493ff 0x86c4ff881700c2 0xef24ffc1af00a6 0x18a434e8423134e)) (q (w 0x27fc1dec1170c7e 0xc6c4fe49a78732 0x27f61c48817045e 0x27ec4d380ab1399) (w 0x1440d7838913fa 0x1d5c43d822e934f 0x269c0c5817f102e 0x171c148828f002a))) (q (q (w 0x269e02881af0712 0x62c4fdc1750eed 0x27fe375869c93fb 0x2fc4e24a018c7e) (w 0x280e0538298938b 0x8ba502c5c50a19 0x158423c85a105ca 0x14341eb85cb0b8a)) (q (w 0x7b41c480511282 0x25060d785290a56 0x200c3f688990f0d 0x7b44d389fd1282) (w 0x2506294852b03e2 0x25024d3ca01022d 0xea42d8844d0892 0x1f724a0c52913e6)))) (q (q (q (w 0x27e43604a078b4e 0x1f6a4fcc18b09c2 0x23d44a04a098b4e 0x250609e85a313b6) (w 0x16b248bc9170875 0x27e24a0c5291282 0x108c1cc89e913e2 0xef405582ac9417)) (q (w 0x28361cc831d13f6 0x35c070833d0c25 0x2fc0dc8113056a 0x82c1358a0d13b2) (w 0x18ac33a863f0cc6 0x1a7434f862f0c52 0x150403289d10d2e 0x202440a87c513da))) (q (q (w 0x184e1cc8a0b0f32 0x27663f989e90f85 0xe3c31286ad0875 0x2e4271850f0d86) (w 0x62c4f48751090e 0x2e41de46258846 0x1f143ab806502fe 0xe640ea86130c4a)) (q (w 0xbe42b085d48d5b 0xd9217cc3890faa 0x281417c49ed8d12 0x16c4228844910e6) (w 0x83c1c483a90d66 0x14a4295862503ee 0x7544f481af0faa 0x184c4ec42f98732)))))) (q (q (q (q (q (w 0x7541cc862505f2 0x276217cc52b0a52 0x184e1cc81d50d5a 0xa4016842f012d) (w 0x1c54287828b072e 0x82c0b3818904c6 0x13541c480bf077a 0x1a7c31586630a82)) (q (w 0xe643e2806513a2 0x16c422485c6877b 0xef43ee828d0b5a 0x14a40ea82f90c26) (w 0x168c4ed83a90a56 0xbe64a088f5027a 0xef603280610e21 0x171e03289a713a1))) (q (q (w 0xbe629489f305f1 0x45c309c87509c5 0x1ab62b0850c8c4b 0x1d5a359c0dd0575) (w 0x45247ac18b02fe 0x269e15d89419126 0x1fba4ecc9d703f9 0xe244eb4a058b4e)) (q (w 0x1e22506c8691417 0x1fbc40289db1132 0x283e0ba87889133 0x14a42958a0d1132) (w 0x28361a286b29133 0x1a5c31786750f12 0x22643eb806513a2 0x20144ed81d50732)))) (q (q (q (w 0x2fc50781169133 0xc344e449db80ca 0x112443989db0fde 0x8240da85b108a2) (w 0x18a4315863f0cc6 0x274440c869d0d3e 0x1f5c4f4854100ca 0xbe4434889903e2)) (q (w 0x14a40ea83990b46 0x111217cc13d0a56 0xbc4a646298d6e 0xa344f189c9054e) (w 0x14a426a89928c57 0x1bac33042f985f2 0x111234ec63f0cc3 0x19460728651114a))) (q (q (w 0x261a35bc48709b9 0xbc00a80a1013a 0x226614689c9054e 0x26da4a6c32b10f9) (w 0x7dc31549878aaa 0x38408a462b835e 0x276e379863c936f 0x284e0888a118d12)) (q (w 0x28563aa89510ed5 0x17d250bc3330575 0x169c3f24a198b6a 0x287624387549437) (w 0x45a50fc0df0ee9 0x1ac44c54a2180b6 0x288e27086c10c5e 0xe640f889e90f95))))) (q (q (q (q (w 0x26a4305880d03aa 0x1df2512c13d05f2 0x108c4fc8a27896a 0x20344238a250ff2) (w 0x182c17c813d03aa 0x288a4fcc9a90bfa 0x17144af4a238846 0x25dc4e64a25845e)) (q (w 0x2602514c1af03da 0x26060d781fd051a 0x452515c0650229 0xe644f44a2d9422) (w 0x1f2a4f4c13d03aa 0x14a41c489e913ae 0x27e417c88430a56 0x7b44f1899893d3))) (q (q (w 0x1a5c4e94999835e 0xbe40f687cb0732 0x226c3be413d827a 0x252409e862f0df6) (w 0x7dc3fc89a913d2 0x210c4eb413d85f2 0x18bc1b581fc8c5f 0xe2441d84510892)) (q (w 0x210c2958051035e 0x27a440685290b62 0x4f417c89f91352 0xdae21e8466827b) (w 0x14a426a85b1027a 0xbe44fc88451362 0xbe62d28844827b 0xec2317c0dd1195)))) (q (q (q (w 0x27a602886fb8712 0x27e622388d909c1 0x17a42df4a2f895a 0x155443982c7044a) (w 0x1dca439c5990b2e 0x27043664a31895e 0x28ce46f84e29383 0xe3c4bf4a3586ca)) (q (w 0x1f0413885410776 0x1f6c37e81f10d2e 0x262c21189510d62 0x182c2fe87dd0fe2) (w 0xe640ea87ef0fca 0x14a42d884630a56 0x59c2704a37827a 0x1bf438986c1012a))) (q (q (w 0x26fc358805300c6 0x12b43e1898b0846 0x3b415e4a3992a2 0x28e440384230f16) (w 0x2540b3893e857b 0x26fc02980630e36 0x118c15e87cd0ff6 0x59c4d642bd8bfa)) (q (w 0x2744270805300c6 0x1ac437e86970d82 0x203c4c584ad0846 0x7dc15e88c30f8a) (w 0x182c5148981049a 0x10141e9839903aa 0x16c423183b1081e 0x1440d788af0a52)))))))) (q (q (q (q (q (q (q (w 0xdd215ec389027a 0x275c3b481fd061e 0x1364270848702ce 0x262c35886fd0d82) (w 0x6bc4618819095a 0x252358c423108a 0xc94391893f831e 0x26fc339805300c6)) (q (w 0x1f5c1108229049a 0x6bc45781d503fa 0xe6435889d706b6 0x14ac29480510712) (w 0x3cc21b46b1827a 0xb6416f887d0b42 0x26241538241045e 0x2144358828d03ee))) (q (q (w 0x103c51b88af057a 0xec41e983d1080a 0xe240d785b108c6 0x4f4295852900a2) (w 0x27e215ec5290b5a 0x12b451146b18846 0x275e2d38844935b 0x14a4511c4630b61)) (q (w 0x169c15e4a29827a 0x28e6037808e946f 0x143435684371449 0x28961cb8033000a) (w 0xa4c00284370b41 0x17142b0822f03a6 0x26fa51dc50b0a1e 0x289451d4a3d80c6)))) (q (q (q (w 0xf1c1e88a37108a 0xe240d78a290762 0x7c40fb829b00a2 0x16b4294852b057a) (w 0x288c1d84a258a52 0x1441c48a2507a6 0x1972512c13d0a52 0x28ee33a8a378dfa)) (q (w 0x28fe3e189510f99 0x25444d6817b0ee9 0x1dfa4d6c39903aa 0x1cc04a4a4182f6) (w 0xd9413182750e36 0x63c38d4a419482 0xd9417882750ebe 0x1a1c5208167127a))) (q (q (w 0xcd44a386750dfa 0x103c20289ad0ff6 0x75402883890762 0x28a451282bd027a) (w 0xbc419c88e28ceb 0x59c0c78a150eea 0x14c0318713012a 0x12b44a889bf0846)) (q (w 0xe5a49ec2710bb2 0x1c6c048897f005a 0x26fc2a0805300c6 0xe64138893d0846) (w 0x103c20283c70712 0x19d40fe8a3f049a 0x14a41cc81af03aa 0x289415e813d0a56))))) (q (q (q (q (w 0x1441c48a290762 0x24f62d3880c8ceb 0x3b43bb497f8c16 0x22d61a288b4935b) (w 0x14a433a897f0b59 0x169c4234675857a 0x16b42fe82bd12ff 0x20ea33ac5290cea)) (q (w 0x275c15e4a158b4e 0xccc15a42bd8cea 0x289606986288ceb 0xaf246cc8d909b1) (w 0x95c0464a3f8b4a 0x28e603d8a389483 0x16f40fe83530bf5 0xd9a2dec1af0452))) (q (q (w 0x138c36486cb0d1a 0x290e13783668d93 0x27e2522c5a30579 0x168c3f149f981da) (w 0x28fe51f82bd148f 0xc924f0c30d13c1 0x262444c85bd0482 0xe240d7862b03e2)) (q (w 0x1814296852b00a2 0x22660e882a88c57 0x28bc524c0ed0ef9 0x1fe40fe837502ce) (w 0xe644e682a7051a 0xe2402881af115e 0x1fe44c1877c86eb 0x8bc3ae81f7091a)))) (q (q (q (w 0xdd4186830f0602 0x20ec4a4880d0846 0xf4c15e81af148a 0xe2409e8a3f0762) (w 0x24fa1bac0511452 0x28f44df871900a6 0x9340f683250f96 0xd6c0ea82210452)) (q (w 0x184431589d8927f 0x102c45784d50a56 0x1014207893f06b6 0xf4c1cc82bd0b82) (w 0x14451483890762 0x14a409e81af147e 0x6bc339437586ea 0x19cc2d183748ce7))) (q (q (w 0x28fc09e81af115e 0x4f615e838900a2 0xaf619182250651 0x143209ec13d1351) (w 0xf1c2b389730ce2 0x11942d543238762 0xdd62d287e68653 0x25ca159c2b306c9)) (q (w 0xefc1d8838f078e 0x19c61c4839908be 0x217430485a510dd 0x1432339c9a9027a) (w 0x24fe28788af87d6 0xefa4e6c4650b61 0x168c43749d9937a 0x19944dc86709453)))))) (q (q (q (q (q (w 0x9c403285410416 0x5f4328466590da 0x2664403876b0172 0x211c33287d903e2) (w 0x1d244ac845f10a6 0x75433987f1139a 0x14a402883890732 0x206c304886d0a56)) (q (w 0x26a409e885d0c1e 0x19c64bd820a8ccb 0x1c7421380630b26 0x14342ab823f0122) (w 0xa4016822f0066 0x103c4b985bd072e 0x15041e3840b080a 0x7dc2d884630762))) (q (q (w 0x1441c481af03aa 0x2164296852b0a52 0x204413882030bfa 0x1994301813d0c0a) (w 0x118c191440f9352 0x7f411085b10712 0x14a402881af081e 0x80c2fe88590a56)) (q (w 0x26a43328603027a 0x14ac29489728647 0xe3c1e385fd10b2 0x198c365869f077e) (w 0x204413880650416 0xc8c39f85410c0a 0x180c09e81d50732 0x21ca207c9a90cca)))) (q (q (q (w 0x14b429585fb0b76 0x16f64d486650bfa 0x16f4313840f13d1 0x21222dec0d30a52) (w 0x1e042d080df0892 0x16f42f482bf0b62 0xc8c39f852b0a52 0x4f44d486650c06)) (q (w 0x1f9c05f883c857f 0x18f408880ab0c56 0x5cc1b286890de6 0x17f419585ed0f02) (w 0x1814408827110b2 0x199430183230e7e 0xafe15f813d1352 0x216a2deca1306cd))) (q (q (w 0x180c2fe85e98b4a 0x189e09e89a90cca 0x21f42d884510761 0xe2415f86270fce) (w 0x1994301852900a2 0xafe207813d1352 0x142c4fa83f30121 0x109c38e89730a1e)) (q (w 0xefc1e0838f082e 0x82c33186cb0d3e 0x14a41cc80650a82 0x1cfc13888590a56) (w 0x7f412b824d0646 0x17f43028811057e 0x1440d7820303aa 0x4f44d486650c06))))) (q (q (q (q (w 0xbdc0be8366857f 0x14ac2948a0a8647 0xafc3e785fd10b2 0x4f44d486650c06) (w 0x180c2fe885b06ea 0xafe09e89a90cca 0xdd625e83390bc1 0x1aca1d8c0ed1365)) (q (w 0x45a207c0dd1282 0x1942a0820b0d3a 0x189e1d484668a57 0x1504315c0650415) (w 0x4400681028c7b 0xde413d89e08ccb 0x2e43aa467386fa 0x174428482a48d67))) (q (q (w 0x250604e80d090e7 0x17441bc85610695 0xd2a4acc5b50622 0x25ee1bc837f0502) (w 0xa924ccc45f0b5d 0x8fc2e885990476 0x26e62b585dc9353 0x17744f4c8f70b21)) (q (w 0x282e37986fe93eb 0xa12509c9550bc9 0x28be1278359044a 0x28f6110822506b1) (w 0x28fe2a185050a65 0x291600280030205 0xde4129823d050d 0x26441e14a4b86fa)))) (q (q (q (w 0x293630789989323 0x2722527c4c508a9 0x11524f7c28d13de 0x1b5a528c4310982) (w 0x150c2d64a538d96 0x8ba52bc60f14ab 0x1112181c3030626 0x1a7a189c52111a6)) (q (w 0x37c3bb469f94a6 0xf04500810e94a7 0x13c02882c8821f 0x296620685829403) (w 0x14c252dc88b077d 0x1bcc3734a5d8a0a 0xb1c12a81fe94bf 0x1642530c59f1252))) (q (q (w 0x75428d4a638dc6 0x299e021812e94cb 0x33409880270551 0x29ae25e888094d3) (w 0x1b4c37986ff0bc9 0xdfc1a683028bcb 0x179428d430386fa 0x282e50586d294db)) (q (w 0x24e236ac6eb0da9 0x125427e46eb81f6 0x28dc3674a6f8982 0x93407b81fe8d9f) (w 0x28de16282c7035e 0xd3c2fa85270589 0x4bc012812a94e3 0x29d62a185b094e7))))))) (q (q (q (q (q (q (w 0x29d253bc0cb0559 0x297c34d4a7988ca 0x109c1e185930d37 0x9341be4a5f80c6) (w 0x29f62cc82a694f7 0x8ba53fc1f70589 0x25542214a818692 0x2a0e1a782c492ab)) (q (w 0x2a1601280270559 0x20fa543c461025d 0x93c4894a898ad6 0x2a2e02285329227) (w 0xa9c156828f1225 0x16741524a8d86fe 0x2a4621383c2951f 0x17d2549c59d0551))) (q (q (w 0x18840004a9584a6 0x2a5e03183c28c43 0x2a661a68a7b0589 0x26ca54dc1fb0591) (w 0xe7c2904a9d873e 0x2a8616c8358953f 0xc9248ec3551239 0x9641624aa38452)) (q (w 0x16d41aa85f5154b 0x21f412a82c8954f 0x23ac2f14aa9851a 0x2ab62b583631557) (w 0x2abe2dc8aa9045d 0x15ac2c8869b0781 0x2aa45504ab1884e 0x27dc1544aa190fa)))) (q (q (q (w 0x2ace263845693ef 0x2ab625e83391559 0x2ad60ea832b0595 0x226255bc56b0b15) (w 0x1a443474ab9819a 0x2aee48e887c8d1f 0x2af625e895506e9 0xa9a55fc23b0509)) (q (w 0x1c1a550c28d1542 0xd3c43e4ac184e6 0x15ac1cf83129587 0xa3455389768627) (w 0x2b1e4c385f4958b 0x1c8a564c60f0b5d 0x9cc38c4acb84e6 0x10c024808c959b))) (q (q (w 0x2b4602682c4959f 0x1baa369c6f30da5 0xc1411746f3855e 0x12f43b94ad3862a) (w 0x2b4c1298a1895ab 0x2b662cc85f495af 0x27d6139842713e9 0x193a56dc2730e29)) (q (w 0xbdc3aa464f8d22 0xce448f4add900a 0x1654288437586ea 0x153c2e8491f8b9e) (w 0xde41538a8d0b32 0x3b43ff4a8d8622 0xa440824adf8f06 0x6c414c4105851a))))) (q (q (q (q (w 0x16fe2aa85be8533 0x16022bfc5510afd 0xe241d945818aa2 0x10de1c584368767) (w 0x7f21cbc387072d 0x6bc10041fd835e 0x7fe0d781fe8403 0x160a1dac3890769)) (q (w 0x153c2b345838aa2 0x74e0d681d28acf 0x244a172c2e51405 0x154452c4913835a) (w 0x221606588849407 0x7922aec54b0ab9 0x6ac0f441e58356 0x79e0d581e683d3))) (q (q (w 0x15d21d3c385074d 0x6a40dd45758a9a 0x6f60d481bc8377 0x28e249dc7bf1275) (w 0xc6c4d44a39831e 0x25d62a789749353 0x297a1ffc4bb07fd 0xdbc56b4a5984e6)) (q (w 0xc4e29d831294bf 0x227a558c53b1561 0x187c000489f801e 0x185e30b80008c3f) (w 0x87a000c61d0001 0x19ac10f461d8cce 0xb5e33f82d6843f 0xf12333c6a50789)))) (q (q (q (w 0x1aa41e2466b8d4e 0x1bf43558402878b 0xb5e37c82d68807 0x1932320c6cb0c81) (w 0x1a44325464d8d96 0x185e37a86168c97 0x194a30ec6f50c39 0x1bc432b46538de2)) (q (w 0x19fe37886928caf 0x87a000c6df0001 0x1b7c333421f8dbe 0x18ce35f86328ccf) (w 0x1af2323c6bf0c8d 0x1afc30f46918d7e 0x19ae35f866a8c3f 0x5232dc6850cb5))) (q (q (w 0xf3c00a46859062 0xe2e1c58014879f 0x521c3c3870029 0x20bc00a46938f3a) (w 0xe061c080148d4b 0x521c4c3890029 0xf2400a438d871a 0xf561ea80148793)) (q (w 0x52353c7c90029 0x202c00a46a9903e 0x1af641a80148d57 0x5235fc8390029) (w 0x1fdc00a46cb9046 0x1bc641580148dbf 0x5237ac7390029 0x1f8400a46f9904e)))))) (q (q (q (q (q (w 0x1c5e38b80148dfb 0xf5a00ac75b0029 0x1e841eb40138026 0x2600483d68e73) (w 0x1ce2007c00f07ad 0x1edc34243d78f6e 0xb960d882e48d0b 0x1a92349c1a70d25)) (q (w 0x1e7c1c046a58f6a 0xe360d9838c8703 0x1aa2353c78f0d4d 0x1e6c35546a98f4a) (w 0x1af63dd86bc8d57 0x1b2a35fc7bf0d7d 0x1e5c36f46cb8f52 0x1bc63d886f08dbf))) (q (q (w 0x1be237ac72d0de9 0x1e4c37e46f98f5a 0x1c3e38787168dfb 0xb2a00ac74f0029) (w 0x5ec4964717933a 0x1d6e2a08a588e73 0x188a1b4c36914bd 0x18044ac46238a92)) (q (w 0x1e86001889e8f3b 0x1ede07b80f30d55 0x1f2617882f30ed1 0x1f8607b80f3070d) (w 0xada3fbc3331155 0x207e382880b8cfa 0x208e26184c9001d 0x209e0e382910551)))) (q (q (q (w 0x1fa2415c91d058d 0x9741ab482f873e 0x20c62da896b0bee 0xaa241ac56b0fd1) (w 0xdf241cc28d038a 0xd46569836906a2 0xde413d82811501 0xd341be436986fe)) (q (w 0xda4569827b113f 0xd461a8837886d3 0x81a496cacf0591 0x15a42ef49599296) (w 0x29660c589ae933b 0x297e127825b0119 0x2422540c4230785 0x24262eb85d3047e))) (q (q (w 0x8ba567c5b50bed 0x1862140c28104f6 0x129c2f04ad781ae 0x107421083c495c3) (w 0x2b9606486a895c7 0x1162573c5990ba9 0x12a426e4ae98b2e 0x454158820a95d7)) (q (w 0x15a425185f28563 0x16442ed84e095db 0x2bbe13883668bb7 0x2bc62a5854d0b15) (w 0x2bce0d581a9040d 0xac257ac6430ddd 0x176a158c9cb0c86 0x18da2edc6cd0dde))))) (q (q (q (q (w 0x1572078c0f10002 0xf1231bc66b0db6 0x233426e46db8962 0x11f42538ae115ef) (w 0x2be606b82b695c3 0x2bee23e84a709b9 0x442575c47d15d5 0x2afa06ac0b101aa)) (q (w 0x87c3404afd84a6 0x431a421f85fa 0xbf60ee851e8003 0x18d61a284b50bc5) (w 0x187a340c3ef0ba5 0x4c3554aff815a 0x1afa580c009001e 0x2c0e4368009001e))) (q (q (w 0x1622582c601159d 0x10842714b078aae 0x2c2619f85e08843 0x2c2e02a80db0229) (w 0x2c362a5854d0b11 0x272256bc0e115ad 0x6543854b0f836a 0x2c4e30088e69623)) (q (w 0x6bc2a8825912ed 0x3fc07e86bc962b 0x6ac0d48208962f 0x600080c49633) (w 0x16602c80bd022d 0x3161fe84010a31 0xff6188830f0ed1 0x82258dc311121d)))) (q (q (q (w 0xc444e44b1d80ca 0x2c40568490963f 0x1a8c33386190d76 0x2c862cc85d2815b) (w 0x15342ee4b238556 0x2c9e1748360964b 0xf02594c5570b9d 0x2640004b2b80ca)) (q (w 0x2cb601983868003 0x26da597c1f70599 0x1a7410649b780aa 0x6b45964b31822e) (w 0x2c0640b8b00965b 0x1b2a599c0dd0571 0x213c0098009001e 0x13844b183c2966b))) (q (q (w 0xd944a5820a92c7 0x2cde2ca85fa9297 0x138a59cc68f06c1 0x284408b496592ca) (w 0x2cf645885e29677 0xada555caab06c9 0x27fc1e14b3f9122 0x7741044b418c7e)) (q (w 0x2d162b485dc9687 0x28325a3c39908b5 0x224e06e81151126 0x226e506896d1135) (w 0x21ba506caf70bc1 0x186257bc789096a 0x2c2e58580d500b2 0x19aa5a4c38f077d))))))))) (q (q (q (q (q (q (q (q (w 0x2c0a335c4b1094e 0x1b02581c86d0026 0xccc2074b3d967a 0x2d2e2fe88e6881f) (w 0x82c34ec69d0229 0x1a3c1588364969b 0x9c427086cd169f 0x2d4e24284dc96a3)) (q (w 0x2d560d881ad0549 0x1382317c62f0c71 0x2d6608b8b5790ea 0x2d525adc4851009) (w 0x1a1a5aec74f061e 0x133c1eb4b5f967e 0x2d861c683890362 0x7f259fc335167d))) (q (q (w 0x2d8e299852f04b2 0xd924f6c9db13d9 0x2d9619a8b3f0d0e 0x252a5b3c1dd0565) (w 0x22c42ef4b6983ba 0x2db612e858096d7 0x2d2a5b7cacf12d6 0x10d41b246818d02)) (q (w 0x121c483875496e3 0x23342ee4b7388f6 0x2dde2b58b7589ba 0x12d45bcc3391555) (w 0x2df606e877e96f7 0x160a5bfca3b0411 0x15c1d34b818812 0x13825c1c3c30776)))) (q (q (q (w 0xfdc28c40c5818a 0xeea062c0c507f6 0x24a1fdc3850706 0x1382011c0950046) (w 0x7ac1624b858966 0x2e262658454970f 0x146a50bc0dd142d 0xafc2984b8b8ad2)) (q (w 0x2e3e2ec8b8d8a5e 0x14945c8c40d0765 0x2e4e23185ae8a4b 0xb2a35bc1850d6d) (w 0x32c1534b9581a6 0x2e6630485ae972f 0x16825cdc6030b5d 0x11945cc4b9d886e))) (q (q (w 0xd461a78350973f 0x2ac25d0c6e90b11 0x10c5454ab1873e 0x2e8e2328b9a9517) (w 0x4b25d2c6050b5d 0x13725d3c2c90086 0x3ec22b49319262 0xd4630083509753)) (q (w 0x14412c852d03fd 0x2eae3008a188a5b 0x16ba5d6c06f0261 0x22244384baf8c16) (w 0x3ec49484589763 0x115c20583b29767 0x178a5dac43308b2 0xce425a8bb78ad6))))) (q (q (q (q (w 0x16444f284e29773 0x1a407c812e9777 0x4ac0208130977b 0x4c41b882ac977f) (w 0x14625e0c0290066 0x2bb61cf887115da 0x14c25e1c5090ba1 0x284a5e2c52f027a)) (q (w 0x2f1e4388a138ad6 0x2f260bd84af09c1 0x2f2e2a185050a15 0x2a925e6c38f0aae) (w 0x7ec51f4aa584ba 0xa34568887c979f 0x2f46505851a95a3 0x2a0a5e9c5270b01))) (q (q (w 0x2b660fb857915b2 0x1a9a5eac04d03fd 0xb1c162809d009a 0x150c2828bc497af) (w 0xe6c1ff840297b3 0x14621ffc8890ae2 0x23dc2c4440391a6 0x261a47bc56b1372)) (q (w 0x24742fc85f7154a 0x2f76067889897b7 0x17da4cbc30d132d 0x22242224bdf8c0a) (w 0x2f8e34b83c097c3 0xda25f2ca0b0bbd 0xc644ea43698342 0x2fa60d582b497cf)))) (q (q (q (w 0x16825f5c0e50889 0x168c40e4bed8a0a 0x2fc62d1883297df 0x4425f9c17f09c5) (w 0x10bc0484bf58c86 0x2fe605b811097ef 0xd925fdc18b0221 0x121c21d4bfd8666)) (q (w 0xcd44544bff8172 0x15a45ec48a9895a 0x1c0c41485e31803 0x1ada601c995178e) (w 0x202c35c46b7895a 0x12bc0b78930980b 0xab2604c0ed180f 0x2044514c0b838e))) (q (q (w 0x5160c881448103 0x175a606c24503a5 0xe1417e4c0f862e 0x304e18b85d29823) (w 0xc542e84c158c02 0x24ba60bc5610b6a 0x2f9428c4c198b6a 0x15845a54be58ad6)) (q (w 0x3076304892e9837 0x140260fc5390b59 0x15242d94c218856 0x115c20584589847) (w 0x235e46b8bfe984b 0x2b3a613c5490f8d 0x23545ff4c298bfa 0x30b630285ac9857)))))) (q (q (q (q (q (w 0xd82608c53f1821 0x9bc1b24c2f96be 0x119430785b29863 0x30ce30185aa8b67) (w 0x2f9261ac4650b5d 0x29d44144be5870a 0x30e63078c34986f 0x1f1a61dcbef1065)) (q (w 0x150c2d549df93be 0x30fe29c85b0987b 0x310622a804f08ad 0x27761c1838513b9) (w 0x2e621d5c3ab08b5 0x5ec1b24c4388be 0x179428c4c458666 0x1f7c2d3881c8bcb))) (q (q (w 0x31261cb850e988f 0x13422c4c4b8516 0xefc4458bea989b 0x31462a485ac989f) (w 0x314e2f98b6d0bed 0x25425f2cc3f17c9 0xb742e9495183ba 0x315618a85d2987f)) (q (w 0x310261fcc3f0285 0x5f41b04c578b2e 0x316e0b9836098b3 0x3e41d54c5d8666) (w 0x317e282850e8757 0x11e2630c4c11255 0x164223cc4c30b76 0x159a631c275084e)))) (q (q (q (w 0x2f9461b4c65848e 0x183c41b8809066a 0x2f963fa85af0c06 0x16c261bc4311881) (w 0x26ec1fd4c678a8e 0x14ec28c8c698dae 0x31b64b0868898d7 0x16b429c854913bd)) (q (w 0x1ad44ff8c3b0c12 0x1194410873717d6 0xe0c1c28be508be 0x31a460849df8fea) (w 0x14e43fa85431052 0x309c4ef88250846 0x9c42c84be58b5a 0xe1460184409823))) (q (q (w 0x222c1fd4c03895a 0x309e21188710a76 0x31aa61dc9270a3d 0x177a634c3850ad6) (w 0x30043fa8c6b866a 0x20241fd86971162 0x108c63488290c16 0x17f441b89df104a)) (q (w 0xfee5f28bef1066 0xe5c2e680310559 0x71c287850d0516 0x1fd646785e28517) (w 0x1f1c282828b188d 0x20a41fd85390a82 0x17f441b842318d2 0x277c4128bef1066))))) (q (q (q (q (w 0x26745ec43fb97ca 0x277e25184e0933b 0x17ca5f2c18506c1 0xecc22a45f3881a) (w 0x644065815a97df 0x31a62188456988f 0x166c2878c0d0a15 0x31be2578778981b)) (q (w 0x309a638c1f1042d 0x17f44128837095a 0x3dc5d34c73973e 0x16bc6398bf0974f) (w 0x9c42b58aaa97e3 0xdb42f68809106e 0x4bc16581670656 0x102c1d9804500a2))) (q (q (w 0x1f1c22c84570946 0x20261fd80fb1052 0x128c41b856b0bc9 0xb1c22d832b0bda) (w 0x2024530859f1402 0x20745f8882101f6 0x152453a85af1052 0x14e41fd879f070a)) (q (w 0x242c16645e58b62 0x14140e4850e98e7 0x14e42a088290f8e 0x209425789dd184e) (w 0x111435a89ff08ca 0x20842f280d3070a 0x3dc079838101f6 0x1c5a1c0c3fb0ef2)))) (q (q (q (w 0xfec416879f123a 0x1de4122850e8ef3 0x14141c085431796 0x1c5c1958c028ef3) (w 0x143c4128821048a 0x119423185431796 0xfec1c085e5105a 0xe063bc88370a0a)) (q (w 0x20944108c6f184d 0xe04414846508c6 0x17f42d743818bca 0x2ca623d8b288ef3) (w 0xb22456c5ff1159 0xc40964c0383e2 0x1145d94c278052 0xf2c2694bb38086))) (q (q (w 0x29d45f8882898df 0x27744124bf1903a 0x26ec4eecbf108ca 0x150c576882898eb) (w 0x20cc2fe85b50b5a 0xe144c588370b46 0x20de63a86d7103a 0x20dc412846517e1)) (q (w 0x1ad44ff89dc906f 0x13b42694837906e 0x10c22d812f0bda 0x24a453082c71402) (w 0x16bc2a488090b3e 0xf1c1e58a750b62 0x3ec2318c27072e 0xe043cf88371042))))))) (q (q (q (q (q (q (w 0x31c43e3480987f6 0xfec01480330a82 0x97411748378a72 0x70c16482cb0526) (w 0xfec416879f03e2 0x20b42a087c6905b 0x1f841cb83eb0a1a 0x20a45ec8505106e)) (q (w 0x179423288250a76 0xfec3cf88090a72 0x31c15443818702 0x90c0e945e5838e) (w 0x1f8614682c88487 0x1aa2404c1c71311 0x210c00780090026 0x31c06686a8904b))) (q (q (w 0x126c03f81589053 0x20b6129858280ff 0x20de0e3828f0549 0x23f2479c27711e5) (w 0x1f721a1c33d0686 0x2e405f8757120e 0x110c15886b893bb 0x2bb607281dd134e)) (q (w 0x1d5a5f8c03303a5 0x141446d4c27863a 0x174428489c898eb 0x31de2d685b5158a) (w 0x31e60c6817b0e15 0x1bd24a7c18b129d 0x1d14004800f0026 0x124c2188c6098f7)))) (q (q (q (w 0x31f648e8a1898c3 0x31fe44880e5056d 0x173c12382d9045d 0x941094c818ba6) (w 0x10c45c44c83805e 0x32163058a8c9713 0x321e07d846108b5 0x160263ac54518e9)) (q (w 0x2a62644c25f0826 0x12b42214c8b8b32 0x19ec4ca8442991b 0x22ae45580ed191f) (w 0x1e32648c5a30f45 0x1c1444e4c938a92 0x108c39c4c958cfa 0x3f444c8692992f))) (q (q (w 0x326614687a701fe 0x27bc153809d0d25 0x2b4416281eb12ee 0xa343d981a710fa) (w 0x320e64188389937 0x327602085490431 0x3274349809d104d 0x2ae434948279906)) (q (w 0x320e14680f701e6 0x14e429e8a5d0f5d 0xd94344897915e6 0x9c4641872b02e6) (w 0x1e643b688270f1a 0x2aa45528255049e 0x209e195828d069a 0x2f3c5bd856b0f5d))))) (q (q (q (q (w 0x1a4c3d581731402 0x32c4cd8c1d0e56 0x1db417182a713de 0x1e64138891d0f7a) (w 0x1e340e6822f0692 0x209c4bb82a5038e 0x266e14681a70f66 0xd9434489790c79)) (q (w 0x327613881ab0e56 0x1ebc36088b11771 0x12d424381fb09ba 0x1eac34982c90f46) (w 0x32745cf80c71906 0x1e644cd874d02da 0x1e341a487bd0eda 0x7340e3822f123a))) (q (q (w 0x25dc4f782a7054a 0x1ecc0d3832b104e 0x9c42de4827851a 0xc443a6879902fa) (w 0x1a4c4f7899f05d2 0x34c56880ab013a 0x320c3958c9b0f1a 0x1db2349c82710fa)) (q (w 0x1ebc0be8c99155a 0x1e640fb874d04e2 0x2c6c4c0891905d2 0x2b443d98693054e) (w 0x326c3c6828d058a 0x209c43e8c830e56 0x1ef42fe8c768d27 0x69e3d981a70d26)))) (q (q (q (w 0x69c349cc910f71 0x18f4367851a834f 0x1ece21189648e9b 0x2423dcc34d170d) (w 0x17820aac09502aa 0x15ac28d4827896a 0x71401282169337 0x29760fb8a5c955b)) (q (w 0x17825c3c4ad0bb9 0x2e4a4a6c8b1129a 0x1b5428d4c778c12 0x167c1544c838cf2) (w 0xae407287a69923 0x326e3048c1e9933 0x326264ec6090b59 0x82432e88911332))) (q (q (w 0x1e540d481ab00ca 0x18245cf872b034e 0x324e64e8c931936 0x2c7264cc1cd0d59) (w 0x39415c86790cc2 0x31443c681a90356 0x69c3ca85ad0a72 0x12bc0458164963b)) (q (w 0x66c3b6870d01da 0xddc1bf832b02ce 0x1eac0d387950622 0x1e62045c2631926) (w 0x824579808b04e2 0x19e433d86610c9a 0x31443c681a90356 0x2c7439585ad0a72)))))) (q (q (q (q (q (w 0xae4076876c8117 0x69c3ca81ab0116 0xcac50c87bc8117 0x146c5f485690ad6) (w 0x19743d78891124e 0x1cac0328b190a86 0x69c3ca81ab1726 0x16b429c8c510f1a)) (q (w 0x266a045c08b0f4e 0x5964a386790daa 0x182c04541a98356 0x19f4382899c8c9b) (w 0xcd40d489470f5e 0x1e540d585fd0f7a 0x22c64987ab034e 0x2f420d3c64d0f32))) (q (q (w 0xa2a0d4c89d0ad6 0x1ebc04585390a0a 0x1e32045c1a70a76 0x22e0d3808b0a82) (w 0x16420d3c46314e9 0x15242d841ab8846 0xe5a386c4630c9b 0x1db6014872b87d6)) (q (w 0x1a4a3c6c45f1735 0x180c2d6408b8116 0x1e5624684e28d27 0x1bea3ccc301106d) (w 0x1eae29887a7881a 0x10823d7c5491859 0x12742e944218906 0x22a64548c8c8f7b)))) (q (q (q (w 0xd924cdc4070a05 0x169c3d145db8bb6 0xe5a045c08b0f22 0xe0439b40338066) (w 0x1cde3008c168703 0x1fa3c8c30f188d 0x2c5da407f832e 0x1a062da86808f47)) (q (w 0x18da2d5c6090b55 0x5ec5bd46378a96 0x2bce0188bc0933b 0xffa1b4c60d06d1) (w 0x152414543ff8976 0x179614885e48517 0x2b6258cc5fd0d01 0x106c1ff4ad986aa))) (q (q (w 0x2c760c58b5087ff 0x2d4623e84830789 0x2d604580b515fd 0x25aa4b8c06512e1) (w 0x12743ab4aff8bfe 0x16dc24b890696f7 0x2ed61f585d6920f 0x44c452c8a517d5)) (q (w 0x2f060728065073e 0x852453c8a70221 0xb4415a4be98a92 0x311e1cf8518982f) (w 0x1682646c0e50225 0xe40f24c938b6a 0x1b40f782168073 0x327e1cf84449937))))) (q (q (q (q (w 0x2eb20dec2310379 0x31c0954bad819a 0x12bc4294ca181ea 0x12b43c54ca3896a) (w 0x1d2a651cca30efe 0x1c22652c70b0306 0x3296652816f02f2 0x25aa4cdc99b09f9)) (q (w 0x8d431b4ca78bfa 0x26e2654c5890b22 0x2dac37148cf919e 0x134028845a9957) (w 0x104022845a995b 0x27a64f485e2995f 0x32c6216842b0011 0x452659c5610b9d))) (q (q (w 0x32de06f8cb582e6 0x32e627083d909b9 0x188230bc08b0c2d 0x22c30c46218116) (w 0x187e045861e8c33 0x19ba336c08b0cd9 0x22c334466f8116 0x1876045861c8cd3)) (q (w 0x23f2078c08b01e1 0x22c10f48fd8116 0x2c2e0458b0a843f 0x2056c08b0159) (w 0x22c56b40018116 0x22e045834295af 0x1cea1a1c33918b5 0x238a62dc83b08c6)))) (q (q (q (w 0xce44134cbb8846 0x32f633386ba904f 0x14c265fc6150591 0x330628281f10a8a) (w 0x1c12661c4250e45 0xce44138b399672 0x195c0f2482782f6 0x108c4f441e58cd2)) (q (w 0x2e407288a6998b 0x2400786f8998f 0xf12664c8590026 0x104463d4ccb8c42) (w 0x18045d58acf08d6 0xc4458988c907de 0x146e493851a9627 0x1d1458987370695))) (q (q (w 0xfa45da4b138e5a 0x8640138214976b 0x273e0d789ce999b 0x229a0e7c1cf0a25) (w 0xc82667c17301be 0x14ca668c2210452 0x1a8a669c1f3075e 0x17ea252c4ab094a)) (q (w 0xe4466544ab923a 0xa4018813099ab 0x25e437f4cd7872e 0x14f40ee85df040e) (w 0x15542e84cd98ad6 0xcc2864cdb8a9e 0x153c1e6850b0067 0x75429b4cdd8aa6)))))))) (q (q (q (q (q (q (q (w 0x338602286fa99bf 0x210a671c5a31085 0x77415a4ce58b4e 0x33a60ee89a699cf) (w 0x1d12675c1710229 0x144431e85a919ae 0xf3410381b50a1a 0x1f5429e85530a9e)) (q (w 0x33be25a878699db 0x1482678c6430225 0x156c47e4b47968e 0x1484367863c99e7) (w 0x17d2367c56b0a7a 0x7fc1624cf58c0a 0x33e60ee820a99ef 0x2f561628bd5058d))) (q (q (w 0x33de568828d19ed 0xeea469c8d310e1 0x17c1054cfb873e 0x14345f8850a99fb) (w 0x33fe074844297e3 0x299a680c3990881 0x5ec3c34a67809a 0x62c0728b649a07)) (q (w 0x341622f86fa96cb 0x2f82494c92908ad 0xbbc3374d07873e 0x2ec43434d0985d6) (w 0xaa406583249a17 0x1944a54d0d854a 0x7744a34d0f8316 0xe9407784449a23)))) (q (q (q (w 0x34560c583649a27 0x17d268bcd03102d 0x34662a885550656 0x346e0b980df1105) (w 0x83268ec3390f0d 0xcac5ca4d1f80ca 0x31360288c4c972b 0xeca370c66f0dc1)) (q (w 0x15bc47e4d2180a2 0xa7614e83669a47 0x233a692c927188d 0x21a2693c4ad0846) (w 0x108c47d4ce399c6 0xc4467287ec91f7 0x210a66dc60b19b6 0x5d44d34843890a))) (q (q (w 0x3941894ce581ba 0x336c6714d2983ba 0x338e690892899b7 0x34ae25a8175119d) (w 0x115c22d805114c1 0x12b426c4a619252 0x23e46234d2d8846 0x33742a487d491f3)) (q (w 0x33be677886c8fab 0x272c697c1b50419 0x13841c786cd0a22 0x258e2a9854f12c6) (w 0x1ba459585170355 0xd94344868b12c2 0x128c2fd832b1a1e 0x15542a1886112c6))))) (q (q (q (q (w 0x9c466e85390aa2 0x62c3ea80650846 0x176a595ccdb102e 0x176e33089cb0d16) (w 0x15ac1e1869b0355 0x150c2888861071e 0x21b42ed820d036a 0x153c032818b1656)) (q (w 0x9c466e85390aa6 0x108c66d88170faa 0x128c17488e28bb7 0x286465388e70656) (w 0x9c42a785510bfa 0x108c66d88170faa 0x16a40c789329657 0x17d439087ed0ece))) (q (q (w 0x14c03182f305ee 0x24444b183670656 0x337429c85510aaa 0x176c3a287d504e2) (w 0x1b343478b2b10d2 0x336c40b842309c2 0x237442184e28bb7 0x17ec19583650d1a)) (q (w 0x2cac43485db0946 0x1f5413885510aaa 0x15462118cdb102e 0x15462a88cdb1a2d) (w 0x6ac3768cef1309 0x337429c88610ad6 0x336c40b87d504e2 0x150c2a8886d0846)))) (q (q (q (w 0x336c40b8d0319ba 0xd945088cb68aa3 0x205c1388d190f0e 0x26e22edc7d519b6) (w 0x21a4179836711d6 0x200c67b8b990fda 0x15ac555832b066a 0x9c41158b9b10da)) (q (w 0x154442c8cdb102e 0x8ae43087d50406 0x15ac3678ab51555 0x220c436880301a6) (w 0x213c1cf85db15da 0x14e411585a908be 0x216466d881704e2 0x1942a188610aa2))) (q (q (w 0x314a2edc7d519ba 0x21641e985550c06 0x34745b845558aa2 0x1f5466d881704e2) (w 0x150c2aa886d10c2 0x15562ed84a319ba 0x23a22edcb3b06cd 0x5cc3c346cf903e)) (q (w 0x155666d88170aaa 0x1d12390c9571371 0x154442c85551746 0x1c861cf87208ecf) (w 0x218439084bd0f0d 0x80c0ee8cec8f0f 0x29cc5d986848fdb 0x200c07d87a3025e)))))) (q (q (q (q (q (w 0x59c38289cb0fda 0x205c138822b1372 0x150c43087d519b6 0x1d1423285af19ba) (w 0x21b42a888590aaa 0x335c288422b8ece 0x33645b881b502ce 0x154c2a783cd066a)) (q (w 0x338c64343cd84e2 0x128c1e6880301f6 0x336c40b83d30456 0x21843b3886d0faa) (w 0x1d142328cdd0a86 0x8ae2a888590aaa 0x21b41158787109d 0x8ae66e85430ece))) (q (q (w 0x339a1e6c9c1135d 0x23ac1af43d3992a 0x2b5c334454f913a 0x154e06b81108aa3) (w 0x22aac0af1995 0x145c10546858042 0x1d9e19785de8e8b 0xf0a3c3c1d50589)) (q (w 0x38c31047d580ca 0x8d42c447ed81b2 0x22c44dc42358b22 0x205e23d89ae9007) (w 0x164a30ec61d0ca9 0x18740f343d987b2 0xcdc197866c8c3b 0x210e2b585208cab)))) (q (q (q (w 0x213e306849d181d 0x164242cc47b09c5 0xd7a1fcc40107f2 0x17fc567414b8296) (w 0x218c60c88648803 0x123a430c8550ec6 0x309a247c6670d76 0xbc06846678622)) (q (w 0x832017cb1b163e 0xfc10446bb80be 0x33e40de820890d3 0x6f4105486d83ba) (w 0x271c16641bd8412 0x8ac306837b1212 0x23a606589189107 0x23ae188860d06fd))) (q (q (w 0x24463b588e9100d 0x1cc43a38b130e91 0x255e1a782c69267 0x2aba4b1c5b51829) (w 0x7ec29949858456 0xd340d7822e938f 0x8ac16382c90692 0x5c00f820c955f)) (q (w 0x2ad64888748803f 0x2472441cb211105 0x2bb6115834f0f36 0x2c4e13582650cd1) (w 0x2042590c3df0ab9 0x12743a54b2b96f6 0x12743b24b3b8f12 0xec4344b7b90ae))))) (q (q (q (q (w 0xf401b82088077 0x1e2201bc03b088a 0xf7c1ec403b895e 0xac12143d9891e) (w 0xfe423483d88057 0xf661a78b048487 0xfe60d881af0589 0x17da234c0e90889)) (q (w 0x774290448f869e 0x1e603c814e90d3 0x2bfa582c0f70d79 0x3a415b4c0f8af2) (w 0x30662b081d2982b 0xd2a613c2710b25 0x8ac117434b8456 0x1e8611587a0845f))) (q (q (w 0x188a38bc22b0e2d 0x8ac10746238456 0x278e11589e2841f 0x27824b9c22b12e5) (w 0x8ac3ce49e18456 0x260611589808f3b 0x244a181c22b0605 0x8ac48e49138456)) (q (w 0x2b4e1158ad2923b 0x2b124bbc22b12ed 0x8ac55d4ac58456 0x19ce11586729577) (w 0x22415c22b1055 0x8ac4bd40098456 0x2426115890892f7 0x3a140c22b0501)))) (q (q (q (w 0x8ac009400f8456 0x208e11588228027 0x2f6a1a8c22b06a1 0x8ac1b44bdb8456) (w 0x32061158c8086d3 0x23ca63ec22b18f9 0x8ac65848f38456 0x12ae11584aa992b)) (q (w 0x1bf2115c22b139d 0xcc433649cf8012 0x335e54186de9963 0x1dd266cc0c70d55) (w 0x4c36f4cdb91d2 0xc341a54cdd8012 0x33b61be837f19c7 0x9f44f0834b06f1))) (q (q (w 0x273a676cced04ee 0xd2a4e7c013001e 0x9f61bc837f04fa 0x33be0d881ad0551) (w 0x1c00681af19ad 0x1a9a66bc0110362 0xdf267bc0090026 0xc54182834b11e6)) (q (w 0x162213ec60104fa 0x1e6447943dd87ba 0xd24479479991d6 0x227a681c37f06f2) (w 0x340c1828ad311e6 0x227e2a28c5e860b 0x340e17582ef0cd9 0x1f9a68bc2f70ea1))))))) (q (q (q (q (q (q (w 0x111268cc73f017e 0x30c3984d1d8742 0x3472061c9c50e4e 0x83c4634d1d81de) (w 0x34ce0e389c89a63 0xb2244fc1c7113d 0x240a332c1af0cca 0x240e1aa891d13c6)) (q (w 0x20ba2ffc5ff1a61 0xd42698c39918ea 0x24cc39a4d3599ae 0x34e65618a529a6f) (w 0x1f0269dc4971601 0x34f63e1875111d2 0x24009800f0029 0x270e0c689c29a7f))) (q (q (w 0x34e2359c6b30e65 0x37c3b94d3981a6 0x32406786f49a83 0xa3447f4d438e4e) (w 0x2c1658288049a8b 0x300a6a3c0410425 0x3c67b4d49852a 0x33760078cdc99ef)) (q (w 0x1daa1a4c349045d 0x24643b54d4b890e 0x16426a6c0ab0172 0xa346014d4f8ade) (w 0x1fb41fb83c49aa3 0x2f42708afb1972 0x4261c284ad0212 0x1fcc40c89190ead)))) (q (q (q (w 0xfde0f882c4870b 0x354e0d68b1f0f75 0x35561888a7d1209 0xd226abc2e7045d) (w 0x2d543cc4349869a 0x33561c98cd48f33 0x356605880bd0c41 0x1ec443189771a65)) (q (w 0x7cc2a282169ab7 0x317e0e38c5e83e7 0x357663a8a031981 0x1e4a6afc5730b15) (w 0x14ca6b0c1ad1312 0x358e2a387ab8f56 0x16426b2c5490d25 0x2e43a44d6793ca))) (q (q (w 0x2a8449d8d698ed6 0x1af249dc0ab055e 0x35ae07b80f3173e 0x1ade3a586b70f01) (w 0x35b63b080b90e7d 0x237422181090881 0x2e43944109932a 0x2abc5504d6f8e96)) (q (w 0x27826b8c28d13ee 0x2af435f47b98f72 0x3cc07b83550ef6 0x7ac55482c501a6) (w 0x35844c489e3038a 0x2e5e14680cb172e 0xb141278d470205 0x351e14689e303d6))))) (q (q (q (q (w 0x282e44e8a0b0a41 0x3dc0684d738ad6 0x264a6bac09d0006 0x1e6a6bbc5491aca) (w 0xd2448d4b5d96ba 0x1ee26bcc30d13c2 0x17f446347b9851a 0x1ef630487bc918f)) (q (w 0x185446d825d1405 0xb242ce82cb0a8e 0x351c18e87ba9af7 0x16b26a3c1c71a66) (w 0x10f46a34d7d8a8e 0x34ca6bfc8090192 0x2aa416481af13c6 0x2e5e1468b971afe))) (q (q (w 0x7ac0f883131ab5 0x2740688aad03aa 0x34c2a48809139a 0x16c408d84669aff) (w 0x35fc6c0c5491012 0x22726bfc5a3087a 0x35ca6c1c6d50e02 0xcac6ad81d5073e)) (q (w 0x354443e8aa90592 0x168c1468b971afe 0x35464bb8818972f 0x1c55687b903d6) (w 0x27408d8d4701a2 0x15244048d330b62 0x35e46a84d47887a 0x2aa416481af1a66)))) (q (q (q (w 0x168c1468b971a8e 0x16b4304886e972f 0x351e6c085491aca 0x8f410d81271aed) (w 0x25dc4f1832510de 0x71c69985b105b2 0xb240d785491012 0xa346a3887d1552)) (q (w 0x354c3dc8d32864b 0x168c21e8b97064a 0x177460087e8864b 0x70c35647b99372) (w 0x254c69884409013 0x1fc425687b90dfe 0x16b430485fd0fce 0x168c19287ef0a92))) (q (q (w 0x2e5e4468bea864b 0x3b4257817b1261 0xffc1cd8be29a63 0x29de18e8a769a8f) (w 0x8ba6a8c561045d 0x25dc41b8a8f0d5a 0x20de10b821b049a 0x356e038806d0d79)) (q (w 0x14346bbc3eb0acd 0x91c6bb4d798a1e 0x302c549850f0a1a 0x14326bbc1c70a92) (w 0x36062878d7f8e56 0x361606589e30559 0x12926c3c5491399 0xe441c980e90c32)))))) (q (q (q (q (q (w 0x265421d8c9f0882 0x147c36886d711aa 0xd40f98863073e 0x121c05580cd0d7a) (w 0x216c6c287691aee 0x85c6c381d5049a 0x71c2f28d5b0436 0x168c40287bb0a92)) (q (w 0x1bba01ac32507f6 0x173428641f38d1e 0x20da6adc2ad1526 0x312a41bc1c7124a) (w 0x20dc038806d071a 0xd42a481c70bca 0x179667886b8806b 0x312e60e831d14f9))) (q (q (w 0x317c311876d0a19 0x1db60e385490a0a 0x143c28680310e55 0x311c19a8d828e57) (w 0x1d243a0856b0e6a 0x168c4314c478e66 0x33c62d1880498bf 0x75410b80530225)) (q (w 0x1ad432186d50a3e 0x33c40728beb0d72 0x71c6238c5f073e 0x35dc2d6860f0156) (w 0x18243b685491aca 0x15242d885ad08ce 0xd601a8325087a 0xe961d281e31365)))) (q (q (q (w 0x25dc58a82530429 0x147e54982ad178a 0xab414781bf045d 0x2faa58ac9e3054e) (w 0x15646794c478732 0x35962d1885a99e7 0x4a6bbc5a31031 0xd926c1c4950936)) (q (w 0x168c3f74d8783e6 0x11946114d89806a 0x18246284c238c12 0x1dca6c6cd891b17) (w 0x12b43ed844301da 0x15a45834d8f8fe2 0x1ee2583cbd91796 0x363c4ca87b98e06))) (q (q (w 0x152449087f1095a 0x36343f38d89064a 0x30142214035806a 0x34741d08a5a864b) (w 0xf141cd8c4e94b7 0x45252dca5b1ab2 0xe5c4b94b419682 0x36364ff83c09b13)) (q (w 0x18e2201c4030881 0x2a3c3954d079a0e 0x301464f4c0b9816 0x124c24c89ce980b) (w 0x357e1338d5e9b1f 0x358a6c8c1f11af5 0x364e2828d6383e2 0xd26cacc75009e))))) (q (q (q (q (w 0x17ac30a4d978b4e 0x17ae0f88c030596 0x17aa6ccca010711 0x222c1dd45eb8a8e) (w 0x85c12682009117 0x2ec43604d9b8436 0x367e2578bc91b3b 0x22aa6d0c4af199d)) (q (w 0x368e25788ab8666 0x2f8a6d2c54518e1 0x21c25f1c39f17c2 0x162246cc42311b2) (w 0x12b43904bcd979a 0x2d165a28bd89b4f 0x36a60c4842909c5 0x61c03082750bb5))) (q (q (w 0x36b60b981109b57 0x323e2578c8f0fed 0x36be0c6827506c9 0x9e613f8279045d) (w 0x32c26d8c26d06cd 0x12742ff4cb1865a 0x36ce19c8bb68bff 0x364a667c4bd199d)) (q (w 0x280c5ec4d9381ee 0x36de5cf88549b6b 0x24826d6c0df1b59 0x27942704db98a92) (w 0x127c69d4dbb8b12 0x3b44aa86349a77 0x1ba42c64955895a 0x36f612789088b1b)))) (q (q (q (w 0x1ef26dfca5510a9 0x29543b14dc1862e 0x37162338c3c9b87 0x2a426e3c5430ffd) (w 0x150c4094a9180c6 0x372e39b834a9b93 0xd2c00881b11739 0x16d40c8849706f2)) (q (w 0x11ac5674b9d917e 0x2e743a784a10696 0x2c6445f87370a0e 0x141e5cf85ad11ce) (w 0x12841e8846b18a5 0x16d458c88bf173b 0x37340a485069b9b 0x10445674507973e))) (q (q (w 0x17da6e6c5b50bea 0x8bc235846d136a 0x2c642e985611602 0x26d62da879b11ce) (w 0x2f0a6e7c5431241 0x2f0e15682a70b32 0x35545d784f108cd 0x2a363968731151a)) (q (w 0x37463f48da70fcd 0x2e7c2d685431786 0x374c5e187f09ba7 0x369c3f44dd38b5a) (w 0xc443f887e70a86 0x16b45cf8dd31bab 0x100a546c43d151a 0x15ac1cf8729097a)))))))))) (q (q (q (q (q (w 0x24cc2d685430e82 0xa3c43944038b82 0x2d544d4822f0b72 0x21cc6e887f090e7) (w 0xde41bf824f0a86 0x2e7c0928dd50b5a 0x2a342018baf0b5a 0x150c28344038b4e)) (q (w 0x136a283c921087a 0xdf4211887102ce 0x17d42bc82530fd2 0x2b4c1a58a31090e) (w 0xc443c987e70ea6 0x11942838315062e 0x17642da8d37175e 0x100e2d385c10806))) (q (q (w 0x20442d68da71b91 0x32c5ce44db973e 0x16d458c85d31786 0x234c43449338a86) (w 0x17d456785690946 0x26ca434c39f0b6a 0x774434832b135a 0xe7c4998ac50fe6)) (q (w 0x136c40d85431026 0x1e6c3e285ad173e 0x169c20187350fba 0x1e9c5b144039b2e) (w 0x100c3058a0689b7 0x234e37481aa8f4f 0x182c3f989550eed 0x2f642b485c11186)))) (q (q (q (w 0x2f3c66c49ad9176 0x2a943db8a031542 0x2f644d6828d1572 0x170445d860b1182) (w 0x26b66d388128f6f 0x182c39a87a70f6e 0x170420188c31176 0x37c0ba88a68807)) (q (w 0x1ede23385ae8f4f 0x182c26a8107087a 0x17942214a8d8806 0xe640ea8a3e973b) (w 0x17962f28c9e99b3 0x372606f84bd1739 0x2eba1c1c38319a9 0x182c52a4cd588ce))) (q (q (w 0x1fa469487da9ba7 0x355427885ae9bab 0x37541888b55190a 0x17926eac60b0156) (w 0x2f043ed4dd780ca 0x9ec4394dd98fd2 0x21ce18881a111d6 0x37243c18d290ee9)) (q (w 0x37642d6887312e2 0x10f466a8dd31baa 0x21ce2d3860b020e 0x1f443b883451809) (w 0x1f0c2d680e50a86 0x2422439c60b10e6 0x66418185991532 0x1d4c18b87bd093a))))) (q (q (q (w 0x2ac05c8b1b1ac2 0x213c4a047bd8c16 0x27bc0e68509155e 0xc441468b1b163e) (w 0x41c0328dc90ee6 0x1ef63de860b0b5a 0x27bc5eb81cd0691 0xc441468b1b163e)) (q (w 0x33543de87c10f1e 0x365c21e85a710e6 0x229a3dec403020e 0x213e06f84bd02d2) (w 0x21ce162861b17a9 0xb2a3d3c4af0f4d 0xc4415348eb84b2 0x25062cc85b50fe2))) (q (q (w 0x2abe18b83111389 0xd2c24b8dcd139d 0x27163f88793138a 0x27142d685090559) (w 0x174c2e883ef0ac2 0x2abc05589410c16 0x179406f878a9283 0x150c0328865138b)) (q (w 0x3372557c60b0b5a 0x1ff41a584931b9a 0x139466447978f2e 0xd3c2d7846b1b9a) (w 0x2c6445f879707b2 0x4e58c16 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,207993875794555024665588318212),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(15,10920940892388331790341),(17,7674638256168252850309),(21,98967322140813),(23,76471679358095995268432018),(25,1062977070576533701),(26,6235476935654773530676),(27,103374078517964623246032903),(28,10846928735012546469897),(29,1134975282328625239),(44,10330559509787811454981),(60,386605299501656585157741767432309592686596),(63,8301958157414907936913),(64,544759511306622050728527675525),(69,2576128490155799620174094440783916),(86,168797668150216573936684183442075429158916),(90,14942159953224739758086),(97,810733705034899477),(98,108211847831768195266109472),(106,10330559504839942021139),(120,212945636025492529259076435972),(130,963869838073323654),(132,8701468188776658409987367395074069),(135,257515709270439689015296950280),(158,127006949040225),(162,8043649699386536173714),(165,96716463925149483609071637),(170,62870636581021727692275848),(178,4685941425712683999270),(211,15503909017),(212,572014334193418278),(213,1657385142991986736),(221,1315075283132653572),(222,732948758678933967724783665156),(231,1062977068563013765),(233,810742502202318980),(235,1396185707164590121),(242,262460819745340580137078677510),(243,10847144907794660253702),(244,10847144912193109417990),(249,3023169),(254,819750800968704134),(255,1035923583082487942),(256,1035927981531652230),(263,1139514621251829917),(271,307041168527758110209454997532),(277,1040433780048076967),(279,102266259734690),(282,1657385142991847469),(289,61147003087371706902721048117766389788),(316,837766848812695697),(318,9408978994411810865312),(320,869296994543485073),(325,1157564207623217321),(332,837769598330101906),(334,96716463884617087231197205),(344,8782540868951955669640180626825224),(345,19647332212727234408218646),(350,1135012671898681500),(351,127006949040254),(363,1878035133500973082),(370,100067639189659),(380,16912121909),(382,13208337187766832390185),(385,77378373722804218773110941),(386,77380587377132908953485472),(389,194072325898302),(393,572013783363665942),(401,11806479192864883712025),(402,423386197889835030),(404,140753059455129),(417,11806488200064943775769),(420,869299743725289634),(421,1148524020670759074),(424,9408978994412750389408),(436,9335065917328345809041),(437,123159866179671),(442,4685864843627156733983),(448,548888),(449,32039855016569794759639046),(450,58035117729457802110746652),(451,887298196832829572),(452,896305396087570564),(453,950348591616016516),(454,124804368744580),(459,13691822212),(466,3800421126440300494855),(467,12027736550504854511622),(469,8191327264457945718919),(472,3210048754887929675807),(473,126457663250566),(474,126458200121478),(478,92368640614409),(482,15053020595190753755202),(484,923326993851793540),(486,3579082699059235029000),(487,932334193106534532),(489,572013781686083625),(490,986377388634980484),(491,119860593524899),(492,1148557008100139191),(494,13577299091389214728261),(507,1040435979809603753),(508,12752183459),(509,1491011),(510,869298644079050780),(511,227057674674255),(512,1148557008301703358),(513,76468469268791117432225816),(519,19647073881740212246355976),(528,1585320400853245984),(538,176480139927614),(539,119861130453138),(564,1540278906014588947),(572,9408852908469007302810),(583,9445881521098123124919),(594,119687567288493311217205314),(597,77078245444448234050519202),(615,1139534965237235890),(621,591805464999363113123472277638),(626,77078355922232000639664182),(643,77380661434330680267055191),(653,1860047126223708198),(655,5132024103724245599004233317908577),(658,131407277514886),(661,1771072099553707761684),(662,131404995559591),(679,4685936901222134415408),(680,2150098843603716468584700197396484),(681,10330424396850718212115),(682,17614096554156082120614521895129235460),(686,1639378441399271468),(691,138554371571884),(698,13503584176538181550126),(703,139654017630414),(704,131407076245678),(705,139654017433774),(710,15680227917992737505328),(725,139103792013528),(729,127558449897625),(734,19647258394216945212899348),(735,1144052860663316666),(739,3578983624815705006100),(749,19647258394216945212882952),(754,3800421106097120772104),(756,138553498271797),(757,9482774998797564321942),(761,9445881521098123239623),(767,9408979012004332454045),(777,1265564827779727392),(778,1071984270166614182),(779,1769950938648330244),(780,1787965337157812228),(781,1153027620096827559),(782,262474118076930293647676858374),(783,1823994134176776196),(784,1842008532686258180),(785,1135031363059392648),(786,29319845686869884097691656),(787,8523404687681248616600),(788,391851654179504150),(789,10920940892388331929625),(790,3547445),(791,1265541734411264025),(793,3318029),(794,14093884489946423025695),(795,37480722203628425615786028),(797,2531609),(798,1333091880732508185),(800,3514649),(801,3547417),(803,3318043),(804,3416349),(805,3547421),(806,1769641),(807,3547423),(808,3210048751038095368212),(809,3252517),(810,14905541226988472623148),(811,3252519),(813,3350823),(815,2892073),(816,3481897),(818,963870937517940888),(819,1139514621720789020),(820,1783483730447679532),(821,122408425186410819356295234),(822,1819512527466643500),(823,1842030525603495980),(824,13614165527149926465544),(825,77378373754332164943773841),(826,1396151622304055327),(827,3449143),(830,3547447),(831,3252551),(832,1153061709319610556),(834,207994783005536658841307095046),(839,3547457),(840,3318109),(841,17114661089),(845,3023177),(846,1337586683192983560),(847,2941257),(849,14610298737421724516418),(850,80273342496875),(851,756685010740740136),(852,80273342496852),(853,864771401797632064),(854,1139538264241578148),(856,3579091736498079531030),(857,6715317487940734992405),(859,871577493258762288747283750942),(861,89464347790445215033270289),(862,1134987379439861884),(863,1143994578694602878),(868,29319845686888028388589600),(869,963850593599782998),(871,4685896368825488039958),(873,3449191),(874,3481959),(877,1010197459362789713817104908354),(879,819735405523927094),(880,1652879341253935148),(884,3481969),(885,968374536138596406),(888,1035908187637710950),(889,118209782243481),(890,684627416702812184),(891,3416445),(892,1008886589873487968),(893,117661570228358),(894,810728206269186100),(902,14429790361),(903,657604719426961424),(907,1040435979809554582),(912,69825901346903),(917,127558516768917),(923,140204712665261),(924,572010484359241759),(930,732894054785826105828969881608),(934,33249297426066786541158425),(941,59378191638545),(947,1720444884026400827),(950,138553968730281),(956,17114833112),(957,80273342496798),(963,104465887019047),(966,17114603735),(968,8117436686676624883865),(970,12987070831176628568093),(972,76472859994756558921998496),(974,9408978994412616171680),(976,4422080338314117699579800034803847),(977,1035946675980648595),(979,436896994691325972),(981,8560329705974331129990),(983,17114341545),(985,3837359667077674434568),(987,140752522494104),(988,15791223644853801566260),(990,626455995235149258419807625280),(996,1134992872366907445),(1002,12101532530699741241369),(1008,100617462005910),(1014,15089828501747556081668),(1018,38387453493361538668937248),(1019,1396163717603188767),(1025,227057674805342),(1028,1139538264241578153),(1029,238048428613654),(1035,193528878342176),(1039,210560637919254),(1041,1148541615004549255),(1042,119860593524820),(1043,572010483352567839),(1044,815235655193903188),(1045,9408663734191759048854),(1046,139654017433777),(1047,1035926876180766772),(1048,77380661434346623454363830),(1050,1035926878865449012),(1051,1139538261221646472),(1052,824258248953725061),(1057,13208440771110232440870),(1063,4685864824934183936020),(1068,1585388571379499040),(1072,633894820027031418338370387996),(1076,5192928284426431494274991746637865),(1078,6004316231099708694555039738429444),(1080,188023401332823),(1081,633894820470041541673359917224),(1082,2892057),(1083,1265564827914043424),(1084,309514329740841444447195701270),(1085,99517413433477),(1086,104465887043734),(1087,846776247090651269),(1088,1720444882952577055),(1089,348491185126494597327568999548712610168982),(1090,869294245831483545),(1091,9408812373322977894598),(1092,3383639),(1093,1544791852162007108),(1094,1544791853705510950),(1095,3800452665381587591190),(1096,3383607),(1097,38385424085766964454301704),(1098,154485544902678),(1099,2287643980713353723924),(1100,99517748904069),(1101,4685909874125201203225),(1102,210015244574782),(1103,127006747828393),(1104,1153061708313116883),(1105,66498963579883003948712076),(1106,1265559328744988697),(1107,3468379716618840883220),(1108,4685909891719199383574),(1109,423386198091161631),(1110,1148557009039925468),(1111,1044959372122824868),(1112,3383679),(1113,572008835561537558),(1114,69824827285535),(1115,140204713017564),(1116,8707854093673433104436),(1117,141304223498304),(1118,141295566454848),(1119,1148557007965921468),(1120,141304357945408),(1121,141295700901952),(1122,869283249036984350),(1123,140204712886460),(1124,1148557007965921461),(1125,227052842434582),(1126,3137889),(1127,4685936918816468107296),(1128,140204712984792),(1129,1914090321752105008),(1130,3416405),(1131,13023838211936606199833),(1132,463924094242095191),(1133,8560329705973257527465),(1134,3514721),(1135,2892097),(1136,1445708813008764960),(1137,240188780329896536974230421536),(1138,14130642861308592652320),(1139,1153061709319864508),(1140,1139511323186667673),(1141,1076464776828543126),(1142,1148557008301686972),(1143,2629943),(1144,4685765758937796493344),(1145,869296994543542434),(1146,864776896871931929),(1147,4685959440663499751504),(1148,1661888742619406423),(1149,226505905651744),(1150,262470492037476332793191841836),(1151,824256599686299783),(1152,103366241001619),(1153,631407152995754114171500994708),(1154,9445872513898734166197),(1155,1153060607526084765),(1156,77380587498732848208527522),(1157,1441256888481480736),(1158,689132662241525788),(1159,103366375415956),(1160,76776124413265903276703772),(1161,105015844151461),(1162,3416373),(1163,29319845709414273399390228),(1164,1139511323186667668),(1165,855784546259771542),(1166,1148522920622260386),(1167,9445872506202152796324),(1168,17114833128),(1169,9297843613625530097688),(1170,127554691555464),(1171,3383655),(1172,8191327264456335212694),(1173,9335052421375286984858),(1174,453139858071396603970599354503),(1175,9445872513899069612189),(1176,3579091739247999451158),(1177,633902378470217096526369824921),(1178,7969862734086948462728),(1179,689133764974657566),(1180,10939973686),(1181,5152207463617644545066248784486421),(1182,12885426229),(1183,127558517104804),(1184,76471679101338032969818133),(1185,106389051217826614903808017),(1186,1044959373397991630),(1187,1396185707835744294),(1188,141295700574272),(1189,257511175503540295367743766536),(1190,15237834863131768119390),(1191,83569393803297),(1192,314467903397401868480129982505),(1193,3449175),(1194,4685968444013389733919),(1195,1148524020133937302),(1196,11843278096073809510436),(1197,11806488200064138477599),(1198,11806488217657465503775),(1199,1126024165750956215),(1200,3449161),(1201,1148557007965921437),(1202,31435650392705809076453384),(1203,31435650401713008331194376),(1204,1724931989905834064),(1205,1153061709319880926),(1206,3137847),(1207,572010482681298975),(1208,83572547723273),(1209,1135034664614461636),(1210,9298226493818341236872),(1211,1139514621721690274),(1212,3449129),(1213,77380661164111952100982929),(1214,13614165527149926465572),(1215,17046683701),(1216,76471236595698683505442950),(1217,4685909894468985085983),(1218,76473819180408546650243222),(1219,1148555905367113890),(1220,100617461989524),(1221,1540300898059345990),(1222,138548666343448),(1223,16912678936),(1224,1535784652907249672),(1225,127558382960792),(1226,3514711),(1227,106115020243117),(1228,17181712599),(1229,9445746396616225054880),(1230,4685968444011913281567),(1231,1139511323186667653),(1232,7010586990314388881432),(1233,10200981528),(1234,10201571352),(1235,18740379517029239962648584),(1236,1153060604975915181),(1237,1589806406750928928),(1238,8486367034860347514944),(1239,193520556802080),(1240,12080619604),(1241,3210048754887929675798),(1242,5192928284427760119264395872550976),(1243,10330424401798990340103),(1244,210015244574814),(1245,3514697),(1246,2695465),(1247,3578983638010448625672),(1248,1589788262325714952),(1249,1585320401457127441),(1250,76771438588954119453704200),(1251,8560329705973257527431),(1252,103366375415972),(1253,3547433),(1254,15571099801),(1255,981897982156111924),(1256,1477234008789426184),(1257,1477234008789426201),(1258,103366375415981),(1259,16912449589),(1260,1337626268631859208),(1261,3449113),(1262,5192923331760687188994212902412309),(1263,1585389670891126816),(1264,869298644079460514),(1265,851279847053607069),(1266,3023201),(1267,32644834489262066062721056),(1268,38387453524886736060530736),(1269,139650057355349),(1270,1265547233580154912),(1271,103366375415941),(1272,756674562896945192),(1273,16980443329),(1274,4685968447862150078481),(1275,99517749108884),(1276,240188780588218512398285537311),(1277,864744459064320025),(1278,105559626096665),(1279,3481929),(1280,109413689344135),(1281,139654017376430),(1282,138550545711189),(1283,105565196558400),(1284,100067638419510),(1285,38387453524891683191767078),(1286,4685909895569302077472),(1287,1134975282328117273),(1288,2629913),(1289,1544804498089427006),(1290,14362001461),(1291,11437274089914821238809),(1292,1153061709319880894),(1293,117659824472149),(1294,6715317457704702353462),(1295,819702964561322007),(1296,1261025489527668741),(1297,15571017881),(1298,680091377186824230),(1299,69825498701908),(1300,139654889193557),(1301,1261030437799796758),(1302,1445673074249875464),(1303,1144019871287615656),(1304,810701265616691252),(1305,1445708812874547232),(1306,29319845686888028522807328),(1307,69520245214845787398537369),(1308,7674552683927042113669),(1309,2548009),(1310,139650863194285),(1311,15503769766),(1312,53199193175658590463164552),(1313,11806208974137992675345),(1314,117657945956485),(1315,12080619572),(1316,47834393403415),(1317,77380070868302693309612176),(1318,15101255873),(1319,8302007728900404797638),(1320,1013430327178879174),(1321,864738961506115607),(1322,2097383),(1323,15503990977),(1324,1585320401322909721),(1325,1182081067942341869590793875923554139732353032),(1326,1071984270166646959),(1327,7047444454062500708488),(1328,569519521424225352751793848470),(1329,1855543526596149296),(1330,1612380483202383975),(1331,972869339471618183),(1332,7969808689242353901701),(1333,1720444882482815007),(1334,38387453524891684802379814),(1335,77379554476576516559077533),(1336,633902378359536635932738773170),(1337,972865490711134341),(1338,1892568),(1339,1139510222534189209),(1340,15503990937),(1341,9445602264932722991264),(1342,138001327235220),(1343,1040435979809603759),(1344,1477237858892283912),(1345,1148524020133937318),(1346,103366240837765),(1347,8302003195060381991048),(1348,126452360929364),(1349,1044962122310688903),(1350,626455994460376996276461019200),(1351,124807187701924),(1352,1477237856945905681),(1353,124806717800596),(1354,9445881521095975510191),(1355,12101532530699741241361),(1356,9445602261084633686176),(1357,1040432131183132807),(1358,3800421126440300625942),(1359,13208364209916567281702),(1360,9371810781190369230996),(1361,9298023808193663434908),(1362,131403921899695),(1363,9445881522744773197999),(1364,100617462079638),(1365,38387453479834795660148768),(1366,8560104494653659848837),(1367,628950011636074518780498354196),(1368,4685936913315822444552),(1369,9408852906269715611798),(1370,76776124413251055037677592),(1371,13577375654783514107952),(1372,99517748945029),(1373,9408663735841026490518),(1374,572004985794191382),(1375,864788446912512165),(1376,684626311486185496),(1377,1148524020133961878),(1378,77380661434328480908484770),(1379,77380661366775035649687714),(1380,15101264065),(1381,1134986279256465449),(1382,79170474745897),(1383,1153061709319749822),(1384,104465887043719),(1385,1139516821281816738),(1386,810717758291107892),(1387,14647012062339038109700),(1388,9445881510650816422063),(1389,864770297587703849),(1390,9297978754048064987190),(1391,1035927976699158551),(1392,4685909893919564873760),(1393,15053020599039849799746),(1394,6678428501746964791380),(1395,1139540462862303411),(1396,1130522268155822230),(1397,12986944727088862855199),(1398,1148522920622260288),(1399,1441187618913329184),(1400,202317321011248),(1401,77681453790995008613195909),(1402,3023129),(1403,1144052852139499615),(1404,1396149973036507155),(1405,12987079838376621940768),(1406,1076465875937460389),(1407,1148557009174143198),(1408,981897982156210240),(1409,1144034165945630846),(1410,76167972019532010070442038),(1411,13577844077523272212560),(1412,1720444882952609823),(1413,983009019136208714960300400665),(1414,202317321011280),(1415,103366375415845),(1416,869283249304879120),(1417,1783483730447704105),(1418,6678505073937625620628),(1419,9298127387684947132540),(1420,140204712763580),(1421,1139516820879220884),(1422,2109610787560103620623638798213128),(1423,1139516820879220900),(1424,1639378441399410732),(1425,77380587498732848476881044),(1426,210015244607582),(1427,1441255788969967648),(1428,1153060609605869661),(1429,9335047902374241239068),(1430,108312969494662),(1431,8523251546600273993878),(1432,257506036793989633953746812936),(1433,1396146123605008409),(1434,981902380337037398),(1435,1148548762098712766),(1436,1724914395572043808),(1437,1013431420514975772),(1438,1589840494832894014),(1439,1860056469454905366),(1440,31435023095294520595759112),(1441,89464348038150891455676424),(1442,1720502059772158046),(1443,7261652348774667755357265938145318),(1444,1477288986652753928),(1445,140204713017532),(1446,257506036793998641153001570312),(1447,8782540869556418579447495214178312),(1448,123314344747336099095494722),(1449,12987070831177568526368),(1450,12617949347),(1451,1265564827913945120),(1452,29319919473846178935898120),(1453,9297978721614351212598),(1454,99516741582876),(1455,176475777458198),(1456,626461136084909589234153734276),(1457,70126220951332925597876358),(1458,38386973832963681350451225),(1459,255035295425001063863829135382),(1460,2109625634075198725154377962881032),(1461,227057674862654),(1462,131407076245695),(1463,9445881522747927675086),(1464,4685936901222134317088),(1465,5192923331759285186911614091829302),(1466,4685968444013859799072),(1467,4685936918816468205600),(1468,38387453479834794720493599),(1469,1139532208941039644),(1470,963817602948472855),(1471,11474343210751126437896),(1472,139654017458350),(1473,6653437518339196800118881595719705),(1474,12986944721041146249247),(1475,1720444884026662999),(1476,1148538315999994054),(1477,1612420065218322470),(1478,1071984270166999166),(1479,1148548762434330850),(1480,131407076188294),(1481,17181630617),(1482,100616454529047),(1483,31435871731111196889497625),(1484,16980386008),(1485,17114603736),(1486,3468379712770348843016),(1487,16980385945),(1488,1914090322020597840),(1489,17114603673),(1490,17114529985),(1491,7969817696441138839687),(1492,8191327264458147291289),(1493,1148557009173881022),(1494,7969808679346279424133),(1495,16980312257),(1496,227056064118871),(1497,7969961814377993674887),(1498,1153060606586691772),(1499,1720444883556876350),(1500,14093884486098132410399),(1501,33249297399069380650074144),(1502,7969961801733610020999),(1503,972865490711117959),(1504,3800421122591070298132),(1505,9445872504550737748116),(1506,1071984270166999137),(1507,572013783833829438),(1508,12986944724889504325663),(1509,15839584452),(1510,13577844030244272078917),(1511,127006882062471),(1512,1724939137402593318),(1513,1076488417872036007),(1514,8486358058452854882472),(1516,15973802081),(1517,77380661294713593589498018),(1518,99517748977797),(1519,1148555358832697534),(1520,227054990180374),(1521,3837386685927330594824),(1522,11806353092076257116189),(1523,100617462063261),(1524,96768366002340),(1525,1540278906014588953),(1526,137454457340082),(1527,69521425955105635693084806),(1528,8707908162161353261224),(1529,12986944727638283100185),(1530,1950076232515371028),(1531,554659404806624811889342906504),(1532,10330415389651731947542),(1533,10330613566177009647636),(1534,11806208971389683367967),(1535,12544222866020157857817),(1536,15503056993),(1537,1040432131183288470),(1538,463918594536169494),(1539,3579082729296207519766),(1540,3579082729297818148893),(1541,1044938479791055012),(1542,8560239617486827618436),(1543,9408979015306290380975),(1544,13577299091389214629929),(1545,9445872513898734166173),(1546,1396163717401862163),(1547,1396149423549374502),(1548,9335119953376042066052),(1549,140204712624301),(1550,1139548159779184797),(1551,2097257),(1552,77379554490087314904318097),(1553,139103321792665),(1554,972895731106570390),(1555,13577290084189959888937),(1556,140204712902846),(1557,15385021453371428806681),(1558,17114661057),(1559,2398355985748178763798),(1560,11806208975237504303121),(1561,140203303641304),(1562,17181712537),(1563,999919528296767623),(1564,15101075609),(1565,1860043827621445670),(1566,17181761752),(1567,77380587633858427806245010),(1568,999917878962176135),(1569,16980386007),(1570,11806353092075787255839),(1571,1540340479806595097),(1572,1044959372055445636),(1573,1139534412930850964),(1574,972895731106242695),(1575,31435281358738545006813192),(1576,2097321),(1577,9445881521098660233422),(1578,9445872513898734166189),(1579,1130525566757953671),(1580,11806208975238779346969),(1581,119302783664152),(1582,11806208974138932191257),(1583,138553900974165),(1584,1139534415481462938),(1585,1657385142991724561),(1586,138554371571901),(1587,15503917225),(1588,999919528296767638),(1589,1720444884026400823),(1590,2695489),(1591,1144037465621381325),(1592,8560329682331811217544),(1593,792336940066679315466660741152),(1594,127006882062505),(1595,139103322169497),(1596,79171347292193),(1597,981897982155882520),(1598,77380661434355418943291554),(1599,1860034479021023257),(1600,77380587633858430155210914),(1601,1400679964231917606),(1602,9334921795541790883988),(1603,8302034750497363517593),(1604,16040902799),(1605,9445863475360914858144),(1606,10330568524683177787400),(1607,3579060199205053390870),(1608,116010624778388),(1609,1148557008368713906),(1610,1013429776952729733),(1611,69825498456095),(1612,1139538264241643693),(1613,8560113501852780404871),(1614,16980443361),(1615,188023401275414),(1616,7969961813278951940243),(1617,139652338819167),(1618,85771571437601),(1619,140204713033950),(1620,7464233776522854857858349510787138),(1621,202868419051582),(1622,999917878961823879),(1623,999917878961578119),(1624,14905446628856175190060),(1625,1153060609606779053),(1626,10330469432297236119560),(1627,10330568530181138620424),(1628,1585320401457225760),(1629,29319919406308679548796960),(1630,12876304794493026664514),(1631,8781695141205171814550),(1632,130857387352233),(1633,1134986279256858705),(1634,38387453524888386267496496),(1635,28412966877248818111553561),(1636,1008926177124515936),(1637,262470492037476332790507159556),(1638,1044931881915957381),(1639,4685864843626015825940),(1640,864795044384989340),(1641,8560329705974398263431),(1642,1139533865389924504),(1643,140200685887542),(1644,15502729255),(1645,9334867739151518056478),(1647,1071983720075411495),(1648,117661570228361),(1649,9408708777335999340706),(1650,29318738769638769777909768),(1651,1396172513494884393),(1652,255034388472318876668064350216),(1653,10330316306611169271816),(1654,77380661164108104280064160),(1655,12148039828),(1656,138550679609398),(1657,309517956961044677848063229998),(1658,1148555359906439358),(1659,981897982156013608),(1660,89464348038150891925479432),(1661,12101532543345400348740),(1662,89464347790445215167488017),(1663,1540282755446136851),(1664,188029843783767),(1665,14905446628856040955950),(1666,1013429226996031622),(1667,154488296628246),(1668,15089914069593136472110),(1669,176478529241175),(1670,623979815102177205570130706585),(1671,257520847020840731086673985561),(1672,11437553339481809412137),(1673,1540287703248461831),(1674,11806353092076257017881),(1675,6198808639032118452264),(1676,8264952076524132671509),(1677,28412966809700321191993352),(1678,188022327271431),(1679,10920940892388331913241),(1680,126457663250599),(1681,2251609940426824538008949281472556),(1682,1860047126223708247),(1683,572013784035156000),(1684,4685936913316292403225),(1685,4685936918815528181785),(1686,1585336894333091927),(1687,10921215642752396894216),(1688,3579082729298489434143),(1689,103366375415977),(1690,9408978994412750372918),(1691,5608377720134768689176),(1692,77075773323962953188450327),(1693,9335047910077265846336),(1694,76470756885714495001133084),(1695,981897982155915292),(1696,810695765172363287),(1697,6678405983748827086872),(1698,824258248953741447),(1699,4685941416917597806600),(1700,1040432130579153043),(1701,9371648620262064889941),(1702,628950011267387356729242230805),(1703,13577272069241694453807),(1704,1139541010336301218),(1705,869295345544487036),(1706,9445872497404247711892),(1707,619027450555899340452879679642),(1708,15089819494548301324294),(1709,9482765992147931136148),(1710,1144041311227461801),(1711,13577375654783513796655),(1712,100616253898804),(1713,8523413693229625057414),(1714,138553498271829),(1715,1589831148581290032),(1716,9371648634557662142485),(1717,8301859076023881072764),(1718,8264843990133075779605),(1719,702645110458007573),(1720,1144014922813980820),(1721,4685941425713019600934),(1722,824244503850426503),(1723,138551350698048),(1724,1135034664614199460),(1725,9371986421575031505046),(1726,17181761705),(1727,1044959371585683588),(1728,127558516768900),(1729,1013431426018943123),(1730,6678505071188846551193),(1731,1661864000788758560),(1732,1135034664614461572),(1733,16980385961),(1734,1914087021606387720),(1735,9335065932723052249140),(1736,1144041311227420822),(1737,8523359632990726725783),(1738,1040449173949063319),(1739,761166618121920597),(1740,7342628397935618048132),(1741,70126183859670450447646854),(1742,194070715285591),(1743,3800466176182147620895),(1744,3579060199203442728980),(1745,436896996973273119),(1746,1040432130579267720),(1747,69825901371479),(1748,1585320401322582033),(1749,292766962805800977),(1750,10330568530181138620436),(1751,1441205211435089937),(1752,1441187618913361952),(1753,14093884486097931083807),(1754,1144041312301203553),(1755,1139537159830421600),(1756,17114833065),(1757,33249445004549917436936224),(1758,77380587498734498214191266),(1759,140752521576544),(1760,1139548159779283101),(1761,140747958173724),(1762,1153048513233993880),(1763,128105319284790),(1765,1148557006153965730),(1766,1153061709319626942),(1767,17114833127),(1768,8486511179187494772788),(1769,16980435137),(1771,3800421114893415137300)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2614025,get4 s2614025 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2614025 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dd403280df0bc9 0x21925ebcdc70f2f 0x16b42a180650bca 0x128c6634cdd8c16) (w 0x1dcc3a98acf02d2 0x1f9c3c98dc10696 0x1e72663c5b50c16 0x16bc66a8dc189e2)) (q (w 0x331c1888b551192 0x3944a08cdd0e6e 0x182c2018107087a 0x331e2d38a8d0f7a) (w 0xf643c984e906a1 0x1cdc2728bd70622 0x16b466a8941155e 0x41c21e8cc70b5e))) (q (q (w 0x2a343de860b0806 0x37042d743518b4e 0x1f3c2d387c11192 0x2a341a887d90f1e) (w 0xd466cb860b0f7a 0x26d2272c9b91025 0x2f642bb8579041e 0x2d1239bc79b0a0a)) (q (w 0x42438184e5095a 0x13961a88403095a 0x2ac4088a7d125d 0x100c05c87570cce) (w 0x13941a885a70fba 0x1774600881289cb 0x110c4ca87031372 0x295440945dd895a)))) (q (q (q (w 0x100c27280650bca 0x294c1a88d970f8a 0x329a272c3510806 0x19e425186d51716) (w 0x1fcc15b81dd064a 0x1cdc2b0881315da 0x34ec4738dcd0656 0x2e44ee87570cce)) (q (w 0x1f746cb87c50806 0x139440d85b50b4e 0x25dc4da432586a2 0x1e9c3bb46678aee) (w 0xd4420183250e6f 0x2bfc6078666864b 0x2e7440984a30a0a 0x1d5c05c80650bca))) (q (q (w 0x100c1928811125e 0x1f743cd8d970f8a 0x139440d85b50b4e 0x34e43f9432586a2) (w 0x139440d832501ca 0xd442d387dd0806 0x15420e80ac864b 0x24c4270842115f6)) (q (w 0x1ae432180bd022a 0x12b422188890d82 0xe1407285dc80ab 0x230c45d80ab0172) (w 0x1f7420187370b82 0xc9445d83510b4e 0x26543818b24864b 0x141a1a8c4ad0886))))) (q (q (q (q (w 0xe162d387eb0622 0x2054305835110d6 0x205421e8cd5064a 0x217a1a8c4d5064a) (w 0x16b42a184039b4e 0x107619288150c16 0x1e12272c2590b01 0xe143a1450781be)) (q (w 0xd4420e886b0a0e 0xd4619288150c16 0x1d0a1c2c465175d 0x355220ec3850a0e) (w 0x141e05580b916f6 0x150c3e98dd710bd 0x182c2d6850718a2 0x215c20e83850e86))) (q (q (w 0x10762d387ea870b 0xc9440a8351070a 0xc9429c89f2864b 0x1414395851e86a3) (w 0x14ec3e28813038e 0x281c3cd85390a82 0x16b21a8c351064a 0x14e41a883859176)) (q (w 0x169c3f44325864a 0x142c60c850e86a3 0x147e02685328a0f 0x177649288f30431) (w 0x1cc2333c5790a61 0x94c2c047378b4e 0x22ee1298a5c8f7b 0xae2464c3490589)))) (q (q (q (w 0x18ec14f48e79906 0x23ce0e38c0a8c77 0x199e117822b0ccd 0x2542492c4970ba5) (w 0x36dc3a0492f873e 0x31f42bc820e9283 0x160450c431f863e 0x23c128828492a3)) (q (w 0x61c5984097812e 0x16e46a8425180be 0x157c24f85ce936b 0x339c4b68bb693bb) (w 0xf6e1ed863692db 0x1ffa503c8ef19cd 0x294e2b4856b17b2 0x7a253ec39916c5))) (q (q (w 0x8dc102820d0a7a 0x187c19b86590caa 0x38c085836506ce 0x2f402a868d0cc6) (w 0x62c0848b650162 0x12b419282710b82 0x62c0328b588217 0x81600184da83d3)) (q (w 0x222a11bc32b19cd 0x23641cf88710872 0x62c2e346598846 0x222e2328c3c8b8f) (w 0x3032546c1970129 0x6c40038bed072e 0x24946644aaf8a86 0x277455785ff041e)))))) (q (q (q (q (q (w 0x2e3c2bc85770b6a 0x175a557c5430a0a 0x26d610785d3136a 0xc824a8cdcd12a1) (w 0x155c6134aff85b2 0x141e1cb8506968b 0x5f42ed4b658006 0x23e442f45db80ca)) (q (w 0x298a47cc54d15e2 0xffe20d83ff0ae2 0x22e2531c2671a05 0x1ad423d86e9168a) (w 0x108c2a0844111b2 0x170451887e9105e 0x1ad63f883251b9e 0x1fa40328d410bc9))) (q (q (w 0x20bc5d18730905f 0x1bea417c7e70fe2 0x157c6148a3f1046 0x14ac45c8c8103aa) (w 0x15dc2bc817d1b1e 0x1d4c2328b8f0e62 0x2abc61e85430a0a 0x10f435a87e7105e)) (q (w 0xc9413887930b82 0x1fc42fe85b50f82 0x31fc31c482f8b4e 0x31f465b832b0fb6) (w 0x8842bc87731432 0x1cc406180650bfe 0x222c2fe8793064a 0x341c65b45ff8bfa)))) (q (q (q (w 0x1cc4032877301be 0x17fc3f48ba3064a 0x1fc441786b50fce 0x1dca2ffc5a70f82) (w 0x9c45ec8569133a 0x1ad626a8dd1064a 0x20be4ae88df1791 0x5c00f89bd1501)) (q (w 0x237e24e89b49117 0x1f9c4dec60914a9 0x1ad62d387c10d6a 0x1ad43f48ad50e41) (w 0x29722ffc5a70bfe 0x15b469146b58af2 0x2abe47083669463 0x51a56ac3970a21))) (q (q (w 0x11d421b447388e6 0xa3455c40a98152 0x19960d8866488eb 0x2c5255cc2af1a69) (w 0x15045484b1599de 0x2d162a58cf29523 0x28c21d2c0ef0749 0x106c6a34a318a9a)) (q (w 0x90e578824296f7 0x1e62578c31d1201 0x2e442747998622 0x1afc5008bce909f) (w 0x267c57885431242 0x15a45dd499f851a 0x6145ec84870846 0x1dac42e854104e2))))) (q (q (q (q (w 0x150c2d689210c12 0x373c3ec499f933e 0x17fc192899f1717 0x224419582b6933f) (w 0x2b3e2518639159e 0x18f25ebc0651919 0xe6451f81d504e2 0x22243308c0b97d6)) (q (w 0x30365eb86390c7e 0x1e2a607c48709c5 0x3044377867d0fee 0x108c5ec85410ad2) (w 0x30343a489cd10ba 0x373c19288070a86 0x34524cfc99f1716 0x46c3324b8b8656))) (q (q (w 0x24e61578d611272 0x24e45628c1b1239 0x17f43bc8aa717aa 0x271249cc28d0536) (w 0x23624e2c74900ca 0x244442e84871946 0x21943ec89c5173e 0x17fc21e82af1272)) (q (w 0x232c31c4911933e 0x63c51281289197 0x30ec36049c58196 0x1dac0c2848709c6) (w 0x14c0318725138a 0x77442e8423137e 0x2f043a4853f073e 0x2f043a48b9f064a)))) (q (q (q (w 0x26fe43287d9100e 0x1dc24e2c4a31061 0x2362512c3251b42 0x2dcc4998309138a) (w 0x1ccc5d189210ffa 0xc941ad87ff0f2e 0x2e723cbc5fd0b6a 0x1940728bd7159e)) (q (w 0x303a4e2c7970bfa 0x6141b3868d11ba 0x108c174831d0ec6 0x248442a893304e2) (w 0xc942fe87411746 0x9c421186c8954f 0x2362567c74f030a 0x25dc12e896b0946))) (q (q (w 0x2b3e18e82e9159e 0x2b3c5cec4870e95 0x1ca44908933063a 0x21a419589b301da) (w 0xe7c19285fd09aa 0x21a655381dd0a7e 0x1e021d8c3330761 0x21a41d887291746)) (q (w 0x271455381dd073e 0x1e5e4df83250f2e 0x1f3c0be8c1d0ea1 0x16d41928a250ca2) (w 0x121c69887708ca3 0x1f3c499831d0ea2 0x19443978ba31242 0x1e5c3e887c3073e))))))) (q (q (q (q (q (q (w 0x267c48889bf0bfa 0x29b2328c5ff064a 0x108c0f447978ad6 0xc946678781095a) (w 0x18aa488c9bd10d3 0xefc0ea86a11396 0x36407183830592 0x1c842f284b701a6)) (q (w 0x2dec47c8783073e 0x16b429c891104e2 0xc946678065051a 0x333c3ba88690c12) (w 0x22545eb45e5864a 0xc942f2833501ca 0x121c2b48b748bcb 0xb1a434cbd9030a))) (q (q (w 0x14cc19589810236 0x2a945018cc5179e 0x17642568bd90ad2 0x29d42828543051a) (w 0x2224680852e9223 0xd9455586870ad2 0x1e040b684bd0672 0x150413889110ec2)) (q (w 0x141453a846711d2 0x2446192843d0a86 0x108c6d3882f0f05 0x1c8425e87809267) (w 0x9c449989411303 0x244619285e51222 0x108c138882f0ee9 0xc9448887fd105f)))) (q (q (q (w 0x1ca2499c9bd1223 0x24cc4a08721097a 0x244426a85e5173e 0x107c02e8cca9223) (w 0x12b46008cc480bb 0x150413887811267 0xdc1c1499f864a 0x19f44e58889182a)) (q (w 0xe0a01bc6ef0dc6 0x22444448c151a3a 0x309c1db820d0cba 0x143c2ab81b5006e) (w 0x9c42a0838f0a16 0x162c1ed8590806f 0x53421d86af0dd2 0x5361af836505ea))) (q (q (w 0x5341dbcb6b0d0d 0x22d419a899e829b 0x1e0a1edc3251222 0x142e19288b5125e) (w 0x1b8c0a682430875 0x1b44493838311aa 0xc4c29084b701d2 0xe7c1d28bc70ad6)) (q (w 0x142c42a80e983ba 0x9c42a083ff11f2 0x17941c085c107b6 0x5361928911066a) (w 0xffc0744243937a 0x1d0c3a0854104e2 0x90c61a83350702 0x24440a684d50c12))))) (q (q (q (q (w 0x3a62f283250b82 0x53621e846714e9 0x12b40a688691a79 0xa6c4de83250f9e) (w 0x333c3b8414d81d2 0x369c3e78b9f0e5e 0x3a4192814d0fa2 0x90e45a8770829b)) (q (w 0x17fc32880e9029a 0x5362d387e681d3 0x264a1d2c92113d5 0xf6e64e843d020e) (w 0xe922f2cd931b21 0x45a1d2c0e90a92 0x119a328c18700c2 0x15241ed46af8c12))) (q (q (w 0x14ec2f2835087b7 0x10f42a485b108ce 0x152464e8a090bb2 0x215c2f2840286a3) (w 0x365c3a18801173e 0xf6c2ec843d06a2 0x15a44aa877286a3 0x169c201c7e917b2)) (q (w 0xe941a8853b029a 0x10746cb414d81d2 0x1cda0a6c0e9029a 0xf6c0a686090652) (w 0x1aba0a6c0e90a92 0x31446ad85b1024e 0x534093c837038e 0x3a621e80e90a92)))) (q (q (q (w 0x53636080d31299 0xefa194c1d518e5 0x1762a083bb00ba 0x81a1a8c88d10e1) (w 0x5f408843a58a7a 0xe6c370857487b7 0x309c11c832d0662 0xd9443884410356)) (q (w 0x1a3c44486e906ce 0x138436686c10d8e 0xe6e21182710a82 0x1d643b280550ea1) (w 0x24642e08d4d0172 0x121c49840558156 0x1543a48727095a 0x1c9a02ac0ab1232))) (q (q (w 0x35b402a81850316 0x42c3e1405581a6 0x42e1fd88071002 0x2ac48c80551541) (w 0x296202ac32506b6 0x2d0432184390d9a 0x15040328423022a 0x42c07288a90fb2)) (q (w 0x24ca085c3250316 0xcd43a082710a82 0x1cbc3a48733125e 0x42e02a83250216) (w 0x107c3ea880b0d41 0x141401bc03714b6 0x2dec25b88550a86 0x39445985411a52)))))) (q (q (q (q (q (w 0x21743fe8065066a 0x42c39f88570f9e 0xc942ff805507f6 0x11d449d405581d2) (w 0x2f22085c8e906b6 0x1b0435b841d8846 0x328c08584431112 0x2a8406988e9087a)) (q (w 0x42e055832506b6 0x3dc08584750df1 0x17fc1ad8aa101e6 0x15407480ab064a) (w 0x42e076878a80ab 0x323c3c54441900e 0x11062208807064a 0x142a2bac82f0649))) (q (q (w 0x15d419a88b5133e 0x90c3e1450b864a 0xd92220c4410a16 0x774421414b8296) (w 0x22d43c0450b873e 0x1abe42e87fd0aeb 0x1d3a02ac0550882 0x20c2220c72d0172)) (q (w 0x23643ff46b78bfa 0x6141cd46d196e6 0x2b7a1cdc85f0ec6 0x223c1cd46e18cb2) (w 0x1adc25186d10dc2 0x150c184831d158a 0x16b467785391786 0xd6c2da80e90156)))) (q (q (q (w 0x17f42ec85ff064a 0x128c32c439b80aa 0xc2456287d10d6e 0x16b429c8bc30a86) (w 0x2ac2fe839b0f1e 0x17fc192835b01d2 0x295449c439b80aa 0x15dc5c746598bfa)) (q (w 0x1e0235bc5050a86 0x36fc0ee839f0762 0xc942ff86590ffa 0xe6c2fe87cf087a) (w 0x2e43a8405580aa 0x1974106439b8e5e 0x370c1cf827117c2 0x1721d8c0b900ca))) (q (q (w 0x77c34b84b70706 0xc4c5f0872107fe 0x2504059839f04e2 0xec41c087430e4e) (w 0x6d429c854301a6 0x1acc4c485ad1ae2 0x2ac6258d690736 0x176192860909aa)) (q (w 0x2ce581857b1719 0x75427f8167134d 0x14bc298840b080a 0x2d845b141df8af6) (w 0x1940ef800f0026 0xc9430480b3066a 0x2ce072849d055e 0x77e0ee839f172d))))) (q (q (q (q (w 0xffe43083b18a82 0x1e0a34bcb7f0575 0x150434b81dd116a 0x2cc1ff833500ca) (w 0xc9426a85c101ca 0x165c2ca89070292 0x1ca2059c609183a 0x1f621ffc749116a)) (q (w 0x237c1ff80b30486 0x6d40e8855f0a12 0xc7459185d7035a 0x2a72059c609093a) (w 0x12dc01b424383ba 0x150c2a088b316f6 0x19412187630a0a 0xfec05c80e50eca))) (q (q (w 0xde1928335055e 0x249c4de850b0e81 0x9c42a0814b0d0e 0xe6c19a80370e4e) (w 0x2ac02e80b31ad2 0x17fc192805501d2 0x10da01bc055173e 0xa3c24985a10026)) (q (w 0x25dc11788ed1632 0x1adc5c78c990af2 0x1762da85050a86 0x17443080b90e81) (w 0x35bc19980ed0486 0x10f4220839b0d66 0x176419284d50b82 0x2e8c30485b5183a)))) (q (q (q (w 0x10f42ff80370cb2 0xd5a01bc05501d2 0x33444a8805585b2 0x2ce19a896c80bb) (w 0xda0a5c5731555 0x4243dc424398a2 0x90c2fe87f1095a 0x42607480bf0fd6)) (q (w 0xb1410c829304f1 0x346408487368487 0x307c01a410981d2 0xdc07480bf0fd6) (w 0x365a074c1090c12 0x18240748743183e 0x110a074c0370212 0x42625683351426))) (q (q (w 0x248429d85e50fd1 0x14ec20142798a72 0x24843f882790fb6 0x1f9c3f580350a72) (w 0xdc074843d0b4e 0x3a601b80e91846 0xdc074843d024d 0x1d8a01bc0370a92)) (q (w 0x19ba074c7410172 0x1bea093c26d04ce 0xcac2f142798af6 0x14d42ce8569059a) (w 0x110c1cc80d30a66 0x12b444488b11316 0xd5e009877a864b 0xb142ce82930ccd)))))))) (q (q (q (q (q (q (q (w 0x35721ffc1f1123a 0x52c336440384ba 0x364453414b8caa 0xbac177814a8883) (w 0xe645a4414b94c6 0x27fc51f850f0a17 0x2cc431f81d5036a 0x150c28281170a56)) (q (w 0x1df22b9c54100ca 0x9c42b9859582e6 0x1cec01b87cb006e 0x27cc4064573806e) (w 0x17fe6b384e08bcb 0x44232cc34f1b99 0x37c270869790ea 0xdc3e546d1895e))) (q (q (w 0x12b44fd8b588dc3 0x1942118a551186 0x150c1c286e10b82 0xe162b9854313e6) (w 0x1cd2181c1950605 0xe162b983851ba6 0x15ce032842316b1 0x2422370c3490e2d)) (q (w 0x247a13dc37b04f6 0x164c1c781b50aae 0x9cc2138a911662 0x27021bdc54100ca) (w 0x6bc164459380ca 0x298c1b247378362 0x20923a7c65506c2 0xdfa3acc4930932)))) (q (q (q (w 0x35ea3dcc3791b7a 0x236a405c1f10bd6 0x20be2a38d63009e 0x35f421e8d951015) (w 0x93c1174837870a 0x1d3c0a58db09087 0x1b3402d868f0c3e 0x62c21184e116b2)) (q (w 0x110440083fb01c6 0x229c40384ad0316 0x35f42fe8807095a 0x1f6c3fe87f30316) (w 0x35f2071c385106e 0x363431f414b8c12 0x194403084270883 0xe140a580e2906f))) (q (q (w 0x21863058d7c81c7 0x1952071c38501c6 0x12743ae465584da 0xe341c488da90d3) (w 0x7060e08c70911b 0x19b2201c4031981 0xd9a447c2ed05ea 0x340a32ac3610caa)) (q (w 0x8763a78655043a 0x1cd421187390e51 0x2484430873f0e92 0xe1407185470296) (w 0xdc6d6877c81c7 0x22443fb877c870b 0xdc40683850c72 0xa7c1188366870b))))) (q (q (q (q (w 0xe1407142ef85de 0x1ba41bd438590c2 0x2f5c3e5437b93fe 0x311c51f4655806e) (w 0x224415c81d51112 0x195407180e50c72 0x26ba071c38501c6 0xdc3f1438590ea)) (q (w 0x1d3e01b873a8cab 0x9e429940e381c6 0x18340cc87b884f3 0x202c2d64875862e) (w 0x98c5c5480b8a8e 0x14c38c82190486 0x18e436081151386 0x34c256818b0d0e))) (q (q (w 0x7c4405883d064a 0x1fe440687a50296 0x52e4308547006e 0x1a34121c29d0419) (w 0x45431f86410cc2 0x1df2192c271053b 0xa72459c03701be 0x1942a088b30b2a)) (q (w 0xa7601b87cb04e2 0x203466a886910e9 0xa742cac75d0f4a 0x38c05b8037087a) (w 0x26f441e414b8296 0x10f46e2429d806e 0x22a4406860b09aa 0xdc0a580e5053a)))) (q (q (q (w 0xa762a087d48297 0xc920a5c14b0ca9 0x287a192c0650a82 0x272c121486981ca) (w 0x10fc27042438d1e 0x90c35086cd13a6 0x108c0c58271064a 0x452454c54100ca)) (q (w 0xf2c26848b396ae 0x5cc19244d1878e 0x35f42ca87cb0efa 0x1df406f85fd087a) (w 0x52c42380e3016e 0x52e32a80e3806e 0xc960168029011d 0x862a080211115))) (q (q (w 0x2aba0a5c14b0e9d 0x1c422cac42304e2 0x35223a7c27104ea 0x9cc105488b81e6) (w 0x237e3048c3c91b3 0x442476cdcb1b99 0x740dd48cb9196 0x37c05b88a68377)) (q (w 0x1fde44887f6914f 0x23e607680e50e51 0x45a484cc510f81 0x18ec08b44418882) (w 0x6c418882a48c77 0x7745cb42a5835a 0x31fc31c8cb69223 0x150429d87d09233)))))) (q (q (q (q (q (w 0x246619a8918923f 0x1402497c4bd1a35 0x5fc3a049318992 0x5bc3bb49338ec6) (w 0x6143a549398eae 0x8dc2fc493b82f6 0x25065aa8792846f 0xd9c1b0826d1961)) (q (w 0x25b665e8490929b 0xd9a4c5cb2510d5 0x1ca2134c2f504d2 0x324a17ac17f02de) (w 0x5ec3b84993851a 0x13742408ae2933f 0x223c4a649b389c2 0x1dd41ec8776937b))) (q (q (w 0x18c4234861687b3 0xeec1e0801b00ce 0x6e1c0839f1a26 0xfe2033c0e517f1) (w 0x12bc3ba43bb8656 0x185e0a5874088d3 0x3492318c4a310e1 0x5b439449bf8ad6)) (q (w 0x270e0ce84fa9383 0x1aea4e2c2a50f25 0x288430f46bb84e6 0x22a42e340b5816a) (w 0x1f6419a87c29153 0x1a34194863c93d7 0x9c431f86410cc2 0x27ee20685808653)))) (q (q (q (w 0x16b2504c4231619 0x30ca2f5c5470bd6 0x169c4204a1388be 0x28862d18866943f) (w 0x14245a54a258bfa 0x296e2d68ac51392 0x1fac4208a251442 0x21ac40087b5143e)) (q (w 0x298e23187789443 0x2822548c5a50fd5 0x128c2f14a9d8a72 0x24a616589290656) (w 0x128c42f852908b5 0x2a9e2a685e3113a 0x24a455383390f09 0x205454e86e31162))) (q (q (w 0x2e7c5d788570b62 0x2a7623180fb0a9a 0x313420585290765 0x167c2d8845708b2) (w 0x102e23180fb058e 0x14e45368a7510bd 0x75423185b10a9a 0x217a553c40b0656)) (q (w 0x16c429c85291416 0x2a9c251845b0732 0x75423180fb0a9a 0x2a42205c40b0656) (w 0x219c20582c9051a 0x102e40080fb153a 0x14ba294cc431099 0x168c4204a0b8a86))))) (q (q (q (q (w 0x1a92294c52910ce 0x1e12352c0fd01fe 0x2a4a4c5c98b096a 0x114429981c5155a) (w 0x319c2a381f10d4a 0x1e120e2c28d1806 0x71442f84231a56 0x1a962ec898a838b)) (q (w 0x45405580d31ae1 0x190c3c28175022e 0x1f4c03286a50e0a 0x215c2ec884d038a) (w 0x287c3f541c58e86 0x28842058529038a 0x6aa0e2c801109a 0x1440fe440b8a82))) (q (q (w 0x29ea028c5310a5e 0x7cc2c741fd84aa 0x14a6116814283e7 0x1682352c0630e31) (w 0x1c2a42bc1b10366 0x1c524c5c18702e6 0x287e4c5877702e2 0x30fa294c0110a51)) (q (w 0x2cbc1174a218b6e 0xecc62a8a7b8692 0x28c0a080a708ba 0x6642948a210016) (w 0x16dc630849307a2 0x14a630684c10862 0x5040538a7b0765 0x220a053c3d10016)))) (q (q (q (w 0xd24053814305ba 0x2e642db84511966 0x29e249860d18c2 0x29c22e80fd187d) (w 0x124c2188c610b6e 0x16dc609860d0982 0x16dc42b84930c1a 0x1f92053c5290862)) (q (w 0x123a0a0c7e3006e 0x9cc29541438986 0x241450a87e485bb 0x18342db80a70926) (w 0x220e03087188a53 0x12f439d88a70fc5 0x124c482875d0efa 0x67c0b3860d0b6e))) (q (q (w 0xdc4238529006e 0x18342db81430a52 0x2b344b88ab0914f 0x20fc42383690e32) (w 0x41c510c0370f4a 0x41c0a5814314f7 0x18342db8493120a 0xc143e541438a52)) (q (w 0x41c0a1860d0cca 0x14a401b88a7014e 0x29c5cf873a814f 0x124c6098529006e) (w 0x2882053c60d0b6e 0xc143e587590cb2 0x29ea0a1c14b0c1a 0x173c2af88250cb2))))))) (q (q (q (q (q (q (w 0x1cec053814b0286 0x29e30683050f96 0xc440e6834906f1 0x18340538143963e) (w 0x1f2c2da8a20814f 0x183418281430296 0x183462840a7814e 0x18fc278837a8287)) (q (w 0x1f8c05b810d1732 0x6643ae81670c1a 0x1f2c02f877d01be 0x29c0d087190286) (w 0x1aea182c73b0f4a 0x18fc41f853d0cc2 0x6d40e6810d0dc2 0xbc58f80ab013a))) (q (q (w 0x1f2c02f83051636 0x1df438c80df0286 0x59c0d081990e76 0xb12017c7a5014e) (w 0xddc143805f8c36 0xc4430681cd0692 0x354c1b48b1f051a 0x266441d40a78b82)) (q (w 0x29a017c02f0c1a 0xbc01b8a1b0286 0xbc3068998805f 0x1ea401b87a4805f) (w 0x2cd401b8824814f 0x66637980a68287 0xeca017cb9f005d 0x3082182c405001e)))) (q (q (q (w 0x11c42694369898a 0x178a1bdc45b08b2 0x33ea238c4b10ae2 0x11441da44f18a76) (w 0x45400b8110876b 0x10062638400802f 0xa1a294c5051415 0x11522b8c2250452)) (q (w 0xe2c22a46598b3e 0x121435446658712 0x1fec01b87f88d77 0x19bc36e855c8dc3) (w 0x19be2fe8d7c8abb 0x5b4174890d054d 0xa6c19c83750a9e 0x20fc14682710efa))) (q (q (w 0xdd42a487ca86eb 0x20345d18847139a 0xdd653c84651592 0x20a465684ed14cd) (w 0x20ec07d8aa10592 0x2e8c56485af06ea 0x1e821bac28d08ca 0x6941e38407050a)) (q (w 0x10c41b684d3147a 0x2ecc0f78a670bda 0x32c4148cad189a 0xb24554887d1726) (w 0x35c2203c28d01f6 0x21f420389f7123a 0x1e9441d8c5b01f6 0x101e1ba828d020e))))) (q (q (q (q (w 0x1d6607984750d51 0x2e9c4fb87a51576 0x1d646b847a1851a 0x1d661468ba70f42) (w 0x9c417b8d0b06c5 0x17f43be8845095e 0xdb44068d27108e 0x299c41f87cb02ce)) (q (w 0xb2419581fb03de 0x32c4148d7515a2 0xa6c2d78759121a 0x101c1ba883d051a) (w 0x247408d89f686c7 0x1d6614682c50592 0x1f2c2a08c011821 0x1ba45d8883f03e2))) (q (q (w 0x108c27086c10d8e 0x12bc2ec894902f6 0x27dc48e8ac68f43 0x7ec0fb85271052) (w 0x22143ae4527851a 0x13645e4848d101a 0xa342118bb10d82 0x2114293883f095e)) (q (w 0x1d643d085ad14b6 0xdd441e87a50efa 0x20fa293c363080e 0xdd441e88471b4e) (w 0x2782203c527080e 0x1ce4406834914fe 0xa343d289f7054e 0x101c3be8527108e)))) (q (q (q (w 0xdd61ba883d0846 0xdd408d8a9b1051 0x46e1468363080e 0x143a1b1c2f1104d) (w 0x70435443758a86 0x222c1ff80f70242 0x211c3d285471016 0x2f243be41c194ea)) (q (w 0x15a460886ed11ba 0x316c2d6894917b2 0x7043e585410846 0x29d4232883d020e) (w 0x261c16d8a708383 0xdf41bc823d045e 0x70216dc34f15b2 0x7063be8c970a86))) (q (q (w 0x150c0e085e505f1 0x32fa0e0c11b0fc6 0x8840fb871704ba 0x149e08d89b0880f) (w 0x20f22f2c17b0ef9 0x1df20e0c1c114f2 0x1de417c4759904e 0x20ea3d0c11b0fc6)) (q (w 0x1e9425184bd14c2 0x209e179835e904b 0x20340bd827116f1 0x21145cf8baf107a) (w 0x211c54488250a4e 0x70432687cb0f42 0x367c3be45278efa 0x70441f8c5b0846)))))) (q (q (q (q (q (w 0x149c232883d020e 0x33d420884e48f43 0x255c165859917be 0x211c3d0880d069e) (w 0x119462d883d1b4e 0x70441f81070a4e 0x1e8661c880c8a4f 0x47c6d38ab9108d)) (q (w 0x20ec0e0883f175e 0x20f4406852701f6 0x46c3f182f90f42 0x2224360841c8f43) (w 0x1ac220ec4af0886 0x34c20e46b1873e 0x149c3be80fb1076 0x9c42a7441d8f42))) (q (q (w 0x152419c87cb0a4f 0x20fc5d185b1108e 0xbcc232877d0382 0x107441e8b9f108a) (w 0x46e08d87e30f42 0x25d20e0c09d0205 0x1c4446441d8052 0x222c0f882171936)) (q (w 0x2dc68383da842f 0x37403287c287b7 0x1e860ba8111022e 0x20960d781b30a65) (w 0x1334445c4cb139d 0x29e62180a6911b 0x229e0d981af0a6d 0x3432482c5a50df9)))) (q (q (q (w 0x8b40d681b10446 0x366c039828892af 0x6b40068223042a 0x1eea144c227035e) (w 0x152414449758b4a 0x255c4ba86fc8513 0x1c00884630ef2 0x150c6bc49b1801a)) (q (w 0x6cc0d682230b82 0x4437586de9417 0x1e4a375c00d000e 0x286e2e085a512ae) (w 0x9c42b588d30cf1 0x29d435386f119ce 0x3400380110a92 0x16c43d68539066a))) (q (q (w 0x1bac3df84631886 0x6bc6da8a3e9443 0x28843dd4a61844e 0x4435589b11436) (w 0xfe24d8c00d000e 0x1c00886df06b2 0x8b61168227001a 0xaa44ab80371051)) (q (w 0x1ea40d6800d0362 0x145414442a99362 0x20a62ec822d055e 0xcd441483d30d4d) (w 0x3435585d9045a 0x329a116c011000e 0x15a441387bb0c62 0x2654343839f0a42))))) (q (q (q (q (w 0x19e433d88910daa 0x1afc4d887a919ce 0x77415486fd045a 0x4435582710a7a) (w 0x25421e9c00d000e 0xcac4ba86318bfa 0x1afc28a822707a6 0x1cb415486fd045a)) (q (w 0x8b600680070022 0xabc11682890f1d 0x209a116c72d0a2a 0xe7c22286b90d1e) (w 0xf4e13886a68513 0x1e9429d82891b2e 0x1ed400680070022 0x1cdc06983f90656))) (q (q (w 0x111625786b08513 0xa243dd46b982f6 0x1aac11686df0332 0xaa437e89b10f52) (w 0x1cb40088007001a 0x1eec01b86a88333 0x1ea40cc87b11416 0x1c008872d1362)) (q (w 0x168c3d24199801a 0x6bc00687aa845b 0x10c41eb42898366 0x132c26683d68553) (w 0x78c1d1852087af 0x1aae2a4878e83c7 0x16cc36acda70f59 0x18a22d9c1990e5a)))) (q (q (q (w 0x1afa314c1dd073e 0x1c0cc85b30f5e 0x16ce2a48011001a 0x1c00886290d4d) (w 0x16ce07685b3001a 0x18143df84231305 0x2ebc3dd848518a2 0x1eae39684630332)) (q (w 0x1eac3d6860f18a1 0x1dbc2d986cb0332 0x1eae0068011000e 0x183c3df896f0f59) (w 0x118c0cc8b93174a 0x1eac35381dd0e5a 0x1c00885b30d96 0x44354876f001a))) (q (q (w 0x1e522d9c00d000e 0x30e40cc47958846 0x1bcc3d486d50e5a 0x66466b87bf0e5a) (w 0x4400680070dbe 0x22745ca8be08dab 0x16cc36a46f39162 0x1b562d187ba8b67)) (q (w 0x1dba116c22d0f75 0xbcc4a047ab8966 0x6b449f482985d2 0xfc078493f8366) (w 0x274c0b08099087e 0x45408b862b003e 0x190c4e5896106ca 0x17fc37786e70d1e))))))))) (q (q (q (q (q (q (q (q (w 0x1a9c03282711822 0x3400380110a92 0x62c29c85690f3e 0x7e211835b0332) (w 0x9c46088b4f0ddd 0x62c21186ab00ca 0x15a429c835b0332 0x5866c381aa8133)) (q (w 0x10fe286893f0acd 0x9c44e98c6d06c9 0xaa45b049578316 0x1ec436585370752) (w 0x329c3df856b095a 0x3400380110ad2 0xaa625181b3035e 0x1dba1e9c3d302c1))) (q (q (w 0x264287496f895e 0x248204cc1b3035a 0xf1c1cb8099003e 0x1efc2fe8ca716de) (w 0x1dba00fc0070946 0x1a9a00fc01f096a 0x14dc2a3839912ae 0x3400380110a62)) (q (w 0xd6c0cc81b3035e 0x14e42a383d28133 0x62c00680070022 0x215a1e9c35b0332) (w 0x14de2da88d10892 0x15a41e988251406 0x25bc365801f0132 0x89c00680070022)))) (q (q (q (w 0x209429b87be803f 0x15a41e985e30512 0x155c56a40998132 0x15a42c08589078e) (w 0x14ec11381b3035a 0x3400380110de2 0xf5c5938b188513 0x21c43658289194e)) (q (w 0x2643788bb70f7e 0x1a3c44488b10dd2 0x138436686c10d8e 0x340038011003e) (w 0xd6c0cc818b0846 0x1a3c4148360803f 0xd6c0cc818b0d9a 0x26ba04cc01f0f76))) (q (q (w 0x7c3dd80990d76 0x62c00680070022 0xeec00fc35b0332 0x1b7c199876e8133) (w 0x3400380110132 0x274c353401f803e 0x14c445385470732 0x178c5db85690f62)) (q (w 0x1b0436288b112c2 0x1bac37a817509c2 0xcac21181b3035e 0x88c57687bf096a) (w 0x1b7c00f83f90ef6 0x266008800d000e 0x1ea43908a610f61 0x1efc3bd84b50132))))) (q (q (q (q (w 0x88c36f83f915da 0x7c00680070022 0x28fc35b86fa8133 0xa260d7800d14c2) (w 0x1c3c3c7828317d1 0xe7c35881891222 0xa24378853b0b66 0x6b400680070022)) (q (w 0x26400f879b035e 0x88c21f4283887a 0xa22111c1b3035a 0x3942d987b1087a) (w 0x16ca141c0990506 0x1bc43538a8100ca 0x14e42a18549071e 0x170c2ab82230a22))) (q (q (w 0x1b0c36286f712c2 0x1eec174848d09b2 0x1e4c4e28b5d1282 0x6b400680070022) (w 0x7c3cd84230366 0x774599876e8777 0x150c2a486f10d4e 0x3400380110446)) (q (w 0x1efc195863087a7 0x28fc378880319ce 0x1c00889d30732 0x89e11381af001a) (w 0x89c1ebcc510f1d 0x19f44b083d30c16 0x136436686c10d8a 0x26400f879b0846)))) (q (q (q (w 0x155c47b86f0844f 0x22fc2eb87bf14c2 0x3400380110c16 0xf4c35d87ba87a7) (w 0x1c00f879b0846 0xf4e23d800d0022 0x1aa21ddc9750775 0xeec18b8015090e)) (q (w 0x1c00f879b07a6 0x89e113800d0022 0x16cc2318a750f61 0x24fc62443bb8e5a) (w 0x6b4003853907a7 0xeec113843f8366 0x4400382830d96 0xc5c5da4227801a))) (q (q (w 0x77c2d942838c16 0xcf42ef41df8d4e 0x182c03283d68a6f 0x12a43b743d78776) (w 0x88c03286aa8953 0x1a9a1ebc3d70776 0x88c2d9854900ca 0x1ea414480370de2)) (q (w 0x34003801107ae 0xf5e3d2801f0f36 0x1bc429c854903bd 0x1c00882890446) (w 0x26401b843d001a 0x35c08941df8f4a 0x78c1e183831ab2 0x1b9c321892712c2)))))) (q (q (q (q (q (w 0xaa42c486ef0dc6 0x6b428885570abe 0x108c3da879f0366 0xeec1eb87a50132) (w 0x1b2c3d584a9087e 0x34008800703be 0x30ac00a4099844e 0xe5c54082830d32)) (q (w 0xeec1eb87a5071e 0x1b2c21f801f0f36 0x34008800703be 0x25841c883c2803f) (w 0x162404c86e7078a 0x1e9421187b50f3e 0x1eac254843f07ae 0x14442af82a90aae))) (q (q (w 0x143c2a186f1044e 0x440d981ad003e 0x1e9436a800d000e 0x7e2dd8c52801b) (w 0x8b204cc0b70bb5 0x3600687ad014e 0xe24053c45f08a9 0x1b7a0d9c00d0716)) (q (w 0x116406980fb0d9e 0x1dec0b98c7b08c2 0x6cc25184c70d7e 0xf241e7838907aa) (w 0x11620d9c00d0716 0x341c5838908c6 0x62c0bd8c7b126e 0xf3c1ea81b31992)))) (q (q (q (w 0x6ce21e800d0792 0x6cc35f83390ef5 0x78e0bd877a83bf 0x88e35e85a30d51) (w 0x77c0f18cc90802 0xf3c1ea81b30656 0x29a0d9c00d0792 0xe2c1c481df898e)) (q (w 0x36e43534227801a 0x8b60d9836504e2 0x1174629831f0201 0x121c25185d31a7e) (w 0x108c52c84e108f6 0x6cc1c484630dea 0xf241e782271992 0x341c585fd07aa))) (q (q (w 0x1de434688dd0b6a 0x1a9a116c6a9045a 0xd9413889730a92 0xe344d786cd0d1e) (w 0xe1c35d83c90366 0x89c66486bd001a 0xf241ea83cf045a 0xccc3bd422d801a)) (q (w 0x264c1114283845a 0xe341c582830dbe 0xa264828283801a 0xcac1448c290d79) (w 0x113c3bc42a9845a 0xaa614486bd0552 0x1a9c2f5891b0c61 0x1aa421180bf03d2))))) (q (q (q (q (w 0x128c3bd83330dbe 0xe2c1c482a908ba 0xf241e782271992 0x8b4195800d07aa) (w 0xa2435e82830dfa 0xa2453186bc83d3 0x89c0f486f4844f 0x1bc42b4852883d3)) (q (w 0x22c46d985e3044f 0x12d421184e10d82 0xce40d9800d0712 0x8b60f486bf0ef6) (w 0x9c45b882271555 0x1a9a113c00d0712 0x29c25182270c9a 0xce41168cc908be))) (q (q (w 0xf3c1c483d50ef6 0x6cc006838b0792 0xada0d9c1e90d7e 0xd1436f41e98cee) (w 0x89e21e80fb126e 0x341c5838908b1 0x187a113c463044e 0x160a116c0b1017a)) (q (w 0xa0e299852f04b2 0xf3c1c4838d0a86 0x34aa144c5d9001a 0x1bd43bd82a98846) (w 0x332414486f1044e 0x15243058972844f 0x2934113428998a2 0xf541e781b31602)))) (q (q (q (w 0x1bc2113c00d0792 0x22c45db85e31802 0x5d421184e10d82 0x3ec37a877b096a) (w 0x134c22e431f844e 0xe2c1c484d5063e 0x341ea83cf0bb2 0xc7c5268cc8863f)) (q (w 0xf541e781b31602 0x178218fc00d0792 0x128c22c80d3103e 0xe2c1c480a708be) (w 0xc7c36f8227001a 0x29c2ec84d2814f 0x29e00683d5079e 0x117433284630201))) (q (q (w 0xc7c1c58389014e 0xc3c69f40a7801a 0x89e05580b9054e 0x45414680dd0dbd) (w 0x1b3405f86430dfa 0x5d40328b530ae6 0xb2c1888298863f 0x94c114825906ee)) (q (w 0x1af46e58bab12a2 0x128c227877b063e 0xa2452a86a718a6 0x2c0430283870b5e) (w 0xf241ea83cf0366 0xe2c05386bf0b42 0xa26354838d001a 0x1dec0ba80dd10f1))))))) (q (q (q (q (q (q (w 0x40422e431f8946 0x341c583890203 0x89c5fa438d820e 0x1bf4366817501ba) (w 0x128c18f84d90ef6 0x6cc58086df071a 0x341e483d5079e 0x2f4a113c423090a)) (q (w 0x113c5ed85f90442 0x89c1a78a83058e 0x16d435e85af0b5a 0x1aa430282890b32) (w 0x6cc58080a70d7e 0x341e483d5079e 0x89c5c98c7a844f 0xe2430281df1992))) (q (q (w 0xf3c0d98b010716 0x1afc00683c907aa 0x168c35e40a7814e 0xf3c05386a90286) (w 0x89e00683d50792 0x45a144c4c11881 0x84a18fc1150d0a 0x334365438b83de)) (q (w 0x3dc6a2438d818e 0x3cc07b86ca8777 0x1bc03486ca8787 0xf562a488f28793) (w 0xd9a1ebc18d1485 0x21ba200c26f02ee 0x12a601b843f890a 0x832260c0b51379)))) (q (q (q (w 0x19445944d38d3a 0x17862a187a28a53 0x5821d2c2710749 0xf5a2f1c2710a82) (w 0x209a1ebc4251466 0x98c1bf463184e2 0x104422d466582ce 0x1945a14677881a)) (q (w 0x15c01e81148d0b 0x147e28f8b62807b 0x55a34ec3a9149d 0x51a353c09d0146) (w 0x156c2e1446f88de 0x14141ba42fb85f6 0x5fc032896686eb 0x1aae2828b8c8ab7))) (q (q (w 0x1aee3bc8b9b10b5 0x16ba35fca7510c5 0x5dc61846cf917a 0x1b7e19a854e8dab) (w 0x1dca00fc3d1003d 0x126c04046eb8672 0x97c04440818796 0x1bc652585f48113)) (q (w 0x222a37ec0df0d61 0x158448e8c291b9a 0x1de62fe87930abe 0x33445d7844f0595) (w 0x2f2c4a887db04b2 0x132c4e783e9093e 0x17f46148a191b9a 0x1de63ed87791696))))) (q (q (q (q (w 0x314c13884a31975 0x1f741e383e91796 0x1e7e1388bba8f37 0x31443e084230a82) (w 0x132c65347ab8fba 0x1e6c3d584a10ad2 0x1f043ee877302f6 0x1de4628832b1b96)) (q (w 0x5042fe85b50f26 0x2d2c174847b09aa 0x15450c47798292 0x150c2c040558bfa) (w 0x1e6c25083d10b5a 0x16d4195890909aa 0x334402a82e90bfa 0x22e43bc82af0292))) (q (q (w 0x1563f78b4b0bb2 0x273c1f48bcb12a1 0x1546148dcd0996 0x22e40a085fd19a2) (w 0x5243f78b4b0bb2 0x1e84251887680ab 0x1cc406187731852 0x1545c98dcb18a2)) (q (w 0x5043f185fd0f26 0x1de4157814908f6 0x1563f785d91172 0x1540bf8b930e61) (w 0x1563f781410bfa 0x273c266857d194d 0x1d4c4ee820f092e 0x1e4c45c8b4b00aa)))) (q (q (q (w 0x5042fe85b50bb2 0x14ec5d040558fde 0x1adc27187e90d8e 0x26d423d8497139e) (w 0x83e21185fd0f26 0xf442368bed16d9 0x5ec1078c810942 0x1f7411782e10ee6)) (q (w 0x329c6e5856904ba 0x157c2b0888d1852 0x17f42da87930aae 0x1543f7814109aa) (w 0x15462187e680ab 0x227202ac7ef0282 0x19543f7420f9162 0x19561388cc488db))) (q (q (w 0x1de63fa84b50ee5 0x1de402a86eb0fe1 0x1543f884230ad6 0x138c10786c08dd7) (w 0x5ec3b947938846 0x44402b80ac8f37 0x18e420c8017022a 0x2cfc27084dd1972)) (q (w 0x5e25a80dd0616 0x1942375c79b0dd5 0x3142309c4250c26 0x1bac3ee86518c16) (w 0xee458346eb8fde 0x118c63343b9871e 0x101c5018cbe8f43 0xcac3bc440788a2)))))) (q (q (q (q (q (w 0x14d42ce856907ee 0x1fc40f8840711b6 0x2b8400b877287ef 0x1f8c1fb87db066a) (w 0x1fc42a387eb0fbe 0x21843ee879b00aa 0x1fa43d087310fde 0x108c23687e50dd6)) (q (w 0x5e37587e918ce 0x41c06184870799 0x5fc00b87c100ca 0x27a2061c7e30ea6) (w 0x108c60843cd84e2 0xfde3f4853f106a 0x14fc41a84230f3d 0x1fc400b87c10fd2))) (q (q (w 0x2ebc3ee818500aa 0x1fbc061873108c6 0x1f8c243846d0fca 0x30045dd45358ea6) (w 0x150421182710dd7 0x6143f184870a6a 0x1cc42318baf0fba 0x1f943f787530186)) (q (w 0x30e00b87c108da 0x5c3e085410dd5 0x1f04138879b0846 0xf418f4535802e) (w 0x1f5408b862b0872 0x1f7c39880650316 0x1f0413884230a82 0x258437789cb0c86)))) (q (q (q (w 0x1f9460881a70dce 0x1504061814908da 0x300400b87c10846 0x374c3ee40c38a6a) (w 0x1dca061c7ef0186 0x1543f884231a56 0x2e4c39880c30fd2 0x11b43f287ef0c16)) (q (w 0x22c45dc8772863f 0xc7c3ee83f70dc6 0x30c3f480550fe2 0x1fba00bc0170f82) (w 0xce45b840558282 0x1f9c62180548187 0x30f200bc7ef002e 0x5cc4ad405588be))) (q (q (w 0xc7e0b980c28283 0x165c62b852503bd 0xfde523801683bf 0x143428783eb0839) (w 0x1a7c290441d8392 0xdda236c53f13a6 0x26ba290c5f50f7a 0x9cc67e45258b26)) (q (w 0x164e5e885de8a6b 0x138a315cb0b0d45 0x30dc1d946978d2e 0x104c044469f9712) (w 0x16c02b86188113 0x101445088868dd7 0x10a44a144058812 0x1cc630088ec8853))))) (q (q (q (q (w 0x1d4e25a817509c1 0xb062cf82c108b9 0x13623b9c3c718dd 0x334a3bcc4b10832) (w 0x1fd23cdc5050a8a 0x3f4164479f868a 0x9744b547a1852a 0x1eae2da85f71902)) (q (w 0x20a20cc4191709 0x1eb60488095031e 0x20223dac33506c9 0xe5a3dec5050a8a) (w 0x1aa23dfc02d07da 0x1f0604e80250082 0x210a3edc5990589 0x337a3eec2d9047a))) (q (q (w 0x9c4608820b0ad2 0x1f8e1de81128fbf 0x1f9639e80b70ebd 0x1f9e28281cd1b01) (w 0x7dc52e825d0599 0x1fa616c890e84bb 0x2843f480a510f9 0x243c04e887c8143)) (q (w 0x2842d082df05c6 0x8ba050c28d0a0a 0x4400281f70fce 0x27416442df8142) (w 0xaaa171c2df051a 0x91e0e6850d048e 0xb8c1238aa5045d 0x4405082df0a62)))) (q (q (q (w 0x2262008c28d0a0a 0x160a050c1d10e56 0x14c402783ad04ba 0x141414681fb0a66) (w 0x1aa401b86ca85bf 0x297216fc01105be 0xaac4bb81f704f2 0xb7c00181d10e56)) (q (w 0x8ba13cc28d0a0a 0x91c15585670612 0x143c286872b072a 0x6bc0fd838903a2) (w 0x1414298852f14ba 0x355a0d7c011051a 0x15e448e80a912ee 0x326413c8c930b6a))) (q (q (w 0x2a60d7828d0a0a 0x14140e6872b048d 0x280429941af851a 0x88c146850503f6) (w 0x141405080a90022 0x271a050c00d051a 0xc242b340a9875e 0x2cb41ca82ab0a1a)) (q (w 0xc628283870062 0xc428781d1014d 0x20940fb81af045e 0x2a4008828d0a66) (w 0x159a018c5050142 0x2421885a10b92 0x143439583950556 0x6bc1c481d10a1e)))))))) (q (q (q (q (q (q (w 0x14140548011051a 0x4605080310752 0x4400381ad07a5 0x10c426740078a0a) (w 0xc62168a8c8023 0x2bba050c2710bb5 0xca408b40a7945a 0x16fc1e88582835f)) (q (w 0xd244f089d48447 0x9e625e8aaa848f 0x2bba16fc1730e95 0x20ac55042e385d2) (w 0x89a184c28d13ee 0x28b2194c0c9019e 0x6ba1a4c14102e6 0xdc39e41af80ca))) (q (q (w 0xdc3e643898e76 0x9c456d43ad8f96 0x1e2a1800687a7 0x133e2d085f10599) (w 0x143e38e81770f01 0x5822e4c5a510a1 0xfb45e5416182f6 0x1a6c20543ed87e6)) (q (w 0xfce4b88ac113a2 0x1cbc1f98afd0121 0x8a42df43f38ad2 0x150c35545f19406) (w 0xa9c14882268d37 0x2e4a354c2ad03a2 0x13c1da46ab8c16 0xf0e07d83c2876b)))) (q (q (q (w 0xa22152c2a51909 0x133420242898862 0x91e1a68246880b 0x296a365c49d10e9) (w 0x152c2ae47e78bfa 0x20600280808a97 0x1a122aec53b137d 0x33bc18446858a7e)) (q (w 0x1fa629d8be28613 0x1b42128c26f04a1 0x62430946d182ea 0xf5e0c683d68c27) (w 0x1fba02ec05d0579 0x89a15ec747017e 0x71c6bf47eb8012 0x2a8a3f7c505113e))) (q (q (w 0x12d43cf47f18442 0x4540708d588f3f 0x2b45fd4803822e 0x200c02d805715ae) (w 0x12140c586a3078a 0x154a056c48308fa 0x16c02b86211ab2 0x169443145539006)) (q (w 0x127418e815e9007 0x288c23185e09013 0xb4616882b68bc3 0x31aa40fc0cd0559) (w 0x20960be83351672 0x20fa413c6eb0cd1 0x310c414c84b006e 0xf1c62b8bee9057))))) (q (q (q (q (w 0xce413c48358b2e 0x210e202850084f3 0x215e27e83e30a01 0x219c43ac53b1b2d) (w 0x10743f78a0490ef 0x21dc43185470a0a 0x21de42888450fae 0x193243cc3351809)) (q (w 0x21de3eb887708be 0x61e0c382750f69 0x221e25188ab0f11 0x21dc03289190f11) (w 0xfa41f78bca9117 0xfbe43b83b110c6 0x13fc1f283e11795 0x221c445886f0c06))) (q (q (w 0xfbc43b83b110c6 0xec4605886287c3 0x18fc33086391112 0x3941f08167022a) (w 0xf8643b874700ca 0x2e6c43788b50f11 0xf861f083e588ca 0xe5c627800314f9)) (q (w 0x14142a18973071e 0xabc10183e10a82 0x21dc1d8886300ca 0xf841f2874687c3) (w 0xf9652a886287c3 0xb6c54c81ff1505 0xf8442842db81ee 0x2c00180f9160a)))) (q (q (q (w 0xfbe61a84d5117a 0x2a140bb82e9185d 0x3345d681310e46 0x214465086bd0f12) (w 0x135445e846507c2 0xfbe1f780d3186a 0x11946b5828d14d1 0xcd41f744ff802e)) (q (w 0x135445e84ff100a 0x5c61a860310de 0xce45af86d487df 0x30d445e860310de) (w 0x35aa27fc87709aa 0x1c8c27f880508ea 0x5c1f7819d0f12 0x1f7a1f7c5a701a6))) (q (q (w 0x1a2c43189790dd2 0x166c2a080b30d12 0x116425186d5084e 0x1a40228caf0e46) (w 0x592022c053066a 0x2142059c53d03ba 0x1e24656856b04f2 0x7ec0b384ed10c6)) (q (w 0x31c06686bd14ce 0x119414683090592 0x9c4301886f0c1e 0x21dc26a8c35117a) (w 0x5962d3801707de 0x1a1c4488d110d7d 0x9c4232816706ca 0x594402833510ee)))))) (q (q (q (q (q (w 0x180c43784d5117a 0x1143c441fb986a 0x31c35e83e110a2 0x7ec097812b14e6) (w 0x169c00b8165100a 0x22f4232887707de 0x30d4301886f09aa 0x77435f4045908a)) (q (w 0x218c0ee81a882cb 0x150419a845f14ea 0x21443c6886f10ee 0x28ec15d41a987c2) (w 0x293442841fb8c7a 0x206402287470762 0x22f41f288770352 0x1e220d4c4d50352))) (q (q (w 0xf863a3827981be 0xff440c8cb70f11 0x44c05580b9054e 0xf8464f88890c72) (w 0x5c146800710c6 0x21dc03281a9100a 0x117c42880450e8e 0xf8642285a7108a)) (q (w 0x2663b487c90131 0x2c3a1f7c1d50a55 0x176c00b8b3105d2 0x1da404c817d0172) (w 0x5cc0d7409980ca 0x2c5c55080ab0f12 0x13fe1ad828d17ba 0x1143a381730f11)))) (q (q (q (w 0x176e26a83e10d9e 0x190434681410f11 0x13fc15e85db022e 0x1943c6886f0132) (w 0xf8436782710a82 0x21dc26a81a9100a 0x2660228747108a 0xaf605583090579)) (q (w 0x6be0d7828d1409 0x13fe61e8c9f10c5 0xaf43c48173035d 0xf84367835b10ee) (w 0x1d1c26a81a9100a 0x13fa0d4c845008a 0x18e443788890c06 0x9c40328cb70692))) (q (q (w 0x21dc26a83e10d9e 0x26442880450e8e 0x1163c481a901a6 0x1c8a04cc53d156d) (w 0x2f243c441a98312 0x6be022885b0846 0x1774206840719c1 0xa4c30a85b111b6)) (q (w 0xaf60f88c2d0b3a 0xd2606680c70d79 0x36221f0c5410fad 0xa0c5b183c70006) (w 0x368c3c444ff8a0a 0x1e222edc04510b6 0xf942ed88c312aa 0x216c4318bd90ad2))))) (q (q (q (w 0x9bc4a543e5808a 0xf841cf83508bb7 0xec3eb83e503ba 0xb6a1a8c04510b6) (w 0x16bc1468ac3023e 0x322c143411f8b5a 0xdf41bc823d0de2 0x47c502423d869e)) (q (w 0x47e1a888050f76 0x47c143c4671749 0x2064022843d1182 0x110c44488fa823f) (w 0x9e4507804510b6 0x21bc022885b095a 0x53426e4279823e 0x121c3c4816f180e))) (q (q (w 0x5c14688850ed2 0x11442d886f095a 0x47c13c87470b4e 0x47e40c8351100a) (w 0x47c44486c1035d 0x53401d8870829b 0x218a01dc04510b6 0x169c00b803b000e)) (w 0x1dc351100a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,207993875794555024665588318212),(3,15503646901),(4,119860593524869),(6,163),(7,119860593524871),(8,1139534965237276850),(9,119860593524883),(10,702641815212294172),(11,12080611380),(13,56831149707677812535844767440579002384),(15,1153061707776245979),(16,436875554885640197),(17,7674638256168252850309),(21,98967322140813),(23,139103321989303),(24,68009641311112967805321352),(25,1062977070576533701),(26,6235476935654773530676),(27,16979255381),(28,10846928735012546469897),(29,1134999473396310101),(30,1261029338288168967),(34,16913277052),(40,71939646596776408078729384),(42,140752992346327),(44,10330559509787811454981),(46,633902377621482202309152112796),(47,77378373754336014643904687),(51,84628017354219986402648089),(60,386605299501656585157741767432309592686596),(63,8301958157414907936913),(64,8301958159064376705157),(68,16040190086),(69,2576128490155799620174094440783916),(75,515041091128496350622567727240),(76,13577375654783446548521),(80,2398346968101818671124),(83,19647258362691747821305864),(84,8560329705974398378119),(86,46525130028078520911665808566995312665),(89,572013781887410217),(90,1002816059063645395572853194758),(97,4685936901221194661919),(98,108211847831768195266109472),(106,10330559504839942021139),(113,76473081297118850762317849),(116,8486204919017993052181),(120,212945636025492529259076435972),(128,549710364954037452123342520454),(130,963869838073323654),(132,38387195238940657437827094),(133,1143983580423577623),(135,257515709270439689015296950280),(141,12282175572),(143,9297915686062572347456),(147,1842030526073356337),(158,127006949040225),(160,11806488200064138469401),(161,1139530566855147724),(162,8043649699386536173714),(165,1139537711398584407),(170,62870636581021727692275848),(176,33249297399054536035139615),(178,9298131858842538287143),(195,11806488200064608182289),(204,12886237208),(211,15503909017),(212,9297807599672186118169),(213,1657385142991986736),(217,968354193227153473),(221,1315075283132653581),(222,732948758678933967724783665156),(224,963853893275656326),(226,7181353014),(231,1062977068563013765),(233,810742502202318980),(235,1396185707164590121),(239,631425288949317887835567227095),(241,5387052824447534243873),(242,262460819745340580137078677510),(243,10847144907794660253702),(244,231451358846998),(249,1445715960773869616),(253,18740379562070184911118358),(254,1153027619224346784),(255,1035923583082487942),(256,1035927981531652230),(258,591805464999363113123472277637),(263,227057674805310),(267,70126220757662197494333593),(270,122113314269300151913193504),(271,307041168527758110209454997532),(273,9372081034555299414190),(275,9798992004),(277,1040433780048076967),(278,14942245541958624911366),(279,102266259734690),(282,1657385142991847469),(283,767600205018302563060527063081),(286,77380661164109203724566672),(289,8782540869556344792471200375939080),(291,869299743725363362),(296,31434469571377318393446417),(302,8560329682332415287446),(308,11806208965891655467037),(317,5192923322692747408753945948192913),(318,9408978994411810865312),(320,869296994543485073),(321,9371990951566763475142),(323,1148541064644665496),(324,1013430327178879111),(325,1157564207623217321),(332,837769598330101906),(334,1477224662806372377),(338,1139516820744831124),(340,572013784034697241),(344,8782540868951955669640180626825224),(345,19647332212727234408218646),(350,8560329687830309003433),(351,127006949040254),(352,8191322751510859112615),(360,1396149423549374486),(363,1878035133500973082),(366,1512804168423887241233),(367,702597278212522009),(369,1441255788969795616),(370,100067639189659),(375,96725429056282854917668884),(378,83569393541149),(380,16912121909),(381,1711436584051908637),(382,13208337187766832390185),(385,77378373722804218773086353),(386,1035947775090065607),(388,864791745917010068),(389,194072325898302),(393,572013783363665942),(399,4685936901221194653721),(401,11806479192864883712025),(402,7674732831760427630725),(404,99516339626118),(417,11806488200064943775769),(420,9297974248804807917692),(421,1148524020670759074),(427,8043708269819782529054),(433,4685909879623765975069),(436,77379554463065167384281233),(437,123159866179671),(442,15503753380),(445,76775054659769705311027350),(448,548888),(449,32039855016569794759639046),(450,154487894016032),(451,887298196832829572),(452,139102583455768),(453,6752301057431852613767),(454,7896021699202881994838),(459,13691822212),(461,6198808653876867432469),(466,10920936398134553395236),(467,12027736550504854511622),(469,8191327264457945718919),(470,139102583586856),(472,463918594066292761),(473,126457663250566),(474,126458401448087),(475,176480139984958),(476,13577844023095835795465),(477,824258248953766023),(478,92368640614409),(481,824242854582845526),(482,15053020595190753755202),(484,7895895594564756512854),(486,314470019275872141808069230633),(487,932334193106534532),(489,105562780344361),(490,12617949353),(491,3579082717203525869585),(492,9408979010347682152478),(493,31133049881308641494245398),(494,13577299091389214728261),(502,15503827085),(503,6161428715943240081428),(505,2665222198058567438432671676404197296056090648),(507,1474612),(508,12752183459),(509,1491011),(510,869298644079050780),(511,77077581330114941900103842),(512,11806208974137992667153),(513,1144041311764406441),(514,9445881502405955821775),(515,628943666177883989524696457382),(517,1657385142521823273),(519,19647073881740212246355976),(524,1585320400450224159),(526,1135034664614174853),(528,1585320400853245984),(532,12986944728738600034321),(538,176480139927614),(539,119861130453138),(543,9372080965826292457557),(544,31435023104301719850483720),(546,3800466176178926116886),(564,819708464871432246),(566,33249260505569135985737753),(567,121508518387858),(568,1720444883154100286),(569,122608030015634),(570,100617461899397),(572,9408852908469007302810),(583,9445881521098123124919),(594,119687567288493311217205314),(596,9371513496330056687701),(597,77078245444448234050519202),(608,3568500365629460897857599763771208290642575366),(615,631421661692140092147467862166),(616,123160269340877),(617,257506036793989633953746829320),(621,591805464999363113123472277638),(626,131407076245671),(632,1477237308465479748),(639,76776087749504222639866024),(643,76473118397801174584852612),(645,1477290092405784584),(647,1008885487811174433),(653,1860047126223708198),(655,70126220951332925597876375),(656,633902378359523111389961371836),(658,3579082704007507157012),(659,4685936901222134415401),(660,29319919473851127208026134),(661,1771072099553707761684),(662,131404995559591),(666,10920940888539839799313),(667,1720444884026351671),(677,4575283464424686731308),(679,4685936901222134415408),(680,2150098843603716468584700197396484),(681,123622995615119366364069913),(682,17614096554156082120614521895129235460),(685,257520848090832964249748480025),(686,227057674805335),(691,138554371571884),(696,102816216842384),(697,3579091711206761898004),(698,1008876141962518583),(703,139654017630414),(704,131407076245678),(705,139654017433774),(710,15680227917992737505328),(713,4685968447862754230310),(714,3579091724402780610592),(725,139103792013528),(729,10939588632),(734,19647258394216945212899348),(735,1144052860663316666),(739,3578983638010448519188),(740,138552827101237),(749,257511175503508768520681955336),(752,118207768871059),(753,4058720581118245281824),(754,53331951624225),(756,138553498271797),(757,1148544910854791318),(760,9372081034555299676359),(761,9445881521098123239623),(767,33249297399070480161701920),(777,3579082717201176887313),(779,9334863232799689334808),(780,1787965337157812228),(781,1153027620096827559),(782,262474118076930293647676858374),(783,1823994134176776196),(784,1842008532686258180),(785,1135031363059392648),(786,29319845686869884097691656),(787,8523404687681248616600),(788,463918594066292758),(789,381133865048022566926482073413704879431705),(790,3547445),(791,1265541734411264025),(792,11806479192865823432745),(793,3318029),(794,14093884489946423025695),(795,37480722203628425615786028),(797,18135842811238431282331656),(798,1333091880732508185),(800,3514649),(801,3547417),(803,3318043),(804,3416349),(805,3547421),(806,1769641),(807,3547423),(808,16980123817),(809,3252517),(810,314470019275885660303532736553),(811,3252519),(812,999917878962077875),(813,3350823),(815,2892073),(816,3481897),(818,1153027620095795233),(819,631419546256495266526410383522),(820,1783483730447679532),(821,122408425186410819356295234),(822,1819512527466643500),(823,140204712976553),(824,13614165527149926465544),(825,77378373754332164943773841),(826,1396151622304055327),(827,1076479072627450006),(830,3547447),(831,3252551),(832,1153061709319610556),(834,10920936392636995239961),(839,3547457),(840,3318109),(841,17114661089),(843,29319845686869884097708052),(845,15973802110),(846,8523409190731657134287),(847,77077507502626044578029774),(849,14610298737421724516418),(850,79170474680329),(851,6936696433976968110220),(852,103366240927878),(853,139102650900633),(854,1139538264241578148),(855,1144037462869016663),(856,3800466180030907809814),(857,6715317487940734992405),(858,1148545463831945391),(859,17114652879),(860,3800466176181140709398),(861,140202229071968),(862,1134987379439861884),(863,138552961630310),(868,29319845686888028388589600),(869,1139534413736198301),(872,3579060207449779937300),(873,3449191),(877,1010197459362789713817104908354),(879,4685936901222000156720),(880,139102583701558),(884,3481969),(885,1787965337627672585),(889,124828343131208804029096006),(890,684627416702812184),(891,3416445),(892,1008886589873487968),(893,117661570228358),(894,31133418946813196778070041),(902,14429790361),(903,657604719426961424),(907,1040435979809554582),(912,69825901346903),(917,127558516768917),(920,1148557007093506210),(923,12282257558),(924,572010484359241759),(930,732894054785826105828969881608),(934,33249297426066786541158425),(935,92368640942129),(937,12987079838375883300889),(940,572010484627677244),(941,59378191638545),(947,1720444884026400827),(950,138553968730281),(953,139653010940109),(956,1585336894333091919),(957,80273342496798),(963,104465887019047),(966,17114603735),(968,8117436686676624883865),(969,4685936918816333742112),(970,1585335794820972573),(971,4685941425714630213670),(972,9335065917328211648672),(973,127008022798471),(974,9408978994412616171680),(975,38387453493353840409575455),(976,118209782268051),(977,1035946675980648595),(979,436896994691325972),(981,9445881522747390787746),(982,4219246330294658315468693994274948),(983,17114341545),(985,3837359667077674434568),(986,11806488200064608370720),(987,140752522494104),(988,77380587498735597725696160),(990,139103724478633),(991,1613965),(992,83023128240212),(1002,12101532530699741241369),(1005,138001461469350),(1006,105016045478050),(1008,100617462005910),(1009,10330933365181262250004),(1010,7895909108658213396501),(1011,1148557005482795170),(1012,463918595743858696),(1013,981897982155833478),(1014,15089828501747556081668),(1015,1044962119291052164),(1016,1135012671898640540),(1018,38387453493361538668937248),(1019,1860034479222349855),(1025,138553900974133),(1028,76472859940697968619978892),(1029,127005875314838),(1035,193528878342176),(1039,846776246755074181),(1041,1148541615004549255),(1042,38387453349227657217417241),(1043,262463237744553761984097697801),(1044,139103657705574),(1045,139103657795686),(1046,139654017433777),(1047,8523413693229625057431),(1048,77380661434346623454363830),(1050,9261301474976778084557),(1051,3837238055041308459025),(1052,824258248953725061),(1057,633902377437149884406499500192),(1063,4685864854621132136473),(1067,9445746397715736666272),(1068,1585388571379499040),(1072,139103724642473),(1076,100061396803607),(1078,6004316231099708694555039738429444),(1081,633894820470041541673359917224),(1082,761166618054811733),(1084,4685936913316963606550),(1085,99517413433477),(1086,104465887043734),(1087,846776247090651269),(1088,1720444882952577055),(1089,79170474549257),(1090,869294245831483545),(1092,3383639),(1095,14905446628856040898589),(1096,3383607),(1097,38385424085766964454301704),(1098,154485544902678),(1099,2287643980713353723924),(1100,99517748904069),(1101,4685909874125201203225),(1102,210015244574782),(1103,127006747828393),(1104,1153061708313116883),(1105,66498963579883003948712076),(1106,1265559328744988697),(1108,29319661174411294549549081),(1110,1148557009039925468),(1111,1044959372122824868),(1112,3383679),(1114,69824827285535),(1115,140204713017564),(1117,1044962119425335471),(1118,141295566454848),(1119,1148557007965921468),(1120,141304357945408),(1121,141295700901952),(1122,869283249036984350),(1123,140204712886460),(1124,7121267469051774681250),(1125,2029313002487754702868),(1126,3137889),(1127,4685936918816468107296),(1128,140204712984792),(1129,1914090321752105008),(1130,3416405),(1131,13023838211936606199833),(1132,10920940888539839733768),(1134,3514721),(1135,139103724904664),(1136,1445708813008764960),(1137,240188780329896536974230421536),(1138,14130642861308592652320),(1139,4058752127205888016406),(1140,1139511323186667673),(1141,1076464776828543126),(1142,9445881522746383933602),(1143,2629943),(1144,4685765758937796493344),(1146,864776896871931929),(1148,83568722632727),(1150,262470492037476332793191841836),(1151,824256599686299783),(1152,103366241001619),(1153,631407152995754114171500994708),(1155,1153060607526084765),(1157,1441256888481480736),(1158,689132662241525788),(1159,103366375415956),(1161,105015844151461),(1162,3416373),(1163,29319845709414273399390228),(1166,1148522920622260386),(1167,15436415081),(1168,17114833128),(1169,9297843613625530097688),(1170,9445872513898667016349),(1171,3383655),(1172,945851479941213921694813511790),(1173,9335052421375286984858),(1174,453139858071396603970599354503),(1175,38386604821521011883319304),(1176,77380661308242536427020448),(1177,8486204919017993150497),(1178,7969862734086948462728),(1180,864776896872185889),(1181,85768417058849),(1182,12885426229),(1186,1044959373397991630),(1187,1396185707835744294),(1188,141295700574272),(1189,257511175503540295367743766536),(1190,122113314174702019414515744),(1191,83569393803297),(1192,9445881522747927412910),(1193,3449175),(1196,11843278096073809510436),(1198,11806488217657465503775),(1199,1126024165750956215),(1200,3449161),(1201,1148557007965921437),(1202,31435650392705809076453384),(1203,31435650401713008331194376),(1204,1724931989905834064),(1205,1153061709319880926),(1206,2515281262251981731506388558430236),(1208,83572547723273),(1209,1135034664614461636),(1211,1139514621721690274),(1212,3449129),(1213,77380661164111952100982929),(1214,13614165527149926465572),(1215,17046683701),(1216,1008876142432354391),(1217,4685909894468985085983),(1218,76473819180408546650243222),(1219,1148555905367113890),(1220,100617461989524),(1221,79169199546393),(1222,138548666343448),(1223,16912678936),(1224,1535784652907249672),(1227,106115020243117),(1228,17181712599),(1229,9445746396616225054880),(1230,4685968444011913281567),(1231,756658068074594337),(1232,7010586990314388881432),(1233,10200981528),(1234,10201571352),(1235,18740379517029239962648584),(1236,1153060604975915181),(1237,1589806406750928928),(1238,8486367034860347514944),(1239,193520556802080),(1241,1010265461440143036156815343645),(1242,9445872497402972487837),(1243,10330424401798990340103),(1244,210015244574814),(1245,3514697),(1248,684582879703048216),(1249,68010268698602297355346065),(1252,103366375415972),(1253,3547433),(1254,15571099801),(1257,1477234008789426201),(1259,16912449589),(1260,1337626268631859208),(1261,3449113),(1262,1153060609606656157),(1263,1585389670891126816),(1264,869298644079460514),(1265,851279847053607069),(1266,3023201),(1267,32644834489262066062721056),(1269,9371765736939972976680),(1270,1265547233580154912),(1271,103366375415941),(1272,756674562896945192),(1273,16980443329),(1274,4685968447862150078481),(1275,99517749108884),(1276,240188780588218512398285537311),(1277,131407076188334),(1278,105559626096665),(1279,3481929),(1280,109413689344135),(1281,139654017376430),(1283,1445712109395959849),(1284,202317321011297),(1286,4685909895569302077472),(1288,2629913),(1289,140203303641303),(1290,14362001461),(1291,11437274089914821238809),(1292,1153061709319880894),(1294,6715317457704702353462),(1295,105562780213273),(1297,15571017881),(1298,141304357806165),(1299,69825498701908),(1300,139654889193557),(1301,1261030437799796758),(1303,1144019871287615656),(1304,33551491928950896100589612),(1306,29319845686888028522807328),(1307,69520245214845787398537369),(1308,7674552683927042113669),(1310,139650863194285),(1311,15503769766),(1312,53199193175658590463164552),(1314,117657945956485),(1316,47834393403415),(1318,15101255873),(1320,1013430327178879174),(1321,819724958619672630),(1322,2097383),(1323,15503990977),(1324,1585320401322909721),(1326,1071984270166646959),(1327,7047444454062500708488),(1329,140204712845465),(1330,1612380483202383975),(1331,972869339471618183),(1332,7969808689242353901701),(1333,1720444882482815007),(1334,38387453524891684802379814),(1335,77379554476576516559077533),(1338,1892568),(1339,1139510222534189209),(1340,15503990937),(1344,1477237858892283912),(1345,1148524020133937318),(1346,103366240837765),(1347,8302003195060381991048),(1348,126452360929364),(1349,1044962122310688903),(1351,124807187701924),(1353,124806717800596),(1354,9445881521095975510191),(1355,12101532530699741241361),(1359,13208364209916567281702),(1360,9371810781190369230996),(1362,131403921899695),(1364,100617462079638),(1369,9408852906269715611798),(1370,76776124413251055037677592),(1373,9408663735841026490518),(1374,572004985794191382),(1375,864788446912512165),(1380,15101264065),(1381,1134986279256465449),(1382,79170474745897),(1384,104465887043719),(1385,1139516821281816738),(1390,9297978754048064987190),(1392,4685909893919564873760),(1394,6678428501746964791380),(1395,1139540462862303411),(1396,1130522268155822230),(1397,12986944727088862855199),(1399,1441187618913329184),(1400,139100368904339),(1401,77681453790995008613195909),(1402,3023129),(1403,1144052852139499615),(1404,1396149973036507155),(1405,12987079838376621940768),(1407,7084410015749225414812),(1412,1720444882952609823),(1416,869283249304879120),(1417,1783483730447704105),(1418,815247201408360596),(1420,140204712763580),(1421,1139516820879220884),(1422,2109610787560103620623638798213128),(1423,1139516820879220900),(1424,1639378441399410732),(1428,1153060609605869661),(1429,9335047902374241239068),(1430,108312969494662),(1432,257506036793989633953746812936),(1433,1396146123605008409),(1434,981902380337037398),(1435,1148548762098712766),(1437,1013431420514975772),(1438,1589840494832894014),(1442,37782953658532082238308398),(1443,7261652348774667755357265938145318),(1445,140204713017532),(1446,257506036793998641153001570312),(1448,123314344747336099095494722),(1452,29319919473846178935898120),(1453,9297978721614351212598),(1457,70126220951332925597876358),(1458,76473118397801174584852615),(1459,255035295425001063863829135382),(1460,2109625634075198725154377962881032),(1464,4685936901222134317088),(1466,4685968444013859799072),(1467,4685936918816468205600),(1468,38387453479834794720493599),(1470,963817602948472855),(1472,139654017458350),(1473,6653437518339196800118881595719705),(1475,1720444884026662999),(1480,131407076188294),(1481,17181630617),(1484,16980386008),(1485,17114603736),(1486,702614874425565214),(1487,16980385945),(1489,17114603673),(1490,17114529985),(1492,8191327264458147291289),(1493,1148557009173881022),(1494,7969808679346279424133),(1495,16980312257),(1496,227056064118871),(1497,7969961814377993674887),(1500,14093884486098132410399),(1501,33249297399069380650074144),(1502,7969961801733610020999),(1503,972865490711117959),(1506,1071984270166999137),(1508,12986944724889504325663),(1509,15839584452),(1510,13577844030244272078917),(1514,8486358058452854882472),(1516,15973802081),(1517,77380661294713593589498018),(1518,99517748977797),(1519,1148555358832697534),(1520,227054990180374),(1522,11806353092076257116189),(1523,100617462063261),(1524,96768366002340),(1525,1540278906014588953),(1526,137454457340082),(1528,8707908162161353261224),(1529,12986944727638283100185),(1531,554659404806624811889342906504),(1534,11806208971389683367967),(1535,12544222866020157857817),(1536,15503056993),(1537,1040432131183288470),(1540,3579082729297818148893),(1544,13577299091389214629929),(1547,1396149423549374502),(1554,972895731106570390),(1555,13577290084189959888937),(1556,140204712902846),(1558,17114661057),(1559,2398355985748178763798),(1561,140203303641304),(1562,17181712537),(1563,999919528296767623),(1564,15101075609),(1566,17181761752),(1568,999917878962176135),(1569,16980386007),(1570,11806353092075787255839),(1576,2097321),(1577,9445881521098660233422),(1579,1130525566757953671),(1580,11806208975238779346969),(1581,119302783664152),(1582,11806208974138932191257),(1583,138553900974165),(1585,1657385142991724561),(1586,138554371571901),(1587,15503917225),(1588,999919528296767638),(1589,1720444884026400823),(1594,127006882062505),(1595,139103322169497),(1596,79171347292193),(1598,77380661434355418943291554),(1601,1400679964231917606),(1603,8302034750497363517593),(1604,16040902799),(1608,116010624778388),(1610,1013429776952729733),(1611,69825498456095),(1616,7969961813278951940243),(1617,139652338819167),(1618,85771571437601),(1619,140204713033950),(1620,7464233776522854857858349510787138),(1621,202868419051582),(1622,999917878961823879),(1623,999917878961578119),(1626,10330469432297236119560),(1633,1134986279256858705),(1634,38387453524888386267496496),(1636,1008926177124515936),(1637,262470492037476332790507159556),(1638,1044931881915957381),(1640,864795044384989340),(1641,8560329705974398263431),(1644,15502729255),(1645,9334867739151518056478),(1648,117661570228361),(1649,9408708777335999340706),(1650,29318738769638769777909768),(1651,1396172513494884393),(1652,255034388472318876668064350216),(1653,10330316306611169271816),(1654,77380661164108104280064160),(1656,138550679609398),(1658,1148555359906439358),(1659,981897982156013608),(1660,89464348038150891925479432),(1663,1540282755446136851),(1666,1013429226996031622),(1668,15089914069593136472110),(1671,257520847020840731086673985561),(1674,11806353092076257017881),(1675,6198808639032118452264),(1679,10920940892388331913241),(1680,126457663250599),(1685,4685936918815528181785),(1686,1585336894333091927),(1687,10921215642752396894216),(1689,103366375415977),(1691,5608377720134768689176),(1693,9335047910077265846336),(1697,6678405983748827086872),(1701,9371648620262064889941),(1703,13577272069241694453807),(1708,15089819494548301324294),(1711,13577375654783513796655),(1714,138553498271829),(1716,9371648634557662142485),(1718,8264843990133075779605),(1719,702645110458007573),(1720,1144014922813980820),(1721,4685941425713019600934),(1722,824244503850426503),(1723,138551350698048),(1729,1013431426018943123),(1730,6678505071188846551193),(1732,1135034664614461572),(1733,16980385961),(1740,7342628397935618048132),(1742,194070715285591),(1745,436896996973273119),(1746,1040432130579267720),(1747,69825901371479),(1748,1585320401322582033),(1749,292766962805800977),(1751,1441205211435089937),(1753,14093884486097931083807),(1756,17114833065),(1757,33249445004549917436936224),(1759,140752521576544),(1765,1148557006153965730),(1766,1153061709319626942),(1767,17114833127),(1769,16980435137),(1771,3800421114893415137300)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2614025 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5361ad88c118a1 0x218c282841d0fdd 0xd400b85390a76 0x5e433803b0b4e) (w 0xee03780690d79 0x6be07c80f50d79 0x366213cc04510b5 0xb6e14680cd018e)) (q (w 0x211400b870d10a1 0xe4c43683a686a3 0x194c33f8a970782 0x9c35e43938d46) (w 0x218c5658cf8874f 0x13843668a751396 0x1c8c66184a30306 0x1a43b48caf100a))) (q (q (w 0x32c1a480531766 0xd443eb812b025e 0x14e4231804510b6 0x211400b88511446) (w 0x1e7c2b586be8783 0xf86022885b1186 0x25844bc84b30725 0x238c23e848303b6)) (q (w 0xccc1eb894b0d12 0xba41f0826f0802 0x330c0298a8502f2 0xd245d681310e46) (w 0x3e40d78789100a 0x216c29c83c101f6 0x1145118b9308c6 0x214414d883310ce)))) (q (q (q (w 0xd443eb8845002e 0x10cc1d38c90835f 0x34ba0edc457195e 0x272c22c8c911596) (w 0x13844b386cd0732 0x59c1a887d71986 0x288c29c804510b6 0x48c0ed84a300a6)) (q (w 0x214423181af023a 0xea091c845002e 0x214408e81230bc2 0xee0d78845002e) (w 0x10ec17683910a95 0x1a3c46a8aef04d2 0x138c2b786cd0d86 0x9c421189e71776))) (q (q (w 0x66c40c8a7510c6 0x5c428846302ce 0x11442d84870a72 0x2b2c3a285fe823b) (w 0x116c53a84a310c6 0x259436683991396 0x1c8c661806309c6 0x32c3b48487023a)) (q (w 0xd443eb812d0156 0x216c23181af02ce 0x21445118539008a 0xaca08ec845002e) (w 0xf84137833302ca 0x11442d87231986 0x9c42118a348247 0x20643b48333090e))))) (q (q (q (q (w 0x2014091819b031e 0x47406980fb0f12 0x59c1a887d70076 0x11442d8463035e) (w 0x211400b88511726 0x3743178a2a8077 0x48e2d18016823b 0x164a053c0df014d)) (q (w 0x142c1ba416583ba 0x347c0ea81b5147e 0x1944b089790416 0x76e1cc8282835f) (w 0x55a105caa517a9 0x1234364426987e2 0x2f92159c18505ee 0x6bc37342ed866a))) (q (q (w 0x108c5ec85691822 0x31d21a4c54104e2 0x85a1a8c5eb08a2 0x73a10bc5450386) (w 0x9fc11f80750052 0x70c10b82151b4a 0x31d42a2804f07fe 0x12345f9404f83e2)) (q (w 0x261c4af40758846 0x36c6ac41c3845e 0x1a8c3758117022a 0x108420c80d5078a) (w 0x80206ac17515d6 0x31c15341cf8086 0x260c3bf42018522 0xe4e2d1883a842f)))) (q (q (q (w 0x19cc1d3c60b0076 0x20a1e0c19b0f52 0x96c52f809507ce 0x96e4f0830d0fba) (w 0x25ec4298ca31419 0xf2412d832b074e 0x121c3d4819b018e 0x3343bf816f1076)) (q (w 0x30e4065875f1092 0x182c1bc425b8782 0xf0c43e43a78622 0x27841fb43c188ea) (w 0x124c24c8b3487af 0xf9618883f687c3 0x2cd21f3c5a507ed 0x5921ffc4c30992))) (q (q (w 0x15ac2ff4401866a 0x110e06e8788883b 0x148216bc33d05ad 0x342da88ed1b96) (w 0x124e243884488af 0x12ce0c589ab14b1 0xb14601804f0805 0x1c1fb404f83e2)) (q (w 0x8a418183268807 0x2f541268bab0442 0xfe4162820b10e6 0x1045fb4327869e) (w 0x291408184d10106 0x88412c82cb089e 0x104464485810606 0x2f7c67a8ba50502)))))) (q (q (q (q (q (w 0xc9c2cc82950526 0x20e302834f07f2 0x964165844f08cd 0x33d45d284110b02) (w 0xd3c083859917be 0x1c6a081c51509aa 0x2ec433087cd11b2 0x128c31c863f089e)) (q (w 0x34c2fc8115174a 0xb14163820b03aa 0xef411e81670206 0x41c28a891f0106) (w 0x20e26a8605069e 0x21f2081c0370245 0xdb41b882a70232 0x211208cc5af051a))) (q (q (w 0x7a091c851002e 0x1694091420b8996 0xa4e2d3883c847b 0x3592181c5a50089) (w 0x1f2a193c83d006e 0x168c41e43bd8b4e 0x142e45a877c89a3 0x31a2290c5a30245)) (q (w 0x2efc11345458996 0x15be2438a0c8a97 0x177607f80fd044d 0x207a2f0c03b0e8d) (w 0x12343ae41cb8396 0x18142c1448d890a 0x185667887f88bd7 0x2fc2317c3490f85)))) (q (q (q (w 0xfda33fc5830442 0x1af63fc86a38b4e 0x1ccc282828b0c5d 0x1fcc53a86e108c6) (w 0x150c2d686bd1ba6 0x1ff422f86e08c5f 0x1fe46788a750c5e 0x14340e88bf08c5f)) (q (w 0xf1c4b98567072e 0x14bc11081f90df6 0x7e628280510a62 0x15520f9c1f306cd) (w 0x2f3454045558176 0x2f142b484230a82 0x1af637485430a0a 0x1afe37f870112c2))) (q (q (w 0x1b262d884630245 0x1cea367c00707cd 0x9c40f946d58236 0x1d1a378c7cb0846) (w 0x20bc40547238d92 0x150c36787228e8b 0x1eec08384668f77 0x2fc23ddca7509aa)) (q (w 0x4f422e47c98ace 0xf1c2c184cf0bde 0x10cc12e85a11b12 0x2a42ee8227052a) (w 0x150c2828bc50f76 0x167c22582c6827b 0x141435a81c3123a 0xd243eb425d8a86))))) (q (q (q (q (w 0xe641f985a508bb 0x9742c1828304be 0x341ad8bc508c6 0xf1c4a283ed14ea) (w 0x158c282854309aa 0xdd40e480271796 0x1c1fb813d072a 0xa0c21b81c287e7)) (q (w 0x7dc1ca8bcb0ac6 0xc1e386fb0a66 0xf2c00685050a86 0xe5609e800507e6) (w 0x150c28280891789 0x102421743f38006 0x10bc1f98090885f 0x13542a18505178a))) (q (q (w 0x10be4d2872287e7 0x117417985a30de1 0x2f142b4842f0316 0xa46d2850d0aae) (w 0x14141ca8973165a 0x4f400180050a86 0x1b2209ec00707ee 0x1c1fb813d0b4a)) (q (w 0xd44203413d8a86 0x7c43268c750e8a 0x101a0f8c5430a0a 0x108c2c743518a5a) (w 0xcac1b2868b0dd2 0x112c3a78717129e 0xa141cacbed07e6 0x143435685570b8a)))) (q (q (q (w 0x15a45968029005a 0x2a452a835b178a 0x1426a8a7508ce 0x4f40f880070a0e) (w 0xe52016c5050a86 0x17140158027157e 0x2f2c1ba85570ac2 0x104428382c1005a)) (q (w 0x14cc14181f7078e 0x29d452a846706a2 0x14145e2856909aa 0x7c409e835b0a86) (w 0x21642e9402d800e 0x1bb446e81f305d2 0xd241c441f38b1e 0x9045a54351875a))) (q (q (w 0x234412e86ad0ac2 0x14140f88351005a 0xb609e800d0a86 0x18ba120c0070d45) (w 0x26743bf402d805a 0xeb401b885304e2 0x118c08d892103e2 0x2f142b4802d0b62)) (q (w 0x18bc09e85430a0a 0xa542198bec805b 0x150c28280a9165a 0x4f6120880c8153) (w 0x18ba120c9ff0d79 0x8f2016c02d027a 0x29d40fb8a3f080e 0xfdc52a86050c16))))))) (q (q (q (q (q (q (w 0xfda09ec543000e 0x29543058007047a 0x1f2c3ad8718847b 0x155c11f83f30b4e) (w 0x36243df850d0052 0xe3c111823d0152 0xf1c3e48973044a 0x1c1fb813d0bd6)) (q (w 0x182c2a18505178a 0xb43178a550c0a 0x150c15e804e827b 0x18bc016813d001a) (w 0x295436788bc805b 0x117c308404f86b6 0x17a209eca7514aa 0xc0c308422388be))) (q (q (w 0xfdc0278223187a 0x20dc38e4223800e 0x251405f85410122 0x1f3c408873f107a) (w 0x22ec52e825f1886 0x16dc218895f045e 0x34282855f0012 0xac1fb804f1446)) (q (w 0x2f2c12281d3004e 0xe642a18375000e 0x114c166423d8752 0x70c48e82bf0b3e) (w 0x8f411185d90d6a 0x91400685430a0a 0x29d20e1cbcb06ea 0x1504128422384ba)))) (q (q (q (w 0x1cfc41e871d017e 0x29d422f87cf1022 0xa0c5c084130122 0x14bc0fb8abf0446) (w 0x74c01381c30a66 0xdd40da802b048a 0x1c1fb85051796 0x150c511800d009e)) (q (w 0x2fc0b983ee8057 0x20f43c0853304e2 0x11443e788110e7e 0xfdc2828a7508be) (w 0x150c511804f000e 0x15044ec863c8387 0x204439f827100ca 0xe6453a845f0f9e))) (q (q (w 0x1414298852f03aa 0xe3c02785431446 0x117c14941d38056 0x2ba42f38a0283ef) (w 0x14345f880a90442 0x30f400385430a0a 0x1e040b98b788153 0x1514634885d0946)) (q (w 0x204439f82711992 0x88450142238f9e 0x182461987c90506 0x19dc05483eb0446) (w 0x74c2b481f7187a 0x1414511802b0386 0x13c00383f70a86 0x1f2a015c62f005a))))) (q (q (q (q (w 0x168c406404f8b46 0x70e2068d048153 0x18bc01686cf04f1 0x88e01b884883a7) (w 0x285211ec4650236 0x29d40e9823d0296 0xb400383f70056 0x213c3ab40078c5e)) (q (w 0x1cd44068777101e 0xb62d282788057 0x1e31781f1000d 0x2bc418e887f0365) (w 0x74e335821c8297 0x147a0f8c42d0a05 0x131434e845b0b36 0x5cc053423d8752))) (q (q (w 0x1d7401b875e814f 0x9162ab8b4a847f 0x94625a88e112b9 0x2212ec46f02ad) (w 0x2b92141c49b092a 0x214a15ec75d019e 0xf1c5b242bf8206 0x1414501858316c6)) (q (w 0x2f2c3df809286a3 0x105c2ab8725032e 0x162c631825f0ed6 0x1b9c50183230b22) (w 0x8f42b4882d0d12 0x150c34d81af09fe 0x150413882af10de 0x1c22f8c670fb2)))) (q (q (q (w 0x237c15f8a4d1036 0x4f211ec2bf08be 0x293411e8749173e 0x69c15f413d857e) (w 0x1d241a4885c847b 0x1aa212fc13d047a 0x182c27f83af0652 0x97c40d85ad061e)) (q (w 0x1c15782030a86 0x97e2d383f7057e 0xfdc40d830f07a9 0xc8e12f87d90b4e) (w 0xafc308879b0295 0x151c2d383f70b5a 0xc8c1ad825f0fb2 0xa4311414b827a))) (q (q (w 0x16b43f7889f0516 0x18fa12fc5430a0a 0x194120c1170482 0x169c1fb825f0fb2) (w 0x52c3b5817f1ad2 0x8f43a4813d10ba 0x2bcc1fb413d908e 0x1fdc3608bc88297)) (q (w 0x3bc1d08446847b 0xfdc2e0876c81df 0x30043fa43238b4a 0x12b400383350846) (w 0x4f441e8c5b0bca 0x21143378b9f18ce 0x1db2191c3230e76 0x21141f3839590c2)))))) (q (q (q (q (q (w 0xc8e191880d10c2 0x31aa1d0c333185d 0x169c19143a99162 0x30a2191c25f07ee) (w 0xb86265801105c2 0xa5e2dc829717d9 0x152111c2231079 0x1cfc4c783890c12)) (q (w 0xf562d1827880ab 0x118c1f3c3271091 0x50a1f5c05514ea 0x2400780130366) (w 0x2ef411341438932 0x15453c83ea87df 0xdc2d1811e80ab 0x29d44068463101e))) (q (q (w 0x2a142a5411f8646 0x24d4065830f1942 0x5bc50643eb8322 0x48a1f9c4b5068a) (w 0x101e08f81a71ba6 0x150c61682170279 0x20ec24280070846 0x19ca10bc055034e)) (q (w 0x1a92217c97b19c6 0x1afc41689450122 0x103402583ed0f96 0x13fc6c485a3170e) (w 0x18140018a8b027a 0x2f6452a856909b6 0xabc10b85050a86 0x15426a8323000e)))) (q (q (q (w 0x101c2e0811f034e 0x1adc2bd83508123 0x47e2a18007055e 0x150c39d89f31319) (w 0x1df2048c0910e6a 0x1c0488423047a 0xdd210bc5a300aa 0xa9c1fb423d915e)) (q (w 0xccc0bd85e2854f 0x1c04883230f9a 0x15410b8bd90ad2 0x6ca10bc2170efe) (w 0x32840658bad177e 0x69c10b41b388c6 0x15a42f143518e52 0xccc191872f17b2))) (q (q (w 0x154048817b000e 0x85e1a88217034e 0x85c2a189210245 0x373c3a341a7834e) (w 0x6aa0d3c217034e 0x9c419a85411956 0x2440d3813d00aa 0x1e7a10bc569000e)) (q (w 0x85c211877102f6 0x69c09e80070646 0x2f642b480550122 0x5ec128405580aa) (w 0x69e2fe87aa8123 0x63c0d9c1b307ed 0x9462d1877c842f 0x2092191c0e516f9))))) (q (q (q (q (w 0x345c3eb435185ee 0x1d7c1a8880e880f 0x101e20387c486a3 0xbde40782f70ebd) (w 0x1254206c00f0fd5 0x1032218c49b1b06 0x65c0f840138026 0x29bc1b4801283e3)) (q (w 0x3622206c19703e2 0x81628281f9040a 0x17c42df822900a1 0x362414883cb17da) (w 0xabc27f8505044e 0x10846654291800e 0x32d202cc059136e 0x33645f5444781ba))) (q (q (w 0x1bfc33e89530576 0x39419a8c6b0e0a 0x8f215dc00700aa 0x203a11ec5430a0a) (w 0xaa225c80d006e 0xa8c45183510576 0x2c2f8843717da 0x15a41e583ed047a)) (q (w 0x13fc0fc82050386 0x13bc09e82790eda 0x2954349860909ee 0x41c00382af08ce) (w 0x150c53a83f700aa 0x29d422f84d08057 0x76c1df41c384f2 0xf1c1f489bb116e)))) (q (q (q (w 0x74410683970cc6 0x2f2c286838f036a 0x1942a1850507ee 0x5043c041db80aa) (w 0x155c2c585690d36 0x6bc34486e703b6 0x1f3c0e1854104e2 0xac22f825f1022)) (q (w 0xae53a83f700aa 0x6be408845f101d 0x70e2bb84cd12d5 0x150c61685750279) (w 0xab20edc0070056 0x1cac11e850d18ca 0x11241d7829103a2 0x182c30281f989fe))) (q (q (w 0x36fc282854304be 0xabc28a81db1092 0xfdc0158a75000e 0x119a015c02b14ae) (w 0x41c00382af03f2 0xac26a8a7500aa 0x182c2a18c2d0a0a 0xfda0edc3f714aa)) (q (w 0xdaa0edc1db072a 0x135453a8055020e 0x14dc10f41f98056 0x2e0c133826d0b0a) (w 0xe4434789610f6a 0x1a541e286cd0d8a 0x2b42a989af0966 0x62c57082af07f6)))))))) (q (q (q (q (q (q (q (w 0x2b619a84710846 0xb4460b80e103cd 0x9b41e288fd0cb6 0x1ed41b0842104ce) (w 0x1904321868d0d9a 0x22444588471015a 0xcd457082af07f6 0x1b6c27040ad8316)) (q (w 0x18e436085530842 0x1f2c5708423015a 0x62c15783fb0fa6 0x15428a8349066a) (w 0x1dda056c02b000e 0x2f6435f85690c6a 0x170405687c500ca 0x76c00380550292))) (q (q (w 0x2a440c40ad8056 0xac1a481db0153 0x13c3eb41e780aa 0x7e405681e7040b) (w 0x241c58c8cf6815b 0x1f5c2fe81c3063a 0xfdc3e687cb0b46 0x79e1a480548387)) (q (w 0x4f40fc802b0386 0x76c05481c3815a 0x17f469d89b48153 0x2f6435b85790152) (w 0x340ed802b0386 0x119a054c0ad027a 0x89a056c32919a6 0x338430883af15e2)))) (q (q (q (w 0x15e466685330432 0x2c540f682530af6 0x41c2828bd9015a 0xac26a8a7500aa) (w 0x151c1fb85ad03b6 0x79c01540a98152 0x203405c8240815b 0x23d403280ad0eae)) (q (w 0xac02a81db0152 0x45c1dc843a815b 0x1b1c32188d50dd2 0x108c4d786cd0d86) (w 0xac24381db11ea 0x15405487510172 0x2d2054c0ad0f96 0xfec0f4888f01c2))) (q (q (w 0x141414540ad855e 0x76c01584d50c22 0x2a42a383f70b5a 0x24843b683f68057) (w 0xae05485470056 0x2a6251832b1851 0x1a1a0e1cb3d09b9 0x11ac00941db8752)) (q (w 0x16d42fe8b190ba6 0x1eac2af83fe83cf 0x7a630487a9116e 0xac14d80e31429) (w 0x2f2a071c055020e 0xce2a185050066 0x11342b0822b147d 0xf2c49580330a0e))))) (q (q (q (q (w 0x167c2a1850501c6 0xa6c14c800505ca 0x7b600382af0056 0x18ec05f87591019) (w 0x8640ac805302ce 0x1ef411582e90642 0x6d409e882d0c16 0x22dc2e7867f0baa)) (q (w 0x4c2af823d07da 0xb9414c809f03da 0xac14d82af0b32 0x150c2828055000e) (w 0x31ac406409f97b2 0x7b631c88b10b4e 0xbac01e88410c39 0xd844a385a70466))) (q (q (w 0x1c14347867d0f6a 0x27f449e833518d6 0x80c430824903da 0x22dc33f813d0b06) (w 0x27c00880130abe 0xa6c02a80070a2a 0x14145ec85690056 0x4a008c0e30a86)) (q (w 0x12ca01ec497093e 0xcd42d3875d05e2 0x1ef4333813d127a 0x150c282800710c2) (w 0x4401e847b001a 0x19fa04fc02b00aa 0xa6c2d689210b96 0x27c2a185050056)))) (q (q (q (w 0x117c1498bd90022 0x4a008c02b01c6 0x1442af858305c2 0xa6c00382af17e2) (w 0x8942a185050056 0x2f6414940518452 0x117c01582e10b06 0x38c00882290a0a)) (q (w 0xe1c2198296813f 0x157c11e8bcb0392 0x1443cd809f0026 0x4600680e30022) (w 0x62c47882630435 0x7241ba82930052 0x7543cd8433044e 0x47c003813d147e))) (q (q (w 0x41c22f86270a5e 0x38c2a1850500aa 0x4435b802b0536 0x14bc08f8861127a) (w 0x154083845f0c4e 0xa6c07185430a0a 0x402014c0110056 0x8bc3cd8029052e)) (q (w 0x158412c811f0822 0x189c0198a3f0a5e 0x150c0068011078e 0xa6c08382af0a0a) (w 0x117c02a80070056 0x1904089400781c6 0xc2c3a940118cf6 0x29d2014c4b5068a)))))) (q (q (q (q (q (w 0x16940154007800e 0x1e015800713ae 0x13f44cd84c30025 0x17cc629402b83e2) (w 0x17dc0ef85f88067 0x146263845f0c06 0xd0a02ac5a3107d 0xe9204fc339086a)) (q (w 0x5cc3e240e383ba 0xc3c1fb41018ee2 0x47e2d187d68227 0x1f3209ec7cb006e) (w 0x7a09ec13d149a 0x1cba0e4c0070986 0x108c3e68d2b08c6 0x77e00387d11b4e))) (q (q (w 0x1dc20f6c9691371 0x4f609e87cf03be 0x115c0efc3110d45 0x18143e5804f0fae) (w 0x2ebc09e87d9000e 0x8a09ec04f0fae 0x15ac3cf41f184a6 0x254011807683f3)) (q (w 0x86600387d0841b 0xfda10fc1030f99 0x21f41fb40cb8196 0x4f44cf87c48453) (w 0xf44265869e8457 0x8f610f87ca8467 0xfda120c1770185 0x2dc177425993de)))) (q (q (q (w 0xc641fb425f82fa 0x6fe0df83f68517 0xfda148c88507ed 0xc041fb429790f6) (w 0xa8e18683f68533 0xfda155c2ab07ed 0x21fc1fb42ad855a 0x33e06783f68577)) (q (w 0xfda064c0c907ed 0x3341fb40c7818e 0xa3614683f6819b 0xfda150c2a107ed) (w 0xc1c1fb428f851e 0x71e0e383f685a3 0xfda0e6c1cd07ed 0xc741fb41d183a2))) (q (q (w 0xb9618d83f685c3 0xfda175c9c907ed 0x26241fb430193c6 0xc2e3ce83f6860f) (w 0xfda186ca8507ed 0x27dc1fb430f9352 0xc664bb83f68623 0xfda18dcaa107ed)) (q (w 0x2aa41fb431d9576 0xd2653483f68643 0xfda1a8c89907ed 0x2a3c1fb436b8ce6) (w 0xe1e54983f686eb 0xfda1cac83907ed 0x2c6c1fb4105820a 0xe9658f83f6872f))))) (q (q (q (q (w 0xfda1d4c90f07ed 0x2b441fb43af87fa 0xefe5f383f68773 0xfda1f4cbdd07ed) (w 0x1e441fb42a5854a 0xff665083f687db 0xfda1ffcbad07ed 0xa6c668441188ea)) (q (w 0x10d655a83f68867 0xfda21bc98507ed 0x1f841fb444991d2 0x11466b883f6889b) (w 0xfda229cd4307ed 0x34cc1fb44579202 0x11be67683f688bb 0xfda23ac79907ed))) (q (q (w 0x336c1fb44999206 0x130e6c283f68967 0x172267ca7707ed 0xa6c57f405d8536) (w 0x136e14d861689a3 0xfda26ec7e707ed 0x91c1fb43bb8776 0xc2618483f6848f)) (q (w 0xfda194c32907ed 0x20241fb44ef8d52 0xee01d83f689ef 0xfda16dc2db07ed) (w 0x4641fb43c18782 0x13f62f083f68233 0xfda1c6c38d07ed 0xe9c1fb425b84b6)))) (q (q (q (w 0x72e0e583f6874f 0xfda15ec2bd07ed 0xa6c04142018402 0xa6e1f583f68107) (w 0xfda1f5c42f07ed 0x1c41f43f7932e 0x51c239801e885f 0xae40eb855089ff)) (q (w 0x37340f385f683af 0x1ea442985b51b96 0x2eac42941e78c16 0xae2282c5690ad6) (w 0x98c3a640118022 0x1c425853d06fa 0xcf40eb42b98c16 0x6e60dc81b7056a))) (q (q (w 0x4520ebc56b1906 0x19433d86410646 0xcf4599877e867b 0x59c003884b03ba) (w 0x141e30585c8867b 0x774410884d03ad 0x75e003884b0a7a 0x372c67a85690571)) (q (w 0x214c2d288510b6a 0x7743d4833d03ae 0xae20ebc0071096 0x224415a832b0a0a) (w 0x774342833d0cba 0x17240eb80071096 0x1f342838c5083af 0x8440ff42b583ae))))))) (q (q (q (q (q (q (w 0x84609782c914ce 0xd5a15ccc391091 0x1dfa004c00f0012 0x89a1abc77d006e) (w 0xb1415d80a3009a 0x3424c828d0452 0x14164778a16809b 0x65c12682570129)) (q (w 0x249c17e45078602 0x147e4dc842e85fb 0x210a00bc037002d 0x12f4390452d898e) (w 0x97612e815e8a5f 0x30ba298c5a31185 0x904429453385e2 0x1c4258ba30efe))) (q (q (w 0x203a137c7cd04de 0xf2438d826f0572 0x16002884900e2 0x4b2038ca150719) (w 0xc2328351020a 0x1c45cf88510b4a 0x1626a80050006 0x1142038c4d50571)) (q (w 0xbcc17b812d8196 0xce43bf426f901e 0x1fec1e1826f0a9e 0x14f4138856b0802) (w 0x1824301885110a6 0x1f34038880f186a 0x193400280071096 0xcd43c9400588ca)))) (q (q (q (w 0x1c46dc885280e3 0x9be003884b030a 0xae63af81c7099d 0x9be002884904de) (w 0x212413784870571 0x214440785a7000a 0x316a137c83b0726 0x193408382b98b4e)) (q (w 0xe341e188fe85e7 0xc2217bc28d019a 0xbcc17b83950786 0x2142137c26f0ff6) (w 0x9be13783930ca2 0xbce26c88cd0c69 0x12d440783390ca9 0x15ac13787cd0a7a))) (q (q (w 0x1442480071096 0x109413985fe85ef 0x15ac17b819b0e36 0x1c42584b50a7a) (w 0x9bc3e680051092 0x77c0f3438d82ce 0x77e0838baf18b6 0x9c41998a0706c9)) (q (w 0x16541748b4a8787 0x329c63e84a30ac2 0x2ca40f943c98bfa 0x1fec1e485691776) (w 0x16d43d484230786 0x212c29e88530bfa 0x9c40028849000e 0x7ce13787cd101e))))) (q (q (q (q (w 0x21441c6816703be 0x30420efc77f0726 0xbdc3bf438d8ad6 0x7ca1e1c35b05ef) (w 0x21241e1877f02f6 0x1b8a1e1c35b000a 0xf0c2e443c98a36 0x137417b88528787)) (q (w 0x21441e1835b0f52 0x7cc3bf42f78726 0x1c425835b00e2 0xbdc3fd839310a2) (w 0x61424380051092 0x214a0f9c0051092 0x1bbc4a38c27048a 0x38c32e89cb1122))) (q (q (w 0xf0c17084cf036a 0x1442484230a7a 0x1f340ee839310a2 0xbdc3fd80071096) (w 0x7cc41d400584de 0x8ba002c0050ebe 0xdfc187824f0ae2 0x182c1d383e504b6)) (q (w 0x77c13787a9054a 0x2142002c005101e 0x1650a80050726 0x353a071c32b0781) (w 0xd140b241df84ca 0x21a419187fa83e7 0x6a60d48746848b 0x8a212dc2470595)))) (q (q (q (w 0x1a34171426f8bba 0x53c00e829e854b 0x2c2200ec649122a 0x23946d9414f896a) (w 0xbde21187f485c7 0xc3e19980ed0a65 0xe9e22f87210f99 0xf063e585a70451)) (q (w 0x195c53680390219 0xb4c12c8669017e 0xd0c133816305d2 0x1cbc19c814102e6) (w 0x34c2ee80fb0ee2 0x5c3e6856b0fa6 0x193c321868f0f96 0xe615789b90e0a))) (q (q (w 0x29b428c803f03c9 0x4360c582f6807f 0x1b4c2b587d3007d 0xfe15789b90dfe) (w 0x1f3c21187390ee1 0x7341754141973e 0x169c1908319045e 0x58e3e5878f059e)) (q (w 0x1f3c68a81410e5d 0xd7c17485d70c12 0xfc6af82670aae 0xe41e0832b02c6) (w 0x1c0437487050d1e 0x1f5c09e87c51372 0xce43b84039809e 0x162c11c835f007f)))))) (q (q (q (q (q (w 0x1a3c2b5803904da 0x26e438086e90e0a 0xd7a01cc13d0f8a 0x506136858b0472) (w 0x1b743a88d09042d 0x161c26f8b21090e 0x36bc38881ab06ba 0x155c2eb86090f9e)) (q (w 0x1f2c00b87cd0fa6 0x50617481410fae 0x1f3c304819d0a05 0x162c20b874f0846) (w 0x118c3eb81410b12 0x5063e580170f9a 0x2f943a885a70365 0x1d3c0b38c770f9e))) (q (q (w 0x1cbc0a0835f06c2 0x1f2c00b87cd0fae 0x15ac08641418d1e 0x5f40568c5882c7) (w 0x18241d3840d0ea2 0x2be432186ff0fa6 0x5040c387110cfa 0x17644f5879703c2)) (q (w 0x1c04374870311ba 0xe43e1856b0f9a 0x1f144dc87050d1e 0x1f2c00b87d7027a) (w 0x58c3e740ad809e 0x1e5c0f08141015a 0x237401c87c313d6 0x1c1438087030dd2)))) (q (q (q (w 0x1f142b585d91372 0x247a01cc04f027a 0x33da01cc0390a2a 0x22dc26684cb0abe) (w 0x1e3c10281a7075a 0xe601c80ad8fb2 0x50603d80cf02bd 0x162201cc0390431)) (q (w 0x83c371415f8836 0x61e115842082c7 0xeca0cec4611385 0x6ce22f8a510512) (w 0x1f5a0f0c4bf0ee1 0x1dc425c8b451886 0x7963e787c70b12 0x4f43e2803f02c5))) (q (q (w 0x1dc4203809e807f 0x6740cb86090e5e 0x1c4420b84fb09f2 0x78401f8c6303ca) (w 0x1f3c09e845f0f8a 0x14ec01c84a313e2 0x27e00387d10ad6 0x65c304840706c1)) (q (w 0x1f1427d84f902ce 0x6cc67b41e1827a 0x1c440f0842d0856 0x4f422f87c518c6) (w 0x1c14380868f0dd2 0x1f442b5853b0bbe 0x78419f877083c3 0x23740c38ca883c3))))) (q (q (q (q (w 0x1d9c38087030dd2 0x4f410287c50b82 0x1f3c21184a70962 0x128c3e587c703c2) (w 0x61e3e8856b0a76 0xcdc13381630355 0x15ac29d813d0f8a 0x99c5b841638fa2)) (q (w 0x1f4409e87c50202 0x1c440ce872f000e 0x1f3c2518417084e 0x27c3b8834702c6) (w 0x40601c8007030e 0xfc0b1c2670b21 0x27c080813d0f8a 0xe429d856b030e))) (q (q (w 0xc1201cc0070fa2 0x165c22a84f9106a 0x87c01c80ac807f 0x2e643eb40398f96) (w 0x27e23287cb0b46 0x82c42b852d19ed 0x2b622f80070c06 0x1c443f18af518c5)) (q (w 0x33dc22d836901a6 0x247c09e87c5060a 0x1f4405687d90ad6 0x117c42b8501000e) (w 0x1c1e881b2815b 0x2b4304811e8203 0x1f2c10f87cb0202 0x1f2c04f872f0736)))) (q (q (q (w 0x13140a1811e813f 0xe43e5846b047a 0x2662056c13d0f8a 0x27c3e5821f09e6) (w 0x47a04fc039015a 0xe43e5809f093a 0x16244f28a58813f 0x2e4c2ab85690e5e)) (q (w 0x17f45a58ca7123e 0x33dc2668423000e 0x11ec24b849f05c2 0x1f5c04f87cf0072) (w 0x1f2c02780170f9a 0x25a056c13d0f8a 0x45c17280530346 0x190c1f883e31632))) (q (q (w 0x296410586cd0942 0x1c440038751030a 0x11ec3e5839b0c26 0x1f3c2fe8b930e5e) (w 0x27c01c813d0f8a 0x13c00b87cd0fae 0x25e1de80ad0f96 0x1f443e28bb90ee1)) (q (w 0x1b044588007027a 0x8ac03887c2815b 0x1c3e8847b0892 0x1f0a08fc13d0f8a) (w 0x614038879301c6 0xe423d811f0ea2 0x1f643eb809f0f9e 0x13c00b83bd012e))))))))) (q (q (q (q (q (q (q (q (w 0x1f1400387d10f96 0x2b44d7404f827a 0x25c3ec803908f6 0x1f14027872f0316) (w 0xe604f87cf027a 0x12c426b816311f9 0x2e7c6218388809f 0x211c45a835680e3)) (q (w 0xdc1d88039029a 0x310c03885c1056a 0x25e2d3842e80e3 0x109c3f4407180e2) (w 0x11d40d087191106 0x10bc07283b10072 0x2e7c39d80711076 0x3743be409f949a))) (q (q (w 0x6c40d682aa815b 0x33a2068c3cf01a2 0x79c01c834500ca 0x212c1f2860d18a2) (w 0x5a41578245000e 0x2e7c1c486cb047e 0xdc3d4807106ae 0xd5a038ca4d013e)) (q (w 0x39443c40e381da 0x4f60b6830e823f 0x16d44a884330ba5 0xa3424c82c48287) (w 0x58e22e8038829b 0x5520c3c0630bb5 0x116c024804309d6 0x266407f8a2f0592)))) (q (q (q (w 0x5561468a0108be 0x1fe20cec4870e4d 0x168c21741b196b6 0x123424987688367) (w 0x79650e87f883c3 0x816423803710a5 0x1fe43be8881108d 0x91c30588728433)) (q (w 0x87e146800707ca 0xf8404e8d7501a1 0x17442eb8437093a 0x16b42d7850908ce) (w 0xa3415382590f52 0xd5a04ec2eb039a 0x2743048223133a 0x1ea426e82050ad6))) (q (q (w 0x16f204ec0071052 0xc840be80b901a6 0xba41708319047e 0x87c2258271013a) (w 0x1ea441d81070406 0x1c059884a813b 0x88e628803881a3 0x1282115c1c70071)) (q (w 0x1eda11cc3c707a2 0x1ea4365860b000a 0x214c154877e847b 0x1cf4003884b117e) (w 0x5fc2b94267800a 0xa26002873d1946 0x212c19e80830ff5 0xe4002873d000e))))) (q (q (q (q (w 0xd2c5d5825306fa 0xf9456987e50512 0x1ea44248267062a 0x1d7c3058039000a) (w 0xbc3fd4083847a 0x75c39e425380e2 0xd140e141d7800a 0x15ac2ec877f1946)) (q (w 0xe40eb83e503ce 0x21240bf80071096 0x1439e823d0ebe 0x70e129808308f6) (w 0x1ea410f87e50a49 0x1d7c424817f0072 0x11ec002873d047a 0x70c3fd82530106))) (q (q (w 0x145c469863e8107 0x1942e3852b022e 0x70e0c582710a7a 0xe4002809d0e79) (w 0x7a4429409d942a 0x20c407803901a2 0x7ea0ebc09d0ff6 0x37341958271048a)) (q (w 0x77406888530bfa 0x75c1f080071096 0x20c407809d0ff6 0x75e01c80050e7a) (w 0x19468780a91639 0x1439e80a98846 0x34442982710a7a 0xe4003884b03ba)))) (q (q (q (w 0x75c424809d0ff6 0x2a2041c083101e 0x3144041409d84e2 0x2fa2068c5fd0153) (w 0x70411441c7838e 0x362c42441d78772 0x7a619587f483cf 0x76a054c60b0151)) (q (w 0xce408641db8ad6 0x203c429877f1946 0x212c429856b0152 0x1439e80d1000e) (w 0x2e4a041c08303ce 0x86c01c40a98c0a 0xab41b88b9281a3 0x436066813103a2))) (q (q (w 0x79e1f285a30075 0x43641e810d061a 0x87e06681d10559 0x293400284630219) (w 0x44c156410d800a 0x8041b883fc847b 0x293437c84631726 0x27d2086c005021a)) (q (w 0x32bc38e80390946 0x3e4097806900da 0x109c139859080d3 0x1c0437485490072) (w 0x1c743fe8345113a 0x1a4462819b0232 0x215429c885d0ad6 0x1c2318a230152)))))) (q (q (q (q (q (w 0x1b6123826e80d3 0x1a600280690219 0x1a2086c59d054d 0x1ec2034c005149a) (w 0x32c11e42458b66 0x99e1238228847b 0xa8c0e5426f81f6 0xde414789128397)) (q (w 0x64411e829106fe 0xa2607d8320847b 0x66c1fe83ff07dd 0x168c10c429188c6) (w 0x329426f86c11162 0x128c10cc42303c2 0x9bc07c812f195e 0x41c12283fd044e))) (q (q (w 0xb9a097c29b0076 0xfdc117426f851e 0x167c137804b04c2 0x315c22d857f028a) (w 0xeac61b8c41195a 0x1c12282190946 0xa6c355803b020e 0xdcc23181190522)) (q (w 0x80411380f906da 0x118c0978b9306e2 0x12e14880070d56 0xf1c3b983b30cb1) (w 0x167415085110ace 0x52c10f83710692 0x2e4c02580030396 0x1400384630d56)))) (q (q (q (w 0x14054806909aa 0x1a62cc82a68097 0xd2c1178a9506ed 0xa3c0d68605039a) (w 0x2a61568069054e 0x3e641e84af0ef9 0x10bc08ccda71079 0x5c05488470096)) (q (w 0x29ac3c1412f8096 0x34b20a2c0070ffe 0x51438188dd091a 0xe20a2c04b1b4e) (w 0x1c8442a414b8c9a 0x5143c08007097a 0x12a460441458096 0x211c42e878b0ed6))) (q (q (w 0x2a40258145100e 0xfb2097c3a9025e 0x36241e5814704d2 0x87c1138bbf0b52) (w 0x4341538201051e 0x436097823d0322 0xe5c423850b0ff1 0x2a4025810d006e)) (q (w 0x4ac08282a68153 0x67c025843d177e 0x2a605484650152 0x41665181e11419) (w 0x2a2086c6af0095 0x1ac4217412f83ce 0x3e43be80ed0096 0x516025883d0ff2))))) (q (q (q (q (w 0xd2c61c837d02ce 0x2a409787a50546 0x1d840b5871c8323 0x44c0a28ca50f02) (w 0x64414c82811872 0x516054812f0f4a 0x10a436088b10a3d 0x211c38c848d095a)) (q (w 0xec089804b0eba 0xec2d1883d07ca 0x2a40a28c3907ca 0x1df40b7810482d7) (w 0x168c086875d108e 0x5ac0cd836b0656 0x44c025843d001a 0x30e405483e50076))) (q (q (w 0x40c0254105828a 0x30e42ec810c828b 0x5ae302885c821b 0x43661c8105021a) (w 0x1df2082c6050209 0x211c3ae87f907e6 0xec08985a3091a 0x43408280a907ca)) (q (w 0x41c09786d48077 0x30e408c403b8076 0x7843d940a98096 0xe40c180630616) (w 0x4941f5846f0e32 0x25246168ba50a72 0x20f41cf80a9108e 0x32c025835b121a)))) (q (q (q (w 0x30e408385b30076 0x514217804b0206 0xe2025c5a70077 0x1ebc01c40638c52) (w 0x4162d2803a8153 0x1e8a086c60f02d5 0x3d6231800701ea 0x211208cc70d0071)) (q (w 0x4be35581258096 0x120a2cda710dd 0x20f4217812f1b4e 0x49408d87f9013e) (w 0x59c4fc416b8096 0x91413e877d01f2 0x10bc1cf8107000e 0x211c211812f000a))) (q (q (w 0x1fe404f883d02d6 0x27e02581250236 0x1404f80e300c5 0x1fe42178125025e) (w 0x12e082804b0236 0x212a031c5490071 0x7ac180409f800e 0x38e14683f9058a)) (q (w 0x1dec03d806f0119 0xb1407b80f304ae 0xc0448e80e3146e 0x32c15383110612) (w 0x664146874b0e16 0x6140bd818d129e 0xb22082c35b02ce 0xa344d0835503fe))))))) (q (q (q (q (q (q (w 0xbac11d892c824b 0xa3448e828b00fa 0x57423b85fa825f 0x10c42c0800f1046) (w 0x1f4047842b085a 0x3a0b5c0490086 0xa1401880950856 0x261c117826f027e)) (q (w 0x1240fa830102d6 0x49409782cd0086 0x1c9c1ad8199051a 0xee41df891c8063) (w 0x5b4393835b0332 0x1a9c12e41258e52 0x4be112828b00fa 0xa9c5ed84e70a0d))) (q (q (w 0xa343018b9b058a 0xc1a09fc199123a 0x1cfc09f8077004e 0xc40928453025e) (w 0x41439f835b02ce 0x5dc383816d0e4e 0x28c13740318e52 0xaec034822f0dea)) (q (w 0x8a407181eb025e 0x1c9c2298499029a 0x9fc0df838a80d3 0x7bc03582c5123a) (w 0x5dc383803100d2 0x59c146872902da 0x2a1a018c35b0332 0xd43af806981f6)))) (q (q (q (w 0x1ae3ae87650ec2 0x1df401a80690efd 0x1ac0b687810f0a 0x6fc10d84c30a72) (w 0x1cc0b3822104fe 0x1a6208877a806b 0x89c035c0cd0729 0x66401a831d01e6)) (q (w 0xc41dd810506b6 0x1c3c0bb877a806b 0x3cc063830880e7 0xeec1ad806b00e6) (w 0x299a01ac031006a 0xc8422681ff08ca 0x3dc079806880d7 0x5b4034c78100d6))) (q (q (w 0xd4018810502ce 0x1ce5d1803080d7 0x28dc1628a4117a9 0x1ec097806f123a) (w 0x1d8438e86f90196 0xa3407b80f300e6 0x1a40bb835b0332 0x414018803500d6)) (q (w 0x11943b0406982ce 0x10c53381290196 0x1a4190844d03fe 0x414018803500d6) (w 0x5f416f403182ce 0xd5411440358062 0x1a614682c903fe 0x24c035c91305d5))))) (q (q (q (q (w 0x126c007842b010a 0x3e03e828b092a 0x11cc0a38603003d 0xa2c03e800f02ba) (w 0x2c3b7891d06a6 0x59c4c580690452 0x3e01a803102e6 0x7bc14b80c90ef5)) (q (w 0x1cdc164831d0932 0xa3401a800f0452 0x62c3c0803102e6 0x1052007c03102e6) (w 0x21c2be84fb076a 0x2418084c90856 0x29403f815b08f2 0x1dbc3bd81c10146))) (q (q (w 0x7e1dc8009948a 0xa2c03e806b0119 0x11c020891d06a6 0x263b78009003e) (w 0x2600482511675 0x17ec27a808903e1 0xb4427f85bb0466 0x5040ac88a30602)) (q (w 0x7e03d80cf098e 0x23c59b80270a21 0x131c043857d064a 0x8a013c76f123a) (w 0x17ec0268089050a 0x9c180898702ae 0x12541418c950ace 0x20427b891d003e)))) (q (q (q (w 0x1dec067807b025e 0x2426380fd01fe 0x3c3c0898b0ede 0x41c0c5817302fa) (w 0x1d2c1ad81670062 0x26018817302fa 0x1c9a007c17d1381 0x1cfa00fc00f05be)) (q (w 0x9e4a7878102e6 0x31c00a816d0ef5 0x100c0044031819a 0x604037870a8013) (w 0x1c2201ac74b0ef6 0x5b40bb801500de 0x2efc09880f3006a 0xb2200ac1670256))) (q (q (w 0x540188d7514ce 0x560b3828d08ca 0x241ad80cb0635 0x10441134031802a) (w 0x89a01ac0f301ee 0x3cc090828d0692 0xc60b3803101ee 0x59c01880350251)) (q (w 0x1be200ac0150196 0x31e4287403183c6 0x3cc2088030806b 0x1e02018c01501ee) (w 0x32c49d404d802a 0x24018804d08a2 0x5ec0968760809b 0x54018804d02da)))))) (q (q (q (q (q (w 0xc601380158012 0x13639681730edd 0x1c3c18dd70071 0x1a614682a70156) (w 0x1dec07f877f08ba 0xc04069817308ae 0x1cf2035c015009a 0xa9c22980ff157a)) (q (w 0x52403587290e92 0x134180828d01a6 0x1a2035c0150012 0x3fc3be877f10ea) (w 0x34c12c84570ef6 0x1c0b987830f0a 0x71c293803880d3 0x1e2c1958255049e))) (q (q (w 0x1be00387830012 0x83403284170fd1 0x34c3bd80fd0efe 0x1ce01c80070f06) (w 0x8c52281011929 0x38c126825700e6 0xc0403783b9058a 0xa340b9806905d2)) (q (w 0x540b38031009a 0xa9c17485268047 0x1d040a4828d08a6 0x13601c8339000e) (w 0x105c48f856b0799 0x1a601c87410e92 0x12f4034824f0129 0x1041dc806b0e7a)))) (q (q (q (w 0x13400180ff008e 0x1ca43a48339000e 0x59c00480150046 0x1c29787408007) (w 0x177422983948083 0xc020873d01fe 0x2401187290e92 0x1ca2001c149002a)) (q (w 0x54011c70702ee 0xe001898b0006 0x8e00a898b0045 0x9c4107865d040d) (w 0xbac01c81b50a7a 0x114c0ea830103de 0x1d0416483210656 0x1d24003822908a2))) (q (q (w 0x241ad828d0332 0x1060018149002a 0x15742b586e31821 0x247c3c587830efe) (w 0x2afc04a841702aa 0x10c02481ef0072 0x240b3835b044e 0xbac06480cf000e)) (q (w 0x1cdc16483210602 0x24146822908a2 0x5cc01180030062 0xe00a801f0082) (w 0x2626584cd0025 0x8fa00ac6030391 0x1c62940239886 0x10614688c88063))))) (q (q (q (q (w 0x2ff2023c53d03bd 0x65c015404d82e6 0x1a613a82408057 0xe200ec0c10039) (w 0x7ac01c406b84ee 0x1ce0f7803880df 0xe203bc2150071 0x80c0ff40398426)) (q (w 0x1f6101828480f7 0x217a03fc5410139 0xc5c4924081800e 0x12c40940858b6e) (w 0x3112043c0070e82 0xccc1388ce711de 0x2362b6815e8113 0x348416585ed0b5d))) (q (q (w 0x1c07d8ba908b2 0x32b403d408f984a 0xb1c03183550bda 0x3ec2d78a230592) (w 0x23bc3184093800e 0x2da204ec3330cea 0x28e29d806504e2 0x2d1a052c92714c9)) (q (w 0x26e449484a303aa 0x31e2b589271162 0x1ea066c27116cd 0x3f43d082c704aa) (w 0x14ec6b940cf852a 0x3dc079822681c7 0x3de115830681e7 0x1da07ec0631241)))) (q (q (q (w 0x102080c2c50fba 0x10615183d700de 0x2034038802f0ff1 0x4160d083ea805f) (w 0x1e0c38f806119d5 0x132400940618e82 0x1cc07f844c8243 0x49609383c480e7)) (q (w 0x18841c180191501 0x115200cc47d16a2 0x17e42cb8c571722 0x75454f41278bee) (w 0x4ae0ea80768253 0x4b616187dd0071 0x4be3c481750e8d 0x4a098c9dd0025))) (q (q (w 0x1804398820b0d02 0x12aa09fc3e5001a 0x506110835511d6 0xb1c2fd89fb0581) (w 0x5062cc81410596 0x34c22d839905f9 0x5362af88ac828f 0x108420c8aeb0c55)) (q (w 0xcec1a0866882ab 0xdd43954157856e 0x56e19484ee82b3 0x29640e184390fa9) (w 0x44c0ad415d8846 0x136138804c82b7 0x57e3f9803b0e65 0xb1a0b5c0fb0451)))))))) (q (q (q (q (q (q (w 0x24e20a0c00d0282 0x352c423416d9276 0x5de0ce873a82df 0x7120bec16f135d) (w 0xe320c0c54d18d6 0x298c39941838846 0x237406a418d900e 0x356344868d13b6)) (q (w 0x17f42da89dd0011 0x3ec3944191834e 0x66e2b58cc48333 0x676347862d05dd) (w 0x31636686d90189 0x8720c8c00d0321 0x124406286910d1e 0x157c00440c592da))) (q (q (w 0x211c0cfc8b7034e 0x129c46741ad801a 0x36ea062c423018a 0x210406283df144e) (w 0x5242e08423103a 0x11ec0d68a89085e 0x3162d385e5000e 0x1d020dfc53b085d)) (q (w 0x6fc06241c78a76 0x26c03c40c58b4e 0x87408880b50c66 0x1a3c321864b033a) (w 0x2d64366805700b6 0x2dc6d5818509c2 0xbb203cc42305e2 0x159426840b583b6)))) (q (q (q (w 0x231c2fe80090286 0x3400388b7034e 0x1b5405a81e48223 0x5bc3ae82f1085e) (w 0x169c23d835b0222 0x8d402740b5818a 0x1a2c45886e90ece 0x108c03c81d30d0e)) (q (w 0x14ec0c284810916 0x10bc420881d016a 0x5bc2d38a890eba 0x3141ad847b0222) (w 0x3741d0404f800e 0x2d62d289d680f3 0x90c366404f809e 0x9c42118090818b))) (q (q (w 0x9c4211841c8123 0x167c04741438a7e 0x23e23180fb0126 0x16aa049c82b10a9) (w 0x310c41e40fb80c6 0x101401f8030833b 0x180c00a84c709f2 0x6fe19a820e807f)) (q (w 0x2e003800b019d 0x33e215842d0025 0xfe22f8007007d 0x9e204ec1dd0139) (w 0x13c2d385a5033a 0x20442428818809f 0x5d42b9419d901a 0x34ac3be41c9896a))))) (q (q (q (q (w 0x1f6a0e5c42f0846 0x26d41a685d30c36 0xd3402f41cd862e 0x72e2d381ca80bf) (w 0x9ac0db897d0131 0x14f40ee81650116 0x1ccc1fa82230ad6 0x26d42af805f0026)) (q (w 0x1d0c00387410702 0x155c2e98599010a 0x3430583170bae 0x11f424184870e4e) (w 0x24f423d81cb0e76 0x182c0e64013809e 0x4c149405f801a 0x218c242883e8027))) (q (q (w 0x28240dc8684810b 0x23740aa409983ba 0x55638287030c86 0x2d20b2c9230e75) (w 0x64408840138026 0x340cf41119036 0x1e2c1958ce48323 0xc5c392819504f6)) (q (w 0x62416e419f801a 0x21920c4c065033e 0x17c403818903ba 0x1c23d819102de) (w 0x11ec08881ad017e 0x88c02785c11186 0x17e02785c11186 0x1cd43a4896302ed)))) (q (q (q (w 0x17e027847b00be 0x2a0a088c43f108d 0x3fc2cc8aa500f6 0x1c0a0848f0bf2) (w 0x17d207fc34f0c0a 0xb1c165859909ca 0x50422785ae8283 0x1c1a780ff099a)) (q (w 0x2b400840ff8c0a 0x5d406e8528815b 0x15520a0c4a30efa 0x8da0bbc39d0746) (w 0x11b435085690cfa 0x2b40a0817713a6 0x122423f80650846 0x77408888451082))) (q (q (w 0x110c00840ad810a 0x2b405f848500ca 0xfec0d8808503ba 0x1c088860501fe) (w 0x2b40548110815b 0x13c02f8165033a 0x3743c0405f8026 0x1ff40ee80650022)) (q (w 0x2fc003885501fe 0x43441e82230e7e 0x4c02f881110ba 0x310c1814011809e) (w 0x12c49e40118022 0x4602780110027 0x1302027c4b516ed 0x38406b868f0c86)))))) (q (q (q (q (q (w 0xb5404d882680bf 0xd9c34b81170496 0x2dc5f2825f02a2 0xf5a04dc18b05e2) (w 0x3418c40ad801a 0x4460068bda821b 0x13720a0c00d0f71 0x341234165801a)) (q (w 0x6260068d9882ef 0xfaa0cec00d05b5 0x340d3419f801a 0x6b6006825a834f) (w 0x1b20d8c00d04cd 0x34096406d801a 0x4160068104825b 0x402020c00d0081))) (q (q (w 0x19c4205400d801a 0x4062a0856b03ba 0x15ac2c880c70dc5 0x6de25a82f2818f) (w 0x5ee0bd84b505c5 0x24f40dcc60b0445 0x18b4325809a8397 0x108c0bd877c8137)) (q (w 0x169c0038011107e 0x2d40e5897f03ee 0x36c02b810e82f7 0x7243be40578746) (w 0x2c4c0a780f081b7 0x1ba430c8a2b0132 0x19f432189cb1162 0x1b3436086c70746)))) (q (q (q (w 0x1944d78bbb0f66 0x26605d80af0846 0x264057c1750ef9 0x207441f854101b6) (w 0x2660038a891082 0x11c13281d90ce1 0x26604c873a808f 0x16241c884a70c6d)) (q (w 0x1f543bc84d9046a 0x108c34c86c30dca 0x10f42d380988177 0x3c64c8843a81b7) (w 0x25fc22f80db0525 0xbe206dc01102f6 0x43e06d85a701fa 0x1df43fc81dd0239))) (q (q (w 0x1c2d3883f015e 0x10f415c811d81fe 0x70c13880c4829f 0x20fc057880d14b2) (w 0x1c2a085a700ca 0x1a3c4858a18815f 0x138c5dd86cd0ad2 0x53c05782b8818b)) (q (w 0x168c097414f887a 0x43c0a7829282f7 0x36e008845f01b6 0x2ebc49e410f8296) (w 0x108c03286250316 0x26604c8846829f 0x10f404c80bf029d 0x26408e80ae8133))))) (q (q (q (w 0x5d40bd877c8133 0x2be21180650c4a 0x26405780bf05f1 0x36c008810f1346) (w 0x26606785008023 0x36c0088b990525 0x1fe2008c011005a 0x46400840af8236)) (q (w 0x25c059897e817f 0x169c05740978026 0x4405f809701b7 0x128402e8b18812f) (w 0x19e202ec5fd000e 0x1c7467384270b1a 0xd42ab85e310aa 0x322416c8a391696))) (q (w 0x20c419582270ad2 0x373420283ab194e 0x1744ee803d0012 0x12c2da85fd0322) (w 0x118c119854101ea 0x261578271000e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,207993875794555024665588318212),(1,100609676443681),(2,14362550358),(3,231),(4,5172640914298833047983057732542505),(5,118209782112297),(6,70124671231164953828556840),(7,83567246057501),(8,14429650997),(9,10268180533),(10,17114603739),(11,8322211925),(12,446468079780826201457320152107589409325062),(13,56831149707677812535844767440579002384),(14,126032730542822310992363525),(15,85772108046369),(16,436875554885640197),(17,139103321686044),(19,123155503390753),(20,4685909887870237401113),(21,77380661308244735986737297),(22,16912220213),(23,139103321096256),(24,1153061709118423246),(25,9445881521098660233415),(26,123154966519841),(27,16979255381),(28,792724804889280552),(29,12953264180),(31,140202833838295),(32,869298644212678696),(34,16913277052),(35,3837386682076825460744),(37,1581209),(38,11806208971389213597721),(39,4685936918816333496351),(40,1148546013185368254),(42,15436062822),(43,257522660962837357905978753031),(44,32156158269903500777275019645563742640222649917458),(47,71946615370704290957571460842125467671),(48,10331212592764192342038),(49,1908776),(51,84628017354219986402648089),(52,572013781887213585),(53,106114751782952),(54,968380035038740532),(55,100617059360808),(56,139103321989175),(57,968374534258720808),(58,1585335794820947993),(59,1044931881714614312),(60,2398346975798601441305),(61,1035923583015108649),(62,864788446912544809),(63,631425888172595680008607154201),(64,876646),(65,16980295766),(66,1135033556780458077),(67,6845628440),(68,3800466164085841797151),(69,2576128490155799620174094440783916),(70,1657384043480408143),(71,140202162446489),(72,572010483352412191),(73,139103656788064),(75,17047412789),(76,77379554490088415019925649),(77,4828546943436668739453934621215303355871764505),(78,37782732185000561783152671),(79,14362132566),(80,2398346968101818671124),(81,31132238211059699708854297),(82,1860078462707761255),(83,26296534923586286502748168),(84,17114341416),(86,106115557081140),(87,10268344374),(89,572013781887410217),(90,2064437),(93,566250962566165857839638003642038808289305),(95,14428839976),(97,4685936901221194661919),(98,42540468505995334637675057385746858016),(99,4381532843919544367696544703053872),(100,86321663205428),(101,86321931657268),(102,31132238211059699708854294),(103,123709689569425),(104,1044931881580167208),(106,97020208170713515223670809),(109,10268098613),(113,572013782223011878),(116,8486204919017993052181),(119,1540282755446136839),(120,31435465893739874455027720),(121,100615582834820),(122,14429659283),(123,100615246479400),(124,123151678365780),(125,139103322177576),(126,17114832936),(127,1148536115432972329),(128,38387195238923064110817288),(129,712789),(130,9445881507352281227316),(132,38387195238940657437827094),(133,1143983580423577623),(134,139100905914420),(136,9445881505702342967468),(137,106115556941876),(140,14429659176),(141,12282175572),(143,4685936913316963606553),(144,1148541615004664012),(145,16913186940),(146,262470492037476332793661702193),(147,77380661330763833635692734),(148,13208620918393929523287),(149,1044931881579380775),(150,57733181580107307199561768),(151,1134990677303369761),(152,9445872513898600054941),(158,3210026233041367851037),(159,9408979014755863240756),(160,9445872497404247769248),(161,38387195238944505728409632),(162,9372080964727183515735),(163,8377184876975509421504930320293911),(165,1769512),(166,1148557008301686989),(170,7768425350806505642397481509838873),(171,119695093600585788241993750),(172,1044938478650040372),(173,106113409269812),(174,7140220300587030974845206449692697),(175,819690320177823768),(176,33249297399054536035139615),(177,103366374359080),(178,140204712583220),(181,968378385771470900),(182,105563586043937),(183,1144000075715584093),(187,106115691372596),(190,12987651827967239921696),(192,1720444883825246273),(193,111225861345971598904533033),(195,31434469665955660219809809),(196,896316943107244164),(198,9335020875280932061208),(200,140204712886487),(204,968374535332282392),(205,38387232159455902125506608),(206,896316941429547060),(207,9445881489757880590388),(211,140204712902876),(212,9297843639466133823521),(213,1657385142991986736),(214,869295344537747508),(215,977386678698819648),(216,106115154231348),(217,1024102),(219,38387453493360439157252127),(220,16980123688),(221,1315075283132653581),(222,732948758678933967724783665156),(223,1860056472005124151),(224,963853893275656326),(225,3800466164084902141972),(226,7181353014),(227,126454038601752),(231,1035927981531652233),(232,11074052148),(235,7896062248092404195380),(240,138548934877277),(242,819740900598718518),(244,57730893855042556951920672),(246,4685936918816468205648),(249,38387453524891682184962079),(252,38387195238936808475852831),(253,18740379562070184911118358),(254,1153027619224346784),(258,139654957023358),(264,4726370955357657052963518199046294),(267,7932807100958975205428),(273,2097192),(275,9798992004),(276,104465886789684),(277,11073388584),(278,14942245541958624911366),(284,123160135065756),(287,139102583488540),(297,1139534415145738326),(316,16912449632),(323,1148541064644665496),(324,968374536943902772),(326,12282388532),(334,1477224662806372377),(338,1927644548725809184),(342,103365100077108),(344,8782540868951955669640180626825224),(345,4612122911576070422557),(350,671110017394835484),(351,139652339056725),(363,15385156547615750807578),(368,139100905775156),(373,103366375276596),(378,83569393541149),(381,1711436584051908637),(387,100616321007668),(388,864791743836618804),(391,26296534901074885502820381),(393,572013783363665942),(399,4685936901221194653721),(400,100617059221556),(401,117651435364375),(403,15033172055),(424,97866468073524),(433,4685909879623765975069),(445,76775054659769705311027350),(448,548888),(449,32039855016569794759639046),(450,154487894016032),(451,124805576818740),(452,139102583455768),(457,14362320982),(459,1139516820878950452),(466,1139516820879081524),(468,103366375145524),(471,869298640253255708),(472,463918594066292761),(475,176480139984958),(476,104465886666804),(482,15053020595190753755202),(484,1661888742619406374),(489,105562780344361),(490,16912220245),(492,9408979010347682152478),(493,31133049881308641494245398),(494,13577299091389214728261),(498,139101174472756),(499,15034138720),(500,97867072053300),(507,106114818875444),(509,1491011),(511,7969714099905276977204),(513,15503646772),(518,77379554481080116186423441),(519,19647073881740212246355976),(520,100615582687284),(528,1585320400853245984),(535,835668),(536,123709890871453),(538,76776124165513492979482648),(544,31435023104301719850483720),(546,3800466176178926116886),(547,10330469445491778330632),(548,1139511321576022068),(549,139102583783488),(550,100616455241780),(564,819708464871432246),(566,33249260505569135985737753),(568,1720444883154100286),(594,119687567288493311217205314),(601,9334759650554794115102),(617,257506036793989633953746829320),(621,9334737104521325355032),(632,1477237308465479748),(638,138546787024920),(642,11843102459536431374361),(653,1860047126223708198),(656,16913186901),(658,3579082704007507157012),(661,1771072099553707761684),(662,77380661308242536896782496),(664,141295700582464),(666,10920940888539839799313),(681,123622995615119366364069913),(685,257520848090832964249748480025),(695,38386973864499874327953437),(713,4685968447862754230310),(714,3579091724402780610592),(750,118209782145156),(753,4058720581118245281824),(754,53331951624225),(778,16912924726),(780,1787965337157812228),(783,1823994134176776196),(788,463918594066292758),(790,3547445),(794,14093884489946423025695),(800,3514649),(801,3547417),(803,3318043),(805,3547421),(809,3252517),(815,2892073),(816,3481897),(818,1153027620095795233),(820,1783483730447679532),(822,1819512527466643500),(827,1076479072627450006),(834,10920936392636995239961),(839,3547457),(841,17114661089),(843,29319845686869884097708052),(856,3800466180030907809814),(857,6715317487940734992405),(860,3800466176181140709398),(861,140202229071968),(872,3579060207449779937300),(874,12281610264),(879,4685936901222000156720),(880,139102583701558),(884,3481969),(885,1787965337627672585),(889,124828343131208804029096006),(891,3416445),(894,31133418946813196778070041),(912,69825901346903),(913,138554035372056),(953,139653010940109),(963,104465887019047),(966,17114603735),(970,1585335794820972573),(979,436896994691325972),(982,4219246330294658315468693994274948),(985,3837359667077674434568),(986,11806488200064608370720),(987,140752522494104),(992,83023128240212),(1014,15089828501747556081668),(1016,1135012671898640540),(1025,138553900974133),(1035,193528878342176),(1042,38387453349227657217417241),(1044,139103657705574),(1092,3383639),(1096,3383607),(1097,38385424085766964454301704),(1098,154485544902678),(1099,2287643980713353723924),(1101,4685909874125201203225),(1104,1153061708313116883),(1106,1265559328744988697),(1108,29319661174411294549549081),(1112,3383679),(1118,141295566454848),(1120,141304357945408),(1121,141295700901952),(1125,2029313002487754702868),(1130,3416405),(1131,13023838211936606199833),(1134,3514721),(1139,4058752127205888016406),(1146,864776896871931929),(1148,83568722632727),(1163,29319845709414273399390228),(1168,17114833128),(1171,3383655),(1175,38386604821521011883319304),(1176,77380661308242536427020448),(1177,8486204919017993150497),(1188,141295700574272),(1189,257511175503540295367743766536),(1190,122113314174702019414515744),(1196,11843278096073809510436),(1200,3449161),(1208,83572547723273),(1216,1008876142432354391),(1228,17181712599),(1229,9445746396616225054880),(1235,18740379517029239962648584),(1238,8486367034860347514944),(1239,193520556802080),(1241,1010265461440143036156815343645),(1245,3514697),(1254,15571099801),(1261,3449113),(1263,1585389670891126816),(1267,32644834489262066062721056),(1270,1265547233580154912),(1273,16980443329),(1284,202317321011297),(1288,2629913),(1289,140203303641303),(1290,14362001461),(1295,105562780213273),(1297,15571017881),(1298,141304357806165),(1300,139654889193557),(1301,1261030437799796758),(1304,33551491928950896100589612),(1310,139650863194285),(1316,47834393403415),(1318,15101255873),(1321,819724958619672630),(1324,1585320401322909721),(1329,140204712845465),(1348,126452360929364),(1369,9408852906269715611798),(1380,15101264065),(1381,1134986279256465449),(1382,79170474745897),(1390,9297978754048064987190),(1392,4685909893919564873760),(1395,1139540462862303411),(1403,1144052852139499615),(1404,1396149973036507155),(1405,12987079838376621940768),(1416,869283249304879120),(1429,9335047902374241239068),(1432,257506036793989633953746812936),(1442,37782953658532082238308398),(1446,257506036793998641153001570312),(1464,4685936901222134317088),(1466,4685968444013859799072),(1467,4685936918816468205600),(1481,17181630617),(1486,702614874425565214),(1489,17114603673),(1490,17114529985),(1501,33249297399069380650074144),(1503,972865490711117959),(1519,1148555358832697534),(1520,227054990180374),(1522,11806353092076257116189),(1535,12544222866020157857817),(1569,16980386007),(1570,11806353092075787255839),(1582,11806208974138932191257),(1583,138553900974165),(1603,8302034750497363517593),(1611,69825498456095),(1617,139652338819167),(1619,140204713033950),(1622,999917878961823879),(1656,138550679609398),(1663,1540282755446136851),(1685,4685936918815528181785),(1691,5608377720134768689176),(1714,138553498271829),(1716,9371648634557662142485),(1718,8264843990133075779605),(1719,702645110458007573),(1723,138551350698048),(1742,194070715285591),(1745,436896996973273119),(1747,69825901371479),(1748,1585320401322582033)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2614025 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x216a01ec0071005 0x1e2202ec781013a 0xf402e80890b4a 0x17602a8862807b) (w 0x36c00980090079 0x243018b928013 0x2605f8011012e 0x342008c5a31181)) (q (w 0x1d8a009c077039e 0x1bca01ec78306c6 0xe7c2b589270252 0x1b8c1ee84f0812f) (w 0x107c36b89271376 0x12946ce89b2813b 0x110402d86eb0fda 0x2dc1ed848b01b2))) (q (q (w 0x16e1cf84230316 0x29a05fcd9d09c1 0x12040a940a780ca 0x194c14f81bb0276) (w 0x187c33480c1003a 0x191c198832d04da 0x2f941b38cff01de 0x18b43258889129a)) (q (w 0x1b3436186c10d1e 0xbc40c2842309c2 0x3061db835e803b 0x1c428814510c5) (w 0x1ffa068c0090b4a 0x366003808701ca 0x1c04380670ffd 0x1d8c6d3876a81b7)))) (q (q (q (w 0x1c3d3878281cb 0x1bf43c540ef816e 0x1a3c321809a821f 0x260442a409b8d9a) (w 0x369c01e411d90ba 0xf6003804b135a 0x20c6d380ef09b5 0x2404180e50012)) (q (w 0x328c08740ef800e 0x16c04d8a58821f 0x21940bf810e80b7 0x1c07280ef0e92) (w 0x19a04dc0090106 0x26c08e4067914a 0x26e00380090106 0xb604d802d01a2))) (q (q (w 0x814004803d0009 0x1419380d10012 0x2f7a016c009005a 0x190c19586cd13be) (w 0x36406d80b7112e 0xf61ad85b509b6 0x2fc25780670e51 0xf6211803d073e)) (q (w 0xf43ff8469017d 0x1e0a01ec423000e 0xf40038813061e 0x22244b0801a8137) (w 0x1b04362827104ea 0x19c2718bbb0e6a 0x329c0d3856908f6 0x6e29d839f0846))))) (q (q (q (q (w 0x26c00d84a3017d 0x16a00dc03d0846 0x1ccc3ff87f30a76 0x108c01e801b1002) (w 0x2404183fb000e 0x2dc36887828037 0x24041800709b6 0x128c25783d8807b)) (q (w 0x156c111405b855e 0xe7c2fe873500b6 0x14c04a870a80b7 0x2eec3d9826304ea) (w 0x104c23d81a30812 0x329c0d380310ad2 0x16d42fe84a3095e 0x14ec02d80bf0846))) (q (q (w 0x108c143803d073e 0xb400d80090106 0x205c0d3401b85ea 0x1ac45f084a30d82) (w 0x37c3a5403d873e 0x1c3b18727007a 0x1d2a01ec0090106 0x6c393803d02ea)) (q (w 0xdc406401b805a 0xf600480830096 0x17f40d382390061 0x210400e40318b6a) (w 0xc3c01884a30b2a 0xdc016803d05e2 0x20c00d81070702 0x7600486e10012)))) (q (q (q (w 0xdc00e81851019 0x24041801b0096 0xdc00d811b047e 0x241f380090106) (w 0x2450a401b816a 0x206c0258748803b 0x1cec025880c805b 0x7400b802e8063)) (q (w 0x169400d84d504f2 0x16002873c803b 0x28401bc6090445 0x2dc17884d504f2) (w 0xf600e801b0b4a 0x5c370813d0ef9 0x2400284d504f2 0xf400e801b0b4a))) (q (q (w 0x1400b86d4803b 0xf400e85a50012 0x13540118278803b 0x6e2d2801d0036) (w 0x111200ec08310a1 0xc43be80df02ea 0x1c4228829107a 0x8e004801d002e)) (q (w 0x1e0a01ec39f1151 0x119c0a540538122 0xf4004810700b7 0x21140038829107a) (w 0x2400e80170046 0x42407e8204807b 0x2bc42280071052 0x2924004801d002e)))))) (q (q (q (q (q (w 0x5c4228389015e 0x1df2033c009003a 0xe2405780670112 0x2114414883d007a) (w 0x2400e8017000e 0x53409040238046 0xf61028015034e 0xde01180370089)) (q (w 0x1941cf892f0ef9 0x1354049849d007a 0x114017801b000e 0x2400e80170046) (w 0x119407d4037806e 0x542da8130807b 0x266c01e80b3040a 0xe2423280af0326))) (q (q (w 0x24c3048037005e 0x8c26a8045093a 0x1c004801d002e 0x12c39440098036) (w 0x24c4218401b8eee 0x8e0cb802b019e 0x1852004c5a50011 0x20a402e402b8dc2)) (q (w 0xf60818004806f 0x2112022c253101d 0x114428402f805e 0x162c20d8124808b) (w 0x24c431405d8b12 0x20e15f884680cf 0xb1c2dc81f506b1 0x22657385d50592)))) (q (q (q (w 0x178a048c9591889 0x2962049c3350ad6 0x744036409591ba 0x75a036c009074a) (w 0x26e004839702ee 0x2440d81650fe5 0x2430381048143 0x2de07686b8816b)) (q (w 0x18a205fc1671295 0x13f2067c74111f2 0x154c1e240d18b46 0x56415640d995f6) (w 0x3960ba81f881b7 0x3740ba83851455 0x2efc1ff822681db 0x32e00480cb031e))) (q (q (w 0x6f4118865302ad 0x2f444886610d0a 0x232c5a686390c7e 0x77403280dd1456) (w 0x362077c0090a7e 0x1a344ed88dd0842 0x46206cc18b0d12 0x10bc6d3883b0126)) (q (w 0x2de05b877c8127 0x24c4238a63003a 0xc427e85e5085e 0x12049c0090e76) (w 0xc42178119016e 0x85c38c40b78e76 0x368c199883b030e 0x2421781dd0a76))))) (q (q (q (q (w 0x9c4159875d0efa 0x1cec0188423016e 0x24e01885e50126 0x245a05bc00901b5) (w 0xe1c1c784870156 0xb8428685130e4e 0x88c21180b70b9a 0x13f411580630232)) (q (w 0x36e0048017000a 0xd9434381bf00a5 0x1c19a80db04e2 0x11ec06240538126) (w 0x108c062c5fd0322 0x6427140fb8e92 0x3ac073896111ba 0x3342b686890d1a))) (q (q (w 0xccc0b08c450122 0x1e2c0ee842304e2 0x3ec531886b10ca 0x14c06d854104e2) (w 0xfec27e8017000a 0x168c0048093000e 0x85c01a40198126 0x241ad84d502da)) (q (w 0x8ac03180b6806b 0xd401340538012 0x24c26a8017000a 0x6604985a30032) (w 0x206c013c1f90035 0x44004803b010e 0x24c01e84231726 0xec0b640118032)))) (q (q (q (w 0x5e400d40918012 0x3d404880cb0e2a 0xee004803b08c6 0x640498011007a) (w 0x108c0138d368023 0x67a013c009010e 0x9a048c009032a 0x6dc00d40278b46)) (q (w 0xf942b5814108f6 0x21c27e8d370c16 0x59c2d180090e6a 0x640088423004e) (w 0x12cc0f240118126 0x294c0a18bbb096a 0x1ffc29d8423031a 0x1ccc08c8271000e))) (q (q (w 0x344004801102be 0xd400480110ff2 0x24008873302be 0x4600887f9007a) (w 0x666d4865f0a69 0x237457c847100b1 0x1a3444888b113b6 0x1ed457086870d12)) (q (w 0x6e138818b066a 0x72013c5a30039 0x1662d18035802e 0xba40c580790ef9) (w 0x36203cc01100a6 0x1a1c458818108e2 0xba40c5833506c2 0x1e2406a8c5c810f))))))) (q (q (q (q (q (q (w 0xb843088a2505d2 0x16b41ad84d500a6 0xfec2d1800900c6 0x17a049c0790022) (w 0x43434b86cd0492 0x35a43b5842302fa 0x1354435861102de 0x240c5835b020e)) (q (w 0xd9c04a868c80bf 0x7843f8801304c6 0x21c049805f1242 0xba4233843d00f2) (w 0x18c02985b10b5a 0x1c26a83fb0456 0x440c5835b020e 0xacc00040138012))) (q (q (w 0x845a6884501c2 0x108c0e1806500fe 0x7741388541108e 0x6004818b0166) (w 0xac435086cd02b9 0x9c40c580a300ca 0xfec00985410002 0x21c43240018022)) (q (w 0x5c03180531242 0x1c41f85a310c6 0x6c06288648027 0xd4009854104e2) (w 0x20fc21185a310c6 0x1c1fd80010102 0x235a000c0110316 0x4e28989af071e)))) (q (q (q (w 0xb842e6875503ca 0x43fc80110316 0x18c11585ad00a6 0x43fc8cf10012) (w 0x10e44b0829c8037 0x294c0c18bbb0dce 0x14ec21187f90316 0x1ffc00d81c304e2)) (q (w 0x860008011000e 0x62c40280c50069 0x1ffc29d84230ff2 0x6c1388011000e) (w 0x168c0008021100e 0x1b02000c0010ff2 0x1ac03a8077014a 0x14ec08980ad0eba))) (q (q (w 0x211c4228a8900a6 0x8ac03180a913e6 0x6e004842f000e 0x4fc42380e50ef9) (w 0xec441d8423000e 0x86004801b085e 0x17e0ee889b0ef9 0x2b3406e81751699)) (q (w 0x1d642380910efa 0x1d40f080ed0ef9 0x194010805f1292 0x203400d81dd0a7a) (w 0xb84308401b885e 0x4a010c0090226 0x1d5c30884870b9a 0x13542ec802111ea))))) (q (q (q (q (w 0x26bc28d86c08027 0x15ac1d7817f0a76 0x1dc0ea85a30012 0x4c4f9836f03c2) (w 0x6c26a85d90042 0x18c115822300a6 0x88c00d85310012 0x204c4f98c5e8027)) (q (w 0x6c00380630026 0x18d2009c0110002 0x164a010c17502aa 0x17e23e84830116) (w 0x3c41c180d711cd 0xbfc09c82d680eb 0x1864341866d0c8a 0x1d405e80b1045a))) (q (q (w 0x17c05d81ed094e 0x4041ce83a304d6 0x19423680e5008e 0x15ac0ee88150846) (w 0x9ac02f40478012 0x1942368101073a 0x17e2b581dd0a82 0x17c03bc3c91411)) (q (w 0x17e2a081dd0ad6 0x98c1bf860b0f11 0x6458880650202 0x524023811300be) (w 0x15040ee80770042 0x168c004801b0ad6 0xa43c140198036 0x6600380190846)))) (q (q (q (w 0x2e4014c4870a49 0x1d2023c8f50eae 0xe741d184a71ade 0x108c032846d03da) (w 0x1dc0108b9d020e 0x6c2a080190ad6 0x24cc014402183ba 0x64010876301d2)) (q (w 0x6600d8107000e 0x1ddc010c17501dd 0x2d32014c01b102a 0x1e240d48acb01ba) (w 0x17e083886f0122 0x4fc43580210f15 0x1c01a88c300be 0x168c004806503ba))) (q (q (w 0x642a0801b0052 0x1e2409f878a8043 0x4fc3b440298012 0x240838d690172) (w 0x3740ba88ca80bf 0x1c01a805f0052 0x77401080470b46 0x1e0a00dc0190036)) (q (w 0x119c09f808501da 0x6c4098865174a 0x13541fd80130032 0x40088107000e) (w 0x34ac3ba40138012 0x4c21180070ffe 0x4fc67840198022 0x644038ba508ce)))))) (q (q (q (q (q (w 0x400987f90fe6 0x13540038011020e 0x2414640018012 0x4e00483e48023) (w 0xbaa00cc00905c1 0x24114401b8012 0xa600483068043 0x432023c0090159)) (q (w 0x24190405f8012 0x1de004835080eb 0xea203cc0090749 0x241dc407f8012) (w 0x21600483e88103 0x10d2043c0090821 0x24224408b8012 0x25600481648127))) (q (q (w 0xc22051c00902ed 0x2420140a58012 0x2b6004844c8153 0x13f2058c0090339) (w 0x2415e40b78012 0x2ee00480c88173 0xfda05ec009042d 0x2408940c58012)) (q (w 0x32e004819e8193 0x8aa068c0090359 0x240d840d58012 0xe004800281af) (w 0x58a06cc0090511 0x2407b40db8012 0x1ce004807281c3 0x57a020c0090081)))) (q (q (q (w 0x240ad40e58012 0x26004816a81cf 0x52a075c00710a9 0x2cc07540ed88be) (w 0x12c408811901d7 0x1d82077c0010e7e 0xba400c856b104a 0x4003805310aa)) (q (w 0x6e4408401981de 0x3ac00cc0010032 0x7ea075c00110b6 0x3741a288930cca) (w 0x21540ee878100ca 0x20440098007117a 0x442d801901d6 0x441e85a301de))) (q (q (w 0x212400083268027 0x4e00980198002 0x310c05b40eb81da 0x2cc03340ef8026) (w 0x1032033c0eb0002 0x5a450f87571656 0x77403287771126 0x1c4409845f0c12)) (q (w 0x4077806704f2 0x19e003801301d6 0x19c07580b30365 0x3ae526880c80e3) (w 0x1c407585a300cd 0x98c09540678026 0x1c636f83350b26 0x71c3a087350ad6))))) (q (q (q (q (w 0x15ac29d807081d7 0x2032038c09f035e 0x1c42d1842f023e 0x1824307812301d6) (w 0xba4111814b139a 0x354003806300a6 0x14e03380130002 0x27c2b581f30efd)) (q (w 0x2cc41440718a82 0x1c0918017005e 0x4c033805300e2 0x10bc05980308027) (w 0x5e00980530b46 0x4c00b83b100a9 0x19c029800700e2 0x5e2d180b68027))) (q (q (w 0x20f442e89211ac9 0xbe00980630002 0xbc07686930105 0x132017c01300c6) (w 0x284422340538a0a 0x5c45a6404d809a 0x118c2d186ba80ab 0x4009885d107a)) (q (w 0x1c60ee805280cf 0x1cfc017800710aa 0x152041c00100ce 0x59c465405584e6) (w 0x1c7404880cb1ada 0x2044302806500aa 0x19c39f80dd0106 0x774009885d107a)))) (q (q (q (w 0x1c00088550a7a 0x19e0008781005e 0x1d245c9860907a9 0x19c0098001108e) (w 0x25c405f852c8107 0x8e13880230862 0xd9406681470d0d 0x1c9c007809184e2)) (q (w 0xcac3a081dd0046 0x1cd42638007024e 0xfc5098539149a 0xbc22f8603002a) (w 0x3e03380831746 0x1e2c003807110c9 0xbc0078a4d1036 0x1e0a011c0670026))) (q (q (w 0x14b40b38091009a 0x117c003843100ca 0x1c6263803f0c06 0x1df40ee80dd03f5) (w 0x103c6b74083885e 0x41c00f82710a56 0x37444a409180ca 0x7740748783022e)) (q (w 0x7c04180650122 0x1c41388107000e 0x284c29c80510656 0xbc033800f0046) (w 0xf4c0b38098803f 0x1c603281fb134e 0x2acc22d85970065 0x204c0ee807101a6)))))))) (q (q (q (q (q (q (w 0x131c028832b003e 0x8c30180151426 0x19c22f8a4d001e 0x18a2007c007005e) (w 0x1c00988650216 0x56017800f000a 0x1400a8ba3019d 0x1c017800107ce)) (q (w 0x3c00c4005801e 0x8141ea8846802b 0x4e00780130002 0x77402983b10efd) (w 0x1e0c032804c8033 0xbc002800f0032 0x2d438d4019800e 0xec43bf880f00aa))) (q (q (w 0xc8c2a081dd00ca 0x4c00c8007006e 0xbc0078005002a 0x1407687fc800b) (w 0x2f4389400f8002 0x15ac060806915ba 0xce400387ff1886 0x39413887fd0e66)) (q (w 0x140008775100e 0x1ff43998ba3001e 0x30a009c001000a 0x9c418f401584e2) (w 0x43fe8a4d0fe6 0x66009800f000a 0x10c455986771141 0x45c08a86b301a6)))) (q (q (q (w 0xcac4f684c7020e 0x1fcc093827102e6 0x117c5268603007e 0x1ff400c8807098e) (w 0x1403287f90002 0x1dd428a8013001e 0x1c3ff4001800a 0x1401580050002)) (q (w 0x21405d82268003 0x1600080e10022 0x6ac28e839d0249 0x4dc09a85591462) (w 0x1ba40a882fb0b86 0x1df432586f7124e 0x1b3436186c10d8e 0x17c42281e10f2a))) (q (q (w 0x3429d81d500de 0x20fc05c883d00c6 0x3540548011103a 0x38405580db05d2) (w 0xabc21e81c50006 0x1e0008073000a 0x232007c0250259 0xe3c1c185130aae)) (q (w 0x5445ff81370266 0x1b1c32588d50dd2 0x296402b86cd0d86 0x1e2424384230a76) (w 0x1c8c13c88630ed2 0x38405582e90152 0xabc21e81c50006 0x17c0038073000a))))) (q (q (q (q (w 0x4406a800d00de 0x168c000806301b6 0x1f040964005800e 0x440378075058a) (w 0x407080db01aa 0x160768004800f 0x406d800700bd 0xabc057805a800f)) (q (w 0x172009c001000a 0xcdc197809d168a 0x148c37184bb096e 0x1c840ea856b01c6) (w 0x211c29d839f012e 0x4c0318693001a 0x20fc41d8007108a 0x2a40088841103a))) (q (q (w 0x1400080db01aa 0x1c0028034800f 0x1772002c0070b46 0x1bc03a82c5001e) (w 0x17c6bb40078022 0x354020880d000e 0x1400080db01c2 0x403c844a800f)) (q (w 0x36003800501aa 0x1bc01c87c101a1 0x354406804700d6 0x1400080e101b6) (w 0x1c0068520800b 0xce43be4005800a 0x1dc2ee80a4800f 0x2dc2006c0010022)))) (q (q (q (w 0x20f43c68847000e 0x9c400680ab0386 0x14054883f0daa 0x1e000800306b6) (w 0x440438189190d 0x13b4108400f8002 0x21c07980d9001e 0x3e00080a90022)) (q (w 0x4e42e84870115 0xdec2ab82390111 0x2c44f3822700be 0x3cc049846301b2) (w 0x1d240098423010e 0x1c00182af10ba 0x150400682710016 0xd6c0008095000a))) (q (q (w 0x1d0404987628027 0xc00280a90286 0xc25a856f0002 0x6619c8001000e) (w 0x105c03e87730f59 0x116c0248043034a 0x2b410880c7147a 0x2406c80b1044e)) (q (w 0x288c079809308c6 0x6442a873f010e 0x2c00880950026 0x15041ad800d04e2) (w 0x5c00080a9000a 0x70c4324017800e 0x3405580a9192e 0x66002835b0002)))))) (q (q (q (q (q (w 0x6442a801510b9 0x1400080030152 0x70c4314015802e 0x2ac00280a904f2) (w 0x168c1ad8001001a 0x1c00b8015012a 0x66c3c140078002 0x184425180130f02)) (q (w 0x23c2318b93195a 0x1d4195807b0e52 0x9c40cc8021015a 0x2a4002854106b6) (w 0x1e0a009c0070002 0x1c00987810386 0x3405580050152 0x1d22003c35b0002))) (q (q (w 0x6a009c7410186 0x45c0da8641054a 0xc00980651662 0x2ac054854104e2) (w 0x3c3c6835b001a 0x1c22f89990b62 0x4e00080050016 0x2dc419587870a55)) (q (w 0x4c39487830f16 0x117c4cc85b1001e 0x3405580070f1a 0x2a4008800b04e2) (w 0x4001835b000a 0x436a803d000f 0xba40da801a8017 0x37c03280a709a6)))) (q (q (q (w 0x2a441f883b0a7a 0x400580070006 0x1c02c800504e2 0x1c013883a8007) (w 0x40c001877c800f 0xec0f44003800e 0xc00087350012 0x15ac25a84231a56)) (q (w 0x405480031026 0x20446218d76800f 0xc407880d000e 0x35da003c0030eee) (w 0x203415780070142 0x203408180010006 0x78402740078006 0x1df441e806d02ea))) (q (q (w 0x2a441f883b0062 0x28c04080e70006 0x2dda004c001000e 0x4bc57b886303c2) (w 0x2a400e806d04f2 0x20407385d90096 0x168c00080070146 0xe4c02240098012)) (q (w 0x1c0018009149a 0x20ec07f88468013 0x240008007000a 0x3fc0368a288017) (w 0x40038009000a 0xa1c429400b8016 0x24003804b0016 0x44427481fc8017))))) (q (q (q (w 0x2934564860f10a6 0x44162807b018a 0x28c04080050152 0x2c0048001000e) (w 0x5d40f08b748013 0x1df4544883d01f2 0x26c00180a90062 0x12c0e0807f0192)) (q (w 0x28c0408009087a 0x168c003800101ae 0x4025809b0246 0x2e004843d000e) (w 0x198c320831300c1 0x7f40d089710412 0x6d4005860f0a82 0x34c02581c10052))) (q (q (w 0xb1403d81d501ae 0x20400280a90022 0x10f400080070146 0x12c3db400b8012) (w 0x36004843d000e 0xc00685a31291 0x4025809b0246 0x2c004843d000e)) (q (w 0x1e2c02a87248013 0x13a44b88111005a 0x183c2a081fd0342 0x1ec00580091592) (w 0x20416280d303aa 0x12c05180c501ae 0x2a40028003000e 0x10022)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h44 h56 h58 h59 h64 h79 h92 h100 h106 h114 h120 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2614025 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4059,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z988,(R u37 Z1972 37),Z3294⟩,⟨Z291,Z1222,Z2333,Z3602⟩,⟨(R Z559 u79 79),Z1527,Z2486,Z3884⟩,⟨Z791,Z1659,(R Z2855 u120 120),(R Z3972 u79 79)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4083,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1060 85),(R u56 Z2025 56),Z3327⟩,⟨(R u65 Z441 65),Z1319,(R Z2377 u106 106),Z3660⟩,⟨Z600,Z1547,(R Z2619 u59 59),Z3913⟩,⟨Z823,(R u36 Z1774 36),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3992⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4118 u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1107 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3437⟩,⟨Z476,Z1381,Z2409,Z3758⟩,⟨Z663,Z1570,(R u56 (R u36 Z2666 36) 56),Z3933⟩,⟨Z921,(R (R u36 Z1843 36) u44 44),Z3158,Z4017⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4149,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1180,Z2256,Z3512⟩,⟨Z520,(R u85 Z1484 85),(R (R Z2460 u44 44) u64 64),Z3825⟩,⟨Z743,(R (R Z1629 u28 28) u64 64),(R u114 Z2797 114),Z3952⟩,⟨Z954,(R u101 Z1932 101),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4065,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1013 u28 28),(R u101 Z1987 101),(R u124 Z3302 124)⟩,⟨(R (R Z352 u69 69) u79 79),(R Z1232 u120 120),Z2343,Z3616⟩,⟨Z566,Z1533,(R u114 Z2580 114),Z3896⟩,⟨Z795,(R u101 (R u65 Z1698 65) 101),(R (R u56 Z2880 56) u64 64),(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4089,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1066 85),(R u56 Z2031 56),Z3335⟩,⟨(R u65 Z450 65),(R (R Z1338 u92 92) u122 122),Z2386,Z3670⟩,⟨(R Z612 u92 92),Z1552,Z2630,(R Z3919 u79 79)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1808,(R u124 Z3095 124),Z3998⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4124,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1129,Z2198,Z3452⟩,⟨Z491,(R (R Z1391 u92 92) u123 123),Z2416,Z3762⟩,⟨Z671,Z1580,(R u124 (R u114 Z2688 114) 124),Z3939⟩,⟨(R u114 Z925 114),(R u101 Z1890 101),Z3193,Z4021⟩⟩,⟨⟨⟨Z172,Z4159,Z172,Z172⟩,Z1193,(R u37 Z2278 37),Z3521⟩,⟨Z528,Z1500,Z2468,Z3829⟩,⟨Z778,Z1634,Z2806,Z3959⟩,⟨Z962,(R u101 Z1936 101),Z3241,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4070,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1025,(R u101 Z1998 101),(R Z3314 u120 120)⟩,⟨Z402,(R u121 Z1271 121),Z2354,Z3620⟩,⟨(R (R Z588 u28 28) u44 44),Z1539,(R (R u114 Z2592 114) u122 122),Z3900⟩,⟨Z815,(R u36 Z1723 36),(R (R u56 Z2884 56) u64 64),Z3983⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4094,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1077 21),(R u121 Z2102 121),Z3352⟩,⟨Z463,Z1358,Z2390,Z3716⟩,⟨(R Z617 u92 92),Z1558,(R Z2642 u123 123),Z3923⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1813 u100 100),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),Z4004⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4131,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1158 85),Z2205,Z3488⟩,⟨(R Z507 u106 106),(R u21 Z1449 21),(R Z2430 u79 79),Z3786⟩,⟨Z694,Z1588,(R u101 (R u85 Z2742 85) 101),Z3943⟩,⟨(R u114 Z929 114),(R u101 Z1895 101),(R Z3206 u122 122),Z4027⟩⟩,⟨⟨Z181,(R u56 Z1200 56),(R u101 Z2313 101),Z3564⟩,⟨Z538,Z1512,Z2474,Z3854⟩,⟨Z782,Z1648,(R u56 Z2814 56),(R Z3963 u79 79)⟩,⟨Z971,(R u101 Z1940 101),Z3252,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4077,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1040 u92 92),(R u36 Z2016 36),Z3321⟩,⟨(R u1 Z408 1),Z1282,Z2369,Z3653⟩,⟨Z592,Z1543,(R (R Z2615 u49 49) u59 59),(R Z3907 u106 106)⟩,⟨Z819,Z1765,(R u121 Z2941 121),Z3987⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4102,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1085 21),Z2135,Z3432⟩,⟨Z472,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2398,Z3724⟩,⟨(R Z640 u5 5),Z1563,Z2647,Z3927⟩,⟨Z897,(R u36 Z1834 36),(R u121 Z3138 121),Z4013⟩⟩,⟨⟨⟨Z155,Z4136,Z155,Z155⟩,(R u85 Z1168 85),(R Z2220 u123 123),Z3505⟩,⟨Z516,(R u85 Z1475 85),(R (R Z2456 u44 44) u64 64),Z3792⟩,⟨Z719,(R Z1603 u79 79),(R u56 Z2767 56),Z3947⟩,⟨Z943,(R u37 Z1907 37),Z3211,Z4033⟩⟩,⟨⟨(R Z270 u5 5),Z1214,Z2325,Z3577⟩,⟨Z547,Z1519,Z2482,Z3875⟩,⟨Z786,(R Z1655 u92 92),Z2850,(R Z3967 u79 79)⟩,⟨Z981,(R u37 Z1960 37),(R Z3262 u123 123),(R Z4054 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4060,(R u65 Z19 65),(R u65 Z19 65)⟩,Z989,Z1983,(R u124 Z3296 124)⟩,⟨(R Z298 u69 69),Z1225,Z2340,Z3603⟩,⟨(R Z560 u79 79),Z1529,Z2487,Z3885⟩,⟨Z792,(R u37 (R u1 Z1666 1) 37),(R Z2856 u120 120),(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4084,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1061 85),(R u56 (R u36 Z2028 36) 56),Z3328⟩,⟨(R u65 Z443 65),Z1322,Z2382,Z3665⟩,⟨Z602,Z1549,(R (R Z2620 u49 49) u59 59),Z3916⟩,⟨(R Z826 u79 79),(R u36 Z1775 36),(R u58 (R u57 Z2952 57) 58),(R Z3995 u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4119 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1108 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3439⟩,⟨Z478,Z1384,Z2411,Z3759⟩,⟨(R (R Z665 u69 69) u79 79),Z1571,(R u124 (R u114 Z2675 114) 124),Z3934⟩,⟨(R u114 Z922 114),(R (R u36 Z1844 36) u44 44),(R (R Z3182 u61 61) u64 64),Z4018⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4152,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1182,(R u124 Z2259 124),Z3514⟩,⟨Z521,(R u85 Z1488 85),(R (R Z2461 u44 44) u64 64),Z3826⟩,⟨Z747,(R Z1630 u64 64),(R u114 Z2798 114),Z3954⟩,⟨Z956,(R u101 Z1933 101),(R (R Z3236 u59 59) u64 64),(R Z4039 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4066,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1014 u28 28),(R u101 Z1995 101),(R u124 Z3303 124)⟩,⟨Z359,(R Z1233 u120 120),Z2344,Z3617⟩,⟨Z567,Z1536,(R (R u114 Z2588 114) u122 122),(R Z3897 u79 79)⟩,⟨Z796,(R u101 (R u65 Z1703 65) 101),(R (R u56 Z2881 56) u64 64),(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4090,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1068 85),Z2046,Z3337⟩,⟨Z459,(R Z1339 u122 122),Z2387,Z3680⟩,⟨(R Z614 u92 92),Z1553,Z2636,Z3920⟩,⟨(R u21 (R u1 Z842 1) 21),Z1809,(R u124 (R (R Z3099 u122 122) u123 123) 124),Z3999⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4126,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1131 21),Z2200,Z3458⟩,⟨Z497,(R (R Z1392 u92 92) u123 123),Z2420,Z3763⟩,⟨Z683,Z1583,(R u37 (R u21 Z2710 21) 37),(R Z3940 u79 79)⟩,⟨Z926,(R u101 Z1891 101),Z3198,(R Z4023 u106 106)⟩⟩,⟨⟨⟨Z173,Z4160,Z173,Z173⟩,(R u56 Z1195 56),(R u101 Z2304 101),Z3522⟩,⟨Z529,Z1501,Z2469,Z3830⟩,⟨Z779,Z1636,(R u56 Z2811 56),Z3960⟩,⟨Z967,(R u101 Z1937 101),Z3246,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4072,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1036 u92 92),(R u101 Z2000 101),Z3317⟩,⟨Z403,(R u121 Z1274 121),Z2358,Z3645⟩,⟨(R (R Z589 u28 28) u44 44),Z1540,(R (R u114 Z2593 114) u122 122),Z3902⟩,⟨Z816,(R u36 Z1727 36),(R (R u56 Z2885 56) u64 64),Z3984⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4099,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1078 21),(R u121 Z2106 121),Z3378⟩,⟨Z466,(R (R Z1362 u25 25) u28 28),Z2391,Z3719⟩,⟨Z619,Z1559,(R Z2644 u123 123),Z3924⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1814 u100 100),(R u124 (R (R Z3104 u92 92) u122 122) 124),Z4006⟩⟩,⟨⟨⟨Z141,Z4132,Z141,Z141⟩,(R u85 Z1159 85),Z2211,Z3491⟩,⟨Z512,(R u21 Z1455 21),(R Z2432 u79 79),Z3787⟩,⟨Z697,Z1592,(R u101 (R u85 Z2745 85) 101),Z3944⟩,⟨Z930,(R u101 Z1896 101),(R Z3207 u122 122),Z4028⟩⟩,⟨⟨Z184,(R u56 Z1201 56),(R u101 Z2317 101),Z3570⟩,⟨Z541,Z1513,Z2477,Z3861⟩,⟨Z783,Z1652,(R u56 Z2815 56),(R Z3964 u79 79)⟩,⟨Z972,(R u101 Z1941 101),(R Z3258 u123 123),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4078,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1041 u92 92),(R u56 (R u36 Z2017 36) 56),Z3322⟩,⟨(R u1 Z417 1),Z1288,Z2370,Z3654⟩,⟨Z595,Z1544,(R (R Z2616 u49 49) u59 59),Z3908⟩,⟨Z820,(R u36 Z1770 36),(R u121 Z2942 121),Z3988⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4114 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1103 85),(R (R Z2139 u41 41) u44 44),Z3433⟩,⟨Z473,(R (R Z1366 u28 28) u59 59),Z2399,Z3746⟩,⟨(R Z644 u5 5),Z1565,(R u56 (R u36 Z2653 36) 56),(R Z3929 u106 106)⟩,⟨(R Z906 u50 50),(R (R u36 Z1839 36) u44 44),(R u121 Z3143 121),Z4014⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4139,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1169 85),(R Z2221 u123 123),Z3506⟩,⟨Z517,(R u85 Z1478 85),(R Z2457 u44 44),Z3816⟩,⟨Z720,Z1606,(R u56 Z2768 56),Z3948⟩,⟨Z944,(R u37 Z1908 37),Z3231,Z4034⟩⟩,⟨⟨Z284,Z1216,Z2329,Z3578⟩,⟨Z548,Z1520,Z2483,Z3880⟩,⟨Z787,Z1656,Z2851,(R Z3968 u79 79)⟩,⟨Z982,(R u37 Z1961 37),(R Z3263 u123 123),Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4063,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1010 u28 28),(R u101 Z1985 101),(R u124 Z3297 124)⟩,⟨Z333,(R Z1230 u120 120),Z2341,Z3613⟩,⟨(R Z564 u79 79),Z1530,(R u121 (R u114 Z2516 114) 121),Z3886⟩,⟨Z793,(R u37 (R u1 Z1672 1) 37),(R u56 Z2866 56),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4085,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1062 85),(R u36 Z2029 36),Z3331⟩,⟨(R u65 Z447 65),(R (R Z1336 u92 92) u122 122),Z2383,Z3666⟩,⟨Z604,Z1550,Z2626,Z3917⟩,⟨(R Z827 u79 79),Z1785,(R u58 (R u57 Z2953 57) 58),(R Z3996 u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4122 u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1109 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3445⟩,⟨Z484,(R (R Z1389 u92 92) u123 123),Z2413,Z3760⟩,⟨(R (R Z666 u69 69) u79 79),Z1572,(R u114 Z2677 114),Z3935⟩,⟨Z923,(R u37 (R Z1888 u5 5) 37),Z3186,Z4019⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4153,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u56 Z1189 56),(R u124 Z2268 124),Z3515⟩,⟨Z522,(R u85 Z1490 85),Z2462,Z3827⟩,⟨Z749,(R (R Z1631 u28 28) u64 64),Z2799,Z3955⟩,⟨Z957,(R u101 Z1934 101),(R (R Z3237 u59 59) u61 61),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4068 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1015 u28 28),(R u101 Z1996 101),Z3306⟩,⟨Z400,(R u121 Z1265 121),Z2345,Z3618⟩,⟨(R Z586 u28 28),Z1537,(R (R u114 Z2589 114) u122 122),Z3898⟩,⟨Z797,(R u101 (R u65 Z1704 65) 101),(R u56 Z2882 56),Z3981⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4092,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1069 85),Z2052,Z3339⟩,⟨Z460,(R (R Z1340 u92 92) u122 122),Z2388,Z3708⟩,⟨(R Z615 u92 92),Z1554,Z2639,Z3921⟩,⟨(R u85 (R u65 Z862 65) 85),Z1810,(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),Z4000⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4127,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1156 85),Z2201,Z3465⟩,⟨Z499,(R Z1393 u123 123),Z2425,Z3764⟩,⟨Z687,Z1584,(R u37 (R u21 Z2716 21) 37),Z3941⟩,⟨(R u114 Z927 114),(R u101 Z1892 101),Z3199,Z4024⟩⟩,⟨⟨⟨Z175,Z4161,Z175,Z175⟩,(R u56 Z1197 56),(R u101 Z2307 101),Z3524⟩,⟨Z531,Z1503,Z2471,Z3831⟩,⟨Z780,Z1642,(R u56 Z2812 56),(R Z3961 u79 79)⟩,⟨Z969,(R u101 Z1938 101),Z3247,Z4045⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4073,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1037 u92 92),Z2009,Z3318⟩,⟨Z404,(R u121 Z1277 121),Z2359,Z3651⟩,⟨(R (R Z590 u28 28) u44 44),Z1541,Z2594,Z3903⟩,⟨Z817,(R u114 Z1757 114),(R u121 Z2939 121),Z3985⟩⟩,⟨⟨⟨Z88,Z4100,Z88,Z88⟩,(R u21 Z1080 21),(R u121 Z2109 121),Z3417⟩,⟨Z470,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2392,Z3721⟩,⟨Z621,Z1560,(R Z2645 u123 123),Z3925⟩,⟨Z883,(R Z1815 u100 100),(R u121 Z3132 121),Z4007⟩⟩,⟨⟨⟨Z149,Z4134,Z149,Z149⟩,(R u85 Z1166 85),(R Z2217 u123 123),Z3500⟩,⟨Z513,(R u21 Z1461 21),Z2435,Z3789⟩,⟨Z708,Z1597,(R u101 (R u85 Z2746 85) 101),Z3945⟩,⟨Z936,(R u101 Z1898 101),(R Z3209 u122 122),Z4029⟩⟩,⟨⟨(R Z189 u100 100),(R u56 Z1202 56),(R u101 Z2320 101),Z3572⟩,⟨Z542,Z1514,Z2478,Z3868⟩,⟨Z784,(R Z1653 u92 92),Z2832,(R Z3965 u79 79)⟩,⟨Z979,Z1958,(R Z3259 u123 123),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4081 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1044 21),(R u56 Z2019 56),Z3323⟩,⟨(R u65 Z434 65),Z1305,Z2371,Z3656⟩,⟨Z596,Z1545,(R Z2617 u49 49),Z3909⟩,⟨Z821,(R u36 Z1771 36),(R u121 Z2943 121),Z3990⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4115 u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1104 85),Z2170,Z3434⟩,⟨Z474,(R (R Z1367 u25 25) u59 59),Z2401,Z3747⟩,⟨Z651,Z1566,(R u56 Z2654 56),Z3930⟩,⟨(R Z908 u50 50),(R (R u36 Z1840 36) u44 44),(R u121 Z3144 121),Z4015⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4140,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1170 85),(R Z2222 u123 123),Z3508⟩,⟨Z518,(R u85 Z1481 85),(R (R Z2458 u44 44) u64 64),Z3817⟩,⟨Z721,Z1620,(R Z2778 u50 50),(R Z3950 u106 106)⟩,⟨Z945,(R u37 Z1911 37),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4035⟩⟩,⟨⟨Z287,Z1219,Z2330,Z3579⟩,⟨Z554,Z1525,Z2484,Z3881⟩,⟨Z789,(R Z1657 u92 92),Z2852,(R (R Z3970 u79 79) u106 106)⟩,⟨Z983,(R u37 Z1969 37),(R u124 Z3291 124),Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4064,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1011 u28 28),(R u101 Z1986 101),Z3300⟩,⟨Z336,(R Z1231 u120 120),Z2342,Z3614⟩,⟨Z565,Z1532,(R u114 Z2568 114),Z3895⟩,⟨Z794,(R u101 (R u65 Z1692 65) 101),(R u56 Z2875 56),(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4086,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1065 85),(R u56 (R u36 Z2030 36) 56),Z3333⟩,⟨(R u65 Z449 65),(R (R Z1337 u92 92) u122 122),Z2385,Z3668⟩,⟨Z606,Z1551,Z2627,Z3918⟩,⟨Z830,Z1791,(R u58 (R u57 Z2956 57) 58),Z3997⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4123 u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1111 85),(R (R Z2195 u44 44) u59 59),Z3447⟩,⟨Z488,(R (R Z1390 u92 92) u123 123),Z2414,Z3761⟩,⟨(R (R Z670 u69 69) u79 79),Z1573,(R u124 Z2682 124),Z3938⟩,⟨(R u114 Z924 114),(R u101 Z1889 101),Z3188,Z4020⟩⟩,⟨⟨⟨Z162,Z4158,Z162,Z162⟩,(R u56 Z1191 56),(R (R Z2271 u100 100) u106 106),Z3519⟩,⟨Z524,Z1496,Z2466,Z3828⟩,⟨Z777,(R (R Z1632 u28 28) u64 64),(R Z2803 u120 120),Z3956⟩,⟨Z959,(R u101 Z1935 101),Z3239,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4069,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1016,(R u101 Z1997 101),(R u124 Z3309 124)⟩,⟨Z401,(R u121 Z1268 121),Z2353,Z3619⟩,⟨(R Z587 u44 44),Z1538,(R (R u114 Z2591 114) u122 122),Z3899⟩,⟨Z814,Z1712,(R (R u56 Z2883 56) u64 64),Z3982⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4093,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 (R Z1075 u69 69) 85),(R (R Z2058 u100 100) u120 120),Z3341⟩,⟨Z462,Z1341,Z2389,Z3712⟩,⟨(R Z616 u92 92),Z1557,(R Z2641 u123 123),Z3922⟩,⟨(R u85 (R u65 Z868 65) 85),Z1811,(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),Z4003⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4128,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1157 85),Z2203,Z3467⟩,⟨Z502,Z1447,Z2429,Z3784⟩,⟨Z692,Z1586,(R u101 (R u85 Z2736 85) 101),Z3942⟩,⟨(R u114 Z928 114),(R u101 Z1894 101),(R Z3205 u122 122),Z4025⟩⟩,⟨⟨⟨Z178,Z4167,Z178,Z178⟩,Z1199,(R u101 Z2311 101),Z3525⟩,⟨Z532,Z1511,Z2473,Z3832⟩,⟨Z781,Z1647,(R u56 Z2813 56),(R Z3962 u79 79)⟩,⟨Z970,(R u101 Z1939 101),Z3251,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4074,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1039 u92 92),Z2011,Z3319⟩,⟨Z405,(R u121 Z1280 121),Z2365,Z3652⟩,⟨(R (R Z591 u28 28) u44 44),Z1542,Z2613,Z3905⟩,⟨Z818,(R (R Z1760 u100 100) u106 106),(R u121 Z2940 121),Z3986⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4101,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1081 21),(R Z2112 u106 106),Z3427⟩,⟨Z471,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2394,Z3722⟩,⟨Z622,Z1562,(R Z2646 u123 123),Z3926⟩,⟨Z894,(R u36 Z1831 36),(R u121 Z3137 121),Z4008⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4135,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1167 85),(R Z2219 u123 123),Z3501⟩,⟨Z515,(R (R Z1470 u25 25) u61 61),Z2437,Z3791⟩,⟨Z718,(R Z1600 u79 79),Z2753,Z3946⟩,⟨Z941,(R u101 (R Z1904 u69 69) 101),(R Z3210 u122 122),Z4032⟩⟩,⟨⟨(R Z191 u100 100),Z1213,(R u101 Z2322 101),Z3575⟩,⟨Z546,Z1516,Z2480,Z3874⟩,⟨Z785,(R Z1654 u92 92),Z2849,(R Z3966 u79 79)⟩,⟨Z980,(R u37 Z1959 37),(R Z3260 u123 123),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4082 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u56 (R u36 Z2023 36) 56),Z3325⟩,⟨(R u65 Z440 65),(R (R Z1309 u25 25) u28 28),Z2375,Z3658⟩,⟨Z598,Z1546,(R (R Z2618 u49 49) u59 59),Z3911⟩,⟨Z822,(R u36 Z1773 36),(R u121 Z2944 121),Z3991⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4117 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1106 85),Z2188,Z3436⟩,⟨Z475,Z1378,Z2402,Z3756⟩,⟨Z654,Z1569,(R u36 Z2657 36),Z3931⟩,⟨Z920,(R (R u36 Z1842 36) u44 44),Z3155,Z4016⟩⟩,⟨⟨⟨Z158,Z4148,Z158,Z158⟩,(R u85 Z1171 85),(R u124 Z2255 124),Z3510⟩,⟨Z519,(R u85 Z1482 85),(R Z2459 u64 64),Z3823⟩,⟨Z723,(R (R Z1628 u28 28) u64 64),(R u114 Z2796 114),Z3951⟩,⟨Z946,(R u37 Z1913 37),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4036⟩⟩,⟨⟨Z288,Z1220,Z2332,Z3591⟩,⟨Z558,Z1526,Z2485,Z3883⟩,⟨Z790,(R Z1658 u92 92),(R Z2853 u120 120),(R Z3971 u79 79)⟩,⟨Z985,(R u37 Z1971 37),Z3293,Z4058⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
