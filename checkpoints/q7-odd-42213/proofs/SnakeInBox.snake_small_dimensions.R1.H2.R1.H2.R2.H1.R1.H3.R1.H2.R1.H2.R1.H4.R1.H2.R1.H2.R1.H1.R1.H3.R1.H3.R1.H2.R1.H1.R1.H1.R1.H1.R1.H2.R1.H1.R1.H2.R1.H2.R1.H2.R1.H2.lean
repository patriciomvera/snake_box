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
private def s2544196 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 139650191573046) (lf 286725) (lf 286725)) (lf 96218610196615) (lf 5302181903) (lf 140204578824383)) (node (lf 756688309476966532) (lf 16040452239) (lf 123709622509721) (lf 3195179)) (node (lf 47830836387863) (lf 35738221977629) (lf 141302345490653) (lf 3539313)) (node (lf 1318945) (lf 141300197728417) (lf 7449927727) (lf 12885426206))) (node (node (node (lf 4630585349) (lf 1925187) (lf 4630585349) (lf 4630585349)) (lf 10920940892388331929608) (lf 663629) (lf 3162371)) (node (lf 6493974569610265067656) (lf 106114751733905) (lf 68725987057741) (lf 3375425)) (node (lf 963853893275631750) (lf 139101174472885) (lf 15906414757) (lf 10939924496)) (node (lf 53328528744465) (lf 13758931077) (lf 1657385142991847472) (lf 12886237248))) (node (node (node (lf 2617319431) (lf 139653010145376) (lf 2617319431) (lf 2617319431)) (lf 1532077) (lf 14564352197) (lf 3244301)) (node (lf 1220629) (lf 103366241173668) (lf 14832738461) (lf 3260747)) (node (lf 720660063086346376) (lf 69823350956087) (lf 1071984270166999206) (lf 100065759117336)) (node (lf 303139) (lf 7046995977) (lf 17114833147) (lf 98967321215016))) (node (node (lf 2751537159) (lf 15906218149) (lf 119311441748167) (lf 3326235)) (node (lf 99516339658901) (lf 104465886920854) (lf 123710025195735) (lf 3490145)) (node (lf 85835946946058649289785356) (lf 864796144299327662) (lf 1958123) (lf 100066027552796)) (node (lf 99517413499013) (lf 1053962173398220994) (lf 1153060609606779068) (lf 117659824472116)))) (node (node (node (node (lf 1106053) (lf 123158187999296) (lf 1106053) (lf 1106053)) (lf 127004935774343) (lf 16040730831) (lf 1153061708313116862)) (node (lf 95118293082253) (lf 4362477615) (lf 1777817) (lf 3457327)) (node (lf 47832446984211) (lf 68723839311901) (lf 123709890961617) (lf 3391869)) (node (lf 18144022437905) (lf 1153027620231053472) (lf 69826438291503) (lf 15033171998))) (node (node (node (lf 4630814725) (lf 17046683715) (lf 4630814725) (lf 4630814725)) (lf 128104984289445) (lf 663569) (lf 3252619)) (node (lf 7674638256168252850312) (lf 12282405043) (lf 15101305051) (lf 3506497)) (node (lf 13745439023113) (lf 103915996946589) (lf 129757540286628) (lf 117657408552976)) (node (lf 106113677893785) (lf 6912925767) (lf 2056371) (lf 14362001443))) (node (node (node (lf 10134560903) (lf 139653412798566) (lf 10134560903) (lf 10134560903)) (lf 1925295) (lf 120960776290500) (lf 3490065)) (node (lf 29139004497941) (lf 103366241058964) (lf 1826911) (lf 3359055)) (node (lf 972865490711134344) (lf 69823216705591) (lf 1908841) (lf 117657945423896)) (node (lf 1466531) (lf 1477237857751449608) (lf 17114816699) (lf 13087604776))) (node (node (lf 1677860873) (lf 4228259887) (lf 119311441649815) (lf 3522847)) (node (lf 12147957909) (lf 12819341499) (lf 140202833862863) (lf 3424615)) (node (lf 88521223348365) (lf 35738356162593) (lf 8389501005) (lf 117658213859356)) (node (lf 6641602578041397330052) (lf 6241755205) (lf 69826438225983) (lf 15772057652)))) (node (node (node (node (lf 1204359) (lf 138551351017536) (lf 1204359) (lf 1204359)) (lf 6715398561535624495238) (lf 16040845519) (lf 17249067233)) (node (lf 918828892453707908) (lf 4362477609) (lf 16846135515) (lf 3506485)) (node (lf 100615582834835) (lf 106115557187765) (lf 8302034753247350751392) (lf 3441023)) (node (lf 53328528793617) (lf 581699) (lf 131407143362735) (lf 17046683678))) (node (node (node (lf 13221568645) (lf 14362173526) (lf 13221568645) (lf 13221568645)) (lf 1044928033423917192) (lf 123159329751244) (lf 3350935)) (node (lf 1812127763) (lf 12282388627) (lf 14832853149) (lf 3227973)) (node (lf 1261025489527685140) (lf 7084401006900703232156) (lf 1612349146718330950) (lf 138548129792016)) (node (lf 123708011454621) (lf 127008023109831) (lf 137454121795762) (lf 15435874339))) (node (node (node (lf 11208351879) (lf 17047576702) (lf 11208351879) (lf 11208351879)) (lf 3288703013) (lf 120960776175764) (lf 3211543)) (node (lf 10182728842672787832836) (lf 170428463505446) (lf 69825498701911) (lf 3490135)) (node (lf 10404369013426366930962) (lf 69823216607263) (lf 860201) (lf 15771828248)) (node (lf 29139809902597) (lf 1679555) (lf 1711436585126035516) (lf 11275165736))) (node (node (lf 84122371432583) (lf 91277957943850287122137102) (lf 999917878962176150) (lf 3227943)) (node (lf 12147925125) (lf 16845889723) (lf 1144037465621479630) (lf 3309933)) (node (lf 8117288054694580748428) (lf 11806208975238779502624) (lf 16980484301) (lf 15771861020)) (node (lf 56628540153895) (lf 14832771277) (lf 1720444884026638398) (lf 12214362166)))) (node (node (node (node (lf 1597587) (lf 15033172035) (lf 1597587) (lf 1597587)) (lf 1384489) (lf 6510223439) (lf 17249050817)) (node (lf 113261375774854) (lf 106114751783057) (lf 9224371956933029675162) (lf 3473719)) (node (lf 118209782161559) (lf 139100906021045) (lf 1892579) (lf 83572547584016)) (node (lf 35736342732817) (lf 1859779) (lf 7449747505) (lf 12080930868))) (node (node (node (lf 13221666949) (lf 126458870415456) (lf 13221666949) (lf 13221666949)) (lf 368675) (lf 1794259) (lf 3514795)) (node (lf 12013723795) (lf 33538661720085) (lf 139103322218701) (lf 3490121)) (node (lf 119307280507029) (lf 35738356244535) (lf 128108608413863) (lf 10200834072)) (node (lf 1008894837687255184) (lf 1035941177349128326) (lf 2097384) (lf 16912449571))) (node (node (lf 13356032135) (lf 12685025453) (lf 188022797295638) (lf 3473689)) (node (lf 10268876947) (lf 105015642841255) (lf 69825364451415) (lf 3375457)) (node (lf 119859250954395) (lf 140200686117047) (lf 1908905) (lf 10469269532)) (node (lf 11611218085) (lf 1794255) (lf 141304224653501) (lf 100067638165556))) (node (node (lf 92919001325701) (lf 12819226791) (lf 15101272279) (lf 3424553)) (node (lf 30238247673875) (lf 35738222026805) (lf 1585320401457348640) (lf 3441009)) (node (lf 8117414157133615890572) (lf 141300197744817) (lf 1135037413930401964) (lf 1335326)) (node (lf 88858040197222780681601030) (lf 13758931085) (lf 141304358985919) (lf 126456051843126))))) (node (node (node (node (node (lf 155655) (lf 12885450816) (lf 155655) (lf 155655)) (lf 127005338443943) (lf 100949364644900102929432590) (lf 1153061709118554334)) (node (lf 9887652997286160605188) (lf 8781505959783715618958) (lf 14564384921) (lf 3244331)) (node (lf 30238247673863) (lf 68723839311925) (lf 123710025179345) (lf 3252619)) (node (lf 18144022470681) (lf 1153027620231151792) (lf 8523735119) (lf 548894))) (node (node (node (lf 2483134469) (lf 1925315) (lf 2483134469) (lf 2483134469)) (lf 10920940892388331913224) (lf 6510223437) (lf 3187075)) (node (lf 7674566190327676371080) (lf 864788446912544936) (lf 53332555702301) (lf 3408193)) (node (lf 963870385950048390) (lf 106115557073053) (lf 129757943185604) (lf 92368640737296)) (node (lf 53330676293657) (lf 1613957) (lf 1657384043480219696) (lf 1597475))) (node (node (node (lf 4764803079) (lf 15435915366) (lf 4764803079) (lf 4764803079)) (lf 1925293) (lf 14161584277) (lf 3260685)) (node (lf 15944596496403) (lf 103366241173652) (lf 16980353181) (lf 3293515)) (node (lf 7969714099905612644488) (lf 69823350956079) (lf 1044962122311188646) (lf 105563317338136)) (node (lf 319523) (lf 1477237857751449668) (lf 16980599003) (lf 100066832859176))) (node (node (lf 1677795333) (lf 15906349229) (lf 119311441748119) (lf 3391773)) (node (lf 10537345173) (lf 855784546461073558) (lf 140202833862875) (lf 3514795)) (node (lf 85837127663781805736280084) (lf 1144019871287689390) (lf 1925347) (lf 105563585773596)) (node (lf 12148121765) (lf 1679437) (lf 1139548160517701820) (lf 123157382692916)))) (node (node (node (node (lf 1204357) (lf 126456722931776) (lf 1204357) (lf 1204357)) (lf 100617059360903) (lf 14966972615) (lf 1148555359906676926)) (node (lf 112710479126669) (lf 3288703017) (lf 15101272217) (lf 3375413)) (node (lf 47832447049751) (lf 33538661785629) (lf 141302345474257) (lf 3416479)) (node (lf 35736342749209) (lf 1153027620096835744) (lf 110621361574202983892762670) (lf 15435874334))) (node (node (node (lf 9463472261) (lf 17047249022) (lf 9463472261) (lf 9463472261)) (lf 792726454291169416) (lf 6510223377) (lf 3260675)) (node (lf 7674638256168252833928) (lf 12550840499) (lf 139103322218715) (lf 3522881)) (node (lf 18143619768329) (lf 139100905971885) (lf 129757942939812) (lf 123154966773776)) (node (lf 123705863938201) (lf 5839052807) (lf 1859795) (lf 14362632278))) (node (node (node (lf 11208302727) (lf 16912449643) (lf 11208302727) (lf 11208302727)) (lf 1532067) (lf 120960776290452) (lf 3178773)) (node (lf 29138736029701) (lf 1499191) (lf 53332690034775) (lf 3359063)) (node (lf 972865490711117960) (lf 34638307647519) (lf 860263) (lf 123155503644696)) (node (lf 1859747) (lf 1477237857751433224) (lf 9372081034554964132026) (lf 117659019165736))) (node (node (lf 2751602697) (lf 3288719375) (lf 118211661586583) (lf 3178789)) (node (lf 99516339626117) (lf 12685107379) (lf 140202699612375) (lf 3457383)) (node (lf 103914654638229) (lf 11806208975238779502624) (lf 8389500973) (lf 123155772080156)) (node (lf 1368103) (lf 7315496973) (lf 210015244632158) (lf 138550545711156)))) (node (node (node (node (lf 1335431) (lf 139650862661696) (lf 1335431) (lf 1335431)) (lf 8486285992611741450374) (lf 16040714383) (lf 17249067201)) (node (lf 9961593097067841052678) (lf 3288670225) (lf 14832853147) (lf 3522869)) (node (lf 118207768879251) (lf 106115557187741) (lf 9445746397716005191840) (lf 3473791)) (node (lf 53330676293663) (lf 1614019) (lf 140203773255855) (lf 11274616867))) (node (node (node (lf 11074117765) (lf 15772336214) (lf 11074117765) (lf 11074117765)) (lf 1044931881915957384) (lf 123159329751184) (lf 3416479)) (node (lf 10134659219) (lf 12550824083) (lf 15101305037) (lf 3375433)) (node (lf 1261021641035644936) (lf 9298023808194401632412) (lf 1612349146718330918) (lf 139647641436176)) (node (lf 106113677861009) (lf 118211393151111) (lf 1024053) (lf 15436374118))) (node (node (node (lf 13355835527) (lf 139654889193596) (lf 13355835527) (lf 13355835527)) (lf 4094042157) (lf 1761367) (lf 3375385)) (node (lf 10182836931262867980292) (lf 170428463505430) (lf 53332690001951) (lf 3539287)) (node (lf 10404369013426501148690) (lf 106115691405495) (lf 1908967) (lf 138548666662936)) (node (lf 10773096719422698307588) (lf 1794253) (lf 141304224768237) (lf 15771959336))) (node (node (lf 92918464454791) (lf 11879702695) (lf 972895731106496662) (lf 3309863)) (node (lf 6641530511650192507012) (lf 12550824091) (lf 1144036915530088654) (lf 3211631)) (node (lf 8117414157133615939732) (lf 1441187619047604256) (lf 16980484269) (lf 138548935098396)) (node (lf 56627600613383) (lf 15906513101) (lf 1720444884026638398) (lf 13087719478)))) (node (node (node (node (lf 873787397950718084) (lf 15033983072) (lf 873787397950718084) (lf 873787397950718084)) (lf 10920688686960707141640) (lf 663631) (lf 141304224555201)) (node (lf 18143082831881) (lf 106114751766697) (lf 1810525) (lf 3506487)) (node (lf 118209782145171) (lf 139100906021021) (lf 15906709701) (lf 85771570872336)) (node (lf 53328528777233) (lf 1613893) (lf 1657385143260479568) (lf 12214255651))) (node (node (node (lf 13221798021) (lf 15033262176) (lf 13221798021) (lf 13221798021)) (lf 10994736881380318609442) (lf 1728659) (lf 3547567)) (node (lf 14161207443) (lf 1387141674136010772) (lf 123709890863261) (lf 3539273)) (node (lf 88520954929289) (lf 69823350956091) (lf 127008828350631) (lf 10939990040)) (node (lf 1008911880453062808) (lf 1035945575395639430) (lf 2097368) (lf 16912769148))) (node (node (lf 1122313) (lf 15906250925) (lf 188022327394326) (lf 3490073)) (node (lf 99516339626131) (lf 104465887019174) (lf 52232909938719) (lf 3408225)) (node (lf 119859250946194) (lf 140200686117039) (lf 893035) (lf 10940022812)) (node (lf 99517145063557) (lf 1925327) (lf 141304224522429) (lf 105565196386356))) (node (node (lf 92919001391241) (lf 11745419407) (lf 1777879) (lf 3457321)) (node (lf 47830433718291) (lf 35738222026781) (lf 12986944728738600452128) (lf 3457393)) (node (lf 86441664369572614550798358) (lf 141300197744801) (lf 1957999) (lf 11274616862)) (node (lf 88859811084653856798556166) (lf 15906611405) (lf 141304358887647) (lf 12214689846))))) (node (node (node (node (node (lf 286739) (lf 13087801408) (lf 286739) (lf 286739)) (lf 100616656707719) (lf 14027448519) (lf 1153061709118554302)) (node (lf 9887797121271134789636) (lf 1450033) (lf 1843417) (lf 3309867)) (node (lf 47830433718279) (lf 35738221912093) (lf 141302345490641) (lf 3449251)) (node (lf 35736342749213) (lf 1153027620231151776) (lf 8523735087) (lf 1597470))) (node (node (node (lf 2483200005) (lf 16912449603) (lf 2483200005) (lf 2483200005)) (lf 97318121824421) (lf 794705) (lf 3195139)) (node (lf 7674638247921714299016) (lf 797232803100295312) (lf 68725987057693) (lf 3440961)) (node (lf 1253401) (lf 139101174472877) (lf 129757943185572) (lf 98965710602256)) (node (lf 53330676293649) (lf 1630279) (lf 2056419) (lf 1335363))) (node (node (node (lf 2617434119) (lf 15772467302) (lf 2617434119) (lf 2617434119)) (lf 1433763) (lf 14832836805) (lf 3293453)) (node (lf 29138736029715) (lf 99517749035156) (lf 139103053652125) (lf 3342667)) (node (lf 972865490711134356) (lf 69823350956063) (lf 1071984270166769830) (lf 10201096216)) (node (lf 1351843) (lf 1477224662940811272) (lf 16980598971) (lf 105564391079976))) (node (node (lf 2751537157) (lf 15906218125) (lf 122610110881991) (lf 3522845)) (node (lf 99516071190661) (lf 4228358203) (lf 123710025162959) (lf 3539297)) (node (lf 85837127663781805736230924) (lf 1581121) (lf 2056427) (lf 10469531676)) (node (lf 11611185285) (lf 5436448837) (lf 1153060608667254972) (lf 126455917625396)))) (node (node (node (node (lf 1335429) (lf 12885778496) (lf 1335429) (lf 1335429)) (lf 127005875364007) (lf 16040714439) (lf 17249067261)) (node (lf 112710479093893) (lf 4362477613) (lf 1794139) (lf 3391797)) (node (lf 47832446984199) (lf 68723570810909) (lf 141302345474209) (lf 3359103)) (node (lf 53328528793625) (lf 1597507) (lf 140203773452495) (lf 1925150))) (node (node (node (lf 10000343173) (lf 123159664394326) (lf 10000343173) (lf 10000343173)) (lf 1044931881915957412) (lf 123709085573265) (lf 3293443)) (node (lf 1543675923) (lf 12148170899) (lf 123709890977949) (lf 3547567)) (node (lf 18143619751945) (lf 139100905971869) (lf 1892455) (lf 126453501706256)) (node (lf 106113677893777) (lf 56630687948871) (lf 1859763) (lf 15033172003))) (node (node (node (lf 13355786375) (lf 16913358972) (lf 13355786375) (lf 13355786375)) (lf 1925307) (lf 118761350267028) (lf 3227925)) (node (lf 29139004465157) (lf 34638307581975) (lf 69825498701915) (lf 3424599)) (node (lf 32437673631771) (lf 69823216672815) (lf 7047274537) (lf 126454038577176)) (node (lf 1351717) (lf 12175328519692063703106) (lf 2072701) (lf 123156577386536))) (node (node (lf 2751668233) (lf 4228243495) (lf 122609976533143) (lf 3227941)) (node (lf 10537312389) (lf 12685107355) (lf 140202699579599) (lf 3506535)) (node (lf 121508719763613) (lf 1441187619047702576) (lf 7315497005) (lf 126454307012636)) (node (lf 30239724216359) (lf 100344827939109294114897932) (lf 210015244632126) (lf 139650057355316)))) (node (node (node (node (lf 1597575) (lf 14362001475) (lf 1597575) (lf 1597575)) (lf 8486322021408760414342) (lf 8781650092566125265038) (lf 141304358772929)) (node (lf 113809185431687) (lf 4362477585) (lf 14967070875) (lf 3359031)) (node (lf 100615582834823) (lf 139101174472891) (lf 9445746397715736690848) (lf 3506559)) (node (lf 35736342732825) (lf 1630403) (lf 1076488969238724782) (lf 11275624488))) (node (node (node (lf 13221601413) (lf 138552827412566) (lf 13221601413) (lf 13221601413)) (lf 1044931881915941000) (lf 123159329734800) (lf 3449251)) (node (lf 14161191059) (lf 6863008549520194945170) (lf 16980386013) (lf 3424585)) (node (lf 1261025489527685128) (lf 9298010295745849426076) (lf 1612345848116068390) (lf 85772107743256)) (node (lf 123705863905425) (lf 127008023044231) (lf 17248887001) (lf 1925155))) (node (node (lf 11208417415) (lf 7315267629) (lf 52232641372183) (lf 3408153)) (node (lf 86321931657363) (lf 170427993604118) (lf 69825498701903) (lf 3277149)) (node (lf 102814874558611) (lf 140200686117051) (lf 15638257833) (lf 139648178307096)) (node (lf 10773132750418740527108) (lf 1925325) (lf 141304224768221) (lf 138549740404776))) (node (node (lf 92919001325703) (lf 12819243183) (lf 999917878962077846) (lf 3375401)) (node (lf 1237015) (lf 9224227824150620029082) (lf 1843297) (lf 3285391)) (node (lf 8117414157133615939724) (lf 1441187618913386528) (lf 15906480301) (lf 139648446742556)) (node (lf 30239724199943) (lf 14832738501) (lf 141304358985967) (lf 117659958689846)))) (node (node (node (node (lf 1409359877) (lf 15435874371) (lf 1409359877) (lf 1409359877)) (lf 10920940892388331929636) (lf 6510223439) (lf 17248821441)) (node (lf 26939175854089) (lf 97318390276241) (lf 68725987057755) (lf 3522871)) (node (lf 118209782145159) (lf 106115557138605) (lf 15906709669) (lf 9663922192)) (node (lf 53330676293661) (lf 1459208065340948484) (lf 1657385143260479536) (lf 12215148598))) (node (node (node (lf 7231862348606289805445) (lf 15772418144) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1433773) (lf 14698602707) (lf 3383707)) (node (lf 12013756563) (lf 103915996995749) (lf 139103322218653) (lf 3195211)) (node (lf 119307280507017) (lf 35738356211759) (lf 131407143297191) (lf 92369177608216)) (node (lf 1008911880453062800) (lf 5436399685) (lf 1900760) (lf 17046683683))) (node (node (lf 22541666164743) (lf 12684992677) (lf 1540282755446259734) (lf 3522841)) (node (lf 10537312403) (lf 104465887019158) (lf 69825364418639) (lf 3440993)) (node (lf 1286173) (lf 140200551866551) (lf 909419) (lf 92369446043676)) (node (lf 12148088997) (lf 1794243) (lf 1153060609606910172) (lf 12080144436))) (node (node (lf 684626317392527492) (lf 16040452263) (lf 14564384921) (lf 3506473)) (node (lf 17044108140551) (lf 68723839311931) (lf 1585320401457250336) (lf 3482023)) (node (lf 86441664369572614550798350) (lf 106115557105825) (lf 8523735143) (lf 12080021534)) (node (lf 88859811120685952352403462) (lf 15906480269) (lf 141304358887615) (lf 15772074038))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 117660629778496) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875314855) (lf 14966989007) (lf 1153061709118423230)) (node (lf 86321394720901) (lf 3288719401) (lf 15101272217) (lf 3326251)) (node (lf 47832447000599) (lf 68723839311917) (lf 141302345490593) (lf 3219847)) (node (lf 53328528793629) (lf 9445602264933595480224) (lf 69826438291535) (lf 14362001438))) (node (node (node (lf 4630683653) (lf 16913031292) (lf 4630683653) (lf 4630683653)) (lf 128104984289447) (lf 6510223377) (lf 3227907)) (node (lf 7674638256168252850316) (lf 864788446912544912) (lf 12839492372788972978204) (lf 3473729)) (node (lf 18143619768341) (lf 139101174472861) (lf 127558517031076) (lf 13087408144)) (node (lf 88521223381137) (lf 5839118407) (lf 2056403) (lf 1597603))) (node (node (node (lf 4765048839) (lf 138553901154406) (lf 4765048839) (lf 4765048839)) (lf 1532079) (lf 14564237461) (lf 3244303)) (node (lf 15944596496389) (lf 846776247694688404) (lf 9298167940976811278492) (lf 3457357)) (node (lf 972861642219094152) (lf 34638576148511) (lf 1071983720075411622) (lf 13087473688)) (node (lf 1368227) (lf 1477237857080344584) (lf 17114816731) (lf 11274838056))) (node (node (lf 22541666230281) (lf 3288719399) (lf 122610110881943) (lf 3490079)) (node (lf 10268876933) (lf 4228341787) (lf 140202833862871) (lf 3359079)) (node (lf 121506840682651) (lf 35738356260913) (lf 1941613) (lf 13087506460)) (node (lf 12148056197) (lf 6241787981) (lf 2089087) (lf 12080472116)))) (node (node (node (node (lf 1597573) (lf 15772155968) (lf 1597573) (lf 1597573)) (lf 127005875298439) (lf 13893165199) (lf 141304359002305)) (node (lf 918828891648401540) (lf 35737416572945) (lf 14967087323) (lf 3473717)) (node (lf 84022336846697872777953286) (lf 68723570745373) (lf 141302345441489) (lf 3383707)) (node (lf 35736342749201) (lf 565315) (lf 140203773452463) (lf 16912449566))) (node (node (node (lf 11074084997) (lf 126458199326806) (lf 11074084997) (lf 11074084997)) (lf 8560081976655523119240) (lf 123709085556881) (lf 3326211)) (node (lf 1812111379) (lf 12550856883) (lf 16980353243) (lf 3178821)) (node (lf 10330320810210796666888) (lf 139100905906333) (lf 61029808136231) (lf 15771762704)) (node (lf 123705863938193) (lf 56630687883271) (lf 1728691) (lf 15033720928))) (node (node (node (lf 10134610055) (lf 17046683755) (lf 10134610055) (lf 10134610055)) (lf 1053944579064430754) (lf 120960373522580) (lf 3277077)) (node (lf 83417800140907063963435012) (lf 1396149973036613654) (lf 53332690001999) (lf 3473751)) (node (lf 50029859676187) (lf 69823216672799) (lf 7047274537) (lf 10201423896)) (node (lf 29140078370853) (lf 1695949) (lf 68726792364093) (lf 126455112319016))) (node (node (lf 79790579942186610048679940) (lf 7449468967) (lf 999917878962176198) (lf 3211559)) (node (lf 12147990677) (lf 16845873339) (lf 1008928926708973774) (lf 3539303)) (node (lf 6936696433977169445004) (lf 1441187619047702560) (lf 13429788191944845393964) (lf 10469859356)) (node (lf 30239321546759) (lf 14027432133) (lf 210015244501054) (lf 105565330604086)))) (node (node (node (node (lf 1335443) (lf 14362894422) (lf 1335443) (lf 1335443)) (lf 8486322024707295297670) (lf 1712209) (lf 17249050849)) (node (lf 113811198713999) (lf 106114751783081) (lf 16846119067) (lf 3424567)) (node (lf 118207768879239) (lf 103916399665309) (lf 9445746396616225063072) (lf 3539327)) (node (lf 53328528777241) (lf 1728707) (lf 1144045712696787118) (lf 12080021539))) (node (node (node (lf 11074183301) (lf 139652339056726) (lf 11074183301) (lf 11074183301)) (lf 385069) (lf 1761491) (lf 3482023)) (node (lf 10403111059) (lf 1482805) (lf 15101304989) (lf 3457353)) (node (lf 1261025489527668744) (lf 1564735) (lf 13208364209916567142438) (lf 10200793112)) (node (lf 123708011454617) (lf 963883583311200390) (lf 17181769944) (lf 1925283))) (node (node (lf 13355901063) (lf 11879686309) (lf 188022797295686) (lf 3424537)) (node (lf 99516071190675) (lf 1396149973036613654) (lf 69825498701855) (lf 3318163)) (node (lf 120409073885339) (lf 106115691372719) (lf 15638257833) (lf 10469228572)) (node (lf 99517413531813) (lf 1695939) (lf 141304224653533) (lf 139649252048936))) (node (node (lf 84122371432581) (lf 16040468655) (lf 999917328870719638) (lf 3408169)) (node (lf 17044108140563) (lf 1548349) (lf 1585320401457348688) (lf 3375473)) (node (lf 8117414155484147122316) (lf 106115691421873) (lf 139104127393965) (lf 286750)) (node (lf 56628540203047) (lf 15906480325) (lf 141304358985951) (lf 123157516910646)))) (node (node (node (node (lf 2483101701) (lf 15436636262) (lf 2483101701) (lf 2483101701)) (lf 10920940888539839889416) (lf 6510223437) (lf 1157564759124213952)) (node (lf 82209907429036952849055752) (lf 106114751766673) (lf 53332555816989) (lf 3350935)) (node (lf 819738705199775878) (lf 106115557138589) (lf 15637979301) (lf 9663963152)) (node (lf 35736342700049) (lf 1679557) (lf 1657385143260282928) (lf 12885426211))) (node (node (node (lf 1006706695) (lf 138553498501216) (lf 1006706695) (lf 1006706695)) (lf 1417379) (lf 14430134419) (lf 3211529)) (node (lf 7748434236364146507923) (lf 103915996881045) (lf 16980353229) (lf 3244363)) (node (lf 119307280490633) (lf 35738356211743) (lf 1071984270166999238) (lf 98966247473176)) (node (lf 1335331) (lf 4765294601) (lf 17181769944) (lf 17046986878))) (node (node (lf 1677795335) (lf 11611185293) (lf 1540282755446259734) (lf 3293467)) (node (lf 12147925139) (lf 100617260679318) (lf 69825364418591) (lf 3473761)) (node (lf 51129505521685) (lf 140200551833775) (lf 1941739) (lf 98966515908636)) (node (lf 11342749829) (lf 1925339) (lf 1153060609606910140) (lf 13087703092))) (node (node (lf 756683911430455428) (lf 16040583343) (lf 15101272279) (lf 3522857)) (node (lf 30238650343447) (lf 35738221977645) (lf 1585320401323032608) (lf 3506545)) (node (lf 86441664369572614550765582) (lf 141300197728433) (lf 7449927759) (lf 12214255646)) (node (lf 100617059377319) (lf 5436465223) (lf 141304358756543) (lf 138550679928886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21560c2833f06dd 0x1b7242bc3a908ad 0x216e32b88598e0a 0xca4164485d89f2) (w 0xb720f0c0eb03c2 0x76c164485f8552 0x17ba431c0eb10c3 0xd6c1274865869e)) (q (w 0x1b2c22e486786aa 0x21a609a86530c7a 0xfe4047486b89a6 0x21b6269845c811f) (w 0x1b2a437c4ed08dd 0x21ce35988718e1e 0x153c1e3887588ba 0x1bac29a48778752))) (q (q (w 0x117431bc6cf0c6e 0x21e61d4854f03e2 0x194c43dc70f0d29 0x4c443fc2d310fb) (w 0x220e26b88649103 0xb42442c70b0e11 0x8ec1a6c34d03da 0x18a4335868303a6)) (q (w 0x1c31086270c46 0x22262d68540910f 0x17b2445c1070261 0x169c301488d8afa) (w 0x5e4176815a911f 0x21c4329489182e2 0x17ba44ac4591127 0x225e36686350e22)))) (q (q (q (w 0x112c01c80dd0035 0x169c22548998892 0x42c169489b8bba 0x227e2e085dc913b) (w 0x1162450c70f0e19 0x42c26f88a3912e 0x21b6080886c914b 0x1fb4453c60d113d)) (q (w 0x185c40448a98fd6 0x187440848ab8c32 0x198a456c8ab107e 0x183c2f046638e16) (w 0x3a422548af8b82 0x22ce38586a29163 0x22d6309860d1021 0x22d442986191025))) (q (q (w 0x22e624387cc916f 0x22ba45dc5c10bc1 0x1c3c36c48bd8642 0x13f4460c70d117f) (w 0x231630685b69187 0x231e37586fd0d9d 0x115c464c8bf0d95 0x233610385429197)) (q (w 0x1aa4467c6e30dc1 0xdc4469c4fd11a3 0x1c5446784fa91ab 0x23662e085de91af) (w 0x1a8246dc3410bdd 0x194408748dd8e1e 0x194643d86a0821f 0x1d7a46fc1d7049d))))) (q (q (q (q (w 0xa6c12748e181d2 0x239634a82d091c7 0x1bda473c0e90f81 0x23ae37388e98e1e) (w 0x1faa476c65106e5 0x3a43f648ef81d2 0x23ce0ee823491e3 0x1b0a47ac6d909f9)) (q (w 0x8ec1e686850dae 0x23e610282de91ef 0x37c47dc2ad0585 0x23fe06f801a91fb) (w 0xb22200c40108ad 0x18c4343490183ae 0x10dc22546878476 0x241619685e09207))) (q (q (w 0x2192483c5c5049d 0x2382484c4fb1182 0x130c22548e181c6 0x12c426083e09217) (w 0x243e15482c2921b 0x13f4488c8d106e5 0x245612b824e9227 0xb0a48bc70b0d19)) (q (w 0xd741274919865a 0x247646e870c9237 0x18342dc491f86e6 0x248e0d587889243) (w 0x24960e281c70461 0xb7a493c70f0dcd 0x170c24c49298b5e 0x1a16342823a9257)))) (q (q (q (w 0x8ca474c8e90e19 0x12f4482492d8412 0x24be48e888c920b 0x24c631e86cb08b1) (w 0x24d627e89338db2 0x6a49bc0e10295 0x44c3c2c7790f0a 0x1e7249cc787022e)) (q (w 0x24ee0e381c905be 0x6a48cc2a91231 0x24d249ec1150222 0x24f4400493589a2) (w 0x19441b7493d9056 0x22664868898927f 0x13ea47fc0f111fd 0xe8c226419b8336))) (q (q (w 0xb3e32882ce921b 0x10c41f783f30a45 0x25062d9875287e7 0x1122472c63d11c9) (w 0xd041684943873e 0xd0449f82d0928b 0x1c264598708928f 0x19de346870b0ced)) (q (w 0x22ce33c87050d49 0x112a4a4c3f70af1 0x1cfa4a5c5b10baa 0x182c3aa494d8b66) (w 0xb4422b833709a2 0x1cda4a7c6950d96 0x10dc44c49518326 0x1640e38395076e)))))) (q (q (q (q (q (w 0x254e1cd83c29133 0x1a6c31c86d108ad 0x25561a084d105a2 0x255e0c080a90e31) (w 0x1c444acc7050d99 0x16f24aec45712b7 0xd141b9495f8a72 0x115a4b1c19312c3)) (q (w 0x1ad24b2c63d0d96 0x25a636e89678e0a 0x25b627e896b8792 0x1a5a4b7c5c10c05) (w 0x25c638886978e0a 0x255a4b9c5ef05a2 0xf2427e805b00d6 0x1cda4abc6b30db2))) (q (q (w 0x25d631e870d1106 0x1cf43a0855112ae 0x13441398203041a 0x1ac38c4977884a) (w 0x255c1e4829f12f3 0x93c4b289578d66 0x1d441d282dd055e 0xe6c291497b89a2)) (q (w 0x1acc4ab83c30af2 0x255e2a884250ea2 0x17bc07a833712f5 0x18f4365870d08ba) (w 0x8642a8821112ae 0x134402c81c7074a 0x9842bc470d884a 0x8d24abc5230a4e)))) (q (q (q (w 0x25ee2bc825b04c2 0x23c189815502ed 0x8940ec80a9049e 0xf1402d897b0a4a) (w 0x60424d84a50e6a 0x1acc36c84fd09ee 0xe6c3a98425038e 0x6c4ba875112ae)) (q (w 0x1d044ab84470746 0x25dc386873d040e 0x1d440e387430c32 0x103c20285b9079e) (w 0x16429d8395076e 0x1d242688539074a 0xb22047c95f08f6 0x149429385d9088e))) (q (q (w 0xcac127415583ba 0x81c4aa874082ef 0x19e2195c1eb074a 0x25d637c870d8e0a) (w 0x159c0e685a3043a 0x5da4bbc5230a4e 0xc6616181778632 0x14ec29c81eb12ed)) (q (w 0x1aca4bbc73d0522 0x25dc1cd83c312ca 0x23c195873d0aa2 0x1d2426883a5084a) (w 0x13f2047c95f08f6 0x17e416e432b919e 0x1a524b2c2b10b62 0x237c16248bf917e))))) (q (q (q (q (w 0x18f434a82d491bf 0x25f61d1895692ef 0x154426988750785 0x259439e80f50e6e) (w 0x253243ac425040e 0x1cf44bd852503ba 0xf0c1e2855100b6 0x255c1cd87530d66)) (q (w 0x17244a7497b8ea2 0x253e3a881d9049e 0x15e413182c91299 0x71c101894f0a4a) (w 0x18f43a8875303d6 0x8724a6c42512f6 0x149431c81cd0cfa 0x8f41e185790d72))) (q (q (w 0x1cf410885510522 0x6c43a8741129a 0x25f41cd84470882 0x71c1d2839512ae) (w 0x14f429c805903d6 0x21d621287510a76 0x1d0a4a6c2a90589 0x1d54306861310ea)) (q (w 0xf3c20585b9011e 0x257c23d8749076e 0x23e29c8059072a 0x93a43ac4d108ad) (w 0x78c160494f8556 0xc6c197824e92f7 0xcbe0ee85248637 0x17ba4bfc27b0131)))) (q (q (q (w 0x135c27e89819182 0x18c43174983868a 0x18c615680be8c5f 0x8d4293825b1291) (w 0x6a4a4c1dd0a4a 0xabc2d8498581b6 0x1c5446784f6930f 0x262e37186d09313)) (q (w 0x36c47d498d8d36 0x263e06d891891f7 0x24624c8c2af049d 0x217c39f499381d6) (w 0x265e0e68526932b 0x16e2232c4650b79 0xd3c4b949998a72 0x109427e497389ae))) (q (q (w 0x2676468836e9337 0x232c27c499f89f2 0x268e21284fe9343 0x16da4d2c8c909f1) (w 0x1b4422d49a788f6 0x26a616b869b0c72 0x1b4431c869b05a9 0x93a4d6c45d1357)) (q (w 0x41c3bf49af8b92 0x18f4365886d08ba 0x1b42a883c90d66 0x26b24d8c3a5084a) (w 0x13444d849ad820e 0x26ce26889ac9363 0x232e21288cb09f9 0xdd2435c10110d5))))))) (q (q (q (q (q (q (w 0x1b8c35c49b5850a 0xf244dcc67d136f 0x154421289bb8442 0x26b43f749bd8522) (w 0x197631d865c937f 0x10ac27e49c1826e 0x18a431380069387 0x9e413983828c4f)) (q (w 0x217642e81368c53 0xb724e2c0f50261 0x26460e3820d1322 0x19e24e3c2a90581) (w 0xbc42d8467990b2 0x71c1278991055e 0x18ec33f4859841a 0x1a7631d869c8cff))) (q (q (w 0x218c4e4c2ad0035 0x80c12749cb8586 0x273e19b85ec939b 0x274621285510791) (w 0x18ec34949d380da 0xb0c0f389c88d27 0x78c4e349d58592 0x27664b484fe93af)) (q (w 0x8ea4edc4250785 0x1b41e346838d06 0x1afe35f83cc93bb 0x93a4efc311049d) (w 0x272c4f0c329062e 0xb0c0ed89c89397 0xbbc46f49c98592 0x1bea46fc5650b52)))) (q (q (q (w 0x278e36f86fb8dfa 0x27424f2c4ff0b46 0xf0a4ecc42513b2 0x1b44de49e792d2) (w 0x1a34385865493d3 0x1aec33f821e8e17 0x1f14036855113a2 0x168c31d870093d7)) (q (w 0xdc161463b8d56 0x27be017808093db 0x74a4f8c25d0585 0x1c31086230cd6) (w 0x27d630c85b893e7 0x27de31e86951289 0x68c4fcc18d0f01 0x27f637e86b693f7))) (q (q (w 0x2f415a49ff8cb2 0x28064ff8136817b 0x68c27e89f70db1 0x280e07a82d493ef) (w 0x28163f789e90f85 0x1c8a503c6a506e5 0x2742504c06d00d2 0x13fa500c06d1402)) (q (w 0x1492505c13710b6 0x3fc16b4a0d8ae6 0x68c0cb8762941f 0x21f643e81349423) (w 0x18840034a1385ae 0xd3c50746218c46 0x26ae4d5845a8c47 0xdc4c24a15820e))))) (q (q (q (q (w 0xaa44f089c70586 0x19ee37e867a930b 0x65c27c4a178cb2 0x2d405989649433) (w 0x271c16180370036 0x15944d749658552 0x71c1068984935f 0x71c4e58210930b)) (q (w 0x286e08382d49397 0x195a435c18d10d5 0x287e3528a1d8e0a 0x3040984a218262) (w 0xb5a512c0f51447 0x269443a4a27867e 0x170430249a589a2 0x28ae080877e9453))) (q (q (w 0x26fe40384d1137d 0x32c516c063026d 0x237646e86ca945f 0x1b2c43a4a3186ea) (w 0x28ce27e86d90c7a 0x1e1a51ac3a510e9 0x112a51bc4d709a2 0x4c427f80c10936)) (q (w 0xf8251cc6530db2 0x12bc51dc2b5049a 0x252c22583f50172 0x28ec2d8494b889a) (w 0x11242ea84bf095e 0x252c059801b0072 0xec423d843708e2 0x14ec02c81c7072a)))) (q (q (q (w 0x252e2648a370bab 0x1f2a51bc43708e1 0x11ec51dc80713d2 0x13444a5820712be) (w 0x252e30c81eb074a 0xe9451ec4251465 0x174c4c34a3f8346 0x28342928441049e)) (q (w 0x18644f581cd132e 0xedc1ed8a3b147e 0x71c1d2839508f6 0x14ec29c805903d6) (w 0x23c4cc894b0c32 0x14e42de820d040e 0x203c4aa8832947f 0x28f43fa4a418ffa))) (q (q (w 0x10944fb4a3d874a 0x11ec4df81a3147a 0xe944a58a3f12be 0x266430c808f03d6) (w 0x40c14689f29297 0x4dc1ba801f01f2 0x195c35482bb0262 0x18cc31a86390d1a)) (q (w 0x13f436d86dd0dc2 0xc040d1842513d2 0x22643ba801f8192 0x26b441b83b108f6) (w 0x20a43de81eb074a 0x285441b463390a2 0x200431984c90baa 0x18343f681eb074a)))))) (q (q (q (q (q (w 0x26642e6894b116e 0x27a43eb45d5811e 0x22dc2ea82070c67 0x23c0f583a51296) (w 0x17564cc860d0b9a 0x71c10181771391 0x22dc42886330d1b 0x18342e681eb074a)) (q (w 0xe540e3805911fe 0xfd425783e08c67 0x11ec21b844d0896 0x26c24a5c395076e) (w 0xaa418c49ad841a 0x26b418cc1c70422 0xe944a583b11476 0x16447f861903d6))) (q (q (w 0x17543198395038e 0x26b610c808f1332 0xe944d689e9101d 0x266430c808f03d6) (w 0x28ec2688a32935b 0x68c4a584250762 0x7ac1d287c50fa6 0xe540e3805911fe)) (q (w 0x16f423d8a409297 0x26b44a582070d1a 0x18642ea88ff0c66 0x71c1d283951332) (w 0x23c29c805903d6 0x113c018801a8bab 0xb1411a85af055a 0x23fc4e481d704b2)))) (q (q (q (w 0x76c21d801a8c67 0x253c47f82c50b62 0xf6c4e584c70c66 0x11ec1db83cf07b2) (w 0x80c4e485bd11be 0x23fc29d8539040e 0x18ce1ca81c700b2 0xba430589a50fad)) (q (w 0x65c252824f05de 0x2534161875d04ba 0xe5410882a9130a 0x14f402c81c7074a) (w 0x79c00d468d8fa6 0xe5446fc5b10876 0x1a6c513877a9297 0x116c08386d10c72))) (q (q (w 0x252c2e586130f8a 0xe5447f83a5058a 0x18e63e181070fa6 0x18d438888830ef5) (w 0x1f5c268845d0d9a 0xe9431c85a90c16 0xe541db840b07b2 0x8343e587c3020e)) (q (w 0x102c346824704f2 0x16f423d87cb076e 0x14ec29e853903d6 0x71c02c88ff011e) (w 0x18cc3ea8999072a 0x149a31ac5d509ea 0xab400d86398746 0x1a361ca88ff058a))))) (q (q (q (q (w 0x14ec34682bd1295 0x1b360e380590a72 0x4d2368c6cb08b5 0x18f4329894b80da) (w 0x28ec0d181070da2 0x1b342e5861313d6 0xe942dc868d039a 0x14ec29c81eb038e)) (q (w 0x13d42ea8633011e 0xedc1ec82470c6a 0x1a3602c8249072a 0x281430989b11001) (w 0x1a344cc87f5074a 0x1754319808f03d6 0x18d6106863509ea 0x18d4346c47b0b79))) (q (q (w 0x23fc4ea46358a72 0x1641ca8635038e 0x1b3650f81348c6b 0xbbc46f46d186ea) (w 0x11ec1db83db049e 0x25342de82c304ba 0x18cc31a82110552 0x71c27a839511fe)) (q (w 0x175429d853900b2 0x237e26484708c6b 0x1a3247fc5b30ffd 0x26cc3ff494f8a72) (w 0xe541db49a5906a 0x26924d8c059135b 0x7ac1d2894f0b66 0x22624a7c5d5011e)))) (q (q (q (w 0x23fa44cc9b108f6 0x3d446f49a58baa 0x10dc36c8a3909fa 0x1a54501847091bf) (w 0x237c00f863d0992 0x10dc44c84250ee6 0x7ac1d283b108f6 0x1ee4426808f0346)) (q (w 0x149200fc5d5104a 0x285441a4225844a 0x7ac1d285b3003e 0x7e4d285d5011e) (w 0x7c46fc5b31021 0x16cc45b401f8baa 0x253c00f8365134b 0x117446484fc803f))) (q (q (w 0x4d24a7c4d11193 0x21b43c749b393fe 0x274c359863d0d96 0x1f542de847b106a) (w 0x23c29c83a50b66 0x175600f82070baa 0x172a31ec3a308a1 0x216416e82410bf2)) (q (w 0x1b2e2d485a70aca 0x21663e584d10fad 0x26fe21d82b10b61 0x1b3c4e4c86d0ef9) (w 0x1f044e986b70dfa 0x23c1d285d50fc2 0x1df22eac3b10c6a 0x10944a786b7831a)))))))) (q (q (q (q (q (q (q (w 0x1f6408386130fda 0x134c3be494f8fc2 0x68c21288c91397 0x1f64083894f0fb6) (w 0x1754103801f0fc2 0xec431a808f074a 0x1b9200fc5390b72 0x1756060808f9382)) (q (w 0x7c1ca868d076d 0x16f200fc0590a72 0x253e29c86358912 0x1094464401f803e) (w 0x275624185bc9383 0x1a544f4c70f0ce9 0x27ae21d890a8d2b 0xb42452c34f1149))) (q (q (w 0x9ec05049f3867e 0x8441ae860a93ef 0x17260e382470b92 0x1b8437186a906e9) (w 0xdd2501c4ff0dc3 0xc744ef4a05851e 0x285612e833293bf 0x81c4a689650b92)) (q (w 0x1641ca81c7130a 0x1726309853d0a76 0x16da4b2c1e70589 0x16cc3f149858912) (w 0xb3e16783729467 0x185c51cc5b310a5 0x28f61fb85249477 0x122c2de4a3f8a4e)))) (q (q (q (w 0x290e4dc83c69483 0x7c420848512bd 0x14ec29c895692bf 0xe6c1e7860d107a) (w 0x19f437186b9078e 0x2024148806d0442 0x253c3a585510c26 0x184400f81eb074a)) (q (w 0x1b2a522c99912be 0x14f429d860b0b8e 0x14f64cc895f0c1a 0x14f42328a451361) (w 0x20b2232c0f50a72 0x1e242d8810108c2 0x11942fc82d90b7a 0x253c3a5853b0a72))) (q (q (w 0x7c4cc895f0c22 0x32444c876a85b3 0x4c406085c90fc6 0xdcc35287050cae) (w 0xcdc2ff87890316 0x2024148883d0c1a 0x18444a7874b0c26 0x291400f899912be)) (q (w 0x28841ba42d985b2 0x18342d9883e88cb 0x7c4cc895f0c22 0x16f423483b68a7b) (w 0xb6429e87e310be 0x184429c8059072a 0x291400f899912be 0x27bc1fe80a485b3))))) (q (q (q (q (w 0xede4ab85270a46 0x1caa29ec4370899 0xe6c20b8429076e 0x1b8c35c83c70792) (w 0x1b42a882210cfa 0x20f429d8539074a 0x9cc4a7874b0522 0x202416c821104f6)) (q (w 0x8640f5860d0c26 0x257c3088059038e 0xdd216cc01f1332 0x18ca1dbc309032a) (w 0x184416c87cd0c1a 0x28cc00f899912be 0x257c308860d107e 0x17ba16cc01f1332))) (q (q (w 0x283a29cc4df068a 0xd0429dc0ff10fa 0x88450b81368b93 0x882319c06d0aa2) (w 0x1ae62a8865780da 0x1b2e4ef89d7049d 0x21f600b80130241 0x22661d484df08b9)) (q (w 0x17aa4a7c47f0b75 0x23a42d0495f8afa 0x26c60f1824e9333 0x1c424f7c9990bd5) (w 0x256c2f94a0f8e0a 0x28ce24285ba9443 0x9d41b182410545 0x8f41208362948b)))) (q (q (q (w 0x154c28c8542948f 0x2c00481209493 0x9dc12c82a49497 0x253a526c389070a) (w 0x13942374a4f8c3a 0xaa44f689c694a3 0x10f4270846e93db 0x46c21f847294a7)) (q (w 0x295e2a985b894ab 0xc8c1274a598c3a 0x231c22d4a5b8626 0x29760808780918f) (w 0xb6c1a983570d95 0x26c61a989b08d97 0x297e02b805905bd 0x23da530c40d0b2d))) (q (q (w 0x14c2531c5870b12 0x1502475c59d11d6 0x1c1437c4a658a32 0xb7413c821294cf) (w 0x1682534c5af1252 0x12c0a44a6b8dee 0x52c01782c494db 0x137c4324a6f81ca)) (q (w 0x1c1438885f290cb 0xd5c52d45f38dd2 0x14ca538c3890716 0x29ce1a784df0be6) (w 0x1ba253ac51f0589 0x1bf43754a0f941e 0x29de08c893a8dd7 0x84a373c9e90dcd)))))) (q (q (q (q (q (w 0xb740e38273022a 0x147c22649e985b6 0x214c26f878e94f3 0xb40a24a7b906a) (w 0x154c2de4a7d8292 0xb0c1748a1494ff 0x122c53f4a15858a 0x1ad653386b49503)) (q (w 0x1ac21483cb0b46 0x2a0e139838894cf 0xb6a4adc95b08b1 0x11e451b4a8586b2) (w 0x245613a8914950f 0x219626f895b10c9 0x1132544c04d0a85 0x16b41604a8b81d2))) (q (q (w 0x2a3e2d682c4951b 0x1812548c4371515 0x18bc0034a9384ee 0xd5c54182da8c5f) (w 0x29ce2be8a729507 0x14da54ac3a91351 0xba41b14a978752 0x246e1af891a9533)) (q (w 0xb6a54dc2470665 0xd7c3028a9d84fa 0x9e416f4a9f8b82 0x17c2550c2a910be) (w 0x15f41b88aa3923a 0x217c5508a98954b 0x27c64f882c49533 0x2a9e00580090245)))) (q (q (q (w 0x2a92554c2911549 0xb82552c4df068a 0x522555c1eb066e 0x3944b245078a0e) (w 0x2abe286814a955b 0xdc4355c6ad0d55 0x246c42f4ab18e2e 0x137c4ad85389567)) (q (w 0x2ad612b82a292b7 0x2a661548a990585 0x217a55bc2930e31 0x2a7c0bb4ab986b2) (w 0x18742dd4abb8552 0x12c02880a0957b 0x2b0602a82da957f 0xea42be85f30a6d))) (q (q (w 0x2b0e28f84508be7 0x1c62374c7050dd1 0xb2c53b47058852 0x2b1e25a844a958b) (w 0x2b261928315049d 0x2b2e56482771451 0x1132566c5a90c09 0x1ab43344acf8062)) (q (w 0x2b4628d85dc8cd3 0x2b4e3ff83090ec1 0x2b5642383090ed9 0x247a56bc6ab06e5) (w 0x48a48fc539068a 0x25fa091c2a9055a 0x71c10a497f80a2 0xad60e482b4842b))))) (q (q (q (q (w 0x16522e5c5650b95 0xe541dc45958ac2 0x8460e382108773 0x84a10bc1c7042d) (w 0xe541dd4213838e 0x165e2b085968777 0x7a22bcc55f0af1 0xbcc05e41e9838a)) (q (w 0xbce23e8a90817b 0x298248ac1c51229 0x156c2b74a618ac2 0x7e60e181f88adf) (w 0x7ea0fec1c303f9 0xe3c1ce41fb8386 0x162e2ae858a873b 0x7520e9c1c103a5))) (q (q (w 0x1efc49e41d58382 0x22660808898927b 0x1722548c10b144d 0x137420045c98316) (w 0x299e1498a668803 0x17ca1bfc37f1595 0x157453145f38a96 0x221e0e0888694c7)) (q (w 0x1a316c62d000d 0x18ac00346258c4a 0x8ee340823a800f 0xf32138c68904e1) (w 0x1b041e6462b8d7a 0x1a2636183cc8d03 0xfb21e6c6c50799 0x1b2420143ed8d8e)))) (q (q (q (w 0x1bf413844038e1e 0xfb637e83ec84e3 0x196a324c6e30c91 0x1b8c333465b8dc6) (w 0x199635686648ccf 0x8ea312c7070c49 0x1c1c315423b8e0e 0x1936381864c8c57)) (q (w 0x19c2336c7030cd9 0x1c0c35846718e06 0x190e37a86428d5b 0x1a02003c6f5000d) (w 0x1b5c32246818dea 0x197e36b865e8c8b 0x1a22316c6d70c59 0x1a7c33046898dae))) (q (q (w 0x1a7e411801a8cc3 0x6a1ebc3d70035 0xe4c00d4397872e 0x1ac63d1801a8727) (w 0x6a1c6c38d0035 0xe6400d4395872a 0xf461e8801a8733 0x6a1eec3dd0035)) (q (w 0x201400d46bd8f92 0x1b0e413801a8d83 0x6a362c82b0035 0x1fcc00d46c7902e) (w 0x1b5e40f801a8d93 0x6a371c7470035 0x1f7c00d46f59036 0x1c0e393801a8dfb))))))) (q (q (q (q (q (q (w 0xf8200dc7670035 0x1e9c1f040198032 0x3e00783e08e0f 0x1c1a00ac01507c1) (w 0x1edc34f43e18f6e 0x2f60e480bc8d3f 0xe32358c1bf0d61 0x72c1cc438d8f4a)) (q (w 0x1af63ca86bc8733 0x1b0a360c7a10d81 0x1efc36246c38f76 0x1b1e3d586c68d8b) (w 0x1b5a364c79d0d91 0x1cec37146d78f66 0x1bd63d786f48dc7 0x1c0a37ec7990df9))) (q (q (w 0x1d6c00d47038e42 0x1c1e4c882e08037 0x299a387c1931305 0xddc1bf47218aa2) (w 0xdfe2ac894886ef 0xcfc44e865106d5 0xc0418187728e4f 0x45408883928e8f)) (q (w 0x1e7619f889c8ecf 0x1c5c3d1c69d05a5 0x138c27480148f4f 0x1f2613185e08f6f) (w 0x1f7e0ee82ad0589 0x1af23f9c91b05b9 0x1f92402c0d901ce 0x15f43f248178752)))) (q (q (q (w 0xaa40ed82c49037 0xc0c184875e903f 0x24a410283969047 0x20ae21d8392904f) (w 0x168a393c3010e4d 0x19c215822312ea 0x130c2f249498526 0xddc1ad838892eb)) (q (w 0xb7a1bbc3851592 0x15ec2f64983957e 0x299e0d189a29323 0xf2a55fc0f508e5) (w 0x132423b4acb884a 0x178412d890695b3 0x11ec2dd49078bca 0x2b762e0860695b7))) (q (q (w 0x93a2cec57b0b39 0x189a14fc29f0532 0x13342f74adf81f2 0x107421183cc95c3) (w 0x2b8e2d38472883b 0xb3609a82cd0441 0x17a62d085e909f9 0x872572c29106e9)) (q (w 0xb32573c1c30382 0x17a2166c67f0cba 0x15ba2f4c6e50e02 0x13e22b7c6890de2) (w 0x3e416946f19182 0x2bae26684f895d3 0x2bb63bf83590f21 0x193a577c2771569))))) (q (q (q (q (w 0x127c5754007800e 0x2bc60f8853495d7 0x130c579c0ef0895 0x2bde1fd85e095eb) (w 0x1b0257cc0c30c59 0x2bee00780150032 0x1b1257ec1ef05a9 0x2bfe428800f002a)) (q (w 0x13fa580c60f15b9 0x15742cd44238846 0x40c56f4b038ab6 0x2c1607f82d295bf) (w 0x2362583c8a10bdd 0x70410f4b098c1e 0x1c0694b0b8386 0xc8418f8772800f))) (q (q (w 0x2c3e190890e961b 0x1afa588c06d043d 0x30c2534b138832 0x1afc34086270daa) (w 0xb1c2d485e0962b 0x2c662ae85ea962f 0xf2258dc5670bb9 0x2b40034b1d80da)) (q (w 0x2c8601d8392963f 0x1b0a591c025043d 0x285c1114b2581e2 0x3bc2274b27826e) (w 0x7145904b29886e 0x2bee4078afa9643 0x131a595c0ff05a9 0x4d2596c44d07ea)))) (q (q (q (w 0x543634b2f90b6 0x2cc64198019001e 0x13f4599c9690795 0xdcc4598220966b) (w 0x2ce62d2860a966f 0x13fa59dc6ab06dd 0x1a941b7496b92d6 0x287c09b4b3d943a)) (q (w 0x2d0645085f0967f 0xb4a551caa306e5 0x27f41e54b4390f6 0x3bc4874b458cb2) (w 0x7c410f4b47863e 0x2d2e2bd85ea9693 0x220a5a6c3a508e9 0x17ba311c62312e2))) (q (q (w 0x135c42946f18de2 0xe6c1e34b4f8f1e 0x2d4e34e86ee96a3 0x133626a84cd0d7d) (w 0x2bfa472c8e50ce9 0x1b6257fc8510032 0x11ec2254b419682 0xe9455f4b55886e)) (q (w 0x14ee19f853a957f 0x4d25abc60d11b1 0x2d6e1108b59942e 0x1b9435582cd06e5) (w 0x10c25aec29109fa 0x180c4284b5f880a 0x7141604b618aca 0x15845b04b638392)))))) (q (q (q (q (q (w 0x2d9642d84fc96c3 0x2ccc27b4b67826e 0x3bc078801a9667 0x2dae18f82c896d3) (w 0x1d6e3ad831f16c5 0x2da25b6cb430d41 0xd045a14b6981be 0x14fc13e821096df)) (q (w 0x287450342118a86 0x2dbc3508372940f 0x17dc2d84b6f8682 0x17de52a846f0732) (w 0x113252ac1f1059d 0x7c459b4b7181be 0x11ac49d8a6896e7 0x9fc2ca446b8596))) (q (q (w 0x2bde57b8b5696eb 0xe5a5bbc92f06e5 0x23042f54b79887e 0x3bc4f082c29183) (w 0x2df630f85ba96f7 0x135c5bfc3451545 0x2e0e07f87869703 0x2e1607f833f05a5)) (q (w 0x2e1e07f833f02fd 0x7de19e81f705a1 0x2e261c8838f0785 0xae054802b014d) (w 0x11ba5c5c1ff05b5 0x3fc5134b8d89d6 0x14fc16c8540944f 0x172a5c8c5e7171f)))) (q (q (q (w 0x16ea2fcc5f905e2 0x109427b4b938906 0x2e5e30b85ba972b 0x2e5a5ccc6110b75) (w 0x12d42284b9b8916 0xdde1ac8376973b 0x13945cfc04d0771 0x2a225d0c47108e6)) (q (w 0x122c5cc4a898096 0x2e9601886bc9747 0x16ea53aca751515 0xea44b64ba78c26) (w 0xb7c02581469753 0x2eb649984f89757 0x2924d0c3a91341 0x24413a8baf96be))) (q (q (w 0x291c0de836307a6 0xabc17085ff09e2 0x297c1d9805900a6 0x2ec621b847308e2) (w 0xdda5d9c11908e1 0x183c51443778c1e 0x2ede03b814a976b 0x215a5dcc6190b75)) (q (w 0x24a42394bbb90e2 0x102c1dc4bbd8232 0x2f062398471177f 0x15f42f84bc3887e) (w 0x2f1e1a284d7178b 0x2f262d089e309fd 0x2f2e0a280490295 0xe041644bcd8702))))) (q (q (q (q (w 0x2f3e018803b0296 0x178c290c521089d 0x2f4616185a90b5e 0x15025e9c6d909ed) (w 0x28825eac53f003e 0x13f2510c8570afa 0x148a5ebc19309a6 0x159c5ecc5530a32)) (q (w 0x9fc54e4bdb8736 0x2f760788964953b 0x1af25efc43708e5 0x29225f0c0f101be) (w 0x2b0442f4be3841e 0x283c2994ac18552 0x2f9e02a821297cb 0x2fa619384c3115d))) (q (q (w 0x2f52378c49b0de1 0x2b6a5f5c5530a32 0x10042014bed8c32 0x10064388583074e) (w 0x100e0d6829f0715 0x15f44af88e90b35 0x181c54e89ae91d3 0x25ea5f7c91b0c12)) (q (w 0x184c303497b863a 0x2fce23c890297e3 0x24525fac87108b5 0xf225fbc9c706a6) (w 0x12d42f24bf98d66 0x2ff650785ec97f7 0x275a5ffc4c908b1 0x137c2f94c018652)))) (q (q (q (w 0x4745ef4c03868a 0x12742658bac980b 0x30260e182d0980f 0x16c2605c10708b5) (w 0xe42254c0d8a32 0x49408f4c0f8892 0x304e0cb84fe9823 0xb2416182ad1641)) (q (w 0x305e21880a4982b 0x4c260cc0c90261 0xd0444b4c1b8346 0x16cc3ee4c1d89a2) (w 0x30862bd8bea983f 0x1c5440e8c238be2 0x302a612c98b1442 0x1e8c3694c278722))) (q (q (w 0x30a624388b08f47 0x2242615c1dd0591 0x3c1c6408d811a 0x9840f44c2d8032) (w 0x30c619385e4985f 0x1782578c39115e1 0x178a619c60f064e 0xc942ef4c358986)) (q (w 0x14c261bc5730b82 0x306a5fec57d17fa 0x15cc5ab4c3990fe 0x16662cc85f09877) (w 0x241261ec6ab06e9 0x15242dc49058c2e 0x31062ac85be987f 0x11ca621c8930261))))))))) (q (q (q (q (q (q (q (q (w 0x11c2622c4710816 0x310c22f4c4788f6 0x1b4c34e889c9887 0x15643e3445f88be) (w 0x312e3068adc9893 0x1132626c485158d 0x112a627c44b07ea 0x184c2dc4b2d965a)) (q (w 0x314e2768c4698a3 0xdba578c54f15e1 0x31561818b6d96da 0xdca62bc19309f1) (w 0x18742df4c59851e 0x317630885b698b7 0x117e19f810b08bd 0x14c262fc48b0b75))) (q (q (w 0xe445fe4a0f941e 0x318653f881c97fb 0x257a631c61d18bd 0x283e1c8857d141e) (w 0x2c12632c5530b6d 0x15242de4b05869e 0x31a62a9881c98cf 0x11c2635c5b31049)) (q (w 0x276a636c46f00ae 0x2e5a4edc38f0722 0x64c1b94c6f88fe 0x11ec6364c71867e) (w 0x199c34d4c73886e 0x2e1419f817b18eb 0xed4524417b81fe 0x31de02a8472970b)))) (q (q (q (w 0x16e263cc57503d1 0x146c2db4c7b8ab2 0x2e7644d8b9d18fb 0x283a63fc0690269) (w 0x2dd43034a0f89be 0x319c5fe4b758c06 0x25560f8895497fb 0x236a633c1f11355)) (q (w 0x156431a4c8189a2 0x3216268895e9907 0x11442d785db0585 0x38c4854c879516) (w 0x322621b847d1217 0xdba0bdc18b02f5 0x323619f8c8b8316 0x35c156843f017d))) (q (q (w 0x10ec2254c8f8226 0x208400a8c2c9923 0x9961328578985b 0x1262649c5190a4d) (w 0x177224cc4e30b8e 0xd041694c958b4e 0x32661318578992f 0x200c1a08bfd18c1)) (q (w 0x16ec308861d1052 0x10f46364bfd8fe2 0x327606c838c9937 0x2e2264fc5570b79) (w 0x14c4376c6ed136e 0x259c35249b78a96 0x2ff62428bfc9943 0x31a63e38af118d1))))) (q (q (q (q (w 0x154c40e86ed15e1 0x206421285490fe2 0x1bb62dc8c4917fa 0x2072578c2910b41) (w 0x1c5464285eb1842 0x13441c884571316 0x115a624cbfd1032 0x115e2688391184a)) (q (w 0x215c2a588731711 0x15646344873884a 0x15245c486b3124e 0x309c31a8744984b) (w 0x2ff440c8425184a 0xdfc60f4c278fe2 0x16c40e87c70a32 0xf0c1e2854b0aa2))) (q (q (w 0x109461386cf13fa 0x3124414860d104a 0x20641c788210722 0x1a32376c6ed17fa) (w 0x1bb440a87f1184a 0x1bb65fe8819084a 0x26da3f8c9270a69 0x17c24dbc3910afa)) (q (w 0x15243464bfd9186 0x309e0738c9c984b 0x2faa624c0e316a9 0x132427e49919322) (w 0x32160ce836e98d3 0xe3264ec40d0c05 0x2432651c1170226 0x10dc2388ca301ce)))) (q (q (q (w 0x1e41c64ca388fa 0x134c27c4ca580ea 0x32a61dc846e994f 0x240e074847d1205) (w 0x2e82655c43d08e1 0xac421f82df040e 0x2e863768119194a 0x16ac2938c2f0a45)) (q (w 0x32962698782985f 0x8c2656c1ab1032 0x13444394caf840e 0x2e6c30688191052) (w 0x2eae08a8baa9963 0x2e6440c84d310e5 0x20543c18a0f1052 0x283e40e844d086e))) (q (q (w 0x1aac401829106e1 0x1bbc0c0837b061a 0x32c429a8149104a 0x20540f5804b066e) (w 0x16bc21b892905ba 0xc3637681150722 0x2ec2659c2911879 0x14040a482e106f6)) (q (w 0x3014639804d00b2 0x32c46354501822a 0xc342248501102a 0x38c1c687dd0eca) (w 0x283c06c80e701d2 0x1f1c37685bb0a92 0x16f42ac8a7f103a 0x24a40258a68861b)))))) (q (q (q (q (q (w 0xcdc1b64501828e 0x14640ef8526941f 0x15242a8881d0f8e 0x206426989db10e6) (w 0x116c36789fd0916 0x205418680f50722 0x454088838d0232 0x1c1a4edc6ed0f06)) (q (w 0x1bb441087a51236 0x29a4130852694d3 0x14644ed855317b2 0x1c1c19b845694d3) (w 0x149c40c881504c2 0x122c241855317b2 0x1bb44ed830d1042 0x115e53488290a32))) (q (q (w 0x206440a8ca510e5 0x115c40e848b0906 0x18342dd430d861a 0x208624485ba88af) (w 0x26da439c49b1635 0x16461349b7884a 0x29a62d782dc93b7 0xb7a58dc4b50891)) (q (w 0x3a41624c6b840e 0xc401c8146994b 0x6d45d0807e8073 0x46401c8147028a) (w 0x2ef25d0c6ed061a 0x1d9a5dec04b009a 0x14e43c147678746 0x1acc5d088a1102a)))) (q (q (q (w 0x124c0b383c7165a 0x51422580bf00b6 0x309c158843b028e 0x1bb41c78391071a) (w 0x2b5a05fc30d0746 0xb8435d8291066e 0x12c0c083c70f8e 0x51c0a2805b00ea)) (q (w 0x59e376838f0722 0x2fc0b380e9183d 0x18d205fc4890b9a 0x283c17041678a92) (w 0x309c071804b1046 0x1bb40a2814901d2 0x1d946568814941f 0x13fc26484a51946))) (q (q (w 0x1b7c507818109fa 0x2e2435d89fd0d56 0x20643e384250522 0x122431a8ba30ab2) (w 0x2fe0b380bf1052 0x187441489b71031 0x29fc4108ba7103a 0x2fe24480bf1006)) (q (w 0x313c20584af1859 0x10dc23884730896 0x26de05f882508fa 0x1b3c375853518c1) (w 0x7ac244839110ea 0x11cc4ed89b6941f 0x20645078815086e 0x122422b88291736))))) (q (q (q (q (w 0x5224dbc0bf104a 0x2f5a4edcbbd1762 0x1b6438a83710b32 0x1b4c438898b0d56) (w 0x135c4ed881510ea 0xe34180819d0f06 0xaa415887650fba 0xb8416f890b066e)) (q (w 0x20a440189b71252 0x2ee441080391032 0xe442448b9b08ae 0x2fc412830d0dda) (w 0x1bb43d2876702ce 0x35c1624039861a 0xaa416f40bf83ba 0xc360ee894c82cf))) (q (q (w 0xdba1b8c4470a4d 0xed45bc438d8606 0x5c22ccc47508e2 0x165a045c4bb0116) (w 0xa5c471476584ee 0x238e24285b68ecf 0x284c22c82cd0da5 0x7a2166c10703e2)) (q (w 0x9bc0fc49b78076 0x23320fcc5310a6a 0x4ac27e49db8a32 0x3bc162412b8792) (w 0x14744e34a0f8552 0x16e42e08abb0bbe 0x25460d1895095af 0x3c00a80190dc5)))) (q (q (q (w 0x246c5144b798ea2 0x2e8608382d29713 0xba41274bb190f6 0x307e2f085dd04c6) (w 0x8aa613c1831831 0x2e32616c037005a 0x64427e4b8d887a 0x3944f84191884e)) (q (w 0x276e2aa89da98c3 0x19b40868afd03a5 0x2bf634286830c5a 0x328e14084130b29) (w 0x1162541c5a91505 0x262c22c4cad89a2 0x227644e810b0d36 0x1e6a658c21b0f25))) (q (q (w 0xe045374cb592e6 0x44448782a90d62 0x1ddc4b9879b022a 0x32de2d987970386) (w 0xdec3bb885f1969 0x16cc3cb8cb7028a 0x1ef43d687b90912 0x70c309861d0c32)) (q (w 0x32de2d98796996b 0xd1414a89111385 0x6040d387770e3e 0x1e6c42f87969223) (w 0xdcc4a28301066e 0x70c355869d06ea 0x270c372899a9387 0x5140c089110eb2))))))) (q (q (q (q (q (q (w 0x1ec3c9491189a2 0x32e614a82910e3e 0x1e7c06081471222 0x1e4c1a28b369223) (w 0x6040e1807b0eee 0x19fc2f44cbb80b6 0x7040e1821b166e 0x1e45e186b0997b)) (q (w 0x1e4a65fc55700ea 0x1c7c2158cbf197a 0x6042de85491976 0x51c65c805b028a) (w 0x24443d44cbb8182 0x32d43cf84891976 0x15643c949118182 0x15643868cb09977))) (q (q (w 0x70c18483750d4a 0xfac0424cb18382 0x1924380809f0b46 0x8e4000867d0cfe) (w 0x155c5d487b0810b 0x10ac042821b0f26 0x1ddc38f864309a6 0x1d6406881a70c9e)) (q (w 0x40e185491962 0x1ee409281c1000a 0x27e0c08cb900b6 0xdd43268303019d) (w 0x19ec04286a70c82 0x1c7c3c9842b0436 0x1d643d481a7197e 0x16f42a48cb1013e)))) (q (q (q (w 0x40e181450302 0x49406081c1000a 0x665c805b0f72 0x1d403c87df0d61) (w 0x1e7c2448000800b 0x1ef430680c1196a 0x12240a340019222 0x1ec2000c0c10002)) (q (w 0xd1438b888d14fe 0x6ac3ac87771386 0x51c0a28cb90302 0x1eb424586110f7a) (w 0x30465a879f0002 0x216350836c8003 0x4643d48c030eed 0x1c5c446409f8386))) (q (q (w 0x25141a080cf8d3a 0x29fc3d8809f0f36 0x18443de813d0386 0x2a4419f88ec813f) (w 0x86c33c8bd68473 0x1e438f87930856 0x1e6c08886b100ee 0x16c0e081c30472)) (q (w 0xfae3bb81930092 0xcfc03c8b370f25 0x464089879b0d62 0x16f42a483eb0f52) (w 0x70c04f87ad0326 0x1ddc024813d00b6 0x27e65a879f1972 0x1d640d382950e3d))))) (q (q (q (q (w 0x1a841b9836f0602 0x70c19f82d710f6 0x17cc3d843eb8302 0x2b9a2f9c1c30aae) (w 0x1e4c14883731166 0x152426b83450be6 0x185c2de87bd0f5a 0x16cc3dc45f38c1a)) (q (w 0x1e6c08c87a90be6 0x27c0a5818107d6 0x32d43cf80f50eee 0x17ce212870e87d7) (w 0x16cc3dc860d0f7a 0x1e7c1f5848b0f5a 0x1e4a1f5c777196a 0x190614882f710c2))) (q (q (w 0x185c3de85f30f59 0x1ddc65a879f0c1a 0xdbc32083728be7 0xcfc16b887b0d42) (w 0x45c089879b0d62 0x32d43cf81c30232 0xfac3cb877701ea 0x69c18487588c83)) (q (w 0xa54350871f06de 0xcfc548823910f6 0x1ac211cc1810386 0x454088894d03ce) (w 0x19043d482390f36 0x1e5c3bb8cb50f3e 0x6042f987b907d6 0x8e4244814a8473)))) (q (q (q (w 0x27e0608001013e 0x1ac211cc30d0f25 0x1ea408e811b12ca 0x2cc35843eb8552) (w 0x5dc2f9c9ed0586 0x217c56082db03fe 0x190615487b5037e 0x8ca321cc2d103d)) (q (w 0x1f7a324c0490ab2 0x190c32486b10166 0x44455686b08c87 0x1ec2327c2a9022a) (w 0x2b9c2a4854d14ca 0x62c1b986a50e1a 0x1e4c148864f0e72 0x9d43cf87770c86))) (q (q (w 0xd5c5508a9d04f2 0x1ec2321c3370552 0x297c5f18b810afa 0x1ce435887ad0316) (w 0x27b4070898f120a 0x1ef43bb82f10586 0xd4c3cf82911236 0x7743c981e3049e)) (q (w 0x1ed432181770582 0x1ae233cc2a9037e 0x1ce41b986a50e1a 0x3a4430c2910386) (w 0x1e7c33c8759030a 0x93c3c983530eee 0xb0c16081e303ba 0x6fc19b864302ee)))))) (q (q (q (q (q (w 0x1192321c2a90f6a 0x1d643cf81950522 0x27b44c982f70642 0x2b0406080b30d62) (w 0x1ce4320879301ea 0x19e6321885f0c9e 0x6541f58aa50eed 0x8343ac82910f62)) (q (w 0xc6448c82f70f3e 0x1ed433c82c3161e 0x1e4c15482db1582 0x217c32787390c82) (w 0x183456b43198c86 0x1ed40df83190f7a 0x19060c587768633 0x256c3de8c011235))) (q (q (w 0x2b0408e87770f52 0x1ed40df80eb0d62 0x4c2321c0b301ea 0x8a4324464f967a) (w 0x3d4327422980aa 0x1d6418486410182 0xcdc18c87b90c86 0x3c435846439582)) (q (w 0x190e05986430c93 0x1ae433cc6e70a65 0x1e4c2a6829111db 0x1ef40e1857d061a) (w 0x121453f430d8c22 0xc3618687b1120b 0x1ec41d488c70a69 0x253c2a487a90aa6)))) (q (q (q (w 0xc360e1830d0b72 0x2c2a463c5530f61 0x261a488c06d16b2 0x1ac412780bb05de) (w 0xb6c0f38519041a 0x153c19b87b11582 0x19ec354821f06de 0x1b409a86590cb6)) (q (w 0x7043da81bf0386 0xc343d681a313e2 0x253415482c305ee 0x190c11c80f50c86) (w 0xc3650b8b0a8473 0x21aa321c5491221 0x1eb4435c06d0752 0x60c32185b90c3a))) (q (q (w 0x1d6407a83eb0eee 0x277c10687b1063e 0x6fc11c879f0f6a 0x190e212896a87d7) (w 0x1541f580b30c91 0x1b2c15480550be6 0x1e7c15487b5037e 0x2fdc11943eb8472)) (q (w 0x2b0402480550452 0xb0c16080b30d62 0x8a615487b513da 0x8a44ef83571715) (w 0x8e43cf83eb0f26 0x8a615487b5037e 0x217c4f080df1429 0x6fc55087b513be))))) (q (q (q (q (w 0x8e615482290632 0x1ac401685590469 0x285416f82050472 0xc644ef82a913c2) (w 0xba4127825d04b2 0x8a455081bf10be 0x1fc4350402d8f6a 0x1ea41b7854f0752)) (q (w 0x4da11cc1c30d1a 0x8e42a4806d061a 0x3c4358820f0f62 0x304016879301be) (w 0x1e7c3ac8a15032a 0x6fc17b89df13c2 0xb7c55083190f6a 0x8a442f83370552))) (q (q (w 0x2a40b480a4805b 0x8e626b85ee82d3 0xcdc320812510c1 0xb416081dd0f26) (w 0xc36114885f0552 0x217c18689b10f3d 0x1ed41148aa1037e 0xb6154802d0582)) (q (w 0x8a601688210e71 0xc3601684890e71 0xc660e183a90a69 0x17ce49383eb918e) (w 0x10942a48bd70db2 0x297c413846a8c83 0x11d4238859901ae 0x2acc2ff89f118c2)))) (q (q (q (w 0x1ed40df811910be 0x8a401687390552 0x19043d441bf861a 0x1e7c18685bd037e) (w 0x6fe3bb82290c26 0x1ce40df8ba30f59 0x14e43bb41bf805a 0x15f429986eb0e26)) (q (w 0x273c42f42298386 0x1ea437581190e26 0x1ec42be82290a66 0x2af42a4879f0aa6) (w 0x1ce40e1848b1482 0x8a60df87bd005a 0x1c4c4af84d70eed 0x70c2be85330dd6))) (q (q (w 0x11ae2448a8a861b 0x8a43d685490619 0x18d40df87bd0f62 0x1ce20dfc02d0e72) (w 0x154c01682298c6a 0x15f4299402d837e 0x329428f8a8a837f 0x7040e18b10861b)) (q (w 0x19260c2836e8c83 0x17aa365c20d14c9 0x1a544a247f189a2 0x21861488ae6904f) (w 0x231e34c86eb0a65 0x1ea2488c5af0589 0x30fa48cc2d5020e 0x185c2dc498f8c2e)))))))) (q (q (q (q (q (q (q (w 0x21ec4a789189327 0x70c036821f0cea 0x1ce4016879b0382 0x32ec4c786171736) (w 0x1a7416a49199326 0x1a6433d8b10931f 0x7040e1810705aa 0x16e42a48c7b0f26)) (q (w 0x5fa4d8c02d0f36 0x1c7c08584d3013a 0xcdc0c081b30eee 0x1e6c19083830716) (w 0xa1448c87ad005a 0x274148879e813b 0x19ec333821f15ce 0x7040e186990d36))) (q (q (w 0x16e42a48c7b0f26 0x1dda04ec9b10e72 0x274333c2d50216 0x276016879b0386) (w 0x15f419b8a290f79 0x1c7e2998c090af6 0x19d43d8887b124e 0x1ce40368b0b0aa6)) (q (w 0xb43cd81c31726 0x16e42a48c7b0f26 0x1dda04ec09d0f52 0x249c18c49b19656) (w 0x1dde19f87769387 0x30224e7c0e91855 0x1bac0df47778eee 0x70c50bc9450d32)))) (q (q (q (w 0x299630c809c9483 0x1ec434e87171321 0x1ef41a08a41128a 0xb43cd81c30c1a) (w 0x1e7c04e89190f5a 0x15f45f2499194ca 0x41c39c4a41911a 0x30943d48489195a)) (q (w 0x152448c87ad0b7a 0x70c4a2869b1316 0x1ef44c8802d0f36 0x274532879f0c1a) (w 0x24662418a7e813b 0x26462bd84c90c11 0x1c04532c4250b41 0x2a961488ae70cfe))) (q (q (w 0x120c56bc5590b79 0x2c462ac868c961f 0x2b9c33a887b0eed 0x1e6c58887930522) (w 0x2e623bbcc25005a 0x21ec4d84b1188fe 0x1e4c0368b0b0cea 0x2e4c2dc87390ab2)) (q (w 0x1e6c0e18c250c26 0x26c63bb879f005a 0x2b6607a83a515b1 0x1b42be86791615) (w 0x15642a987930f62 0x257a33cc5490386 0x1ac43898c730992 0x14cc5e782ad0dd6))))) (q (q (q (q (w 0x15f40748a8b061a 0x154c33c87b10e72 0x26c43de81c3086e 0x11ec2dd85bd0a92) (w 0x16e2186c7770f3e 0x1a7433345338c3a 0x154c3d883190dde 0x1ea429985490386)) (q (w 0x14ce016879b061a 0x122c5cc89450f79 0x1e7c016879b0386 0x286c39c45338a66) (w 0x1e6c0e185330cf3 0x14ce18687a9005a 0x16e2358c54907d5 0x12142de46ef8c22))) (q (q (w 0x14cc34c86eb0d62 0xfaa299c30d0f52 0xfae2a486990dd6 0xb43cd81c30ccd) (w 0x19d2333c30d0f52 0xfac33345f38be6 0x286a1f5c30d0f52 0x2a3c1bf46678386)) (q (w 0x306c09a80c100b6 0x199c0d1869b0cb6 0x1eb40ee809d0f6a 0xc343d481070a66) (w 0x1ec2333c02d0f36 0xc642f586b19842 0x1a6434e86eb0e2e 0x257c358431989a2)))) (q (q (q (w 0xc6416a46b18bd6 0x70c2dc86130f7a 0x1ea408385330f5a 0x1e7c016879b061a) (w 0xfac31a87390cce 0x6fe0e181be8633 0x1c5c34e86350cf1 0x1ea4016879b0386)) (q (w 0x1e7a33cc3eb061a 0x1fc43de8c51154a 0x19e418c879307d6 0xc343d485330f5a) (w 0x21844e186748cf3 0x15f43de8c510f3e 0x1ea418c879307d6 0x1ec218cc679061a))) (q (q (w 0x19e42bd831917d6 0x1c5a18cc5330f5a 0x1ce408386b1131e 0x1e6c0e185bd0912) (w 0x1ea426883eb005a 0xb629987ad061a 0xdfc39c813f0009 0x1ec433385190b7a)) (q (w 0x1ed42a8854b0f26 0x31443cf8319013a 0x161f5802d0f7a 0x32da016c4a509fd) (w 0x10344d6409d800a 0x329a186c541027f 0x15646284319831a 0x2744c987b887d7)))))) (q (q (q (q (q (w 0x2744fa87b88a67 0x1ef426886b08ccf 0x2743dc85b90c1a 0x1b6445085330f5a) (w 0x1ef4268842509fa 0x2743dc85b90c1a 0x1eb4333879f0346 0x228435845338a66)) (q (w 0x19e660e8cac8ccf 0xa4457386670ce9 0x14cc11446678f26 0x199c299c5590453) (w 0x2ee43de879f09a2 0x2e6c24487ad08ae 0x8a42a4809d0f72 0x1e4c2f986408ccf))) (q (q (w 0x1ce411485490a66 0x101c28b42298cce 0x129e1f384a68a67 0x1ee22f9c3591769) (w 0x304226409d813a 0x17a62f483728ccf 0x1ef432086e7037d 0x1ee42a984570f62)) (q (w 0x11ec34685490b66 0x143cb82290f52 0x8a434687a8837f 0x6fe0df87930ab2) (w 0x1ea408c800115b5 0x60df87390452 0x1ec404f871f0f35 0x1a3c2a982bb0002)))) (q (q (q (w 0x19d433d887b124e 0x1e7c148830115ce 0x1d642ac87931772 0x1e5c0e081c31216) (w 0x1ea423d8437000a 0x15240df87390452 0x6fc39c8635013a 0x5241bd82e08003)) (q (w 0xe601c8744800b 0x311a04ec3fd04c9 0x183c61b409f886e 0x70621b8c52837f) (w 0x1c9a045c1af0115 0x62c5c341c3830a 0x9960088bc28453 0x15ba1bdc5c115ed))) (q (q (w 0x64c5c0456f8ab6 0x100626e84008c83 0x10ce21a83cf0865 0xdea05fc2ad017d) (w 0x1344510437b8c1a 0x100620d8400886b 0x2be226ec1a316b9 0x1482358c001018e)) (q (w 0x17842f28b170b4e 0x1486077832d0986 0xb5238fc06d12f1 0x37c3ef472783e2) (w 0x1d164498c0a8e73 0xea43acc0fb08b5 0x1e4e44a81308eef 0x14c23cbc5590459))))) (q (q (q (q (w 0x41c09945318752 0x1e7e2e085b08f37 0x8c23d4c0fb08b1 0x1b123d6c075040a) (w 0x116a3d8c1170226 0x42416a47b58752 0x9be137858a8f73 0x2eda3dec25103a9)) (q (w 0x6dc0a547df81ca 0x27401e4861890e 0x2a3c19083a30a52 0x3a403c81db0592) (w 0xe4c263844e807b 0x20da04ec3d107ba 0x1e420edc4d709a6 0x76e0ed878709a2))) (q (q (w 0x1162449c5f50b61 0x8aa44ac10b09be 0x1d43b3824f0402 0xab4596809d07be) (w 0x77416281c90b5e 0xc741908311063e 0x122401e80e9139e 0x3c00c8702807b)) (q (w 0x144a04ec72f002a 0x18344b745338a66 0x230e461895e92f3 0x263e02a805908e9) (w 0x17aa4ccc9990be1 0x136c22c49b189b2 0x10b400744db8202 0x16ac22749c3885e)))) (q (q (q (w 0x4040c58134939f 0x13f41f384f89437 0x298e0008a629443 0x1892310c0010c41) (w 0x431746258002 0x189e00086268c5f 0x1a12316c0010c59 0x434346858002)) (q (w 0x1a0e00086828d0f 0x23da11dc0010475 0x458a48f78002 0x1e0008006954b) (w 0x2b7a573c001163d 0x457e4adf8002 0x2bde24784ee8003 0x1af257cc3451915))) (q (q (w 0x12243a44afd81ba 0xd1411c4b0b88f6 0x18b433981fa8473 0x129c34086d4962b) (w 0x1a0644482de894f 0x146410385550a81 0x2c5e21387308dab 0x8e458fcb3b0e2d)) (q (w 0x2cee0c98239868a 0x1bd259ec4251331 0x20f400c800f002a 0x2e0631783cc96bb) (w 0x2b74247841116f1 0x22f41fd860f176a 0x219a45ec3211612 0x1cec3a888bd037e))))))) (q (q (q (q (q (q (w 0x8cc017822c917b 0x27360e389cc9613 0x14aa51bc119146d 0x189408741e583ca) (w 0x62c0808792821f 0x8f412383308a57 0x133c26586be970f 0xb4c32888549717)) (q (w 0xde452b4ba9867e 0x2f0e0f58546976f 0x26b25e7c9b90445 0x16bc5454bf7809a) (w 0x3a45e582c3182a 0x150402c853e9807 0x2d82604c5630ac2 0x30761ef83db09de))) (q (q (w 0x30ae0a480b30295 0x30b608881150d3d 0xb4261bc3790b75 0x10d460e4c3f83e2) (w 0x122c2418b5d1066 0xcdc1ef83db07aa 0x2edc4228379086b 0xde463d4c37986e)) (q (w 0x7c447286b8988f 0x253c41e48e5866e 0x1bec44c8a651662 0x17b4388871312b2) (w 0xd64428878d0afa 0xf542a688e50ffa 0x1f4c19b83df07b6 0x211461b8b79188e)))) (q (q (q (w 0xf541428379176e 0x16c21bcc3df07b6 0x39c2218c2d056a 0x52c615814901d2) (w 0x14a435c85b50ea2 0x8840e6805b0a4a 0x157c1268565043a 0x9363e9854d0ac6)) (q (w 0x27bc44cc4d70f19 0x2d7442884250afa 0xf54142861d0c26 0x1f4c2a683df07b6) (w 0x2ede32e813291cb 0x30b663984371951 0x27ba5a6cb4d0a6d 0x2b6c41984d1084a))) (q (q (w 0x15ac47b49ef850a 0x1f4c2a689ee986f 0x1ae24f7c57d11ca 0x15f42a685370dce) (w 0x311e519883c8dcf 0x21424f7c8e513de 0x159447289ef0c0a 0x1812472c3790ac2)) (q (w 0x84c16d49ef8c26 0xb6c5f382dc98a7 0x2b041548c5297cf 0x15842b289ee98a7) (w 0x39c0a5437986f2 0x322e1d483c298c3 0x148c346839b1066 0x329e2b1855f0ab2))))) (q (q (q (q (w 0x10a42d086f912ce 0x274142857d0a96 0xf541ef83db0542 0x2761bc885111ca) (w 0xde604e85531089 0x20f430e847f0b7d 0x14fc6048bd5135a 0x158c1ed856106f2)) (q (w 0x25da04ec09d108a 0x30d43b84379820e 0x26dc29143d5909a 0x42422c48e58a4a) (w 0x29b602a8a6c986b 0x2dba658c1930f19 0x2dba65ac10b0326 0x1a825b7c1a3020e))) (q (q (w 0x90c1514b07960e 0x32e604e8249196f 0x157c1974cbb8aaa 0x32f63f4832f8ac6) (w 0x20f42b08cbb17a9 0x11fc4d64cbb8ac6 0x155c604853f14fe 0x32e42b183db0ac2)) (q (w 0x10dc6074c099976 0x24a42384cb9896a 0x32fe1d48bf49977 0xbdc180830307a9) (w 0x32f21eac55f0aca 0x203c490884d0606 0x152c6534cbd813a 0xdd43528967084a)))) (q (q (q (w 0x18d43a881a3197a 0x203c6048845050a 0x1bbc41e4ca7813a 0xf545184ca7994e) (w 0xaa407a87e908ba 0x203c14282db05c2 0x2eec35043d5813a 0x1ff41ea833706e6)) (q (w 0x13441d481a316de 0x11ec24488330ea2 0x203c1428485107a 0x21446048845013a) (w 0xcca1eac5bd194e 0x28c616082c501c2 0x30260d1806d166d 0x2512653c68d1065))) (q (q (w 0xc1c47b4cbd83e2 0x157c2924cc185fa 0x43422d4cc38ac6 0xf541514cc5875e) (w 0xf5604e82490486 0x203a663c1a306e5 0xcdc3024cc99962 0xa8a665c5610aca)) (q (w 0x27412482430ab2 0xd143c6424387aa 0x3336036822287ab 0x89263bc05918ed) (w 0x90c2b1855f044e 0x16602c83b8844b 0xdd2113c58111ed 0x27465b42438572)))))) (q (q (q (q (q (w 0x21204ec249044a 0x2e82042c87b0522 0x16cc3f44225927e 0x24fe31a87508b03) (w 0xea42a5812b08b9 0x259c38a88cf084a 0x15f43f8871112b2 0x24fc309885109a2)) (q (w 0x158c2b08bd5108a 0x329c2dc861d107a 0x24fe07482c28257 0x230a65bc9270a61) (w 0x33462688ccf884a 0x158c2b08bd5108a 0x1d440d1860d10a2 0x20f4095880f0c6a))) (q (q (w 0x329e65385b90c2e 0xea40368bcf1639 0x1d443468833084a 0x4ac40782910c6a) (w 0x330c3e981cd0a9a 0x15845c88845065e 0x16e4308883d0ac6 0xcbe653884d0b02)) (q (w 0x7e60fc862d0ce5 0x4ac2dc84850c3d 0x4ae2de832f194e 0x1dc2197c42511e9) (w 0x160624d84a51892 0x259c21a89d30ea1 0x1fc40c087110712 0xea460e857d19a2)))) (q (q (q (w 0x15643e9809d08a6 0x13d42dd8553108a 0x11ec419409d8256 0x27662385bb013a) (w 0x1fc4388895910ad 0x13c4616443589a2 0x20cc2da83df07b6 0x187441e857d086a)) (q (w 0x211404e861310a2 0x230a04ec12b0aa6 0x13da1efc4d7031a 0x131a461c42509a2) (w 0x23d6224844d01c6 0x1f4e09585590fa5 0x21425e7c0e30289 0x73411148999132))) (q (q (w 0xe6c37285290cfe 0x158c2af8b3509fa 0x2c742978a64983b 0x1a9435389670df6) (w 0x182c19b8c0906e6 0x154c4228c1d0992 0x4ac2a485610aca 0x1f4c03684250522)) (q (w 0x311e04e880f0346 0x19ec33f86a70bd1 0xf2c35a8a648bd3 0x14a4422839b0afa) (w 0x17a411181cd0aa6 0x1b40d18c4710a2 0x4ac2a485630abe 0x27440787d30522))))) (q (q (q (q (w 0xbdc46a4563884a 0x25e446c83370992 0x157c2b0860d1452 0x27440787d30522) (w 0x69c49b455f884a 0x1cbc3f487710b6a 0x1ac18183090c0a 0x30741ba833700b6)) (q (w 0x15242b085651226 0x1d443e982910256 0x1aac2af884d0ac6 0x203c21284fd0dca) (w 0x254c22845e9813a 0x20cc3b883a901c6 0x13fc24d8581094a 0x1a943548967119e))) (q (q (w 0xcdc1b9812b0a92 0x13245b0860b0b6a 0x15942af884d0bd2 0x203c3e982910ac2) (w 0x158c3a88425013a 0x4ac2a988450bce 0x157c04e8cc88abf 0x1bfc44c832a8abf)) (q (w 0x1524422857d14ca 0x203c3e982910256 0x157c4288425013a 0x203c658812b0aa6) (w 0x287c50d432b813a 0x332c3c6855f86e6 0x1f4c04e880f0522 0xdd448e895e8ac3)))) (q (q (q (w 0x2e5c3f4884d0606 0xcdc1a087fd18a6 0x2e64428857d1546 0x27440782910492) (w 0x1f4c10c832b107a 0x2aac5514249908a 0x1ff407a857d0dce 0x1584166886910a2)) (q (w 0x16d423f88330752 0x203c14885490492 0x2114195883d013a 0x1f4c095806d0aa6) (w 0x15943088b74859b 0x1586195883d07b6 0x203c14883d516ed 0x214442287d3013a))) (w 0x132409585530ac2 0x2cfc1ba42cd859a 0x15863d388da87ab 0x2b1c341020e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,421967749017640905964235219188644524998660),(2,636366469308212113727013699720),(3,19949194611137382822494212),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(15,127006949040225),(21,7674638256168252850309),(22,12987070831176628568093),(28,548888),(30,1008912431551160473),(44,126457663250599),(66,1400655222401368105),(69,8301958157414907936913),(70,544759511306622050728527675525),(71,1589788262325714952),(78,1925313),(79,14899929238),(94,100067639189659),(95,99517144965267),(103,170982581788734),(135,163424406791147737239764647940),(145,963869838073323654),(149,1925352),(159,131406002446470),(170,77682819007700594435989673),(179,100617462005910),(180,62870636581021727692275848),(187,9335106447525834768546),(189,3468280650071825137689),(200,1585320401456848913),(205,106389051217826614903808017),(223,140204712665261),(224,140202162643094),(225,26296534901074886576562205),(233,1315075283132653572),(234,1315079681447600132),(237,139652338819167),(240,99517413433477),(242,1062977068563013765),(244,810742502202318980),(251,1396172513696210991),(252,59485062437010571816014483202435497988),(253,10847144907794660253702),(254,10847144912193109417990),(264,70126220951332925597876358),(265,1035923583082487942),(266,1035927981128999046),(267,1035927981531652230),(274,26296534932603932728623129),(275,2251609940426824538008949281472556),(276,86441664383096057816621070),(284,4685909879624235745311),(285,1769972931565568044),(289,96716463884617087231197205),(292,1058472370765545504),(294,732938185411581770013486743590),(306,1035946675980648595),(311,13503584176538181550119),(312,128452426897000134244352014),(335,8633945523490613641361),(346,837769598330101906),(358,15770845209),(359,19647332212727234408218646),(364,127006949040254),(377,118210654806169),(390,70126220951341722831732870),(396,12986944727638752878617),(397,9335106447525364908189),(405,1925217),(407,226505905651744),(422,1396185707164590121),(440,1044959372927860885),(443,77078356106882334879662240),(444,1860034478551121945),(445,140204712763580),(447,9298212979719380738184),(454,11806479192865823432736),(457,887298196832829572),(458,896305396087570564),(459,950348591616016516),(460,124804368744580),(462,178125984538628),(475,11806479192864883712025),(476,126457663250566),(477,126458200121478),(486,15053020595190753755202),(488,923326993851793540),(490,19647258394216945212882952),(491,932334193106534532),(494,986377388634980484),(495,4685936918815528181785),(496,119860593524899),(501,17114341545),(502,128452353245149422426816524),(505,1044959373397991630),(512,227057674674255),(513,633896029395852148002358796433),(526,15053020599039849799746),(529,1585320401323008032),(537,15034097808),(538,572017632728588375),(555,17114833112),(559,3468379737512246435871),(562,19647258394216945212899348),(565,115461875736729),(588,9408852908469007302810),(595,2515281262251981717995589676318748),(614,119688342092277903713206338),(621,1540281106178498585),(622,2109610787560103620623638798213128),(640,4665489062714444731483098988069012),(643,77681785949494568201404552),(656,140754468380829),(661,3468379734761185419284),(664,1612349146718330967),(665,9445746396616225054880),(668,1720444882482896927),(669,19647073881740212246355976),(670,118761685811348),(687,215421214167837361072901398536),(688,4685896368825488039958),(689,4685896380920317272089),(695,37480722203628425615786028),(700,138554371571884),(709,13503584176538181550126),(714,131407076245678),(715,139654017433774),(716,69823657410009289765077124),(718,1657456061760471088),(740,38385793097212930845515784),(741,1144052860663316666),(746,1589852584225742856),(761,1148557009173881015),(763,42706621913894438075605797736637579396),(764,1157563659545428159),(784,1751936540138848260),(785,4685909874125201203225),(786,1769950938648330244),(787,1787965337157812228),(788,1153027620096827559),(789,14499618272979467206722),(790,1823994134176776196),(791,1842008532686258180),(792,7748447747163028619411),(793,1771072099553707761684),(794,1900697),(795,1544791853705510950),(796,127558516768901),(797,1445714860993806384),(798,120960775782533),(800,4685968444011913281567),(801,3837359667077674434568),(802,3318029),(804,11806208975238779363357),(806,3252501),(807,19647332235236435579551764),(808,2629943),(811,10920940892388331929625),(813,3514649),(814,3547417),(815,3318043),(816,3350811),(817,3416349),(818,3547421),(819,118761350266901),(820,3547423),(822,3252517),(824,3252519),(827,2531625),(828,4685909891719199383574),(829,3481897),(831,3547433),(832,8781695141205171814550),(833,1783483730447679532),(834,1819512527466643500),(835,1842030525603495980),(836,14942340130748496445506),(838,1900759),(841,3547445),(842,2548009),(843,3449143),(846,3547447),(847,129202415255684),(853,3547457),(854,3252549),(856,14942159953224739758086),(858,3023177),(859,810701262730567705),(860,1333091880732508185),(862,756685010740740136),(863,14610298737421724516418),(864,864771401797632064),(865,1134987379439861884),(866,1143994578694602878),(867,963850593599782998),(868,819735405523927094),(869,1071984270166646959),(870,1445673074249875464),(872,19647258394216945212899336),(874,130857387352233),(875,1035908187637710950),(880,1589806406616612896),(881,684627416702812184),(884,3449191),(885,3481959),(886,1491011),(887,17114661089),(888,8154032891064920555552),(890,1008886589873487968),(893,3481969),(894,810728206269186100),(897,657604719426961424),(898,83572548050968),(899,8634116662475879710870),(900,3121473),(901,2531609),(902,3449129),(903,572010484359241759),(911,83572547723273),(912,59378191638545),(915,1396172513025007638),(924,12148088979),(930,1265559328744988697),(931,1134992872366907445),(940,1540278906014343187),(941,106115020120092),(946,139654017433777),(947,8633945523490613698722),(955,1540287703248216083),(962,80273342496798),(969,3468379716618840883220),(971,96768366002340),(973,10330568524683177787400),(974,1396163717603188767),(975,1148557008368713906),(977,188570405363734),(979,210560637919254),(980,1540282755445891091),(982,8560113501852780404871),(984,9371914347487110922366),(986,188023401275414),(987,9408893443614701092999),(988,1396163716931960851),(990,1315079681783144452),(996,9445872513899875238061),(1001,1925160),(1007,7969808679346279424133),(1016,1720444884026662999),(1017,77077654900915705845399702),(1026,756688860038086696),(1035,1035926876180766772),(1037,1035926878865449012),(1039,824258248953725061),(1040,2097305),(1041,810733703222796349),(1043,1337638912679927846),(1045,950367834143244420),(1066,11806208974138932191261),(1067,188023401332823),(1068,9371909852130196578344),(1069,2892057),(1070,29319919527889374464344072),(1071,104465887043734),(1072,1013416029299310728),(1073,846776247090651269),(1074,572004985123102742),(1075,9408893426020367302818),(1076,28412966809682178847457288),(1077,3800466176179530096665),(1078,12618009843414641926169),(1079,9408812373322977894598),(1080,3383639),(1081,1153060609605869661),(1082,1540300898059345990),(1083,31133308234813112372609032),(1084,3800452665381587591190),(1085,3383607),(1086,117658684162199),(1087,154485544902678),(1088,2287643980713353723924),(1089,1720444883153903647),(1090,3416445),(1091,421971238626495623837783320726126714732548),(1092,1071984270166614182),(1093,10330568524683647590420),(1094,210015244574782),(1095,1153061708313116883),(1096,66498963579883003948712076),(1097,9482775003198496850098),(1098,1540300897387995167),(1099,188574767759422),(1101,9445872506202152960148),(1102,423386197889835039),(1103,1153061709319864540),(1104,3383679),(1105,572008835561537558),(1106,69824827285535),(1107,140204713017564),(1108,8707854093673433104436),(1109,141304223498304),(1110,141295566454848),(1111,1148557007965921468),(1112,990910679371653273),(1113,2629929),(1114,141304357945408),(1115,141295700901952),(1116,977373488384573480),(1117,1153061709319733436),(1118,9408978994412616089624),(1119,2892087),(1120,194072326029406),(1121,1585336894333091927),(1122,140204712984792),(1123,1400679964231917606),(1124,29319919505397767626555414),(1125,436900846740488224),(1126,8560329705973257527465),(1127,3514721),(1128,2892097),(1129,1445708813008764960),(1130,240188780329896536974230421536),(1131,14130642861308592652320),(1134,2810177),(1135,138551350526005),(1136,84122639171612),(1137,17181769953),(1138,8707908162161353261224),(1139,756688860037414952),(1140,4685959440663499751504),(1141,4058770142157374799920),(1142,33249297426066786541158425),(1143,1134991228737126452),(1144,1143998427991883828),(1145,1044934631164813448),(1146,623989487689483386902231416985),(1147,262470492037476332793191841836),(1148,824256599686299783),(1149,103366241001619),(1150,12617949331),(1151,138550679355445),(1152,846776247359185044),(1153,120960708944025),(1154,1892577),(1155,633901773306272447823716139170),(1156,314466089898014505589134327839),(1157,1139529467074683033),(1158,118761349873797),(1159,103366375415956),(1160,116010624778388),(1162,1053947328648847525),(1163,3416373),(1164,15503909017),(1165,9408893424920318804130),(1166,3137857),(1167,4685864843627156733983),(1168,17114833128),(1169,725165861937872926),(1170,127554691555464),(1171,3383655),(1172,116010759012502),(1173,9335052421375286984858),(1174,8560329678483520290951),(1175,176480139927614),(1176,227055460081686),(1177,194070111248406),(1178,4685909891720205828118),(1180,689133764974657566),(1181,10939973686),(1182,9371635123209427206198),(1183,103366241173657),(1184,138548666081304),(1185,120960776290509),(1186,1396185707835744294),(1187,4685765761687045324832),(1188,32644834489234025563234321),(1189,1261030437799796758),(1190,100617461989524),(1191,17181712599),(1192,83569393803297),(1194,314467903397401868480129982505),(1195,9298212983020935807172),(1196,3449175),(1197,572004985794191382),(1198,210562785665094),(1199,210015244574814),(1200,11806488200064138477599),(1201,11806488217657465503775),(1202,99517748904069),(1203,3449161),(1204,2892105),(1205,31435650392705809076453384),(1206,31435650401713008331194376),(1207,1153061709319880926),(1208,3137847),(1209,572010482681298975),(1210,1153060608666992797),(1211,227052842434582),(1212,140204713033950),(1213,106115020243117),(1214,9298212983020935807109),(1215,13825794191),(1216,194072325898302),(1217,453139858071396603970599354503),(1218,17181769881),(1219,1126024165750956215),(1220,1724931989905834064),(1221,3514711),(1222,2810167),(1223,999917878961823879),(1224,1153061705090981983),(1225,16980443361),(1226,7010586990314388881432),(1227,127558517030949),(1228,38387453524886736060530736),(1229,193520556818464),(1230,1589806406750928928),(1231,29319919527907518889558048),(1232,3800466180031243804704),(1233,193520556802080),(1234,141295700410421),(1235,17181769943),(1236,3210048754887929675798),(1237,391851654179504150),(1238,117661570228358),(1239,1148555905367113890),(1240,1720444884026613847),(1241,1481701871268839432),(1242,1441249191900184608),(1243,887308094182588581),(1244,2695465),(1245,31435023104310517017395208),(1246,3578983638010448625672),(1247,137454121574547),(1248,3579091736498079531030),(1249,8634089656273022886021),(1250,1261090910939324436),(1251,103366375415972),(1252,103369798841814327184752665),(1253,810701265616691252),(1254,8634116660276118233255),(1255,124809335308436),(1256,1477234008789426184),(1257,1477234008789426201),(1258,15571017881),(1259,103366375415981),(1260,3579082719951029796872),(1261,127006882062505),(1262,12101532525202183102489),(1263,8633945525140149616802),(1264,8633927506343123763357),(1265,3023201),(1266,32644834489262066062721056),(1267,1589827848435712068),(1268,69520245214845787398537369),(1269,1139529463517839507),(1270,103366375415941),(1271,1148555359906439358),(1272,99517749108884),(1273,1396151622304055327),(1274,16980443329),(1275,53199193175658590463164552),(1276,864744459064320025),(1277,105559626096665),(1278,3481929),(1279,2695449),(1280,3578983624815705006100),(1281,29319845686888028388589600),(1282,11806208974137992675345),(1283,1265547233580154912),(1284,92368640614409),(1285,29319845686869884097691656),(1286,1139538264241578148),(1287,100617461989533),(1288,864776896871931929),(1289,18740379517029239962648584),(1290,76169411045732989051043988),(1291,4685941425712683999270),(1292,12986944728738600034329),(1293,10330568530181138620424),(1294,3449113),(1296,1585320401457225760),(1297,1261089811427696662),(1298,1261090918791118873),(1299,11437274089914821238809),(1300,1153061709319880894),(1301,819702964561322007),(1302,1261025489527668741),(1303,1261037034869563397),(1304,623979815102177205570130706585),(1305,2097377),(1306,1540340482491293783),(1307,999917878961954969),(1308,139654889193525),(1309,1157564757311471669),(1310,1044959372122824868),(1311,127558517104804),(1312,572014334193418278),(1313,1337626268631859208),(1314,1144019871287615656),(1315,139650863194285),(1316,15503769766),(1317,117657945956485),(1318,77380070868302693309612176),(1319,15101255873),(1320,8302007728900404797638),(1321,1013430327178879174),(1322,255035295425001063863829135382),(1323,2097383),(1324,15503990977),(1325,8633945525139679756445),(1326,864738961506115607),(1327,109413689344135),(1328,139654017376430),(1329,314470321470415540720478142508),(1330,1657385142991986736),(1331,1585320401322909721),(1332,116011228913814),(1333,1855543526596149296),(1334,972869339471618183),(1335,7969808689242353901701),(1336,633896029395829624506663829661),(1337,38387232159450401949925407),(1338,70427898931847431449682068),(1339,968374536138596406),(1340,1049457474527338644),(1341,1144052858179518559),(1342,972865490711134341),(1343,1892568),(1344,15503990937),(1345,9445863475360914858144),(1346,1148524020133937318),(1347,123709958054038),(1348,1044962122310688903),(1349,972892981387763865),(1350,124807187701924),(1351,124806717800596),(1352,11437373174605322436639),(1353,9445881521095975510191),(1354,3800421126440300625942),(1355,13208364209916567281702),(1356,9371810781190369230996),(1357,9298023808193663434908),(1358,131403921899695),(1359,9445881522744773197999),(1360,100617462079638),(1361,38387453479834795660148768),(1362,168797668150216573936684183442075429158916),(1363,117659959222405),(1364,314467903286622320447688351776),(1366,99517748945029),(1367,77681785940487368946647176),(1368,14130498728526183006240),(1369,77077654900917355112841366),(1370,864788446912512165),(1371,684626311486185496),(1372,1148524020133961878),(1373,633902378470221580884208165026),(1374,15101264065),(1375,972895731105456151),(1376,104465887043719),(1377,1049459673953247380),(1378,118209782243481),(1379,1139534415280095380),(1380,9335106449725394895010),(1381,1477237858892283912),(1382,1153061708312854707),(1383,972892978166177925),(1384,9445872513899606802629),(1385,9297978754048064987190),(1386,9298194926832661831741),(1387,1769641),(1388,968389374981496855),(1389,2097367),(1390,1153061709319749822),(1391,14647012062339038109700),(1392,1720444883154198590),(1393,1130522268155822230),(1394,1441187618913329184),(1395,19949194611138482535448580),(1396,1396149973036507155),(1397,12987079838376621506589),(1398,869299739899117598),(1399,1076465875937460389),(1400,13577299091389214629929),(1401,990910679371653277),(1402,1139529467074879645),(1403,1008928926910300366),(1404,11806488200064943775769),(1405,981897982156210240),(1406,6198813155830516449320),(1407,1144034165945630846),(1408,1148557008100139198),(1409,202317321011280),(1410,1396185707164459033),(1411,176480139853886),(1412,1044931881915957381),(1413,14563328024),(1414,869298644079050780),(1415,14429790361),(1416,17114603735),(1417,119687567288490562035482690),(1418,252559716987521837668862312452),(1419,1134986279256858705),(1420,210015244607582),(1421,1139534415280095428),(1422,12101532530699875459097),(1423,1724914395572043808),(1424,108312969494662),(1425,89464347758918367367462917),(1426,9297974246605583335548),(1427,257506036793989633953746812936),(1428,990910128676315293),(1429,1396146123605008409),(1430,76170591758970140002320532),(1431,1589788262325731336),(1432,981902380337037398),(1433,31435650401719606072344584),(1434,31435650401713008196976648),(1435,257511175503540295367743766536),(1436,1148548762098712766),(1437,572010483352567839),(1438,38387453524888386267496496),(1440,1589840494832894014),(1441,227053312335894),(1442,1265568675265019912),(1443,106115154485405),(1444,89464348038150891455676424),(1445,210022760964190),(1446,7261652348774667755357265938145318),(1447,1144052852139499615),(1448,1477288986652753928),(1449,2941239),(1450,14765711508),(1451,140204713017532),(1452,1337586683192983560),(1453,257506036793998641153001570312),(1454,1008926177124515936),(1455,123159329734855),(1457,12617949347),(1458,1265564827913945120),(1459,29319919473846178935898120),(1460,99515802632220),(1461,869294244891959444),(1462,2398355985748178763798),(1463,38386973832963681350451225),(1464,972892981387763859),(1465,2109625634075198725154377962881032),(1466,9445881521098660233422),(1467,4685936901222134317088),(1468,981897982155882520),(1469,8633891475896837357725),(1470,1144052858851360960),(1471,38387453479834794720493599),(1472,262470492037476332790507159556),(1473,963817602948472855),(1474,127008022773895),(1475,864795044384989340),(1476,633902378470239620021729198242),(1477,119687567288493311217205314),(1478,1148538315999994054),(1479,1071984270166999166),(1480,1148548762434330850),(1481,17181630617),(1482,193520556818524),(1484,17114603736),(1485,16980385945),(1486,9445872500154839007380),(1487,126457663250569),(1488,1396163717401862169),(1489,17114603673),(1490,7268773850052505419816),(1491,17114529985),(1492,2398346975798534316054),(1493,7969817696441138839687),(1494,3579091739247999451158),(1495,554658800159247563837660037256),(1496,1860034479021023257),(1497,8191327264458147291289),(1498,1148557009173881022),(1499,1950072384023330824),(1500,16980312257),(1501,227056064118871),(1502,7969961814377993674887),(1503,126458804101254),(1504,8486475169637499846790),(1505,1071983720075411495),(1506,1720444883556876350),(1507,14093884486098132410399),(1508,33249297399069380650074144),(1509,972865490711117959),(1510,77681453772978409201369223),(1511,972865490979594390),(1512,9335043396581295693972),(1513,1855536379099578448),(1514,1071984270166999137),(1515,12986944724889504325663),(1516,15839584452),(1517,15503040581),(1518,12148162693),(1519,118761685827734),(1520,815243901531111464),(1521,127006882062471),(1522,1724939137402593318),(1523,8486358058452854882472),(1524,140204712665245),(1525,15973802081),(1526,16980304065),(1527,633902377769191259588846256290),(1528,1148555358832697534),(1529,123709823836308),(1530,227054990180374),(1531,117661570228361),(1532,1855540226450571272),(1533,1153060608667295932),(1534,38387453493361538668937248),(1535,188031454339094),(1536,100617462063261),(1537,972880885753053337),(1538,972895730301067399),(1539,4612122917624860639254),(1540,257520847020840731086673985561),(1541,1540278906014588953),(1542,137454457340082),(1543,120960776290437),(1544,819738155108319257),(1545,12986944727638283100185),(1546,887312492832915590),(1547,554659404806624811889342906504),(1548,10330415389651731947542),(1549,10330613566177009647636),(1551,633901773896631326170330546338),(1552,15503056993),(1553,14094352873653518712894),(1554,1761385),(1555,10330415389101976133654),(1556,1013430876531761305),(1557,972865490711109768),(1558,1035949974583173326),(1559,8560239617486827618436),(1560,9445872506202152771741),(1561,9408979025751315062941),(1562,1540282755446136851),(1563,2535571103424878000936832075251758),(1564,29318849481637754872971284),(1565,140204712624301),(1566,1950094376806252576),(1567,1396172513494884393),(1568,17181638825),(1569,28412966809682178847457300),(1570,972895731106570390),(1572,120960708747417),(1573,140204712902846),(1574,139103322128532),(1575,118761350340756),(1576,17114661057),(1578,37781330218940160975044630),(1579,12986944728738600329247),(1580,11806208975237504303121),(1581,127558450086081),(1582,140203303641304),(1583,17181712537),(1584,972865490711019653),(1585,15101075609),(1586,17181761752),(1587,3800421130838347161622),(1588,1585389670891126816),(1589,1040432131183288470),(1590,999917878962176135),(1591,16980386007),(1592,11806353092075787255839),(1593,14899929223),(1594,2547999),(1595,972895731106242695),(1596,8744680027829260558468),(1597,2097321),(1598,140753394925765),(1599,1261025489527685137),(1600,14093884482798926438455),(1601,1384601),(1602,11806353092076257116189),(1603,77682818935626505307496596),(1604,139102650605721),(1605,12101532543345400348740),(1606,11806208974138932191257),(1607,968373436022988947),(1608,120960775782547),(1609,127558852575396),(1610,1153060608667254995),(1611,1396185707835744278),(1612,138554371571901),(1613,999919528296767623),(1614,9445881521098123239623),(1615,15503917225),(1616,2695489),(1617,16040902799),(1618,99517749035161),(1620,69521425955105635693084806),(1621,999919528296767638),(1622,1540300898059345942),(1623,8560329682331811217544),(1625,1950094376806195232),(1626,38386973832963681350451231),(1627,1860047126223708247),(1628,1139534415280136325),(1629,8191327264456335212694),(1630,11437553339481809412137),(1631,227056064061462),(1632,2535563670948496279326200072478766),(1634,1540287703248461831),(1635,11806353092076257017881),(1638,10920940892388331913241),(1639,572013784035213344),(1640,572013784035156000)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2544196,get4 s2544196 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2544196 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x203c166818b0f19 0x25744af42cd813a 0xb345d187508acb 0x15922c0c32b107a) (w 0x137c3c645658752 0x9322f4c8450aca 0x1a7a126c21903e2 0x9940a48a7d177a)) (q (w 0x19fc12687fd0232 0x9244af81810e2e 0x1f4c04e880f0522 0x16ec0958553108a) (w 0x20f416687510916 0x2762c088510656 0xf6c04e84c91859 0x1d44245812b0aa6))) (q (q (w 0x276195883d059a 0x214404e85e91065 0x27609585530b02 0x88a095c34116e5) (w 0x33c61f42499166 0x223448e836c819f 0x14e02983b8849b 0x17aa166cadf0d05)) (q (w 0x2b9a195c4d50b0e 0x1b41e543db804e 0x1606148836c8797 0x13e427e849d0839) (w 0x3ec082862e8b0f 0x1a7e2c286828bd3 0x1b9e183828d06d9 0xe32397c8a112bd)))) (q (q (q (w 0x129450c438d8346 0x41c02082d48ea3 0x1e3624d89a28ee3 0x1f4e1a1833b0d09) (w 0x18f23f4c0310295 0x434313463d81da 0x203e0d48bce8ffb 0x13fa419c1a518b1)) (q (w 0x99c0fe483d8936 0x7f2133c21f0446 0x6c43c441fd846e 0x87c3de8220908b) (w 0x1d4c45e87548f7b 0x1704619484d8e7e 0x2266107854290a3 0xd4c1ab81c7049d))) (q (q (w 0x22ce04e82dd05be 0x88a45ec01d1645 0xaea46cc01d004a 0x221a46dc1cf05fe) (w 0x1e8448d4887839e 0x1a0a489c09d06b2 0x1e3a143c28b050e 0xd64580428b89a6)) (q (w 0x7240e382da923b 0x73c18582ba926f 0x116e084845a8617 0x1b0a4a9c3590c0d) (w 0x424169495d822a 0x287e2b981e89433 0x219a555c2910b45 0x2741274867813a))))) (q (q (q (q (w 0x25f604e897c849f 0xdfa383c09d0e0d 0x27418d437f813a 0x278604e89e08637) (w 0x277a4abc09d12ad 0x27452d49df813a 0x29c604e8a7094b7 0x246a48ac09d1229)) (q (w 0x274564491b813a 0x5de04e81769593 0x2aca55dc09d1575 0x2743f94ab3813a) (w 0x3e04e800e8fe7 0xa7a483c09d120d 0x27400a429f813a 0x6604e8018802b))) (q (q (w 0x2dea3dbc09d0f6d 0x2741bb4b01813a 0x2c8e04e8bee86ef 0x307a201c09d0805) (w 0x2745c44b3f813a 0x1d9e04e876696c3 0x27324e1c09d1385 0x2b4087409d813a)) (q (w 0x3c37e410f8072 0x2dee19e8684939b 0x1b0a542ca850d91 0xc7c3ba4b898032) (w 0x6400a89cc972f 0xe2c14d8866939b 0x714162429b870a 0x3d40a24bcf8392)))) (q (q (q (w 0x4c0e38a8497df 0x2a1600b81c9001a 0x307600780190d79 0x307e43387670711) (w 0x2e22619c5551925 0x1a125c4c00f002a 0x1d72623c2f905fe 0xda42d14c538612)) (q (w 0x248e491875686d3 0x324e3ab81a70e39 0x30ca653c1dd138d 0x21f416f4c3383ba) (w 0x2784480487d838e 0x307a480c35f1236 0x185414d83130646 0xc8e0808c268537))) (q (q (w 0x1d0a1bbca8506ed 0x2ae452e4615909a 0x6400a801a909b 0x9742f24a5d801e) (w 0x1d0c07a884c983f 0x1df2426c0f51572 0x3ac3714ab98202 0x23e2658c73501b6)) (q (w 0x25743ff48f98552 0x330e1588c6a92bb 0x162c137833d05a1 0x162e00a8c1c84df) (w 0x7ea1a9c353049d 0x1ee450c826d84da 0x332605986fc983b 0x1b521a9c35706a5)))))) (q (q (q (q (q (w 0x1e62665c9db14c2 0x150a669c1c5129a 0x33562ab830d861a 0x168266bca610a81) (w 0x2e6c3614cd993c6 0x2a6266dc1150222 0x337615489f11166 0x337e16181771429)) (q (w 0x22ea3adc75b0f41 0x2fdc11948bb8c1a 0x233413f8a6099c3 0x16b417085571112) (w 0x155c2dc4ce385be 0x17ac61087e499cb 0x76450645eb92be 0x18de31b8c0a99cf))) (q (q (w 0x42c26981931759 0x33ae2b9824e99d3 0x33b62ab858f1721 0x33be03c80750d85) (w 0x33c629283f70af1 0x1aac3804cf38a4e 0x2ede5db86d299eb 0xb2415581d7049d)) (q (w 0x33e64f08cf78586 0x212267dc7710269 0x302a67ec80b0c26 0x6345d64cff874a) (w 0x15a62b48c369a03 0x6261bca8919a9 0xdca681c4ad0976 0x134c6804d0599ea)))) (q (q (q (w 0x341e30b8c7a9a03 0xa54503ca070269 0xa241b94d0980d2 0x22fe45f8a669a17) (w 0xf225a2cb450269 0x67c6844d0d93fa 0x32fe65f86529a13 0x1ed2687c2ab049d)) (q (w 0x81c66a47a38f46 0x276c02b85191a23 0xb842fe88889a27 0x315a2fec20718d6) (w 0x297c1ca4d1589a6 0x17f62ab85fc9a2f 0x8d41188273042d 0x346e5dd86d89a33))) (q (q (w 0x14aa68ec4d317ae 0xcfc44e452b89a6 0x1554657489d89a6 0xea45fa8bf8995f) (w 0x2f6e5ed859a97f3 0x2faa68fc4d10ac9 0x10ac27f4d219696 0x1a414a83d49a47)) (q (w 0x62c0984d25833e 0xa6e0d8829a9a4f 0x2e02694c6711715 0xdd21d6c3af075a) (w 0xce45bd43af851a 0x2e061a28bc496f7 0x267a695ca6117d5 0x4046934d2d85ee))))) (q (q (q (q (w 0x34be2ac89209a4f 0x278e2cd89e309f9 0x221a5a5cb4b17a9 0x9d4483488783a2) (w 0x7ac1d289aa9a63 0x219a699c5410a7e 0x104456e41bf837e 0x248269ac5c10c0a)) (q (w 0x347c3f24d378aa6 0x4fe09f82109a73 0x202a69dc6fb14c9 0x6343c94d3d9a3e) (w 0x7ac5244d3f8202 0x2edc3da4d41874a 0x350e30c8a56976f 0x2f9a5dbc06d176d))) (q (q (w 0x34fa6a2c2db0c52 0x123c4e64d3f89a6 0x34862688d209a8f 0x16e26a4c27d0b29) (w 0x287c29348ab9156 0x1d9c1194a1f8a46 0x163c5da4767924a 0x15026a5c1bf1592)) (q (w 0x9dc2ca4d4d8b1e 0x354666b85429a9f 0x354e08384d11145 0x1e4a6aac8c705a9) (w 0x41c4514d5781ea 0x1c2e38582ba9147 0x3536127809d1a99 0x1daa6acc9210ea9)))) (q (q (q (w 0xea44aa4d5b832a 0x2d2e2d28b4a92ab 0x33aa6aec5951451 0x13142ee4ceb8b8a) (w 0x2fac3a644c58ae2 0x23926afc57b0afa 0x2f122d2c5dd0b4a 0x30fa4b8cc3f12e2)) (q (w 0x26c1b94d618ca2 0x9c4350821b0126 0x251434c887b0cf6 0x311c323858503da) (w 0xd04148862d0c4e 0x351c2f040938572 0xbdc6258d3506f6 0x17046638375066e))) (q (q (w 0x17409a409b8346 0x68c0368b6683db 0x9c60d18a008437 0x179215cc1af0151) (w 0xc6e18d85e119d6 0xcc2323cd351ab9 0x6541ea433185d2 0x307c50643d580da)) (q (w 0x29244244a018ae6 0x18cc1d283a903d6 0x307e14881a304e2 0x106c200858314d5) (w 0x160e1cd8a1e8837 0x194a535c289188d 0x23445eb4ceb9762 0x26e4565496392c6))))))) (q (q (q (q (q (q (w 0x295a46cc01d11b2 0x163c36549b98c2e 0x89e2bf82269a8f 0x56a469c8d306e9) (w 0x11f451b4495892a 0x2ab61548aac946f 0x30b265cc4791971 0x72443e4c2d88f6)) (q (w 0xdde165837690fb 0x33da67ccbcf19f1 0x156c2b44cf796c6 0xe461c883ac8ab7) (w 0x337a113c55d044d 0xc60e43ad979e 0x15a619688fa8007 0x3bc16484c317a1))) (q (q (w 0x185c5194bd1865a 0x337e0808d00983b 0x21f23cdc06d0f35 0xb2c669893b0272) (w 0x2aec61d891a8273 0x115c54f8be70272 0x4e615482b70c1a 0x52a43ec9770ca5)) (q (w 0x347c3a64a9f834e 0x159426f87889877 0x22944aa878a99a7 0x3576216858a9a03) (w 0x2e026b1cd1f0f9d 0x20c1f64d6589be 0xb445a985348107 0x153410e43ed83e2)))) (q (q (q (w 0x2d4e0ca81308a6b 0x359e0ce81a30e69 0x19e033819f140d 0x1fdc503c8a50f11) (w 0x16345c84d699082 0x18da6b5c5190aa6 0x15446b6c1f10752 0x35c645287369adf)) (q (w 0x2a8a54ac1f11529 0x237422c45858b0a 0x62c26f834506e6 0x2ec435048dd8202) (w 0x287467d4d73998e 0x1a843528cfb90f6 0x35de2a489209aeb 0x17c26bcc65d18fd))) (q (q (w 0x16b42bd82e3066e 0xe9407a85430a8a 0x21c4450887508b2 0x643c2487589a2) (w 0x16b41578d4c9af7 0x3536103891b05b6 0x1a12665c27f1995 0x1e4a2c2c7d30b0a)) (q (w 0xbfc2c24d7d81f6 0x1f3217cca6b05f2 0x350431945859326 0x35fe14881a304e2) (w 0x149c5a8c3a516a1 0x7ac0e689fd1492 0x4dc3198b270cb2 0x154403685530a32))))) (q (q (q (q (w 0x36040c587889b03 0x154c6bf89930522 0x360621c89869aff 0x1f5c42c88c109f9) (w 0x162a42cc1a308a6 0x162a460c4af097e 0x28042b8824f1b02 0x35ac30688c10bba)) (q (w 0x109442c85c11a8e 0x154c2c28bd50af6 0x14646bf87950f86 0x21665eb87368bbb) (w 0x15ec2d086ff119e 0x2fac1488551084a 0x1cf42a989930e96 0x336427e45dd8bba))) (q (q (w 0x27ae06e89ea9183 0x4c266cc3591a69 0x40427e8d7f90b6 0x360e3bd8d8189a6) (w 0x360c6c2c18d0ef5 0x360e60e87cd084a 0x22dc26889f916cd 0x1734036842514ae)) (q (w 0x27d42a988ab1b06 0x30c26c1c5dd0aa6 0x6b45384c318986 0x352e6a588ae94e3) (w 0x360c6c3cd430e85 0x10945b345dd8bba 0xdc2284d8380da 0x362e1d186391b13)))) (q (q (q (w 0xe1e1c38299120d 0x227a047c06d011d 0xb7a3e4c5c10f92 0x93a44fc1c9038e) (w 0x29ac1b94907841a 0x5e2535c7d306de 0x1dea6c6c08701da 0x34c41c54d8f9a4e)) (q (w 0x17f4671438b870a 0x15c4664ce3840e 0x338a688c5571a22 0x34c667284531a26) (w 0x9d41274d918bba 0x29ac17c83ae9b27 0x1b9403186ab0c5a 0x68c21284fd16ce))) (q (q (w 0x35f43fd86ed020a 0x1e4c40084d10346 0x3394306880109a2 0x1f643fb87ef0346) (w 0x339217cc5dd1b22 0x343432c43af8c2e 0x17741d782f88f27 0x2d9e30c8ce485f3)) (q (w 0xbe249ac4251269 0x1f4a17cc5dd16ce 0xe5446647d3851a 0x332c36a4d0d8732) (w 0xbec18286848dab 0xdbc3e98374860b 0x1a1411b8c468d0b 0x1f4e316868594d6)))))) (q (q (q (q (q (w 0x1d0c212870f0e6d 0x24845b3874b0eaa 0x177417c8557075e 0x177606e86fc85f3) (w 0x17b42bd85191a65 0xd0434e87170aae 0x24c2535c107192e 0x27e44044931820e)) (q (w 0x29ae083813114d6 0x21c464b8cad1011 0xebc535865310f6 0x1e22535c2f9020e) (w 0x311e0838d271836 0x2ffe4208bff1895 0x13fc1d583e90789 0x23dc338841f03f6))) (q (q (w 0xf1626584cf0d06 0xbfc15d825106e9 0x1dc41e2845884a3 0x1bb4341867103f6) (w 0x266a17fc1070596 0x213c62583c58992 0x14b40d1825105fe 0xce419b810705aa)) (q (w 0x41c5ff8ba1067a 0x1b9417fcba1066e 0x21ec43889fd0d52 0x196432d865d122e) (w 0x86462386550ca6 0x311e17c8a6b075e 0x2e8419b83c50c0d 0x194c32e887b0dca)))) (q (q (q (w 0x204c2e089f90262 0xebc62388b71012 0xbe408385cd14d6 0x11e0238c0a875f) (w 0x194c498c4d11261 0xebe5b383ae94d7 0x89619f818b0449 0x2b72605c1071871)) (q (w 0x18346058337078a 0x197449886e50fda 0x1f8c0d18c1b0ca6 0x155c5b389930fb6) (w 0xebe17c8107075e 0x2e8464b833717fd 0x41c329887b10e2 0x307a1e2c7cd0f36))) (q (q (w 0x245c17f85531242 0x19644fe88710caa 0x1974372865b0d52 0x306c329887b192e) (w 0xbe44dc83c5020e 0x35044e942ff875e 0x196443d89fd05aa 0x2024083879b0ca6)) (q (w 0xbe44dc82ff0f8a 0x154c2c242ff875e 0x31921e2c4f50f36 0x33fc5244585890a) (w 0x21ec16a81eb10e2 0xf1417c81070ca6 0x228a1e2c3af05f2 0xc9c2618387066e))))) (q (q (q (q (w 0x6040cb87230eba 0x41c099813100d2 0x186453584d10f2a 0x4c442d89a280d3) (w 0x352c3ae849b032e 0x1f3403487d717d2 0x160a034c1070f2a 0x26b42a883c70012)) (q (w 0x29242a083a5081a 0xe1e0f585190aa6 0x196443d89fd05aa 0x1a43cd806d0ca6) (w 0xbe41d7810708a6 0x32b2034c3c505fe 0x1aa404d42ff90e2 0x306c3f6865b0c1a))) (q (q (w 0x307414887e316de 0x1a43e081070fb6 0x161204dc2f9075e 0x350422e43c58c32) (w 0xf143f189cb12ee 0x26c3cd865310e2 0x41c1d780690f82 0x19c4001406985f2)) (q (w 0x308a04dc6830c5a 0x29221d7c34109a2 0x7ac3888959146a 0xebc38b869d128a) (w 0x1a44dc874b0e86 0x34843a542f985f2 0x16921d7c0691372 0x166c24d85671402)))) (q (q (q (w 0x15ec21285511186 0x233c28c855317d6 0xebc38987150df6 0xbe45b386190e7a) (w 0xbe603489b90e96 0x1a417c85531ab1 0x5400c839280d3 0xbe61d1839f07c2)) (q (w 0x32c096805d0fa5 0x81c43a405d818a 0xf160368a1a875f 0x32c08281270fa5) (w 0x15c1704583818a 0x17c1d588688b0b 0x1e6e0d8838a8b4b 0x18841f486af0739))) (q (q (w 0x7b608281ec8fa7 0x242dc1050b49 0x186c3cd4001839e 0x14e43c4461b864e) (w 0x155c4c988ab0f37 0x21d64388cad1142 0x228e2ab8ce30b71 0x22ae35488cf1335)) (q (w 0x1fbc3fb858309a2 0x49c45186ed0ff6 0x264c5b3887501ea 0x344c45148758aae) (w 0x25162ab89930fee 0x1fbc500c1a31335 0x1b644a284d11a62 0x2d9c034845310ea)))))))) (q (q (q (q (q (q (q (w 0x90e121822290eb 0x196432d867b0d52 0x26e43cd4945826a 0xe1c35c479b9142) (w 0x19d4359805d0f9a 0x1f34148879b0d42 0x26e440c883b1012 0x17643a806908a6)) (q (w 0x160a1c3c2911289 0x13443e387c51156 0x1aac2c1479b824e 0x2cd427e838f0dca) (w 0x49c09484d1084a 0x13444508b190aa2 0x99c2a98996871f 0x1b941cd867f139e))) (q (q (w 0x154433784fd166a 0x1d8c31284c3084a 0x14b43cd838f1006 0x31406580c90182) (w 0x41426888a11632 0x49e17f81270252 0x1f4a133c6d91401 0x274c56588c30756)) (q (w 0x1b64359806d0aa2 0x32c13388030f8a 0x1a409384d1018a 0x1766a1805d10ea) (w 0x17408388650f11 0x27ec27e41279372 0x24c436c8b67084a 0xa1c111426789a2)))) (q (q (q (w 0x225c34e8349110e 0xeac22c86270da6 0x1b42a8838f93a6 0xbfc3e286750d66) (w 0x1bb406280cb101a 0x41c33c84d10596 0x1acc1c7458384ce 0xb2c37681070cea)) (q (w 0x24c4036855109a2 0xc6a1c7c75d0ede 0xbe42a885910f2a 0x13f40968acb17d6) (w 0xe6c49886b30db2 0x17842d385c3089e 0x10941c784c3064e 0x31406580c90182))) (q (q (w 0x160c30c826709a2 0x17602e8069024e 0x9c093c5510795 0x4144518ae70f82) (w 0x1b744b3893501ea 0x13443ee842509fa 0x1864193838a820b 0x4140c081a30fb6)) (q (w 0x1f8c3cc875f0986 0x2ae417f41059372 0x134421284fd0db2 0x26e43f18105032e) (w 0x1f8c35b8934820b 0x4143ec81071372 0x202ec05d00d2 0xe1a000c2cb0dda))))) (q (q (q (q (w 0x28aa082c06d0aa2 0xffc552412d820e 0x4d427e8a210086 0x63443684db0632) (w 0x20a40ed87910202 0x90a133c453109e 0x13f2121c6ab0cfe 0x1aec37289d308aa)) (q (w 0x68c14881050486 0x4162a8806d084a 0x4d403689db0fad 0x232437283a50cba) (w 0x40422981db09fa 0x21042128791031a 0x99a121c05d1372 0x99e32d898b119e))) (q (q (w 0x189c14385510b45 0x10942d287d70ace 0x22dc4098ce51862 0x1bfc5d0879d068e) (w 0x1e440c682670d36 0x90c400810703b6 0x210442788290eea 0x32402e85cd08a6)) (q (w 0x1a44dc80c50196 0x90e5b28134818b 0x99e1e783d309dd 0x2732062cd370189) (w 0x1f0217fc4af097e 0x19743068ce51296 0x1fb421284fd0dca 0x1df4269818d0202)))) (q (q (q (w 0x3144dc87e300ba 0xd401880a280bb 0x188432580d08637 0x15b434f40d18072) (w 0xa1c21085a30b42 0x2bac58942878d7e 0x21621a3ca2109fa 0x2d9c1d787430db2)) (q (w 0x26e43a584250aae 0x117402289bc870f 0x1162030c3ab00c2 0x9c46c410f821e) (w 0x18408740278aa2 0x10944b184d110e2 0x2bc2030c291004e 0x109403086f71abe))) (q (q (w 0xe1c39e8d870aa2 0x1d5416589b90e96 0x1cda030c05d00d2 0x2d9c3a186790216) (w 0x1d044dc874b0eaa 0x24c0ce88d4821f 0x106c08680ad01a2 0xd0433c8cb5004e)) (q (w 0x109426880390522 0x154c5a540938aa2 0x186426183270bc2 0x17c41a48286815b) (w 0x1b7c37d8d5f1362 0xe40af88c3050f 0xe1e2a884d10e9e 0x189c1c3828709f9)))))) (q (q (q (q (q (w 0x1094268874f0072 0x25da143c0cd0aa2 0x1cd4143810d03de 0x22842008c35015a) (w 0x24c3a184d110e2 0x2b63a789b90e96 0x30c42b38d5f0b35 0x230c27e815f0e6a)) (q (w 0x186405686d90dee 0x1cf42a880930e86 0x1d54268874f021e 0x1d044dc874b084a) (w 0x17439f806900c2 0x109414888d280bb 0x17669b805c80c3 0x1a614882950e45))) (q (q (w 0x1e02049c1111985 0xa4c11040ad89be 0xfbc2048014821f 0x88c33b82ba82bf) (w 0x5240a2805b0182 0xa1e2a9863483df 0x10e4224438780ba 0x25da1d7c4af071f)) (q (w 0x8c0e943ef83e2 0x100643d879c83a7 0x16c222ac4891771 0x2bc0bd44598872) (w 0x42c0838736815f 0x15b663d87c082f7 0xd822c1c51b08a1 0x113a1b0c23d0482)))) (q (q (q (w 0x3c00a839701e6 0x15c417c83e10032 0x16963c981368b43 0x192e3c8886b0ea9) (w 0xc04064870b026d 0x19e64d983c88cef 0x2bfa34fc4891881 0xc84160470b897e)) (q (w 0x18da160c1c50392 0x2cc079474f83e2 0x2ec43298a1a8edf 0x1e6e2d38b1a8f27) (w 0x2e723e9c3a91885 0xeba401c485096a 0x1e6a1d7c5c315a2 0x12d45fd85e10a36))) (q (q (w 0x168464a8b1a8f37 0xe5a2d0c4b505f2 0x169c262801507c2 0x168458d89eb0c7a) (w 0x264a1f0c4b505f2 0x349a2d0c4850f36 0x1f3a31ec33f19d6 0x1e4a3cdc5510a96)) (q (w 0x13a428a47938682 0x1db40cb874c901b 0x107c25184fe90b3 0x21d60c3877a90cb) (w 0x221e0c9819d0ead 0x1e62445c1971115 0x134c3bd489796c6 0xdbc1468b7a9157))))) (q (q (q (q (w 0x188435748c386ea 0x65c0c387368d5f 0x2356154879e91a7 0x13f427c849f0839) (w 0xd461a885f091b3 0x230c182833d1a15 0x4243fe49358d12 0xc1618288c28ffb)) (q (w 0xf241e180210739 0x1dfc48e8780928b 0x25143568b8a923b 0x18921f4c3c307d2) (w 0x84037863f08b6 0xea466283c30792 0x10242a240218072 0x24d2037c43116be))) (q (q (w 0x41c60c445b90ca 0x18fe19b89368a8b 0x1d3249ac4d30efd 0xea44ee494580ba) (w 0x14c62be853092c7 0x32da4bbc4c910ad 0x61439b49978afa 0xb0616087989363)) (q (w 0xc12324c3010c91 0xc160ca8b530d62 0x7e61d4877703f1 0x28b2056c0ad0ac9) (w 0x19bc33986250d62 0x1ac621c88908c4b 0x1192117c277045d 0x249c0fc4465850a)))) (q (q (q (w 0x41413841f990e2 0x6740d2871a9367 0x16c649814a9373 0x52c5e58ba493bb) (w 0x28862128b029403 0x17f62ab85fd0b71 0x28ae21b847b1219 0x2d5a516c05905c1)) (q (w 0x16e455d89c70a3a 0x28d623c846e8a3b 0x120c22b4a6b886e 0xcdc26485f0954b) (w 0x16255dc2e11976 0x3d4099401f803e 0x2b762a9853e95a3 0x23aa573c2f90891))) (q (q (w 0x2992475c2910a9a 0x62c2af4aeb8aa2 0x33d42cf455f867e 0x7240e585b095ff) (w 0x67c0c5871c9607 0x18a631482da833f 0x14642a381c7120d 0x1fe03f814a920f)) (q (w 0x2c4e20280150771 0x322a58cc06d165d 0x11a41dd4b2f8a96 0x4d400e81308777) (w 0x2d2e1a08b6c803b 0x2874574801d0c5d 0x2d8e35086a510f6 0x1041148c751521))))))) (q (q (q (q (q (q (w 0x7409a8007007e 0x100431e8653015e 0x2b7201fc10709a6 0x12cc22440af8a32) (w 0x313a31ec2f90453 0x2a3c31c4add8b5e 0x12741e64b6583ce 0x2e760778bf296df)) (q (w 0x11ba5d2c5af08dd 0x6a5f9c395072e 0x2ca624d84a51652 0xbdc18488e10585) (w 0xc0459d4bfb856e 0x2ffe2a985269677 0x834383827f0d01 0xc0c1b64707847a))) (q (q (w 0x27061d489c09817 0x48260cc2910499 0x1e46864c1f8166 0x24c10382310f5a) (w 0x32465f8b528127 0x308e4ef8cf68f5b 0x30e60e381cb0a85 0x311e27684eb1399)) (q (w 0x31d60e581c70a8d 0x28c2645c5b30df9 0x92c0e281c9047e 0x346403d82a69463) (w 0x714009823f045a 0x1eea153c245038e 0x15641534c938b66 0x28c464986fc854f)))) (q (q (q (w 0x3400b848308ae 0x154c6794c958026 0x72c0e2823f0b9a 0x5c53b86c8995b) (w 0x1e6253bc013001a 0x28c62e685b31462 0xa442be8d3b0d31 0x29fc35e86d7187e)) (q (w 0x4c00680170ab2 0x16f43d785490682 0x29dc3df848318de 0x71c6958a48996b) (w 0x32d43dd4cb7848a 0x5c3608c951462 0x24da518c013001a 0x3400b86c906c6))) (q (q (w 0xd8e12582450026 0x32560e281c91949 0xd8c165852d054d 0x33c35e4cb58bce) (w 0x179c1b18341196a 0x5c00680130d82 0x1eec4bb8978819f 0xea429b857b1816)) (q (w 0x21ec375898b0d42 0x1eac61f86990d36 0x1bf406786c51462 0xa442a681f1192a) (w 0x4c00680170d82 0x14de306864686c7 0x9141b183371926 0x1bf406786c50a5a))))) (q (q (q (q (w 0x3400b873b192a 0xa9c3ca43638026 0x1cec29682cb06c6 0xd8e3068820854f) (w 0x2702375c2910d79 0x32d60c9897789a6 0x3d441086110f5e 0xa9c364889f0f0a)) (q (w 0x1eac36080cf0d8a 0x5c00680131462 0x231466b40cf8e76 0x1eec24485531492) (w 0x71c06787b3195a 0x33e39d82450396 0x1b22153c4371605 0x4c1864a3185a6))) (q (q (w 0xa9a186c1cb038e 0x2efc23942a78b82 0x11f421b8119146e 0x2efe68f87ae946f) (w 0x26ae0f883a91355 0x18743df89730f5d 0x120c0678b93174e 0x262c44a49738e76)) (q (w 0x30fc4b9869b0f56 0x3400b86bd03e2 0x2e9c3df834f0026 0x225639d8489019e) (w 0x1a7c06786191925 0x1a7e3bc873b112a 0xee2016c4250059 0x318c0674895880a)))) (q (q (q (w 0x2b143d58bbf0e76 0x33c54287bf0e76 0x5c009800d0d92 0x32943cc469f8d3e) (w 0x1cec0e281c90d3e 0xbdc18188968d3f 0x72c0e28a3e92e7 0x29966828a64947f)) (q (w 0x28fe2928a3f0af1 0x19e402d85591249 0xd94067893b01ea 0x274c6508372924b) (w 0x299249dc1a30522 0x134c3bc46eb8dd6 0x1b1c15387be950b 0x4c0068017150a))) (q (q (w 0x2a1426b8778950b 0xe9449d86bc950b 0x5c2a085470aae 0x72c0e38013001a) (w 0x1baa2a3c365019e 0x3400b85490aae 0xd9406781a30026 0x23142308b028dd7)) (q (w 0xc3461c87bf0b82 0x151c2bd86eb0be2 0x215c15386c688c3 0x118436b8bc50f7e) (w 0x13f436c88711142 0x4c0068017150a 0xd9406781a3084a 0x1aac4b9836e854f)))))) (q (q (q (q (q (w 0xd9406781a30dca 0xb12230c2a70f76 0x71400981c916d2 0x26cc492879490af) (w 0x68c2128ba10752 0xe34350887b0a96 0xa9c3dd8365019e 0x27c5128b54924b)) (q (w 0x1a9450e89250d8e 0x13f4264849b071a 0x68c23089a3084a 0xa9c3dd8365019e) (w 0xe360098017001a 0x12941c688570f31 0x33c0d184611346 0xa9e15387bb06ca))) (q (q (w 0x269c21b889314c1 0x15ec375830d1872 0x72415387b30a8e 0x269a153c2450396) (w 0x72c0e48bd51126 0x2f5461c8a61086e 0xa9a0e4c2450396 0xcfc3bc438d8c7e)) (q (w 0x3400b838d0d92 0xc32153c2a70026 0x274c35e438d8aa6 0x150463a8557074a) (w 0x17c45e2857b0f66 0x1b6436e88a112ce 0x29dc371818d09fa 0xcdc21281cb038e)))) (q (q (q (w 0x8fc48987bf09ae 0x1b2415389370f0a 0x118600b8013001a 0x1eac2b28cb70f65) (w 0x1efc3c284d708c2 0x8fc36489371226 0xa9c009800d002e 0x29246b589ac88c3)) (q (w 0x151e0e38013196e 0x1c0c3ca82a10f2d 0xea44e081a10e9e 0x151c36b854b0d3e) (w 0x714009800d002e 0x118415387a1038e 0x8fc51f42a188a6 0x151a11fc1cb038a))) (q (q (w 0x41c34f87b308a6 0x1a7a150c4610542 0x1b5c35e8acb00da 0x15242a985590736) (w 0x17442b3823f0a52 0x1b6c36e888512ce 0x1eec17b84a509ee 0x1e64160875b112e)) (q (w 0x714009800d002e 0xa9c3d084250396 0x7c45958778838b 0x154c2ac86d70d7a) (w 0x4c0068017047e 0x1efc19b85368583 0x292436b872f187e 0x3400b89d3074a))))) (q (q (q (q (w 0x14de12281c70026 0x186429b8c7b0f29 0x1b7434e89670582 0x109427b86e50db2) (w 0x14de23082a70f42 0x32dc2b388e90dad 0x186445785e50f7e 0x151e009800d002e)) (q (w 0x2b2c35d869d0581 0x10dc03684490736 0x8fc2ac86bd08f6 0xa9c3d084250a8e) (w 0x3415086c708c2 0xb0624d8013002e 0x2d522a3cc930389 0xb042a3832701e6))) (q (q (w 0x1b1c15387a10936 0x4c00b800d0542 0x14dc09281c5056e 0x120c53f87b2838b) (w 0x1eca153c73b0d3e 0x7142a4854b0392 0x3415086c7054e 0x27a0e2c013002e)) (q (w 0x4c00b82a71822 0x4c00680170d8e 0x71426484610596 0x1af46b6869e8393) (w 0x7242a985590dae 0x1184009800d002e 0x172a0e4c23f0a92 0x92c6168b0307b2)))) (q (q (q (w 0x2a140e442a1886e 0x15f432041c5838a 0x68c1488b268393 0xb0625b8450854f) (w 0x92c15084e10b95 0x28ca125c4371606 0x7143d782a18c3a 0x14de1a7897088c3)) (q (w 0x29242a08c5d14c1 0x72c0e3847f0aa6 0xe340e287af048a 0x72e2e38b74838f) (w 0x1ebc122c6111465 0x156c475438d838a 0xd0c20d854789b2 0x9341d485650676))) (q (q (w 0x92c3df87ab0afa 0x1af41488973071a 0x1eec11f85490ab2 0x1b040e287af0f4a) (w 0x5c0e386d708c2 0x1ebc60e8013001a 0x12dc5ce400d838a 0x71602081328027)) (q (w 0x341cb83951469 0x4642b086c8838f 0x2de4240847301ea 0x139c36287850316) (w 0xe541ee81c70992 0x341cb83d107ae 0xe542418472838f 0x2de449c800d072e))))))))) (q (q (q (q (q (q (q (q (w 0x71c5ae81a30326 0x341e883d707ba 0xd143c241c788a6 0x1e120e3c1c70d8a) (w 0x139c535423f8326 0xf740e3823f16ba 0x341e883d7072a 0x230c1838b7a838f)) (q (w 0xe542738a348497 0x2b6a1c6c00d072e 0x18344d344618c1a 0x1a8443d8a308ac3) (w 0x18fe07a830306de 0x17de2dd82a90bed 0xa444ab85590d79 0x268c37286ab06e6))) (q (q (w 0x2ca41e881c70732 0x2d74361800d0726 0xf741eb8461071a 0x11ca1c6c00d07a2) (w 0x199c327463f8c7e 0x18fc07a81190dc6 0x1bf4181847b08e6 0xe5c1ca8393071a)) (q (w 0x3423086c3038e 0xe3419f8784871b 0x1b2423d85f68c7f 0x341cb83950c7e) (w 0x312c36145f79916 0xe361c683370bee 0x1b0c1c6846708ad 0x11ec239438d8bee)))) (q (q (q (w 0x341cb8395071a 0x1b5c2bd80ae871b 0x22845c085f1015f 0x135c21284fd0db2) (w 0xd140e3800d072a 0x17de1c686c50f0a 0xa445bb80af1545 0x3432057c00d072a)) (q (w 0x2b5c35e463f8aae 0x11fc51a84c9015e 0x1e141a285f716ba 0xf441eb839507ba) (w 0x1b140e3800d072e 0xd3c36440af871a 0x71e22981191272 0x341cb839508e5))) (q (q (w 0x165a0e3c483038e 0xe362a1853f04fa 0xb0a2fbc47b0899 0xe32333c2a913be) (w 0xe541cc869f8aa6 0x1bae2f3800d07ae 0x1e14381c42507bd 0x1bac36b81c70dc6)) (q (w 0x2bc57d8a4f16ba 0x341e883dd07ae 0x17c461086d6838f 0x13f436c88a1178a) (w 0x1e1426b818d084a 0x17c60e381190dc6 0x13d42f884f108ed 0xf5c2f38397072a))))) (q (q (q (q (w 0x2d722f8c00d07ba 0x2bc57d85f1149e 0x341e883dd07ae 0x1bae3d385ee8be3) (w 0x11fc264847301ea 0x341cb8395146a 0x71e2f886c9038e 0x13c2397c69f0dad)) (q (w 0xf741eb81c70bce 0x120c08f41c7801a 0xe540e3847717e6 0x71e00685f1072e) (w 0xf441c9839912ad 0x15e42944477801a 0x17c661986bc89e3 0x1b143adc61315b5))) (q (q (w 0xf5c0578afb038e 0x1e8600683d107ba 0x11223d2c5530421 0x2da422747a7896e) (w 0x1b5a3d9c49b094a 0xe4c2a585510be2 0x22fc16a45f1801a 0x1b045ae81070f66)) (q (w 0x314437786e30d86 0x1b240f586351242 0x18fc66a8557071a 0xe5c1ca83930732) (w 0xf441eb87a11662 0x11da31fc00d07ba 0x15644ab44778ab2 0x18342648b748d83)))) (q (q (q (w 0x65c36289c10b82 0x2f445ae801b1a3e 0x1b5c0838477183a 0xe5c23586e30c7e) (w 0xf5c3d08b310726 0x11de00683dd07a2 0x10944b5805b06fd 0x2bec5a38a5c86ff)) (q (w 0xdfc0d186ef832e 0x1b143cf86c30f66 0x1b5c1d483991a3e 0x17c423586e30c7e) (w 0x1e845988393072e 0x341ee83d107ae 0xdfe23b86c90552 0x2d7423bc48515ad))) (q (q (w 0xf741e883d706fe 0x91c5f3437f801a 0x2e642d885f90b96 0x35b436482a90b76) (w 0x17e635e83990a5a 0x2c6c2fc8a7f0dad 0x1b8c1bf85f1090a 0x2cc41c9839708d6)) (q (w 0xf741e883d70f42 0xe643d245f9801a 0x18fe006837f072a 0x27c41238a9d120d) (w 0xaa452e8b691602 0x268c2ea844e8f3f 0x5742e687b3098e 0x235434f45d5832e)))))) (q (q (q (q (q (w 0x1a7c2ea86c28d3f 0xe541cc863f0f3e 0x1b8c1bf86bd00da 0x2d741c9839708d6) (w 0xf741e883d70bf2 0x299c37745d5801a 0x1b7c36187b31346 0x1b1436489fd0272)) (q (w 0xea468f874f0792 0x2d7421285d50dae 0x11ac371806d0bf2 0x1e8459883970726) (w 0x341ee83d107ae 0x4e61bf86bd0be2 0x1b021bfc1e909e1 0xf441c983990b9a))) (q (q (w 0x155c31a44f1801a 0x34bc36245d580ba 0x1b5c60e8b5d1a3e 0x1e8459881390baa) (w 0x341ee83d107ae 0x1b0a278c4f10d86 0xe4c2428b1b0b66 0x4e437e800d072e)) (q (w 0x1b1468f872e8bab 0x1e8459883950732 0xf441eb85d516ba 0x23d22f8c00d07ba) (w 0x184c56645f98912 0x1b2457d835905b6 0x17e4371874f1366 0x1b5c2ca82130752)))) (q (q (q (w 0x255c1bf8553047a 0xe5c1c983990b9a 0x2cc42ea8b5d0aa2 0x13c435e85f10f42) (w 0xf5c1e881390dfa 0x2dd21bfc00d07ba 0x183450f855309de 0x17c41bf86c30b82)) (q (w 0xe6409c84f10baa 0xf741eb87a10726 0x121c160437f801a 0xf462728c6c8733) (w 0x4da1eec4e118d9 0x11621edc13507b6 0xd6c19944598b8e 0xc12277c2e9047a))) (q (q (w 0x8aa182c6ab0cba 0x7f40ea422b840a 0x1884316866b0ce6 0x114012810701f6) (w 0x195c1118137026a 0x96148855100da 0x1b1a0eac0e70899 0x23e206bc0d701ca)) (q (w 0x45436341fd822a 0x1c436344f18222 0x1e436345d580ee 0x1c24572407580ea) (w 0x29e416445f18ba2 0x18fe0d28a048bf3 0x19ce0018d291869 0x1a7e2288c7d1135))))) (q (q (q (q (w 0x208431a851f190d 0x17e42de46c18912 0x1b5e49f86c98b5e 0x143430f46ef8912) (w 0x10ec3628bcb0702 0x76c43c47098912 0x147c2de472f81ea 0x79c384846b0e9f)) (q (w 0x1bbc41086c10912 0x1bbe3a784508d83 0x1fb447884890d82 0x18c02f81f88d83) (w 0x1c26252877483f3 0x1fb23cfc0731259 0xc7c38447a183ba 0x13fc5728813116e))) (q (q (w 0x1b9432d86a905ee 0x109408381350cba 0x11ec420883700da 0x1f5c53f8a57090a) (w 0x2b044df86c48e13 0x2c0412783ad05de 0x14645f58a9d0cce 0x1efc15e825d03ce)) (q (w 0x1d543848801057e 0x2b941488248857b 0x210430e88130aa2 0xbdc0e68a57057a) (w 0x9263eb875500da 0x65428f82c10ee9 0x187424288130b7a 0x65c5cb8812857b)))) (q (q (q (w 0xaf451942c18346 0x92415ec2c11082 0xaf2124c2bf0eaa 0x1c3466642bd857e) (w 0x2b9414882c18d4a 0x16ec30e88130a9a 0x1f5c3aa81cd090a 0x20dc66f8790875b)) (q (w 0x113422884370936 0xeb43a788410eaa 0xbdc15f8755057a 0x11ec3258836857f) (w 0xeb442087d7057e 0x9244248755057a 0x2d64111424985ee 0xafe25084fe857b))) (q (q (w 0x1b412143ad883e 0x1f5c080818d0487 0x1e440ed8841084a 0x121423d8841106e) (w 0x1b24161441f8eaa 0x35bc53f88488ccf 0x13246c146c98fae 0x17e436280c118e6)) (q (w 0x20dc346843703ce 0x2bb4409470991fa 0x1b421282a71b02 0x30456085490fae) (w 0x27b42de82c30d8a 0x1c2436488010552 0x107c3eb8755039a 0x1b043d0824911fa))))))) (q (q (q (q (q (q (w 0x3bc33346c98fda 0x1d5436481970eea 0x1b043d08249083e 0x3bc56146c98fda) (w 0x204c0ca8775096e 0x62c3c847098542 0x1e9462d88128f4b 0x1b415e47098e12)) (q (w 0xdca3d2c549020e 0x1b1456083370582 0x152440987d713da 0xc243538ae48583) (w 0x3bc11187750cf6 0x20dc21b85f900da 0xa4416088010f4a 0x1f5c47e8c1d10a6))) (q (q (w 0x1c240e685491026 0x1b2442085bd0542 0x1d543d08249083e 0x19da124c7ed0d82) (w 0x28ec2dd42c1832a 0x130c51c441f890a 0x21ac57646778eea 0x154c11e884917ce)) (q (w 0x1b0616587d703d2 0x2124364c05d1471 0x65c50547099ade 0x214c26187750192) (w 0x1094036849b0b66 0x107c42087550fae 0xa9c4d285b68f43 0x2d5422480c10a3e)))) (q (q (q (w 0x154403681cd086e 0x1e9438488368f4b 0x107c42087a1056e 0x204a384c7550fae) (w 0xdc2d782a70d82 0x147c22884490182 0x1f5c2a8806d039a 0x41608282a68d83)) (q (w 0x210415b86c10b79 0x1122153c755083e 0xa9c41b84370e9e 0xa9e3d087091002) (w 0x2122360c03b1b11 0x9845ec864b8c96 0xadc01b844703d2 0x11ec41b841f1082))) (q (q (w 0xe945f147098fae 0x1b42a881048f43 0x11ec41b841f1082 0x1f5c3aa81cd1026) (w 0x1b9418c8790820b 0x3240cb81370cba 0x255a18cc75500da 0x19da3d2c5530a32)) (q (w 0x107c420849b0632 0x19de3eb847b106e 0x20dc3eb87a50c95 0x15445a247a588f6) (w 0x1ccc3c884270202 0x97c0bc8181035a 0x1e941cd89b704ba 0x1b423d88371082))))) (q (q (q (q (w 0x296a12fc7d70eaa 0x6b46c680ab0532 0xcc2b389490e66 0x30bc29183f3005e) (w 0x154442081cd0f7e 0x154c32540338fae 0xe7c22789cf0066 0x1d543eb825f079e)) (q (w 0xce23d88371082 0x1dd2055c4a50631 0xadc42980ab0066 0x20dc20f88410fae) (w 0x19dc082870908f6 0xcc02e864a8067 0x2104153847b106e 0xce3eb82b7083e))) (q (q (w 0x28e2055ca790d19 0x34543c8410588aa 0x2b9435488cf1026 0x187c26187750602) (w 0x60424d84f51026 0x52c21b8821106e 0xbc01d86c1089a 0x24f212fc48901ce)) (q (w 0x26f214cc8370e5e 0x140453c42a783e2 0x16c15388010c6a 0x1efc1d48299028e) (w 0x204c12f8a7f1092 0x20dc24487d7020a 0x245c3518ae4854f 0x38c3ba83010576)))) (q (q (q (w 0x60440987d70182 0xc6608281cd054e 0x112430f848f0e15 0x11cc04f851f0816) (w 0x12243d884370d1a 0x1dd418081ee8a03 0xa9c14c80e30522 0x29fc42481cd0a92)) (q (w 0x97c28083190912 0x41427a87d71026 0x97e24485bb0c6a 0xc0442989750ee9) (w 0x29e44c242998606 0x16cc42985df0b4e 0x12240e682bb0182 0x7a4130825d0532))) (q (q (w 0xa660828813056e 0x19ec153c2910a69 0x21240f882990d1e 0x12243eb81cd18ca) (w 0x299214cc1051026 0xa6218cc2910aa2 0x122430b84b50d82 0xa6651c825f1082)) (q (w 0x39c0178aaf0d81 0x11245238a688a03 0x7a449e81ef0a1a 0x147c18182910a02) (w 0x208431a88530a92 0xadc0e688011736 0x41440984890fae 0x302a082c25f1082)))))) (q (q (q (q (q (w 0xa6408241ef8522 0x41664180338066 0x97e26784191191 0x17da14cc4370bed) (w 0xde21b803b006e 0x40402e89771091 0x21043aa818b056e 0x2afc1e145358c2e)) (q (w 0x1b7432e89670262 0x152c21284fd0dca 0x11241cd8b550182 0x21222efc47b086e) (w 0x31dc26485df170a 0xdc4f586c518e6 0x14d441b847b086e 0x62c26186171082))) (q (q (w 0x25dc42045358eaa 0x40402e8849183a 0x62c29a8adb106e 0x31ea29ac755056e) (w 0xcc2e68535116e 0x2c5229ac791020a 0xde400e87a90696 0x14d451c434b9762)) (q (w 0x107e20f884086f3 0x27c31784c911b1 0x3dc07e8063106e 0x309c160832301ea) (w 0xaec348865b119e 0x734414884f0602 0x3de3c881830192 0x76c42481010fa5)))) (q (q (q (w 0x269456d8ce5106e 0x3dc3c881830192 0xde43ba8755083e 0xce1248033020a) (w 0x145425484b31625 0x104423740f78a26 0x104423a40fd8a7e 0x1b45a44105881a)) (q (w 0x17c02281348493 0x1304258800e808b 0xc8e1d88a508583 0xde605980b702dd) (w 0x2dc220fc49302b5 0x15ac2e845358876 0xf941ce430f861e 0xc240cc8374873b))) (q (q (w 0x15ae2708caa87cb 0x25b22efc51917fd 0x1dd22fbc19700da 0x12c4225464b81c6) (w 0xe6607183988cef 0x112a348c4890289 0x2e3a360c43b01be 0x2e6441f47098a32)) (q (w 0x3074429470b88ae 0x1cbe244870b1082 0x1fa23d2ca7f108d 0x1ec6607844d0a1a) (w 0x14c638886e90a61 0x15245408847178a 0x1cbc26f83450b7a 0x141a374cc1d0916))))) (q (q (q (q (w 0x141e245809f177a 0x22b43d9c6e90f1d 0x336c283883509ea 0x364361848b0b76) (w 0x20423e9cc1d01ce 0x13d460e81b70f66 0x29fc61f8846836f 0xdac3d9c6a110f6)) (q (w 0xd043a3828f0332 0x22b42dd436b8ee6 0x1f54398836b0fd3 0x38c3618cef00e2) (w 0x51453e80d911de 0x307424581b70292 0x1fa20dbc4f50e5e 0x6da42bc4f50916))) (q (q (w 0x1a3464b883501ea 0x17b438b85590d3a 0x122c64f88470afa 0x215c27a872f0682) (w 0x3d45d441b7983a 0x6d4038878f0292 0x6dc3ea836b0e62 0x1b0c3b988570e8e)) (q (w 0x36407388ef01c6 0x13d43978c1d0916 0xa443d9836c836f 0x112c018882a86d7) (w 0x12dc1cc8bcb0296 0x1d1c1b5436d8356 0xd04641836d0faa 0x13d4397848b036e)))) (q (q (q (w 0x24a20dbcc1d0f76 0x16c2258b3703d6 0x16ec34881470a1a 0xdae24585bd0a92) (w 0xdac08c86e91069 0x1cbc1a287d50522 0x1dcc3c7818509ea 0x6dc3ff87d306da)) (q (w 0xdae60e848b0f76 0x20d408c8507146d 0x1e3c1b58c9f0dd2 0x13d40db87ff0b76) (w 0x29d20dbcc1d0916 0x5145e583930172 0xdae2258a8b0a1a 0x2f2c28f850d08a1))) (q (q (w 0x16bc21d8397194a 0x24443d8436b86d6 0x208431a836b0a02 0x122c0db87eb11de) (w 0x13d43f48c1d0f76 0x63c62c41b78916 0x303c3b7856a86d7 0x10f425484790896)) (q (w 0x140641185f0872f 0x141e1e783d9098d 0x123c20383f11399 0x1294470844a880f) (w 0xd04126450d8936 0x10bc21689cc8be3 0x72e1ec81ca8dd3 0x32f4397cad70f81)))))))) (q (q (q (q (q (q (q (w 0xd0444687170d3a 0x1f6c30887ed0916 0x22323a3cc5f0c3a 0xd143be45318a62) (w 0x71a298c5310f63 0x60453e8149177a 0x46413287b116ee 0x1f0414885310fc2)) (q (w 0x1f642de85490ab2 0x1fb4245852d0e8e 0x317c30e87db0c22 0xf4c25d808c838f) (w 0x14c653f87e4811b 0x2620e3c48b038e 0x293430247478502 0x45c08986fc8f67))) (q (q (w 0x12245d387da8fa7 0x1742448c649057 0x21e61b187ea90af 0x109453383e91381) (w 0x156447187e30346 0x2fd43e086b30db2 0x1f7440b854b1ade 0x1cfc08387e50fce)) (q (w 0x1fac306885710f2 0x118623087ea87d3 0x31ec39f8d6f0f81 0x215c3f283e91056) (w 0x1fac30684610fc2 0x2d5c2698d2c87d3 0x246c3ed85730efa 0x34d466c8197066e)))) (q (q (q (w 0x130c17f87e30ebe 0x18343cc849b096a 0x4044e048798e7e 0x1f8c3be818d112f) (w 0x34d426489cd09c6 0x1f242b8891b1896 0x208439f88791152 0x215c3f283e90fb2)) (q (w 0x179c3cc84610fc2 0x22321f4c7eb0c1a 0xe1c3f244619142 0x1fac1f487ed1a3e) (w 0x215e1488b3c870f 0x2ff443cc4d70ef9 0xfa43d887ec911b 0x1fb4212857d111a))) (q (q (w 0x64c3be47b187d2 0x186463d47b18f62 0x1ec63f587b10fb6 0x11a43838a610d01) (w 0x1c1e23d87e08d03 0x1ec43f28c9f070e 0x3d41d286788f63 0x10dc23d809f08de)) (q (w 0x90c55f896c911b 0x109444dc88d0992 0x11ec21b806d0aa2 0xe1c3f087b10f82) (w 0x22fe00480f29153 0x22a63af81971151 0x23263e980e71455 0xe1c3f088a90e7e))))) (q (q (q (q (w 0x238e148899891ab 0x1df41a2881b10ad 0x1fac2418bb90fb6 0xfa43f683870fc2) (w 0x1ec43e087e50a9e 0x303c06c86fd076a 0x11cc62282ff16aa 0x1fb421b887911aa)) (q (w 0x22a439f848307d2 0xbfe1c387e10fd6 0x153c40d842515e1 0x1141ed48a98fca) (w 0x1b40d183cb0cae 0x10942a887dd0e7e 0x19fc32e87c10522 0x11637c89670e02))) (q (q (w 0xe1c3f08af11232 0x10942a882ff02ba 0xbfe61087b10f82 0x1fac17f8d430fb5) (w 0x10941ef877c85ff 0xbfc3f283e90fda 0x1fac30c8b930e7e 0x30c21c3c3870fc2)) (q (w 0x1df2380c9a70a36 0x22a437b88a1178e 0xfa43f683870fb6 0x1ec43e082ff0fca) (w 0x1f8c60e87ea85ff 0xd145bb42ff85fe 0xfa60c58960870f 0xa443be818b070d)))) (q (q (q (w 0x1f043f281c70e7e 0x1b6445085ea8f63 0xe0a454c4fb0bd7 0x20aa46ac6051a9e) (w 0x2ec436c48e986ca 0x1df43ec87250322 0xcdc1aa83590806 0x4046bc41918f32)) (q (w 0x13f43be87250dca 0x6441c28181035a 0x23a439f8613084a 0x295c3f241919396) (w 0xd6408087d9152a 0x1f041c2877d066e 0x71c14d81b10e7e 0x184c3cc81910fc6))) (q (q (w 0x19e452b88168323 0x40439281890852 0xe243be806d053e 0xa6c0d8873f0f82) (w 0x184c2dc8549038e 0x64452d835b0626 0x33943e041898f32 0x10944bb82430fca)) (q (w 0x184c0c6810109a6 0x1cfa0c4c1890fc6 0x1df41b281891056 0x132444641898fc2) (w 0x6462a8806d0486 0x268a0c4c75b0311 0x2c742b6408f811e 0x1b744b38425102e)))))) (q (q (q (q (q (w 0x16e42a48a571346 0x129439f81970fc2 0x1d6c30982ff0fc6 0x20ac0c4875f090a) (w 0x1df20c4cba706ca 0x1f920d8c1f10c46 0x1bf463b81b1170a 0x10dc5aa8c0f01ba)) (q (w 0xbfc24d84a50ebe 0xa6e5f285ec8363 0x13246aa80f5013d 0xc4c2f58b948627) (w 0x312439f431383e2 0x126c25281b10ebe 0x1f820d8c2ff0626 0x6243f681b1086a))) (q (q (w 0x6243f6852d1036 0x10940c841b18a62 0x46439f877d031a 0xe6c14c419181ea) (w 0x1b46c18b350182 0x22a2189c425031a 0xbfc3f684370a1a 0xd540c3875e86ab)) (q (w 0x1094189873f101e 0x6243f688790322 0x6463be81b10fb2 0x6443f08a7f1a71) (w 0x14c20c8c1890fda 0x64639781910a9a 0x13442f586b709f9 0x6243f684250fc2)))) (q (q (q (w 0x6c623d81908313 0x6c40c484890e7d 0xa843f141898322 0x2ac42f741918312) (w 0xc4e31e89cc8363 0x33221aacd7f09fd 0x15ac1ee844b181e 0x10dc19183130952)) (q (w 0xed43e984728627 0xc4a079c6fd01e6 0x311c238431388f2 0x2e3464d83b88647) (w 0x100e209874686b7 0x10d6031805f0c4d 0x2c2cc889508e9 0x35ac21844718022))) (q (q (w 0x205c45085390fda 0x64c68a896b0db2 0x1f6c1f8849b082e 0x16c3be87e30312) (w 0x120c3e984708313 0x1c403b86fd0f32 0x1f842a8818888e3 0x1ec3e0840708e2)) (q (w 0xe8c21b81d480f7 0x11c626b890883ab 0x1f8c284850b0b75 0x12446328b748a13) (w 0x13fa285c40707b2 0x12c46b38823133a 0x1f6c20b849b0912 0x181c19b82ff0322))))) (q (q (q (q (w 0x142c20385090922 0x105c387877c8923 0x1fb40c887db0a12 0x208439f44918922) (w 0x11ec21b846e8a17 0x7b41ed83ca88df 0x2fac3f241ed80da 0x31ec3e081ed0a9e)) (q (w 0x1b9436e865d12ce 0x68c23787e109fe 0x1024202815d0a16 0x1f7424889cd098e) (w 0xfc4203849b082e 0xbfc28484f50b9a 0x1df20f6c1910fb6 0x1f041edc06d1436))) (q (q (w 0x68c27f86e50cba 0x1b640fc896a880b 0x2722248c1a309fe 0x13fc36c8871102e) (w 0x6443ed85090346 0x1ba263c4170936 0xfc420284c7040e 0x105c24d87d909ea)) (q (w 0x16d40c887db0a12 0x19741ed406f83da 0x105c24d84ff0dca 0x6443ed85090346) (w 0x1f9440b849083db 0x1f042de8c9f0a92 0x105c3ee806f03da 0x6443ed85090936)))) (q (q (q (w 0x62454f843280df 0x152428380e30912 0x173428484f50c6a 0x1be037873f05fe) (w 0x142427a83f10861 0x1df2037c06f0313 0x7b60ae87dd007e 0x3d414387b50fc9)) (q (w 0x1224071807b0286 0x21c40f6873f034e 0x105c21984ff0db2 0x1bc0c887db0936) (w 0x142427a81890a0e 0x52a037c2ff0b9a 0x1cfc24480e300f6 0x6040d281a30e4a))) (q (q (w 0x1f6c0c4850700de 0x13d417f85cd0322 0x2d7c237406f8a12 0x101c28484f507e2) (w 0x66a037c06f0fc2 0x63427e407b8856 0x1bc289414389ae 0x46c16f406f8a2a)) (q (w 0x39c56741898562 0x7b621b890c8337 0x89c5788c830f81 0x58c187814f029a) (w 0x1b7c33288850df6 0x109427d86e50db6 0x3cc18487e50a96 0x39c47080e301b2))))))) (q (q (q (q (w 0x64c1f18c4f0182 0x1f743f6877d0646 0x1434464809f0992 0x71c3f1843708fa) (w 0x3ce0c887db05fe 0x71c2e6861f15b5 0xbfc07985e70322 0x644189861e81e7)) (q (w 0x179c17f85cd15b6 0x1f6c56b87b0829b 0x173456d81910c3e 0x5360a685e705fe) (w 0xe520a7c0ed0bb9 0x11bc639809f0166 0x135c4c08c56844f 0xc4e00888be861f))) (q (q (w 0xd1a0d0c1a118fd 0xe741e34323899a 0x11ec0a643478792 0x311c23d8942829b) (w 0x5343f684370936 0x2cfc13f896e873b 0x2d521e3c5c10c0e 0x10dc23d8c0f044e)) (q (w 0xfc60d7851087b7 0x1e6424d839d07b5 0x101621a86be873b 0xa641cd8c250785) (w 0x19744b381310182 0x268c21286e50dba 0x3d41ce80f30e7e 0xe9458887e30346)))) (q (q (q (w 0x644237809f0fb6 0x5343f680f30e7e 0xf0e1a0883281e7 0x242203cb0b0895) (w 0x10c605280a9034e 0x10ce28c855519cd 0x124617482591b25 0x131e6228b9f08e5)) (q (w 0x2bc4110857b1785 0x3243b445098522 0x9fc171450b8e92 0x243a286c20d0d96) (w 0x2ec42f42e985d2 0x217a05ac0b505d2 0xbbc178890f0166 0xaa428c80b50b62))) (w 0x16b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,421967749017621098016838501415330152333316),(1,93702598165064096694992915),(2,636366469308212113727013699720),(3,19949194611137382822494212),(6,163),(7,119860593524869),(9,123709488013469),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(14,1261025489527685125),(15,113263053693025),(16,56831149707677812535844767440579002384),(18,49187115171296974351216741020197978137),(19,436875554885640197),(21,7674638256168252850309),(22,1585335794820972573),(25,17047003262),(27,14429757573),(28,548888),(30,1008912431551160473),(31,16118654181955354913900530910475026457),(34,913654156853283910428861562908),(35,12617964789824101752839),(41,126457663250575),(44,126457663250599),(46,1139537711398584407),(48,3579091724402780610592),(51,19647332181198187853430801),(52,92368640942129),(55,77379554490087313092378676),(58,7895967656007152246870),(61,12986944728738600034321),(63,534840877759355328885328756868),(65,578524555094182224912445523076310490021892),(66,1400655222401368105),(69,8301958157414907936913),(70,68009641239055373968752773),(71,3579082704007507157012),(73,70126220757662197494333593),(77,36997716954740925359774937684648262051865944965124),(78,1040433780048076967),(79,14899929238),(85,972895731106226324),(86,864760954356424768),(87,968354193227153473),(90,1040434330542186643),(94,100067639189659),(95,99517144965267),(98,76473081297118850762317849),(103,12886237208),(104,1033125766064871882756),(107,7896021699202881994838),(121,122060220563508),(123,77379738971042150021128352),(126,574474002033400409435856822470),(130,1076479072627450006),(135,10920940888539839733768),(145,963869838073323654),(147,1477224662806372377),(149,2576123542324171682469133957726216),(150,100061396803607),(156,99515601305732),(159,591805464999363113123472277638),(161,12987079838375883300889),(166,118209580621876),(167,810734254589788212),(170,77682819007700594435989673),(175,1076480171736342663),(179,100617462005910),(180,62870636581021727692275848),(187,1139514621721690274),(189,83568722632727),(196,118209782268051),(200,12953485364),(205,972892978501722245),(207,79169199546393),(208,1261061223655587857),(216,38386863053418398359093280),(219,15100747900),(223,1148557006153965730),(224,140202162643094),(225,26296534901074886576562205),(226,10330352335408188260359),(227,123707138973748),(228,4685936918814521688095),(229,1153061707776245979),(233,1315075283132653581),(234,118761685459077),(237,139652338819167),(240,99517413433477),(242,1062977068563013765),(244,810742502202318980),(246,118761685418117),(247,11806479192865823432745),(251,1396172513696210991),(252,8376892688969361130000185414590473),(253,10847144907794660253702),(254,824258248953766023),(264,70126220951332925597876358),(265,1035923583082487942),(266,1035927981128999046),(267,1035927981531652230),(269,29319919473864321951539220),(274,3210026235790281138201),(275,999917325649092740),(276,1013428677508702404),(277,6752301057431852613767),(279,72241877799447149084442760),(284,4685909879624235745311),(285,1769972931565568044),(287,5387052824447534243873),(289,29319919473851127208026134),(290,2089185),(292,89464348038150891455676441),(293,1000352270420319868178714255392),(294,4685936901222134415408),(295,102266259734690),(296,96725429056282854917668884),(303,3579060206902641426454),(306,1035946675980648595),(307,123160269340877),(310,10847144917140509089798),(311,906265805156997957200971833399),(312,3578983638010448519188),(323,1892505),(325,1134975282328625239),(332,14430011540),(333,4685968447862754230310),(335,869296994543485073),(336,1843393),(339,10920936398134553395236),(346,837769598330101906),(348,68009751991577410062631048),(350,257506036793989633953746829320),(351,12987070831176628936736),(352,121509860581509),(358,2150098843603716468584700197396484),(359,19647332212727234408218646),(364,127006949040254),(377,118210654806169),(380,14631420101),(383,12080611380),(386,71946615370704290957571459192589565958),(389,11363433064927097757716),(390,127558852722851),(391,4685909894467978510367),(393,810733705035423879),(396,4058720581118245281824),(397,7674732831760427630725),(401,8032705751221024314995692940820509),(405,1720444883556900943),(407,226505905651744),(408,7084410015749225414812),(419,12102523335812036231172),(421,309074532943184534141739649991235861284684725573828614),(422,1396185707164590121),(424,14093884489946221633567),(425,869299743725289634),(426,29319845686869884097708052),(429,77077507502626044578029774),(432,105565935550637),(433,17114833049),(436,111225160369684151410352161),(437,11806208975237504294929),(438,8302007699759789449364),(440,1044959372927860885),(443,1148557006153900192),(444,6936696433976968110220),(445,140204712763580),(447,9798992004),(451,4685936901221194661919),(453,77380587498735597725696160),(454,9371990951566763475142),(455,120960977666244),(456,262474421489161483201370275844),(457,887298196832829572),(458,896305396087570564),(459,8302021239697273225368),(460,123708212748441),(462,118209580343348),(470,1585335794821341216),(471,9445872504552885543128),(475,11806479192864883712025),(476,126457663250566),(477,1035947224662728838),(481,96718751479049957876768785),(482,10330568530181809758233),(483,9445881522747390787746),(485,12101532530699741241369),(486,15053020595190753755202),(488,8302007728900404797575),(490,19647258394221893283684372),(491,932334193106534532),(493,122060556394658),(494,8302021240249378291847),(495,4685936918815528181785),(496,633901772974222062692798464152),(498,11806479192864883712017),(500,11806488200064138469401),(501,17114341545),(502,3837386676580274069545),(503,1860043274644168726),(504,68010268698602297355378833),(505,1044959373397991630),(512,1860034479222349855),(513,16040190086),(514,262470492037476332790977019913),(515,990907376675242008),(525,572014333119815728),(526,15053020599039849799746),(527,121508518387858),(529,1585320401323008032),(536,4219246330294658315468693994274948),(537,139103724478633),(538,1787965337627672585),(554,16980123801),(555,17114833112),(556,140202900938930),(557,479170743894688358749754958936048268476445),(559,3468379737512246435871),(560,227057674805310),(562,53497365864910494728634388),(565,115461875736729),(567,14899929286),(568,38386973855489925824380959),(571,1843369),(584,105016045478050),(586,122608030015634),(588,9408852908469007302810),(595,2515281262251981717995589676318748),(610,1153060609606656157),(611,8486475169637499846793),(614,119688342092277903713206338),(621,1540281106178498585),(622,2109610787560103620623638798213128),(631,9408974489714014150812),(632,7896030706402270937174),(640,445705566861874327270539468832),(643,1135030266232430748),(644,61150491971345420812053598246099296264),(645,7895909108658213396501),(646,8560329682332415287446),(654,9445881522744773222562),(656,140754468380829),(661,3579060199203442728980),(665,9445746396616225054880),(666,118760410620051),(667,4685936917164583100447),(668,1720444882482896927),(669,19647073881740212246355976),(670,118761685811348),(674,84628017354219986402648089),(675,11602063192630307259891086548206671148715201642537),(685,37782953658532082238308398),(687,26296534901072136656592904),(688,140204712984791),(689,4685896380920317272089),(690,69825901346903),(692,139100368904339),(693,1013430327178879126),(695,37480722203628425615786028),(700,138554371571884),(704,1441187619047702569),(705,1067481219557163156),(706,896320791733649543),(707,1010265462141159845005571407904),(709,981897982156013608),(714,131407076245678),(715,139654017433774),(718,1657456061760471088),(720,140754468741308),(722,31435023104301719850483720),(740,38385793097212930845515784),(741,1144052860663316666),(746,7895895594564756512854),(751,15503753380),(756,15089828501747556081668),(757,13024212033797368823860),(760,4685936901222000156720),(761,1148557009173881015),(763,257520848090832964249748480025),(764,8597155631329501946004),(766,1148544910854791318),(778,5608377720134768689176),(781,9335065932172423872669),(784,1751936540138848260),(785,4685909874125201203225),(786,730469250420861735095045865478),(787,1787965337157812228),(788,77378373754336014643904687),(789,14499618272979467206722),(790,1823994134176776196),(791,1842008532686258180),(792,7748447747163028619411),(793,1771072099553707761684),(794,1900697),(795,31435871731111196889497625),(796,127558516768901),(797,1445714860993806384),(799,11806353092076122742801),(800,4685968444011913281567),(801,3837359667077674434568),(802,3318029),(803,9445881522747927412910),(804,11806208975238309601309),(805,1143998427991883804),(806,3252501),(807,19647332235236435579551764),(808,2629943),(811,10920940892388331929625),(813,3514649),(814,3547417),(815,3318043),(816,3350811),(817,3416349),(818,3547421),(819,118759873749140),(820,3547423),(822,3252517),(824,3252519),(825,465557787682868470582723969438175038078995),(827,986407079744086164),(828,31435023104301719850500104),(829,3481897),(831,3547433),(832,628943666177883989524696457382),(833,1783483730447679532),(834,122113314269300151913193504),(835,1842030525603495980),(836,14942340130748496445506),(838,1900759),(840,87971199107220),(841,3547445),(842,2548009),(843,3449143),(846,3547447),(847,1153060607593480340),(853,3547457),(854,3252549),(855,1463706163987136516),(856,66498705325465972014989452),(858,3023177),(860,1333091880732508185),(862,756685010740740136),(863,14610298737421724516418),(864,120960776052883),(865,1134987379439861884),(866,1143994578694602878),(867,963850593599782998),(868,76775312752022510673518645),(870,1445673074249875464),(872,19647258394216945212899336),(874,1144041311764406441),(875,972880885752995988),(880,1589806406616612896),(881,684627416702812184),(883,1441220604597878829),(884,8302016732799110881332),(885,572008833883758614),(886,1491011),(887,120960775921812),(888,8154032891064920555552),(890,1008886589873487968),(893,3481969),(894,810728206269186100),(896,9445872494655737176221),(897,572013784034697241),(898,83572548050968),(899,119309091913780),(900,130857454854270),(901,140202229071968),(902,3449129),(903,572010484359241759),(911,83572547723273),(912,59378191638545),(915,1396172513025007638),(919,118759335821352),(924,12148088979),(930,1265559328744988697),(935,14497128613),(936,12987070831177568067609),(940,1540278906014343187),(941,17114521793),(946,139654017433777),(947,8560158547195238596744),(951,6641530511650326749316),(952,11437373169105750794247),(955,1540287703248216083),(962,80273342496798),(966,193528878342176),(969,38386604798997516188327944),(971,96768366002340),(973,15436415081),(974,1396163717603188767),(975,8560329678483520364679),(976,127005875036231),(977,463918594536169494),(978,138552961630310),(979,1013428677508628637),(980,1540282755445891091),(982,31133049881308641494245398),(984,69521536473414647270613044),(985,633902378359356469405977673872),(986,188023401275414),(987,1148541615004549255),(988,1396163716931960851),(990,732948758678933967724783665156),(996,1153061709319733421),(1007,7969808679346279424133),(1012,118755578085440),(1016,1720444884026662999),(1017,9408663734191759048854),(1022,14647106643980540108804),(1025,140754468741268),(1026,756688860038086696),(1030,77380661308242536427020448),(1035,1035926876180766772),(1037,1035926878865449012),(1039,824258248953725061),(1040,2097305),(1041,810733703222796349),(1043,1337638912679927846),(1049,11806353092076256960529),(1054,1585388571379499040),(1058,869283249305419806),(1062,77075773323998688860176407),(1064,1148557007965921437),(1066,11806208974138932191261),(1067,314470019275885660303532736553),(1068,8486204919017993150497),(1069,423386195876323335),(1070,29319919527889374464344072),(1071,104465887043734),(1072,1013416029299310728),(1073,846776247090651269),(1074,1585320400316006429),(1075,1148524020670759074),(1076,28412966809682178847457288),(1077,3800466176179530096665),(1078,12618009843414641926169),(1079,9408812373322977894598),(1080,3383639),(1081,1153060609605869661),(1082,756658066396815389),(1083,31133308234813112372609032),(1085,3383607),(1086,154485075001366),(1087,154485544902678),(1088,2287643980713353723924),(1089,1720444883153903647),(1090,3416445),(1091,85768417058849),(1092,1071984270166614182),(1093,84628386433217747979804692),(1095,1153061708313116883),(1096,66498963579883003948712076),(1097,9482775003198496850098),(1099,31133418946813196778070041),(1100,8560329705973257527431),(1101,35893517124223765827742295914749042696),(1102,436896996973273119),(1103,12282257558),(1104,3383679),(1105,127005875314838),(1106,69824827285535),(1107,140204713017564),(1109,756658070088245288),(1110,141295566454848),(1111,1148557007965921468),(1112,990910679371653273),(1113,869295345343234198),(1114,141304357945408),(1115,141295700901952),(1116,977373488384573480),(1117,140204712886460),(1118,10920940888539839766533),(1120,33249297399070480161701920),(1121,122113314174702019414515744),(1122,140204712984792),(1123,1400679964231917606),(1125,436900846740488224),(1126,8560329705973257527465),(1127,3514721),(1128,2892097),(1129,83569393541149),(1130,633902378359523111389961371836),(1131,14130642861308592652320),(1132,1010265461440143036156815343645),(1133,11363487112520941248532),(1134,4685864843627156725785),(1135,138551350526005),(1136,84122639171612),(1137,314470019275872141808069230633),(1138,8707908162161353261224),(1139,756688860037414952),(1142,33249297426066786541158425),(1145,1044934631164813448),(1147,262470492037476332793191841836),(1149,103366241001619),(1150,12617949331),(1151,138550679355445),(1152,631407152995754114171500994708),(1153,120960708944025),(1154,1892577),(1157,1139529467074683033),(1160,116010624778388),(1162,105015844151461),(1163,3416373),(1164,15503909017),(1165,1148522920622260386),(1166,9408979010347682152478),(1167,4685864843627156733983),(1168,17114833128),(1169,725163659088871452),(1171,3383655),(1173,9335052421375286984858),(1175,176480139927614),(1176,15237582615368918556697),(1177,194070111248406),(1178,819708464871432246),(1179,12752183459),(1180,689133764974657566),(1183,103366241173657),(1184,138548666081304),(1186,9334863232799689334808),(1187,4685765761687045324832),(1189,1261030437799796758),(1190,100617461989524),(1191,17181712599),(1192,83569393803297),(1193,9445881521098123124919),(1194,38387195238940657437827113),(1196,3449175),(1197,572004985794191382),(1198,76167972019532010070442038),(1199,210015244574814),(1201,99135754595085518851350553),(1202,99517748904069),(1203,3449161),(1204,2892105),(1205,31435650392705809076453384),(1206,31435650401713008331194376),(1207,1153061709319880926),(1211,3800466176178926116886),(1212,140204713033950),(1213,106115020243117),(1214,1135034664614461573),(1215,13825794191),(1216,194072325898302),(1217,453139858071396603970599354503),(1219,1126024165750956215),(1220,1724931989905834064),(1221,3514711),(1222,2810167),(1223,999917878961823879),(1224,1153061705090981983),(1225,16980443361),(1226,7010586990314388881432),(1227,1860056472072544343),(1229,193520556818464),(1231,29319919527907518889558048),(1232,3800466180031243804704),(1233,193520556802080),(1235,17181769943),(1236,3210048754887929675798),(1237,463918594066292758),(1238,117661570228358),(1239,1148555905367113890),(1240,684582879703048216),(1241,29319661174411294549549081),(1242,1441249191900184608),(1244,702640713217089569),(1245,31435023104310517017395208),(1246,3578983638010448625672),(1247,137454121574547),(1248,3800466180030907809814),(1249,1013429776952729733),(1250,1261090910939324436),(1251,103366375415972),(1253,810701265616691252),(1256,1477234008789426184),(1257,1477234008789426201),(1258,15571017881),(1259,103366375415981),(1260,3579082719951029796872),(1261,127006882062505),(1262,65287639629425769961357321),(1263,869298644079460514),(1264,851279847053607069),(1265,33249445004549917436936224),(1266,32644834489262066062721056),(1267,1589827848435712068),(1268,69520245214845787398537369),(1271,1148555359906439358),(1272,99517749108884),(1273,1396151622304055327),(1274,16980443329),(1275,53199193175658590463164552),(1276,864744459064320025),(1277,105559626096665),(1278,3481929),(1279,2695449),(1280,534849642766726968072637399080),(1281,29319845686888028388589600),(1283,1008876141962518583),(1284,92368640614409),(1285,29319845686869884097691656),(1286,1139538264241578148),(1287,100617461989533),(1288,864776896871931929),(1289,18740379517029239962648584),(1290,76169411045732989051043988),(1291,4685941425712683999270),(1292,1396163717401862163),(1293,10330568530181138620424),(1294,3449113),(1296,202317321011297),(1297,1261089811427696662),(1299,11437274089914821238809),(1300,1153061709319880894),(1302,8486430124843791212694),(1303,1261037034869563397),(1307,1035946124077375622),(1308,139654889193525),(1310,1044959372122824868),(1312,572014334193418278),(1313,1337626268631859208),(1314,1144019871287615656),(1315,139650863194285),(1316,15503769766),(1317,117657945956485),(1319,15101255873),(1321,1013430327178879174),(1322,255035295425001063863829135382),(1323,2097383),(1324,15503990977),(1327,109413689344135),(1328,139654017376430),(1329,314470321470415540720478142508),(1331,1585320401322909721),(1333,123709958054086),(1334,972869339471618183),(1335,7969808689242353901701),(1336,77378373722804218773086353),(1337,38387232159450401949925407),(1340,1049457474527338644),(1341,1144052858179518559),(1342,972865490711134341),(1343,1892568),(1345,9445863475360914858144),(1347,123709958054038),(1348,1044962122310688903),(1350,124807187701924),(1351,124806717800596),(1352,11437373174605322436639),(1353,9445881521095975510191),(1355,13208364209916567281702),(1356,9371810781190369230996),(1357,9298023808193663434908),(1358,131403921899695),(1359,7969700589106596290696),(1360,100617462079638),(1361,38387453479834795660148768),(1362,140204712845465),(1363,117659959222405),(1364,314467903286622320447688351776),(1365,13577290084189959888937),(1366,100617461899397),(1369,9408663735841026490518),(1370,864788446912512165),(1371,684626311486185496),(1372,810695765172363287),(1373,945851479941213921694813511790),(1374,15101264065),(1376,104465887043719),(1379,1139534415280095380),(1380,1139516821281816738),(1381,1477237858892283912),(1384,1261090910469521416),(1385,9297978754048064987190),(1386,9298194926832661831741),(1387,1769641),(1388,968389374981496855),(1389,2097367),(1390,118761014583444),(1391,14647012062339038109700),(1392,1720444883154198590),(1393,1130522268155822230),(1394,1441187618913329184),(1395,990911779286171854),(1396,1396149973036507155),(1397,1657385142521823273),(1399,1076465875937460389),(1400,13577299091389214629929),(1401,990910679371653277),(1402,1139529467074879645),(1403,1008928926910300366),(1404,11806488200064943775769),(1405,981897982156210240),(1406,6198813155830516449320),(1407,1445715960773869616),(1410,1396185707164459033),(1411,176480139853886),(1412,1044931881915957381),(1413,14563328024),(1414,869298644079050780),(1415,14429790361),(1416,17114603735),(1419,1134986279256858705),(1420,1589793210597842966),(1422,12101532530699875459097),(1423,1724914395572043808),(1424,108312969494662),(1425,77380661294713593589498018),(1426,9297974246605583335548),(1429,1396146123605008409),(1430,76170591758970140002320532),(1431,1477237308465479748),(1432,981902380337037398),(1433,31435650401719606072344584),(1435,257511175503540295367743766536),(1436,1148548762098712766),(1437,4685909879623765975069),(1440,1589840494832894014),(1441,227053312335894),(1442,31435023095294520595759112),(1443,106115154485405),(1445,4685765761687045275670),(1446,7261652348774667755357265938145318),(1447,1144052852139499615),(1448,1477290092405784584),(1449,10330469431197724491796),(1450,14765711508),(1451,140204713017532),(1453,257506036793998641153001570312),(1454,1008926177124515936),(1456,77380661434355418943291554),(1457,8296300305348318085153005750108166),(1458,127555496738949),(1459,139103724642473),(1461,869294244891959444),(1462,2398355985748178763798),(1463,1010196854899879905402200621122),(1465,2109625634075198725154377962881032),(1466,9445881521098660233422),(1467,4685936901222134317088),(1469,14905446628856175190060),(1470,1144052858851360960),(1471,38387453479834794720493599),(1472,14093884486097931083807),(1473,963817602948472855),(1475,864795044384989340),(1476,1135026966690889852),(1477,119687567288493311217205314),(1480,1148548762434330850),(1481,17181630617),(1484,17114603736),(1485,16980385945),(1488,1396163717401862169),(1489,17114603673),(1490,999917878962077875),(1491,17114529985),(1493,7969817696441138839687),(1494,3579091739247999451158),(1495,554658800159247563837660037256),(1497,8191327264458147291289),(1498,1148557009173881022),(1499,3800421114893415137300),(1500,16980312257),(1501,227056064118871),(1502,7969961814377993674887),(1504,8486475169637499846790),(1508,33249297399069380650074144),(1509,972865490711117959),(1510,77681453772978409201369223),(1511,12148039828),(1512,16980025501),(1513,1855536379099578448),(1514,1071984270166999137),(1515,12986944724889504325663),(1516,15839584452),(1517,13577844030244272078917),(1518,12148162693),(1519,118761685827734),(1520,815243901531111464),(1521,127006882062471),(1523,8486358058452854882472),(1524,140204712665245),(1525,15973802081),(1526,16980304065),(1527,972865490711117847),(1528,1148555358832697534),(1530,227054990180374),(1531,117661570228361),(1532,3837386685927330594824),(1533,6678523079537558298685),(1534,38387453493361538668937248),(1536,100617462063261),(1537,972880885753053337),(1538,972895730301067399),(1539,4612122917624860639254),(1540,257520847020840731086673985561),(1542,137454457340082),(1543,120960776290437),(1545,12986944727638283100185),(1546,887312492832915590),(1547,554659404806624811889342906504),(1548,4685936901222134415401),(1549,10330613566177009647636),(1550,2072801),(1551,963853893275656326),(1553,7121258459653295325332),(1555,10330415389101976133654),(1556,1013430876531761305),(1557,972865490711109768),(1558,126458737123534),(1559,8560239617486827618436),(1560,1153060608667033757),(1561,127006747828393),(1562,1540282755446136851),(1563,70126220951341720818466953),(1565,8486186890875252695064),(1566,1950094376806252576),(1567,1396172513494884393),(1568,17181638825),(1569,28412966809682178847457300),(1570,972895731106570390),(1571,9408843898519966613556),(1572,120960708747417),(1573,140204712902846),(1574,139103322128532),(1575,118761350340756),(1576,17114661057),(1577,6198808639032118452264),(1578,37781330218940160975044630),(1579,12986944728738600329247),(1582,140203303641304),(1583,17181712537),(1584,972865490711019653),(1585,15101075609),(1586,17181761752),(1587,3800421130838347161622),(1588,1585389670891126816),(1589,1040432131183288470),(1590,999917878962176135),(1591,16980386007),(1592,11806353092075787255839),(1593,14899929223),(1595,972895731106242695),(1596,8744680027829260558468),(1597,2097321),(1600,14093884482798926438455),(1602,11806353092076257116189),(1604,139102650605721),(1606,11806208974138932191257),(1607,968373436022988947),(1608,120960775782547),(1610,12148039833),(1612,138554371571901),(1614,9445881521098123239623),(1615,15503917225),(1617,16040902799),(1618,99517749035161),(1619,103366375415977),(1620,69521425955105635693084806),(1621,999919528296767638),(1623,1040432130579267720),(1624,6678405983748827086872),(1625,1950094376806195232),(1626,3800466176181140709398),(1628,139103322169477),(1632,2535563670948496279326200072478766),(1635,11806353092076257017881),(1638,10920940892388331913241),(1639,572013784035213344),(1640,572013784035156000),(1641,1008876142432354391),(1644,9445881522746383933623),(1646,1144014922813980820),(1648,70125593671962976278880422),(1650,17181761705),(1652,3579082729298489434143),(1654,1148544913740521641),(1655,9297920205609078169724),(1656,9298203972521199763620),(1659,846776247426293908),(1660,815247201408360596),(1661,1042470337879146586326182313991),(1662,1157551556527964224),(1664,69517920537732896744988713),(1665,1013431426018943123),(1667,16980385961),(1668,292768062317445137),(1671,815249950523097250),(1672,8523413693229625057431),(1675,7342628397935618048132),(1677,194070715285591),(1678,3800466176182147620895),(1679,69825901371479),(1681,1585320401322639377),(1682,292766962805800977),(1690,1153061709319626942),(1693,1914090321752105008),(1694,8486367034860347514944),(1695,436896994691325972),(1698,633894820470041541673359917224),(1699,1148545463831945391),(1700,131407076245671),(1702,77077581330114941900103842),(1704,9371990951566763212966),(1705,4685909891718998056985),(1707,5571340096456160911380),(1709,8264843959344669401113),(1710,68010121075103512023670824),(1712,1445712109395959849),(1713,8486258948469290623016),(1714,14093884486097461321759),(1715,702645111263600673),(1716,1144037462869016663),(1717,17114652879),(1719,463918594066292761),(1720,684616968187600920),(1721,29319661151891647279530009),(1722,97019507005258390101475335),(1723,17114833001),(1725,8043708269819782529054),(1728,29319661219429147404869652),(1729,3579091711206761898004),(1730,756658066396815385),(1733,1044959373129613445),(1735,84631005870881713032470548)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2544196 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x149413180df058d 0x1464106824f03c6 0xba605a80170552 0xba415480b305bd) (w 0x149413182c68167 0x2a7412742ef83c6 0xba42a080b305de 0xaa428c8017016a)) (q (w 0x149c31c8392802f 0x83c1ca81e70167 0x5c28c85410a7e 0x79c1bf40b5861a) (w 0x110c29340b38166 0x246c2d881e305de 0x14341718a610c02 0x2cc107854300ae))) (q (q (w 0xc3400b82a90a32 0x5c05940b5816a 0x226200bc00d0a32 0x2d400b80b3876a) (w 0x10bc15c40178a32 0xae614883d4816b 0x1b4174c6cd15c9 0x6244b28d1685df)) (q (w 0xf642cb42f18552 0x277c4eb43958b96 0x137c551444386a6 0x14560c587568a1b) (w 0x11662c684590029 0xaa44f887f31531 0xfa40c586cc8a63 0x5e2a980168adb)))) (q (q (q (w 0x15d4291c2f90a45 0x16662d988348b1b 0xbe42918c790bbd 0x2f62291c5530a32) (w 0x2baa1fcc3fd07f2 0x1c7c55b89d10d6a 0xff457780a487fb 0x162a1fec57b0e7a)) (q (w 0x1c22254c4a90966 0xab41bf45b18aa6 0x79e16481e70586 0x189c06981c505ad) (w 0xb52069c64d15be 0x26a20e2c2d304da 0x183c66c426d820e 0x177630c8b928b97))) (q (q (w 0x13c21ddc0570775 0x3bc0a744f18232 0x180630b8802829f 0x2d922d0c6170b41) (w 0x10f41ee460f81e2 0x10f624287a687bb 0x186a221c3570885 0x12bc1d7461b897a)) (q (w 0x1476306851c875f 0x3f2046c00b0119 0x153c4b140fd8762 0x18f62a589968763) (w 0x92212fc3a704bd 0x2f3c29842498a9e 0x19362a58bf88a63 0x3602033c28f00cd))))) (q (q (q (q (w 0xf9c25346b7831a 0x7e603681f887cf 0xdfa22dc19d08b5 0x8f454d44a7801e) (w 0x1b362d988468d97 0xcb625e832d02f1 0x20e2172c2e505a5 0x7c453947099ade)) (q (w 0x1e662738c6c8e8f 0x1a0a06ec0dd1921 0xd1428647a7886a 0x1f4e4ff81328a1b) (w 0x1f523d1c3410f45 0x1e4c3c7480388ee 0xfec5ec479380da 0x203e452878e87f7))) (q (q (w 0x6dc3a98d6f0f49 0x1e4c3a9482b9006 0x1e4e401882b0916 0x35bc415ca57108d) (w 0x1e4c42986111006 0x21e462f875290f3 0x1e4e3c988530c22 0x21e62a681f1142d)) (q (w 0x2902446c1f10f49 0x11fc53f884703e2 0x214c40185510682 0x1e4e3c988351622) (w 0x1a5635c869505ad 0x8a617c82291711 0x1d4c6b78a4f1069 0x200c3c98811036e)))) (q (q (q (w 0x13d43c988ad1056 0x20ae080878e8f27 0x7ac237822705e1 0xd145518b370992) (w 0x1b43dd878f0316 0xa442a881b70ea6 0x2f7440184f50fd2 0x5c423857d0552)) (q (w 0x1ffc2428b9910a6 0x29ec2b242f18f26 0x214c42382f1106a 0x1ffc2428b99002e) (w 0x1abc1a342f18f26 0xea43bb81f30d5f 0x214c3088c65108e 0x19ec4fe86570ada))) (q (q (w 0x194c32c81d110e2 0x4040c58a1b057a 0x1d4c03688250f1e 0x1fa41488551036e) (w 0x1fac40184f5090a 0x13845c4479385e2 0x10f41ed839f09ca 0x10f621b87bb096e)) (q (w 0x4bc07a8c450451 0x10f43b983970192 0x62c1f486a5143a 0x2c4421b88530f1e) (w 0xbc43f58793106a 0xa440db875300da 0x200c27a84850fd2 0x6de2ff82dc825f)))))) (q (q (q (q (q (w 0x1d9c206868117ed 0xabc44485bd119a 0x8a61038c510b5a 0xa92108c9ad0421) (w 0xe1412c87b31506 0x2572152c3590712 0x25dc3c742f18222 0x33bc0a380f5070b)) (q (w 0x2044423819d0e72 0x122441f803d193e 0x93a1cbc773025e 0x23f44f882ed0d96) (w 0xbb621d82ad0c62 0x20840a283810dad 0x16bc53743e98912 0xbc43ff443d8336))) (q (q (w 0x13442b287a485e3 0x122441088ad116e 0x1c4361463186ca 0x44c36146d780ee) (w 0xbdc3334767822e 0xb5c43d86a110aa 0x1e3c07a888d067e 0x1d9c41a83970faa)) (q (w 0x20fa333c2f102ba 0x1ce46774793825e 0x1e923d9c0e90296 0x1e3c269839b10ee) (w 0x1d9c36188350a6a 0x52c07a805b087a 0x1e4c07481451796 0x1b5a21ec7b30faa)))) (q (q (q (w 0xdbc39882f711fa 0xbb2361c7931066 0xbb636088fd02da 0x1a3421b816d0bf1) (w 0x6f420088351206 0x1b0c35082ed0dae 0x13d43dd8365067e 0x1e3c21e81810f26)) (q (w 0xbb607481470faa 0x20421f4c0e907d1 0x51a176c3e905da 0x1b06074873919de) (w 0xbb43ff83e90a61 0xbc2176c0e90d82 0xbc617687ff155a 0x123c12c8baf1749))) (q (q (w 0x141c59683330132 0x5b415581bd0d96 0xec01a8c15058a 0x10dc08b876707ea) (w 0x13d4074890305e6 0x10f4176813b0f26 0x1cc414782ce806b 0x1dcc42381a703e2)) (q (w 0xd4553866714fe 0x6040748811067e 0x10f417680f50f1e 0xd63ea82f10596) (w 0xee17983a30ecd 0xbb401a8631106a 0x1b6458b84fc806b 0x134c1cb81a70802))))) (q (q (q (q (w 0x604074803b106a 0xf4408843d05da 0x1e3c3c984f5006a 0x217201ac48905e2) (w 0x311c62780c100da 0x1fb404f847b0992 0x68c21b814d073a 0x107415f403b81ea)) (q (w 0x161c26784cb079a 0x1d7c0ce85008133 0x1df209dc75f094a 0x574022416d8316) (w 0x109410c813b1556 0x2f242e782e88277 0x1f8c21281a30276 0x295c2d886110af6))) (q (q (w 0x4942f385510522 0x1b40c887db05fe 0x1fb4452877c8277 0x41c6b787e50276) (w 0x7c414d413b8fb2 0xafe17e8b6c837b 0xba64678b630131 0x331c16786a903ea)) (q (w 0x7d60d181070512 0xba608382e90d51 0x197450c801d01a5 0xc2404c86e50d3a) (w 0x1b9c1b786830d0e 0x7d408381a3057e 0xbfc0c887db0fb2 0xba2069c7e70fba)))) (q (q (q (w 0x34c35086a519f6 0xbfc3ee87e70346 0x1f6408381910fb6 0xbb60838d7481a7) (w 0x4d4020804304d9 0x106083887f020e 0x7ec3bb898d1431 0xa2434186710c4e)) (q (w 0x1f745a186a106e6 0x10443f801d057e 0x1f64083813b0fce 0xbfc0c887db060e) (w 0x144421c86e88087 0x132424284b70896 0x262c0d786270f52 0xa2434d87250d06))) (q (q (w 0x10c16782d7052a 0xafc3ee8823060e 0x21fc09880c1003a 0x34c3f187e70082) (w 0x1f6c3ec810705fe 0x6443ed8b6d0322 0x1f6c0b687d9020e 0x184428b40418322)) (q (w 0xf3c1e9842f09e6 0x11743d087e48087 0x17bc38889590aca 0x132402087b70fda) (w 0x12dc021877d0202 0x1ac2020c453090a 0x53c37e844b010e 0x121425b80dd0082))))))) (q (q (q (q (q (q (w 0x1df40808d088083 0x10439281910fb6 0x1c3450e80248083 0xa441b98b770d4a) (w 0x1f6c3ee8ad70f82 0x1fb2021c4850322 0x6540a7c0431732 0x12140c887db0ebe)) (q (w 0x1fb40b6804283f7 0x7ec020806f0c22 0x10624281910fb6 0x12140208181029d) (w 0x29245a885de8083 0x88466681eb039a 0x10e03689670e1a 0x1060e380410e7d))) (q (q (w 0x15920a7ca9d17cd 0x1f741d4841b0a8e 0x11dc3e0854d0522 0x1f6c19d834305fe) (w 0x1f9440d80410322 0x886214867883f7 0x6bc3be87250202 0x132455c886884db)) (q (w 0x11341cd83b085af 0xf5435280c112ce 0x9b43af8823076e 0xb5c303806f0b4e) (w 0x18440b6881700da 0x1f942a681fb0fda 0x1f6c1488041066e 0x71c39f82ff0322)))) (q (q (q (w 0x241424284770f82 0x1f8423f8c408083 0x1ec43f6406f8082 0x1f6c0378c651622) (w 0x1043f0847f0322 0x5360a687ec80df 0x1043f0806f0c22 0x1be1a2830e8083)) (q (w 0x1b94355829106e5 0x2b5c3e0839d18ae 0xcfc02087e30326 0x1df40b6c1910fb6) (w 0x288c62741c78992 0x1f0439f803b086e 0x1b9432e819315ae 0x1043f18c4718ae))) (q (q (w 0xe740a6877d0992 0x16ea01dc1910fb6 0x46423985af036e 0x71c3ec814d0076) (w 0x17fc00f82e08077 0x102c02087e30b76 0x7c0b687d8803f 0x1df401d846d0992)) (q (w 0x1c5c35583c2803f 0x3cc00f814c8077 0x1f6c0d189d8803f 0x1b402087e30322) (w 0x197433f802481e7 0xea41de84ff0dca 0x1f840d187dd01e6 0x1f8c00f81910fb6))))) (q (q (q (q (w 0x9c43f140258082 0x3ce0c887db0082 0xe9440b83bd0a11 0x11242d5854901e6) (w 0x4dc32c86fb0cf6 0x9424d84510182 0x7c3f0806d0736 0x1f6c02087e30346)) (q (w 0x1d7c0768c2f0322 0x126c252844908a2 0xbfc10c839b004a 0x2792012c0410fc6) (w 0x4d42e883c106ce 0x1b9436d865d110a 0x3ce21281a31346 0x30f2012c0250e5d))) (q (q (w 0xf2c55586bb0b9e 0x1f0402282910aa2 0x49417f84a515ae 0x940c887db0346) (w 0x11602087e3084a 0x1f940938c9f0f81 0x268c36e8967165e 0x6443ed81a3008a)) (q (w 0x1094012801f0fc2 0x20a012c0410fc6 0x17443228689060e 0x1aac18288850496) (w 0x268c37286db0dbe 0xcf419c855b084a 0x4d402f801d0342 0x19cc00340458346)))) (q (q (q (w 0x17c02284a1094a 0x1a5c60d8135003a 0x1f743f38959143a 0xbfc0838c0704be) (w 0x1f6c02087e30346 0x128434440458322 0x1a9436e824b14ce 0x238454f40838346)) (q (w 0x32cc372414d8ebe 0x67418484a509fe 0x109402d82ff029a 0x6443ed80410fc6) (w 0x1cfc397806b0e4a 0x12945014025804a 0x32020a6c19d0612 0x2f5c3be403b8076))) (q (q (w 0x152c1e489fd0dbe 0x940c887db084a 0x205c3f280410fc6 0x7e00f87e114fe) (w 0x7a012c3411909 0x34442fe416d8912 0x1a0d0c7ed0fb2 0xefc02f84a50eb2)) (q (w 0x306c00e813501e6 0x156c4ac8a1d008a 0x301c19c833d0106 0x41c09d80d304be) (w 0xbfc3ee87e70596 0x1f6c02087e30346 0x10c37c40078322 0x10945f5857b15e2)))))) (q (q (q (q (q (w 0x1f04021c5510522 0x1f8c2f380070342 0x14b439f81910fb6 0x266a003c0410fc2) (w 0x6443ed81a30bd6 0x1fb402087e309a2 0x1e39f87e1000e 0x1e003847b003d)) (q (w 0x1162fe846913b5 0x34e20c83a712d9 0x1e0b68519000d 0x232a079c1f90db1) (w 0x1043f181a31396 0x205c39f81910fb6 0x7c383800702da 0x15540ec8092800f))) (q (q (w 0x1f401881e4803f 0x8b4657829d04b6 0x15c6a681d9003e 0x7e10389db0aaa) (w 0x1094020c4a51825 0x93c4d7898680fb 0x117400e83908127 0x18bc3da86728277)) (q (w 0x12c10b416d8ffa 0x68625b83f08323 0x10d409482e50d05 0x103c02941b795d2) (w 0x61c23887f480a7 0x2ab4278885e838f 0x7964ef800683b3 0x7e625584b91661)))) (q (q (q (w 0x1a0fdc321000d 0x13a459842178b66 0xd040de424b89c6 0x9b606f8b2484b7) (w 0xb5e1ee83d10029 0xb960c684d30485 0xbc654683710591 0xb6c635801f0da9)) (q (w 0x5c003401f840e 0xc161548ca485ff 0x8f41238a710669 0x35145f38273176a) (w 0xd6449b82db029e 0x2440248c16861f 0x119c525812104ce 0x29c411e827d05c2))) (q (q (w 0xa7c2088ca30b2a 0xabc5f889ef174e 0x24dc18785a90562 0x2b2a048c61306b2) (w 0x5ac4fe844f0736 0x4d457b81b90cb2 0x9f417080f508ce 0x2e9c208859511aa)) (q (w 0x16a42d78bf113de 0x13d43098359024a 0x1ca2090c1810a5a 0x2eec33d87cb021e) (w 0x1324329865908ce 0x3d43048135174e 0xb6c16e814f03d6 0x282415281810242))))) (q (q (q (q (w 0x494296879b0122 0x24627a861306b2 0x32aa087c5b3025d 0x305429e412189d6) (w 0x47408d837e829f 0x12c02482e08373 0xa7e5a3800684cf 0xa963ff81dd042d)) (q (w 0xc3e53f84470bbd 0xc3a190c8ff000d 0x122402e42a5854a 0x29fc18781dd054a) (w 0x184c2cb42a58fea 0x146467885de861f 0xcee0f483358aa6 0x13f436c88a10fe1))) (q (q (w 0x68c490880109a2 0x10943a08bd50af6 0x29fc244847b0fea 0x1fba1b8c5190aa6) (w 0xdc62a9837113ea 0x1fda1c8c0430fdd 0x29fc1b88397890a 0xe5e1cb8a7e86e3)) (q (w 0x1c5446781430efd 0x184c40087f1084a 0xe5c5ea857b18f6 0x12243a085530a32) (w 0xe7653f847b0fea 0xe5c27a83710c3d 0x2bfc1ba439d873a 0xc861b88320874f)))) (q (q (q (w 0x33dc29282630669 0xe74676832103ba 0xdc42a98519054a 0x154c2dc8a7f08f6) (w 0x154c628839084c7 0x1d0413187c3072e 0x2b2a152ca7f0912 0x15ec212855117b6)) (q (w 0xc862a9851917aa 0x1c4c4b383718df6 0x20043f883918e22 0x1d043fa806d054a) (w 0x15ec53f848908f6 0x154c28c839717aa 0x2f8a131c2630f86 0x85a107c20f0b0a))) (q (q (w 0x10c3e542a5802e 0x154c28c80b3072f 0x25f41d183fa873b 0xef62a985191b16) (w 0x2f8c1ce83a51365 0xe763ea8017000e 0x14644df83bd06fd 0xf0631a8752877f)) (q (w 0xf021e6cd111145 0x621e8c553054a 0xe542e38d6b0a46 0x90411e8519137e) (w 0xe721cac0170676 0xf441ca837f0b66 0x2f5400b8007079a 0x23921cec5530a32)))))))) (q (q (q (q (q (q (q (w 0x11ec1ce43d18af2 0x118c16e439d94fe 0x351c049891b0b5e 0x1f52049c5530a32) (w 0xff41eac5b30086 0x165c1c68281074a 0xd945ea84830126 0xfcc1fc8a7f001a)) (q (w 0x14642a984f5079e 0x77c0178bd90aea 0x1c1ce83a10bbe 0x6941d34093802e) (w 0xf0438c87050606 0x2f542bd806907aa 0x1c2ef81df0ace 0xe845ec8489002e))) (q (q (w 0x29fc1ce85190aa6 0xa044bf80a48503 0x26b42a1820d156a 0x177c0ef802f0126) (w 0xf3c1fc83a107e6 0xd9427a85530a32 0x14644be839d0012 0x1a02049c39d0aa6)) (q (w 0x2b5c4ed83cd008a 0x1162a98519040e 0xe9c17b883d0bc1 0x2962cf86ff119e) (w 0xe5a103c6410f0d 0x362c1bf4281808a 0x23942e985d7137e 0x10dc07e8597047a)))) (q (q (q (w 0x11423d89a70166 0xe5e28c8553002e 0x24c02e82810e91 0x15841cb4281802e) (w 0x14645ea86350502 0x24e13180930aa6 0x2c84158843f1819 0xa062a985190166)) (q (w 0x49402e82171021 0x163457d4397802e 0xdc21cec9af0b8e 0x18d43a1437193fa) (w 0x274a1cbc553072e 0x10942a8859b0d6a 0x23941c68567074a 0x146411e858f0b22))) (q (q (w 0xefa1d0c7c50af6 0xe842cb839d118a 0x11ec21b8ad701fa 0x201c05989d50e86) (w 0x2f541318017072e 0x3404985530a32 0x25f41ca83d68127 0xc3c53083cf17c6)) (q (w 0x186400685530a32 0x26b2059ca570c26 0x164413f8a49041e 0x29fc23d80b3041a) (w 0x98c2a9851917aa 0x8a400f40b38126 0x24c059800d0aa6 0xa94456401f84c6))))) (q (q (q (q (w 0x7a2049c36514ae 0x2f642ef8261006e 0xe8c0dc40b3802e 0x290c35c41e98166) (w 0x1d2c148806d0aa2 0x29fc23f87cd1012 0x150429f81eb074a 0x24c2a989d50a32)) (q (w 0x2982106c0b30736 0xa0411e8ae30bea 0x154c28c852511ca 0x2dfa107cc65002e) (w 0x210426487890316 0xa445ae81211956 0x8a63e688090e96 0xf441c6823d14c1))) (q (q (w 0xfdc114861718ba 0x11ec6328105041e 0x2cc0f4820d0af6 0x5c2a9851913aa) (w 0x24e131801f0126 0x98c00f82a50f25 0x174242882c8167 0x24c53f80b30c6a)) (q (w 0x98c00f80170aa6 0x7e2d98792802f 0x5e1318045002d 0x11612c825d0459) (w 0x2712049c61319c9 0x10bc28b40b38cba 0x7a61838686820b 0x1094106c06d1135)))) (q (q (q (w 0x68c14882bc841f 0x404172422980da 0x44403b837e84bb 0x69c348814b1796) (w 0x1142130c0e30912 0x107c0b742639402 0x12ec256800e84ff 0xa961608c0e8503)) (q (w 0x2102160ca890d89 0x1962172c7550086 0x111c53f439586e2 0xadc02e861e872f) (w 0xc601882c0873b 0x8c411a82590139 0xb2415582ad0062 0xe740038a8f058a))) (q (q (w 0xb062ab86350066 0x16e21cec6c9000d 0x20dc3eb85570582 0x1a160c39716aa) (w 0x10c439943a19472 0x164420987210546 0xc409f815f0ace 0x14941cf8a0d05f2)) (q (w 0xe842a985b10c72 0x112c2d5843b0872 0x5c165839d0912 0x2d5441b839b0066) (w 0xc61608219072e 0x57e24489110895 0xe5c160803105ca 0xbe2018c8130066)))))) (q (q (q (q (q (w 0x241401842c189c2 0x1dd45b5839c8063 0x1b40838b45032e 0x29fc24484470eaa) (w 0x154452c8841084a 0x5c018839b0066 0xc45b38a3885cb 0x80c14b822c872f)) (q (w 0x111c1cb80071846 0xb943eb8557193e 0xb9601880330f7e 0xc3a1cbc47b18c9) (w 0x16c419a80fd047a 0x10dc01985190aa6 0x20dc1cb861908f6 0x29fa018c03105ca))) (q (q (w 0x1122018c031088a 0x2daa172c43708f6 0x177a187c00701de 0x2d4a018c0330062) (w 0xc241774335820e 0x2a3c67642ef832a 0xbc21cbc0ef19f2 0x14942ef839f1932)) (q (w 0x18940e2439d8a32 0xe8609a80c300be 0x1b6432e88710695 0x41c16586ed0dca) (w 0x1e04269885b1336 0x27e410c80170a5a 0xe5e0ee83968697 0xd2c2d982250f1d)))) (q (q (q (w 0x49415b80c5002e 0x35cc19f878e844b 0x49415b80c5002e 0x136c1ff83e6874f) (w 0x33a4269845f17ae 0x1a6c4c588cf0f1e 0x8941d383671742 0x16cc42582cb0dda)) (q (w 0x31406480170696 0x712112c125056e 0x212c11d866f008e 0xadc06282190a5a) (w 0xcf416a8871024a 0x194c43d8ba10672 0x16cc00b81071836 0x196c48b86a904a2))) (q (q (w 0x41c1128c1b0caa 0x11e1a581a3002e 0x155c0e2c1dd0739 0xcf40fa4225993e) (w 0xb2c37680990d0e 0x16b4676423b8346 0xd2e0778cf90586 0x1aa42e8825506e9)) (q (w 0xc1c32a865b110a 0x233c19c823a84ab 0x1bb435482ed05d2 0xafa174c1a30596) (w 0x6dc1b742bf8672 0xba416586ed03ea 0x1b9434e865d026a 0x41c0d182bf0476))))) (q (q (q (q (w 0xcf404d8b7a836f 0x4d400e8771036e 0x8ec372869d0cba 0x68c15f82cb0dda) (w 0x2484112409b820e 0xb0a0dbc0070aae 0x248467686cb0b5a 0x1b645eb41f58aae)) (q (w 0x11c0db42258802 0x11e01880930062 0x24e08683ab08b9 0x32620dbc1dd05e1) (w 0x6dc1cf85250bb2 0x155c28c8c3303ba 0x25020dbcc9f19ca 0x1d240db800700ba))) (q (q (w 0x155c31a85570d1a 0x17141598c0c80bb 0x93c1178540836f 0xcfc39b422f813a) (w 0xa1c482874a8567 0x53e0a7800685d3 0xbb61438d71002d 0xd9e22c83d30a45)) (q (w 0x1d0c1768c510061 0x3112176c553050e 0x8f419d439d81ea 0xbb43468748874f) (w 0x1cda176c2870aa6 0x5c112c425044a 0xeae17482ed0e92 0xeaa1dfc4390ced)))) (q (q (q (w 0x10940a64287850e 0x343c44943ab8522 0x28f42ef43c18b1e 0xb0e1618006879b) (w 0xa1a1e7c0e30eb9 0xc621e8c7371232 0x17439e8beb0af6 0xbb40c98017067e)) (q (w 0xf44143891905d2 0xa1e30683c680bb 0x1f52174c1071705 0x26c3ea42ed98a6) (w 0x1f1204dc7d10f96 0xc243b442ed85da 0x542534319900e 0xf4e264846e87a3))) (q (q (w 0x1e2403682910abd 0xb1a1eac7cd1012 0x180c44785a914f2 0x340c25683d0858f) (w 0x641e843e78976 0x4160d781048033 0xf362a985190799 0xbc21e8ca070061)) (q (w 0xaf436881cd05ee 0x154c03685510522 0x11ec41681070f9a 0x2f443b58195002e) (w 0x29fc2428809000e 0x14640aa43e980ba 0xfa42ab85b902ab 0x23ca1f4ca7f000e))))))) (q (q (q (q (q (q (w 0x7ac43e813500b6 0x20b408380071492 0x6542ab801708f6 0x29fc242880900ba) (w 0xc241a5876a87e3 0xe5c30f434b85ee 0x12141f485570b72 0xfc21cbc00714fe)) (q (w 0xf04022825905b2 0x77454789111722 0xe5c3b581f519ee 0x16e430f85e70f5e) (w 0x29fc24283e90aae 0x6542324045800e 0xdfc3b5872b0f3e 0x3c406f80ef1a4a))) (q (q (w 0x187c1a580450182 0x202400385570b72 0x121423d882d020e 0x1e4c00b805d14fe) (w 0xf045c8404587d2 0xb2454789110652 0x1141ea41f58b72 0x17400b847b105a)) (q (w 0xf42022ca7f090a 0x5c022855318a2 0x1c0e28a7e84b3 0x96423d882c838b) (w 0x1160228a5914fe 0x11ec1c888830f0d 0x1b42a98c510062 0x11453f805d002e)))) (q (q (q (w 0xb6623d87ca84b3 0x71212cc25914fe 0x9641a5c55716ce 0x1dec036832084b3) (w 0x229449886b30dee 0x11412c8c510062 0x154c00b805d0696 0x12840b68b8a84b3)) (q (w 0x1bb427f84fd0132 0x266438887b0596 0x5b603683951295 0x41c02282590f8a) (w 0x1b9a190c01700ba 0xb2c376823b0106 0x1b9432d86a9143a 0x15443e840838cba))) (q (q (w 0x196437d80831442 0xa3437080988107 0x26c3e8805f060e 0x4c44a58135003a) (w 0x97c22984250106 0xc8408382bf180e 0x17400b8bd10a5a 0x8a200ec007008a)) (q (w 0x743ea88110aa2 0x24c401881f5039a 0x3bc00b810704b2 0x295c5e885b5061a) (w 0x29fc02e8453000e 0xfc3bd401d808a 0x74329894b0f8a 0x57412c82cb0dda))))) (q (q (q (q (w 0x11402e8017020e 0x96402e804513f6 0x11c2f3861e803b 0x2f4412c85570b72) (w 0x1c02284f500ba 0x2f44003401d803a 0x29fc23d8806807f 0x174022804304b2)) (q (w 0x7600e8a7f05b2 0xdfa02fc04300b9 0x2fdc30f83b50ad2 0x163c58485430466) (w 0x33e410182770b22 0x13d428c8beb01de 0x1c2dc8259008a 0x5b200ec01d0aae))) (q (q (w 0x174083801d1422 0x20e0228259002e 0x1f1416586ed08b5 0x1b9432d86a90fa2) (w 0xc21a81350cba 0xb2c376852d10f6 0x17408380451422 0x743ae8259002e)) (q (w 0x30c21a40038ce2 0xc3298335026a 0x284416586ed0d7e 0x5c02e8107008a) (w 0x1d743e882590f8a 0x127c5d64003803a 0xe8419a40998996 0x2194372869d0cba)))) (q (q (q (w 0x1d7412f80990006 0x14b408380830f8a 0x284400b82cb0dda 0x11402e8259003a) (w 0x201c02f87ca8007 0x11ec12c80450006 0x55430f400394fe 0x96402284f514fe)) (q (w 0xc2ab80070b72 0x24842ab81c4803b 0xe0018557003a 0x7626483371895) (w 0x62022cb4109f1 0x18341bd85e1091e 0x2c143c340838b82 0xf1c2b8824a8137))) (q (q (w 0x30e30b87ab114e 0x11145ec85d714ad 0x10e42e18c0c82ab 0xe3413e8ce082db) (w 0x6da0e2c5970eca 0x93c10483d70876 0x71420685911492 0x10c3e5843303be)) (q (w 0x295c30c860d100e 0x2fac2a985190f56 0xadc0628485105a 0x10e02e81250006) (w 0x8244fe81270f95 0x6dc04d83930d32 0x16440188a49049e 0x1eac00b8d6b081a)))))) (q (q (q (q (q (w 0x1214416842517d6 0x49400182b7018a 0x154c506863900ba 0x177c220839b0a32) (w 0xc542f040318086 0x4440382b50c32 0xb2c3e5821100be 0xc15b80c5002e)) (q (w 0x154c28c805d024a 0xbac041859680bf 0x30dc117409b848e 0x24ac02f809b013a) (w 0x2cc42e1816d017a 0x177c50684410062 0x2fac0aa8043079a 0x14642a98485105a))) (q (q (w 0x31400b82cb0f56 0x1740928003056e 0x12fc00c403188f6 0x26040a14043895e) (w 0x29fa02fc4d7069e 0x16cc00140318062 0xc018801e8137 0xc404d8834813b)) (q (w 0x27c05c80ae817b 0x224c2fd88b518e6 0x14641de8beb18ca 0x2be21b847b0062) (w 0x327c3ea85510419 0x11ec02e8197084a 0x2f4018809b086e 0x47c62240b9813a)))) (q (q (q (w 0xb2c0058009054a 0x11ec02e8125002e 0x327c1d340bd886e 0x2fac07e80af0b2e) (w 0x10dc05e85190aa6 0xc400182b708f6 0xc2d980310ee6 0xc42cc809d0172)) (q (w 0xcfc62a409d8006 0x35442068366815f 0x90415a823d1492 0xadc01880090676) (w 0x154c09f80110006 0xb2c28c809d08a6 0x138c00c4003802e 0x2e608285130a66))) (q (q (w 0x7ac16a83710d31 0x41c10c806d0006 0x2fac04e805d002e 0xe018809b0f26) (w 0xc3ea880f008d 0x1e4c02e809d002e 0x2dd2001c0310136 0x24bc57c4017993a)) (q (w 0xd0462a4031868a 0x1760f882a6808f 0x1f1204dc5b311cd 0x1a04ec77b0316) (w 0x12a457340bd863e 0xc07b846e818b 0x138c0e540f788fe 0x26244af40fd8006))))) (q (q (q (q (w 0x2564436877a820b 0x1cf423d87cb0752 0x1f3c15087cd0912 0x361427e411f8006) (w 0x122439e8127884a 0x47c15087cd0dba 0x1f3423d87cb1156 0x4fe5d3811f8542)) (q (w 0x4120aacc03000d 0x126c3bd84d7084a 0x1f34082c0030f9e 0x5b609f87d70542) (w 0x361439e80e304c5 0x47c0b680dd0302 0x1d7206ec2a10f9a 0xa843e680dd10ea))) (q (q (w 0x1f3c66887ca81bb 0x1f5c15087cd0006 0xf6c2648cce823f 0xc3e78795023e) (w 0x3740b687cd0fae 0xaa06ec2a1027e 0xbe4172411f84ee 0x347c3eb413f8086)) (q (w 0x21bc206896e82db 0x222c39e41b789da 0x4ca0e2c0c111ce 0x202065c0630196) (w 0x2bf20efc0a90056 0xefc6ae41f581da 0x22e41cf85110407 0x1cf41cc84b701c6)))) (q (q (q (w 0x6140c587230eba 0x8263e68181031e 0x311408983a30d79 0x113462784a905ae) (w 0x12040928453080e 0x193a108c09b086e 0x11c00380ef05da 0xd3c06085cd01fe)) (q (w 0x26c39e404786ca 0x1cf2023c0470453 0x11c0c58185079e 0x4e0098006808f) (w 0x11e02380dd0f89 0x11c117c2450fad 0x8ce0778006808f 0x1f142e682ed0606))) (q (q (w 0x30407f864e8477 0x11c3e68193067e 0x8a406e823b0f8a 0x484622858a808f) (w 0x51c21b84c68243 0x2c2c07a87cb0006 0x1cf402382d30f3a 0x1f3a114c87b067e)) (q (w 0x92e3eb857d0006 0x11ec21b809b189d 0x32343bd42598faa 0xdbc19b8ac10f86) (w 0x268a131c0dd0f8a 0x129413186a9119e 0x1c0778be10eba 0x96439e81a30b66))))))))) (q (q (q (q (q (q (q (q (w 0x11ec21b8c4f0476 0x96606e87c50faa 0x1f143528a1d1b1d 0x1d42131c7cb01ba) (w 0x95447b86e5099e 0xce40e280990cba 0x9a456087c3020e 0x98c1b78375066e)) (q (w 0x1cf43ae8d67094a 0x8ec47380ef17c2 0x1f143e887c70182 0x26600387cb01ba) (w 0x3d408385310f85 0x1ea409d40ef81ba 0x1b9436c865d10e2 0x3bc60387d1024e))) (q (q (w 0x1f3c00383e30132 0x3743e281a30006 0x1f2c3ea88ab0f96 0x21543bd412784b2) (w 0x28543658be70f86 0x147c22884c10eba 0x24fc6528bfb0b7a 0x49c39e848915ba)) (q (w 0x1c06e87c50006 0x1f541f182590132 0x1f0c114877a824f 0x130450a86cb17ce) (w 0x32942de851f08a2 0x1cf42448add127e 0x1c06e87c50006 0x1f541f182590132)))) (q (q (q (w 0x101209dc1270d42 0x301c09a825f0eee 0x287409d81a301de 0x49c35086a510e2) (w 0x1f443e380070132 0xf8c06e87c50faa 0xc3e782590f96 0x13041cf84508133)) (q (w 0x1f542d98098824f 0x38607080068133 0x2c1a04dc09b0fa9 0x1dec57c834509ae) (w 0x4ee06e823b0f8a 0x1f0c08e8be1042d 0x4843ea877b008e 0x1f5421b813b0fae))) (q (q (w 0x11e04d873d0132 0x1f12090c85f000d 0x37406087cb0a56 0x11ec023413b8ef6) (w 0x11e04d873d0276 0x26e1ec84eb06b5 0x299c09dc42513cd 0x3743e280030f36)) (q (w 0xe8c35e81130e7a 0x7044378057074a 0x264001809b0b16 0xa641cd843708f6) (w 0x15e0238b550936 0x1f5c023810516a9 0xab4003405780ae 0xc4d087ce8133))))) (q (q (q (q (w 0x1224377815e820b 0x1d3c488415f800e 0x716003844b08a2 0x64c0af849b0209) (w 0x41626980dd0f8a 0x41439e80ef1381 0x64c00187cf000e 0x16cc26980dd0f8a)) (q (w 0x11c02b87cb0ef6 0x63c1c340478faa 0x654064825081df 0x85e1948006820b) (w 0x1a0ebc1d7000d 0x7840034229858a 0x946188800683c3 0x1a12ac31d000d))) (q (q (w 0xb2400340e981d2 0x97e431800684b3 0x1a075c0eb000d 0x37c00340db81b6) (w 0x396072800681bf 0x1a078c0f1000d 0xaac00342638552 0xa6618b800684fb)) (q (w 0x1a0eec1dd000d 0x22c400341e383c6 0xa9e4e38006854b 0x1a154c9e1000d) (w 0xbcc00342ab929a 0xad64f88006855b 0x1a0bbc177000d 0x2acc00342bf9532)))) (q (q (q (w 0xb265508006858b 0x1a16bca6f000d 0x2a3c00342d992ca 0xbce57a800685d7) (w 0x1a183c81f000d 0x2c3400341238246 0xc465f08006861b 0x1a18acac1000d)) (q (w 0x305400343179802 0xc7e6148006863b 0x1a190cc8f000d 0x240c0034329994a) (w 0x2fe05f8006866b 0x1a19dca0f000d 0x1f7c003403d807a 0xd6e29080068697))) (q (q (w 0x2e1a1b3caad000d 0x59c0034371856e 0xdee66e800682cf 0x1a1c3c84d000d) (w 0x23ec003438d9962 0xe5665380068723 0x1a1cbc901000d 0xadc1984399927e)) (q (w 0xe8615b89448663 0x1a1d3c2b707c1 0x183c00343b597f6 0xf0628e8006877b) (w 0x1dba1e6cc95000d 0x4e400343cf856e 0xf462fc80068273 0x1a1eac46b000d)))))) (q (q (q (q (q (w 0x14d400341fd83fa 0xf8e221800687c3 0xc4a1f4c531000d 0x79c0034313856e) (w 0xfc65ee800683cf 0x1a196c32d000d 0x24440034035806a 0x7660ec800687e7)) (q (w 0x1a182c305000d 0xbc400340d781ae 0x9b6136800685e3 0x1a048c2b70121) (w 0x2bcc00342b7858e 0x1e4bd8006858f 0xfd60ad84950395 0xb3616a834d0599))) (q (q (w 0x6fc69a80830c0d 0x18643d588370b82 0x15f45da88368107 0xa14476434d8af6) (w 0xc417854d0712 0xd2416643f78c32 0x231c0e881cf05a2 0xba409a42cd8afa)) (q (w 0xd26036869b0cb6 0x7c41a48b2b0f0d 0xd260c08003105e 0x7c440a88310599) (w 0xb36001882f0a9a 0x6fc4f7857b07ed 0x20dc2d988350b82 0x7c43d58349059a)))) (q (q (q (w 0xfda0dfc003105e 0x21ec1688337069a 0x7c412483490cea 0x16640df8003105e) (w 0x926631882c837f 0x3e00a800f1af5 0x97c05b805506fd 0xe5c131812105b6)) (q (w 0x9ec0544055801a 0xb3615481af04e6 0x6c20acc49302b1 0x149a0d8c345052a) (w 0xdf4141434d85d6 0x91e123833309de 0x7a2141c48706d9 0x2c2c0a241e985fa))) (q (q (w 0xdb626f85648667 0x2db213fc27f02f1 0x1d4430437d8602 0x1d607480bf007a) (w 0x2fe0928b0b174d 0x49458583d10c69 0x3a416185af01d2 0x129418f882c87ef)) (q (w 0x71c49c431f8936 0x6cc199834b09e2 0x2f2c03f41c7824a 0x10940e383a30702) (w 0xf54410861d105a 0x3a4092831f1616 0x1da405f883700ea 0x1d60fd8835017a))))) (q (q (q (q (w 0x4945858bcd1041 0x10ec1f886c701d2 0x201c1fb80750b5e 0x1e1c077883680eb) (w 0xa3c001882f1746 0x924403407f8f96 0x1e42ea872900fe 0x51a005c00b105a)) (q (w 0x2424582d90246 0x39c5cd88350b66 0x1e1a005c4f50016 0x92203cc29b069e) (w 0x3841bd407f89ea 0x201c1818319017f 0x3be1a2878681cf 0x1fd427880e7049a))) (q (q (w 0x1534148857d04b6 0x185c3088835106e 0x1f2c03f880718be 0x2b5c0058003105e) (w 0x494585400b8916 0x2a9c53e407f95ae 0x201c1a2885681cf 0x1fc3e5854d09ae)) (q (w 0x20b4001882f0afa 0xa4c46041238016 0x48c0d98729084e 0x20bc26b854d0afa) (w 0x1f2c005882d0006 0x2ee20e3c18100fe 0xdca124c1251616 0x936148833f1ac2)))) (q (q (q (w 0x15cc03082f716ad 0x18344bc8b610992 0x2f2443980a48527 0x9343fa82930af6) (w 0x18342e087ab084a 0xc417854d106e 0x201c148800b105a 0x924052c07f0f96)) (q (w 0x71e41a81c70302 0x71a124c6131041 0xd9c27842d98b66 0x20bc12687f507d2) (w 0x201c03f87cb0006 0x9240c082d901d2 0x48c1f181d8849b 0xb6412688370f56))) (q (q (w 0x1ca4252807a83b3 0x76c0d481b30ed2 0x1fd44418715119e 0x93441b81c703b2) (w 0xc6203dc00b105a 0xf0c4a38729034e 0x1c5c355807b100e 0x7643fa81f11106)) (q (w 0x20bc0e3824d106e 0x1f2c005882d0006 0x348a03dc18100fe 0xf9435488cf094a) (w 0x1ec3c341a9851e 0xd94091878680f7 0x1e1c0c980a48247 0xd94005882d0246))))))) (q (q (q (q (q (q (w 0x64c16740a58b32 0x1da2091c0f51272 0x16c0708b37033a 0x29403d8149028a) (w 0xa44005882d0a9a 0xc41787cb03e2 0x39c09141b380fe 0x2c416807b0366)) (q (w 0x20bc3e581f10522 0x48e03f87f50006 0xb5417b86510c7d 0x29f40f3872901ea) (w 0x1ec00480e50696 0x7c4005882d014a 0x1fc001882f0f96 0x26e40d487288367))) (q (q (w 0x35c07080710ed2 0x6cc49c8149028a 0x2c4168123067e 0x1fd43e580a500f6) (w 0x2e0928b0b00fe 0xfa2038c0a506ce 0x2c03884f101d2 0x712005c0a506ca)) (q (w 0x208407481550bb6 0x29400588351616 0x1d4005c07b024a 0x115441a40718b66) (w 0x2e005880700e2 0x1c609682e90fe9 0x181203ac0df0451 0x1a1c46c407b9236)))) (q (q (q (w 0x58401182ba80ff 0x194a011c663122e 0x19241e040a587de 0x1fa06bcc4b066e) (w 0x94c14488cf05f6 0xd14286871506de 0x35c3eb857d1aca 0x1f3c3e387950fa2)) (q (w 0x3743e2819d0006 0x22743e1407f89a6 0x3743e2877b00fe 0x139427080c480ff) (w 0x35e27682f8818b 0x7d41888b3b0eb9 0x2e0206fc0dd0f8a 0x126c212812391ae))) (q (q (w 0x64c26b80df16aa 0x3743e280030f9e 0xf3c13240df8ef6 0x7d418888050d7a) (w 0x10dc0018c4d1972 0x6dc09f412d88f6 0x1f5c306809b02ab 0xc09687cd01be)) (q (w 0x2ff206fc47b086e 0xd140c9812d884a 0x132400187cf0afa 0x10dc23d80df18da) (w 0x5863bd80dd0f8a 0x5860b08c6f0f99 0x1f5c04d84ed027d 0xc06f8c6d02c2))))) (q (q (q (q (w 0x1f5a06fc47b086e 0x1f3423d81619732 0x1dea0d4c0df00ae 0x1f1400187cf0062) (w 0xf6c25b82ed0352 0x37402b87cd0f2a 0x84439e41a981be 0x15c3e687d50352)) (q (w 0x11ec21b80c501be 0x15e06f80570f9a 0x882062c0e902bd 0x58206fc7231412) (w 0x37c0d782ed0062 0xc3e7879b0752 0x60424280dd0f8a 0x307402b87cb0202))) (q (q (w 0x42c1be40318ef6 0x137c0d840df867e 0xc0441086110fae 0x3140d587230eba) (w 0x604018873d036a 0x15c3e580dd0f8a 0x10bc10140318ef6 0xdbc034823b05da)) (q (w 0x1aac1a284850a1a 0x15c3e585390e2e 0x82406e87c50faa 0x185c308824b0fae) (w 0x1f1401885110a26 0x1dec24284f501ba 0x14e41a28b1e8063 0x1f2c176822f00d3)))) (q (q (q (w 0x12dc3ae818500ae 0xc425a80dd0f8a 0x115c02340318ef6 0x1fa062c0310f9a) (w 0x1cf453386e50d56 0xf1c24d80c50912 0x3743e287950c1a 0x1f3402380570f96)) (q (w 0xc6b1407f8062 0x1fc3eb87cb018b 0x1fe01887cd00ae 0x130c14380c50fad) (w 0x1e54023807f0eba 0xc43e680570f96 0x1f3406086008063 0x27408089c11886))) (q (q (w 0xc426480dd0ef6 0x1f2c00187cf0752 0x18340b6407f80ae 0x1cf45cd88210f9a) (w 0x1f2c00187cf00fe 0x15943e7407f80ae 0x132402b87cb0006 0x310a062c7d70062)) (q (w 0x208439e809d0202 0xbe422883a90182 0x13a4271877b0952 0xc3e780dd018a) (w 0xc426480570f96 0x1fc02387cd090a 0x18442b287d6813b 0x1fc02387cd013a)))))) (q (q (q (q (q (w 0x15c3e580310992 0x4b2018c0030f9e 0x3ac0bc40478346 0xf741dc4057810e) (w 0xc1ec847f14a6 0x27608387a280ff 0x170432383710bc1 0x98c1cb82da818b)) (q (w 0x2b2430c85e481bb 0x135c0c386f10e76 0x30c2096cc1d0e96 0xcdc09687350c32) (w 0x1cdc1ac875506ae 0x4b639d83530ae6 0x4b439d894107c5 0x57e1ca8030825b))) (q (q (w 0x144025850502d1 0x47452282df08ea 0x98c52f847f129e 0x3e4081862082c3) (w 0xf8c30c8d4481f3 0x40e131800303f6 0x5a60018879105d 0xc8a0b6cc7b0061)) (q (w 0x4c4432806315be 0x5e632d88cf026e 0xf7a0c3c1dd0061 0x6b439487870856) (w 0x130c457838b106e 0x1eac193861b105a 0x2c3a48003105e 0x1c0c3c341a98c32)))) (q (q (q (w 0xc41788af106e 0x360a0d5c00b0e92 0x2c3a481db032e 0xd2404887f4835b) (w 0x2c3a48003105e 0x2ed413b83890062 0x2b2428581ad10ce 0x20b40d5832503f6)) (q (w 0x1864018800b0f56 0x1d22048c1a90ed2 0x1120d5c00b037e 0x179c3c381db069e) (w 0x6ac0fd80830afa 0x65c001882f0062 0x1d240d48769105a 0x3074048849b0016))) (q (q (w 0x40c285808e808b 0x20b40cb80310f56 0x2c3a481a90ed2 0x1fd460e80910936) (w 0x126c1434045808a 0x15ec4608bc90992 0x15343d58293084a 0xc41488003105e)) (q (w 0x201c00587490346 0x15f41034083808a 0xc4178083106e 0x11440380310522) (w 0x14bc69d86588107 0x1b41388633026e 0x23e0d182910a9a 0x20e0418c1d1059))))) (q (q (q (q (w 0xc40b480c3106d 0x20c3fa8045100e 0xa4403886948123 0x20dc3068d35066e) (w 0xc41781f102d2 0x20c3fa809103f2 0x2c3a48045100e 0x7426e40918062)) (q (w 0x1d24212806d1812 0x20dc148854d0016 0xc41781f102d2 0x20b404187f50062) (w 0x7602288070122 0x20e306804598f6 0x482048c1dd0f2d 0x20b2061c315183e))) (q (q (w 0x186402241039a0e 0x76c1a28046808b 0x11440388370f0e 0xc41788370afa) (w 0x40c00587490106 0x564190401d803a 0xc741c980bd04a2 0x3a41568335079a)) (q (w 0x51c0268bde808b 0x11e23e80e9022e 0xab402383a30089 0x8d401840458016) (w 0x20e1f18120809b 0x53a081c3530241 0x9f417a4047808e 0x5662d482c2829f)))) (q (q (q (w 0x219c1278a930705 0x18d424483d082d3 0xc20d4c3990b5e 0xbc1bf41ab95ae) (w 0x1120d6cbcb0296 0x15343a341b19ad2 0x318c2f381b08367 0x6c430988408363)) (q (w 0x2cca0d8cc631042 0xf842a8839b084a 0x71409c805b0936 0xc45e5814b01ce) (w 0x76c1c0803d0912 0x318c02284530362 0xf60d482491042 0x12241c081110359))) (q (q (w 0xd4c18288210242 0xf40d48255079a 0xfac018403d81d2 0x39e0f889ba808b) (w 0x99209cc5b30079 0x44e24180030226 0xc20d4ca4f0fed 0x1d9c26341ad961e)) (q (w 0x120cdc4370336 0x10dc08c8a3718ee 0x1ffc29b81ac800b 0x211c4298adb000a) (w 0x1e4c3c7875b169e 0xc24185dd0336 0xc68f8846800b 0x2c2448ba710a6)))))))) (q (q (q (q (q (q (w 0x214a002c793000a 0x347c3fc419b9a3e 0x4e422a80048363 0x4e60718282800b) (w 0xc20dac5590061 0x7fc15441b78462 0x6fe131893705b6 0x1e1404380770141)) (q (w 0xb6c08a811104f6 0xaa448d81bf13d2 0x38416182b507d2 0x33c13187570e3a) (w 0x6740c981a512a2 0xb7a0e2c3650302 0x98c4ca835f0426 0xa9c12b8982838f))) (q (q (w 0x98c48d82170112 0x5d424b860a83b3 0xf9c2ca80150f6e 0x224051842d085e) (w 0x520eec0510096 0xa8c05a80a9085a 0x26bc127814f02ae 0x14410582a903ba)) (q (w 0x71c0ec82e30096 0x1cd41b280cf04c6 0xc5418b891a816b 0x61439a8365019e) (w 0xde413f41578e6e 0x71e12082170112 0xb0c59185030599 0x98c3088b9905b6)))) (q (q (q (w 0xaaa0ecc0cf1236 0x1d2c0ec8081005e 0x2d40ab838d038e 0x7143a583650302) (w 0x63c38c81850e6a 0x2dc0a740818e6e 0x97c0ac824f0dc6 0x4840df81ff038e)) (q (w 0x1cd41c6839701ba 0xa740eb822a816b 0x81403982db1236 0x63c38c8081016a) (w 0x6041318737030a 0xca2039c365019e 0x1e12040c26303ae 0x39418340b586ce))) (q (q (w 0x204162811106fe 0x1cc0fe8365019e 0x84c2458a6c8103 0x2d206ec2c902ce) (w 0x1e2406e81150222 0x7140c08185016b 0x1ca06ec08100e6 0x27dc5f340e59746)) (q (w 0x1dc48d89e905b6 0x1bd40708087038e 0x444072876b0e56 0xd940678263022a) (w 0x20406e80b5031e 0x2d60c081c500e6 0x504070848b0ed5 0x59c109804b14da))))) (q (q (q (q (w 0x20406e80b50592 0x1ce0c081c500e6 0x20603981950a29 0xb7c109835f0241) (w 0x245415340b584c6 0x10b404a80a701bb 0x85c25684bb002a 0x18440e540158112)) (q (w 0x540ba849502b6 0x246c1ae82170112 0x2d409080110ef2 0x1cc0c58181033e) (w 0x36c3c240158102 0xb141cb820503c2 0x54090889f05be 0x1cc0c582630102))) (q (q (w 0x1cc0c581a30f12 0x14441dd8414802b 0x13a421680970b26 0x5cc24c800f0552) (w 0x307c05b80bb0116 0x3e52587790f0a 0x3740504081862a 0x246c1ae82170112)) (q (w 0x3c040804f0092 0x47a007c4b70ef2 0x26c305850f0806 0xaa414c83f50b8e) (w 0x139c02b81711122 0x14a202bc08701d6 0xc6c0518b39005e 0x246c27380970b26)))) (q (q (q (w 0xa8c015402f8ef2 0x5bc30580550806 0x15e401782a9135e 0x15c25682811386) (w 0x71c046832d1236 0x4743c280eb010e 0x1de400784e70236 0x62c00a8789033e)) (q (w 0x60403981250346 0x62c0ca875706ca 0x6544d8400f80e6 0x5428a8734802b) (w 0x1e240c5874a802b 0x356c3a5402f92a2 0xbfc00740559ace 0x66403b871c801f))) (q (q (w 0x1c6a02bc7570f0a 0x6140c7801b00ee 0x2f2c0a5811100ae 0x122c0748181028a) (w 0xd9407082be8037 0xdfa02bc01b001e 0x1ce088811506ce 0x4f413182d706fd)) (q (w 0x60402b81150222 0x15c039814080af 0x6e00d80e10302 0x4441b3823f0de9) (w 0x1e2202bc01b022a 0x38444340738036 0x3c02b807306f6 0x64c05f876a80e7)))))) (q (q (q (q (w 0x6c02b8073030a 0x15e017801b801e 0x1ce39d818b0ef1 0xc3c58bb70061) (w 0xe5413182c30182 0xe443c2811d0f0e 0x1cc15480f50316 0x256c3a440778036)) (q (w 0x1d54161838d023a 0x3d40ae80770e6e 0x3c03982a904c6 0x8cc16140778036) (w 0x3064018408184c6 0xcdc13c82750122 0xc3c5800f0f22 0x1b420b864c810f))) (q (q (w 0x1e1408d878703be 0xc4001878b01ea 0x292c03f89c28113 0x9cc13d80890056) (w 0x21c18a82db037e 0x62c04082f70552 0x60402b807304c6 0xbdc60c402b8036)) (q (w 0x574131838d0586 0xc41a280030e9a 0x1e6c2be88e280e7 0xc43a68755082e) (w 0x20413a80a88103 0xc5403b874909be 0x2408e804f0092 0x1d541a2800300e6)))) (q (q (q (w 0x3c00d802b0e6e 0xdb43a640098302 0xe3418340498006 0x1243a4811d0372) (w 0xac39b87550012 0x260ae801b001e 0xae38c818f0e6d 0x240cf80090036)) (q (w 0x6c0cf802a8013 0x118433a821c8057 0xc40e6854d0522 0x7ac1548205054e) (w 0xb7c1648337071a 0xc090837b0e9a 0xd9413180cf0eaa 0x240ae801b001e))) (q (q (w 0x15f437b8af08093 0x1e443c587870c7a 0x2a420b81610f36 0x1441028031156a) (w 0x6041b2837f0096 0x36c0758003001e 0xb7c16482a9054e 0x98c090837b113e)) (w 0xac0048057001e 0x6c00a80490316 0x13 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,421967749017621098016838501415330152333316),(1,231),(2,1581209),(3,106114818875444),(4,100609676443681),(5,14362550358),(6,163),(9,123709487816756),(10,85772108046369),(11,9445881521098660233415),(12,14631420108),(14,16980295766),(15,16912220213),(16,56831149707677812535844767440579002384),(17,1032460128606800371649442119685),(18,96718751479049958212427805),(19,436875554885640197),(22,1585335794820972573),(23,123155503390753),(24,1376296),(25,17047003262),(26,138548733771828),(27,14429757573),(28,548888),(29,38386973832963681350393873),(30,12953264180),(31,16979828788),(32,12987070831176628543513),(33,16980353230),(34,17114341416),(35,7969961817126772834356),(38,1044931881580167208),(41,15436669071),(42,1008892088639037473),(44,126457663250599),(46,10920936398135492943908),(47,4685909887870237401113),(48,3579091724402780610592),(51,2398355975300804952081),(52,4685864843627962040351),(55,572010485164548127),(56,117659958190103),(58,97867541930036),(60,529876724267667649341090619430),(61,77380661420844620061180066),(62,1585335794820947993),(63,15101288663),(65,869295344269312052),(66,1400655222401368105),(71,3800466164084902141972),(73,1540282755446136839),(76,12013690932),(77,1148544363515281623),(78,4685936913316963606553),(79,14899929238),(82,1265568123831263254),(85,972895731106226324),(86,864760954356424768),(87,37781330187413862662529046),(89,1950141653927010324),(92,633902377437140877203553362065),(94,106115556941876),(97,7896062248092404195380),(98,5192928284427907756267380466221109),(101,1261037034399776773),(104,1033125766064871882756),(105,31435650401716857225871368),(107,1148540515157467333),(111,26296534901074885502820381),(115,257522660963008507887502041096),(116,10268876852),(119,963840145017544767),(120,10000310324),(121,874017103607209583076580728841),(123,1153045214564901024),(124,14351864157159685283844),(126,140754602959067),(129,7121267465752568578100),(130,96725429056282854917644313),(135,16913276981),(137,14429659283),(145,2576121064631774460093695560777759),(147,118761014403220),(149,2576123542324171682469133957726216),(150,869299743725125656),(151,16913277052),(156,123705931047065),(157,1589827849576562756),(159,139102852407502),(161,12987079838375883300889),(166,4612122911576070422557),(170,77380661434344426041958610),(172,138001326964788),(175,103366374359080),(180,633902378359356468307674103970),(182,2097192),(187,1139514621251829812),(188,71282427402458384661454701247846359060),(189,83568722632727),(195,11073388584),(196,118209782268051),(200,1035927981531652233),(205,9372080964727183515735),(208,8302034751047790207121),(212,968380034971336758),(213,1769512),(214,14429659176),(216,8486321998864073809974),(217,4685936913316292403231),(218,1908776),(219,1044926384022028328),(220,118209782145156),(222,38387453524891682654838825),(224,140202162643094),(225,26296534901074886576562205),(228,4685936918814521688095),(233,1315075283132653581),(234,118761685459077),(235,95119098552372),(237,139652338819167),(241,11611185204),(242,869298643609600052),(244,15089999660526313381934),(246,118761685418117),(247,11806479192865823432745),(251,1396172513696210991),(253,139101174472756),(262,4381532852078096414519323231780889),(263,534855084482189503722886004761),(265,1035923583082487942),(266,1035927981128999046),(269,29319919473864321951539220),(274,5608247095404676964376),(275,999917325649092740),(281,10537312308),(284,4685909879624235745311),(289,29319919473851127208026134),(290,2089185),(291,42374254122180900571708623038769758350),(295,102266259734690),(296,106115557187636),(300,103365100077108),(301,38387453524891682856165417),(302,3579060207450451075097),(304,100615851286673),(305,12282388532),(307,104465886683271),(310,1134989028707237940),(311,906265805156997957200971833399),(318,12550823988),(323,1148557008100360354),(325,1134975282328625239),(333,4685968447862754230310),(335,106115154288692),(336,1843393),(338,990910679371423796),(341,100616321007668),(345,684582881716527128),(347,5192928279894546622197356578373684),(348,2398346968101818671124),(350,257506036793989633953746829320),(352,1013432526134952133),(353,103366039601204),(355,990910679371456564),(370,14765711556),(373,124805576818740),(375,4611978774945101717526),(376,1044954423179378740),(377,1139529467074682932),(380,14631420101),(386,100616321048628),(389,11363433064927097757716),(390,869298640253255708),(391,106113879220276),(393,702645114753835061),(394,104465886666804),(395,100616925061172),(405,1720444883556900943),(407,226505905651744),(408,7084410015748688412725),(410,120960708714548),(413,100616321081396),(419,12102523335812036231172),(422,1044942876696543284),(424,14093884489946221633567),(426,29319845686869884097708052),(429,140754468184116),(432,105565935550637),(433,17114833049),(435,100615582687284),(436,111225160369684151410352161),(437,11806208975237504294929),(443,1148557006153900192),(446,19647332212729982784610326),(447,9798992004),(450,76166901892176011747131414),(451,77075773193358563994927127),(453,77380587498735597725696160),(455,120960977666244),(462,972895731106570263),(464,9334737104521325355032),(467,633901772974222062692798234677),(469,563003284097671197),(470,1585335794821341216),(471,1153060608465920216),(472,12101528030948404568089),(474,6567730009707427373108),(475,11806479192864883712025),(478,15570346036),(479,120411020042388),(480,1148557005482639412),(482,10330568530181809758233),(485,12101532530699741241369),(487,5756068781163868618805),(488,8597155631329501675572),(489,14430027871),(491,932334193106534532),(493,122060556394658),(495,4685936918815528181785),(497,869299743725207604),(499,123709890871453),(500,864791743836618804),(502,3837386676580274069545),(504,11946467380),(505,116009483796532),(525,572014333119815728),(529,1585320401323008032),(538,1787965337627672585),(555,17114833112),(567,14899929286),(584,105016045478050),(610,1153060609606656157),(614,119688342092277903713206338),(622,2109610787560103620623638798213128),(643,1135030266232430748),(665,9445746396616225054880),(667,4685936917164583100447),(669,19647073881740212246355976),(670,118761685811348),(674,84628017354219986402648089),(687,26296534901072136656592904),(689,4685896380920317272089),(690,69825901346903),(693,1013430327178879126),(694,38385793065683884760547336),(695,37480722203628425615786028),(704,1441187619047702569),(705,1067481219557163156),(716,138552827101237),(718,1657456061760471088),(720,16980385980),(722,31435023104301719850483720),(740,38385793097212930845515784),(741,1148557007093506231),(756,15089828501747556081668),(760,4685936901222000156720),(761,1148557009173881015),(763,257520848090832964249748480025),(768,16980385940),(778,5608377720134768689176),(785,4685909874125201203225),(788,77378373754336014643904687),(789,14499618272979467206722),(790,1823994134176776196),(793,1771072099553707761684),(794,1900697),(795,31435871731111196889497625),(797,1445714860993806384),(801,3837359667077674434568),(805,1143998427991883804),(806,463918595743858696),(808,2629943),(811,10920940892388331929625),(813,3514649),(814,3547417),(815,3318043),(816,3350811),(818,3547421),(820,3547423),(822,3252517),(828,31435023104301719850500104),(829,3481897),(831,3547433),(833,1783483730447679532),(834,122113314269300151913193504),(838,1900759),(840,87971199107220),(841,3547445),(846,3547447),(847,1153060607593480340),(853,3547457),(854,3252549),(855,812120100425360858483253100548),(859,3579060207449779937300),(863,14610298737421724516418),(869,1135012671898640540),(870,138553900974133),(885,572008833883758614),(886,1491011),(893,3481969),(896,9445872494655737176221),(897,572013784034697241),(900,69521499201579596099428377),(901,140202229071968),(902,3449129),(903,572010484359241759),(911,83572547723273),(915,1396172513025007638),(930,1265559328744988697),(941,17114521793),(955,1540287703248216083),(966,193528878342176),(969,16912449632),(972,9408852906269715611783),(979,262463237744553761984097697801),(980,1540282755445891091),(982,31133049881308641494245398),(988,1396163716931960851),(990,732948758678933967724783665156),(996,1153061709319733421),(1001,1481698022776799240),(1017,9408663734191759048854),(1030,77380661308242536427020448),(1040,2097305),(1043,1337638912679927846),(1045,1134975281656963095),(1058,869283249305419806),(1064,1148557007965921437),(1068,8486204919017993150497),(1069,423386195876323335),(1074,1585320400316006429),(1076,28412966809682178847457288),(1077,3800466176179530096665),(1079,9408812373322977894598),(1080,3383639),(1084,572013781887410217),(1085,3383607),(1088,2287643980713353723924),(1099,31133418946813196778070041),(1102,436896996973273119),(1104,3383679),(1107,140204713017564),(1110,141295566454848),(1113,869295345343234198),(1114,141304357945408),(1115,141295700901952),(1117,140204712886460),(1118,10920940888539839766533),(1121,122113314174702019414515744),(1122,140204712984792),(1127,3514721),(1128,2892097),(1129,83569393541149),(1132,1010265461440143036156815343645),(1133,11363487112520941248532),(1134,4685864843627156725785),(1135,138551350526005),(1147,262470492037476332793191841836),(1151,138550679355445),(1157,1139529467074683033),(1163,3416373),(1165,1148522920622260386),(1166,9408979010347682152478),(1167,4685864843627156733983),(1168,17114833128),(1169,725163659088871452),(1171,3383655),(1176,15237582615368918556697),(1177,194070111248406),(1178,819708464871432246),(1184,138548666081304),(1189,1261030437799796758),(1192,83569393803297),(1193,9445881521098123124919),(1194,38387195238940657437827113),(1196,3449175),(1199,210015244574814),(1203,3449161),(1204,2892105),(1205,31435650392705809076453384),(1206,31435650401713008331194376),(1211,3800466176178926116886),(1212,140204713033950),(1223,999917878961823879),(1224,1153061705090981983),(1225,16980443361),(1231,29319919527907518889558048),(1237,463918594066292758),(1239,1148555905367113890),(1241,29319661174411294549549081),(1242,1441249191900184608),(1246,3578983638010448625672),(1248,3800466180030907809814),(1257,1477234008789426201),(1258,15571017881),(1262,65287639629425769961357321),(1265,33249445004549917436936224),(1273,1396151622304055327),(1276,864744459064320025),(1278,3481929),(1285,29319845686869884097691656),(1288,864776896871931929),(1289,18740379517029239962648584),(1299,11437274089914821238809),(1300,1153061709319880894),(1302,8486430124843791212694),(1303,1261037034869563397),(1307,1035946124077375622),(1315,139650863194285),(1319,15101255873),(1322,255035295425001063863829135382),(1327,109413689344135),(1329,314470321470415540720478142508),(1331,1585320401322909721),(1333,123709958054086),(1340,1049457474527338644),(1342,972865490711134341),(1347,123709958054038),(1352,11437373174605322436639),(1355,13208364209916567281702),(1361,38387453479834795660148768),(1362,140204712845465),(1364,314467903286622320447688351776),(1373,945851479941213921694813511790),(1374,15101264065),(1379,1139534415280095380),(1384,1261090910469521416),(1385,9297978754048064987190),(1386,9298194926832661831741),(1388,968389374981496855),(1389,2097367),(1391,14647012062339038109700),(1392,1720444883154198590),(1394,1441187618913329184),(1395,990911779286171854),(1397,1657385142521823273),(1400,13577299091389214629929),(1413,14563328024),(1420,1589793210597842966),(1422,12101532530699875459097),(1424,108312969494662),(1425,77380661294713593589498018),(1430,76170591758970140002320532),(1435,257511175503540295367743766536),(1437,4685909879623765975069),(1445,4685765761687045275670),(1446,7261652348774667755357265938145318),(1450,14765711508),(1453,257506036793998641153001570312),(1454,1008926177124515936),(1456,77380661434355418943291554),(1462,2398355985748178763798),(1463,1010196854899879905402200621122),(1465,2109625634075198725154377962881032),(1466,9445881521098660233422),(1467,4685936901222134317088),(1469,14905446628856175190060),(1470,1144052858851360960),(1471,38387453479834794720493599),(1477,119687567288493311217205314),(1481,17181630617),(1489,17114603673),(1491,17114529985),(1493,7969817696441138839687),(1497,8191327264458147291289),(1500,16980312257),(1501,227056064118871),(1502,7969961814377993674887),(1504,8486475169637499846790),(1508,33249297399069380650074144),(1513,1855536379099578448),(1519,118761685827734),(1524,140204712665245),(1526,16980304065),(1527,972865490711117847),(1528,1148555358832697534),(1530,227054990180374),(1538,972895730301067399),(1543,120960776290437),(1548,4685936901222134415401),(1550,2072801),(1555,10330415389101976133654),(1557,972865490711109768),(1558,126458737123534),(1562,1540282755446136851),(1565,8486186890875252695064),(1567,1396172513494884393),(1570,972895731106570390),(1572,120960708747417),(1575,118761350340756),(1584,972865490711019653),(1587,3800421130838347161622),(1588,1585389670891126816),(1591,16980386007),(1592,11806353092075787255839),(1593,14899929223),(1600,14093884482798926438455),(1602,11806353092076257116189),(1604,139102650605721),(1612,138554371571901),(1620,69521425955105635693084806),(1626,3800466176181140709398),(1628,139103322169477),(1632,2535563670948496279326200072478766),(1641,1008876142432354391),(1662,1157551556527964224),(1664,69517920537732896744988713),(1675,7342628397935618048132),(1677,194070715285591),(1678,3800466176182147620895),(1679,69825901371479),(1694,8486367034860347514944),(1695,436896994691325972),(1700,131407076245671),(1705,4685909891718998056985),(1707,5571340096456160911380),(1719,463918594066292761),(1723,17114833001),(1729,3579091711206761898004)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2544196 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3e27584ed0031 0x3f200dc00319f9 0xc616402b8c22 0x13e0018b748093) (w 0x34a028c3030769 0x6bc05c4057899e 0x8e066802280e7 0x203bc23d048d)) (q (w 0x75c018400183a2 0x21e14b80308103 0xc2044c1ff0061 0x814018408b8402) (w 0xc61168030811b 0x84a048c2190429 0xc42140958432 0x1d34002880a812f))) (q (q (w 0x194463840a18006 0x28e19f8291187e 0x88c0f980290d5d 0x256438687770cae) (w 0x259c1d8806d0752 0x52408a837e8053 0x99c1bf40a79856 0x3541bf40b5814e)) (q (w 0x2f7c6228a2c816f 0x2ef405b40b9886e 0x29f408c8149028a 0x2ee001880a816f) (w 0x16417085ff0b75 0xc08c8bb308e6 0x263c04a4059988a 0xb740da835f0bfe)))) (q (q (q (w 0x4642dd89d505be 0x19440f740bf8006 0x2b9a067c33f13e6 0x704069cb5d0982) (w 0x35621b80030136 0x34e21b84ed01a5 0x2ba06dc0ed044d 0x1d6c40440af805e)) (q (w 0x6e43fb80af01bb 0x14f407a87890746 0x26c3d780d301b6 0x2dca057c0d50006) (w 0x34e2a5806d0522 0x34c06dc1b50d19 0x20e43c4802f067e 0xcea070c0030e96))) (q (q (w 0x372072c11b1642 0xecc07287f701c2 0x130429e8b5d10de 0x26c05782c70466) (w 0x2be06a84370006 0x23142618583114d 0x206ac0e30f26 0x21454840018672)) (q (w 0xf42042c1f1067e 0x21417b80510b5e 0x2e608c80b880a3 0x16bc21d8bab06fd) (w 0x7dc000805c81bb 0x21ec33d82d10f72 0x60f8868b0d1e 0xa4441681c30f11))))) (q (q (q (q (w 0x10dc0aa40e19012 0x3ae1d283d281cb 0x2aec26481eb1699 0x15f449388a112be) (w 0xd141b5872a81db 0x29e63080a681fb 0x3a418280dd14f1 0x176c15240dd8b7a)) (q (w 0x345c602837e8223 0x3c401b82aa822b 0x47e1488a54806f 0x252090c4371781) (w 0x46c0c482dd04f2 0xd9c06e40958562 0x4f624481aa81bb 0xabc1708089049d))) (q (q (w 0x1e22044c7f31236 0x3a42de870b00a2 0x1440480031072 0x1c2a028c489027a) (w 0x1daa0a0c4890b66 0x122400280d501c2 0x4f422980510b66 0x12240a080dc80a3)) (q (w 0x2102028c0510fee 0x20e402880d599a6 0x61c15540e18006 0x3540da89208283) (w 0xc20a4c0031072 0x17b20a5c2db0922 0x1320a7c3430b12 0x22c025824f0102)))) (q (q (q (w 0x139c3cc8ca88097 0x11e45358609081a 0xc2040c4e7086e 0x384416404b8096) (w 0x68c00487408117 0x1e3c0c6875282ab 0x56e045874a82af 0x3e4094866b0f79)) (q (w 0x29f405a40f9917a 0x1fbc01e8740816b 0x3a42ed8046807b 0x313a023c47d066a) (w 0x4a621b847d01d2 0xc0441f8c890ed5 0x2c40a841618606 0x23da0a8c17f02fa))) (q (q (w 0x3a0b3ca6306a2 0xa1c30685c1098a 0x9ac334815082df 0x16240b38aa30e2e) (w 0x340b74151846e 0x1b64450832a82cf 0x5be20c84d509fa 0x3a0b8c56713c5)) (q (w 0x5ce45382870ae2 0x4ee212813b09f9 0xe9437280b317bd 0x2ce212813b09fa) (w 0x67401281790d51 0x3142bb83308277 0xa1c45d860d001e 0x3160068003114e)))))) (q (q (q (q (q (w 0x4861e783130241 0x5d63b680e30e99 0x15ba0bcc64b0ea9 0xc2c2d18af10afe) (w 0x1a8c35389170df6 0xc04148842515ca 0x1e2a0bec54f033a 0x322406288491676)) (q (w 0x30410d874d02ea 0xd941ed8b550992 0x5d600684250006 0x5d205bc483016d) (w 0x16cc42380db0936 0x3045aa417f8006 0x23c3a941898936 0x5e20c5cb5501c6))) (q (q (w 0x5745aa8167011e 0x724047873682f3 0x62c0bc8c890522 0x127c0be41798936) (w 0x20943b9818b8946 0x20a40c5418f82f2 0x128c0be418b8eea 0x72417c8757091a)) (q (w 0x49401c82e50522 0x3641bf8117188a 0x126c21b8c0f16aa 0x2d54607812108f6) (w 0x62c001843708f6 0x63c24d8365018a 0x16cc06d818902f2 0x46405b417982fe)))) (q (q (q (w 0x2fc2d78058816f 0x48202cc4830232 0x10dc23d8b55181e 0x307441c40bf8006) (w 0xbc5bf87888243 0x132430b82910afa 0x2b6c30b884102fb 0xc09083db02ce)) (q (w 0x126c06d8c49001a 0x1394160412182f2 0x5e4090801e82cf 0x69c35080fc8243) (w 0x46405b80ed1246 0x120c0ae88790fee 0x4404a40b78a9a 0x10bc00c40118006))) (q (q (w 0xd143bf4095885a 0x3f61488c190be2 0x2fa067c1f1019d 0x2aa20bfc1210936) (w 0x1e244208185068a 0xc41c839f001e 0x6b426481610ed6 0x58600683db05ca)) (q (w 0xf6c0b3c16705c9 0x584637801e8313 0x5e424d812102fe 0x58652383308243) (w 0x1d0c40587030f01 0x1c020bcc0031012 0xb9405f81790c32 0x18a20bcc1210936))))) (q (q (q (q (w 0x17142b9824f06ae 0x18642f085e50b52 0x16cc0ab417f801a 0x3041ed84c91b06) (w 0x2504006849b16aa 0x6ac0bc801f02f2 0x340b9415788f6 0x2004428876082e7)) (q (w 0xb9427580d682f3 0x63405940d787b6 0xe7c2a8800f0f22 0xe6c1ed84c908f6) (w 0x345aa80c105ca 0x18120c5c49b0167 0xb7417085a91a92 0x62e0c580da831f))) (q (q (w 0x126c0c580d70ea9 0x2fa06bc00d02ae 0x5cc3c9847b015e 0x126c0ab80d71082) (w 0x35e637810e817f 0x340c440bf817e 0x55e26b8536821f 0x2e20b9c1ad017d)) (q (w 0x55c2f187ef02c2 0x146c09f87810b86 0x49405080030d1a 0x14062881305ca) (w 0x303c1bf8117188a 0x2d5406c8483086e 0x1d8c2528811018b 0x1409088090936)))) (q (q (q (w 0x312206cc173017e 0x2fe05f80d90936 0x1e0206cc49b021d 0x43e2be81bd069e) (w 0x6205fc0d9017d 0x1e9a06cc4c10962 0x4dc13482e70162 0x4140b1837506aa)) (q (w 0x68c18080c9190a 0x133446784228163 0xdbc4cf8adf0d52 0x4161a081a316da) (w 0x792090c00d135d 0x3448d4157801a 0x5ce006817682c7 0x2c8a0bbc00d07ad))) (q (q (w 0x345b04189801a 0x656006838a8317 0x89a0ccc00d0781 0x341f1419f801a) (w 0x6fe0068490837b 0x4e20e1c00d07b5 0x3403d4139801a 0x716006828680f7)) (q (w 0x20a081c00d0205 0x340b44083801a 0x456006811482d3 0x52a025c00d0095) (w 0x34044414b801a 0x64c26b8122801b 0x1a4c33280b08113 0x274c07584f68163))))))) (q (q (q (q (q (q (w 0x196432e89fd0dca 0x183407240eb884a 0x25a427b40e58136 0x27c1d284c913a6) (w 0x1dfa091c42517be 0x1aec34e878b0e4e 0x11340dc839b0796 0x3d409980c103da)) (q (w 0x3ac106818d0246 0x10dc212806d0006 0x3ac56881228267 0x154409940eb80da) (w 0x1d0c04487368247 0x4ce001874d1772 0xc09980e50ea9 0x48c4a08123084a))) (q (q (w 0x48e23d80bf01b6 0x4ce07a856d0f11 0x4cc04f817d15b5 0x21045dc88090522) (w 0x67a04fc0031072 0x2b1c65c84b502ce 0x6204fc437013e 0x4ce27281670966)) (q (w 0x48c23d809f003d 0x7a04fc0db00da 0x1d2c09981c3096a 0x48c04f874b00fe) (w 0x39600180e4813f 0x48c23d809f003e 0x3112091c1ad013f 0x7540218177022e)))) (q (q (q (w 0x2b6c30f890b018a 0x44c0028483086e 0x6741ce837c818b 0x242c0ba876d0086) (w 0x1b3421b84830006 0x45e00188490682 0x45c43c80a30f21 0x1fe4044877e822f)) (q (w 0x22621280031002 0x5841c7851b0bc5 0x242c09f80430b52 0x2f7c622861f14be) (w 0x28dc31a88210172 0x10dc08b80890232 0x31400280030906 0x60419b80b48113))) (q (q (w 0x3b43508ae50b02 0x1dac3fb83010232 0x202442080b710f2 0x1424180891072) (w 0x35c00185510226 0x22605f809f0246 0x2d60028aa511bd 0x20fa05bc0030d99)) (q (w 0x1e3a05cc789019e 0x2dc05c80a30b66 0x23fa051c0b5154a 0x1660518aa500b2) (w 0x22402c86111725 0x13202cc123013e 0x1db2026c0310322 0x2362044c78b1676))))) (q (q (q (q (w 0x10d42f48b8b1a36 0x128c07d85a500c6 0x10940d180c90f5a 0x346c27e40638752) (w 0x28e31d8374813f 0x25b205ac0f50579 0x109c05cc3a90a9e 0x59205fc1a500d6)) (q (w 0xaec0e98153093e 0x1a0c06680230cda 0xcf419c828d0c5a 0xdd461a80930cbe) (w 0x199443888c3190a 0x1b6c36c86ab0d26 0x67421284fd0dca 0x17413740238602))) (q (q (w 0x18ac2b786f3039e 0x1bec4678aeb10ca 0x534051887b0e1a 0x1a8435286a70d52) (w 0x109457282910aa2 0x39a02ec301033a 0x1a2049c54f0752 0x66c4234069830a)) (q (w 0x1642d98003106a 0x28408387f88147 0x15143fc40c58006 0x1dd2066c0030142) (w 0x1e2a067c76d1a3e 0x35e06480031a7e 0x39e0018c3b1a3e 0x2124076c8970f21)))) (q (q (q (w 0xc0ed80e70eaa 0x39e02c801d0302 0x1b94355865d0161 0xc07380ce8163) (w 0x522073c059003a 0x20e207dc3010572 0x466420811799a6 0xc02c801d01ce)) (q (w 0x39c00f80a301cf 0x34f468f808881cf 0x384044c003000a 0x48e07380590016) (w 0x132c267805d0355 0x109468e879080bb 0x1409188491026 0x39c005800301c2))) (q (q (w 0x35c1d040e780b2 0x33c02c801d1a3e 0x35e0018059003a 0x299a076c1db01d9) (w 0x3b2031c0630162 0x35c3aa8849032e 0x16400e8003019e 0x35e3a285448163)) (q (w 0x16400e80b10231 0x7c05180b18006 0x22400540a38162 0xe402e408980b2) (w 0x14409884f024a 0x184011405d8912 0x49401c80df00ba 0x144098301109e)))))) (q (q (q (q (q (w 0x16c0ed896c8047 0x12240118801014e 0x21241d484250a96 0x2c00180cf0112) (w 0x34f4409402380b2 0x1740ce802280bb 0x16400580cf000a 0x28c00580e10006)) (q (w 0x2fc2011c05901ce 0x197419b86e518d2 0x31406680c91102 0x2261b285c10742) (w 0x27c26980d70e6d 0x22621280890752 0x2243fc8935013d 0x1e2a044c4250006))) (q (q (w 0x224001880b01be 0x21c44b380208147 0x1b6436e8291052a 0x35c27f8bc90e86) (w 0x25e40e2857b0936 0x862a583a9084a 0x28c01084c9013d 0x18a010c089084a)) (q (w 0x1d043fc87ef0a96 0x109404480210ff6 0x16400e86ed0006 0x15240b888a68043) (w 0x13242dc80430af6 0x18344a985cb0be6 0x1adc3c540438b82 0x7400183a10192)))) (q (q (q (w 0x134c48e408980b2 0x5b2051c2cb0992 0x18343a180a30bee 0x2a438e40a38752) (w 0x190c142829500b6 0x126c0dd84091792 0x714027857b0826 0x183426484d312f2)) (q (w 0x28c04f84250b82 0x10c04483a90a96 0x8402c801d084a 0x712010c8d30046) (w 0x2fd426486d90f1a 0x1d5a021c3a91382 0x1db439a80430202 0x13e02c801d0006))) (q (q (w 0x1cd4027818d0ead 0x8a010c0230042 0x182010c02106c6 0x309c3c4404f8992) (w 0xea40838bf50ca6 0x63a044c0031072 0xd642e584c91aae 0x183400e800312a6)) (q (w 0x28e02c815b0b82 0xdda053c0c901f5 0x29c40480a30302 0x1dac06480890fee) (w 0x16400e802102b6 0x1642cc40218046 0x28e00288de8113 0x324022806d0b49))))) (q (q (q (q (w 0x29e21283a90a96 0x1094412884b00c5 0x29c46f85b30a96 0x2502031c0b71282) (w 0x102031c063032e 0x65c252896b01e6 0x22403180228083 0xa2c03040238042)) (q (w 0x2240518301027a 0x1862d980230042 0x14030819d11bd 0x1dca011c0210046) (w 0x8e01080230b66 0x7e0118021003d 0x8640980050ea9 0x8e3a980051021))) (q (q (w 0x7c27a8c1d0f25 0x2c3a4401f8b66 0x7600e883480c3 0x1e2c08089330285) (w 0x10945f4884909a2 0x20e442380a11016 0x2112031c01d0006 0x130c0ca856509be)) (q (w 0x347c3c988ad064e 0x6040764089803a 0x22dc19384c3032a 0x22442088530042) (w 0x2022044c063003a 0x74001808900ba 0x28e4fc80428113 0x3d4083800d0fdd)))) (q (q (q (w 0x20843a140a38146 0x204426187c90146 0x22445a80451012 0x16400e801f00c6) (w 0x22612e878a80c7 0x20e405080a3884a 0x18c02c801d0006 0x1fdc68f8178814f)) (q (w 0xc9c261817f1ade 0x21ac3c740a982ba 0x7c05487930163 0x29c0318059003a) (w 0x347c5f480208153 0x29c054815b0046 0x8e02c801d003e 0xea458e8bbb0d65))) (q (q (w 0x38c244869e814f 0x71426480a70e86 0x17421288b70986 0x202469e880b1022) (w 0x7c00185510046 0x8e0318059003a 0x1a143d48a2f0c59 0x1b64355865d10e2)) (q (w 0x134442d84fd0dca 0x278a02ec4250346 0xcdc514857b1aee 0x13f437286ab06de) (w 0x229c17b84c90ace 0x212430688bb038a 0x210c40e842500ba 0x1e2a031c1a30006)))))))) (q (q (q (q (q (q (q (w 0x115c42484250e1e 0x130c031874d0912 0x18e0018839108e 0x29e0318d1f0291) (w 0x41c44e80430f21 0x8c03181a3014e 0x2a600f8059003a 0x2a440080710085)) (q (w 0x7400f80a700c6 0x1c601181a300b2 0x18c0d180a701d9 0x7c02c801d0046) (w 0x10c07a800c814f 0x18c053860d0f92 0x16400e801f0986 0x52403880230346))) (q (q (w 0xe12006c059003a 0x7401180630346 0x343c9801f00b2 0x3402c801d1056) (w 0x130c0e28790801b 0xb4c2b383688087 0x1e4434e86fb114e 0x270422e86d30d9e)) (q (w 0x130c44e80430992 0x109468f854b0752 0x2704264804280e3 0x1dfa053cd1f12ee) (w 0x1bdc2cd857b00f6 0x229c5fa87c90ace 0x64c3c885c10c1a 0x347c2128071014e)))) (q (q (q (w 0x1c626183a90a96 0xbe01780e30d21 0x10e26484d30085 0xba03dc425013d) (w 0x3d4021807b0302 0x740318d1f00e2 0x34017c15b003e 0x1ea021c02300b2)) (q (w 0x10c3c7819309a6 0x7c031800d02b6 0x360118059003a 0x22ec0e282f7009d) (w 0x20740d1805d1092 0x10e26180031086 0x10c027c3a91365 0x3402c801d003e))) (q (q (w 0x13c42340438046 0x16400e80030086 0xd1a021c023001a 0x1acc35f80cb0d5a) (w 0x2fd426c84210ca6 0x15342b2841b0c9a 0x1672027c06d0752 0x2fd42b3818b0dee)) (q (w 0x210430688a70f92 0xea46b787f7009e 0x20e42a6883b1032 0x16400e82910006) (w 0x1e22027c7930986 0x7c021804f0202 0x8c0068059003a 0x236c5bd83ec8087))))) (q (q (q (q (w 0x403280d10c5a 0xa4408680930212 0x10941d4854d0072 0x164021802e8003) (w 0x6941c2402f8046 0x319c3ff82610e62 0xe600188470752 0x984398828b017d)) (q (w 0x57401c80010ffe 0x1d4c4258003108e 0x34021815b005e 0x8c02c801d003e) (w 0x5ac29983a68003 0x185c25e85a1075e 0x18040718993090a 0x600f8001025e))) (q (q (w 0x201a006c8d109f5 0xa84405401f8542 0x1439b40238006 0x1f4c1e440058f02) (w 0x25440683e6805f 0x201cc1af00e6 0x8c41c40018b66 0x22ca021c0030047)) (q (w 0x2eea027c11b0562 0x1664938a971322 0x4ca02ec4a116dd 0x11c5c940638ad6) (w 0x11e00080350002 0x196000848901b9 0x4f40018d010362 0xfcc088825880e3)))) (q (q (q (w 0x12242dd84570066 0x400580e900e2 0xcc300808a8067 0x22da019c00101d2) (w 0x16ec05080e11a3e 0x2c01984890c02 0x4940748035008e 0x3e44a5400b8002)) (q (w 0xd60d1820e8067 0x2c3a984371022 0xc423854f0f26 0xf42023c47b0356) (w 0x65c3b9830d0466 0x1d4c21b868d041e 0x211c2a787930016 0x423d81ab0006))) (q (q (w 0x46008811480e3 0x11a01bc263006e 0x3c40f6404780e2 0x1d340e4873680e3) (w 0x1d2a039c2910006 0x3943aa807318de 0x114c0058b0b0e86 0x2d6a039c0db008e)) (q (w 0x7c426e89bd15b2 0x154414881a300da 0x2844107407b884a 0x11ec2a8843705e6) (w 0xdc3fb408b8002 0x20e403682910256 0x31bc420880900aa 0xbcc07285510116)))))) (q (q (q (q (q (w 0x2c039800308f6 0x406d8047086e 0xcba01bc04717da 0x23413640479262) (w 0x98c0af81410296 0x1ce00081b5030e 0x22e0f5805b036d 0xea404fc6370cf2)) (q (w 0x211c0d184250a96 0x6d40c387930006 0x66a053c001020e 0x1ffc0538811008a) (w 0x1d4c01b801d00e6 0xc42387930016 0x211c01b801d0162 0x2c3a987930006))) (q (q (w 0x740018c3a80e7 0x1cc60e815b0016 0x8943a040a7806e 0x29c3aa86150332) (w 0xdc00e800b02b6 0x29e0008073183a 0x30c0b982790295 0x61c131815f0282)) (q (w 0x1fe2054c001036a 0x33c0cb8d1f008e 0x16fa023c5e709a2 0x202445681fb05e2) (w 0x11c41c87f7013a 0x61c0da803f0152 0x7405380030016 0x40398c1d006e)))) (q (q (q (w 0xc68f80a2813b 0x29c001809d022e 0x1cc60e8037003a 0x152c212809e813b) (w 0xfc4908775032e 0x41c6b78187036a 0x200201fc0010752 0x27e0da89210152)) (q (w 0x1d8421289350bed 0x1e44306819906b6 0xfc04f855110d6 0x29c04e83a90016) (w 0x401b801d00e6 0x1fdc6b7816c8017 0x2c420860d0332 0x1cc053809d183a))) (q (q (w 0x2e0008037003a 0x1834212808902d9 0x27400588491072 0x740398c1d014e) (w 0x682005c0370006 0xa3c049401d812a 0x1d201bc42700d6 0x4038403f8132)) (q (w 0xdbc1d68cc080d7 0x1aa4372814f15c2 0x194c32d865d1142 0x31c082407182de) (w 0xfe000803e80e7 0x18e23c8063150d 0x284c09b882701f1 0x1bb40f8854f00e2))))) (q (q (q (q (w 0xd040d1806d0596 0x29409a40718002 0x1d603680ff031a 0xeda044c33f01a5) (w 0x6fc13340938522 0xc60468031036e 0x13c1f8811d06fd 0x1da43b180070206)) (q (w 0x7a2027c00104c6 0x17417e866102a2 0x1bc11c84a1093a 0x31ca046c4d7068a) (w 0x44c094837f001e 0xacc08f400f8002 0xb1c06c81c101ea 0x1ac00780db086e))) (q (q (w 0x3457240958002 0x67c18484a50992 0x10dc2e68b2d0e6a 0xa6c1a78004801b) (w 0x2840f8854f0afa 0x2e9c00787428133 0x27404c8020813b 0x406d806b007a)) (q (w 0x109404a800c8133 0x1d043a6874b12a2 0x17345be809b001e 0x36c03580030016) (w 0x47a006c09906ca 0x1d3439b8015067e 0x31cc1bf81130e82 0x4c031813301ea)))) (q (q (q (w 0x36c04c800d00fe 0xc585806100d6 0x157412d400d8002 0x1e2a007c54f00e2) (w 0x10dc163849b00de 0x1294039406f8002 0x1bc3b68ad50276 0x3e2e6800f012e)) (q (w 0x20e40f885c90f11 0x1dfa007c06d001e 0x1fec376815d011a 0x2b4c11c877e80df) (w 0x1fdc0aa816f00de 0xc2e6800f0ff2 0x11ec06d81250dda 0x2b52007c0010016))) (q (q (w 0x17341a08b4b01a6 0x1c656980fc80df 0x3d400a806f0ff2 0x1734007801300c6) (w 0x36c09280030016 0x10dc03d400f8002 0x2cb4060863280df 0x2bc148809b00aa)) (q (w 0x17340f8806f1082 0x11ec21b81250006 0x154401a883880df 0x1fdc0aa820e806b) (w 0x10dc092803500de 0x4001855108f6 0x1e443088080806b 0xc08f8089066e))))))) (q (q (q (q (q (q (w 0x40928013002a 0xadc03b8120802b 0x16dc07b801706c2 0x4c23d86110102) (w 0x11bc206800300a6 0x2122009c0010092 0x2440098801002a 0x4cc07a8c73033e)) (q (w 0x3c01a807f00c6 0x173423d80db00d6 0x3e1b280030016 0x19d443d8a270f0d) (w 0x7c4148854d0cae 0x3c41787f50356 0x149200ac003001a 0xd34175839f1932))) (q (q (w 0x5e000800b0b9a 0x1b2c0a682850099 0x5c1198769006b 0x61c0da82f1084a) (w 0xd94001800b0b9a 0x3c00a8485105a 0x1e1a029c001001a 0x14c0f8806d0a76)) (q (w 0x54242882d0346 0xc00787f5105e 0x21c025400f801a 0xbc400ac25102ae) (w 0x201c1de837f0b7a 0x61c06d81b5007e 0x2ac187404b8002 0x11ec21b82330f02)))) (q (q (q (w 0x65c10740538002 0x10dc31180530eae 0x18e0f8847b0aa2 0x15f414d834f0f11) (w 0x18e2a881f100c6 0x83c02f805310b1 0x4940318839084a 0x11ec0018551086e)) (q (w 0x293c08780ba80bf 0x14a02fc55100be 0x304075406380ea 0x141c024848f165a) (w 0x13d4059849b00c6 0x2c23d84370b9a 0x2e9c404404980be 0x24400940639082))) (q (q (w 0x4cc4098c73033e 0x2c2e68a4f00fe 0x4e23d806b0006 0x1244058ba71091) (w 0xc02f801300c6 0x11ec007804b001a 0x65c02987608027 0x2004212820f07be)) (q (w 0x1fe43f78ba70352 0x10dc23d85510026 0x3c025800d0006 0x1262be80788027) (w 0x20da029c1f10a9a 0x15340f88ba70092 0x5a2024c003105e 0x78c161815904fa))))) (q (q (q (q (w 0x184c119830f017a 0x19fc019405f8002 0xb450586e50cba 0x17c3b48197094a) (w 0x20b42128053106e 0x1534024848500da 0x1fd4417880703e2 0x34007804b0026)) (q (w 0x437680030016 0x8cc01a8734801b 0x17340ad8017084a 0x3422980030016) (w 0x6d40c382f1027a 0x41b281ab090a 0x1541198016801f 0x40da8187027a))) (q (q (w 0x13435489b48027 0x8cc09886cb0cb6 0x173408380170182 0xbdc00680030016) (w 0xbc42428013001e 0x6d41b281ab030e 0x1043b040138002 0x5c119854b084a)) (q (w 0x4c3fc87f70752 0x6ac1788485001e 0x1bb40058187036a 0x3e0008003001a) (w 0x1cb40d38bef0dd5 0xc11989550e9a 0x4268803b0682 0x1db456a80248027)))) (q (q (q (w 0x1c5c355801312aa 0x4e00185cd1902 0x114c3a6895502b5 0xce43c800e804b) (w 0x1db456a80690f15 0x1d3400980e10272 0xc00585cd0066 0x92009c00f001a)) (q (w 0xc0098489090a 0x72009c00f001a 0x1db43968233077e 0x158c17780670992) (w 0x41c0018d6f1072 0x41a0800b1aa6 0x742428708803b 0xc1a080131aa6))) (q (q (w 0x26f2009c00f001a 0xea40f8889d13ba 0x574119817b006e 0x4006800f1356) (w 0x51c02d89bc803b 0x41d481f101d2 0xce1d58734804b 0x26ac07a801d004a)) (q (w 0x76007800d0016 0x1dd418480850f21 0x960058ba30272 0x1c7c19f8181166d) (w 0xe400c87370a66 0x15441198127096e 0x401586110522 0xc2404287368033)))))) (q (q (q (q (q (w 0x943aa80190e6a 0x2c0f8801d02b6 0x4c007800d08a6 0x14444e878a8033) (w 0x643a688491746 0x4e009800d0006 0x12243a6817b1355 0x3c001800d0026)) (q (w 0x340078d6f0027 0x1b42af878a8033 0x3c148800d0026 0x2e2009c0030032) (w 0x51402d8181126a 0x32d43bf4019828e 0x1fe4212801901ea 0x1d0424480e90006))) (q (q (w 0x40078013001a 0x4e403888008033 0x1d0400c815b1746 0x34229800b0b9a) (w 0xc00987f9001e 0x19e42f4805c8033 0x109402b896b004e 0xa4403683a9011e)) (q (w 0x1bb400581a30a9a 0x1fe43fd800f001a 0x7600980190006 0x1aec32e83c50efd) (w 0x12dc228839b0762 0x1a9404987610466 0x743fb84850052 0x1fe400c82910a9a)))) (q (q (q (w 0xc005800f0026 0x3e000800d0dda 0x1d0c0228d1f0041 0x12009c0a1027a) (w 0x28400989ab0216 0xba009c00f001a 0x152c21286370116 0x3400981070752)) (q (w 0x6ac17880170182 0x660008187036a 0x5b400c80470035 0x6ac17880170466) (w 0x3c0018187036a 0x5e000800d0026 0x5c0068d6f0025 0x6e58c802c8033))) (q (q (w 0x4c00b80190145 0x12009c00d0006 0x1d0c5d180210366 0x12140d58abd0142) (w 0x2022002c45302b6 0xef4242837f002a 0x6d40d5803f05e2 0x1200ac001030e)) (q (w 0x4c00a800d1ade 0xc0098023001e 0x1b7c0164005801e 0x274c3b089fd032e) (w 0x347c400804500be 0x1fe4006800b0752 0x143f7803d0006 0x1fda006c001001e))))) (q (q (q (q (w 0x143f7800d0542 0xc41bf4005801e 0xfc40c3815f007e 0x1e02006c00104c6) (w 0x6aa007c80b10d6 0xfc458580610022 0x32009c00104c6 0xc541bf400d836a)) (q (w 0xc5c53c81630876 0x98c1f8833b0466 0x4200ac0010b7a 0x1da200bc00104c6) (w 0x187c00a80170756 0x13d400585cd0b76 0x1413183f1001a 0x2d200ac00106ca))) (q (q (w 0xaac00cc3e9039a 0x20bc148808f0182 0xd94004801508f6 0x3403680030aa2) (w 0x5600080050026 0x3d40cb81db0485 0xa7c0418ba7009e 0x4c00b8807084a)) (q (w 0x1413183f1001a 0x6a00bc001002a 0x20c02780f5032e 0x5c23d8807053e) (w 0x340058013002a 0x1cda009c001000a 0x8cc1f480f512ee 0x34001874d0066)))) (q (q (q (w 0x241b280650026 0x56000800b000a 0x419d82330031 0x9740a68757002f) (w 0x540368291084a 0x154400583650012 0x40028013001a 0x1642648bd2802b)) (q (w 0x184c0c484a503d6 0x1c010873505b6 0x347c212829f025a 0x98c00580a10e86) (w 0x4032800d0aa2 0x3e001800e8033 0x233c12e807d0ead 0x73410f867d084a))) (q (q (w 0x30c16d82ab03d6 0x1b4007829f037a 0x4c22980150032 0x98c032800b0aa2) (w 0x3e0008005001a 0x20bc41b80ef16ed 0x4e00080090006 0x4131847b0021)) (q (w 0x7c14880128023 0x44007882d048a 0x1413183f1001a 0x247c39b40138002) (w 0x5600080090eaa 0x40446e82ef0ee9 0x1a9404940198522 0x1e2c3c187570052))))))))) (q (q (q (w 0x1b400b80190522 0xd940018551002a 0x19400982910012 0x4002800d0016) (w 0x5c177876a8007 0x56c3c4806d0202 0x241488003048a 0x1544007800b06ca)) (q (w 0x98c1f8800d0022 0xe0008013000a 0x260ad82a10e85 0x4c02180ad1025) (w 0x352005c00f0006 0x10c009800b0542 0x21a2005c00f0006 0x1dac0c481830992))) (q (w 0x1c30983a900da 0x9144048789053e 0x10c004800b070e 0x3c00880130006) (w 0x98c03283f1001a 0x1000a 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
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
  have u42 := (R u106 Z2117 106)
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
  have good : Claims4 f s2544196 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4064,(R u1 Z6 1),(R u1 Z6 1)⟩,Z968,(R u37 Z1971 37),Z3252⟩,⟨(R Z191 u100 100),(R u85 Z1171 85),Z2256,Z3519⟩,⟨Z519,Z1512,Z2464,Z3832⟩,⟨Z777,Z1648,(R u56 Z2813 56),(R Z3966 u79 79)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4092,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1014 u28 28),(R u56 (R u36 Z2023 36) 56),Z3317⟩,⟨Z400,Z1225,Z2343,Z3614⟩,⟨(R Z560 u79 79),Z1539,(R u114 Z2586 114),Z3899⟩,⟨Z795,(R u114 Z1757 114),(R (R u56 Z2884 56) u64 64),Z3988⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4140,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1062 85),(R u106 Z2145 106),Z3375⟩,⟨Z459,(R (R Z1336 u92 92) u122 122),(R u106 Z2373 106),Z3666⟩,⟨(R Z612 u92 92),Z1560,(R Z2642 u123 123),Z3924⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1834 36),(R u121 Z3132 121),Z4017⟩⟩,⟨⟨(R u36 Z151 36),(R u85 Z1109 85),Z2198,Z3449⟩,⟨Z497,(R (R Z1392 u92 92) u123 123),Z2409,Z3762⟩,⟨Z692,(R Z1600 u79 79),(R u101 (R u85 Z2742 85) 101),Z3945⟩,⟨Z926,(R u101 (R Z1904 u69 69) 101),(R Z3207 u122 122),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4070,(R u65 Z19 65),(R u65 Z19 65)⟩,Z972,(R u101 Z1987 101),(R Z3262 u123 123)⟩,⟨Z287,(R u56 Z1191 56),(R u124 (R u106 Z2265 106) 124),Z3540⟩,⟨Z528,Z1516,Z2472,Z3874⟩,⟨Z782,(R Z1657 u92 92),Z2824,(R Z3972 u79 79)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4101,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1028,(R u56 (R u36 Z2030 36) 56),Z3322⟩,⟨Z404,(R u121 Z1265 121),(R u106 Z2356 106),Z3618⟩,⟨Z567,Z1543,(R (R u114 Z2592 114) u122 122),Z3908⟩,⟨Z815,(R u36 Z1773 36),(R u121 Z2941 121),Z3997⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4153,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1068 85),(R (R u106 Z2164 106) u122 122),Z3397⟩,⟨Z471,(R (R Z1340 u92 92) u122 122),Z2382,Z3680⟩,⟨(R Z616 u92 92),Z1566,Z2647,Z3930⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R u36 Z1843 36) u44 44),(R u121 Z3144 121),Z4021⟩⟩,⟨⟨(R u36 Z159 36),(R u21 Z1131 21),Z2205,Z3467⟩,⟨(R u106 Z501 106),(R u85 Z1475 85),Z2416,Z3787⟩,⟨Z708,Z1614,(R u56 Z2767 56),Z3951⟩,⟨Z930,(R u37 Z1910 37),Z3231,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4077,(R u65 Z25 65),(R u65 Z25 65)⟩,Z983,(R u101 Z1998 101),(R u124 Z3296 124)⟩,⟨(R Z298 u69 69),(R u56 Z1200 56),(R u101 Z2310 101),Z3569⟩,⟨Z541,Z1527,Z2483,Z3883⟩,⟨Z786,(R u37 (R u1 Z1672 1) 37),Z2851,(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4127,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1039 u92 92),(R (R Z2058 u100 100) u120 120),Z3328⟩,⟨(R u1 Z417 1),(R u121 Z1277 121),(R u106 Z2362 106),Z3635⟩,⟨(R (R Z588 u28 28) u44 44),Z1547,(R (R Z2615 u49 49) u59 59),Z3916⟩,⟨Z819,Z1808,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4003⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4161,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1077 21),(R (R u106 Z2169 106) u122 122),Z3424⟩,⟨(R Z481 u42 42),(R (R (R Z1363 u25 25) u28 28) u59 59),Z2388,Z3722⟩,⟨(R Z643 u5 5),Z1573,(R u56 (R u36 Z2666 36) 56),Z3935⟩,⟨Z897,(R u101 Z1890 101),(R (R Z3182 u61 61) u64 64),Z4028⟩⟩,⟨⟨Z172,Z1154,(R Z2219 u123 123),Z3501⟩,⟨(R u106 Z505 106),(R u85 Z1488 85),(R Z2432 u79 79),Z3816⟩,⟨Z719,(R Z1630 u64 64),(R u114 Z2796 114),Z3956⟩,⟨Z945,(R u101 Z1933 101),(R (R Z3236 u59 59) u64 64),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4085,(R u65 Z32 65),(R u65 Z32 65)⟩,Z989,(R u36 Z2016 36),(R u124 Z3303 124)⟩,⟨(R (R Z352 u69 69) u79 79),Z1216,Z2325,Z3577⟩,⟨Z548,Z1533,(R u121 (R u114 Z2516 114) 121),Z3895⟩,⟨Z791,(R u101 (R u65 Z1704 65) 101),(R u56 Z2869 56),Z3984⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4134,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1045 21),(R u121 (R u106 Z2096 106) 121),Z3337⟩,⟨(R u65 Z446 65),Z1305,Z2369,Z3658⟩,⟨Z595,Z1554,Z2630,Z3920⟩,⟨(R Z825 u79 79),(R Z1814 u100 100),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),Z4013⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1104 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3436⟩,⟨(R u106 Z489 106),Z1378,Z2394,Z3758⟩,⟨(R (R Z668 u69 69) u79 79),Z1586,(R u124 (R u114 Z2688 114) 124),Z3941⟩,⟨(R u114 Z922 114),(R u101 Z1895 101),Z3199,Z4034⟩⟩,⟨⟨Z181,(R u85 Z1166 85),(R u106 Z2250 106),Z3510⟩,⟨Z515,Z1501,(R (R Z2458 u44 44) u64 64),Z3828⟩,⟨Z723,Z1641,(R Z2803 u120 120),(R Z3962 u79 79)⟩,⟨Z957,(R u101 Z1938 101),Z3241,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4065,(R u1 Z9 1),(R u1 Z9 1)⟩,Z969,Z1983,(R Z3258 u123 123)⟩,⟨(R Z268 u5 5),Z1180,(R u124 Z2259 124),Z3521⟩,⟨Z520,Z1513,Z2466,Z3854⟩,⟨Z778,(R Z1654 u92 92),(R u56 Z2814 56),(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4094,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1015 u28 28),(R u56 Z2025 56),Z3318⟩,⟨Z401,(R Z1230 u120 120),Z2344,Z3615⟩,⟨(R Z564 u79 79),Z1540,(R (R u114 Z2588 114) u122 122),Z3900⟩,⟨Z796,(R u114 (R u106 Z1758 106) 114),(R (R u56 Z2885 56) u64 64),Z3990⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4148,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1064 85),(R u106 Z2152 106),Z3376⟩,⟨Z460,(R (R Z1337 u92 92) u122 122),(R u106 Z2374 106),Z3668⟩,⟨Z613,Z1562,(R Z2644 u123 123),Z3925⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R u36 Z1839 36) u44 44),(R u121 Z3137 121),Z4018⟩⟩,⟨⟨(R u36 Z156 36),(R u85 Z1111 85),Z2200,Z3452⟩,⟨(R u106 Z498 106),(R Z1393 u123 123),Z2411,Z3763⟩,⟨Z694,(R Z1603 u79 79),(R u101 (R u85 Z2745 85) 101),Z3946⟩,⟨(R u114 Z927 114),Z1905,(R Z3209 u122 122),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4072,(R u65 Z21 65),(R u65 Z21 65)⟩,Z979,(R u101 Z1995 101),(R Z3263 u123 123)⟩,⟨Z288,(R u56 Z1195 56),(R u124 Z2268 124),Z3563⟩,⟨Z531,Z1517,Z2475,Z3875⟩,⟨Z783,(R Z1658 u92 92),Z2832,(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4102,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1036 u92 92),(R u56 Z2031 56),Z3323⟩,⟨Z405,(R u121 Z1268 121),Z2358,Z3619⟩,⟨Z570,Z1544,(R (R u114 Z2593 114) u122 122),Z3909⟩,⟨Z816,(R u36 Z1774 36),(R u121 Z2942 121),Z3998⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4158,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1069 85),(R (R u106 Z2166 106) u122 122),Z3412⟩,⟨Z473,Z1341,Z2383,Z3716⟩,⟨(R Z617 u92 92),Z1570,(R u56 (R u36 Z2653 36) 56),Z3931⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R u36 Z1844 36) u44 44),Z3155,Z4024⟩⟩,⟨⟨(R u36 Z160 36),(R u21 Z1132 21),Z2211,Z3488⟩,⟨Z502,(R u85 Z1478 85),Z2420,Z3789⟩,⟨Z709,(R Z1627 u28 28),(R u56 Z2768 56),Z3952⟩,⟨Z936,(R u37 Z1915 37),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4078,(R u65 Z26 65),(R u65 Z26 65)⟩,Z985,(R u101 Z2000 101),(R u124 Z3297 124)⟩,⟨(R Z322 u5 5),(R u56 Z1201 56),(R u101 Z2311 101),Z3570⟩,⟨Z542,Z1529,Z2484,Z3884⟩,⟨Z787,(R u101 (R u65 Z1692 65) 101),Z2852,Z3981⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4128,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1040 u92 92),(R (R Z2062 u100 100) u120 120),Z3331⟩,⟨(R u65 Z434 65),(R u121 Z1280 121),(R u106 Z2366 106),Z3652⟩,⟨(R (R Z589 u28 28) u44 44),Z1550,(R (R Z2616 u49 49) u59 59),Z3917⟩,⟨Z820,Z1809,(R u58 (R u57 Z2953 57) 58),Z4004⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4167,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1078 21),Z2170,Z3432⟩,⟨(R Z484 u42 42),(R (R (R Z1364 u25 25) u28 28) u59 59),Z2389,Z3724⟩,⟨(R Z644 u5 5),Z1580,(R u124 (R u114 Z2675 114) 124),Z3938⟩,⟨(R Z906 u50 50),(R u101 Z1891 101),Z3186,Z4029⟩⟩,⟨⟨Z173,(R u85 Z1156 85),(R Z2220 u123 123),Z3505⟩,⟨Z506,(R u85 Z1490 85),(R Z2434 u79 79),Z3820⟩,⟨Z720,(R (R Z1631 u28 28) u64 64),(R u114 Z2797 114),Z3959⟩,⟨Z946,(R u101 Z1934 101),(R (R Z3237 u59 59) u61 61),Z4052⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4086,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1010 u28 28),(R u56 (R u36 Z2017 36) 56),Z3306⟩,⟨Z358,Z1219,Z2329,Z3578⟩,⟨Z554,Z1536,(R u114 Z2579 114),Z3896⟩,⟨Z792,Z1712,(R (R u56 Z2880 56) u64 64),Z3985⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4135,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u121 (R u106 Z2100 106) 121),Z3339⟩,⟨(R u65 Z447 65),(R (R Z1309 u25 25) u28 28),Z2370,Z3660⟩,⟨Z596,Z1557,Z2636,Z3921⟩,⟨(R Z826 u79 79),(R Z1815 u100 100),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),Z4014⟩⟩,⟨⟨Z141,(R u85 Z1106 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3437⟩,⟨Z491,(R (R Z1389 u92 92) u123 123),Z2395,Z3759⟩,⟨(R (R Z670 u69 69) u79 79),Z1588,(R u37 (R u21 Z2710 21) 37),Z3942⟩,⟨Z923,(R u101 Z1896 101),Z3200,Z4035⟩⟩,⟨⟨Z184,(R u85 Z1167 85),(R u124 (R u106 Z2252 106) 124),Z3512⟩,⟨Z516,Z1503,(R Z2459 u64 64),Z3829⟩,⟨Z747,Z1642,Z2806,(R Z3963 u79 79)⟩,⟨Z959,(R u101 Z1939 101),Z3245,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4066,(R u1 Z15 1),(R u1 Z15 1)⟩,Z970,(R u101 Z1985 101),(R Z3259 u123 123)⟩,⟨(R Z272 u5 5),Z1182,(R u124 (R u106 Z2261 106) 124),Z3524⟩,⟨Z521,Z1514,Z2469,Z3861⟩,⟨Z780,(R Z1655 u92 92),(R u56 Z2815 56),(R Z3968 u79 79)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4099,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1016,(R u56 (R u36 Z2028 36) 56),Z3319⟩,⟨Z402,(R Z1231 u120 120),Z2345,Z3616⟩,⟨Z565,Z1541,(R (R u114 Z2589 114) u122 122),Z3901⟩,⟨Z797,Z1765,(R u121 Z2939 121),Z3991⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4149,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1065 85),(R u106 Z2154 106),Z3378⟩,⟨Z462,(R (R Z1338 u92 92) u122 122),Z2375,Z3670⟩,⟨(R Z614 u92 92),Z1563,(R Z2645 u123 123),Z3926⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R u36 Z1840 36) u44 44),(R u121 Z3138 121),Z4019⟩⟩,⟨⟨(R u36 Z157 36),(R u85 Z1112 85),Z2201,Z3458⟩,⟨Z499,(R u21 Z1449 21),Z2413,Z3764⟩,⟨Z697,Z1606,(R u101 (R u85 Z2746 85) 101),Z3947⟩,⟨(R u114 Z928 114),(R u37 Z1906 37),(R Z3210 u122 122),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4073,(R u65 Z22 65),(R u65 Z22 65)⟩,Z980,(R u101 Z1996 101),(R u124 Z3291 124)⟩,⟨Z291,(R u56 Z1197 56),Z2276,Z3564⟩,⟨Z532,Z1519,Z2477,Z3880⟩,⟨Z784,Z1659,Z2849,(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4124,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1037 u92 92),Z2046,Z3325⟩,⟨(R u1 Z408 1),(R u121 Z1271 121),Z2359,Z3620⟩,⟨Z576,Z1545,Z2594,Z3911⟩,⟨Z817,Z1782,(R u121 Z2943 121),Z3999⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4159,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1073 85),(R (R u106 Z2167 106) u122 122),Z3415⟩,⟨Z476,Z1358,Z2385,Z3719⟩,⟨Z621,Z1571,(R u56 Z2654 56),Z3933⟩,⟨Z883,(R u37 (R Z1888 u5 5) 37),Z3158,Z4025⟩⟩,⟨⟨(R u36 Z161 36),(R u21 Z1140 21),Z2214,Z3491⟩,⟨(R u106 Z503 106),(R u85 Z1481 85),Z2425,Z3791⟩,⟨Z713,(R (R Z1628 u28 28) u64 64),(R u56 Z2769 56),Z3954⟩,⟨Z941,Z1931,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4083,(R u65 Z27 65),(R u65 Z27 65)⟩,Z986,Z2009,Z3300⟩,⟨Z333,(R u56 Z1202 56),(R u101 Z2317 101),Z3572⟩,⟨Z546,Z1530,Z2486,Z3885⟩,⟨Z789,(R u101 (R u65 Z1698 65) 101),(R Z2855 u120 120),Z3982⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4131,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1041 u92 92),(R (R Z2063 u100 100) u120 120),Z3333⟩,⟨(R u65 Z441 65),Z1282,(R u106 Z2367 106),Z3654⟩,⟨(R (R Z590 u28 28) u44 44),Z1551,(R (R Z2618 u49 49) u59 59),Z3918⟩,⟨Z821,Z1811,(R u124 Z3095 124),Z4006⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1080 21),Z2188,Z3433⟩,⟨Z486,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2390,Z3746⟩,⟨Z650,Z1583,(R u114 Z2677 114),Z3939⟩,⟨(R Z908 u50 50),(R u101 Z1892 101),Z3187,Z4032⟩⟩,⟨⟨Z175,(R u85 Z1157 85),(R Z2221 u123 123),Z3508⟩,⟨Z512,Z1496,Z2435,Z3823⟩,⟨Z721,(R (R Z1632 u28 28) u64 64),(R u114 Z2798 114),Z3960⟩,⟨Z953,(R u101 Z1936 101),Z3239,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4089,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1011 u28 28),(R u56 Z2019 56),(R u124 Z3309 124)⟩,⟨Z359,Z1220,Z2332,Z3579⟩,⟨Z558,Z1537,(R u114 Z2580 114),(R Z3897 u79 79)⟩,⟨Z793,(R (R Z1737 u42 42) u50 50),(R (R u56 Z2881 56) u64 64),Z3986⟩⟩,⟨⟨⟨Z87,Z4136,Z87,Z87⟩,(R u85 Z1060 85),(R u121 Z2102 121),Z3341⟩,⟨(R u65 Z449 65),Z1319,Z2371,Z3663⟩,⟨Z600,Z1558,Z2639,Z3922⟩,⟨(R Z827 u79 79),(R u36 Z1819 36),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),Z4015⟩⟩,⟨⟨Z149,(R u85 Z1107 85),(R (R Z2195 u44 44) u59 59),Z3439⟩,⟨(R u106 Z492 106),(R (R Z1390 u92 92) u123 123),Z2399,Z3760⟩,⟨Z671,Z1592,(R u37 (R u21 Z2716 21) 37),Z3943⟩,⟨(R u114 Z924 114),(R u101 Z1898 101),(R Z3205 u122 122),Z4036⟩⟩,⟨⟨(R Z189 u100 100),(R u85 Z1168 85),(R u106 Z2253 106),Z3514⟩,⟨Z517,Z1504,(R (R Z2460 u44 44) u64 64),Z3830⟩,⟨Z748,Z1646,(R u56 Z2811 56),(R Z3964 u79 79)⟩,⟨Z962,(R u101 Z1941 101),Z3246,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4069,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z971,(R u101 Z1986 101),(R Z3260 u123 123)⟩,⟨Z284,(R u56 Z1189 56),(R u106 Z2262 106),Z3525⟩,⟨Z522,Z1515,Z2471,Z3868⟩,⟨Z781,Z1656,Z2823,(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4100,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1022,(R u36 Z2029 36),Z3321⟩,⟨Z403,(R Z1232 u120 120),(R Z2354 u42 42),Z3617⟩,⟨Z566,Z1542,(R (R u114 Z2591 114) u122 122),Z3905⟩,⟨Z814,(R u36 Z1770 36),(R u121 Z2940 121),Z3992⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4152,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1066 85),(R u106 Z2158 106),Z3385⟩,⟨Z470,(R Z1339 u122 122),Z2379,Z3675⟩,⟨(R Z615 u92 92),Z1565,(R Z2646 u123 123),Z3927⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R u36 Z1842 36) u44 44),(R u121 Z3143 121),Z4020⟩⟩,⟨⟨Z158,(R u21 Z1130 21),Z2203,Z3465⟩,⟨(R u106 Z500 106),(R u21 Z1461 21),Z2414,Z3784⟩,⟨Z701,Z1608,Z2753,Z3948⟩,⟨(R u114 Z929 114),(R u37 Z1907 37),Z3211,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4074,(R u65 Z23 65),(R u65 Z23 65)⟩,Z982,(R u101 Z1997 101),Z3294⟩,⟨(R Z296 u69 69),Z1199,(R u101 Z2304 101),Z3568⟩,⟨Z533,Z1520,Z2478,Z3881⟩,⟨Z785,(R u37 (R u1 Z1666 1) 37),Z2850,(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4126,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1038,Z2052,Z3327⟩,⟨(R u1 Z411 1),(R u121 Z1274 121),(R u106 Z2361 106),Z3632⟩,⟨(R Z586 u28 28),Z1546,Z2613,Z3913⟩,⟨Z818,Z1785,(R u121 Z2944 121),Z4000⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4160,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 (R Z1075 u69 69) 85),(R (R u106 Z2168 106) u122 122),Z3417⟩,⟨Z480,(R (R Z1362 u25 25) u28 28),Z2387,Z3721⟩,⟨Z622,Z1572,(R u36 Z2657 36),Z3934⟩,⟨Z894,(R u101 Z1889 101),Z3178,Z4027⟩⟩,⟨⟨Z162,(R u21 Z1142 21),(R Z2217 u123 123),Z3500⟩,⟨(R u106 Z504 106),(R u85 Z1482 85),(R Z2430 u79 79),Z3792⟩,⟨Z718,(R (R Z1629 u28 28) u64 64),(R Z2778 u50 50),Z3955⟩,⟨Z944,(R u101 Z1932 101),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4084,(R u65 Z31 65),(R u65 Z31 65)⟩,Z988,Z2011,(R u124 Z3302 124)⟩,⟨Z336,Z1213,(R u101 Z2322 101),Z3575⟩,⟨Z547,Z1532,Z2487,Z3886⟩,⟨Z790,(R u101 (R u65 Z1703 65) 101),(R Z2856 u120 120),Z3983⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4132,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1044 21),(R u121 (R u106 Z2093 106) 121),Z3335⟩,⟨(R u65 Z443 65),Z1288,(R u106 Z2368 106),Z3656⟩,⟨(R (R Z591 u28 28) u44 44),Z1553,(R Z2619 u59 59),(R Z3919 u79 79)⟩,⟨Z822,(R Z1813 u100 100),(R u124 (R (R Z3099 u122 122) u123 123) 124),Z4008⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1103 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3434⟩,⟨Z488,(R (R Z1366 u28 28) u59 59),Z2392,Z3756⟩,⟨Z654,Z1584,(R u124 Z2682 124),(R Z3940 u79 79)⟩,⟨Z920,(R u101 Z1894 101),Z3198,Z4033⟩⟩,⟨⟨Z178,(R u85 Z1159 85),(R Z2222 u123 123),Z3509⟩,⟨Z513,Z1500,(R (R Z2456 u44 44) u64 64),Z3826⟩,⟨Z722,Z1634,Z2799,(R Z3961 u79 79)⟩,⟨Z954,(R u101 Z1937 101),Z3240,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4090,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1013 u28 28),(R u36 Z2022 36),(R Z3314 u120 120)⟩,⟨Z379,Z1222,Z2333,Z3613⟩,⟨(R Z559 u79 79),Z1538,(R u114 Z2583 114),Z3898⟩,⟨Z794,(R u114 (R u106 Z1755 106) 114),(R (R u56 Z2883 56) u64 64),Z3987⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4139,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1061 85),(R u121 Z2106 121),Z3352⟩,⟨Z455,Z1331,(R u106 Z2372 106),Z3665⟩,⟨Z606,Z1559,(R Z2641 u123 123),Z3923⟩,⟨Z830,(R u36 Z1822 36),(R u124 (R (R Z3104 u92 92) u122 122) 124),Z4016⟩⟩,⟨⟨(R u36 Z150 36),(R u85 Z1108 85),(R (R Z2196 u41 41) u59 59),Z3447⟩,⟨(R u106 Z495 106),(R (R Z1391 u92 92) u123 123),Z2401,Z3761⟩,⟨Z684,Z1597,(R u101 (R u85 Z2736 85) 101),Z3944⟩,⟨(R u114 Z925 114),(R u101 Z1901 101),(R Z3206 u122 122),Z4037⟩⟩,⟨⟨(R Z190 u100 100),(R u85 Z1170 85),(R u124 Z2255 124),Z3515⟩,⟨Z518,Z1511,(R (R Z2461 u44 44) u64 64),Z3831⟩,⟨Z749,Z1647,(R u56 Z2812 56),(R Z3965 u79 79)⟩,⟨Z967,(R u37 Z1959 37),Z3247,Z4063⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
