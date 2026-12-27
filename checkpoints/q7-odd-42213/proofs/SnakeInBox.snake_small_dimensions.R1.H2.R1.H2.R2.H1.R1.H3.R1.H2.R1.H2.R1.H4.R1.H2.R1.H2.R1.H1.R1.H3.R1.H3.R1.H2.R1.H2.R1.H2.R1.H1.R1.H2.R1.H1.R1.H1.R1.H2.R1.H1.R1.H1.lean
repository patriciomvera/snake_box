import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2612836 : Store4 := (node (node (node (node (node (lf 57349) (lf 483373) (lf 188022797295686) (lf 3178821)) (node (lf 1543675923) (lf 3557187603) (lf 1925227) (lf 3506553)) (node (lf 118209782210711) (lf 35738221912093) (lf 16577781975) (lf 100066161770526)) (node (lf 35736342749213) (lf 12953551024) (lf 3277079) (lf 117660629778496))) (node (node (lf 4630814725) (lf 7315234853) (lf 6376087579) (lf 3195211)) (node (lf 29139004497941) (lf 1387137825643986964) (lf 1648378493627121710) (lf 12080021520)) (node (lf 17044376608787) (lf 139101174472877) (lf 16846119099) (lf 1597475)) (node (lf 29139809902597) (lf 47834058006599) (lf 3244321) (lf 16643981379))) (node (node (lf 11208351879) (lf 3154436111) (lf 1099008067021586628) (lf 3539287)) (node (lf 99516071190661) (lf 1396149973036613654) (lf 203417839222834) (lf 98966247473176)) (node (lf 51131384569883) (lf 34638576148511) (lf 16779165886) (lf 126455112319016)) (node (lf 56627600613383) (lf 1477237857281671176) (lf 3522857) (lf 126458199326806))) (node (node (lf 83572078723204) (lf 26941189333009) (lf 9076870068535266164902) (lf 3359079)) (node (lf 47830836371475) (lf 12685107355) (lf 2040053) (lf 98966515908636)) (node (lf 17044242358287) (lf 12819325111) (lf 3547567) (lf 138550545711156)) (node (lf 22542605918217) (lf 5302181903) (lf 3522869) (lf 22542605918217)))) (node (node (node (lf 1106053) (lf 10994736881380318609442) (lf 1761493) (lf 3342661)) (node (lf 10134659219) (lf 12282405043) (lf 1007723) (lf 3277179)) (node (lf 7896026205551422750854) (lf 68723570745373) (lf 25233924200) (lf 10603790366)) (node (lf 18143888220177) (lf 811075) (lf 3473689) (lf 136352327729216))) (node (node (lf 11074183301) (lf 11879686285) (lf 68725718605909) (lf 3342667)) (node (lf 46732801155093) (lf 1098981675319574692) (lf 16040911023) (lf 1597456)) (node (lf 10404369013426366930962) (lf 139100905971869) (lf 68727731888189) (lf 15435874339)) (node (lf 11611218085) (lf 56630687948871) (lf 3227941) (lf 14227767368))) (node (node (lf 1122313) (lf 11879702695) (lf 1099008066618687652) (lf 3342685)) (node (lf 117110136283269) (lf 1107989974220161174) (lf 2007251) (lf 13087473688)) (node (lf 85835946946058649289785356) (lf 11732417495893935505438) (lf 25770819648) (lf 138549740404776)) (node (lf 100617059377319) (lf 745551) (lf 3260715) (lf 138552827412566))) (node (node (lf 11543879812) (lf 35737416572945) (lf 66527500754985) (lf 3244397)) (node (lf 47832447049751) (lf 12550824091) (lf 16980549845) (lf 13087506460)) (node (lf 34636696838159) (lf 12819292319) (lf 3178765) (lf 12214403126)) (node (lf 10920940892388331929608) (lf 14295916691) (lf 3506487) (lf 10920940892388331929608)))) (node (node (node (lf 1597587) (lf 1925295) (lf 1745049) (lf 3260743)) (node (lf 14161207443) (lf 12282388627) (lf 2056427) (lf 3416479)) (node (lf 1261025489527685140) (lf 139101174472891) (lf 8389615675) (lf 10604077086)) (node (lf 10625612834976808796184) (lf 1859779) (lf 3293467) (lf 14227767363))) (node (node (lf 4764803079) (lf 12684992653) (lf 68725718556701) (lf 3424597)) (node (lf 83417800140907063963435012) (lf 1098981675319459988) (lf 16040927409) (lf 15435874320)) (node (lf 120407194837147) (lf 9298023808194401632412) (lf 139105000128748) (lf 98967321215016)) (node (lf 12148121765) (lf 117661100425350) (lf 3211559) (lf 1925192))) (node (node (lf 40134925950981) (lf 11745419407) (lf 13208364209916567371846) (lf 3318163)) (node (lf 30238247673875) (lf 4228358203) (lf 2023635) (lf 126454038577176)) (node (lf 86321998758028) (lf 12953575611) (lf 3227907) (lf 13087703092)) (node (lf 127005875314855) (lf 1925339) (lf 3522861) (lf 138553901154406))) (node (node (lf 9961593105864873598982) (lf 12953460911) (lf 16712016103) (lf 3482023)) (node (lf 100615582834835) (lf 35738222026805) (lf 16443416757) (lf 126454307012636)) (node (lf 86441664369572614550798358) (lf 4362575921) (lf 3358995) (lf 12214689846)) (node (lf 128104984289445) (lf 51132995510293) (lf 3244351) (lf 128104984289445)))) (node (node (node (lf 4630585349) (lf 4094042157) (lf 1794139) (lf 3424585)) (node (lf 29138736029715) (lf 29140480991253) (lf 1941677) (lf 10469212176)) (node (lf 10268893333) (lf 106115557138605) (lf 16980599003) (lf 11274616867)) (node (lf 417827) (lf 11953832472922519257092) (lf 3359007) (lf 15435874371))) (node (node (lf 4765048839) (lf 1433647) (lf 1576312102422429726) (lf 3359063)) (node (lf 117108525670547) (lf 34638307581975) (lf 130857723297968) (lf 85772107743256)) (node (lf 837756402579759250) (lf 35738356244511) (lf 139104597409980) (lf 13087604776)) (node (lf 30239724216359) (lf 1477237857281687620) (lf 3326247) (lf 126458065109076))) (node (node (lf 40134926082057) (lf 16040452239) (lf 128108608413863) (lf 3195235)) (node (lf 47830836387863) (lf 8254906427) (lf 2056371) (lf 138548666662936)) (node (lf 103364630315148) (lf 106115691307167) (lf 3318163) (lf 126455917625396)) (node (lf 819750800968704134) (lf 5167947789) (lf 3309875) (lf 16913358972))) (node (node (lf 26940249612297) (lf 12953460905) (lf 2040041) (lf 3375481)) (node (lf 118209782161559) (lf 68723570860061) (lf 16712130743) (lf 138548935098396)) (node (lf 104464276209814) (lf 106115624304816) (lf 3227925) (lf 12885450816)) (node (lf 1044928033423917192) (lf 1531274456545656852) (lf 3440961) (lf 1044928033423917192))))) (node (node (node (node (lf 155653) (lf 876589) (lf 188022797295638) (lf 3227973)) (node (lf 3422724115) (lf 3959873587) (lf 893035) (lf 3539321)) (node (lf 118209782145159) (lf 33538661785629) (lf 16577781943) (lf 105563719991326)) (node (lf 18144022437905) (lf 1597507) (lf 3293463) (lf 126456722931776))) (node (node (lf 10000343173) (lf 90673421238059478307602444) (lf 8255135771) (lf 3244363)) (node (lf 46731190542357) (lf 1387141674136010772) (lf 1958119) (lf 12214255632)) (node (lf 32437673631771) (lf 139101174472861) (lf 2072701) (lf 589859)) (node (lf 10773096719422698307588) (lf 56630151028807) (lf 3326241) (lf 16644595832))) (node (node (lf 13355835527) (lf 4228243471) (lf 1099008067021586596) (lf 3178845)) (node (lf 117110136316053) (lf 105015642742935) (lf 2023669) (lf 100065759117336)) (node (lf 51129505521685) (lf 34638307647519) (lf 16510730430) (lf 11275165736)) (node (lf 56628540203047) (lf 647245) (lf 3162411) (lf 14362173526))) (node (node (lf 9887797121270329483268) (lf 35737416605737) (lf 9076870067985174806694) (lf 3408231)) (node (lf 47832446984211) (lf 16845873339) (lf 16712114389) (lf 100066027552796)) (node (lf 34636696870935) (lf 12819325087) (lf 3383707) (lf 105565330604086)) (node (lf 26940786647049) (lf 7449862223) (lf 3359031) (lf 26940786647049)))) (node (node (node (lf 1597573) (lf 1433773) (lf 2040023) (lf 3162439)) (node (lf 10403094675) (lf 12550840499) (lf 1941739) (lf 3309947)) (node (lf 1253401) (lf 95509714830349899919622172) (lf 136905708437736) (lf 116558836432926)) (node (lf 35736342732825) (lf 1614019) (lf 3490073) (lf 138551351017536))) (node (node (lf 13221666949) (lf 12684992677) (lf 51133398294557) (lf 3539277)) (node (lf 46731190509573) (lf 1098981675319574676) (lf 1958125) (lf 589840)) (node (lf 10404369013426501148690) (lf 139100905906333) (lf 8389500989) (lf 1925155)) (node (lf 99517145063557) (lf 56630687883271) (lf 3260709) (lf 14362001480))) (node (node (lf 13745036271623) (lf 12819243183) (lf 1099008067021340836) (lf 3211615)) (node (lf 7822122132367603810436) (lf 1107986125593821334) (lf 2007219) (lf 10201137176)) (node (lf 85837127663781805736280084) (lf 11732417495893667069982) (lf 3162371) (lf 100067638165556)) (node (lf 96218610196615) (lf 876635) (lf 3309867) (lf 15435915366))) (node (node (lf 25840603766799) (lf 11215908654132681342992) (lf 57731273269289) (lf 3342701)) (node (lf 47832446984199) (lf 16845856923) (lf 16980549813) (lf 10469572636)) (node (lf 52228882882575) (lf 12819226783) (lf 3244301) (lf 116560447045686)) (node (lf 10920940892388331913224) (lf 14698602707) (lf 3522871) (lf 10920940892388331913224)))) (node (node (node (lf 106662426886276) (lf 128655344124076) (lf 16711852185) (lf 3342663)) (node (lf 12013756563) (lf 837769598330101906) (lf 1941613) (lf 3383707)) (node (lf 1261021641035644936) (lf 103916399665309) (lf 8255135803) (lf 15771877406)) (node (lf 10625612834976674545680) (lf 1613893) (lf 3326235) (lf 14228676692))) (node (node (lf 4764852231) (lf 15906349229) (lf 12839492372788972978204) (lf 3473749)) (node (lf 86321931657363) (lf 1499191) (lf 1941737) (lf 1925136)) (node (lf 120407060603027) (lf 9298010295745849426076) (lf 1139548161054703804) (lf 100066832859176)) (node (lf 12148056197) (lf 126457193447558) (lf 3227943) (lf 16643981384))) (node (node (lf 22541666230281) (lf 16040452263) (lf 13208364209916567371814) (lf 3342687)) (node (lf 47830433718291) (lf 4094124083) (lf 2023603) (lf 10201423896)) (node (lf 103364630364308) (lf 106115691372719) (lf 3252619) (lf 12080185396)) (node (lf 127004935774343) (lf 15705260226) (lf 3522863) (lf 16643981419))) (node (node (lf 96217938911367) (lf 106114751766697) (lf 15638257833) (lf 3359091)) (node (lf 87421443301511) (lf 35738222026781) (lf 2040055) (lf 10469859356)) (node (lf 86441664369572614550798350) (lf 4362477601) (lf 3490067) (lf 15772074038)) (node (lf 792726454291169416) (lf 186923151433796) (lf 3277119) (lf 792726454291169416)))) (node (node (node (lf 4630618117) (lf 7315267629) (lf 6376104027) (lf 3457353)) (node (lf 46730922074131) (lf 33538661720085) (lf 16980484269) (lf 10603446288)) (node (lf 10268893321) (lf 106115557138589) (lf 16980598971) (lf 12080021539)) (node (lf 811043) (lf 14295801989) (lf 3490079) (lf 15436636262))) (node (node (lf 10134560903) (lf 3288719399) (lf 1859683) (lf 3408215)) (node (lf 117110136283283) (lf 1396149973036711974) (lf 1007715) (lf 86871619387416)) (node (lf 981886983952621714) (lf 35738356211759) (lf 16779231470) (lf 11274879016)) (node (lf 56628003282983) (lf 1477220814650114056) (lf 3375401) (lf 15772319828))) (node (node (lf 79791760533807327459983364) (lf 8781505959783715618958) (lf 9076870068535266394310) (lf 3228003)) (node (lf 30238247673863) (lf 3959840795) (lf 1859795) (lf 86871887822876)) (node (lf 1302559) (lf 12953575599) (lf 3326211) (lf 12080472116)) (node (lf 1035923583082487942) (lf 12249124504285601103884) (lf 3375413) (lf 138555109113976))) (node (node (lf 10035172900632860393480) (lf 1466419) (lf 1908905) (lf 3408249)) (node (lf 100615985488019) (lf 35738221977645) (lf 2023655) (lf 10603487262)) (node (lf 104464276177038) (lf 12953567420) (lf 3277077) (lf 13087801408)) (node (lf 1044931881915957384) (lf 1098995421161226388) (lf 3506497) (lf 1044931881915957384))))) (node (node (node (node (lf 155655) (lf 483375) (lf 188022327394326) (lf 3260741)) (node (lf 3422740499) (lf 3691405331) (lf 909419) (lf 3187075)) (node (lf 6715326495144419672198) (lf 68723570810925) (lf 16577650871) (lf 10603749406)) (node (lf 35736342749209) (lf 565315) (lf 3375385) (lf 12885778496))) (node (node (lf 13221568645) (lf 11879686309) (lf 16846119067) (lf 3260747)) (node (lf 29138736029701) (lf 103915996881045) (lf 16040911023) (lf 12885426192)) (node (lf 50029859676187) (lf 103915996946589) (lf 8389615709) (lf 14227767331)) (node (lf 10773132750418740527108) (lf 56630687899719) (lf 3178789) (lf 16912449603))) (node (node (lf 11208417415) (lf 7449600047) (lf 1062977070576468132) (lf 3244381)) (node (lf 99516339626117) (lf 855784546461073558) (lf 2056437) (lf 105563317338136)) (node (lf 51129237020685) (lf 11732417495893935570990) (lf 137455464202430) (lf 15771959336)) (node (lf 88859811084653856798556166) (lf 745549) (lf 3195179) (lf 15772336214))) (node (node (lf 9887797121271134789636) (lf 26941055115281) (lf 1908841) (lf 3457383)) (node (lf 30238650327047) (lf 12819325083) (lf 16712114357) (lf 105563585773596)) (node (lf 52228882915351) (lf 105015642808479) (lf 3178761) (lf 12214362166)) (node (lf 10920940892388331929636) (lf 6375989263) (lf 3408183) (lf 10920940892388331929636)))) (node (node (node (lf 1204359) (lf 1925293) (lf 1761433) (lf 3211591)) (node (lf 14161191059) (lf 12148170899) (lf 1958123) (lf 3342715)) (node (lf 18143619751945) (lf 106115557187765) (lf 2056315) (lf 117658348077086)) (node (lf 35736342732817) (lf 1630403) (lf 3522841) (lf 589891))) (node (node (lf 13221798021) (lf 11611185293) (lf 68725718556749) (lf 3375445)) (node (lf 46732801187861) (lf 1098977826827436180) (lf 16040960177) (lf 14227767312)) (node (lf 87421711769747) (lf 7084401006900703232156) (lf 8389369917) (lf 16643981347)) (node (lf 12148088997) (lf 98531217785703672605851654) (lf 3309861) (lf 15435874376))) (node (node (lf 40134925950983) (lf 16040468655) (lf 1892455) (lf 3277151)) (node (lf 1237015) (lf 1107989974220062870) (lf 2056439) (lf 116558433779736)) (node (lf 85837127663781805736280076) (lf 106115691405495) (lf 3187075) (lf 105565196386356)) (node (lf 127005338443943) (lf 12175328519692063703106) (lf 3326251) (lf 15772467302))) (node (node (lf 43432789811215) (lf 106114751783081) (lf 66527500509225) (lf 3285391)) (node (lf 84022336846697872777953286) (lf 9224227824150620029082) (lf 2007253) (lf 116558702215196)) (node (lf 52231030431759) (lf 7084410014100092207262) (lf 3244303) (lf 117659958689846)) (node (lf 92919941079177) (lf 14698569875) (lf 3178813) (lf 92919941079177)))) (node (node (node (lf 1089541) (lf 1417261) (lf 2039961) (lf 3375433)) (node (lf 7748434236364146507923) (lf 1482805) (lf 1639370194860736556) (lf 3342721)) (node (lf 1261025489527685128) (lf 139100906021045) (lf 13946297033705294348346) (lf 136350046027806)) (node (lf 303139) (lf 46734412161093) (lf 3440925) (lf 14362001475))) (node (node (lf 2617434119) (lf 15906218125) (lf 52232909938719) (lf 3490133)) (node (lf 99516071190675) (lf 34638307680279) (lf 15906709681) (lf 16643981328)) (node (lf 120409073885339) (lf 1564735) (lf 139105000128700) (lf 105564391079976)) (node (lf 810742502202318980) (lf 40136939708425) (lf 3260711) (lf 16912449608))) (node (node (lf 40133852274697) (lf 12819226767) (lf 13208337187768711561254) (lf 3514795)) (node (lf 17044108140551) (lf 8254890043) (lf 2056419) (lf 15771828248)) (node (lf 103364630364300) (lf 106115691372703) (lf 3260675) (lf 116560312827956)) (node (lf 127005875364007) (lf 6241755205) (lf 3178801) (lf 16644923512))) (node (node (lf 11678113926) (lf 11879686313) (lf 16712016103) (lf 3391859)) (node (lf 100615985504407) (lf 33539064504349) (lf 16712130791) (lf 15771861020)) (node (lf 855771350710796430) (lf 11806208975238779502624) (lf 3178773) (lf 136351656640566)) (node (lf 1044931881915957412) (lf 186923151433748) (lf 3326271) (lf 1044931881915957412)))) (node (node (node (lf 2483200005) (lf 4094009381) (lf 8255152219) (lf 3490121)) (node (lf 46731190509587) (lf 1387141674136125476) (lf 1957999) (lf 286736)) (node (lf 84122707067016) (lf 139101174472885) (lf 2056411) (lf 12214255651)) (node (lf 1351717) (lf 116561454579844) (lf 3522847) (lf 1925187))) (node (node (lf 11208302727) (lf 4228259887) (lf 13060772241828601151522) (lf 3473751)) (node (lf 86321931657349) (lf 1396149973036711958) (lf 1007667) (lf 10200834072)) (node (lf 1286173) (lf 35738356211743) (lf 137455464202430) (lf 116559507521576)) (node (lf 30239321546759) (lf 12101532526851584983048) (lf 3457321) (lf 136353669906516))) (node (node (lf 92919001325703) (lf 1450033) (lf 9076870068535266394278) (lf 3309923)) (node (lf 47832447000599) (lf 8254873627) (lf 1859763) (lf 10469269532)) (node (lf 52229017165847) (lf 12953575583) (lf 3350935) (lf 15772057652)) (node (lf 1035927981531652230) (lf 6375989319) (lf 3391797) (lf 1035927981531652230))) (node (node (lf 10035244958226898321416) (lf 3691421747) (lf 16712016041) (lf 3449251)) (node (lf 100615985488007) (lf 35738221977629) (lf 2023639) (lf 92369580261406)) (node (lf 18144022470681) (lf 106115624304816) (lf 3293461) (lf 12885491776)) (node (lf 1044931881915941000) (lf 1761367) (lf 3522881) (lf 1044931881915941000))))) (node (node (node (node (lf 9518817198302440767492) (lf 876603) (lf 1108003719927611542) (lf 3293509)) (node (lf 10109040946669330530323) (lf 92484965266054652776169490) (lf 876643) (lf 3219847)) (node (lf 7895918115861830975622) (lf 68723570810909) (lf 2039929) (lf 13087522846)) (node (lf 35736342749201) (lf 581699) (lf 3408153) (lf 15772155968))) (node (node (lf 13221601413) (lf 12685025453) (lf 137453652033690) (lf 3293515)) (node (lf 46730922074117) (lf 846776247694688404) (lf 1958063) (lf 548880)) (node (lf 10404369013426501156891) (lf 139100905971885) (lf 8389615677) (lf 14362001443)) (node (lf 99517413531813) (lf 47833655336967) (lf 3195173) (lf 16913031292))) (node (node (lf 13356032135) (lf 91277957943850287122137102) (lf 1099005867595432100) (lf 3277149)) (node (lf 117108525670533) (lf 1107989974220161190) (lf 2007267) (lf 10201096216)) (node (lf 51131384569877) (lf 11732417495893935570974) (lf 8389599297) (lf 136350717116456)) (node (lf 88859811120685952352403462) (lf 876621) (lf 3244331) (lf 136353804124246))) (node (node (lf 95118293049477) (lf 35737416605713) (lf 66527500755017) (lf 3506535)) (node (lf 47830836371463) (lf 16845889723) (lf 2072821) (lf 10469531676)) (node (lf 52231030431771) (lf 12819292335) (lf 3211529) (lf 13087719478)) (node (lf 10920940888539839889416) (lf 14698586323) (lf 3473719) (lf 10920940888539839889416)))) (node (node (node (lf 1597575) (lf 1532079) (lf 2040021) (lf 3227975)) (node (lf 10403111059) (lf 12550856883) (lf 1925347) (lf 3391869)) (node (lf 10330320810210796666888) (lf 106115557187741) (lf 8389615707) (lf 126454441230366)) (node (lf 35736342700049) (lf 1728707) (lf 3244315) (lf 1597512))) (node (node (lf 1543577607) (lf 15906218149) (lf 51132995575837) (lf 3391829)) (node (lf 46732801122309) (lf 9002857884217955877012) (lf 1958121) (lf 14362001424)) (node (lf 102815008792731) (lf 9298023808194401697964) (lf 14020088513050138345532) (lf 16912449571)) (node (lf 11342749829) (lf 127008023044231) (lf 3326245) (lf 876616))) (node (node (lf 40133852209157) (lf 12819226791) (lf 56631493189671) (lf 3293535)) (node (lf 17044108140563) (lf 9076653868811560468630) (lf 2023651) (lf 117657945423896)) (node (lf 846763051944411276) (lf 106115691405471) (lf 3195139) (lf 12080144436)) (node (lf 100616656707719) (lf 1794243) (lf 3391789) (lf 136354877866086))) (node (node (lf 9961593105863934074886) (lf 11879702697) (lf 1908967) (lf 3342703)) (node (lf 87421443301523) (lf 1548349) (lf 2007221) (lf 117658213859356)) (node (lf 86440483642843358226989070) (lf 1581121) (lf 3522833) (lf 126456051843126)) (node (lf 128104447402121) (lf 1744981) (lf 3244349) (lf 128104447402121)))) (node (node (node (lf 1409359877) (lf 3288703013) (lf 136353804877976) (lf 3408201)) (node (lf 1220629) (lf 33538661834773) (lf 2072813) (lf 10200743952)) (node (lf 1261025489527668744) (lf 139100906021021) (lf 2072827) (lf 138549069316126)) (node (lf 319523) (lf 46734143692805) (lf 3522845) (lf 14362894422))) (node (node (lf 4764917767) (lf 8707709976289488437388) (lf 52232641437727) (lf 3539285)) (node (lf 99516339626131) (lf 30239992635415) (lf 1941681) (lf 16912449552)) (node (lf 120409073901723) (lf 35738356244535) (lf 139105000063164) (lf 11274838056)) (node (lf 1368103) (lf 57729259970569) (lf 3309863) (lf 117661971955796))) (node (node (lf 40134926016521) (lf 16040583343) (lf 13208364209916567142438) (lf 3162467)) (node (lf 30238650343447) (lf 4228341787) (lf 2056403) (lf 136349643374616)) (node (lf 846763051944411276) (lf 12953575607) (lf 3293443) (lf 117659824472116)) (node (lf 127005875298439) (lf 7315497029) (lf 3277107) (lf 16912449643))) (node (node (lf 9346855575561) (lf 12953460909) (lf 15638257833) (lf 3252619)) (node (lf 100615582834823) (lf 68723570860085) (lf 16712130775) (lf 136349911810076)) (node (lf 87421510402190) (lf 106115691421873) (lf 3195157) (lf 138550679928886)) (node (lf 8560081976655523119240) (lf 186922681532436) (lf 3350935) (lf 8560081976655523119240)))) (node (node (node (lf 4630683653) (lf 3020201997) (lf 8255168603) (lf 3162443)) (node (lf 46732801122323) (lf 1387141674136125460) (lf 1648378493627318350) (lf 11274616848)) (node (lf 1269787) (lf 106115557073053) (lf 2056379) (lf 12885426211)) (node (lf 29140078370853) (lf 1630279) (lf 3178785) (lf 1597547))) (node (node (lf 13355786375) (lf 7449485359) (lf 1892579) (lf 3490135)) (node (lf 99516339658901) (lf 1396146124410372118) (lf 811059) (lf 92369177608216)) (node (lf 51129237069845) (lf 35738356146207) (lf 16779231422) (lf 117659019165736)) (node (lf 56628540153895) (lf 1477237857281687560) (lf 3506473) (lf 138552693194836))) (node (node (lf 92919001325701) (lf 35737416622121) (lf 9076843046387410583718) (lf 3342691)) (node (lf 30238650327059) (lf 12819341499) (lf 9224480056518695862450) (lf 92369446043676)) (node (lf 52231030448159) (lf 105015911309471) (lf 3416479) (lf 136351522422836)) (node (lf 1384489) (lf 7449731143) (lf 3506485) (lf 1384489))) (node (node (lf 10035244966473436872716) (lf 3959857203) (lf 16712016041) (lf 3473785)) (node (lf 118208171532423) (lf 68723839311925) (lf 2023607) (lf 98966650126366)) (node (lf 18144022470673) (lf 12953567408) (lf 3211543) (lf 116561118134336)) (node (lf 385069) (lf 52232641372183) (lf 3547567) (lf 385069))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb3228ac4890a29 0xac2162c2c509a6 0xb22153c2a70996 0x6ac15342cd8512) (w 0xd6c10947dd818a 0x131429b47df86a2 0x2a414f45378a72 0xaaa3f0c27d0a73)) (q (w 0x1a4c31c47e38636 0x178e34985e28fcb 0x44415e87e78b0a 0x1a3a3f4c0a904fa) (w 0x94c167468f8d22 0xcac10983670a7a 0x112a3f5c537062e 0x1d2222c445098e))) (q (q (w 0x137422e444b84b2 0x37408847ed89a6 0x134426b853a8fdf 0x1fce24b85308fe3) (w 0xaf23fac7e50b09 0x1fe607487f784fa 0xa7a3fdc0e90809 0x19b42da47fd8142)) (q (w 0x1ffe24b87608b6b 0x200627284eb0fb5 0xd3e1a783590425 0x1eca1acc1ad03f1) (w 0x20163658803882a 0x18b2403c5170a69 0x1cf231cc6390d26 0x13ac40348098822)))) (q (q (q (w 0xfda406c31d1017 0x19cc260480f8c72 0xc9c29a46738ac6 0xdac10948118a2e) (w 0x1994338863c9027 0x205e2f185da902b 0xda416448198576 0x1a44317481b89fe)) (q (w 0x108c16e812a903b 0x108e40d876285bb 0x84a2bfc57f01d9 0x13cc285481f84e6) (w 0x90c12082ba9043 0x208e13c83808487 0x1ef2412c27d0541 0x14da413c75f0186))) (q (q (w 0x15642c14829892e 0x172c32886268ab3 0x84a2c1c209079a 0xa9a415c48d094e) (w 0xc7429a482d834e 0xd741bf482f89d6 0x8242ae85cc9063 0x206640c88248b9b)) (q (w 0x20ce2ee86910cf5 0xb2240cc27d1031 0x73c162483589fe 0x20e61ae817a906f) (w 0x20ee19484eb0a69 0x177241ec2250425 0x1e8c009483f8d22 0x210632a85de8f47))))) (q (q (q (q (w 0x72416248438c6a 0x211e1b08212908b 0x7f231ac6550c69 0x19ea424c1ad04f2) (w 0x1982425c3f7103a 0x22c0ba484d8d26 0x213e27f82ca8117 0x14c22e5c5cb0411)) (q (w 0x109a3f5c7eb0996 0x11421f6c3ed0266 0xdfa2b1c5630cc2 0x157c2f2466184f2) (w 0x209413e85dd057a 0x1c1e383801290a3 0xe02429c5050595 0x148426f48558646))) (q (q (w 0x186633e86188a43 0x154242bc5170a75 0x1c2e388598cee 0xc54193821290b7) (w 0x1c42c862290bb 0xa241564859879a 0x2186271850a90bf 0xaea431c2ef0555)) (q (w 0xcac109486584fa 0x15742ad4867862e 0x157611582128ab7 0xb3415682ab06be) (w 0x195431f48698512 0xe62435c5e90c7f 0x187c436c54d0c02 0xa3c109486f879a)))) (q (q (q (w 0x116427a850a90e3 0x21ce1a6837a88b3 0xf4a22cc4e108b1 0x13842854875871a) (w 0x21e628f821290ef 0x187243dc86b057d 0xefc2df861d8caa 0x15842c645bf83d2)) (q (w 0xdfc18f834e8b1b 0x28c370487d8702 0x2206272850a90ff 0x15462a98551000d) (w 0x5e22a9c4e10881 0xfac2904883825e 0x221614482a88a43 0x7a42e0c5610b81))) (q (q (w 0x17ae2b085ea910f 0x8222b0c5610bc1 0x6c444245e190b6 0x171e2e3820890b7) (w 0xf32444c4bf0575 0xc3410946238c46 0xc9418982129117 0x223e3c386e5111b)) (q (w 0x1474448c131084d 0x225624b84429127 0x17762ee86910b0d 0xa8244bc22b0555) (w 0x19c430d48998152 0x21fe054887e8c37 0x1a7a049c0930525 0x110a149c05900aa)))))) (q (q (q (q (q (w 0x35c160449b8936 0x227640e85869137 0x15362a6854b000d 0x157e2af862f07e9) (w 0x16f244fc7e50bb5 0x152a2dec5890ce2 0x10122a5c00710da 0x3743f7886d8fea)) (q (w 0x21ee43d84049143 0x21e2451c3570a79 0x227408848798922 0x22741fa48a587ea) (w 0x6540cc8898914f 0x22a602986ae9133 0x1c02455c33d0581 0x177415048ad81b2))) (q (q (w 0x22c61c983ba915f 0xe6c22348b387f6 0x162c420829e916b 0x2e409680949083) (w 0x2e61b18544812b 0x2e245bc09707e9 0x94403a40b98a3e 0x22ee18386e49173)) (q (w 0xcc2445c3191115 0x6cc15648bd8456 0x205e40b829e917f 0x13e4460c4790a15) (w 0x13e423c88809187 0x231e27088c2918b 0xfd2464c0a30dc5 0x233605188cb8862)))) (q (q (q (w 0x160a467c27106fd 0x142a092c123024a 0x84a23ac4f508ea 0xdfc1bd8227061e) (w 0xe0411282a691a3 0x234e1ab853e844b 0x18e41fa48d58a0a 0x14c35548d78806)) (q (w 0x1f6444548d980b2 0xc7c10948db863a 0x8a40ac430f861e 0xe0246ec3810453) (w 0x229c08748df84ee 0x108e211870291c3 0x238e22b88150809 0x108e06680d90845))) (q (q (w 0xe941fa86390809 0xe041a9830e91cb 0xc3c43948e786fe 0x239c13b82710426) (w 0x239e138888a90e7 0xd3a46fc31911bd 0x23a61bd838104ee 0x76a332c6710cc9)) (q (w 0xb1c164824901ee 0xaac16f88bc8ce3 0x9241bf48bd855a 0xd4c13b821291d7) (w 0x23b61bd8381069a 0x19e2477c4e108e9 0x4bc17648f18fca 0x13fc1ab82c685db))))) (q (q (q (q (w 0x23d6097815291e7 0x23de28180890599 0x23e623684690f59 0xe0441ec24b1079) (w 0xac615582b10516 0x25c05f88cb0ded 0x23f6012844691f7 0x23fe26384dd0551)) (q (w 0x240621f84a308c5 0x1374156490389f6 0x156c00344c7898e 0x241602b83c08ab7) (w 0x241e1a988eb058d 0xe041bf83531115 0x22fe27788be9213 0x52a485c3a508ad))) (q (q (w 0x18ec2ca840102ca 0x18bc31886910cfa 0x18be1b388468b2b 0xb1a318c49d0a79) (w 0xd9c29e867d84a6 0xb2a423c4ff0a2e 0x243614482cd049e 0x243e266851b0426)) (q (w 0xab2488c5030599 0x30445f4897912e 0x17f62ff85fc9227 0xb3248ac2490589) (w 0xb3248bc4ff0c5e 0x217248cc35709fe 0x14f248dc289108e 0xd3c1bf491d90f2)))) (q (q (q (w 0x24861268878923f 0xcca491c0ad1195 0x116a492c20b041e 0x24541bf4927887e) (w 0xe94200435386a6 0x16762ff859c922b 0x150c29f84a710f1 0xaf419a853e9253)) (q (w 0x206a495c4bd0a1a 0x24a2496c28901ea 0x13ec25180b91026 0x1c5c07487768173) (w 0x242447388ec9027 0x242626a844891cf 0xd8c29f492f8a62 0x14ca498c8790426))) (q (q (w 0xaac15884d90916 0x150a158c31d06f6 0x1dba266c541099a 0x22e22a0c70f01d2) (w 0xe341d945438082 0xec61c683b08767 0x217a1cec38b0739 0xba4049485f89ca)) (q (w 0xba605f87e28127 0x71a24ac4830929 0x65c0e241c7832e 0xa1e0cc8286838b) (w 0xeb21ccc3850731 0x121425043ad870e 0x127e242849e8943 0x68a21ec4870879))))))) (q (q (q (q (q (q (w 0x6540d241a3832a 0x1f8e2758810834b 0x22d224dc4e70935 0x3a4455481189da) (w 0x22d6273892e9157 0x108a106c20d10e9 0x2434434442381ba 0x1fae28b87ea90d3)) (q (w 0x1a2abc557000d 0x1554003454f8a9e 0x15562b88086800f 0x822043c573010d) (w 0x171410445718b86 0x8262e482088ae7 0x88a2e1c5cf0445 0x174c12342238ba2))) (q (q (w 0x17162eb8286848f 0xf32143c5d9050d 0x18841e645c98c3e 0x174631283cc8b9f) (w 0xf322e9c6270799 0x18ac1ed43cd8c52 0x175e32d843c87b7 0x10f22ecc65f0879)) (q (w 0x197421e461f8cb2 0x10f632b843c8c43 0x1452260c6750981 0x1a3428a46258d12) (w 0x145634585148c4f 0x15522ccc6930b31 0x1a442e145558d26 0x130634884c08b87)))) (q (q (q (w 0x166a2c5c6550b15 0x1954043459b8caa 0x165e2ff8596810f 0x88a2b7c5ff0add) (w 0x17fc12342238bfe 0x17fe342860a848f 0x17222b8c6850ae1 0x1a1421e45c98d0a)) (q (w 0x15de3438576887b 0x153a2d3c6870b4d 0x1a1c2b9454f8d0e 0x173e34385ce8ae7) (w 0x15e2305c6870c3d 0x19dc2d445798cee 0x16ce33b85b28b53 0x183a301c6770c05))) (q (q (w 0x19dc2eb460f8cee 0x16ae33685aa8baf 0x1842302c66d0c09 0x19b400346118cda) (w 0x8263368208800f 0x15f22e8c66d0ba1 0x19442c8457d8ca2 0x181e32886068b23)) (q (w 0x155a30fc6510c9d 0x19442e945578ca2 0x17d62fb85f48ba7 0x164a2d7c5f70b5d) (w 0x17dc2dc45938bee 0x168e2fb85a28b73 0x4a1c7c38f0025 0x1c84009438b8716))))) (q (q (q (q (w 0x18a63cf80128bef 0x4a1c1c3830025 0xe44009438d871a 0xf3e1e780128723) (w 0x4a315c7390025 0x1e4c009464f8f1e 0x19563bd80128ca3 0x4a32bc7a70025)) (q (w 0x1d9c00946598f2e 0x19763cd80128cb7 0x4a32fc6c90025 0x1aa4009466d8ea2) (w 0x4e37480128ceb 0xf4a008c01107a5 0x3c1e9400b8016 0xf4e0cd85d8801f))) (q (q (w 0x10f22ecc19b0c41 0x66c305443d8336 0x175e0cd85d68c17 0x1faa310c31f11b9) (w 0x3c432a467789fe 0xbfc37c468581ee 0x443d1468785fa 0x1a263ea800b001e)) (q (w 0x1a2e07b80f10f45 0x1a3619e80e90579 0x1a460e8850308bd 0xcc2349c5eb0579) (w 0xab4221828b0932 0x6b427784c7054e 0x1654472433188f6 0xe9405683071246)))) (q (q (q (w 0x20cc14f45958862 0x6b414682ac8d53 0x1ba631788348d93 0x1c86056884b0a11) (w 0x1ce63a983a50eb1 0x1d4623b84a30971 0x215c29f825706d9 0x10d42e9436d8a2e)) (q (w 0x6ac1564767886e 0x1c2419e87688ef7 0xb1c1b0883c8f1f 0x11dc3f681fb03f2) (w 0xd860e884ff0946 0xcf413e88170ff1 0x3dc078862a8f27 0x12640e688788c57))) (q (q (w 0x128c3a8853d08ba 0x1e5e23d843f09f6 0x13343cdc2271241 0xdfc3cfc37b0a7e) (w 0xaa23d3c4fd06ba 0x22741fc40298052 0x20741fb43f9822e 0x6ec0e085e08fd7)) (q (w 0x205e28b853e8fdb 0xbb2425c0d10aa1 0xa1415e48758516 0x205a068c0d11173) (w 0x8141a548dd89fa 0xd743804205868e 0x33c088434786ae 0x35c452434b8136)))))) (q (q (q (q (q (w 0x24be0df84549243 0x24ce05d80c90705 0x2c00780110ca9 0x24de0de82be926b) (w 0x212a49cc35d06f9 0x35c15e40db81b6 0xd2410485f29097 0xe141f9420985a2)) (q (w 0x9ac2b885d48be7 0x175614482aa84d7 0x24a249dc369102d 0x24f61ab83790632) (w 0xb0249fc4bf08a9 0x79a4a0c23d0476 0x1be24a1c197032a 0x1a0a4a2c31d0636))) (q (q (w 0x142408a89478b1a 0x252e19a82ba9293 0x22124a6c2d90691 0x1e124a7c4eb063a) (w 0x13324a8c7d7101a 0xbcc0a449538946 0x255e02c83be92ab 0x79a4acc059022d)) (q (w 0x128c2a2495b803a 0x257e30e868092bb 0xafa49ac7871269 0x199433f496181ae) (w 0x6dc167467f8a12 0x24a413b837c92c7 0x98c2e5496586ba 0x75422e425f84be)))) (q (q (q (w 0x1e7c49e4967894a 0x19623cfc4ff06ae 0x1f14008800b001e 0x1f8c317853e927b) (w 0x1f7c49449698a2e 0x9c43ef891c92d7 0x6fc0f3491d84ee 0x25be26a845c92db)) (q (w 0x22344b8c36b1251 0x1f9c1604973864a 0xcf406b87e7822a 0x7a42de811492eb) (w 0x9dc13882128b7b 0x1234248853a92ef 0x1f7c25484cc92f3 0x101a4bdc3191116))) (q (q (w 0xaaa4bec0cd073e 0xdac29e40298052 0x35c386497f894e 0x35c19e82bc9303) (w 0x26160ee81f69307 0x261e19d81c30575 0xe1c1c283b90f19 0x262e0e482c69313)) (q (w 0x116622d845908b9 0x1604076498d89e6 0xc64112498f800e 0x13ac15842258fbe) (w 0x264627387f28563 0xd4e1ab835311a1 0x12e41bf84990fbd 0x13ec251891c91a3))))) (q (q (q (q (w 0x234625188d0923b 0x264e46f87df06f5 0x1d024cac0e90805 0x111a4cbc73b08ce) (w 0x112c2a24999898e 0x130c26784469337 0x266e26c899a933b 0x267e24c81b10885)) (q (w 0x19f24d0c43f0885 0x32445f425784ae 0x11602281da8cfb 0x13d4238843f08b1) (w 0x13d640a845488b3 0xdec266824d061d 0x21e243ec87d06ba 0x18bc266853f04ae))) (q (q (w 0x269606288be9347 0x10124d3c80d0e91 0x138446049a98fca 0x216e192885a9183) (w 0xaea4d5c41b07e9 0x10124d6c1970332 0x15435349af81ba 0x1a9e1c283870776)) (q (w 0xe041bd82e51079 0x26ce2f186789363 0x26d61c283870775 0xe144da810d07ed) (w 0x18f430d863b103a 0x1de2086c387135e 0xab418d827b1306 0x1c141c181ab0fba)))) (q (q (q (w 0x28c37381310266 0x139402c87370222 0x142a4dac40f0f22 0xe141c383bd08ca) (w 0x26d404b88a0936f 0x103c3c8810d136e 0x16342f580dd09ca 0x26bc31e861b0c82)) (q (w 0x103c3c8410d870e 0xfdc3c849b58152 0x4343a789b5081e 0x1e344d7863b103a) (w 0x4363ca8385070e 0x102c08684150d8d 0xe1c4d7410d8eca 0x26de21885f2936b))) (q (q (w 0xa7a086c4f30219 0x129c26649b99086 0x5ea4dec35b1377 0x13324dfc4cd04b2) (w 0x1c1441c835d0896 0x1f9420287fb019a 0x42408e444b870e 0x2b437381310266)) (q (w 0xeec1fb8049012e 0x1e3422586150c5a 0x103420887950f22 0x4263b28385070e) (w 0x11b402488490e6d 0xe1c1dc83bb08ca 0x26dc373444b870a 0x1c1415881310f4a)))))))) (q (q (q (q (q (q (q (w 0x1f941fb87fb012e 0x112c30b8615103a 0x10443ca87910f1a 0x1d3c1c28387081a) (w 0x1d9408687a10212 0x19c4de82128213 0x4d418d838302b2 0x25c05186e70266)) (q (w 0xe143ce862d07ee 0x19c27e896a8897 0xc6c1c180c502b2 0x2482033c79d0266) (w 0x14fc1ae870502fa 0x4ce051843109fa 0x1b9c099882f0f49 0x26d43ca842500ce))) (q (q (w 0xa9a033c44b0fca 0x1cdc3cc81ad12f6 0x19e4284846d08ce 0x1e343ca89af0fca) (w 0x19c3c889330812 0x1e32033c79d070e 0x24ac27d879908ce 0x190431d85eb0982)) (q (w 0xe241c380dd135e 0x19e4284413384fa 0x4cc30bc7e50897 0x10243ca8387135e) (w 0x42436380670e9e 0x4ce08687a10eca 0x158433985270fc1 0x2a41fb86370c5a)))) (q (q (q (w 0xe241c281330f22 0x1b1c033874f04fa 0x4343d087650212 0x212627385348267) (w 0x18dc2b087e105de 0x24ce1c280a907ee 0x1f9420489af0f29 0x1b9c050829f0bb6)) (q (w 0x13a429a82ef0646 0x4cc3d289330f22 0x1d3c13e8425070e 0x1d9408486c700ce) (w 0x1fca033c10d0f42 0x139c3d28109884a 0xe1c3fd41338f4a 0x1de42a381328fe7))) (q (q (w 0x19e08687a100ce 0xa9a086c4fb12b9 0x128c29d4133835a 0x145c4c8493389f6) (w 0x1fcc31c85f292bb 0x4400583828be7 0x26c64d882a68c73 0x14224dbc0ad053d)) (q (w 0x11b41de49bd92be 0xeea4e0c385070e 0x1014066811d0092 0x1f941c283870f2a) (w 0x1e34340861d0cf2 0x1e441fb8097081a 0x104433d881d070a 0xe241c3892e8777))))) (q (q (q (q (w 0x19c3ce86389387 0x18e6353878c80cf 0x1902353c5171075 0x119c3cc46938d26) (w 0xe2428686729077 0x271e28b897e938b 0x212a450c0a91141 0x11ac4e149c984fa)) (q (w 0xbac172853e9387 0x230627988c085d7 0x1e444da80a9101d 0xe14205840f0f2a) (w 0x14fc1ae813a9397 0x273617584d707d6 0x1f824e7c4f70a15 0x13dc43b49d185fe))) (q (q (w 0x10544e586c689ef 0x272e23a84e50e9e 0x274e1c280a907ed 0xab24e5c9cb0ec9) (w 0x275e26989d5835a 0xfdc04b847f0a16 0x270c39b84e5070a 0x274c3a7863d0cca)) (q (w 0x1e444da863b103a 0x1e3420a86c7081e 0x15408a447f8f32 0x272c23f8794936b) (w 0xa7a23fc7650816 0xc1c14f49c384fa 0x276602e811c9397 0x1cc079836b02f5)))) (q (q (q (w 0x3c273810893b7 0x1e92084c0670f3a 0x1e8408489dd8a8e 0x257c4e049df88fe) (w 0x17439b846d0a12 0xeec284495f8092 0xd743cb49c188da 0x142423382790f32)) (q (w 0xe141fb881d0cf6 0x18b43f287f30e0a 0x270439b838507ee 0x10443c8840d0f2a) (w 0xdfc136830e8fe7 0x1b9c31087df06f6 0x3cc38285f30862 0x1e443f98097023a))) (q (q (w 0x1e7420684110f2a 0x17ce4af89c10e6e 0x1e32310c27d1395 0x13f417545f38be6) (w 0x185423385628e0b 0x127425186390f32 0x13f409d84250a76 0x1e341c483870e0a)) (q (w 0x109630d86388277 0x158e3ca89af0c7a 0x1e8436383870276 0x128c41d85088277) (w 0x1f941ae84cd0cf2 0xe1c2048795135e 0x273402184068c73 0x105c07f84fd1072)))))) (q (q (q (q (q (w 0x4ec363878d0c72 0x343d287a10be6 0x11fc08489df0ef2 0x54a021c76500ce) (w 0x25743d240678636 0x19c37340ff8a8e 0x274c04b80a30e9e 0x19e3c8838507ee)) (q (w 0x4261c384090ac5 0x42403384250c65 0x3fc3bc87650086 0x9e43ce88d080cf) (w 0x11b423387370f32 0x1e341dd850908ca 0x1a0430e89888213 0x544198413b8a12))) (q (q (w 0x125c1ce80c1004e 0x13bc0d684470886 0x27142ed829c870b 0xbbc2218531033a) (w 0x9f441484e7092e 0x1e6421f846513ba 0x4243bc813b08ce 0x1d9403386c70f1a)) (q (w 0xeec1c2874e8777 0x119408484110086 0x1e6421f846d0e6e 0x1b1c3c6813b08ce) (w 0x1474213404380ce 0x42630c85f880cf 0x10e021847f0f41 0xb2a09dc0bf02a5)))) (q (q (q (w 0xa3c33843858522 0xdfc48e897704f2 0x10c3ce84ff06ae 0x207433d85088777) (w 0xeec07f8778884b 0xeee26c853e81ff 0x10a23fc3691036 0x3fc3d084e11186)) (q (w 0x158e1ab82c481ff 0xa7a2f9c1d10595 0x13bc15645f984f6 0x2d415646198512) (w 0xb3a31cc4ef035a 0x1862373c4ff06d2 0xd8c43a4705835a 0x2d406086508e6f))) (q (q (w 0xcdc04085e08ecb 0x178615d8987057e 0x1e360d6828b0551 0x116a3c8c26d103d) (w 0x13ec230479989f6 0x15723f9c4a308c3 0xca4372455d8a36 0x1a4621f8690903f)) (q (w 0x20e604f80af0ab5 0x2c00780110cbd 0x134429f483b8daa 0x37420144d789ae) (w 0xb7c10948758fca 0x14d429882331187 0xa04010898e91a3 0xfc414f82a304fa))))) (q (q (q (q (w 0x1a462398690923b 0x16a407589370345 0x24de2e585c70aae 0x1f9415f80390809) (w 0x3ac34186790bd6 0x17a431f840292bf 0x1c624c3c7f901d2 0x1b242fb498988fa)) (q (w 0x14224c7c05d00be 0x142a4e0c111128e 0x271627c84e508fa 0x66c0cb83a508a9) (w 0x13c4064877a9397 0x273644b89168ef7 0x23144e9c5470e59 0x1c7c39588e6918b))) (q (q (w 0x246c42448c5918a 0x231439785170e56 0x2d406085f6918b 0x251e4a3811691cf) (w 0x1cac2a388ed0e3d 0x277621283f491db 0x1ca40d684971341 0x268623284eb08ce)) (q (w 0x23764d6833511b9 0x114a4efc5e30895 0x1c8a4f0c5e70cca 0xafa4f1c4651396) (w 0x65c4f2c5091366 0x442fb49e78332 0x1ca24f4c00b001e 0x272c19a89eb821a)))) (q (q (q (w 0x130442689ad0a1a 0x1a0c33d86790bd6 0x15c34e49ed8a12 0x142434185c11286) (w 0x6644f649ef88da 0x27bc38c89a10336 0x105439688c50e3a 0x27b620687270e46)) (q (w 0x27be15f80dd0e4d 0x23760cc819711ba 0x1c8c4d0846d0e31 0x23742f186790a12) (w 0x231438e89ed0d7a 0x13ac232882091bb 0x20824d0c8dd0e5a 0x27c646e872d09d6))) (q (q (w 0x27ba4f9c0dd057d 0x79c2dd85e30816 0x6640cb872300b2 0x1af4462871d032a) (w 0x268446e872d13da 0x237439689f11312 0x10544f986bc91bb 0x231438e8199032e)) (q (w 0x1ca24c4c40b0e4e 0x1994410847113c6 0x1c9c27289890bce 0x66426045e78816) (w 0xc643ef49898336 0x1cbc2f389d29343 0x25ec4c949e391ba 0x25ee4f1871f0e56))))))) (q (q (q (q (q (q (w 0x1b72473c8e7131d 0x30c05f87251196 0x237646e872f012e 0x263e277830d0f19) (w 0x239a4f6c189022d 0x17da473c4ef00ba 0x17da045c0230116 0x13bc36484c711fa)) (q (w 0x11ec0fa81fd007a 0x1c7c395898f0f22 0x1bea364c1ad13c6 0x1c744f380d70116) (w 0x8c2fb8089118a 0x1c8a045c5e70e5a 0x944364808b08ce 0x239c0ee86bd049e))) (q (q (w 0x11ec0fe81f5007a 0x1cac0d6898f0f22 0x1c7c2f3872d118a 0x22e4bd872913c6) (w 0x17044a180530d39 0x1ca423485090d06 0x1c642f3872d12f6 0x237408e45f78116)) (q (w 0x20744a18049019a 0x1424341867b0b82 0x11a4462871d13ce 0x25ec394808b0e32) (w 0x1af2045c5e70e5a 0x233a045c08b0bee 0x264c46f888b0fbe 0x17de1ab86608bcf)))) (q (q (q (w 0xa7234ec0f713b1 0x6540cc86c98a4e 0x20fc4c4808b0e36 0x11740e983b08df7) (w 0x10fc27d84a30f32 0x119c23687290e32 0x1c6623283fd0e46 0x231637d867b0a12)) (q (w 0x1c8c4e584750e51 0x1cb427186fb0cc6 0x27ca271c725118a 0x2182331c199032e) (w 0x1c94331871d09f2 0x231439686fb0bca 0x1af2271c4e308ca 0x231439684e30826))) (q (q (w 0x272c4f544138e4a 0x19e44c4884d0a1a 0x1c8c38c85090cf6 0x105439689ad066a) (w 0x20fc364898889c7 0x6540cc84e30bca 0x23b2271c08b0e36 0x6540cc829d05de)) (q (w 0x138c38e808b0e36 0x151c439871e8cc7 0x177c31a89230dba 0x22c38d872b0cc6) (w 0x198e20984e30e3a 0x1c74364c4f910ed 0x11e4331872d09c6 0x2082271c6630e5a))))) (q (q (q (q (w 0x13e4285466388fa 0x18d429283f489f3 0x22642ed85df0ce6 0x104c27186bd0152) (w 0x22c38d819b0332 0x14344c8872e8827 0x66c0cc86730826 0x177e177882889c7)) (q (w 0x66427185db053a 0x1c6c209872f032a 0x210c1fa41998116 0x66427b87268827) (w 0x1cac4f444e388f2 0x66420687268c6b 0xb6016839c8dbb 0x14664c885190c69))) (q (q (w 0x1cba31ac25d10a9 0x138c4e945198a32 0x128c1d944e38a32 0x1c7419a88188767) (w 0x6540cb88d50a7e 0x1c9c27e808b0e36 0x119422945198332 0x127425184430e52)) (q (w 0x65c1be84cd0456 0x25ac24c82770336 0x66439384fd0e56 0x1c720cdc4e30e3e) (w 0x66c19a83571032 0x213428c84c509aa 0x1c9405488990bb6 0x1c9c0ca81970812)))) (q (q (q (w 0x1af4271871f0332 0x22e045871b0dba 0x176207fc0ff0d8d 0xe242eb41958712) (w 0x6661c483d2832f 0x182a0cdc3890879 0x30c3b243898712 0x10f6277885a87a7)) (q (w 0x1e3209dc31b0275 0x13fc4b444e389de 0x175e27f89a28a33 0x253a2ecc28d0c71) (w 0x23e44cb460b834e 0x1aa635485088c73 0x24ea2a5c08b0a95 0x30434246bd89fe))) (q (q (w 0xb4416982ba8d8f 0x8f444484528dbb 0xe9422846fb847e 0x1c6e06e81128e33) (w 0x1b643bb892d0e2d 0xea442c471d8ec2 0x22c201840101a6 0x1c7e325843881a7)) (q (w 0xe9420247238b9e 0x13f41f584068e4b 0x1ca621483f28e4f 0x156c2a5872b879a) (w 0xa1415f472d8116 0x15d4058472f81c6 0xefa3b2c08b0a9a 0x85c0d2478d8742)))))) (q (q (q (q (q (w 0x215630b84029033 0x3c00580110ce9 0x3ac3b248598d66 0x101a42dc0dd01c6) (w 0xd7429f486189fa 0x95411888c290ef 0x5e40bb815102a6 0x5de30983ac82a3)) (q (w 0x452118c27f0a71 0x14e606c8255830a 0x1fb2092c08b0249 0x22c2a647ed8116) (w 0x1e04580068a9b 0x156a2a7c08b0a9d 0x22c2a8455b8116 0x155e04585568aa3))) (q (q (w 0x17322e5c08b0b95 0x22c2e345cd8116 0x15c604585708b8f 0x160a2b9c08b0ae5) (w 0x22c12f45838116 0x9ae045826a84bf 0x36a104c08b0411 0x22c2f040db8116)) (q (w 0x2226045891c8bc3 0x24da41cc08b1071 0x73c0fd408b8116 0x22663d1847b00ba) (w 0x230e05980bd0f45 0x5ca462c5b70389 0x20e41e6406f80de 0x23562a68564919f)))) (q (q (q (w 0x23760d185570b59 0xe02473c55b0799 0x1fe435d48ed861e 0xcd41ab835d0d86) (w 0x8d4119815891fb 0xa7c00e88dc846b 0x20e40cc491d853a 0x15fa49bc3a5074e)) (q (w 0x83c196457f8a9e 0x2043b2420f8416 0x1ba40e48870865b 0xbf44db4871858a) (w 0x2741ca88e69277 0xe8446583f30156 0x140c2f94943874e 0x9f406e82bc8be7))) (q (q (w 0x11662468458929f 0x1d124b4c55f0cf5 0xb4221497b84f2 0x2626247848b0882) (w 0x25ea4bcc4fb12f1 0x277c3fc498f88da 0x265e237845c9327 0x183e311860f0759)) (q (w 0x14ca4d1c1970c45 0x14ce245849109d6 0xaea4d6c4251195 0x11a413e81bf13be) (w 0x272e0df8864936f 0x1fea4e9c39d0889 0x1c4c3b9850911e2 0x1ec41d2835d06ae))))) (q (q (q (q (w 0x23c4206893c91e3 0x23c64bc87cd07a2 0x23c44bdc46912f5 0x25e43e684150faa) (w 0x276623c87d491e3 0x226a4f1c183022d 0x25c4e0489b837e 0x7c442c82a70306)) (q (w 0x272444d875d0e8a 0x25e43e68377066a 0xd5c3b980d708ca 0x23c441d835d0e26) (w 0x7c623289df07a2 0x60c08a804906b1 0x1d743a281b710b2 0x16344e4889b0582))) (q (q (w 0x35c28486830bd6 0xd741ab87130ee6 0xf44478883b066a 0x25ec0f889790f9a) (w 0x26220f8c9790f9a 0xd662708479081e 0xf020f8c1f10faa 0x60c08a43778c3a)) (q (w 0x3e4389883b11e3 0x3341d2893d0202 0x1dcc1c982c5077a 0x6740db81bf0892) (w 0x170430e81eb03d2 0x142434186810b1a 0x15c247848b07a2 0x1d140f8825d0f62)))) (q (q (q (w 0x1f544bd83d110b2 0x2a4089483b86b2 0x1234248853c92f7 0x7c60f8883b0986) (w 0x133241dc81d07e5 0x6fc0f449e7891a 0xb1c02282c893d3 0x7c613c81f0808b)) (q (w 0x8443ec88db0a65 0x14ce1d283b88423 0x118229ec4fb0a79 0x5da230c1b7073e) (w 0xac1ce41778ab6 0x14244c787b08057 0x1f54238898c93d7 0x1f34247848d13d6))) (q (q (w 0x11841df447183e2 0x1ec44c7805703d2 0x9e442c874508de 0x123412e84590faa) (w 0x17040f887cd07a2 0x11c4340861d0d06 0xf4605e811c83e3 0x122c24884e90a61)) (q (w 0x19e43f289ae88b3 0x124427e853a88c3 0x130c4c44471891a 0x1f6422c848d10ae) (w 0x7c60f887870a8e 0x7c43ea84e11311 0x7c60f887d5081e 0x116613f82810fd9))))))))) (q (q (q (q (q (q (q (q (w 0x1012247c8d500b5 0x7c2274c3ab01d6 0xda429f485988f6 0xcd426648d589fe) (w 0x24fc15d4989891a 0x26362f5884d127f 0x6fc28486830cf2 0x26244bc87cd0ee6)) (q (w 0x262427f853a9313 0x1f141d2848d0922 0x1ec44bc87cd08e2 0x7c423288590e8a) (w 0x7aa0f8c1f113b2 0x1fb40f2474580b2 0x262623887c490b3 0x7c4245848d0971))) (q (q (w 0x27663f28724931f 0x1faa4f5c19d0545 0x124429849ef8152 0x13fc45149f18916) (w 0x1f12248c48d0922 0x15423883bf074a 0x1f344de87b10d66 0x123425c846512f2)) (q (w 0xd643ea81f10916 0x9fc14e44718daa 0x1ace3f684548917 0xfa414880fb0129) (w 0x171c0de8550812b 0x1f1601889ae8dab 0x156a3e6c0970e09 0xb5c09348a38072)))) (q (q (q (w 0x1f662a387d892f3 0x1f543ec84eb13e1 0x10124dec78706b2 0x10d440e87e51286) (w 0x142442a867b0cf2 0xd643ea879d0902 0x10443d887bb0862 0x20c438980e90422)) (q (w 0xc6c37a84910ee6 0x26f423881f10702 0x215c26189f083e3 0x1f543c387d9091a) (w 0x1fe4389421186b2 0x17ac4f3833506ba 0x12443b985090d06 0x1f540f8875d0422))) (q (q (w 0x263a0f8c98906b2 0x114a0f8c1f108ca 0x15c1df42118976 0xf4602f83d086b3) (w 0xa740f2827b12c5 0x160a238c5610b82 0xe40f444818476 0xcb2246c3ad0062)) (q (w 0x1f9442a8401006e 0x124607f85090cf2 0x1bd60c280d91381 0xfca389c3dd0809) (w 0x106c1f9475d8a96 0x1dce30483cd0732 0x5ec020825103b5 0x1b6a3c3c6e706d2))))) (q (q (q (q (w 0x19ca3cec6e30dce 0x1ec624482070b8a 0x1cae30483990e55 0x10ca3ddc41d0ce5) (w 0x10ca3eac5d10c8e 0x192424687d98792 0x121c3d849638c26 0x207e18e881e8f63)) (q (w 0x262637189190dc9 0x263e3b186bd0e05 0x13ac4c7831d100d 0x7ac11d81c6931f) (w 0x1a9c37149bd83ce 0x3f4005865493cf 0x1d8c381878701f6 0x263a3c3c1f10832))) (q (q (w 0xe40f349f1886e 0x694100828693e7 0x7a40ff81c693eb 0x27de4de8819034a) (w 0x10e24fcc31d0701 0x105a4fdc3c50786 0x145433949fd8a0e 0xff41f789fc93ff)) (q (w 0xf32500c10b13fb 0x16b44fb4a03885a 0x28162a785570b62 0x6fc4f4881903cd) (w 0x281e2ab81770b5a 0x1dda28cc1f10a31 0x20640f44a09901a 0xed42a54a0b83ce)))) (q (q (q (w 0xed44374a0d8032 0x101408983dd0032 0xfdc1ea84031356 0x153c38f4a0f87ea) (w 0x206c37f4a1187ba 0x285624b88b49427 0x1d2c37f86bd0ec1 0x10ca50cc547142f)) (q (w 0x155c1434a1b8796 0x259418f8928943b 0x145c3ff853092cb 0x105a50fc76109ce) (w 0x288608583fd07de 0xf8c2d884511379 0x7ac11d85830ae6 0x1af4384457383ce))) (q (q (w 0x1f8c48b4a238ed2 0x28960f8878b0ec6 0x27da513c1f1122d 0x172431185a50b66) (w 0x28ae4ae86d89453 0x28b633982b71415 0x6642d285b913ed 0x288c38e4a2f8336)) (q (w 0xdc2a580e301c2 0x28a2511c3d501fe 0x2145178673083a 0x10745164a29940a) (w 0xf34516c1990b5a 0x28a4071855b0aae 0x288c1d083b5074a 0x288e01b83d501fe)))))) (q (q (q (q (q (w 0xe5c514c95d0f69 0x1a0c2e088551446 0x142433c87e50802 0x2fc14489cc9447) (w 0x1d344c4876309de 0x3342a389cd83e2 0x152c01081e69463 0x28ce50683a5037e)) (q (w 0x28d61cb83a111cd 0x38c51a85470ef9 0x288c46584291462 0xfd41fb83d501fe) (w 0x100401b867b103a 0x215428486790fca 0x28b2511ca0113fa 0xe5c51a855b0aae))) (q (q (w 0xdc0718a33141a 0x24645044a2d87aa 0x28c42b1874a9463 0x1c744c78a168ac7) (w 0x16942a6898f81c2 0x7a40f380211032 0x2832518c03701fe 0x158c0db8a31131e)) (q (w 0xdc1ea80cd01fe 0x20c438b456386de 0x9743a9898f93f2 0x28342a5802103d6) (w 0x158c4ca80e3145a 0xf5434185c101fe 0x19e43f28401006e 0x26c22b1c8550a12)))) (q (q (q (w 0x262405f813b0636 0x1b824cac1f106de 0x7c44ca874b06a6 0xe044d0837e86a7) (w 0x26863a9899583e2 0x152c01081eb04ba 0x3fc1a980e3145a 0xf5434185c1019a)) (q (w 0x19e43f28401006e 0x28b650088550a12 0x28b450680e306a5 0x27f451185631196) (w 0xf540668a0101fe 0x19ec40e83f507ee 0x19e43f28401006e 0x1f5a2b1c8550a12))) (q (q (w 0x20f2511c95d0a8e 0x27e4154837b0a36 0x232c3eb831d105e 0x288c3c282e90de6) (w 0x1d6c33984ef04f6 0x158c24484870da6 0x19e433d881d1402 0x160a28dc1f10a12)) (q (w 0x19ca2b1c3a90376 0xd5c16449f985aa 0x243e0f8890e945b 0x4a518c1d708bd) (w 0x10bc4734a3781ee 0x256a51cc0ab0856 0x740f5495b802e 0x28e440f4a3b802e))))) (q (q (q (q (w 0x13ac3be88070742 0xf043be4a3d8f0a 0x1e2c2188491002e 0x2041f880ff147a) (w 0x100401b86810c3a 0x215428486790fca 0x28fe144884e947b 0x28fc3bb4a4193ce)) (q (w 0x6dc5208a438a8e 0x124400b801d03ce 0x1a0c2e08855019a 0x1fc02d4a418a12) (w 0xce40e3825f03d2 0xe841d48173067e 0x16c43d88a3907c2 0x153c2ab80070ace))) (q (q (w 0x50c0a2813f0afe 0x20407f8a410156 0x1a0c2b7859d0b82 0x19e43f28401006e) (w 0x19ca0a2c8550a12 0x1aaa0e3c489090e 0x5c51d82690782 0x1a0c2e083f10922)) (q (w 0xce628486810c3a 0x19cc51c83a90331 0xcdc15a8515038e 0x10ac0a3814306ea) (w 0x2ac2ab855b0862 0x1ada0a3c0370102 0x51c13482b592ba 0x28f40a283390862)))) (q (q (q (w 0x215428d8a0101fe 0x1f9420086830bfa 0xf320a2c5090cf2 0x9842e34567872a) (w 0x67c10c82a29483 0x86e10d81ea948b 0x2812523c9370ce5 0x18d451d4a49803e)) (q (w 0xfcc51c84910dc2 0x1d4c1d083a51492 0x33407f811d0092 0x19ec40e86830b82) (w 0x19e43f28401006e 0x25c3ad86c10a12 0x26f231ac8550102 0x29361da8a4b874a))) (q (q (w 0xc2a527c07f091d 0x292c3da4a518856 0x292e36c811d0092 0x171c2b185b31379) (w 0xe4c50a456383ce 0x1e6621f8798942b 0x1f44529c46f0946 0x28d42148a1514ab)) (q (w 0xf540ce854b074a 0x29342a54a15873e 0x3fc2a785b1142a 0xfdc1ea86830b82) (w 0xdc33d881d07ea 0x142433c87e50802 0x13fc23f4a1590aa 0x14b441487770e2e))))))) (q (q (q (q (q (q (w 0xa04070829f05de 0x17b45284a57819a 0x8ec1b885710ac6 0x7ac13f852d148a) (w 0x6415082a303ce 0xf5407f8a150342 0x1f942008a57006e 0x20741fa83f70cf2)) (q (w 0x1a0c2e085610cf6 0x1e122f6c8550a12 0x13fc13d8a2d1446 0x19e42f68771038e) (w 0x17b62848855019a 0x172430283a10731 0xf5421986430c8e 0xe841d289a28c0b))) (q (q (w 0x18041d4819a9347 0x19cc4d1839910de 0x28561ea86050a52 0xe844d185d313fd) (w 0x28042f6851a93ff 0x123c0c383748bdb 0x97c2e381e9067e 0xcfe07f85570aa2)) (q (w 0x19cc286899114a9 0x151c1cf83a5126e 0x3fc3f6833e945b 0xa645168a28867f) (w 0x151c07f85090cf2 0x257448187d0945b 0x9fc12f81e5036e 0x10743134a458a8e)))) (q (q (q (w 0x291414e867305e2 0x170433c83a5126e 0xe7c28486830ac2 0x27c05785571072) (w 0x13fc2384a458a8e 0xdd419a895d0eee 0x97c0f5848f030e 0x17042fe827f052e)) (q (w 0x29462a380ff0aae 0x1fb40bb83c312c5 0xdc417d82f103ca 0x2b45228a51053a) (w 0x15842e0809f015e 0x3fc41c85090d06 0x15fc0668a2d0a8e 0x3fc01b809f015e))) (q (q (w 0x258c1e38a1a92c7 0x20e432480ad0a8e 0x15224b1c0ff006e 0x1a5449b86730a4a) (w 0xea40ca4a1b8532 0x10b4292872b0ce6 0x291627f82ce945b 0x1522317c1f10c5d)) (q (w 0xa6450d8a2d945a 0x142433d881d0cf2 0x1a54057809f0aae 0x188a528c0ff1072) (w 0x152452ac42d0852 0x1a542a883a114af 0x296604f80af1072 0x13fc23883570ef9))))) (q (q (q (q (w 0x29061328a4088e3 0x11c40db89030edd 0x26f42478a4103ca 0x1524216872b0752) (w 0x19ec40e827f052e 0x20e434a8551073e 0x27c057854f0b62 0x1a0c2e08a5114b2)) (q (w 0x296451680ff0a12 0x142433d881d0cf2 0x1a54057809f0aae 0x1e12238c0ff1072) (w 0x7c43b886f310e6 0x2b44b184710e57 0x2402238c037019a 0x151c3bb87d109fe))) (q (q (w 0x10fc43386f09203 0x139c24b88490892 0x6dc480839303e2 0x97c2e381e90472) (w 0x188c339850d0a26 0xe941da8937072a 0x170433c80ad0742 0x6741cf85090d06)) (q (w 0x15445148299033e 0xdc057809f0aae 0x207423883f301fe 0x21262a385090cf6) (w 0xa5c12f85c3067d 0xcfe07f855704fe 0xdc417d82f110b1 0xf640bb833f053a)))) (q (q (q (w 0x29342a583c307ae 0x15842e085fd1092 0x153c2d8857f0d06 0x3fc04f80af006e) (w 0x19ec40e847107e6 0x25743eb433f8a12 0x1f942008547067e 0xcfe28488550cf2)) (q (w 0x188c339850f0a91 0xa641d08937072a 0x12408e86ca8b87 0x1fb4229823f03d2) (w 0x14bc28884bb0b8e 0x1a0c2e080cd0a92 0x1cac2a8884d0d1e 0x152c1e1817707ae))) (q (q (w 0xdc33d881d07e6 0x1f9420080ff10aa 0x170c11fc5090cf2 0x154404b819f0536) (w 0x20e434a80af013e 0x11c41f980ff006e 0x215433c87e50802 0x1cac284867b103a)) (q (w 0x1fb2424c0ad067e 0x5dc395823f05ee 0x20741f9854b0786 0x3fc42a80370cf6) (w 0x142433c87e50802 0xc1411148598a92 0xf641eb81e510b2 0x153c2d88a4d0a96)))))) (q (q (q (q (q (w 0x100401b86830b82 0x3fc42a86790fca 0x142433d881d07e6 0x290424742238a92) (w 0x8fc42c82f703ce 0x16c4526872b0aa2 0x20741f980ff0a9e 0x100442a80370cf6)) (q (w 0x1a0c2e086790fca 0x8fe11185490a12 0x4a41a2819300dd 0x8fc10081ff04ca) (w 0x17c42bf859d0446 0x15442d0858f0ada 0x29342a583c50786 0x1a0c2e0854f0b62))) (q (q (w 0x19e43f28401006e 0x19ec40e83f310aa 0x25c42480ff0a12 0x2bc01b88390d2a) (w 0x100423880ff013e 0x142442a86790fca 0x79a037c0ad067e 0x171c520823b091e)) (q (w 0x122a111c0ff0aa2 0x2804037423f85ee 0x51450f406f8bda 0xdd40b1814c828b) (w 0x69440c8301043e 0xbcc3f641638302 0x1fc0b483750602 0x3fc0f581e5091e)))) (q (q (q (w 0x48c0a641698302 0x5dc0b4837104be 0x29342a583c307b2 0x16c42d687b102c6) (w 0x153c2ab80070302 0xfcc00f832d0afe 0x1bc50080ff028a 0x17b4040854706de)) (q (w 0x15bc2cb85c10bfa 0xdc33d881d0d06 0x142433c87e50802 0xf840b9412390aa) (w 0x4fe0a1813f1472 0x6dc3b4862f0589 0xf0c0bb84a108a6 0x12ec28789430a96))) (q (q (w 0x1a5433785490a5e 0x50e1f980ff0ab6 0x58e1d283b51491 0x8841a2813f0285) (w 0x85410081ff043a 0x17c42d687b1034a 0x15fc2a88557000e 0x33407f801d065a)) (q (w 0x2074341859d0102 0xdc426867b0d1e 0x142433c87e50802 0x1a5452b413f90aa) (w 0xe944de85b90b66 0x28f43a641698742 0x5a41a986ca82e7 0x3fc248872b002e))))) (q (q (q (q (w 0xdc34185c1019a 0x142433c87e50802 0x5a60b9813f10aa 0x16c452582b10c69) (w 0x5a405584310a9e 0x33404b80ff02e6 0xdc34185c10102 0x142433c87e50802)) (q (w 0x15220b4c13f10aa 0x7c132c55b0d2a 0x19ec40e816907e6 0x1f9420080ff006e) (w 0x215404085090cf2 0xc2417c85c68563 0x5fc03f8161029a 0x7ac0f2848f0376))) (q (q (w 0x14ba0b0c0ff0aa2 0x50a0bfc51105f2 0x15442e382150612 0x88a0a1c17f01fe) (w 0x5840bf814303fe 0xf5c1ec81770562 0x1c2a587b10786 0x7c0b1832d0afe)) (q (w 0x3fc09f816907e6 0x165c2e08081019a 0x1a3c40e86830ade 0x100401b884d0cf6) (w 0x215428486790fca 0x48c03785ed1402 0x48e1e187d880df 0x79209fca4f03d1)))) (q (q (q (w 0x50e07f87ed0446 0x1eea09fc0ff027d 0xfdc1ea8a35032a 0xe9413e81c707ea) (w 0x21940f083c082c3 0x1074313833702d3 0xfc413e89370ce6 0x7940dc85c68563)) (q (w 0xdc417d82f105e7 0x91a17cc27d053a 0x97c19d81b90486 0xe5451a85130116) (w 0xac449b83f30ce6 0xe841d2849f02c2 0x187433d881d0bd6 0x155c33c81c70d02))) (q (q (w 0x1424341855b0cde 0x152a121c19f04fa 0xac61fa83f707aa 0x1d7219fc1bf0bc1) (w 0x5dc1a2c3c30246 0x67c12182b1067e 0x17ac2a3893b05f2 0x207434185610b82)) (q (w 0x19e413e81c70cf6 0x156c32485510a12 0xbe616a86268487 0xa7452383e1883a) (w 0x280407f8a551436 0x9f40e386830ac2 0x11c61d085090cf2 0x6e410c82d50b8d)))))))) (q (q (q (q (q (q (q (w 0x79c0f5829d0ce6 0xfcc1da85c3032a 0x17041d2816108e2 0x19ec40e86830ac2) (w 0x142433c827d038e 0x156c34a85570aa2 0x11c650080ff0486 0x19e413e81c71459)) (q (w 0x90c2ad86950aae 0x142433d881d08e2 0x992245ca0101fe 0x914045449f81fe) (w 0x14bc25d851108a6 0x5dc0df89cb093e 0xfcc2a583c307ae 0x17ac0cf829b0916))) (q (q (w 0x9f40e3884d0d1e 0x11c415882430cf2 0x1424341867b103a 0x280407f80e301d6) (w 0x19cc0a181948917 0x99429382f7060a 0x3fc2ab827d038e 0x90c238848b053a)) (q (w 0x3ac0718a0101fe 0x9f434185610b82 0x2092121c5090cf2 0xbca132c0af0342) (w 0xa7417d82f104be 0x78443242f184fa 0x189c16c816885e7 0x7a20b4c3f1083a)))) (q (q (q (w 0x22c0dc8865047a 0xed41ca83cd0a26 0x9f40cf816907e6 0xed40f541698742) (w 0xf8418583f30432 0x9f40b4829d05aa 0x159c1f94169815a 0x19cc0b48a550a1e)) (q (w 0x17bc13e81c7126e 0x19241a241698742 0x99412142198ab6 0x90e28486830ac2) (w 0xfcc1da807d0569 0x80c10f80711472 0x3a40d2881903fe 0x19ec40e86830ade))) (q (q (w 0x16b42a8856d0a12 0x3ac07185570742 0xfcc0e38a3880e3 0x7ac0f283b5056e) (w 0x53416e867280fb 0xe540f38063056e 0xdcc0a283f3076a 0x3a41b7837104d2)) (q (w 0x15442c7856b0b2e 0x1f41d28557032a 0x146c24883a100e2 0x20743f284010486) (w 0x3ac34185c10cf6 0x2154284867901c6 0x152450080ff00de 0x38c075855b0d2a))))) (q (q (q (q (w 0x280407f806f10aa 0x18c131854880c7 0x1a0c2e0807100fa 0x146c248867b103a) (w 0x3ac2ad86950486 0x21540718a0101fe 0x19e43f284010742 0x250a031c06f0a12)) (q (w 0xadc0e386730a1e 0x10c41f983b51416 0x1a0c2e0819500c6 0x146c248867b103a) (w 0x38c2ab85ad0486 0x21540758a0101fe 0x19e43f28401074a 0x1522031c06f0a12))) (q (q (w 0xf0c2a583f3028e 0x6940f281bf02ee 0x155c2d6855b0d2a 0x532038c0eb01c6) (w 0x281c095848f031a 0xfcc2a583c3078a 0x17f40748679028e 0x207434185970b82)) (q (w 0x15442c785090cf6 0x152407f80eb01c6 0x156c34a821d043e 0x1c410080e301d6) (w 0x20743f284010922 0x1a0c2fe85c10cf6 0x3fc42a85090cf2 0xf24313867280fb)))) (q (q (q (w 0x6fc15b8177032a 0x1c4100807d03ca 0x207434185c10bfa 0x19e43f284010cf6) (w 0x155c2ad84910a12 0x215407580ff01c6 0x1f6134854880e3 0x1004121836f0289)) (q (w 0x215428486790fca 0x13ec43b412b80de 0x5cc4c786ff0eb2 0x19cc1f9850d0256) (w 0xadc1e181950a96 0x123c5058a07037e 0x3a4038825d00fa 0x19ec40e86830b82))) (q (q (w 0x1f9420082430a36 0x156c34a85090cf2 0x3fc07185570b5a 0x1bc42a80eb1402) (w 0x1284108407180c6 0x69410e81ff0a5e 0x6fc2478a4103ca 0xf5c0bb8a0702fe)) (q (w 0xfcc2a583c3078e 0x1a0c2e080710862 0x213433d868f103a 0x1004121851b0922) (w 0x154428486790fca 0x155c2d6855b0cde 0x3ac50080ff01c6 0x18e031806f10aa)))))) (q (q (q (q (q (w 0x1d6a038c9390d75 0xb5c0a6407d92a2 0x290414186dd0576 0x281c0df848f00f2) (w 0x152c1e183d902ee 0x1e607f855107e2 0x5c00f83770d01 0x1004121851b00c6)) (q (w 0x142433c88550fca 0x26840b9412b80de 0x2ac500812b0672 0x1a0c2e08a3b04ba) (w 0x146c031801f07e6 0x19e43f284010486 0x142433d881d10aa 0x25743c5406380de))) (q (q (w 0x27fc4fc829e80df 0x4ae4d18a350502 0x1be50f882f00dd 0x1ed20a2c9890dc1) (w 0x25740a3c6b706b2 0xe9c095414d87fe 0x10144ae87d70f6a 0x1a0c2b080ff029a)) (q (w 0x1a0430e86790fca 0xfdc1fa83d51356 0x4ae284867b103a 0x128c522804103b5) (w 0x14fc26684d9094e 0x27ac45a404189fe 0x53624b882905de 0x5ce1ca83a71469)))) (q (q (q (w 0xf3420280e71071 0x69604f839502e6 0x5ea0ffc437086a 0x10607a83690082) (w 0x1c5c0ff89050d6d 0x1ddc3eb87b50082 0x1f9407f895d0db2 0x1424340861d0cf2)) (q (w 0x4ae50080630256 0x1014101c03113e5 0x10d41e6883901ce 0xbc0f34211886e) (w 0x80e1018405006a 0x13fc10fc357102d 0x1ddc43986f88487 0xefa15ac1f10f16))) (q (q (w 0xa042ad42d5809a 0x10dc2bf840485af 0x1014071854c85bb 0xf5421986050c86) (w 0xce607180868617 0x19cc1f184570329 0x18940b083cd0372 0x155c158855b0116)) (q (w 0xbd40a08339000e 0x99442685eb0d02 0x26ac4af8679038e 0xfdc1ea827d053e) (w 0x67c33d881d07ea 0x14243418561104a 0xfd41fb89ab0616 0x9943f2867b103a))))) (q (q (q (q (w 0x19e40e386830ac2 0x586284827d12be 0x86419b82f3077d 0x194c21c862707ba) (w 0xcfc0cc8673083e 0x17ac34682f1033e 0x187433d881d0b82 0x2b433c81c70d02)) (q (w 0x27c2a885571072 0x3fc13e895f02c2 0x1424341856104ca 0xbc60df81768563) (w 0x10dc0ff8405057e 0xbce04f827d01d2 0x272c22b82450941 0x19cc49b8195037e))) (q (q (w 0xf241e2841f0ee6 0x19bc13e81c7109a 0x19cc16c8626848b 0x213443284570332) (w 0xbe433942d984fa 0x6fc0f08199053a 0xf8c10c83bf05b2 0x194c13e843907ba)) (q (w 0x20e405682450433 0x71c179809f0aae 0xb6607f87e504fa 0x101415f816905e1) (w 0x9f43f2821901d2 0x27c2a88839015a 0xb641f9841b0246 0x20742e085eb0562)))) (q (q (q (w 0x19e4340861d0cf6 0x58441c8649015a 0x1a0c2b0826500c6 0x4ac284827d12be) (w 0xf32095ca0101fe 0x156c3958a3505ba 0x58607f82810a96 0x156c32580e10871)) (q (w 0xefa0b4c3cd0b9e 0x6641cc845703c2 0x187433c884d0c12 0x78412342198d02) (w 0x6ec22b42b183c6 0xefc1cc86010336 0x17d42e682050562 0xf941f184370432))) (q (q (w 0x2854339840502d2 0xa7c0cf82f70a52 0x21340b081c70542 0x151c49186810c3a) (w 0xfdc4d583f5085a 0x19ec33c87e5103a 0x3fc28486830ac2 0x21bc1d382d482c3)) (q (w 0x180c52086aa840b 0xd41df81e90732 0x8141ee8405005e 0xac607f827f0e56) (w 0x115c1cc86070329 0xf8c0178035077e 0x28541028673080a 0xac40e3829f0a52))))))) (q (q (q (q (q (w 0x1a0430e884d02c2 0xfd421685471246 0x1f9440e83f71356 0x17042b0867b0cf2) (w 0x58607f85090d06 0x8ec39585630ae5 0x7ac25f827f060a 0x6415082a303ce)) (q (w 0x151c0b080010342 0xfd41fb89ab085a 0x1a0c2b085c101fe 0x20744918679109a) (w 0x10120b0c5090cf6 0x8442a5857f149a 0xfc4297848307ae 0x153c2d88297097a))) (q (q (w 0x27c05782990406 0x15fc389420581fe 0x80c2a8821114aa 0x10b407f809f015e) (w 0x8442a3872a8423 0x170414c820507e6 0x19e43f2868f0d06 0x142433d881d1246)) (q (w 0x107c339420582c2 0x15fc2028173126e 0x2bc3f280ff03fe 0x265a11dc1c7013e) (w 0xa5e27d843f0946 0x1da414cc4ff11a5 0x14bc286877d0563 0x1fa16ec29b05b3)))) (q (q (q (w 0x16c202824102ba 0x88c4de83ad03ca 0xbdc18285cb0286 0x155c21c82dd053a) (w 0x153c2d8854d0aca 0xf141eb83d901fe 0x151c11d83990786 0x20e430486130ca6)) (q (w 0x15bc2b085c101fe 0x19ec3f2868f0d06 0x8140e3809f015e 0x5841f885090cf2) (w 0x14fc1a3878680b7 0x130c26284cb08de 0x10ec2498449088a 0x10d420f86730a5e))) (q (q (w 0x173c0ff871e8287 0x1dba111c0af10de 0xd1c14c853f09f6 0x66c339850d0efa) (w 0xefc22b83990c02 0x10dc202802f006a 0x3fc11183dd07c6 0x1f940e380af109a)) (q (w 0xe541eb82d88447 0x187434781430446 0x6741c9867b0d02 0x1f94101829b0a8e) (w 0xfc402d86830b82 0x5842848679040a 0x16e50080630256 0x10dc0a1c0ed0809))))) (q (q (q (w 0x1c1e6858107ba 0x27c05780ff1072 0xe9c02683bc800f 0x8f40c9816e8447) (w 0x14442c1812904c2 0xcc0f481970ce6 0x101401880390756 0x168c2c987e501ce)) (q (w 0x10e40e380ff079a 0x3fc52a85cf0c96 0x71c341859d0b82 0x10b420d85090cf2) (w 0x64403d86aa8067 0x65c2b585a100ca 0xd422b85250ce6 0xf8c21b8405005e))) (q (q (w 0x151c01983dd07ca 0x8440cf80070446 0x16c1f9841b085a 0x2bc04f8205038e) (w 0x17040318a0102c2 0x21343f286830ade 0x248c340861d0cf2 0x142433d881d0256)) (w 0x67 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,3813571724458719117348580249998586405498036230),(5,15705260165),(7,15705260167),(8,15705260179),(9,702641815212294172),(20,1098981675319574661),(21,14228693141),(22,14228693157),(25,415984427043245742130677063721),(32,100616589533337),(33,1491011),(34,74357424264358147099312296),(49,4464580491881843695657),(51,14698561690),(55,1139548153000230964),(56,7121289985949056614424),(60,8559163104883130859750492976087820341133389807951831645452854033882595332),(62,68176902094900),(67,15827531609519291531283),(69,3456759799952514301659015063176339587286056964),(73,100067639189659),(74,959367336615452819),(92,128658364006559),(104,1396149973036507155),(105,465523892308108917260761160676294680166404),(109,14647012062339038109700),(127,548888),(132,2695489),(134,16779108542),(145,1567320846287626268),(146,2150128559605231334346751075393563),(149,415985334364876313903940149289),(153,103366241099924),(157,869294244422172825),(159,221518342828344384030679587643669336751715340615991300),(161,6937272405407433320422181903155206),(162,5756059726129482072092),(163,12102199087636264042537),(166,1387247786604797972),(168,8633792385158820839572),(177,27038940047802421913341589439154512993368414502918),(180,17614197995917986310645171559776436228),(185,2150158273491421285300415744196626),(187,252563344724350999821138575364),(191,14020088505352482938909),(202,27112816739),(203,26643054691),(204,27381252195),(205,26106183779),(209,1315075283132653572),(210,3813571723627890767800320986483685151341797397),(226,10847144907794660253702),(227,27716837426),(248,235),(255,465523892145832307759323987083322233970709),(257,103374078517964623246032903),(260,32038895686789422668677150),(262,14631362733),(263,864795044384989340),(268,555403464915595514386311312818923836317700),(269,89464532510089730620424200),(271,139104731275447),(273,99135754523020228232028167),(274,1053948428496052372),(276,846774048335831188),(280,11363577188362718978073),(282,130303739011220),(287,1387177408666705956),(289,16980123831),(290,20742045468780037419503256611548129709687112614113837970530308),(291,130870278536229392593764366),(298,10330469432297236119560),(299,1108016912255041711),(303,14905446628855839596585),(306,11363577185613537157125),(309,32038895664264827462058000),(323,14905230450026009223186),(329,92363875885065),(331,1892518),(332,16778797239),(339,103366241058964),(344,137451906072630),(346,1134975280113696796),(354,104465886920854),(358,1107989974220185750),(362,12101532526851584761863),(363,15089733919010300411908),(372,9002880402216092672153),(373,16510312603),(374,75564874335441879278280861),(377,2096685879127920870291946195288394033235095733663241912324),(391,1053948428361777309),(406,163423802254450953630540414980),(408,9298023803795214139540),(412,129660504134863273490284563),(419,106115690315806),(421,10330559504839942021139),(423,1053948428495978655),(425,7121132345661870997532),(432,1053969318680010888),(438,9335160492370966266014),(449,80273342496835),(450,1107986124788383891),(452,26374619235),(453,108311694327940),(454,109411205955716),(455,116008275722372),(456,124804368744580),(460,1459208065542299652),(462,14228693124),(470,12027736546106405347334),(472,14362927238),(473,16040648838),(477,16510337203),(486,15053020595190753755202),(487,120406322233476),(488,761194658957279365),(489,815235655193903188),(493,15938473319027511427084),(502,137453651599507),(508,27808430103891370167140360),(521,169880721203220),(529,7084351412871190749207),(530,22885113960),(542,100617462063261),(546,129757942939812),(549,27649843304),(556,2150190453584401461496005454520324),(560,1697904892972556313),(570,16712106215),(575,135252212441238),(576,2150158270771006118241827769647143),(582,6612798422729536300421297610293289),(583,178283313818643190094904737796),(586,200118431744044),(589,1139538264241578148),(608,229256362475570),(611,124806717800596),(614,1949886),(619,1728702),(625,103366643851433),(628,1540287703248461831),(634,12654934865557425012774),(635,16712007895),(636,136905574121655),(650,1819522427433730106),(652,16980041909),(656,74357940935341591244529842),(665,12101532543345400291396),(667,16980476092),(668,10330568530181138620424),(670,137454927274174),(672,8486322015906839584791),(673,1368207),(677,22972247214609227875139588),(678,1751936540138848260),(679,1769950938648330244),(680,1787965337157812228),(681,1121526065158439108),(682,15237235799160585879571),(683,1823994134176776196),(684,3318039),(685,1842008532686258180),(686,9335183033459048562853),(687,229254349103124),(688,3547445),(695,3547409),(696,1751958533056086060),(699,3219733),(700,3252501),(702,3318037),(703,163424406791147737239764647940),(705,262470492037476332793191841836),(709,3514649),(710,3547417),(712,3318043),(713,3350811),(714,2535556242401824443232662807896093),(715,3547421),(716,3383583),(717,3514655),(723,3219749),(724,3252517),(725,3285285),(727,3350821),(729,3252519),(730,3285287),(734,257506036793998641153001570312),(735,31434764849893485083672584),(736,3547433),(738,14757656497436332810258),(739,1783483730447679532),(740,14352044320389790793794),(741,1819512527466643500),(743,14499618272979467206722),(744,14794766178158820032578),(745,14942340130748496445506),(746,1098981675453816980),(747,128655142830252),(748,99517144965267),(750,2531609),(751,2072637),(753,3383607),(755,15705055413),(757,3547447),(761,1040432131183288470),(762,3350847),(763,12953510057),(764,1387207095547764756),(766,3547457),(767,3187015),(771,3318085),(773,9334921796642577686697),(775,2150187984958800258232302042628102),(776,3285319),(779,23019331688),(780,100617461989524),(781,3481929),(782,3514697),(783,3318111),(784,11363757329598631878676),(785,14610298737421724516418),(787,1837536825943212090),(788,80273342496875),(789,6752265019837868179496),(791,12819292332),(792,137455463809135),(796,126455112474729),(799,3514711),(807,80273342496840),(808,954843394345042004),(810,864771401797632064),(811,1134987379439861884),(812,963850593599782998),(813,819735405523927094),(814,1035908187637710950),(815,684627416702812184),(816,12953567401),(817,16712106153),(818,3481959),(822,810728206269186100),(824,609136019573621941037767655577),(825,227057339220018),(826,80273342496784),(827,9335115479464235212950),(830,117110136520837),(831,24093073512),(834,7084373967159050666048),(835,1134992872366907445),(836,16644784248),(837,9150409303414520447096),(838,11437373174605322534943),(839,3416445),(840,127006882062505),(841,1544768760739938326),(846,824251650810216583),(851,16980025501),(852,4464580473187864035348),(857,3991977687542609296293890848450006720660520964),(862,16980041887),(867,58035191665068833410031680),(868,16712007863),(874,17613609726801645310645872814238875652),(883,824256599485046934),(884,1053942930065424534),(890,36573843357958767911313428),(893,886458763716739078921877053478),(898,100617462030484),(899,711649014467035166),(905,1540283305202147350),(908,108202919607636519910301769),(909,10330568524683177787400),(910,9297717489193711812632),(912,4464580486932766040093),(913,32040039506528530462162974),(914,1540287703248609302),(915,120410953269398),(916,1531292598890307652),(917,58828167495708),(918,462804790350056340991316879557594156417028),(919,1396163716931960851),(923,9224218816401206665373),(924,1035926876180766772),(930,89464347903039054343864345),(936,129757875667113),(946,163423802254450952530827460612),(947,122407650373614628820762655),(953,67797524066767954539052582949081333764),(957,959366238378991749),(966,12101532534548770398216),(967,819741998432395327),(968,1053948428160475305),(969,26296534923593984560586772),(971,127006345134249),(972,130857454854342),(973,138004749852849),(974,53803323994527478711566364),(975,12953510069),(977,1116972980930379896),(979,14429986975),(994,12617964789823162097671),(998,100617462030357),(1002,307041169708493860410606764060),(1006,846776247090651269),(1007,128655814025388),(1008,11363577188362450542617),(1009,16980025517),(1010,3383639),(1011,18740379517029239962648584),(1012,25691961310803128658108438),(1013,229253879201812),(1015,10330568524683647590420),(1016,1949907),(1017,127558852591782),(1018,2810137),(1019,1396149973036736534),(1020,11437373172956055117855),(1021,1540278906014588959),(1022,11363464594523139842073),(1023,130304208502836),(1024,134702322122872),(1025,10268639304),(1026,8053653528),(1027,16980541628),(1028,92369245077544),(1029,16980082869),(1030,16980123829),(1031,188571948974100),(1032,1044959372659425413),(1033,9297978755151536250903),(1034,2941271),(1035,16980558014),(1036,1315079681783144452),(1037,100617260621974),(1038,3416405),(1039,1139514621720789020),(1040,16712106216),(1041,12953551017),(1042,1387138925356941332),(1043,9150274193224595308596),(1044,2072764),(1045,16040542380),(1046,846776247359185044),(1047,139104999710901),(1048,12953452703),(1049,3088693),(1050,104465887019158),(1051,855784545856962695),(1052,15089819494550180372486),(1053,229254349103172),(1054,1053947328648847525),(1055,3416373),(1056,1265544484197122068),(1057,2793781),(1058,855784546259771542),(1059,139100503294127),(1061,11437260579116744433689),(1062,3383655),(1063,100617260679318),(1064,2287643992258964013076),(1065,968374537145335958),(1066,544992735825420310),(1067,16980558062),(1069,215421516141055859897210675204),(1070,1139539361270243502),(1071,1121496924677243028),(1072,118211594469526),(1073,1098977826827305021),(1074,1396149973036736550),(1075,1139539361270186141),(1076,609140252437304072374379004052),(1077,2810167),(1078,154487222747158),(1079,262470492037476336092465086468),(1080,8633932011042128601238),(1081,128655813959837),(1082,1860038328989442073),(1083,137455463833759),(1084,16845750444),(1085,3210048751039303434262),(1086,128655813763229),(1087,810733700538114069),(1088,136905708339381),(1089,855786744209186966),(1090,1098981675453816996),(1091,15975348768584749072392),(1092,419243330046222858619203263263967698673670),(1093,1053948428361834670),(1094,1053946228801650845),(1095,7084401004151520624668),(1096,1126020317460029597),(1097,120410617405597),(1098,1139544861714432164),(1099,1098977826827509908),(1100,614073574335811092039934705784),(1101,93695551328666361425813529),(1102,2793753),(1103,2810165),(1104,26297272838392929216364569),(1105,15089756444154457636868),(1106,3394583733124747935764),(1107,154487558414356),(1108,963817602008948745),(1109,11437373174605322436639),(1110,6715326459403781218327),(1111,1265540635704983572),(1112,1477288984572379144),(1113,812162418105464765404259336200),(1114,139104060211364),(1115,186926976696405),(1116,1396149973036482579),(1117,7084252354570109820981),(1118,623995531359238162279860240532),(1119,99517748904069),(1120,249),(1121,9150292209824074612856),(1122,14905428604010761609222),(1123,2039991),(1124,6715317451105014849557),(1125,1531292598487195668),(1126,1531292598487195673),(1127,2150158272886700134584118252052486),(1128,9335178535359999369390),(1130,16778715295),(1131,3468402264857574031380),(1132,2751668233),(1133,869298644079460476),(1134,19948899517284195091136516),(1135,12953493677),(1136,27808429941757935089778696),(1137,33249297426088228964057110),(1138,31133234447846165530722324),(1139,262470492037476332790507159556),(1140,128655814000799),(1141,106115624198311),(1142,1053948427489362077),(1143,2040039),(1144,10330316306611169271816),(1145,106115154460838),(1146,846779544954445972),(1147,8523251546600475107475),(1148,126451958226985),(1149,841874186793285181288087486549),(1150,93698872323617310477033496),(1151,124807187701924),(1154,12101532526851450544145),(1155,1107991623487602863),(1156,1130537662727880868),(1157,108202919607636519171989542),(1158,1107986125795221654),(1159,9335183005420965167254),(1160,1040435979809628310),(1161,99517748945029),(1162,1540287703718486089),(1163,1053942930266751126),(1164,106115154485398),(1165,1139539361270259893),(1166,6247145584145743035067464222392326),(1167,1053948427489345695),(1168,27808430045344575414018068),(1169,1531292598487392285),(1170,1135011022027219100),(1171,1108016365787996358),(1172,16510337196),(1173,1396251132669911062),(1174,100617461948569),(1175,108202698242201285109932073),(1176,1108014162871943327),(1177,2048231),(1178,14631305280),(1179,245138425051357206955090681877),(1180,106115489988767),(1181,11363577191111095369757),(1182,14631485526),(1183,886458763716739087169086742566),(1184,1396146124343336982),(1186,869298644079050780),(1187,1697874653382606856),(1188,4464580457792821968904),(1189,1396220891536703526),(1190,11732683208822041722910),(1191,11437373172956055117849),(1193,1892542),(1194,703169589535524665697258078220),(1195,12101532526851584761881),(1196,10330505466592283009044),(1197,10920940888539839766533),(1198,253),(1199,1697904891965882375),(1200,11437229051169768464409),(1202,1107991623957209245),(1203,9076843046387410460847),(1204,207264116547604),(1205,135255635271852),(1206,89464348038150891455676424),(1207,9261373541367982907558),(1208,135251675676831),(1209,9076852030493900923037),(1210,19647073881740212246355976),(1211,128655813984433),(1212,10404369016175280226331),(1213,10330559516384411435016),(1214,1108003719926571031),(1215,137455463686303),(1216,7895918079571503816727),(1217,11437274089915626545177),(1218,4706088535477877643381044008779910),(1219,3468379733113528819743),(1221,9076653868811560542377),(1222,1072180899449401205105204060198),(1224,2072826),(1225,36573843357957120254713887),(1226,12953493680),(1228,9003056050848098713748),(1229,1107989973951438982),(1230,135805256892580),(1231,1099005867595309229),(1234,99517748977797),(1235,869294245160124456),(1236,227054990180374),(1237,1531276106215890964),(1238,4612231011162608869396),(1239,1540278906014588953),(1240,8633945524590393647252),(1241,3088695),(1242,10330505461644010897425),(1243,4464575970687882534953),(1244,1535760461839351828),(1245,1556655),(1246,6004321182859828938078344638955526),(1247,104465349992598),(1248,4464580457792821968916),(1249,1387141674270367764),(1250,136901480063145),(1251,139104731127967),(1252,11437260579116945760281),(1253,11437445230550093045801),(1254,58034084720763887610658844),(1255,136905574121687),(1256,93091900179186579986096153),(1257,1062977069636681860),(1258,1098977826827477140),(1259,1112523260527190164),(1260,1860043276791914518),(1261,96217938993287),(1262,544992735691186196),(1263,20871848040),(1264,11474370266987869519910),(1265,10330316306611035054088),(1266,4464580470438883541014),(1267,1139510773430009884),(1268,89464348038150891925479432),(1270,10330307299411780313096),(1271,1878047778421514265),(1272,76471236239869776815980598),(1274,1000343805319901705229530447876),(1275,402943177485957363023024755741180993519620),(1277,192420910833694),(1278,83571004596309),(1279,562167075337483281328614104393804201541682),(1280,66526292647961),(1281,1010196854899861889354893475906),(1282,402911604467305548627056548968544038076420),(1284,869294795788353590),(1285,732948758678933967724783665156),(1286,22972210321121080456060934),(1287,56831393532348856878730946588411346964),(1288,235235810914898493923309699076),(1289,6752319076777224208414),(1290,4605248178674249239922637781882630835164905476),(1291,810716106271916062),(1292,6641372837828102619166),(1294,163425616602537183589726994436),(1295,12080611380),(1296,136345281011737),(1297,8121049153),(1298,7084364958308715986998),(1299,100617462055062),(1301,10201563160),(1303,49183545467210357991900559577781944324),(1304,74357498236005667501957255),(1305,3300651863962746538902743577775959869596254214),(1306,144294679154210597108698960016868626284550),(1307,55314112320654048037470236),(1308,2150165700526935801809428260470790),(1309,10920940892388331790341),(1311,100617462005910),(1312,14610298719827592028177),(1313,76169005104756330500464694),(1321,1892550),(1322,119688268305299409180672066)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612836,get4 s2612836 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612836 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38c1f1855b0431 0x2854339840502d2 0x26ac14f842d0a52 0x1f941fa83f7104a) (w 0x99433d881d1246 0x19e40e386830ac2 0x16e284827d12be 0x4fa03dc1bf08ad)) (q (w 0x22c0dc8865047a 0x15a413e819f00ca 0xa72032c0ff0a9a 0x19cc28880650a52) (w 0x151c0c8807b0332 0xf941f184370772 0xfc42168a5507ba 0x21342b785c10bd6))) (q (q (w 0x207449186810c3a 0x20e433c81c70cf6 0x27c2a6859f0aa2 0x3fc13e895f00b6) (w 0x1424341856104ca 0x20742f5824480cb 0x1584132809f0aae 0x257c02d88390d06)) (q (w 0x142433d867904fa 0x58632984388253 0xcd429f84fb0d61 0x78c0f0808b048e) (w 0x17ac07f829d033e 0xf8c1f2827d0ac2 0x219411e81e482d3 0xa6c18285cb0372)))) (q (q (q (w 0x19cc286851102d2 0xefc03d80570332 0xf0c1ee83e30732 0xfcc179812902c2) (w 0x20e42ab860900ca 0x280407f805b013e 0x1f942e085eb00c6 0x4ac340861d109a)) (q (w 0x1584132867b103a 0x257c33c81c70d06 0xce019850904fa 0x101439283b513ed) (w 0xe642ad808500b7 0x1b14342884e80cb 0x28243a541298ec6 0xdcc094c12911e6))) (q (q (w 0x174432384330292 0x79c0db80ff03d6 0x6c14382db05a6 0x5400180210032) (w 0x16b42db860100ca 0x3fc2e985c9079a 0x165c2e087e504f6 0xfdc1ea89ab0d06)) (q (w 0x142433d881d07ea 0x642da89bc80cb 0x3b42bf85810042 0x10dc2028451010a) (w 0x3fc03283dd07c6 0x170442687e5097e 0x19ec40e83f70d06 0x16b44fa40658a12))))) (q (q (q (q (w 0xe641ee82d4810b 0x80c04286070ba6 0xf5403280050002 0x18741fa83f71356) (w 0x19ec34085c1103a 0x1f9407f85090d06 0x19601980631402 0x1d6c3eb85190ee1)) (q (w 0x19422540ed8066 0x384043406581da 0x4944aa40878242 0x7ac0dd826304be) (w 0x6400d89bd03ce 0x604043855b0042 0x1f542db864b0872 0xf542e985cf079a))) (q (q (w 0x10dc4ae871c8037 0x157200dc0ff0036 0x14dc29888b5041e 0x3b60f887ff09ce) (w 0x1a040198a010035 0x71c34185970b82 0x18c4d580650cf2 0x19ec40e83f507ee)) (q (w 0x181c2d6401b8a12 0xd41df8a0b0732 0x41ee8405005e 0x282c01a84048243) (w 0x21bc2d683a7009a 0x49600081210ba6 0x4ae3a5821f0e99 0x4ac144882f0ec5)))) (q (q (q (w 0x1dda095c4d909a6 0x4a409587610512 0x8400c81e7036e 0x10e4043855b002a) (w 0xf343ea864b01fe 0xf54092801b0b9e 0x20741fb89ab07ea 0x71c340861d0cf6)) (q (w 0x170433c87e500ca 0x18c01985090d06 0x1c7200aca0101fe 0x5421b8a1713e2) (w 0x26ac1ea81250036 0x71c30e83f507ee 0x1a042e0881d0fca 0x1424341867b0cf2))) (q (q (w 0xcc0318a0101fe 0xeac246401580ca 0x88c0738819080a 0x2740558a390406) (w 0x173c3ea85ad0c1a 0x195a00dc3f10ba6 0x225c48b80f101ee 0x1ddc2778289117e)) (q (w 0x1960f887610db2 0x10d421b812511cd 0x16b42db805a8253 0x494437805b8102) (w 0x10dc00f81290ece 0x2574032412b886a 0x58c2024149812e 0x58600f80ff0afe)))))) (q (q (q (q (q (w 0x16c0b041638a96 0x7c1ca81250ba6 0x7c07f886f01fe 0x18640ce820280b7) (w 0x81c0e38083143a 0x5a63f2809701fe 0x5220c8c09d1471 0x5600a80331402)) (q (w 0x526362892d0e05 0x6fc1428a350c1d 0x10dc455868d080a 0xa14043419381d2) (w 0x1f2a043c61d0252 0x6f40df8193052e 0x1a0c2f588ab036e 0xf544d586790fca))) (q (q (w 0x19ec40e83f507ee 0x28cc1d641938a12 0x21c3068003072e 0x1f409287d50b9e) (w 0x3a421b84050326 0x19e43f286830b82 0xf544d586810c3a 0x19ec40e83f507ee)) (q (w 0x12a442b407d8a12 0x38c45c408789f6 0x8400c81e68327 0x51a0f0c72f0ab6) (w 0x1a0430e872307ba 0x1f44ae81478fae 0xfd41fb89ab07aa 0x142433d881d01fe)))) (q (q (q (w 0x78e14b875880fb 0x5de00f817302ed 0x20c0c9834113fd 0x10d421b812910de) (w 0x7c3f280e9080a 0x7c4112837a83d7 0x6fc14b87d0840b 0x1ed2103c8ab036e)) (q (w 0x17042f581eb072a 0x19e4340861d0d06 0x8120f5c7d70a12 0xfcc00d842f128a) (w 0x1d84103878b03d6 0x10dc21a895d0fae 0x1a0c2e085eb01fe 0x19e43f2867b103a))) (q (q (w 0x25c28486810c3a 0xc4505401b80fa 0x1012103c1bd03d7 0x153c07581bd03d6) (w 0x6fc1d641eb8b4e 0x180410381e10bfe 0xf2c3b983990b5e 0x252c266420f878a)) (q (w 0x1ec22a849d097e 0x6dc14b4211837e 0x15342d28a0b0433 0x10e410783a7076a) (w 0x17042f581eb0c96 0x1f9433d881d0d06 0x1cba10fc5090cf2 0x1a0c2f5821f0432))))) (q (q (q (q (w 0x83c50842198a12 0x6fc1d587250e5e 0x17ac1ff82190fa2 0x19ec40e86830b82) (w 0x86628486790fca 0x7940ce846f088d 0x19cc14182b704be 0x1f5c3e88199087e)) (q (w 0x84410fc76109de 0x155c3258439083e 0x20407581eb0ab6 0x17ac07f8219080a) (w 0x21343f286830b82 0x257400d85090cf2 0x5403e801f0726 0x86650080630066))) (q (q (w 0x128c10f850d0a75 0x1f442ad855709f6 0x484202807b0102 0x8641e183dd07c6) (w 0x170407f8393003e 0x19e442687e50d06 0x1f428486810c3a 0x18c019801512ba)) (q (w 0x24143da42199402 0x18744ae82190d6e 0x1f7a10cc5090d02 0x7c4109421f83e2) (w 0x88e0f886768427 0x21a211dc1f1069d 0x7c4433423d83e2 0x9160f8888c8483)))) (q (q (q (w 0xc3a123c1f11115 0x7c4474426383e2 0x2e60f880b8850f 0x247a14dc1f11079) (w 0x7c442e42d383e2 0xb660f8893085ab 0x1ba216dc1f11235 0x7c41b042dd83e2)) (q (w 0x2e0f8800a85e3 0x42007c1f1001d 0x7c44b5401183e2 0xbd60f8897285e7) (w 0x25da112c1f10449 0x7c42f342f983e2 0xc3e0f888728617 0x26c219fc1f10bad))) (q (q (w 0x7c443e434583e2 0xd660f888d0869f 0x5421b0c1f10f21 0x7c4476415183e2) (w 0x7c60f8887086e3 0x2504520821704d5 0x81c24682830b52 0x5dc0b9895f0406)) (q (w 0x17042f581eb0c1a 0x7c33c87e50d06 0x86428b806e840f 0x1be0ef80330a46) (w 0x2c2135c94d0ce5 0x64a1b9c72f12b6 0x156c0dc808304d6 0x9ae2fa801f03c2))))))) (q (q (q (q (q (q (w 0x2c424a817f0b89 0x66c2be866b0ce6 0x16b42d785ab042e 0xd450581e90b4a) (w 0x141d3804d080a 0x19ca026c7e50406 0x1804303819b010a 0x1400f804d0732)) (q (w 0x16a026c7e50406 0x4840268489083e 0x5401980631402 0x1a3c34185c103be) (w 0x187433c87e50cf6 0x1361f885090d02 0x101433983b5145d 0x28040b080810106))) (q (q (w 0x1a0c2e081df0066 0x7c28486790fca 0x18040cd8672810b 0x21439683990106) (w 0xcc031805b083e 0x77c00a8a0101fe 0x19ec40e86830b82 0x1a0430e86790fca)) (q (w 0x16e026801f0a12 0x21607f80810afd 0x5863ad81690ee1 0x13402d80850e25) (w 0x7c0b087e500c6 0x142433c86830b82 0x1360ef8a010066 0xd4017c02f1415)))) (q (q (q (w 0x20642468035880a 0xeb4202405b8406 0x169c308805b010a 0xe5421c864b0c9a) (w 0x280402683c3078a 0x17040ef803300c6 0x142433c87e50d06 0x91c153404d803e)) (q (w 0x15c411c877d0ea6 0x85c2be80b102fe 0x282c0f485a50b5a 0x67420280310072) (w 0x25c002820301ce 0x123c520807e82d3 0xcb4502855102fe 0x3fc040815d02d6))) (q (q (w 0x19cc28682b080ff 0x20c30683890efa 0x1fc2028177075a 0xe541eb83d902d2) (w 0x13421b84350256 0x3fc1f8801f02c2 0x15bc2e0801500c6 0x1f9433d868f0d06)) (q (w 0x1424340861d0cf2 0x1360ef8a010066 0x17242d583dd0069 0x2c40b085750af6) (w 0x1f9407f80050002 0x10141ee87228003 0xd63f280ff010a 0x173c2ac83dd0285))))) (q (q (q (q (w 0x744de85b10b6e 0x3fc01a8003002e 0x8f2001c0010fca 0x1f2c27780f50a06) (w 0x1b4c3ad87710e22 0x1a12001c0970006 0x1b9414489cd134a 0x19ca01ac7630d8a)) (q (w 0x3fc3b280830a4a 0x5c00e89bc80ff 0x29542d9819700fe 0x400184370e56) (w 0xfcc218841b085a 0x19e42e0881d009a 0x5428486830cf6 0x18c50080ff0066))) (q (q (w 0xe9c107400183be 0x18c0758125080a 0x77c50080ff0066 0x207434185c10bd6) (w 0x187433c87e50cf6 0x1a5a001c5090d02 0x760248057023a 0x280406682b71416)) (q (w 0x142434185c10066 0x88410d404d83be 0x6e42e583090a5e 0x1342028a0d1416) (w 0x169420f86730506 0x155c2a58199079a 0x18c001855b0a9a 0x19e43f2867b0d1e)))) (q (q (q (w 0xcc28486830b82 0x1360ef8a0101fe 0x152c066801d0f19 0x1341ee8121080a) (w 0x280407f8033013a 0x170404b81df00c6 0x187433c87e50d06 0xfc400085090d02)) (q (w 0x1254297401d803e 0x19a41a4820105a2 0x19cc0cc81970bea 0x64c0dc8723083e) (w 0xc3b280830e5e 0x7442d840507ba 0x280407f803300c6 0x1a3c34185eb03be))) (q (q (w 0x142433c87e50cf6 0xe00f83f10002 0x1e1429782ef0409 0xc24184890eb6) (w 0x1a3c04b81df0066 0xe1f885090cf6 0x13341bd84a911b5 0x1e2c3e8871706ba)) (q (w 0xcc001801d8ec2 0x9aa001c06f03be 0x169c1c4861100b6 0x10e4325864d0ca6) (w 0xf141ca801f0fca 0xcc03180030786 0x19e40ef8a0101fe 0x142434185c10bd6)))))) (q (q (q (q (q (w 0x4343c140038002 0xdfc1268246809b 0xdea02dc4cd040a 0x16c0f1407f8636) (w 0x6dc19a850d009a 0x20c39781930ce6 0x3fc3b38129032a 0x1a0c2e085eb012e)) (q (w 0xcc00f86810c3a 0xc0ef8a0100c6 0x428486790fca 0x9ec2778862803f) (w 0x12243ad81c70a5e 0x19ec34786790906 0x64c19a805a809b 0x17ac07f82070103))) (q (q (w 0x1df421a84370d06 0x6c026801f072a 0x101404b83f100c6 0x19e43f2800301d2) (w 0x280401980010a12 0x6dc0f1401f83be 0x134103801f0e5e 0x10dc21a801b080a)) (q (w 0x18c1f8800301d2 0x77c50080ff0066 0x1f9434185eb012e 0xe00085090cf2) (w 0x3fc391842d0039 0xcc0318a010836 0xc1f9806f03be 0x76284867b103a)))) (q (q (q (w 0x6dc3be899503c5 0x216c51d895b04ba 0x280407f80330862 0x20741f986830b82) (w 0x187400183b90cf6 0x741ee84050d02 0x19e43f281df00c6 0xf0c0a380010a12)) (q (w 0x1bc50080ff003a 0x207400183f30836 0x7603185090cf6 0x20200fc2970f05) (w 0x5c1e04081812e 0x78c040801e821b 0x6f4307810d0162 0x29542bc8373036e))) (q (q (w 0x6c2028431085a 0xcc00e80e9086e 0x17042f58a0101fe 0x187433c87e50d06) (w 0xc1f9841b0d02 0x4284867b103a 0x1bca000c1df00c6 0x9ec277843105d2)) (q (w 0x71c3eb87850037 0xfcc00086d30eb6 0x19ec33c881d0006 0x77c0198a010a12) (w 0x5243b1400180de 0x67425889988007 0x13bc12e81e5099a 0x142434185c106fe))))) (q (q (q (q (w 0x7040b1401d868e 0x280407f8033003a 0x1a0c2e0809703be 0x2ac04e86790fca) (w 0x207421883f30726 0x101200ec5090cf6 0x153c1d581c1005e 0xf1400e402f8b4e)) (q (w 0xbc32580630872 0x19e43f2809d0156 0x3fc28486830b82 0x760ef80331402) (w 0xf7409080850809 0x74001402f8786 0x10c41f9802f0002 0x1874055867b103a))) (q (q (w 0x170433c87e50d02 0x18c01985090d06 0x1bfa001c1df1402 0xc360874b0082) (w 0xe0ef80331402 0x244c45e86851069 0x1d8c362828909de 0xd5c4838044803b)) (q (w 0x743b4828909fe 0xc09583950ea6 0x18c50080ff0066 0x113404b806f03be) (w 0x1f9434185c10002 0x4f4340861d0cf2 0x19ec40e843107e6 0x89402d40038a12)))) (q (q (q (w 0x19c2017c035003b 0x10614c837f09b2 0x1d2c3a684ff06ae 0x2804001802f0d82) (w 0x113404b81df0066 0x33439240038002 0x10e202dc11d0efa 0x8441ee83a5041e)) (q (w 0xfcc03181eb0c96 0x17044ad87650862 0x77c0198a0101fe 0x19e43f2884d09d2) (w 0x17ac00081bf0e5e 0x19ec40e80030d06 0x1e409f40818a12 0x10141ec815f02da))) (q (q (w 0x3a409482c10e4a 0x18742b7859700c6 0x17044ad87650d02 0x77c0198a0101fe) (w 0x1cbc33c87e509d2 0x142434185eb037e 0x1d9421883f30102 0x6fc39784e912b6)) (q (w 0x280407f80330006 0x17042f5800103be 0x1f9433d881d0d06 0x132001c5090cf2) (w 0x1d6c0e387850036 0x142433c80030da6 0x25c0ef80331402 0x33439287b48007)))))))) (q (q (q (q (q (q (q (w 0x16945058049023a 0x1cbc4ad84e90a9a 0x19e42f585c10fca 0x1b640df85090d06) (w 0x25c0008003002a 0x77c50080ff0066 0x26b401a400180de 0xcc3a680011402)) (q (w 0xe037878b03be 0x3340a881311269 0x1c0c39183dd080a 0x19e43f2878501fe) (w 0x2fc21680631356 0x232c37280330e9a 0x142433d881d07ea 0x1b14037878b0002))) (q (q (w 0x7a00dc1df1402 0xf340f081b7037e 0x4942f5801b086e 0x1bc3c583f5085a) (w 0x1a0430e83f70f0a 0x433d881d1356 0x1a0c2e086790fca 0x18c01980030a12)) (q (w 0xe0ef8a0101fe 0x30405a8a370dc5 0xcfa00dc353017e 0x1b0c35c8289087a) (w 0x1b8200dc02f0036 0x232c00d874b061e 0x2804284867b103a 0x400181df0066)))) (q (q (q (w 0xe18580028037 0xa1419c81670325 0xbe005866c803f 0x1c8c3c680570d41) (w 0x18740318a0101fe 0xcc3ad85090d02 0x7c094403583be 0x1d6c3a98397006a)) (q (w 0xfdc4d5842d0006 0x20743f2861d07ea 0x19e434085eb0b82 0x6c28486830cf6) (w 0x18c50080ff0066 0x52001c00103be 0xcc031800300fa 0x600081df1402))) (q (q (w 0x2001c33b0b95 0x77c00082190a8e 0x13fc317853e8003 0x1b6428c86c2802b) (w 0x4432b401b8d82 0x44007865c803f 0x280435f40338016 0x91c1bd40358002)) (q (w 0x18e1ae807e809b 0x1be3c587170df2 0x69c18c84c51109 0xa2403cc33f0532) (w 0x1b1405489dc80fb 0x9f44af407f8e9a 0x2161ee83b88103 0x22da04ec0811071))))) (q (q (q (q (w 0x142433d801d103a 0x128c23b8926821b 0x87c1bd412189f6 0x26541368273048e) (w 0xe0418f821e824b 0x4ae13c812986fe 0x6b423d84ef1331 0x24e42538262827f)) (q (w 0x126410f4143899a 0x44007802e828f 0x12b42588440805f 0x133c25382631272) (w 0xd744b284cd0986 0x1bf40ff873a8293 0xe4c08580ff0292 0x43439880ad0dbe))) (q (q (w 0x20743f283f507e6 0x4284867b0cf2 0xe4c09f410d93fa 0x1d4402e81dc8293) (w 0x6a424c81fd03ea 0xd5c13c847b043e 0x57613c837f06b6 0x1112086c9fd021a)) (q (w 0x11ec0d481618932 0xabc177852e82c7 0x133c26e84931256 0x6b423d8447088a) (w 0x1a3c1f9839309de 0x1a0c33d85eb103a 0x1c143b180dd0a12 0x1cd4362878b012e)))) (q (q (q (w 0x2774086807f0002 0x13fc07a847e80ff 0x53c16f832e82d3 0x1954034812d02f2) (w 0x1c9402f805d019a 0x1c0c05c878300b6 0x1df405681ff0dca 0x25c3bc813f0e9a)) (q (w 0x1f941f9839302c6 0x1cd433d8679103a 0x16e086807f0002 0x134c26c84a70a75) (w 0x4cc19882ad048a 0x24a203fc1ad09de 0x7f20a7c4ff0c5e 0x14220b5c39d00be))) (q (q (w 0x266c0bd405b80b6 0x1a7407a83691036 0x12b4221416d89fe 0xb7c29f84cd099e) (w 0x9d4109887909c6 0x1740fc81fd0396 0x13bc03f80c10caa 0x1fe23d85d9035a)) (q (w 0xdfa02dc05b13b9 0xc84188821f06c2 0xd341b041779046 0xb620bfc38106f6) (w 0xdac4dd419792fe 0xaac0cdc2d50333 0x145c3f1819709a6 0xb6c2ea419789d6)))))) (q (q (q (q (q (w 0xa2c1b641c189d6 0x78e4ea81e189a6 0x13ac1b589d7102d 0x70409982d503c6) (w 0x25c000873509d6 0x135c449893483c7 0x27643c141e986d6 0x142407484fb0cf2)) (q (w 0x54381876306da 0xc5c195824103d2 0x2b4372877d1052 0x277428b81e30e9a) (w 0x151200ac10d00b6 0x16e26c828b1056 0x1012086c0a90d85 0x3a445581931146))) (q (q (w 0x78e39183cd067a 0x474024878d0f69 0x7a61ee8405019a 0x7e005800f003d) (w 0xfd41f980970291 0x1d24284867b103a 0x7ae00a80010a8e 0xcec0e2c44f0389)) (q (w 0x8061ff82bd057e 0x54c0bc8363065d 0x101400f80cd0262 0x1a3438b836f146a) (w 0x84a101c76104fa 0x7a102c36b06c6 0x1ed40b182030832 0x1be4329868d13f6)))) (q (q (q (w 0x27c04e808104fa 0x1d243bb8761015a 0xfcc04b83930a8e 0x17ac40e87e507ea) (w 0x1424341867b0cf2 0x54000804303d6 0x562a380148407 0x72432b82450fb9)) (q (w 0x206c16380fd01f6 0x81e14484ff06d2 0xe94107c6910fa1 0x25c4ee4211873e) (w 0x1c5c0ff87b48433 0x25c05486d902da 0x20743f283f507e6 0x14243b0867b0cf2))) (q (q (w 0x543a487a503d6 0x1a6200ac0010406 0x125c22241eb831e 0x145426041ff88f6) (w 0x64c2028201066e 0x2c442d80050106 0xe9c202400581fe 0x2c619481328107)) (q (w 0x80621b843503c5 0xb5426989c703c1 0x6b42758133055a 0x80e1b589be83c3) (w 0x21fc35c80ad0d81 0x564ae80148437 0x20a110c49d0999 0x904414422581d6))))) (q (q (q (q (w 0xd9c35e86db047b 0x1cd2126c4ff102e 0x2fc406881f0266 0x202a099c80d0dca) (w 0x81c37c419b8336 0x6b4442426b8e2e 0xac62758329050b 0x18e38080630ec5)) (q (w 0x156a15bc617135d 0x4541a580a70f8a 0x283a168c0e90fde 0xb0401c8551014e) (w 0x1f94168815f0326 0x19e42f5858d103a 0xadc28486830cf6 0x151c031415f81d2))) (q (q (w 0x42c4f386e30e3a 0x66c3bb406393fa 0x5438080630862 0x1be099806e80c7) (w 0x1ed439d80b10dd5 0x25c00280170782 0x20743f2861d07ee 0x19ec33c86810bd6)) (q (w 0x16d403785090d06 0x192c326861f0aee 0x1c8c21c842d07aa 0x10c00a841b0002) (w 0x164fe80630216 0xd1200ec01d0e69 0x1be05f813b0636 0x148c05f801d00fe)))) (q (q (q (w 0x49437241338002 0x4ce00081330dbe 0x11ec0fe84b70889 0x4ce2a381328277) (w 0xb063a4819b0df9 0x2fc16080b103d1 0xe5c1dc42d18002 0x38c2a682d10dd6)) (q (w 0x1f9430e840501d6 0x190c28486790d02 0x141ee81330246 0x18c4fe8043002a) (w 0x18e4d38734800b 0x782099c15d0f15 0x40318133101a 0xb46092878a8267))) (q (q (w 0x1c0c32a89db05a9 0x145c275880d0a6a 0x4cc05a80c105a2 0x1c22031c00100c6) (w 0x201c3c682d50406 0x7a408e84eb0092 0x4ce1ee8405019a 0x195c02e81ad0275)) (q (w 0x30405a80010582 0x4cc04b83f70726 0x19e43f286810c3a 0x4ee284867b103a) (w 0xdb400784d100cd 0xb5410187070272 0x145c2758535062a 0x4cc05a80c10276))))))) (q (q (q (q (q (q (w 0x1f9430e8405019a 0xdbc28486790d02 0x10bc39183dd00c6 0x106c002813d0862) (w 0x164fe8043002a 0x1b7c05f85470039 0x1b9200ec4310002 0x148c03f40638a8e)) (q (w 0x742a3806f00ff 0x18a099c01513fa 0x10c400e8133024a 0x3a00ec9fd002a) (w 0x784399413380ce 0x4e4099413b8002 0x4ec05a80c10cb6 0x4f418a836d09a2))) (q (q (w 0x282427589e7100e 0x140ad89fd0eee 0x25743a4413b803a 0x1be2168c00103d3) (w 0x2c43c542db92ba 0x1b92037c0bf00de 0x1be03786f9101a 0x5c1e081e10f69)) (q (w 0x101401c8765012e 0x1874455819307ee 0x1a042f5881d0fca 0x1424341867b0cf2) (w 0xf54037836f067a 0x3a408580430faa 0x4e40338934802f 0x7841b680b509a2)))) (q (q (q (w 0x1e2c2758807062a 0x99c355406f824a 0x70c2c1830106ea 0x2ac1fb81730c1e) (w 0x64c20280390506 0x1f94455868d0402 0x19e42fe85eb103a 0x60428486830cf6)) (q (w 0x4f4217806f067a 0x4ec07482d1002e 0x140ad8437003a 0x5420d804313fa) (w 0x289c4d2862a800b 0x401a86df087a 0x151c38140178512 0x223c317898a803b))) (q (q (w 0xe627f8289064a 0x73c163843d0c5d 0x1952037c0b70caa 0x18bc04782c7039e) (w 0x54c153822d144e 0x1f7427f828902b2 0xe43ee806f0163 0x18c037c28909fe)) (q (w 0x10c4002801700fa 0x9144164017802a 0x54a031c3670c5e 0x7240838245011e) (w 0x18c16682c7039e 0x5a047c28909fe 0xe405840178a8e 0x2c60e7884e8073))))) (q (q (q (q (w 0x14643a4410781ee 0x23a0a9c0010277 0x1f43c586f5012e 0x4f4158820704d6) (w 0x146437c407d87fa 0x2704066881a811f 0x62c3c586f50e2e 0x28c28c81250f16)) (q (w 0xacc00d807d011e 0x19200dc1530512 0x195a03ec10b0566 0x1f405a80c1020e) (w 0x5c0a9801b0a32 0x1c8a002c0050512 0x10b452a83cd02be 0xadc1ee80150836))) (q (q (w 0x4ac2a3874c802f 0x10c437080010e62 0x1d3200dc005002a 0x80c37f407d82ee) (w 0x1ce439287fb019a 0x23e3a980870eb2 0x78c0c8839707ed 0x41e21782250836)) (q (w 0x41c042839301d9 0x17ac1b7874f0dc2 0x187433d881d0d06 0x142433c87e50d02) (w 0x1d4c000873100fa 0x1400a801b0ec2 0x19e43f2808f047a 0x1400d87610a12)))) (q (q (q (w 0x14fc1b3823c80fb 0x3b627f808f8a2e 0xd9c083c4e706b1 0x1d840a9c5170a7e) (w 0x1f43a584ff0036 0x3dc41b4005800a 0x9bc13a82128037 0x64c4bc833880fb)) (q (w 0xa841fb80210aa2 0x1a04040827d013a 0x207434185610bd6 0x1c5a0afc5930cf6) (w 0x1b920f1c74902da 0x195a100c6f902ee 0x78c00d8291017a 0x1c5c07a83691036))) (q (q (w 0x20e41fb41e38e92 0x1c8c21c83d50ca6 0x57c32242078836 0x106c10381230c92) (w 0x48e33d881d0102 0x1b120afc5a50345 0x1d8a0d1c6b90256 0x89639986e30256)) (q (w 0x8b636f830f0e69 0x6c05980bd0ca9 0x4ac381836902da 0x6c0b486da8037) (w 0xee200dc225045a 0xe9c202863d0c36 0xfc441c80e70efa 0x53a05ec10b01fe)))))) (q (q (q (q (q (w 0x1e0a135c39302c6 0x18cc499861b0a66 0x9ac49a83f70a3a 0x4112822d0efa) (w 0x6c09580bd04d7 0x2f60008225045a 0xdfc492827310f1 0xa861ab817f0532)) (q (w 0x10b41e680bd0dca 0xa5400a841b0a46 0x10dc08580ff000a 0x4112822d0036) (w 0x3b4372401b93fa 0x6c05ec2b50486 0xb6a00dc001044a 0x151c00d42b18a8e))) (q (q (w 0xee40188206856b 0x19ec40e80850782 0x1dda018c6810c3a 0xade15a820792ba) (w 0xb5a041c0e70105 0x1c1fb829f072e 0x3fc21b83cd0106 0x78e12681e2800f)) (q (w 0x23e27f808f0e91 0x842126c0ed0f69 0x23c12683b901da 0x78c21b87d507aa) (w 0x106c00082b7056a 0x1a0430e810b01fe 0x23e00a89fd0a12 0x5b440d80970bf1)))) (q (q (q (w 0x23c15840f581ea 0x1c39d401b8036 0xbf408580010dfa 0x19ec40e86830ac2) (w 0x23e28486790fca 0x5b63b181770eed 0x1d2439982430e69 0x54c150878a83c7)) (q (w 0x40f1816d09fe 0x10c4002813d052a 0x23a121c0150036 0x43a487330d7a) (w 0x3342f9870e811f 0xf741f1840508a2 0x128c3d6424d8e46 0x10143da83ab10ae))) (q (q (w 0x1c311855101ce 0x13fc07a824d086e 0xa04010808f040e 0x24ec151827b097e) (w 0x158440e87e5109a 0x1424341867b0cf2 0x10bc12182fd0e42 0x3fc00d80ad0862)) (q (w 0x5420d89fd0216 0x14b414f4007800a 0x1a0c2b0803107e2 0x1c941a188c48037) (w 0x3a43fc8767057e 0x204000873b0036 0x1f9434185eb04fa 0x10c21685090cf2))))) (q (q (q (q (w 0x5400280070566 0x23e095877c8037 0x20942a6830502bd 0xc41f883971112) (w 0x10c28486830ac2 0x23c37540318566 0x10140718031011f 0x106c000872307ba)) (q (w 0x142433c87e50102 0xacc0218017085a 0x6c00a8005000e 0x14b404e829e802f) (w 0x9f420d8437079a 0x1a0c2b082b30086 0x5a00dc42d0a12 0x1c00a801b0a8e))) (q (q (w 0x7143394017800a 0x2742a786270b62 0xf541fb80af013e 0xafc20283430682) (w 0x10dc07487f90faa 0x106c00080170246 0x10c13e8081002a 0x207434185eb0566)) (q (w 0x142433c87e50cf6 0x237200bc005000e 0x840a083030672 0x2b4412829f07ee) (w 0x1a042b0881d002e 0x9f402186830cf6 0x1c15985090102 0x1600a8001000a)))) (q (q (q (w 0xc6c003c4ef0509 0xd941af8212802b 0x6e191817e802f 0x2152018c9190845) (w 0x33448c409d81ba 0x1cc4399873510aa 0x7043a640e78002 0x5b207ac78b0ec6)) (q (w 0x18bc0f841238bee 0x20740a483f28283 0x5fe0d3888482bf 0x1d320e2c13d0449) (w 0x81e38281f18256 0x1b92121c8c90d85 0x712126c28900f2 0x1b12103c097040e))) (q (q (w 0xa2412680a300f2 0x4103821b0486 0x1e600288d7006a 0xc606682890061) (w 0x4f40e281a303e2 0x1d8c092874a8347 0x246401886c4840f 0xeec5094031819a)) (q (w 0x1b043a680d906ae 0x33410384ff0062 0x1ba03cc03500f2 0xd40e2813d002a) (w 0x5601a81f10002 0x1b8c3a584311411 0x14643c5406f8ec6 0x71609286e50862))))))))) (q (q (q (q (q (q (q (q (w 0x1b8446581770ec1 0x1bc0e2874d0436 0x100c31d881d002a 0x36450b4015806a) (w 0x51401884310d82 0x5406681a3040e 0xd4002800100f2 0x1b0409286c4802b)) (q (w 0x1401a8015013a 0x81c3e688d6802b 0x30432a403181ce 0x24640e78705016a) (w 0xa2401880cd109e 0x1d32018c0e7040e 0x1be07382070bee 0xe609e80bf0071))) (q (q (w 0x10c407a86c71449 0x81c09280390dca 0xc6073806f0062 0x1bf41ae82030099) (w 0x1cc442a80cd01d2 0x57a01cc0010e6a 0x100c46b863b012e 0x1742ec8654809b)) (q (w 0x7ca037c11d00be 0x74c16c81a704ea 0x10041d2878309f6 0x1954316805d0fca) (w 0x25c05a80c107ea 0x1c0c3be820300de 0x13406680e9024a 0x1fc0f0878a809b)))) (q (q (q (w 0x9bc0f9406f824a 0x14d416a82a50396 0x1743c5851709d6 0x30437286550862) (w 0xacc03780bf016a 0x136002804d024a 0xe2037c12d02a1 0x1400a8031009a)) (q (w 0x1340ae874c809b 0x1400a80310072 0x3640cb8700802b 0x1b62018c6c30eee) (w 0x70401cc71701b2 0x33401882891036 0x542a388550432 0x34c3b74031800a))) (q (q (w 0x45c16a8019010e 0x28c0c5853507ee 0x279c275842f0856 0xe1c36187770a2e) (w 0xe200cc401006e 0xa240a0881b0fc6 0x163440e87e50032 0x1a0c33d8679019a)) (q (w 0xc42a3850910aa 0x6601a8015000a 0x1b0442a80d91431 0x6600a80050032) (w 0x1b042a3819b0db1 0x5442a80e90d76 0x660028019013a 0x1c22018c2890161))))) (q (q (q (q (w 0x1241e0864f00de 0x33408e805d00be 0xd41e086ea806b 0xd6066811d0092) (w 0xe6000813b0e65 0x131c026c473088d 0xe94499876e80f3 0x1fe3bb87690a2e)) (q (w 0x70404ec2110f69 0x18b43f2840100fe 0x195a069c14907e6 0x289c16581cf0fc6) (w 0x100403f84ff0512 0x3041fa862d0fca 0xe40698097016a 0x201a01cc855019a))) (q (q (w 0x1bf4275820305aa 0x1343e8407f8e92 0x13bc0d683a5098e 0x1502026c3930f6a) (w 0x1c241d281ad00f2 0x1fc02684eb032e 0xfcc20080970726 0x19e440e87e507ea)) (q (w 0xacc07485090cf6 0x442a80cd0072 0x1400a80190a8e 0xe600a8547143e) (w 0x33448683590599 0x215427f851709d6 0x1e600087330e92 0x1964ae810b00c9)))) (q (q (q (w 0x73c32b407f8232 0x3044ae87771486 0x1e403f8065016a 0x6400280150a8e) (w 0xe840c8803480cb 0x3fc02687b507ee 0xd600082c10216 0xf542158a350f69)) (q (w 0x25c05f83f70df2 0x257408580ff006a 0x20743f2861d0802 0x1a0407480e301d6) (w 0x142442a867b0cf2 0x5400c854700ca 0x151c50f8039000a 0x10a450a4015802a))) (q (q (w 0xfd41fb84010042 0x66412829f1246 0x1bc201ac2030479 0xe943488783061e) (w 0x21e43184039873e 0xb0c13a88e3009b 0x7e40fe81b70392 0xbc43c1847b035e)) (q (w 0x13fc09586850236 0x1960008225045a 0x1241de839302c5 0x19203cc11d0282) (w 0x17dc3728079019a 0xe4200863d0c36 0x4112822d011e 0x540568097000a)))))) (q (q (q (q (q (w 0x8a4109403993fa 0x5e4131812f06fa 0x1bf436f835d0406 0x143c26040658e6a) (w 0x29541f98173126e 0x1004032808f0742 0x154406680e90fca 0x20442a867b0cf2)) (q (w 0x401c827d0a12 0x25c08580ff000a 0x5405680af013e 0x89201cc42513fa) (w 0x21c11e4079817a 0x804095878b0f06 0x194200808f074a 0x19e406680e90fca))) (q (q (w 0xe403c850910aa 0x140008097015a 0x17dc1354039802a 0x1960008225045a) (w 0x5403284251245 0x1f9400c40658072 0x19ec33c8561103a 0x19413e85090d06)) (q (w 0x42c07f8015000a 0x1e2a00cc03913fa 0x5b427f812302a6 0x2372032c00103c6) (w 0xa7c1fb8021043a 0x38c2b0881d104a 0x20442a86830cf6 0x64032827d0a12)))) (q (q (q (w 0x5400280010072 0x664fe810b01fe 0x201c22f81cd0481 0x13ec2738473087e) (w 0xe94032c76f0073 0xe7c3bb86e30ed2 0x8d41114079815a 0xa442f986f080ff)) (q (w 0x1fc3758013074a 0x50408e805f013a 0x40f480790d3a 0x2b404b8547019a) (w 0x1bf401a86de80f3 0x9d425c407f8e92 0x1f42040c4770946 0xe7c3da83a50242))) (q (q (w 0x23e01a8708810f 0xe9401a80390e1d 0x1fc1cf8087011e 0x3a406680010a8e) (w 0x19e43f2840100f2 0x1400c88550a12 0xd64fe8015015a 0x145c1d289330de1)) (q (w 0x2b401a86f90dd6 0x19e43f284010a8e 0x5400c80050a12 0x642a382d0806b) (w 0x1ed407687688073 0x83c3bb40798dd6 0x3fc2ef888880ff 0xb244238106810f))))) (q (q (q (q (w 0x1b8a047c51709fe 0x19cc13d808f00ca 0x21c0708557032a 0xe5c3ea841d00fe) (w 0x3fc03c83a50742 0xdc1cf80cd0216 0x1961fb83f507aa 0x1da41d485f30f59)) (q (w 0x5cc01085510c46 0x10ac13d82810546 0xe4032893b05fa 0x1584066810b01fe) (w 0x10042a380370d06 0x1442a86790fca 0xfdc1fa83d513fa 0x142433d881d006a))) (q (q (w 0x237201cc0150032 0x209414f802105f6 0xfdc01c827d01c6 0x1f942008037006a) (w 0x19ec33c8561103a 0x6428488550d06 0x544fe810b01fe 0x2112002c0050002)) (q (w 0x5619382d5002e 0x156a00bc0ef00dd 0x7e200cc09b014e 0x295201ac1d308e6) (w 0xfcc04f80af0aa2 0x114c3e5403787ee 0x121c24281b703a2 0x151c09287848073)))) (q (q (q (w 0x143ad80010e86 0x1f2c38c87ae80cb 0x142433c8933109a 0x1f5c28b8487090a) (w 0x1b9a032c00500ca 0x71c33c406f819a 0x1203cc27d0a12 0x19fc01c407f9446)) (q (w 0x1e43b8878511e6 0x1fc3c2829909b2 0x1e43b880010e86 0x1e8a000c00500ca) (w 0x1b5a002c0fd01f6 0x1c9201cc6f70146 0x13843314065902a 0x7cc113862e80f3))) (q (q (w 0x289a03fc4ff058e 0x9140bf40878d16 0x1a2c05887a2811f 0x1c1414480c1016a) (w 0x3bc07987a28137 0x27e252845c813b 0x29e10988790e6d 0x26ba057c89d0fdd)) (q (w 0x62c05740b189ea 0x1bdc01c86d71196 0x914137816a815f 0x6b405f82a7027e) (w 0x93c26640bd88f6 0x91413781f504a6 0x38601e87a281a7 0x1f405b81fd03ea))))))) (q (q (q (q (q (q (w 0x34c27182a70fba 0x1eca069c1ad08f6 0xd420287cf074a 0x1e8c316805d0fca) (w 0x2f419880c111f6 0x176429181ad07de 0x23fc24d8212806b 0x7f412482d509c6)) (q (w 0xf32073c1ad03f2 0xac22340198032 0x133c26982ad01df 0xb4c115838081eb) (w 0x3fe098868881f7 0x26a083c97105b1 0x43ba86d70002 0x10544e286c28137))) (q (q (w 0x23c317409b8136 0x13fc047c2c706ce 0x3143d181cf09de 0x10c437b8705016e) (w 0x1c5208dc2890002 0x48606680d91036 0x3143d181cf011d 0x13fc1448705016e)) (q (w 0x23943d9408f8002 0x238402482f10f9e 0x23c37b80390316 0x4943c4812109de) (w 0xa24000810b0236 0x3164ec8584811f 0x12423b810f0f9e 0x7240d681f303ea)))) (q (q (q (w 0x418a82d500fa 0x32c044890e8237 0xa242ea80290a6a 0x36400a87148053) (w 0x1ecc000811b019a 0x1bdc01c818b0052 0x42c1f787e30d4e 0x5600087db1002)) (q (w 0xc74305801b0051 0x6c00a87888037 0x1f6c400810b07de 0x43ba808f0002) (w 0x6b407a8880802b 0xa6272801b88fa 0x561f7809b002a 0x14fc1b1807d03f9))) (q (q (w 0x13541c8871500ba 0x3d407780e90182 0x176405e80350662 0xdbc1f7847b035a) (w 0x400a84ef0a46 0xd406980ae806b 0x1e2200ac001002a 0x560008015024a)) (q (w 0x39c0ff80250739 0x1f6c1f781ad08f6 0x6a00ac0150002 0x5600a84e507de) (w 0x5400080790ebd 0x6e0c786b4802b 0x24ea01ac1810b29 0x9240ee407d9086))))) (q (q (q (q (w 0x26e0fe81f9011f 0x160a057c3930fd5 0x58a05ec42d0852 0x13422b40cb873a) (w 0x6dc0e482c304ea 0x11ec0d781f903fa 0xe94392863d0cca 0x13fc00082f10f9e)) (q (w 0x1a2c02f8805019a 0x2262026c0010dae 0x1bdc1e8811d0166 0x9d417887cf006a) (w 0x32a01ac0010282 0x5041f7803500be 0x5400081690e2a 0x1ecc00087890fb6))) (q (q (w 0xd600086d7009a 0x26c0fe82750171 0x3cc02f847b035e 0xda026c001013a) (w 0x207431f81a50106 0x17942f48437086a 0x1e4c19e87f9130e 0x13438a403785fe)) (q (w 0x1f6c3d08015006e 0x13600087750f12 0x1f613e807d1245 0x1b5c01a804d1009) (w 0xd8c441404d8002 0xfbc1e880ca8107 0x1c5410180830426 0x1bdc3d080370002)))) (q (q (q (w 0x1e2401a877500fa 0x436b80150fb6 0xd60008805009a 0xd201bc365059d) (w 0x23943e740359442 0x3a405684310102 0x1c543ba86f70466 0x20c42fb812b043e)) (q (w 0x9e4000838106fe 0x1f6c00a8001100a 0x1ad200ac0350002 0x288400a40358306) (w 0x1360c28110802b 0x1a3203ec0dd1149 0x21ac346408184fa 0xcf43f4409b8ff6))) (q (q (w 0x230400a40cb830a 0x34e3498402802b 0x118a073c0ff02f1 0xcdc00140ff8762) (w 0x564ae80148007 0x53208dc09f0425 0x132090c3f70726 0x241ce404d81b2)) (q (w 0x4ae2ee81128247 0x4b61be82ed05f1 0x193a09dc4e71129 0x4f6008800b001e) (w 0x109a09fc5dd0545 0x4d626484c5026a 0x506140827f0d65 0x160a0a2c9670425)))))) (q (q (q (q (q (w 0x75401b41498472 0x49e2108126806f 0xda0a6c19f0539 0x96407f40378a06) (w 0xa243bd40ff80e6 0x576144891282a7 0x27a20afc50312cd 0x914053416b88d2)) (q (w 0x5b61c38172814f 0x3d202dc4d300b5 0x35c06540f58986 0x3fe12880fe8197) (w 0x25920b9c1c30df5 0x2cc00b417786ba 0x2ce02c871a802f 0x5fe0c78055022d))) (q (q (w 0x9f419e80e901a5 0x18dc4c6862c81a7 0x65609881788323 0x37405884bf10f5) (w 0x65e12782968163 0xa240ae8897010d 0x17ac332893e810f 0x1d4a0cdc6410c7a)) (q (w 0x84a0d1c75908ce 0x9fc14f41a58496 0x3c008838a8383 0x67c04541c58736) (w 0x71e0c789b48117 0xacc021827d0115 0x74e1f680108117 0x270a0f0c0dd1159)))) (q (q (q (w 0x27920f1c1110bba 0x37413e8469037e 0x1ad402a87b283e3 0x3a406e86ba83e7) (w 0x4fe09f811683ff 0x1ecc100c0590a71 0x81e05089c28407 0x2c60df83a50161)) (q (w 0x83e43a85850a71 0x2c2108c8af0165 0xe9423040b188d6 0x86e005838e8433) (w 0xb3a10ec3e71125 0x1ce423040fd81fa 0x26a415c84568447 0x19422a4225909a))) (q (q (w 0x3f60eb80fc80cb 0x57c22d820d0425 0x14f426a851d0a3e 0x14220afc3570946) (w 0x6e436a4229928e 0x8b406d82be845b 0x29613e8099014a 0x117422d804703b1)) (q (w 0xb4c18682f881b7 0x248a0ecc8df050e 0x23aa116c0ad1372 0x25f41df4235849e) (w 0x1a042c6861d022a 0x13f443b42398d06 0x63c0c2869a847b 0x90e4d988648483))))) (q (q (q (q (w 0x7da103c307040d 0x9260d78447004a 0x11e5298047052d 0x20420a6c3050299) (w 0xdea125c1b3098e 0x11a4284424d84c6 0x94e463865a84a3 0x25ea12cc89f135d)) (q (w 0x1e6c1bd426b80b2 0x1f6a13fc4cd06fe 0x3dc018428192ba 0x3c407b86588063) (w 0x96612c87e0850b 0x842116c3070459 0xe9443d421184fa 0x1644b64287837e))) (q (q (w 0xa96131837c8543 0x2ca158c8c10ebd 0x140c0af40b3914e 0xa6428e802e82bf) (w 0x4042828406856b 0x294c02383b0856f 0xbca15cc1a3008f 0xb940d242c189fa)) (q (w 0x9e013839c8593 0x3de07b80f10ca1 0x69616f82270349 0x4bc167854302e9) (w 0x284377412f851e 0x15420bac7570d9e 0xaaa067c0cf01aa 0x244206ac28905be)))) (q (q (q (w 0x13bc04680d50122 0xb9c47b85d4811b 0x140c04684df05c6 0x2362778289087e) (w 0x10fc0ea899f0425 0xb2a048c08d09de 0x140c04882890112 0x110c11982ae8113)) (q (w 0x46c06ac4ef0362 0x140c04680910112 0xec2044c289087e 0x116c0eb838d0012) (w 0x22421f850308ba 0x3bc06a408d8946 0x13bc144843f0362 0x356277899e8123))) (q (q (w 0x46e22388110715 0xe340ebc4a308b5 0x10fc044811b0366 0x28c208dc4ef0a06) (w 0x75a0d9c503075e 0x5120ebc43f0a06 0x2441c6800b0a42 0x22427782890a06)) (q (w 0x75c21f81b30236 0x3f2044c46f011a 0x225c16e408d8a06 0x22ec3c540918512) (w 0x110207ec29d0d0e 0xa6a08dc4ed038a 0x2844f64145851e 0x71607c82848367)))))))) (q (q (q (q (q (q (w 0xa620ebc0c90495 0x13bc04342278a3a 0x8ce23582a0810f 0x92e3da84670fa1) (w 0xa163b484670edd 0xa6e36c80a90ec1 0x294a14ec52d07e9 0x3c00582a1871a)) (q (w 0x147449942ab8022 0x7f2155c2ab059f 0x58c0d4839d004a 0x1194155863904ea) (w 0xfbc000814f02c7 0x13340cb887885a3 0x4ca0cbc4a31266 0x93c0ee821305ca))) (q (q (w 0x562099c4cd0fe2 0x3a400e4159812e 0x4e40ac88511026 0x68c03382e5065e) (w 0x14ec4ce819d035a 0x3c1ce80690a3a 0xa1431c846512ba 0xcd43f882d1032e)) (q (w 0x58c2668205043e 0x2400683ef0002 0x1fe400e8812801b 0x3f42ed85e3057a) (w 0xcc233813c803b 0x9f44ae801c81fb 0x6bc0d183cf03a6 0xa1431c819d035a)))) (q (q (q (w 0x19a00ec00101fa 0x111c1ce82490592 0x14ec26184cf003a 0x4cc00680fd0a3a) (w 0x1fc419a821f040a 0x65c31c8465099a 0x416883ef02c6 0x1bac23386f0801b)) (q (w 0x151c3c98716803b 0x4ce056895d0d0e 0x74099822d0f15 0x4ce13e895d0002) (w 0x3bc223802702ad 0xb9409a806709b6 0x138c0d1413585be 0x18e423281350266))) (q (q (w 0x65c07e82d1050a 0x84c16f8205043e 0xfbc0b1800d094e 0x1a40aa40fd8002) (w 0x6b40d781a30266 0x81417282df01fa 0xb441428639043e 0x65c00684a70426)) (q (w 0x1a600083ef02c6 0x6bc1ce84ab0881 0x65c006863908ca 0x1a449484cf0986) (w 0x3f600083ef02c6 0x9425680091309 0x3f44ce8443073a 0x1a449484c3099e))))) (q (q (q (q (w 0x65c31c82d108ca 0x129c00083ef02c6 0x1dfc3c08009801a 0xc1c3fe400d8f12) (w 0x3f646087b280d3 0x203c39241338012 0x37427c8776826b 0x1f2427084150db2)) (q (w 0x44a09cc74908fa 0xa414d8135076e 0x1c94320858d0db2 0x1f4400a87b50f7e) (w 0x1f5c3df841508ea 0x4e43e484e10e92 0x1ada014c40b081e 0x164107413580aa))) (q (q (w 0x2c420587c88273 0x1ed401484150db2 0xa447787d08053 0x1c943fa826a8053) (w 0xa44638776827b 0xa400487da8053 0x1d440a387968053 0x147429f414784f2)) (q (w 0x36e23780da82ab 0x1f220abc28910a5 0x10443df8029081a 0x65e0c186fe82b3) (w 0x1120d1c5070561 0x11bc0af404584ae 0x1d7c2a38a1e83a7 0x9c11b42058346)))) (q (q (q (w 0x81415a874c841f 0x2420687568493 0x68c3af84110eaa 0x816102874c84af) (w 0x7f414dc03d03b9 0x9d423d81a903ea 0x924111874a8563 0x13e02783c08447)) (q (w 0x15411c823d032d 0xbc35083eb0a3a 0xba0cbc4fd040a 0x1d7c2848223059e) (w 0xbe20487570346 0xbc0d182b90ebd 0x58c160402f8812 0x1d540048757040a))) (q (q (w 0x1d4a102c1a30ebe 0x1d5c1028509032e 0x1d7c01787550012 0x95c360402f8346) (w 0x60c4a4402f805e 0xc2c017419780aa 0x81605686208347 0x15420cac1951279)) (q (w 0x37c07285c704ca 0x65438683410686 0x8140a680cd0dde 0x17ac2b089cb057e) (w 0x1f0c12881bf0d06 0xc2c017827d0f2a 0x37c4a987c081bf 0x128c21f80da81bf)))))) (w 0x26dc3e040db89f6 0x37c19a835b01b6 0xc2c01782b303be 0x1bf))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,14905446628856175190060),(2,9150409306713055330424),(3,103366375415977),(4,8120885333),(5,1785989),(6,1117010369560707136),(7,1785991),(8,1786003),(9,702641815212294172),(10,761166618121920597),(11,87421711753363),(12,2150158272886700134584116373004294),(13,1116958682647896089),(14,1035913684323213340),(15,16913219708),(19,14228693133),(20,138546787311701),(21,14228693141),(22,14228693157),(23,1474612),(24,824258248953766023),(25,15436824678),(26,1116958680500396057),(27,8523220018653901873302),(28,9150287705672744869909),(32,74357424277872794607616153),(33,1491011),(34,74357756485899307592335528),(35,1892566),(38,10330568530181138620436),(39,12101532526851450413061),(45,104465752809644),(49,7047480494406002516116),(50,257522661627167865631792218134),(51,14698561690),(52,11363757328498918924313),(55,824256599485046807),(56,7121289985949056614424),(60,2039977),(61,108202919607636518030991401),(62,27808503967441503524167700),(63,57128497286855859746668680),(64,11437373174605322559519),(65,102815008792726),(66,12101532538946816909380),(67,9150409318807817584760),(68,15503646901),(69,421967749017621098016838501415330152333316),(70,8523251546600273862791),(71,1035927981732978822),(72,1098978926540275860),(73,100067639189659),(74,959367336615452819),(77,3210048756537197215775),(78,9150301217023463555192),(79,9076843046387410395302),(82,540419908405385789073630399235132445892629),(83,815247201609703581),(87,229261395533844),(88,3800421132487614603289),(89,227807264501361874308731969556),(92,15503556767),(94,2535563671855448907461402672087084),(98,1265568125979009046),(101,3136239256746529644569),(103,14647012049144898576388),(104,1396149973036507155),(105,3468379734762796261407),(106,127558516908205),(109,127005808246952),(111,529896672097170164781509173289),(112,9150337241971252297848),(115,9150440831910849724536),(118,16980041885),(119,9003056067342853505173),(122,1112516665537896612),(123,7822243730107432730708),(125,106114684592287),(126,983112),(127,74357461319992923332534415),(131,16510189727),(132,2695489),(134,6715299436706505596949),(141,1062977070576648405),(144,12545173217901650812948),(145,14228693127),(146,12953493673),(147,10404391531424638009371),(148,12953452701),(149,1391626030229389320),(150,75564985024914070546145437),(151,74355948511321450177863830),(153,5839167560),(154,1134975280717438985),(156,232759024215745508842280312857),(157,139103792021668),(158,255041945365640239257001074710),(159,18135842811238431282331656),(160,3991977687542609296293890848427492571015880708),(161,869299193499607197),(162,860288146155643045),(163,15503728809),(164,433311053604868139712348897324),(166,11363757328498919055401),(167,1499308),(168,716158662750683284),(169,959367338091946117),(170,16510574782),(171,968374537346662550),(172,16912687228),(174,100617461899397),(175,127558852550839),(176,127556503576740),(177,116559843369065),(180,12282224793),(181,89464975227449398050234376),(182,262470492369558262365773406226),(185,108210298305266000844955695),(186,7896017197252722999317),(187,135252883529885),(191,10330505479785952739345),(200,103064763508823717417771046),(201,1396163717401862163),(203,36573843294889681027776529),(204,1433759),(205,103669226418631032005124134),(209,1581108),(210,12819341489),(217,10330415388002196004872),(224,1387141674538803220),(226,824242854582845526),(227,10330505479785952755729),(233,15503728823),(235,127557644492933),(236,12953493663),(240,819741999438700567),(241,18135916674775919785852948),(244,11275305000),(245,702597278212522009),(248,36573806464465124410597401),(249,136347495112713),(255,711652309847171095),(256,84628017435291377369079833),(257,693321379828239487547094589465),(258,11363757346091440709661),(259,11363757329598631878681),(260,32038895686789422668677150),(262,14631362733),(263,71334445664062866655125668),(264,215423631761244696245591810068),(265,12483674284),(268,13909308950172276285465),(269,119860928594054),(270,120410818732189),(271,12953575596),(272,1556591),(274,1022571721747150195295640870967),(275,14698422455),(276,4464580457792821952520),(278,562996686222671901),(280,11363577188362718978073),(281,89464311009554755215458329),(282,12953444519),(284,7647077552063519062135135824715784),(285,106115691282591),(287,1387177408666705956),(288,86865780940825),(289,1697891148070559782),(290,103915996954781),(291,106115557138606),(293,1135033558257049705),(294,106115624190109),(296,206716307038249),(297,1121476580557750326),(298,10330469432297236119560),(300,26297272838395678129823769),(303,14905446628855839596585),(305,106115557081245),(309,84627943648308485461057558),(319,16845906110),(320,16644014200),(322,1035927977974374454),(323,31133049917338539434254358),(329,92363875885065),(331,1892518),(332,16778797239),(333,1035927981531652233),(334,1531292598487457812),(336,127003392000132),(338,869299193499730077),(339,103366241058964),(341,231),(344,1035927981531701417),(347,968389381894627487),(352,14429986988),(354,104465886920854),(358,1107989974220185750),(359,1892571),(361,106114684649631),(364,135251608567967),(366,100617260728470),(373,16510312603),(378,1107989424329973917),(380,12953534641),(391,12953510045),(419,106115690315806),(423,12953313437),(440,106114684666013),(449,80273342496835),(450,1107986124788383891),(453,108311694327940),(454,109411205955716),(455,116008275722372),(456,124804368744580),(473,16040648838),(487,120406322233476),(489,815235655193903188),(493,15938473319027511427084),(508,27808430103891370167140360),(521,169880721203220),(546,129757942939812),(556,2150190453584401461496005454520324),(576,2150158270771006118241827769647143),(614,1949886),(628,1540287703248461831),(635,16712007895),(656,74357940935341591244529842),(668,10330568530181138620424),(681,1121526065158439108),(682,15237235799160585879571),(683,1823994134176776196),(685,1842008532686258180),(687,229254349103124),(688,3547445),(705,262470492037476332793191841836),(709,3514649),(710,3547417),(712,3318043),(714,2535556242401824443232662807896093),(715,3547421),(716,3383583),(717,3514655),(734,257506036793998641153001570312),(735,31434764849893485083672584),(736,3547433),(739,1783483730447679532),(741,1819512527466643500),(750,2531609),(753,3383607),(757,3547447),(763,12953510057),(780,100617461989524),(781,3481929),(782,3514697),(788,80273342496875),(791,12819292332),(796,126455112474729),(807,80273342496840),(808,954843394345042004),(810,864771401797632064),(811,1134987379439861884),(812,963850593599782998),(813,819735405523927094),(814,1035908187637710950),(815,684627416702812184),(816,12953567401),(826,80273342496784),(830,117110136520837),(836,16644784248),(837,9150409303414520447096),(852,4464580473187864035348),(862,16980041887),(868,16712007863),(899,711649014467035166),(908,108202919607636519910301769),(915,120410953269398),(916,1531292598890307652),(930,89464347903039054343864345),(947,122407650373614628820762655),(967,819741998432395327),(969,26296534923593984560586772),(972,130857454854342),(974,53803323994527478711566364),(975,12953510069),(977,1116972980930379896),(979,14429986975),(1008,11363577188362450542617),(1010,3383639),(1011,18740379517029239962648584),(1012,25691961310803128658108438),(1017,127558852591782),(1019,1396149973036736534),(1020,11437373172956055117855),(1025,10268639304),(1026,8053653528),(1028,92369245077544),(1038,3416405),(1040,16712106216),(1042,1387138925356941332),(1043,9150274193224595308596),(1049,3088693),(1053,229254349103172),(1055,3416373),(1056,1265544484197122068),(1061,11437260579116744433689),(1062,3383655),(1071,1121496924677243028),(1072,118211594469526),(1078,154487222747158),(1083,137455463833759),(1090,1098981675453816996),(1091,15975348768584749072392),(1096,1126020317460029597),(1097,120410617405597),(1101,93695551328666361425813529),(1104,26297272838392929216364569),(1107,154487558414356),(1108,963817602008948745),(1112,1477288984572379144),(1113,812162418105464765404259336200),(1120,249),(1121,9150292209824074612856),(1123,2039991),(1125,1531292598487195668),(1126,1531292598487195673),(1127,2150158272886700134584118252052486),(1130,16778715295),(1132,2751668233),(1136,27808429941757935089778696),(1138,31133234447846165530722324),(1143,2040039),(1144,10330316306611169271816),(1146,846779544954445972),(1148,126451958226985),(1149,841874186793285181288087486549),(1150,93698872323617310477033496),(1156,1130537662727880868),(1157,108202919607636519171989542),(1158,1107986125795221654),(1162,1540287703718486089),(1166,6247145584145743035067464222392326),(1168,27808430045344575414018068),(1169,1531292598487392285),(1170,1135011022027219100),(1174,100617461948569),(1175,108202698242201285109932073),(1177,2048231),(1178,14631305280),(1180,106115489988767),(1182,14631485526),(1188,4464580457792821968904),(1191,11437373172956055117849),(1193,1892542),(1195,12101532526851584761881),(1196,10330505466592283009044),(1198,253),(1200,11437229051169768464409),(1204,207264116547604),(1207,9261373541367982907558),(1210,19647073881740212246355976),(1216,7895918079571503816727),(1217,11437274089915626545177),(1224,2072826),(1225,36573843357957120254713887),(1234,99517748977797),(1236,227054990180374),(1241,3088695),(1245,1556655),(1249,1387141674270367764),(1252,11437260579116945760281),(1253,11437445230550093045801),(1255,136905574121687),(1256,93091900179186579986096153),(1257,1062977069636681860),(1263,20871848040),(1264,11474370266987869519910),(1265,10330316306611035054088),(1271,1878047778421514265),(1281,1010196854899861889354893475906),(1285,732948758678933967724783665156),(1299,100617462055062),(1301,10201563160),(1311,100617462005910),(1321,1892550),(1322,119688268305299409180672066)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2612836 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x19841ad82b1043d 0xacc06f873f028e 0x8a40c1870c81bf 0x1abc28f805310ee) (w 0xf7c0a4405385f2 0x10a4229845504c6 0xfd422c86ef085a 0x12fc0cf81a11246)) (q (w 0xbbc35482a30462 0x1b3c054805306fa 0x158440e884d0082 0x11a4341867b0cf2) (w 0xbc39f87c104a2 0xd5c2fb84ff03a6 0x1f0c06f876d0f3e 0x89c49e40418f2a))) (q (q (w 0x1bbc1a7870c80a7 0x1db413e820712c2 0x22a40b540df8d9e 0x10443db40e584ba) (w 0x1f242a387810082 0x91c017404192ba 0x39406f837d0293 0x6fc2f585c10ac2)) (q (w 0x14c128876d0d06 0x254c3e086cf0e7e 0x1eac23386a880a7 0x9f4177826302ea) (w 0x17dc017837d0eda 0x129c029812504f2 0x14e26689530f82 0x1f0444d89b304a1)))) (q (q (q (w 0x37e3b6873f01b6 0x1eac23381970d5d 0x35c06f81470f82 0xd5c1ae876d0e1a) (w 0x1b3c029833506b6 0x1f242a387810082 0x90c284404192ba 0x10fc23780d480a7)) (q (w 0x226044802e81bf 0x3963e480290f7d 0x49626584c50259 0x4b603485dd0365) (w 0x1ea420581330f55 0x2a44b44133881e 0x1bbc00486ec828f 0x6563cf802e82eb))) (q (q (w 0xee01e803b0589 0x74e3e080090f71 0x9c417c826311e9 0x5660ac86d88447) (w 0x2472113c4150d99 0xfe204cc29f0132 0x8c621880a30316 0xaba11ec8910015)) (q (w 0x1c0a121c28d0176 0xe9c46742479126 0x26c3c98435086e 0x9f4159804301a6) (w 0x10b41ca883a8137 0x26e040809b0bca 0x952069c0dd1301 0x10c4059424981ae))))) (q (q (q (q (w 0x6143f340b38146 0x86e007821a84ab 0x49a12bc2ef0701 0x22c201855502ce) (w 0x2942c882110342 0xacc02185c70b96 0xafc0dc894f0fca 0x22e13e80dd0bc6)) (q (w 0x296050812b00d1 0x9f4034814d0115 0x49e0c581ea8117 0x4ae4ae88cb0051) (w 0x536232815f0c71 0xefa0afc0d9032d 0x254c3a08167874a 0x18740af86fd06ba))) (q (q (w 0x102439f85090d02 0xa4c34f88c10e8e 0x57e1f788090d7e 0xa5c06d824f12a5) (w 0x1d1c0af8639029a 0x65a06dc73b1182 0x2a4114414d81ae 0x534399879f005e)) (q (w 0x58c39d80550306 0x1cf4004873f0582 0x1a7c06d88c10e8e 0x5343d386fc829b) (w 0x36c39e80090e7e 0x1afa0a6c8c10e8e 0x2439f814d081a 0x23043a380db0e7a)))) (q (q (q (w 0x1d1c0f485470e6a 0x2fc01740db9182 0x536146802e817f 0x5520afc4c51211) (w 0xc9401741b986d2 0x69e0d3802e83d3 0xba0f5c2a9005d 0xb340174211855a)) (q (w 0x93e18c802e8453 0xba061c0c3005d 0xa9c017425d855e 0x996277802e84c7) (w 0xba05bc0b7005d 0x2ec01740b5816a 0x306060802e8177 0xba064c0c9005d))) (q (q (w 0x13c4017427189ca 0x6ae0d5802e851b 0xcca144c289005d 0xa2c0174293852a) (w 0xa7e189802e8517 0xba0d6c1ad005d 0xa540da41b18362 0xa9e442802e836b)) (q (w 0xba122c245005d 0xa5404942a990be 0xab6496802e8127 0xba157c8fb005d) (w 0x243401742b1944e 0xa5614a8924856b 0xba15cc2f5005d 0xf4c01742bf934a)))))) (q (q (q (q (q (w 0xb3630c802e8593 0xba0a9c153005d 0x28fc017415d82ba 0x16e02d802e85a3) (w 0xba053c0a7005d 0x18c0174007800e 0x3d607a802e80c7 0xba043c087005d)) (q (w 0x76401741d783ae 0xc6018802e83b3 0xba048c091005d 0x19f401740d581aa) (w 0x55e0ab802e85ab 0xba121c243005d 0x1043e3402f81be 0x1ef447787b881bf))) (q (q (w 0xb6e0cf82a285af 0x9720d9c0550365 0x1e2214fc28b053e 0x25643d9404d809a) (w 0xaec25f892e85cb 0x19e42f582bb909a 0x30413142e78d06 0x13f428e853a85d3)) (q (w 0xa64ae802885db 0x1ea173c1bf05cd 0xb9c42683350442 0x5d437b42e78cf2) (w 0xd5c13f829882eb 0xa66004877504ff 0x1f1a178c8410221 0x1f1a14cc299081a)))) (q (q (q (w 0x23043e342f3882a 0xbee0ae81c485eb 0xbd217ec04105e5 0x34c3b642f58082) (w 0x91c37241e183c2 0xf9c10d4247926a 0x3740f1421b87d2 0x12640d884448603)) (q (w 0x2ee05d82108607 0x6dc0df82970f9d 0xc260d8825c852f 0x4820bfc0a902fd) (w 0x62c03e4121815a 0x1f601484310146 0x28e28488331049 0xca185c0b10f51))) (q (q (w 0x1ea019c68911de 0xd043fc407b874a 0xc4623386ca861b 0x1db2003c00701b5) (w 0x36a189c76b0012 0x2a417841ad835a 0x7f60fe80da85e3 0xc5605a814d0421)) (q (w 0x4ac02b88870c6d 0x17602e80da862f 0x36a18cc1bf0b7d 0x7e406d431b88fa) (w 0xc7633080da83f3 0x91211bc277046d 0x91614482c70392 0x11218fc5470dad))))) (q (q (q (q (w 0x20842668465002a 0xa2400486d704e2 0x561b486d309fe 0x54366840f063d) (w 0x1af40ac81010d9e 0x5627f83690452 0x5435d81870d2d 0xb0c1228174802b)) (q (w 0x474154807f01f2 0x6ac0a9805f05d2 0x1fe27f82890182 0x30633a81870e0d) (w 0x18c138828d02e9 0x103427f82290122 0x1fc06080f1016a 0x1a6a018c031055a))) (q (q (w 0xab4018818d0302 0x2438a4031802a 0x104420a870d0e16 0x540c082ad081a) (w 0x1fe20880f680c7 0x1fa048c2fb0029 0x244043800902ba 0x1fe00a8119082a)) (q (w 0x30c206841502e9 0x76c01e811d017e 0x18c03f82b505a2 0x5627f80150062) (w 0x69c29f84c5054d 0x91416381c9014e 0xc61b484ff0512 0x13fc14480450999)))) (q (q (q (w 0x54120803106d2 0x560448015024e 0x1abc35a80090d59 0x1c540c286d68063) (w 0x1bdc0c586d6808b 0x1fe4ef89c880c7 0x4f403cc07901b5 0x23bc3b7834701b2)) (q (w 0x103c361876d0ed6 0x24620a840b0ed2 0x1a8a05ac0470509 0x1db43b480d9032e) (w 0xc4c20886c3016a 0x195a048c0910eea 0xa3412140c192ba 0x3de46680288187))) (q (q (w 0x41a07cc4ff0371 0x1654014410189fa 0x4661578826820f 0xa2093c35f025d) (w 0x26c01440b38166 0x4be13980da8137 0x36a09ec27501b5 0x9b406d4153834e)) (q (w 0x63613c80da8317 0x36a0cbc47b01b5 0x9bc06d41a788e6 0x17e02f80da8357) (w 0x36a0dcc1ef01b5 0x72c06d41c98392 0x7360e680da8397 0x36a0e8c1d101b5))))))) (q (q (q (q (q (q (w 0x6bc06d41a98352 0x76e0f680da835f 0x36a0e7c1cf01b5 0x7ec06d41ed83ea) (w 0x36e0fb80da83df 0x19520dac1df0369 0x9ac4a48015032a 0x3340e2865f00b2)) (q (w 0x194428486830b1a 0xe34430864f0f46 0x65c23c83fd071e 0x414430419588ca) (w 0x654206838f071a 0x7162a380c0832b 0x4a0efc4790f46 0x19440608205069e))) (q (q (w 0x77c32a81a30cb6 0x14243418561032a 0xadc23c87a308ca 0x10240ca838f071a) (w 0x1f841048052832b 0x13b4132865113a2 0x67410b8173088e 0x18a40df823302d6)) (q (w 0x17ac02c838b0722 0x213434185610b82 0x5ae06085090cf2 0x197c0b582b70cb5) (w 0x1c1c0ca838f071a 0xa8432e864f081a 0x9940d6844682d7 0x126411d812482e7)))) (q (q (q (w 0x4c32a8447088a 0xbbc18382ff033a 0x9f405486a90146 0x197c204865b0ca2) (w 0x5ac0b9840d056e 0xe34060838b0722 0x4e3838195071e 0x119c051ca530cb9)) (q (w 0x4e009838d0c9e 0x65400984f70f45 0x218420681048027 0x151c3d14105829e) (w 0x65413280c1139e 0x4940d18654824b 0x5ae11781b4824b 0x77e2708553088e))) (q (q (w 0x56c1c7838d0209 0x10a41d1848083eb 0x1d140f38147085a 0x6743288957047e) (w 0x85424c84450236 0x1641e783830c52 0x187434185610b82 0x77c3d182510d02)) (q (w 0x7d406083910716 0x46e0ca81250026 0x46e08d840d0cbd 0x496223816b0881) (w 0x28e1c6811b0145 0xe2c08281a902c1 0x56c0ca838f071a 0x11b405140138026))))) (q (q (q (q (w 0x1e8a009c64f0026 0x4e00980a38816 0x1962082c19702e5 0x46e32880090026) (w 0x10543d141478822 0x11e40ef4147828e 0xd544a7865a82b7 0x19640a3865f066a)) (q (w 0x12d4224416b8026 0x63413b8125036a 0x111c2598448824b 0xdf417782a3033a) (w 0x15840b584ed024a 0x19541c8838b0bd6 0x49620787a3038a 0x119c1ae89530cb9))) (q (q (w 0x195409286830a12 0x193c20787a3038a 0x119c023865c824b 0x5ae009864f0a12) (w 0x163408881830ce9 0x1c1c06c816b0d06 0x1e8c0098659024a 0x4460a3865f081e)) (q (w 0xe2c276838f07f5 0x962088c111012e 0xe94463865b04ae 0x4c32c818d0266) (w 0x51c32f81110ca2 0x19d2092c8ef0cba 0x19640548301031e 0x44432882ff0026)))) (q (q (q (w 0x94c06081470cbe 0x46a009c1250caa 0x56c00941118222 0xe441c581110f46) (w 0x197c05882528027 0x23bc32e864f028e 0x4c1c8838b020a 0x28c32c41058f46)) (q (w 0x4c0d140a3820a 0x28c06085470caa 0x4f40d480da8147 0x1f4c47787ca8183) (w 0x4f40d5821281b7 0x6e41c280a2820b 0x12088c05f00ba 0x23c0fc4005818e))) (q (q (w 0xc6c285408f83fa 0x41e0c08106818f 0xb14165814503dd 0xb140e482128237) (w 0x49616e862f051e 0xb320a2c13d03f9 0x6bc0fc4147835a 0x5ae17b81c082b7)) (q (w 0x5da08dc11b03f1 0x2074090417389fa 0x5de25382ec8243 0x87a0c0c96904a1) (w 0x54c0fe419582a6 0xf60e5803d0426 0x6561bc819504c5 0x27a0d5c4d50275)))))) (q (q (q (q (q (w 0x4ea04fc1a7039a 0x264426a8441005a 0xb60cb84e7092e 0xfac02a818f0471) (w 0x1b64284801f0d6e 0x151c3da824b081a 0x91a09dc95d09fa 0x45c0c1893507d6)) (q (w 0x163435280550366 0x119c05485090d06 0x13740158210822f 0x9940d880d50606) (w 0x129c25782eb0426 0x24d41f582ed00ce 0x1e0c20686c5022e 0x13f409d877f0efa))) (q (q (w 0x3942a3800c822f 0x45e4ae8507022e 0x104408b413b8812 0x187409a83be822f) (w 0x1041d285090d02 0x25742a387d10276 0x151c3da824b1456 0x1a9209ac11712ba)) (q (w 0x1a0430e83bf00aa 0xe9408b86c50a12 0x1e0c233813b0082 0x7a08bc1350efa) (w 0x151c08b895d059e 0x7c1678934803f 0x8c030401f822e 0x2a414e89c28047)))) (q (q (q (w 0x1ddc03f871680c3 0xdfc00f407f8db2 0xd74206807e822f 0x3941258117066a) (w 0x1fe00f818d12ba 0x2c008800f0025 0x4d618e801e822f 0xecc257803f0181)) (q (w 0x33408b82ed0e4e 0x6dc34185eb057a 0x1b0c13e80530a12 0x4d410f8163066a) (w 0x19ea01fc01f081a 0x12642848445015e 0x1dac08681970352 0x212c030870a80a7))) (q (q (w 0x19ec2f58561103a 0x14c13e85090d06 0xcd403f840d007e 0x4d410f816306ba) (w 0x264c385403f803e 0xfc02083130012 0xcd410f835d02c6 0x60201fc01f026a)) (q (w 0x9dc1b886e30862 0x4343b782c10416 0x7c4ae87770ed6 0x14fc28e811680a7) (w 0x35c387406189fa 0xd744e582bd0da2 0x1a0c2f58061066a 0x1034029827d0a12))))) (q (q (q (q (w 0x14e01f88f9003e 0x1f4436882070de1 0x1ea41d282e680c3 0x74c18980090a12) (w 0xfc47c80530082 0xfc0d1801e807f 0x1e72029c409007f 0x36425f821d00d2)) (q (w 0x1c640db80cd03c2 0x24c24e890b1352 0x45c10d8067099a 0x1b0c3b4876f074a) (w 0x213434185610eee 0x104402085090cf2 0x1fe029895d007e 0xbbc14982151239))) (q (q (w 0x7fc038821d026e 0x8944d487f90326 0x13a413e86cb074a 0xa9437540718fca) (w 0x1c410c87b5040e 0x19e400f818d12ba 0x19c34185610bd6 0x133424e89bb0436)) (q (w 0xa940304071822e 0x6344ae89bb00e2 0x1fc3418561003e 0x14c02080430a12) (w 0x1aaa038c03f0822 0x37405081e30312 0x1fe183831108ce 0x37405280550d61)))) (q (q (q (w 0x7403f87ad0da2 0xa1413e89bb054a 0x1040c680710496 0x7c01f841100a6) (w 0x2441a3401d92ba 0x1a0c2f588fd129e 0xcd402980410a12 0x1ac2e54071803e)) (q (w 0xf6c0b8816f0ece 0xbdc295852d0306 0x2643d787090d56 0x23c2035c31108ce) (w 0x1b4438786b100aa 0x1dc03540558f5a 0x60c08a816f0096 0xc4423387090d56))) (q (q (w 0x166c033811f00aa 0x86c1c9883f0b16 0x17942f485eb022e 0x6a424c87f7088a) (w 0x2d4125827d03fe 0xd7410a807108ca 0x10c00e8335043e 0x257400f803f0822)) (q (w 0x7b200ec0530082 0x3240518197007a 0x93c0a981950186 0x7409a821f06a2) (w 0x7601f801f031a 0x1da43b7805902cd 0x1424340861d0d86 0x23e4020803f0822)))))))) (q (q (q (q (q (q (q (w 0x1b2a01ec053003a 0x1c3a025c6d100f6 0x184045821d0682 0x253c3e887cb0f5a) (w 0x133424e804b03e2 0x1a0c2b085eb12ba 0x10442848679109a 0xc34045404b91f2)) (q (w 0xf4025811680ab 0x740298041007e 0xf42088070807b 0x68c00e88f9007e) (w 0x2c051401d803e 0x72005c011001e 0x3e00f827f0556 0x135426d823d0025))) (q (q (w 0x75412d80ff00e6 0x140c04a82a5094a 0x17c009401186aa 0x76148801380ba) (w 0x7e0e7810302ad 0xf60cb83030201 0x224201fc1550015 0x892020c51d07d6)) (q (w 0x274a025c3350442 0x54c0a240538932 0xdfc0c5824c80c3 0x84c145821080cf) (w 0x6b4132809f01de 0x1ae0d3843f005e 0x8343cc407189f6 0xb3c0d384a30172)))) (q (q (q (w 0x9940f4830880e7 0x1ee145852080ef 0x31a03fc4fd007d 0x83c222408b89c2) (w 0x24609e84990352 0x102c049c4090f79 0x106020800a812b 0xdd404cc33500fd)) (q (w 0x9a44ae87db05fe 0x1ad40bf858b0bf6 0x65c0b040a58f66 0x4fc4f7819d0726) (w 0x3b40a787db05fe 0x161c05280cb0eea 0x1ecc35a81f302fe 0x1c5402286d70152))) (q (q (w 0x103420580950082 0x161c41f8120812b 0x1ef421882e50fb6 0x1b5c05080630812) (w 0x29620580950dee 0x1ef4218802d0fb5 0x25437b80a50812 0xb6a016c40d0816)) (q (w 0xe5c0274095860a 0x1bdc2188092809f 0x1fa2049c95d0fb6 0x1c5419a818301ae) (w 0x5cc15286b50eea 0x24c10587bd061e 0x63436b82c10812 0x16f2052c02d0f12))))) (q (q (q (q (w 0x160c0dd8261019e 0x13c1df83a314aa 0x20fc30d809502d6 0x60c17285870b12) (w 0x1f4c35a834f0e2a 0x1b5c05480590f42 0x10243de842d0852 0x11ac4ae87db0126)) (q (w 0xb43c487b3014a 0x103420582ab0f9e 0x13e4908714805b 0x24e35a81f313c5) (w 0x1c5204ac0a9114d 0x104c3de40938126 0xb405080690812 0x1b5c13e895d0fb6))) (q (q (w 0x5cc04a809280d3 0x1bdc20487bd0152 0x1e2436b802d00d2 0x1dd41ab807e80d3) (w 0x1ad2034c78900d2 0x2a42af858702fe 0x1a401684090f7a 0xb92016c7b30dae)) (q (w 0x1740ee4069914e 0xb203fc1ed03fa 0xa643de402d881a 0xb6205802c8127) (w 0x2560f6829b03f9 0x1ad40f98189021d 0xdbc062804c814b 0x13601687c701b2)))) (q (q (q (w 0x292054c86d0225 0x1ecc3e380a5818a 0x2be36b80a1005a 0x63405781430ded) (w 0xb43e386d70162 0x1a22057c35d0f66 0x2bc05ac77501f2 0x49a057c7890f9e)) (q (w 0x4417c8223000a 0x2ba002c503005a 0x21340a040118556 0x161425f81a1033e) (w 0x6240d9812d027e 0xc1c050846b00b2 0x1f4c3d086f70d6a 0xe944ae87db0dae))) (q (q (w 0x1ecc01687c70f9e 0x1d40bd40af81ce 0x4b413d808d006e 0x1437b86d70d6a) (w 0x1f6c18e8059015e 0xd5406687b312ba 0x1b5c00880dd0eea 0x105c3c4802d0f8e)) (q (w 0x178c02a4005805a 0x13b430d88b28023 0x4540548589012e 0x1ecc1d2821b03e6) (w 0x1c5401687c701b2 0x1ef201bc6d7000a 0x1ecc1d280371142 0xd436b802d0f8e)))))) (q (q (q (q (q (w 0xd636b80050e2a 0xc3c37b80a10149 0x3643e780350eea 0xb43e380050e2a) (w 0xaac3c487b30dae 0xd61b4803e800b 0xc0405a403789fe 0x18c3e386f70142)) (q (w 0xa0417f86d7005a 0x7444b7403f800a 0x128c27d8933034e 0xfc38a804d0f9e) (w 0x18c05083010eea 0xb43d987c70dee 0x1414082ff0dae 0x1ef410e800a809b))) (q (q (w 0x1dd413e80dd05e2 0xbfc36b802d0f8e 0xdc02ac0050502 0x1436b801b009a) (w 0x6a44588444809b 0x1d61d281970932 0x744167820d0fe5 0x53c03a87cf034e)) (q (w 0x178c30d80810eea 0x1ecc29c85850b12 0xb43e380050dae 0x1b5c026871503e6) (w 0xdc00d8054809b 0x6e00286d7007e 0xcd429f851d0d11 0x13fc35a826906ea)))) (q (q (q (w 0x20fc2fd80110eea 0x8042c385850b16 0x13400d8715008a 0xb43d987c70fa6) (w 0x1414082ff0dae 0x4602387ce800b 0x7408d401b850e 0x140c0d381d10596)) (q (w 0x19c097821e803b 0x65c03f403f8252 0xa54149822b0556 0xe041bf82df12ba) (w 0xfc3c48005031a 0x1044002404d8f12 0x774091844480ab 0x65c06081a90932))) (q (q (w 0x2c098815080cf 0x20c033821280eb 0x26c38a819900e6 0x8b437b82ff0fa6) (w 0x1dd413e804d0f66 0x1f1c02a87bd0052 0x65c0ad407f805a 0x1fc04e80f303ba)) (q (w 0x1c54002819900e6 0xa417f87d30136 0x1343d9802d0f8e 0x1ce02a87bd0eea) (w 0x1bdc03980170025 0x1c54002827d045a 0xa417f87d30136 0x1543de8775009a))))) (q (q (q (q (w 0x5e3d9802d0f8e 0xacc00284110125 0x46a039c017009b 0x47446181cf032e) (w 0x5a438a81070dee 0x5c00e87cf09fe 0x1ef40398789000a 0xb43e387b300aa)) (q (w 0x7f409e814e803b 0x743458197035e 0x14a00ec005002e 0x49408882cb03b6) (w 0x17c078829109fe 0x5c02a801d0026 0xe9418c4013800a 0x761ae80e6802f))) (q (q (w 0x1dd413e801b0f65 0x6e009802d0f8e 0x334074801d0e29 0x9f411686f70036) (w 0x1543de80290eea 0x5a00dc02d0f8e 0x15c13487cf08d6 0x1e2400586b5059e)) (q (w 0xb43e387750036 0x13400bc7b30026 0x1c540db806e8037 0x41c18b88e504f6) (w 0x1ef40568431045a 0x1401687c70822 0x1ecc23586f7002e 0x6c3c4801304d2)))) (q (q (q (w 0x1ad43e7895d0fb6 0x4241ba40058556 0xe942358335077e 0xb3c28e87cf0a7e) (w 0x15c13481870d12 0xbfc3d980130f8e 0x1e24016895d0fb6 0xdc38a84ff061e)) (q (w 0x1635a8005002e 0x252009c2f30d9d 0x5e07d82d30416 0x2642002c8c10009) (w 0x5c0ff401b8356 0x3c00240178566 0x6a00ec07b000b 0x6e00281ad032e))) (q (q (w 0x1b5a014c2fd0d9d 0x3c3c4402d801e 0x1362f182ba806f 0x2ea02ac4110059) (w 0x10243e3406f829a 0x140374073801e 0x7f407081ec80df 0x1bc0cb818d03ae)) (q (w 0x1e240028265035a 0x16140e386b480f7 0x1ecc03fc3a51352 0x3c02a807301ba) (w 0x20e15587ce8103 0x3c03d800f0102 0x1f3c1fe804680f7 0x1ec02a80730162))))))) (q (q (q (q (q (q (w 0xea023c00f0f66 0x73c0f681f9034a 0x1e8c03dc1970077 0x6b4003806f05aa) (w 0x11c3ba828904ca 0x802037c005001e 0x2061d280d910da 0x20401ac0350e29)) (q (w 0x1cc02a806f09fe 0x1dd404487cf0f66 0x156002800f008e 0x1dd402a827f0f11) (w 0x11e2078047001e 0x6fc14384bf00c9 0x841de4055874a 0x18542dd805103ce))) (q (q (w 0x28c02f808e8043 0x35426e807680a3 0x11c113405f800a 0x1be00787bc80cb) (w 0x7aa032c04700ca 0x141274073800a 0x236002825c8103 0xa22047c00504c9)) (q (w 0x141454093800a 0x27600281b08137 0x462050c0050291 0x1415c40a5800a) (w 0x2b600282be8153 0x282a057c00502b9 0x1416840b5800a 0x16e002805a8173)))) (q (q (q (w 0x3d2053c005014d 0x1404340bb800a 0x30600280d4810f 0xba044c0050111) (w 0x1405b402f800a 0x30e00282c8816f 0x76205fc005017d 0x1414f40c7800a)) (q (w 0x32e00283028193 0x68a067c0050359 0x1400a40d5800a 0x38600282b0802b) (w 0x1a073c0050629 0x140a34007800a 0x186002806081db 0x7a01ec0050079))) (q (q (w 0x14035401f800a 0x1de002807680d7 0xb2002c00500e1 0x25740ac40718816) (w 0xb8c05d853e81e3 0x41404d807305be 0x39c028805d03fa 0x33c2268047011e)) (q (w 0x273c0164051832e 0x1760288197011e 0x2436b80bb0115 0x65c028805d0d9e) (w 0x1460328047019e 0x33407480750e29 0x1054401846b00aa 0x6fc026405d817e))))) (q (q (q (q (w 0x2d402b86b4809b 0x155c2d6804d0b76 0x6fc0c8812b0156 0x15407180eb074a) (w 0xb84046404d88d6 0x794109805b033a 0x155c001825f042a 0x16ec3168021014a)) (q (w 0xcd419b804b02f2 0x38c38a8199009a 0x15406680eb01d2 0x1f4c0ba846b074a) (w 0x23c02e84151006 0x10c0078013037e 0x3c4028840d008e 0x1054006400380ca))) (q (q (w 0x11c06a840d0006 0x280a009c0710007 0x1ca41f9855b010a 0x64430e80210802) (w 0xcd4333884d0336 0x135421d853f125e 0xb6406580c10726 0x11e40df84f30332)) (q (w 0x15407180eb074a 0x11ac02a81ff08d6 0x1b3c00486d7100a 0x14400186d30026) (w 0xe07880650086 0x4e00784150106 0x4c36888ef0059 0x3c3ed40038006)))) (q (q (q (w 0x5ba009c40b0036 0x1474213806d023e 0x99c00580bd07d6 0x260c141852d06ea) (w 0x70c2cc85e30bf6 0x9244ba85850b16 0x63c020871501ae 0x1ef43e981f30d6a)) (q (w 0x24200dc40b008e 0x65c02381010152 0x5dc005402189fa 0x23c02f80c90426) (w 0x2482005c197019e 0x2c19e80970036 0x42c0108715008a 0x2e20580470f7a))) (q (q (w 0x664029802500cd 0x33c0238101007a 0x18c218804f032e 0x1ef400586f70072) (w 0x10c023844d001e 0x4c20580030216 0x84c00e80328017 0x10fc0178501013e)) (q (w 0x3c00dc08f0f9e 0xa02005c40b0016 0x86205801d801e 0x42c38a804512e9) (w 0x18c2188068804b 0x9402086f70072 0x1ef414b87b300b2 0x102c0058021001e)))))) (q (q (q (q (q (w 0x2e001810b008e 0x11c010c95d01c9 0xce18587b6804b 0x1f3a01ec199014d) (w 0x1ecc06e800500fe 0x1602380790f8e 0x1f1c3d980b10021 0x34c12a870c8023)) (q (w 0x32c015805e8083 0x8c2015c047007a 0xb6437780cb0726 0x11c3db81990056) (w 0x1c3419e8040807b 0x13cc02c81bf007a 0x11e447787ab0f82 0x61446c87e6807b))) (q (q (w 0x1bac01587090f1e 0x6fc01980b100fa 0x62019c0dd008e 0x5b41f983f7085a) (w 0x178c4d481bd01a2 0x1f9c21b8435103a 0x61409c85870b0a 0xac3878201067a)) (q (w 0x1eb402c80b30de2 0x37401980db05ae 0x444778479007a 0x2c0078025000a) (w 0x160018043008e 0x11340f682350129 0x3c3c4801b031a 0x102c00280cf032e)))) (q (q (q (w 0x12744f0889a8017 0x10ec29f853b066a 0x1c54224815f08d6 0x1f3c49c80270f66) (w 0x9dc24c8081046e 0xa5c160809d005e 0x2c007878909fa 0xc023808f0816)) (q (w 0x5f4470400b800a 0xe438a80490862 0x31c00b81fd02ea 0x63401f87c70f7a) (w 0x42c067819700f2 0x5e023895d01ca 0x663c188ef0019 0x65c00b80bb00d5))) (q (q (w 0x4ca00dc047019e 0x11c00680790162 0x2c407e402585ea 0x3c2268025002e) (w 0x2c00282f50006 0x6c4608010802f 0x2c00780170032 0xe0018047000a)) (q (w 0xc00788c10ee9 0x1b3403d80c28007 0x3b400380cf008e 0x4c01040058006) (w 0x39c051400b808e 0xc067808f015e 0x7c009c02d0023 0x4a00bc40b0006))))) (q (q (q (q (w 0x141c00084650076 0xa40018007019e 0x1b5c03d80108003 0x1e40018007019e) (w 0x600280170002 0x65c00786c90f79 0x182002c003008e 0x7c0cb814f0046)) (q (w 0x4085800301da 0x2b405b80a28023 0x4e00180ed0126 0x13540b288d50e29) (w 0x1ecc07788e5122a 0x18b42cb87e50296 0x5d421880f70c6e 0x1f3c0cb803b0026))) (q (q (w 0x224023808f0f8e 0x25c00382ef019e 0x2c001801501da 0x4002800f0022) (w 0x7240f6400180f2 0x1e4006818d0142 0x1c0678047032e 0x600880010006)) (q (w 0x102c002c04700dd 0x3c13486b4800f 0x1dc01c400b8002 0x360018093012e) (w 0x20742fd829d06e9 0x2c17285870b16 0x1b5c000801d002a 0xc206814f001a)))) (q (q (q (w 0x102c04c8007001e 0x11941348316800f 0x1bdc02980310f66 0x25c05f81b7013a) (w 0x1a2c04380b901c2 0x1400486d7015e 0xc0038029008e 0x80a002c8c10002)) (q (w 0x1f3c06c87b3018a 0xc04480df001e 0x231c0008005000e 0x13fc01a40018006) (w 0x231c0008003001e 0x35401b40018006 0x188c70002 0x0))) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h41 h44 h58 h59 h64 h80 h81 h92 h110 h111 h112 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u108 := (R (R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112) u128 128)
  have u104 := (R (R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112) u128 128)
  have u40 := (R u104 Z2011 104)
  have u103 := (R u120 (R u112 (R u104 Z2045 104) 112) 120)
  have u102 := (R u120 (R u112 (R u104 Z2051 104) 112) 120)
  have u100 := (R u120 (R u112 (R u104 Z2054 104) 112) 120)
  have u72 := (R u120 (R u112 (R u104 Z2057 104) 112) 120)
  have good : Claims4 f s2612836 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1046 21),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3632⟩,⟨(R u1 Z408 1),(R u57 Z1245 57),Z2700,Z3863⟩,⟨Z557,Z1514,(R u121 Z3039 121),Z3965⟩,⟨Z780,(R (R (R Z1658 u80 80) u92 92) u128 128),Z3427,Z4069⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1083 21),(R u37 Z2291 37),Z3663⟩,⟨Z471,(R (R Z1312 u28 28) u58 58),(R (R Z2830 u56 56) u63 63),(R Z3901 u72 72)⟩,⟨Z619,Z1541,(R u121 Z3150 121),Z3990⟩,⟨Z897,Z1770,Z3471,Z4097⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1141 21),(R u114 Z2588 114),Z3724⟩,⟨Z499,(R (R Z1366 u28 28) u59 59),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3923⟩,⟨Z681,Z1565,(R (R u127 (R Z3261 u111 111) 127) u128 128),Z4027⟩,⟨Z946,(R (R Z1844 u40 40) u44 44),Z3515,Z4126⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z1188,Z2645,Z3784⟩,⟨Z525,(R u85 Z1481 85),(R u121 (R u114 Z2974 114) 121),Z3944⟩,⟨Z735,(R u127 Z1592 127),Z3339,Z4048⟩,⟨Z992,(R u37 Z1971 37),Z3570,Z992⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 (R Z1059 u5 5) 21),(R u112 (R u108 Z2250 108) 112),Z3641⟩,⟨(R u65 Z434 65),(R u121 Z1265 121),(R u37 (R u21 Z2720 21) 37),Z3870⟩,⟨Z564,Z1520,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R Z3969 u100 100)⟩,⟨Z788,(R u37 (R u1 Z1678 1) 37),Z3436,Z4076⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1105 85),Z2335,Z3670⟩,⟨Z475,(R Z1336 u92 92),(R u127 Z2850 127),(R Z3905 u72 72)⟩,⟨(R Z643 u5 5),Z1545,Z3168,Z4003⟩,⟨(R u114 Z922 114),Z1782,Z3491,(R Z4103 u100 100)⟩⟩,⟨⟨Z141,(R u85 Z1156 85),(R u114 Z2592 114),Z3749⟩,⟨Z505,(R Z1390 u92 92),(R u121 Z2933 121),Z3927⟩,⟨Z692,(R Z1577 u63 63),(R u64 (R (R (R Z3288 u48 48) u56 56) u63 63) 64),Z4032⟩,⟨Z967,(R u37 Z1879 37),Z3522,Z4131⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z1199,Z2656,Z3813⟩,⟨Z531,(R u85 Z1490 85),(R u121 Z2978 121),Z3948⟩,⟨Z741,(R u127 Z1598 127),Z3372,(R Z4053 u100 100)⟩,⟨(R Z1014 u28 28),(R u121 Z2100 121),Z3578,(R Z1014 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1068 85),(R u112 (R u108 Z2262 108) 112),Z3647⟩,⟨(R u65 Z447 65),(R u121 Z1277 121),(R u101 (R u85 Z2746 85) 101),Z3875⟩,⟨(R (R Z588 u28 28) u44 44),Z1530,(R u57 Z3112 57),Z3975⟩,⟨(R Z800 u48 48),(R u101 (R u65 Z1704 65) 101),Z3447,Z4081⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1110 85),Z2348,Z3710⟩,⟨Z480,(R Z1340 u92 92),(R u120 Z2892 120),(R Z3911 u72 72)⟩,⟨Z648,Z1550,(R (R Z3205 u110 110) u128 128),Z4017⟩,⟨(R u114 Z927 114),(R (R Z1813 u100 100) u103 103),Z3500,(R Z4109 u100 100)⟩⟩,⟨⟨Z157,(R u85 Z1167 85),(R Z2615 u59 59),Z3756⟩,⟨Z515,(R u21 Z1449 21),(R u121 Z2937 121),Z3933⟩,⟨(R (R Z719 u80 80) u110 110),(R u127 Z1583 127),Z3321,Z4037⟩,⟨Z971,(R u101 Z1901 101),Z3534,Z4152⟩⟩,⟨⟨(R Z326 u5 5),(R u120 Z1217 120),(R u114 Z2675 114),Z3830⟩,⟨Z541,Z1501,(R u121 Z2982 121),Z3954⟩,⟨Z747,(R u64 Z1621 64),Z3401,Z4059⟩,⟨Z1028,Z2135,Z3609,Z1028⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1078 21),Z2276,Z3654⟩,⟨Z462,Z1296,(R u120 (R u114 Z2792 114) 120),(R Z3896 u72 72)⟩,⟨(R u108 Z595 108),Z1537,(R u121 Z3137 121),Z3981⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1735 u50 50),Z3460,Z4089⟩⟩,⟨⟨(R u1 Z104 1),Z1129,(R (R Z2406 u48 48) u63 63),Z3716⟩,⟨Z492,Z1358,(R (R u120 Z2907 120) u128 128),Z3918⟩,⟨(R Z665 u69 69),Z1556,(R (R Z3210 u110 110) u128 128),Z4021⟩,⟨Z941,(R (R Z1839 u40 40) u44 44),Z3506,Z4117⟩⟩,⟨⟨Z161,(R u85 Z1171 85),Z2630,Z3767⟩,⟨Z519,(R u21 Z1462 21),(R u121 Z2941 121),Z3938⟩,⟨(R (R Z723 u80 80) u110 110),Z1587,Z3326,Z4043⟩,⟨(R Z983 u81 81),(R u37 Z1912 37),Z3560,Z4159⟩⟩,⟨⟨Z370,(R u120 Z1226 120),(R u120 (R u114 Z2684 114) 120),Z3858⟩,⟨Z548,Z1510,(R u121 Z3029 121),Z3959⟩,⟨(R (R Z773 u80 80) u111 111),(R (R Z1654 u92 92) u128 128),Z3415,Z4065⟩,⟨(R Z1039 u92 92),(R (R Z2143 u44 44) u58 58),Z3616,(R Z1039 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1048 21),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3635⟩,⟨(R u1 Z414 1),(R u57 Z1248 57),(R u37 (R u21 Z2710 21) 37),Z3864⟩,⟨Z558,Z1517,(R u121 Z3040 121),Z3966⟩,⟨Z782,Z1659,Z3428,Z4072⟩⟩,⟨⟨(R u65 Z63 65),Z1102,(R u37 Z2296 37),Z3665⟩,⟨Z472,(R (R Z1314 u28 28) u58 58),(R u127 (R u120 Z2837 120) 127),(R Z3902 u72 72)⟩,⟨Z621,Z1542,Z3158,(R Z3993 u100 100)⟩,⟨(R Z906 u50 50),Z1771,Z3475,Z4098⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1143 21),(R u114 Z2589 114),Z3742⟩,⟨Z501,Z1384,(R u121 Z2930 121),Z3924⟩,⟨Z684,Z1570,(R (R u127 (R Z3262 u111 111) 127) u128 128),Z4028⟩,⟨Z954,(R u37 Z1873 37),Z3517,Z4127⟩⟩,⟨⟨(R Z270 u5 5),Z1193,Z2646,Z3786⟩,⟨Z528,(R u85 Z1482 85),(R u121 Z2975 121),Z3945⟩,⟨Z736,(R u127 Z1595 127),Z3341,Z4050⟩,⟨Z1001,(R u37 Z1972 37),Z3572,Z1001⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1060 85),(R u112 (R u108 Z2255 108) 112),Z3642⟩,⟨(R u65 Z437 65),(R u121 Z1268 121),(R u101 (R u85 Z2736 85) 101),Z3871⟩,⟨Z565,Z1524,(R (R Z3100 u92 92) u128 128),Z3970⟩,⟨Z789,(R u101 (R u65 Z1692 65) 101),Z3437,Z4077⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1107 85),Z2336,Z3679⟩,⟨Z477,(R Z1337 u92 92),(R u120 (R u104 Z2888 104) 120),(R (R Z3906 u72 72) u100 100)⟩,⟨(R Z644 u5 5),Z1546,(R u64 Z3173 64),Z4006⟩,⟨Z923,Z1785,Z3493,(R Z4104 u100 100)⟩⟩,⟨⟨Z146,(R u85 Z1157 85),(R u114 Z2593 114),Z3752⟩,⟨Z507,(R Z1391 u92 92),(R u121 Z2934 121),(R Z3928 u100 100)⟩,⟨Z694,(R Z1578 u63 63),Z3317,Z4034⟩,⟨Z968,(R u37 Z1885 37),Z3524,Z4148⟩⟩,⟨⟨Z308,(R Z1206 u56 56),Z2657,Z3817⟩,⟨Z532,(R u85 Z1493 85),(R u121 Z2979 121),(R Z3949 u100 100)⟩,⟨Z742,(R u127 Z1599 127),Z3375,Z4054⟩,⟨(R Z1015 u28 28),(R u121 Z2102 121),Z3579,(R Z1015 u28 28)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u108 Z2265 108),Z3651⟩,⟨(R u65 Z449 65),(R Z1282 u81 81),Z2753,Z3881⟩,⟨(R (R Z589 u28 28) u44 44),Z1532,(R u57 Z3124 57),Z3976⟩,⟨(R Z803 u48 48),Z1712,Z3449,Z4082⟩⟩,⟨⟨(R u1 Z101 1),(R u85 Z1111 85),(R Z2353 u48 48),Z3712⟩,⟨Z486,Z1341,(R u120 (R u104 Z2897 104) 120),(R Z3913 u72 72)⟩,⟨Z651,Z1551,(R Z3206 u128 128),Z4018⟩,⟨(R u114 Z929 114),(R (R Z1814 u100 100) u103 103),Z3501,(R Z4111 u100 100)⟩⟩,⟨⟨Z158,(R u85 Z1168 85),(R Z2616 u59 59),Z3757⟩,⟨Z516,(R u21 Z1452 21),(R u121 Z2938 121),Z3934⟩,⟨(R (R Z720 u80 80) u110 110),Z1584,Z3322,(R Z4038 u100 100)⟩,⟨Z972,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),Z3543,Z4156⟩⟩,⟨⟨Z343,Z1219,(R u114 Z2677 114),Z3833⟩,⟨Z543,Z1503,(R u127 (R u121 Z3026 121) 127),Z3955⟩,⟨Z748,(R u64 Z1626 64),Z3408,Z4060⟩,⟨(R Z1036 u92 92),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3610,(R Z1036 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u21 Z1080 21),(R u37 Z2278 37),Z3656⟩,⟨Z463,Z1305,(R u114 Z2797 114),(R Z3897 u72 72)⟩,⟨(R u108 Z600 108),Z1538,(R u121 Z3138 121),Z3983⟩,⟨(R u21 (R u1 Z849 1) 21),(R u114 Z1758 114),Z3465,Z4090⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1130 21),Z2488,Z3718⟩,⟨Z495,(R (R Z1363 u28 28) u59 59),(R u57 Z2923 57),Z3919⟩,⟨(R Z670 u69 69),Z1558,(R (R u127 (R Z3258 u111 111) 127) u128 128),(R Z4022 u100 100)⟩,⟨Z943,(R (R Z1840 u40 40) u44 44),Z3508,Z4119⟩⟩,⟨⟨Z163,Z1180,Z2641,Z3769⟩,⟨Z520,(R u21 Z1464 21),(R u121 Z2942 121),Z3940⟩,⟨Z724,(R u127 Z1588 127),Z3327,Z4044⟩,⟨(R Z985 u81 81),(R Z1931 u40 40),Z3563,Z4165⟩⟩,⟨⟨(R Z375 u40 40),Z1235,(R u120 (R u114 Z2686 114) 120),Z3859⟩,⟨Z550,Z1511,(R u127 (R u121 Z3036 121) 127),Z3961⟩,⟨(R (R Z775 u80 80) u111 111),(R (R (R Z1655 u80 80) u92 92) u128 128),Z3417,Z4066⟩,⟨(R Z1040 u92 92),(R Z2168 u110 110),Z3618,(R Z1040 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1050 21),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3637⟩,⟨(R u1 Z420 1),(R u57 Z1251 57),(R u37 (R u21 Z2716 21) 37),Z3866⟩,⟨Z559,Z1518,(R u121 Z3041 121),Z3967⟩,⟨Z783,(R u37 (R u1 Z1666 1) 37),Z3432,Z4073⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1103 85),(R u101 Z2322 101),Z3666⟩,⟨Z473,Z1331,(R u120 Z2839 120),(R Z3903 u72 72)⟩,⟨Z622,Z1543,(R u64 Z3161 64),Z3995⟩,⟨(R Z908 u50 50),Z1773,Z3488,Z4099⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1144 21),(R u114 Z2590 114),Z3745⟩,⟨Z502,(R Z1388 u92 92),(R u121 Z2931 121),Z3925⟩,⟨Z689,(R Z1575 u63 63),(R u127 (R Z3263 u111 111) 127),Z4029⟩,⟨Z959,(R u37 Z1875 37),Z3519,Z4128⟩⟩,⟨⟨(R Z272 u5 5),Z1194,Z2647,Z3789⟩,⟨Z529,(R u85 Z1487 85),(R u121 Z2976 121),Z3946⟩,⟨Z737,Z1596,Z3351,Z4051⟩,⟨(R Z1011 u28 28),(R u37 Z1973 37),Z3574,(R Z1011 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1064 85),(R u112 (R u108 Z2256 108) 112),Z3644⟩,⟨(R u65 Z441 65),(R u121 Z1271 121),(R u101 (R u85 Z2742 85) 101),Z3872⟩,⟨Z576,Z1527,Z3105,Z3971⟩,⟨Z791,(R u101 (R u65 Z1698 65) 101),Z3439,(R Z4079 u100 100)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1108 85),Z2346,Z3707⟩,⟨Z478,(R Z1338 u92 92),(R u120 Z2889 120),(R Z3907 u72 72)⟩,⟨Z645,Z1547,(R u64 Z3174 64),Z4011⟩,⟨(R u114 Z924 114),Z1788,Z3495,(R Z4107 u100 100)⟩⟩,⟨⟨Z151,(R u85 Z1159 85),Z2594,Z3754⟩,⟨Z512,(R Z1392 u92 92),(R u121 Z2935 121),Z3929⟩,⟨Z695,Z1580,Z3318,Z4035⟩,⟨Z969,(R u37 (R Z1888 u5 5) 37),Z3525,Z4149⟩⟩,⟨⟨Z309,Z1213,Z2667,Z3823⟩,⟨Z533,Z1496,(R u121 (R u114 Z2980 114) 121),Z3950⟩,⟨Z744,Z1600,Z3385,Z4055⟩,⟨Z1018,(R u121 Z2109 121),Z3598,Z1018⟩⟩⟩,⟨⟨⟨Z35,Z1076,(R u112 (R u108 Z2268 108) 112),Z3652⟩,⟨Z455,Z1288,(R (R Z2776 u50 50) u56 56),Z3892⟩,⟨(R (R Z590 u28 28) u44 44),Z1533,(R Z3129 u63 63),Z3978⟩,⟨(R u21 (R u1 Z836 1) 21),Z1723,Z3454,Z4083⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1112 85),Z2395,Z3713⟩,⟨Z488,Z1353,(R u120 Z2898 120),(R Z3915 u72 72)⟩,⟨Z654,Z1553,(R (R Z3207 u110 110) u128 128),Z4019⟩,⟨(R Z930 u81 81),Z1822,Z3503,(R Z4112 u100 100)⟩⟩,⟨⟨Z159,(R u85 Z1169 85),(R Z2618 u59 59),Z3763⟩,⟨Z517,(R u21 Z1456 21),(R u121 Z2939 121),Z3935⟩,⟨(R (R Z721 u80 80) u110 110),Z1585,Z3323,Z4039⟩,⟨Z980,(R u37 Z1910 37),Z3545,Z4157⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),(R u120 Z1221 120),(R u120 Z2678 120),Z3835⟩,⟨Z544,Z1506,(R u121 Z3027 121),Z3956⟩,⟨(R Z771 u80 80),(R Z1627 u28 28),Z3412,Z4062⟩,⟨(R Z1037 u92 92),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3612,(R Z1037 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1081 21),(R u37 Z2284 37),Z3658⟩,⟨Z466,(R (R Z1310 u28 28) u58 58),Z2806,(R Z3898 u72 72)⟩,⟨(R (R Z612 u80 80) u92 92),Z1539,(R u127 (R u121 Z3143 121) 127),Z3985⟩,⟨Z883,(R (R Z1760 u100 100) u102 102),Z3467,Z4092⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1131 21),(R Z2511 u50 50),Z3721⟩,⟨Z496,(R (R Z1364 u28 28) u59 59),(R u57 Z2925 57),Z3920⟩,⟨Z671,Z1559,(R (R u127 Z3259 127) u128 128),Z4023⟩,⟨Z944,(R Z1842 u44 44),Z3512,Z4121⟩⟩,⟨⟨Z175,Z1182,Z2642,Z3773⟩,⟨Z522,(R u21 Z1467 21),(R u121 Z2943 121),Z3941⟩,⟨Z731,(R u127 Z1589 127),Z3328,Z4045⟩,⟨(R Z988 u81 81),(R u37 Z1969 37),Z3564,(R Z988 u81 81)⟩⟩,⟨⟨(R Z376 u40 40),(R u57 Z1239 57),(R u114 Z2688 114),Z3861⟩,⟨Z555,Z1512,(R u127 (R u121 Z3037 121) 127),Z3963⟩,⟨Z778,(R (R Z1656 u80 80) u128 128),Z3418,(R Z4067 u100 100)⟩,⟨(R Z1041 u92 92),Z2170,Z3619,(R Z1041 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1057 21),(R Z2222 u111 111),Z3639⟩,⟨(R Z429 u41 41),Z1256,(R u37 (R u21 Z2719 21) 37),Z3868⟩,⟨Z560,Z1519,Z3052,Z3968⟩,⟨Z785,(R u37 (R u1 Z1672 1) 37),Z3433,Z4074⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1104 85),(R (R Z2325 u110 110) u111 111),Z3668⟩,⟨Z474,(R Z1335 u92 92),(R u127 (R u120 Z2841 120) 127),(R Z3904 u72 72)⟩,⟨(R Z642 u5 5),Z1544,(R u64 Z3162 64),Z3997⟩,⟨Z920,Z1774,Z3489,Z4100⟩⟩,⟨⟨(R u65 Z130 65),Z1154,(R u114 Z2591 114),Z3746⟩,⟨Z503,(R Z1389 u92 92),(R u121 Z2932 121),Z3926⟩,⟨Z690,(R Z1576 u63 63),(R u64 Z3277 64),Z4031⟩,⟨Z962,(R u37 Z1876 37),Z3521,Z4130⟩⟩,⟨⟨Z290,Z1196,Z2655,Z3791⟩,⟨Z530,(R u85 Z1488 85),(R u121 (R u114 Z2977 114) 121),Z3947⟩,⟨Z740,(R u127 Z1597 127),Z3352,Z4052⟩,⟨(R Z1013 u28 28),(R u121 Z2096 121),Z3577,(R Z1013 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1066 85),(R u112 (R u108 Z2261 108) 112),Z3645⟩,⟨(R u65 Z443 65),(R u121 Z1274 121),(R u101 (R u85 Z2745 85) 101),Z3874⟩,⟨(R Z587 u44 44),Z1529,(R u57 Z3111 57),Z3974⟩,⟨Z794,(R u101 (R u65 Z1703 65) 101),Z3445,(R Z4080 u100 100)⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1109 85),Z2347,Z3708⟩,⟨Z479,Z1339,(R u120 (R u104 Z2891 104) 120),(R Z3908 u72 72)⟩,⟨Z647,Z1548,(R Z3183 u58 58),Z4013⟩,⟨(R u114 Z925 114),Z1811,Z3496,(R Z4108 u100 100)⟩⟩,⟨⟨Z156,(R u85 Z1166 85),Z2610,Z3755⟩,⟨Z513,Z1393,(R u121 Z2936 121),Z3930⟩,⟨(R Z718 u80 80),Z1582,Z3319,Z4036⟩,⟨Z970,(R u101 Z1898 101),Z3528,Z4151⟩⟩,⟨⟨(R Z323 u5 5),(R u120 Z1215 120),(R u120 (R u114 Z2674 114) 120),Z3825⟩,⟨Z539,Z1500,(R u121 (R u114 Z2981 114) 121),Z3951⟩,⟨Z745,Z1606,Z3399,Z4058⟩,⟨Z1025,Z2117,Z3601,Z1025⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1077 21),(R u108 (R Z2273 u100 100) 108),Z3653⟩,⟨Z459,Z1294,(R u120 (R u114 Z2790 114) 120),(R Z3895 u72 72)⟩,⟨(R (R Z591 u28 28) u44 44),Z1536,(R u127 (R u121 Z3132 121) 127),Z3979⟩,⟨(R u21 (R u1 Z842 1) 21),Z1727,Z3458,Z4084⟩⟩,⟨⟨(R u1 Z103 1),Z1128,Z2400,Z3715⟩,⟨Z491,Z1355,(R u120 (R u104 Z2901 104) 120),(R Z3916 u72 72)⟩,⟨Z660,Z1554,(R (R Z3208 u110 110) u128 128),Z4020⟩,⟨Z936,Z1834,Z3505,Z4114⟩⟩,⟨⟨Z160,(R u85 Z1170 85),(R Z2619 u59 59),Z3765⟩,⟨Z518,(R u21 Z1461 21),(R u121 Z2940 121),Z3937⟩,⟨(R Z722 u110 110),(R u127 Z1586 127),Z3325,Z4040⟩,⟨Z982,(R u37 Z1911 37),Z3559,Z4158⟩⟩,⟨⟨Z354,(R u120 Z1223 120),(R u120 Z2680 120),Z3854⟩,⟨Z546,Z1507,(R u121 Z3028 121),Z3958⟩,⟨(R (R Z772 u80 80) u111 111),Z1634,Z3413,Z4063⟩,⟨Z1038,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3613,Z1038⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1082 21),(R u37 Z2290 37),Z3661⟩,⟨Z469,(R (R Z1311 u28 28) u58 58),(R (R Z2827 u56 56) u63 63),(R Z3900 u72 72)⟩,⟨Z618,Z1540,(R u127 (R u121 Z3144 121) 127),Z3987⟩,⟨Z894,Z1765,Z3469,Z4093⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1133 21),(R u121 (R u114 Z2516 114) 121),Z3722⟩,⟨Z497,(R (R Z1365 u28 28) u59 59),(R u57 Z2927 57),Z3922⟩,⟨Z678,Z1561,(R (R u127 (R Z3260 u111 111) 127) u128 128),Z4024⟩,⟨Z945,(R (R Z1843 u40 40) u44 44),Z3514,Z4122⟩⟩,⟨⟨Z181,Z1187,Z2644,Z3774⟩,⟨Z524,(R u85 Z1475 85),(R u121 Z2945 121),Z3943⟩,⟨Z734,Z1591,Z3331,Z4047⟩,⟨Z989,(R u37 Z1970 37),Z3569,Z989⟩⟩,⟨⟨(R Z377 u40 40),(R u57 Z1242 57),(R u120 Z2691 120),Z3862⟩,⟨Z556,Z1513,(R u127 (R u121 Z3038 121) 127),Z3964⟩,⟨Z779,(R (R (R Z1657 u80 80) u92 92) u128 128),Z3424,Z4068⟩,⟨(R u21 Z1044 21),Z2188,Z3620,(R u21 Z1044 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
