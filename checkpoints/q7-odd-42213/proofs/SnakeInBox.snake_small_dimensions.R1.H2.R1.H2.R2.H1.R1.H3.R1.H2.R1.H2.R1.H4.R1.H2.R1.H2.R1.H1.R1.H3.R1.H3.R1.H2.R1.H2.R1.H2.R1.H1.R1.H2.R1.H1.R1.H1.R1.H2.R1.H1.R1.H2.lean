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
private def s2612836 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10200834072) (lf 57349) (lf 57349)) (lf 12148088997) (lf 1614019) (lf 16040714415)) (node (node (lf 110512261243017) (lf 117659019165736) (lf 110512261243017) (lf 110512261243017)) (lf 7315267629) (lf 12175328519692063703106) (lf 13946297033705294348346)) (node (node (lf 99516071190661) (lf 15772319828) (lf 99516071190661) (lf 99516071190661)) (lf 12550856883) (lf 52232641372183) (lf 3260711)) (node (lf 10404369013426501156891) (lf 139101174472891) (lf 1892455) (lf 3539285))) (node (node (node (lf 10000343173) (lf 10469269532) (lf 10000343173) (lf 10000343173)) (lf 88859811120685952352403462) (lf 14295801989) (lf 2023669)) (node (node (lf 96217938927759) (lf 136351522422836) (lf 96217938927759) (lf 96217938927759)) (lf 7449485359) (lf 1712333) (lf 16779231422)) (node (node (lf 47830433718279) (lf 138555109113976) (lf 47830433718279) (lf 47830433718279)) (lf 9002857884217955877012) (lf 14564368585) (lf 3178801)) (node (lf 10478020867438799912972) (lf 9298023808194401697948) (lf 66527500755017) (lf 3359079))) (node (node (node (lf 11208302727) (lf 92369580261406) (lf 11208302727) (lf 11208302727)) (lf 57727112241161) (lf 127008023044231) (lf 16980582645)) (node (node (lf 3422724115) (lf 116561118134336) (lf 3422724115) (lf 3422724115)) (lf 35737416622121) (lf 16040714439) (lf 3547567)) (node (lf 118207768879239) (lf 1107989974220062870) (lf 2056411) (lf 3277119)) (node (lf 86441664369572614550798350) (lf 12953575611) (lf 15638012073) (lf 3473785))) (node (node (node (lf 40134926016521) (lf 12885426211) (lf 40134926016521) (lf 40134926016521)) (lf 1044931881915941000) (lf 119310502125765) (lf 16577781975)) (node (node (lf 46731190542357) (lf 1925187) (lf 46731190542357) (lf 46731190542357)) (lf 12953460909) (lf 14027399313) (lf 3195163)) (node (lf 1261025489527685140) (lf 35738222026805) (lf 1135026967093543068) (lf 3375433)) (node (lf 35736342700049) (lf 4362592317) (lf 2072813) (lf 9663963152)))) (node (node (node (node (lf 1597573) (lf 105563317338136) (lf 1597573) (lf 1597573)) (lf 11611185285) (lf 1613893) (lf 16040960177)) (node (node (lf 9887797121270329483268) (lf 136350717116456) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 90673421238059478307602444) (lf 1695939) (lf 2056411)) (node (node (lf 117110136348821) (lf 14362173526) (lf 117110136348821) (lf 117110136348821)) (lf 33538661834773) (lf 1108004270019068102) (lf 3408169)) (node (lf 102815008792731) (lf 106115557138605) (lf 13208364209916567371814) (lf 3490135))) (node (node (node (lf 11074183301) (lf 105563585773596) (lf 11074183301) (lf 11074183301)) (lf 100616656707719) (lf 56630687899719) (lf 2007219)) (node (node (lf 927837190414786694) (lf 13087719478) (lf 927837190414786694) (lf 927837190414786694)) (lf 7449600047) (lf 13758931085) (lf 8389599297)) (node (lf 30238650327047) (lf 34638307581975) (lf 119311307448473) (lf 3391797)) (node (lf 1302559) (lf 1564735) (lf 1908967) (lf 3244397))) (node (node (node (lf 13355835527) (lf 10603749406) (lf 13355835527) (lf 13355835527)) (lf 10920940892388331929608) (lf 8486466154191170060422) (lf 2072821)) (node (node (lf 14161191059) (lf 15772155968) (lf 14161191059) (lf 14161191059)) (lf 35737416572945) (lf 1712209) (lf 3211535)) (node (lf 118209782145171) (lf 8254890043) (lf 2072795) (lf 3408193)) (node (lf 104464276209806) (lf 106115691307167) (lf 136904835670185) (lf 3219847))) (node (node (node (lf 92918464454791) (lf 14362001443) (lf 92918464454791) (lf 92918464454791)) (lf 876591) (lf 7969930299079227113608) (lf 25233924200)) (node (node (lf 46731190509573) (lf 16644595832) (lf 46731190509573) (lf 46731190509573)) (lf 11879653521) (lf 14698602707) (lf 3440925)) (node (lf 84122774184073) (lf 35738221977645) (lf 1777873) (lf 3195211)) (node (lf 319523) (lf 11806208975238779502624) (lf 16980484269) (lf 105562780467216)))) (node (node (node (node (lf 106662426886276) (lf 116558433779736) (lf 106662426886276) (lf 106662426886276)) (lf 30239724216359) (lf 11953832472922519257092) (lf 1071986469257216176)) (node (node (lf 112710479126669) (lf 12080144436) (lf 112710479126669) (lf 112710479126669)) (lf 12684992677) (lf 1925339) (lf 8389615677)) (node (node (lf 7822230220957683957892) (lf 15435915366) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1387141674136125460) (lf 1108004270018969750) (lf 3522857)) (node (lf 120409073901723) (lf 139101174472877) (lf 131407277777095) (lf 3318163))) (node (node (node (lf 1105927) (lf 116558702215196) (lf 1105927) (lf 1105927)) (lf 127005875364007) (lf 98531217785703672605851654) (lf 2023603)) (node (node (lf 82209907429036952849072140) (lf 126456051843126) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 16040468655) (lf 1695823) (lf 3195139)) (node (lf 84022336846697872777953286) (lf 1396149973036613654) (lf 16711884953) (lf 3359031)) (node (lf 34636696870935) (lf 35738356146207) (lf 16712016103) (lf 3342703))) (node (node (node (lf 7305658333200028598407) (lf 117658348077086) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 128104447402121) (lf 40136939708425) (lf 16443416757)) (node (node (lf 14161240211) (lf 13423370312) (lf 14161240211) (lf 14161240211)) (lf 11879702697) (lf 14027448521) (lf 3178773)) (node (lf 118209782145159) (lf 12819341499) (lf 1745101) (lf 3178821)) (node (lf 18144022470673) (lf 12819325111) (lf 876643) (lf 3391869))) (node (node (node (lf 110512261111943) (lf 16912449571) (lf 110512261111943) (lf 110512261111943)) (lf 1532077) (lf 8560262142083443753096) (lf 136905708437720)) (node (node (lf 86321931657363) (lf 117661166649416) (lf 86321931657363) (lf 86321931657363)) (lf 3959857203) (lf 1744981) (lf 3244321)) (node (lf 972861642219094152) (lf 68723839311901) (lf 1892579) (lf 3457357)) (node (lf 29140078370853) (lf 12953567420) (lf 1957999) (lf 116557896908816)))) (node (node (node (node (lf 2483200005) (lf 15771828248) (lf 2483200005) (lf 2483200005)) (lf 56627600613383) (lf 14295834821) (lf 1007715)) (node (node (lf 9961593105863934074886) (lf 117659824472116) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 8707709976289488437388) (lf 7315497029) (lf 16980484285)) (node (node (lf 47830433718291) (lf 16643981419) (lf 47830433718291) (lf 47830433718291)) (lf 846776247694688404) (lf 14564384969) (lf 3309867)) (node (lf 33537051025429) (lf 139100905971869) (lf 9076843046387410583718) (lf 3195235))) (node (node (node (lf 4764917767) (lf 15771861020) (lf 4764917767) (lf 4764917767)) (lf 1035923583082487942) (lf 127008023060679) (lf 1859795)) (node (node (lf 936845489248256140) (lf 138550679928886) (lf 936845489248256140) (lf 936845489248256140)) (lf 12819226767) (lf 6375989263) (lf 3293443)) (node (lf 87421443301511) (lf 855784546461073558) (lf 8255168603) (lf 3522871)) (node (lf 52228882882575) (lf 11732417495893935505438) (lf 1908937) (lf 3252619))) (node (node (node (lf 22541666164741) (lf 138549069316126) (lf 22541666164741) (lf 22541666164741)) (lf 1044931881915957412) (lf 12101532526851584983048) (lf 16712130743)) (node (node (lf 46731190509587) (lf 14362894422) (lf 46731190509587) (lf 46731190509587)) (lf 106114751766697) (lf 14027432137) (lf 3408153)) (node (lf 18143619768341) (lf 12819325083) (lf 1679517) (lf 3211591)) (node (lf 35736342749201) (lf 12819292319) (lf 1925347) (lf 3342721))) (node (node (node (lf 110511187370117) (lf 11274838056) (lf 110511187370117) (lf 110511187370117)) (lf 128655344124076) (lf 647235) (lf 2056315)) (node (node (lf 117110136283283) (lf 136352864600136) (lf 117110136283283) (lf 117110136283283)) (lf 92484965266054652776169490) (lf 186922681532436) (lf 3260709)) (node (lf 118757524668552) (lf 68723570745373) (lf 1062977070576468132) (lf 3391829)) (node (lf 99517413531813) (lf 1597507) (lf 16040911055) (lf 136349106503696))))) (node (node (node (node (node (lf 155655) (lf 92369177608216) (lf 155655) (lf 155655)) (lf 11342749829) (lf 1630403) (lf 16040911055)) (node (node (lf 6198790635083801870468) (lf 126455112319016) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4094009381) (lf 1695949) (lf 2072827)) (node (node (lf 117108257235077) (lf 136353669906516) (lf 117108257235077) (lf 117108257235077)) (lf 12282388627) (lf 188022797295686) (lf 3309863)) (node (lf 10404369013426366930962) (lf 103916399665309) (lf 57731273482311) (lf 3359063))) (node (node (node (lf 11074084997) (lf 92369446043676) (lf 11074084997) (lf 11074084997)) (lf 100617059377319) (lf 7822338331541218279556) (lf 2056437)) (node (node (lf 113810124972175) (lf 138550545711156) (lf 113810124972175) (lf 113810124972175)) (lf 4228243495) (lf 15906513101) (lf 16779165886)) (node (lf 47832447000599) (lf 1098981675319459988) (lf 16711885013) (lf 3277107)) (node (lf 10537361557) (lf 9298023808194401632412) (lf 66527500754985) (lf 3408231))) (node (node (node (lf 13355786375) (lf 98966650126366) (lf 13355786375) (lf 13355786375)) (lf 26940786647049) (lf 8486466157489772093634) (lf 2040053)) (node (node (lf 10109040946669330530323) (lf 117660629778496) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 26941189333009) (lf 13893165199) (lf 3383707)) (node (lf 118209782161559) (lf 9076653868811560468630) (lf 1794203) (lf 3326271)) (node (lf 855771350710796430) (lf 106115691372719) (lf 16712016073) (lf 3506553))) (node (node (node (lf 40134926082057) (lf 1597475) (lf 40134926082057) (lf 40134926082057)) (lf 385069) (lf 119311039013061) (lf 16577781943)) (node (node (lf 29138736029701) (lf 1597547) (lf 29138736029701) (lf 29138736029701)) (lf 11879686289) (lf 1712273) (lf 3244315)) (node (lf 1261021641035644936) (lf 35738222026781) (lf 52232909938719) (lf 3457353)) (node (lf 10625612834976808796176) (lf 4362592289) (lf 1941709) (lf 92368640737296)))) (node (node (node (node (lf 1204359) (lf 10201096216) (lf 1204359) (lf 1204359)) (lf 12148056197) (lf 46734412161093) (lf 16040927409)) (node (node (lf 86321394720901) (lf 138549740404776) (lf 86321394720901) (lf 86321394720901)) (lf 11879686309) (lf 1794255) (lf 2056379)) (node (node (lf 117110136283269) (lf 15772336214) (lf 117110136283269) (lf 117110136283269)) (lf 29140480991253) (lf 972895731106496662) (lf 3424553)) (node (lf 120407194837147) (lf 106115557138589) (lf 13208337187768711561254) (lf 3539287))) (node (node (node (lf 13221666949) (lf 10469531676) (lf 13221666949) (lf 13221666949)) (lf 127005875314855) (lf 47833655336967) (lf 2056439)) (node (node (lf 927837191354310790) (lf 109963377180726) (lf 927837191354310790) (lf 927837191354310790)) (lf 91277957943850287122137102) (lf 1941709) (lf 25770819648)) (node (lf 47830836371463) (lf 1396149973036711974) (lf 136903762026649) (lf 3424565)) (node (lf 52229017165847) (lf 35738356244535) (lf 16712016103) (lf 3309933))) (node (node (node (lf 11208417415) (lf 13087522846) (lf 11208417415) (lf 11208417415)) (lf 10920940892388331913224) (lf 8486466157489704943750) (lf 16980549813)) (node (node (lf 10403111059) (lf 136352327729216) (lf 10403111059) (lf 10403111059)) (lf 11215908654132681342992) (lf 1513254010252525584) (lf 3244303)) (node (lf 100615985488007) (lf 4228341787) (lf 1794205) (lf 3440961)) (node (lf 104464276177038) (lf 12953575599) (lf 1925227) (lf 3309947))) (node (node (node (lf 110510650499207) (lf 15435874339) (lf 110510650499207) (lf 110510650499207)) (lf 876603) (lf 8560226109437932765320) (lf 136905775456473)) (node (node (lf 46732801187861) (lf 16912449603) (lf 46732801187861) (lf 46732801187861)) (lf 12953460881) (lf 14430134419) (lf 3522845)) (node (lf 119307280507029) (lf 35738221977629) (lf 1769680) (lf 3244363)) (node (lf 417827) (lf 106115691421873) (lf 15906480301) (lf 9664225296)))) (node (node (node (node (lf 872488965) (lf 117657945423896) (lf 872488965) (lf 872488965)) (lf 56628003282983) (lf 11953868503918561476612) (lf 130857723101360)) (node (node (lf 918828891648401540) (lf 13087703092) (lf 918828891648401540) (lf 918828891648401540)) (lf 15906218149) (lf 1053962173398220994) (lf 8389500989)) (node (node (lf 1237015) (lf 15772467302) (lf 1237015) (lf 1237015)) (lf 1387137825643986964) (lf 1108003719927611542) (lf 3162411)) (node (lf 981886983818403986) (lf 139101174472861) (lf 128108608413863) (lf 3342687))) (node (node (node (lf 1543577607) (lf 117658213859356) (lf 1543577607) (lf 1543577607)) (lf 127005875298439) (lf 118211393167559) (lf 2056419)) (node (node (lf 97316511015049) (lf 12214689846) (lf 97316511015049) (lf 97316511015049)) (lf 12819226791) (lf 6376005711) (lf 3227907)) (node (lf 87421443301523) (lf 11437260579116744491030) (lf 136903761928345) (lf 3408183)) (node (lf 52228882915351) (lf 34638576148511) (lf 15638257865) (lf 3482023))) (node (node (node (lf 1122313) (lf 126454441230366) (lf 1122313) (lf 1122313)) (lf 97318121808009) (lf 57729259986953) (lf 2040055)) (node (node (lf 1220629) (lf 14227767363) (lf 1220629) (lf 1220629)) (lf 106114751783057) (lf 1712335) (lf 3293461)) (node (lf 6715326495144419672198) (lf 12685107355) (lf 2072789) (lf 3293509)) (node (lf 35736342749213) (lf 12819325087) (lf 1007723) (lf 3416479))) (node (node (node (lf 84122371432581) (lf 98967321215016) (lf 84122371432581) (lf 84122371432581)) (lf 1925293) (lf 647245) (lf 1121531563521933528)) (node (node (lf 99516071190675) (lf 126457259802696) (lf 99516071190675) (lf 99516071190675)) (lf 3557187603) (lf 22817710148) (lf 3178789)) (node (lf 118757524684948) (lf 33538661785629) (lf 15637979301) (lf 3211601)) (node (lf 29139809902597) (lf 106115624304816) (lf 1648378493627318350) (lf 117657408552976)))) (node (node (node (node (lf 4630683653) (lf 136349643374616) (lf 4630683653) (lf 4630683653)) (lf 56628540203047) (lf 13490495621) (lf 1007667)) (node (node (lf 9961593105864873598982) (lf 126455917625396) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1433647) (lf 5167947789) (lf 1139548161054703804)) (node (node (lf 30238650343447) (lf 16644923512) (lf 30238650343447) (lf 30238650343447)) (lf 1098981675319574692) (lf 16711885015) (lf 3391789)) (node (lf 10478020867438799962132) (lf 139100905906333) (lf 9076870068535266164902) (lf 3228003))) (node (node (node (lf 4765048839) (lf 136349911810076) (lf 4765048839) (lf 4765048839)) (lf 1035927981531652230) (lf 118210990497927) (lf 1859763)) (node (node (lf 936845489248256136) (lf 12885450816) (lf 936845489248256136) (lf 936845489248256136)) (lf 16040583343) (lf 14027448519) (lf 3326211)) (node (lf 100615985504407) (lf 1107989974220161190) (lf 6376087579) (lf 3309885)) (node (lf 52231030431767) (lf 11732412989545260630046) (lf 1908905) (lf 3375481))) (node (node (node (lf 40134925950981) (lf 11274616867) (lf 40134925950981) (lf 40134925950981)) (lf 8560081976655523119240) (lf 12101532530700077023240) (lf 2023655)) (node (node (lf 46732801122323) (lf 15435874371) (lf 46732801122323) (lf 46732801122323)) (lf 97318390276241) (lf 1712333) (lf 3473689)) (node (lf 13745439023113) (lf 16845889723) (lf 2072733) (lf 3260743)) (node (lf 18143888220177) (lf 12819226783) (lf 2056427) (lf 83572547584016))) (node (node (node (lf 110512261111941) (lf 13087604776) (lf 110512261111941) (lf 110512261111941)) (lf 1417261) (lf 745551) (lf 8389615707)) (node (node (lf 86321931657349) (lf 138551887888456) (lf 86321931657349) (lf 86321931657349)) (lf 12282405043) (lf 14295802005) (lf 3309861)) (node (lf 1269787) (lf 95507501207548606221221916) (lf 1099005867595432100) (lf 3424597)) (node (lf 95119098552453) (lf 565315) (lf 16040911023) (lf 138548129792016))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 98966247473176) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 99517413499013) (lf 1728707) (lf 16040911023)) (node (node (lf 7379382255801213173892) (lf 11275165736) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3020201997) (lf 1679555) (lf 16980599003)) (node (node (lf 117110136316053) (lf 138552693194836) (lf 117110136316053) (lf 117110136316053)) (lf 12550824083) (lf 188022797295638) (lf 3326247)) (node (lf 10404369013426501148690) (lf 139100906021045) (lf 57731273252903) (lf 3408215))) (node (node (node (lf 13221568645) (lf 98966515908636) (lf 13221568645) (lf 13221568645)) (lf 96218610196615) (lf 1630279) (lf 2007267)) (node (node (lf 113810124955783) (lf 105565330604086) (lf 113810124955783) (lf 113810124955783)) (lf 3154436111) (lf 1679557) (lf 16510730430)) (node (lf 30238650327059) (lf 1499191) (lf 14564368537) (lf 3309875)) (node (lf 12684861595) (lf 9298010295745849426076) (lf 57731273269289) (lf 3457383))) (node (node (node (lf 10134610055) (lf 100066161770526) (lf 10134610055) (lf 10134610055)) (lf 10920940892388331929636) (lf 7896134315035445444742) (lf 16712114389)) (node (node (lf 10134659219) (lf 126456722931776) (lf 10134659219) (lf 10134659219)) (lf 35737416605737) (lf 16040714383) (lf 3178761)) (node (lf 100615985488019) (lf 4228358203) (lf 14698569883) (lf 3350935)) (node (lf 87421510402190) (lf 106115691372703) (lf 16712016041) (lf 3539321))) (node (node (node (lf 79791760533807327459983364) (lf 13422362659) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 483373) (lf 114912455598217) (lf 16577650871)) (node (node (lf 46730922074117) (lf 1925315) (lf 46730922074117) (lf 46730922074117)) (lf 106114751733905) (lf 14430150867) (lf 3293467)) (node (lf 1261025489527685128) (lf 68723570860085) (lf 52232641437727) (lf 3490121)) (node (lf 10625612834976674545680) (lf 4362575921) (lf 1941677) (lf 98965710602256)))) (node (node (node (node (lf 1597575) (lf 13087473688) (lf 1597575) (lf 1597575)) (lf 810742502202318980) (lf 46734143692805) (lf 130857723298000)) (node (node (lf 95117487743109) (lf 100067638165556) (lf 95117487743109) (lf 95117487743109)) (lf 12685025453) (lf 1925327) (lf 16846119099)) (node (node (lf 6641530511650192507012) (lf 136353804124246) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 33538661720085) (lf 1108004270019068054) (lf 3457321)) (node (lf 120409073885339) (lf 139101174472885) (lf 13208364209916567142438) (lf 3211615))) (node (node (node (lf 13221798021) (lf 13087506460) (lf 13221798021) (lf 13221798021)) (lf 127004935774343) (lf 56629748359175) (lf 2023651)) (node (node (lf 26940249612297) (lf 116560447045686) (lf 26940249612297) (lf 26940249612297)) (lf 11879702695) (lf 1679501) (lf 3162371)) (node (lf 47832447049751) (lf 1396149973036711958) (lf 16711885001) (lf 3506485)) (node (lf 52231030448159) (lf 35738356211759) (lf 15638257865) (lf 3342701))) (node (node (node (lf 13355901063) (lf 109961766567966) (lf 13355901063) (lf 13355901063)) (lf 97318121824421) (lf 1646665) (lf 2007253)) (node (node (lf 12013723795) (lf 138551351017536) (lf 12013723795) (lf 12013723795)) (lf 106114751783081) (lf 1513254010252492816) (lf 3522833)) (node (lf 118208171532423) (lf 8254906427) (lf 16980336853) (lf 3522881)) (node (lf 855771350710796430) (lf 12953575583) (lf 893035) (lf 3342715))) (node (node (node (lf 92919001325703) (lf 1925155) (lf 92919001325703) (lf 92919001325703)) (lf 10994736881380318609442) (lf 8560262138234951729288) (lf 1121531563521933528)) (node (node (lf 46732801122309) (lf 16913031292) (lf 46732801122309) (lf 46732801122309)) (lf 1466419) (lf 14698569875) (lf 3522847)) (node (lf 119307280507017) (lf 68723839311925) (lf 1859683) (lf 3293515)) (node (lf 811043) (lf 106115624304816) (lf 16980484269) (lf 13087408144)))) (node (node (node (node (lf 1409359877) (lf 126454038577176) (lf 1409359877) (lf 1409359877)) (lf 30239321546759) (lf 13758963909) (lf 130857454665904)) (node (node (lf 918828892453707908) (lf 109963242962996) (lf 918828892453707908) (lf 918828892453707908)) (lf 12684992653) (lf 1679437) (lf 1711436586065690684)) (node (node (lf 17044108140563) (lf 136354877866086) (lf 17044108140563) (lf 17044108140563)) (lf 1387141674136010772) (lf 14564384981) (lf 3244331)) (node (lf 981886983952621714) (lf 103915996946589) (lf 9076870068535266394310) (lf 3514795))) (node (node (node (lf 4764803079) (lf 126454307012636) (lf 4764803079) (lf 4764803079)) (lf 819750800968704134) (lf 127007486189767) (lf 2056403)) (node (node (lf 792713258540826760) (lf 15772074038) (lf 792713258540826760) (lf 792713258540826760)) (lf 11745419407) (lf 6375989319) (lf 3252619)) (node (lf 100615582834835) (lf 105015642841239) (lf 9150562459341049888920) (lf 3473719)) (node (lf 52231030431771) (lf 34638307647519) (lf 15638257833) (lf 3359091))) (node (node (node (lf 22541666164743) (lf 15771877406) (lf 22541666164743) (lf 22541666164743)) (lf 128104984289445) (lf 57729259970569) (lf 16712130791)) (node (node (lf 29138736029715) (lf 14228676692) (lf 29138736029715) (lf 29138736029715)) (lf 12953460911) (lf 14027448465) (lf 3211543)) (node (lf 7896026205551422750854) (lf 16845873339) (lf 1745053) (lf 3342661)) (node (lf 18144022437905) (lf 105015642808479) (lf 1941739) (lf 3441021))) (node (node (node (lf 110510650499205) (lf 100066832859176) (lf 110510650499205) (lf 110510650499205)) (lf 1532079) (lf 745549) (lf 136905708339416)) (node (node (lf 117108257235091) (lf 13422649416) (lf 117108257235091) (lf 117108257235091)) (lf 3959873587) (lf 22817710100) (lf 3195173)) (node (lf 972861642219094152) (lf 68723570810925) (lf 1099008067021586628) (lf 3260753)) (node (lf 10773096719422698307588) (lf 12953567408) (lf 1648378493627121710) (lf 126453501706256)))) (node (node (node (node (lf 4630814725) (lf 138548666662936) (lf 4630814725) (lf 4630814725)) (lf 56628540137479) (lf 14295867589) (lf 811059)) (node (node (lf 87420906365063) (lf 12080472116) (lf 87420906365063) (lf 87420906365063)) (lf 3288719399) (lf 12249124497688531337228) (lf 16779231470)) (node (node (lf 47830836387863) (lf 16912449643) (lf 47830836387863) (lf 47830836387863)) (lf 1098981675319574676) (lf 14564384921) (lf 3522861)) (node (lf 10478020867438799962124) (lf 7084401006900703232156) (lf 9076870067985174806694) (lf 3309923))) (node (node (node (lf 9597689991) (lf 138548935098396) (lf 9597689991) (lf 9597689991)) (lf 1384489) (lf 127007083520135) (lf 1728691)) (node (node (lf 936845489248239752) (lf 13087801408) (lf 936845489248239752) (lf 936845489248239752)) (lf 16040452239) (lf 16040730831) (lf 3350935)) (node (lf 118208171548823) (lf 1107989974220161174) (lf 8255135771) (lf 3211583)) (node (lf 52231030431759) (lf 106115691405495) (lf 16712016073) (lf 3408249))) (node (node (node (lf 22541666230281) (lf 12080021539) (lf 22541666230281) (lf 22541666230281)) (lf 1044928033423917192) (lf 12101532530700077006856) (lf 2023639)) (node (node (lf 15944596496389) (lf 15436636262) (lf 15944596496389) (lf 15944596496389)) (lf 11879686313) (lf 14027432081) (lf 3490073)) (node (lf 10330320810210796666888) (lf 9224227824150620029082) (lf 16980287693) (lf 3293511)) (node (lf 35736342732825) (lf 7084410014100092207262) (lf 1941613) (lf 85771570872336))) (node (node (node (lf 92919001391241) (lf 109962437656616) (lf 92919001391241) (lf 92919001391241)) (lf 3288703013) (lf 745539) (lf 8389615675)) (node (node (lf 99516339658901) (lf 117661971955796) (lf 99516339658901) (lf 99516339658901)) (lf 12550840499) (lf 9002984002601856041108) (lf 3326245)) (node (lf 17044376608787) (lf 106115557187765) (lf 1099008066618687652) (lf 3473749)) (node (lf 11611218085) (lf 581699) (lf 1958095) (lf 85772107743256))))) (node (node (node (node (node (lf 1106053) (lf 100065759117336) (lf 1106053) (lf 1106053)) (lf 12148121765) (lf 1859779) (lf 16040714415)) (node (node (lf 7379454313395251101828) (lf 15771959336) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7315234853) (lf 1925325) (lf 16980598971)) (node (node (lf 99516339626117) (lf 126458199326806) (lf 99516339626117) (lf 99516339626117)) (lf 1482805) (lf 188022327394326) (lf 3375401)) (node (lf 87421711769747) (lf 139100906021021) (lf 13208364209916567371846) (lf 3473751))) (node (node (node (lf 13221601413) (lf 100066027552796) (lf 13221601413) (lf 13221601413)) (lf 127005338443943) (lf 47834058006599) (lf 2007251)) (node (node (lf 783713206245908614) (lf 12214362166) (lf 783713206245908614) (lf 783713206245908614)) (lf 4228243471) (lf 15906480325) (lf 137455464202430)) (node (lf 47832446984211) (lf 30239992635415) (lf 136903762026697) (lf 3375413)) (node (lf 846763051944411276) (lf 9298023808193998979228) (lf 66527500509225) (lf 3506535))) (node (node (node (lf 11208351879) (lf 105563719991326) (lf 11208351879) (lf 11208351879)) (lf 10920940888539839889416) (lf 8486430125394151096454) (lf 16712114357)) (node (node (lf 10403094675) (lf 12885778496) (lf 10403094675) (lf 10403094675)) (lf 26941055115281) (lf 1071971074416623758) (lf 3244301)) (node (lf 118208171532435) (lf 4094124083) (lf 1794261) (lf 3375425)) (node (lf 104464276209814) (lf 12953575607) (lf 15638012073) (lf 3187075))) (node (node (node (lf 84122371432583) (lf 14227767331) (lf 84122371432583) (lf 84122371432583)) (lf 876589) (lf 8560262142083443769540) (lf 2039929)) (node (node (lf 46732801155093) (lf 16643981379) (lf 46732801155093) (lf 46732801155093)) (lf 12953460905) (lf 14295916691) (lf 3391773)) (node (lf 1261025489527668744) (lf 68723570860061) (lf 1576312102422429726) (lf 3162443)) (node (lf 303139) (lf 4362477601) (lf 16980484301) (lf 100065222246416)))) (node (node (node (node (lf 1597587) (lf 109961363914776) (lf 1597587) (lf 1597587)) (lf 1368103) (lf 46734412128261) (lf 130857723297968)) (node (node (lf 95118293082253) (lf 105565196386356) (lf 95118293082253) (lf 95118293082253)) (lf 15906250925) (lf 1794243) (lf 2072701)) (node (node (lf 7822230218758660702340) (lf 138552827412566) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1387141674136125476) (lf 9076770979996205891734) (lf 3506473)) (node (lf 102815008776339) (lf 106115557073053) (lf 13208364209366475784230) (lf 3277151))) (node (node (node (lf 7231862348606289805445) (lf 109961632350236) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 100617059360903) (lf 56630687883271) (lf 2023635)) (node (node (lf 82209907429028706310520840) (lf 117659958689846) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 12819243183) (lf 15906480269) (lf 3187075)) (node (lf 47832446984199) (lf 1396146124410372118) (lf 14564270233) (lf 3522869)) (node (lf 17044242358287) (lf 35738356211743) (lf 15638257833) (lf 3285391))) (node (node (node (lf 13356032135) (lf 116558836432926) (lf 13356032135) (lf 13356032135)) (lf 92919941079177) (lf 44535120453701) (lf 2007221)) (node (node (lf 14161207443) (lf 13422362691) (lf 14161207443) (lf 14161207443)) (lf 97318524493969) (lf 14027448521) (lf 3358995)) (node (lf 118209782210711) (lf 8254873627) (lf 16980336797) (lf 3547567)) (node (lf 18144022470681) (lf 105015911309471) (lf 909419) (lf 3375485))) (node (node (node (lf 110511187370119) (lf 16643981347) (lf 110511187370119) (lf 110511187370119)) (lf 1433773) (lf 8560262142083443769480) (lf 136905708437736)) (node (node (lf 83417800140907063963435012) (lf 116561655005256) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3691421747) (lf 8043744303020015894674) (lf 3211553)) (node (lf 84122707067016) (lf 35738221912093) (lf 13060772241828601151522) (lf 3342667)) (node (lf 1351717) (lf 106115624304816) (lf 15906480301) (lf 109960827043856)))) (node (node (node (node (lf 4630585349) (lf 10201423896) (lf 4630585349) (lf 4630585349)) (lf 56628540153895) (lf 112713432342661) (lf 129757943038128)) (node (node (lf 1171471) (lf 116560312827956) (lf 1171471) (lf 1171471)) (lf 15906349229) (lf 5436448837) (lf 16980598973)) (node (node (lf 30238247673875) (lf 138553901154406) (lf 30238247673875) (lf 30238247673875)) (lf 103915996881045) (lf 119311441764553) (lf 3260715)) (node (lf 1286173) (lf 139100905971885) (lf 9076870068535266394278) (lf 3162467))) (node (node (node (lf 2617434119) (lf 10469859356) (lf 2617434119) (lf 2617434119)) (lf 1035927981531660455) (lf 113812943986823) (lf 2056371)) (node (node (lf 936828446616682632) (lf 136351656640566) (lf 936828446616682632) (lf 936828446616682632)) (lf 16040452263) (lf 7449862223) (lf 3260675)) (node (lf 118207768879251) (lf 105015642742935) (lf 1794139) (lf 3506487)) (node (lf 34636696838159) (lf 11732417495893935570990) (lf 2040041) (lf 3391859))) (node (node (node (lf 40134925950983) (lf 136350046027806) (lf 40134925950983) (lf 40134925950983)) (lf 792726454291169416) (lf 12101424440460528091144) (lf 16712130775)) (node (node (lf 46730922074131) (lf 14362001475) (lf 46730922074131) (lf 46730922074131)) (lf 11879702673) (lf 14027432137) (lf 3375385)) (node (lf 1253401) (lf 12819325107) (lf 2072781) (lf 3162439)) (node (lf 35736342749209) (lf 12819292335) (lf 1958123) (lf 3383707))) (node (node (node (lf 92919001325701) (lf 105564391079976) (lf 92919001325701) (lf 92919001325701)) (lf 1925295) (lf 876621) (lf 136905574121688)) (node (node (lf 99516339626131) (lf 15772221512) (lf 99516339626131) (lf 99516339626131)) (lf 3691405331) (lf 186922681532436) (lf 3227941)) (node (lf 118757524684936) (lf 68723570810909) (lf 1099008067021586596) (lf 3375445)) (node (lf 10773132750418740527108) (lf 12953551024) (lf 1958119) (lf 15771762704)))) (node (node (node (node (lf 9463472261) (lf 86871887822876) (lf 9463472261) (lf 9463472261)) (lf 88859811084653856798556166) (lf 13758931077) (lf 203417839222834)) (node (node (lf 113809185431687) (lf 15772057652) (lf 113809185431687) (lf 113809185431687)) (lf 4228259887) (lf 14027432133) (lf 137455464202430)) (node (node (lf 30238247673863) (lf 16913358972) (lf 30238247673863) (lf 30238247673863)) (lf 1098977826827436180) (lf 136903762043033) (lf 3522863)) (node (lf 10478020865789331144716) (lf 9298023808194401697964) (lf 1908841) (lf 3342691))) (node (node (node (lf 10134560903) (lf 10603487262) (lf 10134560903) (lf 10134560903)) (lf 22542605918217) (lf 127008023109831) (lf 9224480056518695862450)) (node (node (lf 1543675923) (lf 109964048269376) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 14027448463) (lf 3416479)) (node (lf 100615582834823) (lf 1107986125593821334) (lf 1794259) (lf 3244351)) (node (lf 86440483642843358226989070) (lf 106115691405471) (lf 16712016041) (lf 3449251))) (node (node (node (lf 40133852274697) (lf 12214255651) (lf 40133852274697) (lf 40133852274697)) (lf 1044931881915957384) (lf 114912455614661) (lf 2023607)) (node (node (lf 29139004497941) (lf 876611) (lf 29139004497941) (lf 29139004497941)) (lf 106114751766673) (lf 1712329) (lf 3522841)) (node (lf 10330320810210796666888) (lf 1548349) (lf 16980222109) (lf 3342663)) (node (lf 35736342732817) (lf 1581121) (lf 1639370194860736556) (lf 86871082516496))) (node (node (node (lf 110512261177481) (lf 116559507521576) (lf 110512261177481) (lf 110512261177481)) (lf 4094042157) (lf 876635) (lf 8255135803)) (node (node (lf 117108525703317) (lf 126458065109076) (lf 117108525703317) (lf 117108525703317)) (lf 12148170899) (lf 1761367) (lf 3211559)) (node (lf 32437673631771) (lf 106115557187741) (lf 1099008067021340836) (lf 3490133)) (node (lf 99517145063557) (lf 811075) (lf 1958063) (lf 86871619387416))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd02340c5d30d01 0xc8a19cc3390c62 0xe5418cc3190c52 0xcf21a0c107040a) (w 0x7fc18c492385f6 0xf2c13c4925820e 0x39c18849278782 0x1974284492985de)) (q (w 0x24b63eb87829257 0x1b5c497c7d70e61 0xbbc0b0832d1263 0x1f4c3e8493381ce) (w 0x15e4312857e8fa3 0x15fe15e80a88af3 0x24d6318863b0b2d 0xc8249bc12302c1))) (q (q (w 0x18d434e49398402 0x24b436b493b8c5e 0x24fe177832c927b 0x19742864941825a) (w 0x251609685069287 0x142e285862f0a21 0x37c18849478866 0xc0c18081929293)) (q (w 0x1c063d787009297 0x24124a6c5e11145 0x192c490494f8bc2 0xf2413c49518c8e) (w 0x80412e43bf877e 0x14c429788f88793 0x206c296880e92a7 0x1f4c373495592a6)))) (q (q (q (w 0x1e0c3eb87768dcf 0x19dc31086748f07 0x19de292887e8ceb 0x187a4abc78309ed) (w 0x19d2361c6c30f6a 0xf6c13c45c98b92 0x1cae3df872a8f6b 0x25663d287b30f0d)) (q (w 0xcac4adc92f0e4d 0x197c1ec833c92bb 0x25863e9877892bf 0x6124b1c5e10ae9) (w 0x22921a7c53d069e 0x1efc3bd453d92be 0x22fa4b3c6e912cb 0x1a0c34d49698a5e))) (q (q (w 0x197421d851092d7 0x1b863e486e08a23 0xc52098c6d50261 0x1b561f4874b0e56) (w 0x20c2395c5c30ce9 0x9e24b6c825020a 0x194c337496f85b2 0xa9c152832a92e3)) (q (w 0x25ce17383f6854f 0xc4a4bac52f105d 0x414481497785de 0x17fc13c49799142) (w 0x19c24bec5d712f7 0x1964338497f8cae 0x260e17383ee9303 0x183a4c2c1f90631))))) (q (q (q (q (w 0x26262f089878bfe 0x25da4c5c3cd07e9 0x1f4c3de495d92ba 0xbbc4ae498d8e52) (w 0x263e32f833c92bb 0x21024c8c3cd0395 0x3fc44b4993825a 0x9e207fc96d01fa)) (q (w 0x1f4c394496d8516 0x23a64748010932b 0x1dfc4cbc7950e59 0x266e1e882789333) (w 0x1e823bfc7950efd 0x18f419f47a18fae 0x31c0e1499d8c5e 0x267e2f0860e818f))) (q (q (w 0x9b24d0c65f067d 0x194c33847198e32 0x269616e82609347 0x185a4d3c2e707e9) (w 0x424d4c5e905ba 0x199419f484b9096 0x171c173825e9357 0x26be1c983f6935b)) (q (w 0x19ca4d8c41909f9 0x1f4c38446738c86 0x3ec0bc47098e52 0x1c2c3df874a9367) (w 0x1d2e346863e8e17 0x1aca4dac6830d39 0x26de00287150f72 0x26e61c2839704f1)))) (q (q (q (w 0x19ba4ddc2fb063d 0xd7c18e49bd8c8a 0x2706177832a937f 0x9e2048c091016d) (w 0x1aea05bc3870736 0x1e543c446bb8d7a 0x10424e1c7370d7b 0x1d9c4e2c6af0ea2)) (q (w 0xc0413c47678902 0x27264918804938f 0x272e2c986550cdd 0x272a4e6c3bd07e1) (w 0xd7c1f949cb8c86 0x12ec2f58492939f 0x274620186150c1e 0x274e30a828f0c19))) (q (q (w 0x9e24eac6430cdd 0x270c19749d78d16 0x276e25d861493b3 0x1c3c3b2c7950ec9) (w 0x1b7a4eec24908b6 0xe3c1df46df8d82 0x20924efc3f707ea 0x191c33749e181c2)) (q (w 0x1f564b287d493c7 0x1ace35a86b30009 0xfba35ac6430ae9 0x71a4b2c2b3055a) (w 0x13a43a549e58312 0x27a617d831a93cf 0x924388c6c10e21 0x1ce6360873893d7)))))) (q (q (q (q (q (w 0x25da4f6c22704f1 0x1b0439749ef81ce 0x1cbe4db826c8d83 0x9b24dbc20713d1) (w 0x187419547158e2a 0x27ce031845893e3 0x9e23b5c76b0901 0xe0c13c49f586fa)) (q (w 0x1f4c36c49f7872a 0x38441747298e52 0x27ee148831c93f3 0x1d8a4fec0e70625) (w 0x39c4f047638f66 0x27fe176832093c3 0xcc2500c5ed0aed 0x258436c4a038236))) (q (q (w 0x1abc3568004940b 0x1afc3bc84f48d5f 0x281e49687268d7f 0x1ab2386c7b30e19) (w 0x141a356c005138a 0x48c49b893d927a 0x27664ec8506938b 0x275a504c3c70d3d)) (q (w 0x28140b049d78bb6 0x281427a4a0b89ea 0x79c0f589fc941b 0x283e02e87f293fb) (w 0xcc2508c40909e5 0x1a0c34f4a13875e 0x285e3948312942b 0x115a50cc2ef065d)))) (q (q (q (w 0x10842bd4a1b8812 0x1b744cb8310943b 0x66c37386d8932f 0x288617180b8943f) (w 0x1c1a511c3d30d4d 0x13d2398c7310fae 0xad405a4a2581a6 0x288e3458a22944f)) (q (w 0x141a514c08102f1 0xddc4144a2b8226 0x28be4e18506945b 0xe244fa43338666) (w 0x28c614883a293eb 0x13ba519c20b063d 0x9c41d34a35819e 0x256c18843a18742))) (q (q (w 0x5140c781cc874f 0x128c307418f879e 0xad405541cd8c2a 0x28de296872a8947) (w 0x196451cc5b70cdd 0x239451a863e9477 0x28d62ed84910bb2 0x28f632c85b713c5)) (q (w 0x209a51fc6431475 0x38427a4a4181c2 0x25fe28d897e9487 0x2ea522c2d507e9) (w 0x148c3384a478142 0x16c43374a498c8a 0x15c42cc45b18caa 0x2936323897e9497))))) (q (q (q (q (w 0xc62527c4e90a11 0x1a82528c3f70516 0x29563328a53878e 0x141452bc78309e9) (w 0x18c02e87ee94b3 0xe3448f89f48fdf 0x297608e884e94b7 0xdfe1bf838f04f1)) (q (w 0x6560d3854b0329 0x57a52fc2e107ed 0x14f44234a61941a 0x16344ac85068a7b) (w 0x44c08e853c94c7 0x134027833e8a7b 0x299e26f847094cb 0x14b4534c6430ce1))) (q (q (w 0x29b62b8859694d7 0x5da537c5430325 0x1e0c2834a718082 0x10a4539c4f50f07) (w 0x5e4011831e94eb 0x16dc33a4a778202 0x162a53dc53114f3 0x1e2430e87950f4e)) (q (w 0xfdc1e1837e8f13 0xdfc4e647a787ea 0x1e9c17082d504f2 0x273616a89f48f4f) (w 0xcce28387890665 0x1a523c4c38914bd 0xb841df47d58faa 0x1e9252fc3f107ee)))) (q (q (q (w 0x134c2b547a58f66 0xab409f823894fb 0x19d253fc33b067a 0x840b94a818b56) (w 0xd445184a8382ee 0xfd2518c31f063a 0xb8413c4a85855a 0xfc41fb83bd0786)) (q (w 0x2a2632185b0950f 0x1852545c92d0f75 0x9e2546c4df0b72 0x6241ae4a8f877a) (w 0x197c1e3833a9523 0x198c06289229527 0x169c2d188f2952b 0xcdc0258234952f))) (q (q (w 0x178434d4a998566 0x2a7628e81769537 0x25b254fc5a90c1d 0xbf41fb896d855e) (w 0x13f2191c31d0646 0x942bd4aa1820a 0x189431d831a9547 0x15c42fb859c954b)) (q (w 0xc7a554c65b154f 0x12312c6250c76 0xea41f846bb8d76 0xf0c542833a9557) (w 0x26063238980955b 0xfdc1fa83c313e9 0x28ce3278a32955f 0xc62558c4290665))))))) (q (q (q (q (q (q (w 0x2840e54ab38416 0x137c2dc8616956b 0x140c0d9819a956f 0x1f4c3df87850dd2) (w 0x266a374c7790ef6 0x17c434f477987ae 0x1efe15b833a8ef7 0x197c34183d70d3e)) (q (w 0x248c159833e9337 0x198c4914ab985f6 0x2af62f186129577 0x18fa4fdc9fb063d) (w 0x4045194abf86aa 0x1d363a7874c9583 0x2f2561c7791245 0x15a43094ac589c6))) (q (q (w 0x2b0e32f8ac2958f 0x2b261e3865f1245 0x2b2e17d899b1371 0x11ba566c9d70d3d) (w 0x2d2567c4df0b66 0xfd205ac041008e 0x12c19d4ad1877e 0x2b5615889d695a7)) (q (w 0x2b5e1c8838104f1 0xe9256cc0eb09e9 0x165256dc26f04ea 0x9427e4add8ae2) (w 0x2b86214850295bf 0x1bb2571c3c50671 0x190c4bf46ed8e9e 0x2b3e21e8ace95cb)))) (q (q (q (w 0x1a9435085ff13ad 0xcb41d486a095cf 0x257a574c61b0cf2 0x2b9a575c2fb0276) (w 0x196c2fb8a230f6a 0x216409688b88f6b 0x2abc4e68a8695db 0x2abe319857c939b)) (q (w 0x275c13c83d30d41 0x18dc2ea869a95df 0xe341f8831d0646 0x1a8c31586a48647) (w 0x214c09688b08d47 0xbec17f81548d4b 0x15fe262857e95e3 0x112a251c0470945))) (q (q (w 0x100c221444b8806 0x111e20184468887 0x13ba222c4030889 0x100421144ef880a) (w 0x251e28c89468847 0x27a2224c4030891 0x19644914af38c8e 0x26ee32389ba95eb)) (q (w 0x177a57bc65913c5 0x7a411045df8b9a 0x87e0f4821e8443 0x104a17cc1eb05f1) (w 0xfec208441387f6 0x10c61fe84308823 0x17ca2fac5cf0be9 0x17442b745f38b9e))))) (q (q (q (q (w 0x7d60f381f48adf 0x14420fbc1e703ed 0x19245004511829a 0x28763268a1c9403) (w 0x284a550c6511541 0x9cc4e84af9825a 0x14f6091853c84e7 0x1235cc6b90009)) (q (w 0x1adc00246b18d62 0x30e36780c2800b 0x9b235bc71304d9 0x1c6c144426d8e2e) (w 0xa2638e82888d9f 0xbe2155c71f0555 0x1c9417c47138e46 0x1c5e3b4848085f3))) (q (q (w 0x120238dc76d0901 0x1dc424e44818ede 0x1c763cd856e893b 0x15ba38fc79f0add) (w 0x1e742b747238f32 0x15be3cb856e8e4b 0x1a0230fc7b70c3d 0x1f2c34047698f9a)) (q (w 0x30e3eb80c28d03 0x187a367c7d30d9d 0x1ecc24e461f8fa6 0x1b763ca86dc893b) (w 0x1b32375c74f0dd5 0x1d3c14446cd8e9e 0xaae3a782aa8513 0x1ada3a7c7c70ead)))) (q (q (q (w 0x1f1c2b746b78f8e 0x1bd63e486f48adf 0x1c5a358c7c90d61 0x1f2439147178f92) (w 0x1bde3dc86f68e47 0x1be238ec7b90e39 0x1ebc3ad46f98f5e 0x1d6e3d787748eaf)) (q (w 0x9b2002c7af0009 0x1e44369426d8f5e 0x1b963c886e48da7 0x1d723a9c7910ea5) (w 0x1e4435c475d8f22 0x1c6e3c8871a8d73 0x1bf23a1c7450e85 0x1d1438246fd8e8a))) (q (q (w 0x1d1647280108e0b 0x42244c4890021 0x10040084405880a 0x1db643180108803) (w 0x423b7c8e30021 0x100c00843f987f2 0x101e20380108807 0x42242c4850021)) (q (w 0x21ec008448f891e 0x1dd646880108ee3 0x423c8c8d50021 0x23b40084795917a) (w 0x1e6646c80108f2f 0x423cdc8a90021 0x2034008479d91ba 0x1ebe44980108f3f)))))) (q (q (q (q (q (w 0x423d9c7ed0021 0x3c2494011905a 0x260048492801f 0x1c7a006c00d0925) (w 0x7b4392449383da 0x15be0f6856e8e3f 0x1c72391c1ed0e45 0x4d43ca471d83da)) (q (w 0x1bc5674725827e 0xdac1b6883c80df 0xbcc178872e8f6f 0x1ee618a831103e6) (w 0x24006800f11d1 0x106c23847c79236 0x23a23e4c5b909be 0xcb23e5c13f026a))) (q (q (w 0x16623e6c3af025a 0xcb23e9c22b0cc6 0x17941d147d78e72 0xc6418f857705fa) (w 0x16ec100864f0c4a 0x2b643748a748fdb 0x1ba621480eb06ee 0x20362f184db0c19)) (q (w 0xc7a416c98d0621 0x263a431c20105fe 0x171c237487b8ef2 0x10a444d489389be) (w 0x17dc30748a9912a 0xf72468c5b5117b 0x1a0c4da86a10576 0x15942b1871a87bb)))) (q (q (q (w 0x23660ff831e91ab 0x237642683af1155 0x97419d83d112d9 0x17dc2da893504be) (w 0x25021e8c22b0cbe 0x238e1d782ef074e 0x165c2f2822713ad 0x196c2fb88d10d3e)) (q (w 0x165a472c5bb0ae2 0x16ec2b885f70456 0xa3456a48ed8cbe 0xfc435086a3126b) (w 0x19741e683f513a3 0xb4c16f8a8e959f 0xfd2547c3f707e2 0x2d419f4ad58786))) (q (q (w 0x59c50284f895f7 0x2bfe4b084f695fb 0x2c0610982190e5d 0x9e2581c6830d41) (w 0x1aca16fc2df05a6 0x85c2c44b05822e 0x2c2607b8790960f 0x2a4206ec0dd02cd)) (q (w 0xbd43974b0b85fa 0x7a40f38244961b 0x246c16f87f8961f 0x2c4e17b832c9623) (w 0x19745814117822e 0xf1c1e68844962b 0x35c08a8160962f 0x2c6608d8a0a822b))))) (q (q (q (q (w 0x162a58dc4a90129 0x3c3ca4b1d842e 0xcba58fc009001a 0xf341f94b21842a) (w 0x2c961e283ec9647 0xcb208fc11f1609 0x9b43a04b058236 0x1bea136c3450772)) (q (w 0x23a23a0c1f70d72 0x13ca0a6c147029a 0x17a44b54b2787f6 0xb2c35b87209653) (w 0x1c8617d831c8597 0x27fa595c3d91605 0xadc4dc49ff83de 0xe245734b2d8bae))) (q (q (w 0x162a597c3c707de 0xa741984b318c3a 0x79c1234b33853e 0x1b7c3e24b3583d2) (w 0x2ce63348165166f 0xee259dc3a90655 0x17dc30a4b3d869a 0x2d060318246967f)) (q (w 0x1a8a5a1c00f0f35 0x18c22d4b458bee 0x2d260168400968f 0x91a5a5c06302cd) (w 0x17dc3534b4d8032 0x2d463328922969f 0x292a5a9c7650f85 0x53c1a14a4b8cba)))) (q (q (q (w 0x2c7e4648b1e96ab 0xcba5abc2eb0fcd 0x17f44da4b598236 0x19a43d287c096b7) (w 0x192c1cb8b288f83 0x2d760078402872f 0xf3457382e107e5 0xb04162871896bf)) (q (w 0x17ec11885968583 0xf1c4e88b2e96c3 0x343cc49d18cbe 0x2cbe485800f0012) (w 0x17dc28986390b29 0x1a9a5b1c5b30872 0x2d8c2ca8a990c66 0x10e433085f71496))) (q (q (w 0x194407c89b09497 0xe5c3bc86a09533 0x249c5734b638d06 0xb544938acc96cb) (w 0x85c1234acd85c2 0x292e2d98a4a96cf 0x7325b4c2eb07e5 0x11ba5b5c5b30bee)) (q (w 0x1f1a5b6c5b30872 0x1a6a5b7c4d109b2 0xaec5774b718d0e 0x2dce1cb8b15136a) (w 0x9e44dc85e90d35 0x2dde0068b4896eb 0x2b9a5bcc6330b2d 0xe544fb8b7b87b6)))))))) (q (q (q (q (q (q (q (w 0x594498833096fb 0x1c2e38583e89263 0x2dfe1d7811b1261 0x9e25c0c6dd02b9) (w 0x1a725c1c2e105aa 0xc7a5c2c5d70bb6 0x18143514b878c6e 0x2e261c489f5124e)) (q (w 0x2e2e08984250a25 0x426084810b0021 0x2d76219843b16b9 0x8d2084c0f90211) (w 0x2e362cc8595056e 0x2e3e237802508cd 0x10ee21d81510a15 0x2e462ff83db0d3d))) (q (q (w 0x214227dc4fb0641 0x2c9c4694b938236 0xb741688278972b 0xcb25cbc6111446) (w 0x2e5a5ccc11b075e 0x8ec12d4b978bee 0xeb410d832a9737 0x2e5e2da8b96973b)) (q (w 0x165a509c11b1425 0x194c4e5c5951396 0x16442608446973f 0x195c28f86708b23) (w 0x149e293872a8a3f 0x2e405d801f0129 0x19c6267856a803f 0x5e2395c64509f9)))) (q (q (q (w 0x294203cc0790202 0xc8a528c9270712 0x197c50a43238c96 0x44400580869743) (w 0x2e8e541817302ee 0x19d25d2c6a91115 0x17944934ba78a62 0x2b325d4c60f07ea)) (q (w 0x185a5d5c65b0bee 0x17dc5d44bad8bc6 0x2ebe32684fc9753 0x5e25d8c1430a19) (w 0x26742874bb380e6 0x17844b5499d8286 0x2ede325838d176b 0x2ee63c4892707e1))) (q (q (w 0x2eee43e85a11105 0x2ef60b9803f02f1 0x1a9a5dfc6250af5 0x18b42bd457f8afe) (w 0x18dc2bf4bc18c42 0x2f0e3208a388aff 0x2f162f282070aed 0x1efa5e3c5710aed)) (q (w 0x42c51947bf8576 0x2f2e07b87709793 0xbec32c8ad315e9 0x2bd6025823895a7) (w 0x19542d585711395 0x272e4ac858a8cab 0xfc435182b106fd 0x275a4efc9df079a))))) (q (q (q (q (w 0x1de435186a10f7e 0x2f3e0838a32979b 0x29e25e8c92d0a0d 0xab411c4bd38a46) (w 0x2f5e26f861697ab 0x2bda51cc6431471 0x34c4fd4af78b56 0x26de1ca89b697b3)) (q (w 0x2c325e5c1071795 0xcc419681170436 0x2f6e26f856a961b 0x7ac1954bdd8a32) (w 0x48c2834bdf83d2 0x115c02f87ea97c3 0xfec1fe84c909c6 0x2f8e49787ba88af))) (q (q (w 0x164634e85c30b21 0x2d222e1c0771365 0x26ce18c831d05fe 0x2f825a4c0df02c1) (w 0x26641884be587fa 0x2fa62ff86a297cf 0x2fae35182bd0395 0x24b45f6c7bb0cd1)) (q (w 0x2fc626f88ce97df 0xff428e894511ad 0x2d3e32d8b4e97e7 0x2fd630184350b29) (w 0x80418c4bf78cb6 0x196c2fb869c97f3 0x178432d8b9697f7 0x1684475887911b6)))) (q (q (q (w 0x19a442486a90b4e 0x258449687bd17e6 0x234c4678b270eee 0x2384292852f0ad2) (w 0x15dc1268596972f 0x15c432d85f711a2 0x168443c88db0c92 0x1784334859f0b4e)) (q (w 0x2c9e59389610f7a 0xfe25f9c5fd0d45 0x134c5fec00f0012 0x15ac25f81ca97ff) (w 0x2a6e3248a9a897f 0x218a600c0eb0621 0x2d4c3344c038c9e 0xff42d38458980b))) (q (q (w 0xa4c1064c0787f6 0xffc1fe8b1c9813 0x2ffe26d8bfe9817 0x1a6a5c6c5ad1719) (w 0x17b432486830722 0x303e2ad882a981b 0x1e2a22bc45717e1 0x16dc33647d78fae)) (q (w 0xffc33c86c297e3 0x304e3418b909823 0x19d260ac4d50ad5 0x39c4e24c178b7e) (w 0x306e1778b049833 0x302a60ec07d02dd 0x194c51c4c1f8b4a 0x2ffe4708bfe9473)))))) (q (q (q (q (q (w 0x234c5f280e712ad 0xfec28d852311ae 0x1424026850c9843 0x309632b866e9847) (w 0x2752613c36d1251 0x108c2bd4c298cae 0x14c4610880a9857 0x30862d886471122)) (q (w 0x30b61fd80e709ed 0x2a064538c211501 0x18c4610c201063d 0x34c2e2866f185f) (w 0x21e432383fb09ee 0x22443c387a5183e 0x2f943c28961185a 0x14c4405852311a6))) (q (q (w 0x236c53c852d119e 0x307e02f81648b8b 0x2b9454085c511ad 0xbbc18845c5914e) (w 0x26c632689b09503 0x19a2616c3770621 0x1b40b74c318b4e 0x30d64b08b949867)) (q (w 0xfec070895717c9 0x2dce32e8b7297cb 0x301a61bc6a911d5 0x2d4e2d3866916a6) (w 0x2e52603c2ef1859 0x155429a4c2d8aaa 0x20ac4b08c2c9873 0x234c5f08be50f0a)))) (q (q (q (w 0xff428c852111ae 0x154c4754be5914e 0x2c9c4754c2d8d52 0x233c61688d30d52) (w 0xb9c59f4b2797ca 0x169c2d0887911b6 0x115e22b86690b3e 0x1e1c49687630f76)) (q (w 0xff428a88d717c2 0x1ef422b4c2d919e 0x2e543be89610ec6 0x2f9446788a7185a) (w 0x1ef222bcb271176 0xe344b94b27986a 0xb9c4708ba8972b 0x169c2d0887911b6))) (q (q (w 0x233c59386690b3e 0x22ea593c5250a5e 0x115c4058b27172e 0x1845a94457914e) (w 0x2d4e0068bfe964f 0x2ff23e0c7c11815 0x1f0443c4b97801a 0x167c2d485bb11b6)) (q (w 0x96415983f48f83 0x8044b989f505a2 0x233c3f58b2710f2 0x23842b584df09c6) (w 0x1f0645387c108ae 0x2d4a3f5c5e116e1 0x30da467c4d311c2 0x128446748db8a92))))) (q (q (q (q (w 0x233c22b856a919f 0x1f063e088bb11b6 0x2e5a46dc5f70c19 0x233c2b54b2791c2) (w 0x2d4e1578612919f 0x2a6a5b8c0eb181d 0x2dc427b87771822 0x234c44882ef07f6)) (q (w 0x13da5cbc8a70f82 0x2f961fd8ba997ce 0xbbc5cb835f16e2 0x234c3e08891114e) (w 0x20ac2a588ce96e3 0x1a44361482b81d6 0x20ac27b8be50eee 0xffc1fd8b7111d6))) (q (q (w 0x224445382ef08ae 0x233a3e0c8d30f82 0x115e3e084570a8e 0x119a3e0c4bd0d45) (w 0x10642334435886a 0x229e30f87329057 0x308a467c5bf0cd9 0x16fc33948d389d2)) (q (w 0x115c2e288e68ce7 0x17163418a9a88af 0x18525b8c35f1535 0x16e44154b9789a2) (w 0x183a415c43309a2 0x17f430a4be58c02 0x2ffe223850897fb 0xcfa605c4e90a19)))) (q (q (q (w 0x8ac12e4c0f8606 0xb9c1808a7e9823 0xf1c1fa8bab1706 0x30b622b88e10cbe) (w 0x19a261acbef0a0d 0x30ee4b08c378f7a 0x258a61ac3fd1869 0x19941a14c3d8c92)) (q (w 0x1a742fe8b26987f 0x23ac34185570a92 0x197c61688bb0d52 0x18dc3504b2788ae) (w 0x31061ec895f185b 0x239c3218a3b08ad 0x194418f4a3b964e 0x10c4ce4b27820a))) (q (q (w 0xc7a4cec6650082 0x311617d8c438c9e 0x193c10080f3063d 0x31260408176988f) (w 0xa341304c4b8a5e 0x179416e8bd6989b 0x197c1ec8342989f 0x314e1008c4498a3)) (q (w 0x1e4262ac0e7126d 0x24040068009001e 0x2c2e1e98b0a98af 0x316607981010f21) (w 0xcbc1d580bf0e5d 0xc6a397c32b173a 0x25ba5cec20105fa 0x10c225496f859a))))))) (q (q (q (q (q (q (w 0x316e23384710982 0x166a62ec65b0b29 0x317e2fb859b8cb6 0x3082630c02d0419) (w 0xab412e4c6381a6 0x31964dc831704c2 0x1aea3e9c5710fa5 0x1e7a633c0db01da)) (q (w 0x2064004800d001e 0x133c26b800c98d3 0x2e863bc8ba089af 0x31ae49681230a09) (w 0x95a5a4c1cf1691 0x293a014c0290042 0x14742854c6d8cba 0x16bc3e94c6f8286))) (q (q (w 0x4bc59081f48fa7 0x1c6438a86b90dee 0xcbc01d85069643 0x1f143dd8739125a) (w 0x1af42824c71825e 0x31ce4a0812d0e6e 0x1db263ac5bf10b5 0x31de036807710c6)) (q (w 0x31e60b08b370cd1 0x19ba63dc52d1345 0x31f632c86470b7e 0x13d263fc5bd10c9) (w 0x10a42c54bd997b2 0x143a640c1ed03d2 0x15cc550450f8286 0x7a45a04573964e)))) (q (q (q (w 0x42c46c4aa183ce 0x27ec56148d98ca2 0x320e354886e9683 0x21b44e64a3d947a) (w 0x2a6a4e6ca3d10c2 0x21c4341886d1596 0x4043b649cd939a 0x2cdc0b34a3d81e6)) (q (w 0x29b61188a6c966f 0x2ea642c5f71519 0x2a1c4304c8789c6 0x13d2543c86d0d52) (w 0x26740bb4c899876 0x322e2f3896a933b 0x21ac10085e1178d 0x32362cf864b0b42))) (q (q (w 0x323e5ef83a91629 0x16225f6c92f17d9 0x31fa648c7350f4a 0x268a63fc59f1902) (w 0x44c0bb4c938c96 0x19a45f1832e992b 0x32660f581e9192f 0x325438880531669)) (q (w 0x216c3348c990f8a 0x217c2cf85bb1937 0x3276649886f139a 0x21bc4e68c9b10bd) (w 0x28f40b94c9b9926 0x32560898c9500da 0x21bc4e68c9910bd 0x325664d8c951926))))) (q (q (q (q (w 0x1894552808118c9 0x1784646857710ca 0x21bc100864b10da 0x319664a8c9d1926) (w 0x15d42fd89b91365 0x1bc2f0860d147a 0x219443584df0ae2 0x319442d85a70b46)) (q (w 0x192c4368c9d192a 0x1db2037cc9310de 0x26ce004800d001e 0xea4632cb4f10d5) (w 0x1e845ef86791902 0x1ef43dd87390c3e 0x321a649c6690f8a 0x5bc3f08a3d013a))) (q (q (w 0x2c3c0298061057e 0x1f1441f8711166a 0x32643348113025a 0x32564e6885f0b4e) (w 0x32340f681eb1925 0x273442f8c9510b6 0x14bc432853110de 0x1be037851d10d2)) (q (w 0x324e197812310d1 0x323e0f581e9191e 0x46c4348b73107d 0x7740708161126e) (w 0x1b74436855b1042 0x1bc4008c8f0e6e 0x219a647c9cd10be 0x323e6478c958aa6)))) (q (q (q (w 0x323664685a710b5 0x1f1439c8aab17bd 0xe344e6885f0cd2 0x2f5a555cc8f10c2) (w 0x15dc103827905aa 0x178434d86330d0e 0x21841c6864b10da 0x3234432859f191e)) (q (w 0x167c4b846879556 0x2aae343886f0c96 0x1a1c437864b12e1 0x1a1c2de886e991b) (w 0x48c19745bd991a 0x24bc4bf8c92991f 0x219403182470e0e 0x79c0f581e90b7a))) (q (q (w 0x200432589cd10be 0x2aac343886f00de 0x1a1c4378c8d18ea 0x16f61038a0080df) (w 0x1a1e27285171361 0x25fe2fb865b1429 0x147a4d8c5a310d5 0x129c211451f8c8e)) (q (w 0x191c29889a2942b 0x2aac64788009557 0x273442f81eb03d2 0x21aa555ca4d10d2) (w 0x1e944b885ab18fe 0x21a43238aab0e6a 0x7ac30f4a4d949a 0xe244934aab83da)))))) (q (q (q (q (q (w 0x17dc2c7886a98eb 0x29346414c7f8be2 0x2ee2037c06f10e2 0x1bc430886d1712) (w 0x28f651e8c769713 0x219a63bc1130a25 0x3236069810509ea 0x2e72273c4e71531)) (q (w 0x59a54cc64f06fa 0x1b451e4c9383b6 0x31c3b64a3d8c9e 0x2a8c3b640c78042) (w 0x10432788630c4a 0x25bc2dd825904c2 0x1bc430886d1532 0x31c41f48638402))) (q (q (w 0x273442f8c990236 0x21bc010876d018a 0x28340b340c7949a 0x219403f87e103b6) (w 0x3dc41080c70b42 0x843b680f910ce 0xacc15a886301a6 0x10451e823b1002)) (q (w 0x16ec130825900a6 0x21b41008a9912de 0x2184526886f139a 0x31e5c4886b00de) (w 0x2c3c1f6c2bf07d9 0x218433487c50e22 0x2e2443585a300de 0x1f823b6ca4d10de)))) (q (q (q (w 0x1c4459a805d156a 0x46c3e289f5107e 0x3264334876d0226 0x217c037886110da) (w 0x2e2443585a3139a 0x31c42d8a4d10de 0x44c646816e80df 0x1c444b08b3500a6)) (q (w 0x326433487c50f7a 0x216c2d189cd10be 0x21bc5c4886b018e 0x17c4546476d949a) (w 0x2c3c2c48865057e 0x1cd438687a51542 0x200403783a917be 0x217c0f681e90eda))) (q (q (w 0x31c42d85a3139a 0x29344378b8910d6 0x27d44938a4480df 0x269a063cbb90f12) (w 0x4fc619470d878e 0x1db632c8a488e6b 0xc3a3f0c5fd172d 0x79c0f5883f8d22)) (q (w 0x2654555806f10ba 0x2736101826090c7 0x165c269822d0889 0x17dc5d5861518ba) (w 0x15c435488610cb6 0x16842d3886b10b6 0x167c27f886d10ca 0x17dc20c8c5a947b))))) (q (q (q (q (w 0x26c442d4a458b3e 0x291430a82e71756 0x13fc43686a910c2 0x28f426f859f10ce) (w 0x19a44338a3d0a42 0x21aa42dc8630f7a 0x149c4328c810b62 0x21bc32288630f46)) (q (w 0x323a293c86710b6 0x26f24d8c1eb03d2 0x219c4d8885f0cb2 0x216c43788630e66) (w 0x19d2431c5270b3e 0x167c43188010a56 0x219c42d886f0a4e 0x14ae2978bda8a4f))) (q (q (w 0x1e8433c8c8118c9 0x19a43de87bb1556 0xea42958865147a 0x216e53d886f17be) (w 0x1ccc4ca883f1555 0x21740f381eb10b6 0xd7c543483f80de 0x21740f381eb061e)) (q (w 0x216e41f885f00de 0x208435487a710c1 0x216c396877f15b2 0x217c037885d10da) (w 0x2e9a42dc527107e 0x19644ea48638b7e 0x21bc41f885f1363 0x216c43785b710b6)))) (q (q (q (w 0x216e2df8970907f 0x13d24dec6590cdd 0x28f639689d58efe 0x20fc40080e713fa) (w 0x149e037885d0a4e 0xc3a41fc0e709e9 0x156c4104a4596e2 0x21c427a8a4981d6)) (q (w 0x2936037885d0a4e 0x2912514c52f1451 0x1bc42e81e703d6 0x1ddc36086c30cf2) (w 0x7b40f58a4d0f02 0xc4a522c52710e2 0x21740f381eb1492 0x291464a4a4980de))) (q (q (w 0x5c2293c52710e2 0x198c5364a458102 0x149c6148868949b 0x1dc0bc4a6d8b6e) (w 0x26ce43689b2950f 0x44c0a1832f10bd 0x149c43481eb03d2 0x154c52488669543)) (q (w 0x2a8e39989951493 0x1bc42e81e91382 0x1a743d08c7e9557 0x29242858727084a) (w 0x2aac42f86650d06 0x149c43481ed03d2 0x149c58a88689557 0x2a82555caab0752))))))))) (q (q (q (q (q (q (q (q (w 0x21a428e8aab1546 0xb42114aa18a4e 0x16242298864805b 0x17a44358bd70b1e) (w 0x59c36a82bf0bee 0x1de4430836b03ba 0x17c44ae885f14aa 0x7a4581869d0752)) (q (w 0x1c9c3d081ed10da 0x37c189872d0dba 0x2a84400855b1042 0x79c037885d03d6) (w 0x1a0c29388690cba 0x114e271856a83d7 0x21bc5248995186d 0x21c40f5859f14da))) (q (q (w 0x7ac5368c8283d7 0x1a742fb844683d7 0x26cc3448c6d11a6 0x163e2b58a7d09b6) (w 0x21a432e851d17ba 0x19742c746d58a4e 0x163e293886917ba 0x1a8442f83a912b9)) (q (w 0x21740f381e914aa 0x149c434865d00de 0x21ac2cf85889043 0xa442f885f70aee) (w 0x7b40f483f30d46 0x21b45b285e505c2 0x218429388690cba 0x257442f41ed83d6)))) (q (q (q (w 0x18cc0f683a9078e 0x1c9c3d088210c46 0x145443380e713fa 0x21a40f381e90b1e) (w 0x20040f588610a4e 0x1be037885d0daa 0x1c7a0f3ca3b1015 0xffc38e41e987fe)) (q (w 0x7b61ff849283d7 0x1c8a249c3ff0add 0x19044b543ff87fe 0x15be0828c588a4f) (w 0x26da2c7c2eb1645 0x19243f546d58c9e 0x145e28b882a8e3b 0x2d8a38fc64f1739))) (q (q (w 0x192c5ba47238cbe 0x200632f8bcc8fd7 0x23a2405c2ff188d 0x2dda038c88900e2) (w 0x2a5c5dd4821801e 0x1884301869c9057 0x20b4334485d8c46 0x1ab603786ac905b)) (q (w 0xd7c27a89990629 0x304c577485f8d36 0x21962ad882890c3 0x300a433c92d0a09) (w 0x1294016486981f2 0x1784435c5750aee 0x21be32f8b2a90db 0xcaa438c12314e9))))) (q (q (q (q (w 0x16221a3c345068e 0xa8414f89b393e2 0x27c62148586936f 0x18fa4fec12302c5) (w 0x44251dc6830cbe 0x159a524c00b000e 0x2a8638b8a6d8f1a 0x144a551c4290a0d)) (q (w 0x13ca555c65d09d2 0xbdc1974ab58d5a 0x1b440774b0f824e 0x116a368c06f0d5e) (w 0x2c5621385030966 0x1d02595c27d03ed 0x9f407280e701ae 0x18c124824702c6))) (q (q (w 0x4045d9474180de 0x4dc0798172966b 0x2dc65f7850496c7 0x1eca5bac52502f1) (w 0x1fdc0068009001e 0x49c09786d096ef 0x19742894b898246 0x2e761e686a0972f)) (q (w 0x2e9e01f80430a15 0x293e3308439149d 0x2ece08e85630a09 0x1aec5dcc75f0861) (w 0x5940b0803501ca 0x13da08ac06f022a 0x1c5c35880e5081e 0x45c01d84310eb2)))) (q (q (q (w 0x2f8408a81ad0662 0x1ce436f8961125a 0x1f143de87bb0ac6 0x1bc08e866916e2) (w 0x137426a8008822b 0x2eee0eb8164881f 0x1bc3dc4bcd823a 0x2c060378b008f73)) (q (w 0x12357c06f0d5d 0x1bc358400580de 0x1aee03786ba8d63 0x1ae2359c06f0d65) (w 0x1bc38c46b980de 0x1c5603787148e33 0xb0235bc06f0d6d 0x1bc16542c180de))) (q (q (w 0x9b6037826c8597 0x2c3208fc06f023d 0x1bc3974b0d80de 0x2f7e0378c668e5f) (w 0x97a037c06f1641 0x23a42dd806d0452 0x3c407d88e89643 0x26604c81c097df)) (q (w 0x1b120e0cbdf0901 0x1aec2404c038d5e 0xcbc30e85889867 0x1f143dd87390f42) (w 0x19940a4850c986f 0x178430b4c4789d6 0x319606f883098b3 0x34606885450325)))))) (q (q (q (q (q (w 0x15160a08ba702e1 0xfca5d3c4470a15 0x15e2633c297051e 0x2f7c0f64c7f8412) (w 0x4c2640c4290856 0x2fc36841318d62 0x21ec11189c69907 0xdac60049c78672)) (q (w 0x3642058c329803 0x109c27a84f301d2 0xac0bc4c8d8856 0xcb2647c423004a) (w 0x195264ac2ef0246 0x1afc3de46558bae 0x326e17388869933 0x17542eb84df0c19))) (q (q (w 0x15d40168576993b 0xb62ec85d5090e 0x326a5c2c65b1709 0x2fb44a04c9f8b4e) (w 0x328e2d485969943 0x2aca652c1eb0ed5 0x192c34d4ab38202 0x246a653c5d50bb6)) (q (w 0x15d4443866b1862 0x121c47b84230402 0x1ef429785d90baa 0x19ae48084f512c2) (w 0x32a62d18201110d 0xc6c06981050cd5 0x15da335c631063a 0x19bc48d8ca99952)))) (q (q (q (w 0x32ae2ec85d50b3e 0x34c0828c891201 0xcce0968332995b 0x221c42a8429042e) (w 0x14bc17383cd11ee 0x32b439088b50752 0x244c559866b1956 0xfac28e890b170a)) (q (w 0x19ae32785311236 0x5cc18e80cd0e89 0x167c65440cd977a 0x175432780cd195a) (w 0xfac3358ab30bb2 0x29e2066cb851226 0x33448d466b8cd6 0x2fb419540cd8cd6))) (q (q (w 0x19ae2d182ef042e 0xea433583c71169 0x227c5c289131936 0x3140bc40cd819a) (w 0x1cc41244ab382ee 0x246a398c2171382 0x2702066c0cd14f2 0x108c2bc4ca9842e)) (q (w 0x19a454589449957 0xf341e38855116a 0x2a2e29788f70852 0x121c545851d165d) (w 0x2e144898491091a 0x14c40664a8b819a 0x326e2d18c9a819b 0x244c066891b1516))))) (q (q (q (q (w 0x16dc48d40cd970a 0x32b60ea81669517 0x31e2501c2171405 0x2ddc18c81d501a6) (w 0x227c44382e504aa 0xfac1d48c1b1406 0x46c2cf8b851226 0xf3442a83c7116a)) (q (w 0x123424880cd18d2 0x9562cf8bed090e 0x7540b280530791 0x221c10782e516ee) (w 0x306c5018331113e 0x19a43e287390dbe 0xf1c42a88b50236 0x33463483a9079a))) (q (q (w 0x244c243848d0922 0x244c64d8255170a 0x148c01640cd970a 0x183433a86b508c6) (w 0x246c12ac6430b6e 0x17642ea85d7019a 0x17542eb8254819b 0x1d9422e42558bb2)) (q (w 0x23dc030824b0e1e 0x12341758b77057e 0x15d420484870922 0x13242ec857703de) (w 0x32742eb85d50c1a 0x7540b243c9910e 0x50c42a8c6907d7 0x44c2148b2f029e)))) (q (q (q (w 0x22d4204833908b2 0x7bc10782170afa 0x1c443b2824b0492 0x19a43e287c30dbe) (w 0x1754248848d090e 0x16e447b80610bb2 0x221c06682bf0792 0x124424682eb16ee)) (q (w 0x95448d8c9b090e 0x117607381628793 0x18842eb85db0d3d 0x58a066c0cd0792) (w 0x258427943c98dbe 0x1c3e10b824888c7 0x2bd619d8af50679 0x33264dc10316e9))) (q (q (w 0x296c65340cd85ce 0x1a7a13bc277123e 0x10942cd4ca78cb6 0x1aec5dc4caf841e) (w 0x32c601584229773 0x167c64f8c9d11ed 0x16ac5cf4cb38cd2 0x17642eb8cb31236)) (q (w 0x116a2ecc0cd1226 0x327c0308249195e 0x183464e84c911ee 0xb9c5bb88870b52) (w 0xafc32a891b05d6 0x124424684870bae 0x1c4406689130baa 0x17643e187650f8a))))))) (q (q (q (q (q (q (w 0x15dc6308574819b 0x3ee07d816e891b 0x176607981010e89 0x29c232ac0f502e5) (w 0x24b45f047458096 0x197434e4a718f76 0xb25bbc5d70bb6 0x154c2eb89b50c42)) (q (w 0x2324354891f193a 0x190c01640cd819a 0x148c29680cd1236 0x246c33a80cd1236) (w 0xbcc580402d819a 0x300c03240cd85e2 0x10bc09785069807 0x32762dd802c98c3))) (q (q (w 0x327e32f83d90d41 0x32be2eb83a90d45 0x1e84598cb310655 0x1f143dd8cb38e72) (w 0x244c45a82170cd2 0x1a7265accaf170a 0x175c2ed8cb50cbe 0x244c5bb890b0852)) (q (w 0x221c2dc88f7170a 0x2a2c016859f193a 0x2c04122402d805a 0x32765bb890a9517) (w 0x183a65ac1ef061d 0x32de01685d50bae 0x111a65cc92d1545 0x197c50440498092)))) (q (q (q (w 0x242a504c5d70bb6 0x17c5bb845b0852 0x301447b84c90fee 0x2e1448984df09c6) (w 0x175c30786130b3e 0x95448d802d0baa 0xbd419547f79032 0x242e580858a9033)) (q (w 0x1aca5bbc6b90581 0x1aea5c2c715042a 0x314a602c1190242 0xec35d4cbb81a6) (w 0x32fe1e283f4997b 0x330612a8c891235 0xb42ea85d7158d 0x5dc03685d8958f))) (q (q (w 0x247a2ecc7f702e6 0x85c598491f8d52 0x1a7432d89130852 0x1ce42eb85db195e) (w 0x19a43dd87a10f8a 0x176e45a82551236 0xbec32f8a3502e5 0x28d62a9864b0fee)) (q (w 0x2a8c44381130bb1 0x244c26f88f70bb6 0x28d42b589b50cb6 0x258449684f501a6) (w 0x240433487bd0f76 0x246c27f85d70aa6 0x246c563891f04aa 0x141a2ecc8c904aa))))) (q (q (q (q (w 0x158c4b0892d191a 0x19a45b887bd0f76 0x95448d88e10b96 0x14bc29288f71202) (w 0x22d44c58855025a 0xfdc1c588391412 0x15822e5c7f7005a 0x1fdc2488487020a)) (q (w 0x121c27885608bb7 0x15cc30744878922 0x1fdc01685d50bae 0xe2c34784871202) (w 0x2bc4067802d07ee 0x176c5de817302aa 0x262c1fb838b0b96 0x176413b8a090d1e))) (q (q (w 0x55627f87f7005a 0x215213bc55b1071 0x121e1d483cd1282 0x184a248c0811125) (w 0x3ac13b457389c6 0x247c2a989011982 0x246c0aa889f1192 0x2fb4243427784aa)) (q (w 0x9dc50488b507ea 0x246c0168155113e 0x32da016cc9d04aa 0x1622016c02d0b3e) (w 0x1dc07d41558c32 0x95601d824881f7 0x320a13bc431006a 0x24b45b885030072)))) (q (q (q (w 0x121e0f386690f76 0x61c34683cf06b9 0x1dc44fb8279001e 0xbec04e80a10146) (w 0x12d428345cb805a 0x1aec21785068bab 0x104427945d7980a 0xad411c45d98eaa)) (q (w 0x31441ec81cb008e 0x20d42ad89168bb7 0x209c628881e8d1b 0x9ac38986c28fef) (w 0x17d42c448398ba6 0x221e26f846a90ab 0x227e2fb865b1369 0x1aec283805504a9))) (q (q (w 0xf643514255980a 0x174441c48b58bee 0x209c56488289073 0x229443788469193) (w 0x92c14e822091c3 0x156458f48f7848e 0x156c41349018a96 0x17f42ac80089227)) (q (w 0x5140a586a30f2a 0x20a442385db07b2 0x246e0168537114a 0x141c48fc03b048d) (w 0x25fa504c12100aa 0x99417c497f879a 0x16e462c4a3583ee 0xbec2ad87f6958f)))))) (q (q (q (q (q (w 0x216417d8c508fef 0x16042ed4af19172 0x92413182209663 0x88647b8b2b03ee) (w 0x229442382fb1661 0x1bec1108b710226 0xff435886ff0d72 0x1c443dd892d0a06)) (q (w 0x2cc618386690f8a 0x98c14183bb07d1 0xeee59581f704ca 0x2bc23fbc7f71225) (w 0x91c10787f70d52 0x1cf437d8b310776 0x5640ad86b10d72 0xc1c64480e101ca))) (q (q (w 0x44c3e287110e9a 0x47409081190246 0x24b428183fd16e2 0xc623fbc6690f76) (w 0xfb41254af183de 0x232458b838b15e2 0x34c070815b07db 0x4743fb83df1912)) (q (w 0x1c445b881130246 0x12023fbc6690f8a 0x1ab441c8b470966 0x48c1fd8c05000a) (w 0x176a578c5010232 0x2cc6452884705f6 0x132a62cc4730acd 0x2cc41dd824b0592)))) (q (q (q (w 0x2bc4356847b168e 0x1cf4280811d0226 0x1bec11085810ee6 0x48435886ff0d72) (w 0x159a1ddc3070246 0x484358878d023a 0x13cc1dd847308ea 0x1f14388874d0f76)) (q (w 0x1f0c3b287bd12c2 0x35c07287f70cd2 0x566644815b02b2 0x48c08983df07d9) (w 0x11d462c43bb823a 0x1c441dd815887db 0x38406986690f8a 0x8820accc8902b6))) (q (q (w 0x1e3c2c086f50e02 0xc1c2b385db0f1a 0xbec424847d08f2 0x4740ad815908ae) (w 0x1c4408981230242 0x3943fb86690f8a 0x2cac50441599912 0x95637e82550d76)) (q (w 0x1be400281f71411 0xeee49682671072 0x88223cc6810d85 0x1ac435c86ff0df6) (w 0x18c214842b08fb 0x132e2b384750bb2 0x167418e860513ed 0x196c361820f05da))))) (q (q (q (q (w 0x23140f687410ae2 0x14e42ec84290856 0x20a4327856708ea 0x109407080d30dbe) (w 0x1e4c3fb8507096a 0x35c0ac8c3504aa 0x1eec4968c8901ca 0x258418387c50e22)) (q (w 0x167601686690f7a 0x12d43de89610995 0x30d412a87930a0e 0x1eec49680e501ae) (w 0x132e33487c50e22 0xb0412581ef1885 0x1ae436182ed05ea 0x18c214842b03da))) (q (q (w 0x11fc23a85390bb2 0x34c2ce84cb0ace 0x1e4c3fb8507096a 0x35c0ac8c3504aa) (w 0x1eec4968c8901ca 0x258418387c50e22 0x91a265c6690f7a 0x1bec10b870f1656)) (q (w 0x11aa2cec6b91772 0x131c2dc8a8d0166 0x13842a58b1f0bfa 0x5940ea80b38fd2) (w 0x141c21287c50dbe 0x20a420487bb125a 0x13cc20588bf092a 0x1a0633487bd12c2)))) (q (q (q (w 0x22fc340805d0165 0x20a424084950816 0x9542838425118e 0xc1c3e28711186a) (w 0x1ef44b084f30812 0x19a43dd892d1766 0x1a0601687228167 0x23ea380c5b9110d)) (q (w 0x1aa438088ab0d02 0x13cc0298409084a 0x24b428387bd12c2 0x1b7c5e680630f76) (w 0x2be2391c6690f8a 0x1545dc8723042e 0x132c0598bcd00c6 0x3843e286df0e72))) (q (q (w 0x30d464480d701ca 0x24b40ac8507096a 0x2ce3fb86690f76 0x1c4463889ff1411) (w 0x132e3dd892d0f8a 0x12d420884750acd 0x9543c987550a0e 0x1c443dd892d186a)) (q (w 0x258427983070f8a 0x2ba391c6690f7a 0x1c64163824b050a 0x11fc29c86c305ea) (w 0x884108809b0ace 0x1bbc37f86fb03c6 0x1ac435c87410d92 0x113c215816503da)))))))) (q (q (q (q (q (q (q (w 0x13cc39180630852 0x1ef44b086cd0dbe 0x1e4c28384b501c2 0x39406b8c3504aa) (w 0x1f1438887bb125a 0x26e1ef83070cd2 0xe2c2658b071771 0x174441b83bb0c9e)) (q (w 0x1f1438883070b9e 0x2152057c7bb0f42 0x280c19783b50c3a 0x9220f1c115042e) (w 0x209a1ddc2471656 0x1f845a1444f93a2 0x1f9c5ab807500d6 0x152c029816503aa))) (q (q (w 0x1c8445587010b72 0x1b7c327844f0716 0x24b428384250f8a 0x258427984090f76) (w 0x78c01686690f7a 0x1ce420880af092a 0x1ec43aa85070f42 0x1eec4968c3504aa)) (q (w 0x13cc18387c50e22 0x1ae33487bd12c2 0x1a5403ac55b1239 0x99c41b873b06f6) (w 0x1ae42e685d304d6 0x1ac205842b0902 0x258404d8bb309e6 0x38406987bd0fa2)))) (q (q (q (w 0x30d412a8507096a 0x1eec49680e501ae 0xc1c33487c50e22 0x32240ac80b307be) (w 0x1144356406b8fee 0x6240e1409b802e 0x2f2c156804704f2 0xf1459283390daa)) (q (w 0x47443a88410e42 0xe2c32781130246 0x21bc5d240af805a 0x21dc42080b390ea) (w 0x208c091811d015e 0x2be0358c8901c2 0x220c2b8865b1719 0x1ab40acc031085e))) (q (q (w 0x70e212887910fa 0xbb418e83991749 0x7a424085390d86 0x10a421586b90d76) (w 0x21e405983250386 0x21dc25a864f110a 0x172c0c787708167 0x8c4149820b04f2)) (q (w 0x16642ba857b0fc6 0x198c2b885ad03c2 0xc401a888302ca 0x1e343c986b10bae) (w 0x1094327887907da 0x210420488770a0e 0x29b2018c02d092a 0x78e25a818f8d62))))) (q (q (q (q (w 0x102c43e803102b2 0x21e442080b308ea 0x24b428384250a0a 0x1144380887c8063) (w 0x10240188bcd00a6 0x39406987c50dbe 0x3224070882301ae 0x24b40578507084a)) (q (w 0x1ac43b86690f76 0x19a43de896109e6 0x210432d8b5e8063 0x220c35d84811766) (w 0x21e40e184290856 0x12d406b80e5110a 0x24b405785050a0e 0xe2c39086690f76))) (q (q (w 0x208c018864f01a6 0x13cc0358c8901c2 0x2ce33487bd12c2 0x63e25a8879031d) (w 0x2da20acc42502b1 0x1f8c586827b124e 0x221443c81d5035a 0x14c38041c3805a)) (q (w 0x63c0e1816504cf 0x102c43e81591772 0x1b7c39c88790812 0x109406b80e50f8a) (w 0x2bc2828507096a 0x21d433487bb125a 0x193c069838b0e42 0x322407088230062)))) (q (q (q (w 0x13cc059847500d6 0xc633487bd12c2 0x228a035c95f1085 0x2be446884310de) (w 0x39c44780b38d52 0x2dc408e81231912 0x3c3d741598062 0xeec1078ae2831f)) (q (w 0x39c0ad888d1086 0x1c4435c86fb1912 0x46409181130f8a 0xff45b8811d0242) (w 0x19a43dd892d0a06 0x56e07284f48233 0x1ef44b081590232 0xbe208cc0310cd2))) (q (q (w 0xe3c57341598d72 0x156c45141c396be 0x223c35480e713c2 0xbe6644803101ce) (w 0xdee004800d031d 0x14d42b584a10f82 0x11d429b85d9089a 0x113e01684ff09e2)) (q (w 0x141c0908af109e5 0x22444968481096a 0x55c2278c59113a 0xa2c106444f8f26) (w 0xd7c2bd800907e6 0x225434a85b90bfa 0x13cc204840b0932 0x15945d98481092a)))))) (q (q (q (q (q (w 0x18cc33c8689089e 0x197c35086a30c46 0x1d943e88961078e 0x27842ad88a30f86) (w 0x1c443dd892d04aa 0x224444e80d70f8a 0x199c33487bd0232 0xc464480e705f2)) (q (w 0xf3422744cb805a 0x99c2ce444f9086 0x102c44a8115085e 0x2ecc24084f30812) (w 0x2f8421284b5089e 0x95417c84cb111a 0x39c06b8891113a 0x25843e287111912))) (q (q (w 0x1d943dd892d0f7a 0x199c01886690f86 0x1ef44b0815b0232 0x20fc43941158cd2) (w 0x19a43de8961022a 0x156c40e40318062 0x63a0adc7fd0233 0x2b0a0c7c4d70012)) (q (w 0x137c2334255805a 0x88217cc5b304cf 0x124c0f686f30e0a 0x3f417d8b40889f) (w 0x223c46488a50c9e 0x109c61944cb805a 0x31d41fa44d7881a 0x16622e5c02d07ee)))) (q (q (q (w 0xf0c13c45998466 0x1b26016833d077a 0x2682377c0151699 0x1744361470585f6) (w 0xb0c38a47238ba6 0xa06140824a8587 0x22a239dc01b08f9 0x15f42bc85710b72)) (q (w 0x137c2dc84668e7b 0x10a447b47418a5e 0x2c4601477388a2 0x14604e80508f83) (w 0x17dc04ec57118b9 0x10a465247e78b52 0x1c6c23c47f7884e 0x1b0a23cc4270fee))) (q (q (w 0x7641f447f783d2 0x1c5412483b11806 0x79c35c86b30582 0x245a1d8c1e71602) (w 0x197c1a148499552 0x209c1c988a490ab 0x27fe0168ba09193 0xb0a3bcc02d0ef1)) (q (w 0x1e9c46342c3858e 0x282601688b3106e 0x22e448b865f154d 0x2dc41a4aa78d52) (w 0x178454d857d0ae2 0x1024554c02d0c92 0x92414d820f154e 0x19e433f82c10e2a))))) (q (q (q (q (w 0x3204205876b0d86 0x3ac213842908a2 0x19a43e287110f76 0xc2c0f881ef084a) (w 0x2b8e2ad882e954f 0x2bc62f085b90af1 0x23ea583c1ef15c6 0x2c1c40e8b0d8e82)) (q (w 0x1acc21280eb154e 0xe407680db0d72 0x2584279840903ce 0x2a9e35486690f7a) (w 0xc2416086cf0761 0xec60f386b905e2 0xf941b483611515 0x126c5dc83b1061e))) (q (q (w 0x1dcc35684730932 0x1b04388874d154e 0x1ac437f81310f8a 0x79c06d80ed0072) (w 0x19a43de896109e6 0xec403a88368763 0x24b428186a901d6 0xec63348b710f76)) (q (w 0x1dac361867b0d55 0xc2c2138c810816 0x1dae0b7880e8d9f 0x24b428184250e01) (w 0x258427984090f76 0x14c3b580530f7a 0x2c042c482a10492 0x1a5433e86190e2a)))) (q (q (q (w 0x1f1438881130d56 0x282435987a10fa2 0x1ab42398bb90932 0xe43de896109e6) (w 0x24b428181e716e2 0x1b3c150c6690f76 0x1acc06981f1061a 0x2f7c3ec80ed01b6)) (q (w 0x140c27981e70072 0x25845b887bb125a 0xec450486690f7a 0xd94580470181d6) (w 0x11cc5dc8a090542 0x1ef44b084f30d5a 0x140c0f38b710072 0x1aac33487bb125a))) (q (q (w 0x1dac1ba82888ed7 0x1ab424d8499048a 0x1c4435886ff0ee6 0x24b428180390f8a) (w 0x13cc0f38b710f76 0x1aac33487bd12c2 0x91c1618c028513 0x1acc150876b06ca)) (q (w 0x1ac437f87731412 0x1ef44b084f303ce 0x24b42818b710072 0x19a43e287110f76) (w 0x262150c2890d56 0xb1c0c183b703ca 0xa24150826504c6 0x1b2c39f81310dda))))))) (q (q (q (q (q (q (w 0x11cc35986f10dc6 0x1bfc3b986ad08ea 0xe43e287110d62 0x2dc43dd892d0a06) (w 0x19a43de896109e6 0x1f64069870103ce 0x36c076803917be 0x1eec496850303ce)) (q (w 0x3ac1d8866916e2 0xa7460182468133 0x79c35987150586 0x322401880988307) (w 0xfa40d8819c8133 0x7dc595836f050a 0xd8c58041b183a6 0x2c40db83e906de))) (q (q (w 0x79c12582451806 0x5fc0ce41b783a6 0x2ee40db83e50582 0x1ab423984970936) (w 0x1bec41c81b10ee6 0x1ae400281d30dfe 0x6c64181310d62 0x26401881e709e6)) (q (w 0x1c443a68c89017e 0x25843e286cd0dd6 0x24b428180390f7a 0x6c65b886690f76) (w 0x6de4048741117d 0x22aa0f2c7790671 0x794144c8070e82 0x2ee42fa8589041e)))) (q (q (q (w 0x19ec64686ad08e6 0x109435586950c32 0x79c35d87d90f62 0x1cea0f2c4f30812) (w 0x79214ec42908a2 0x9ec1318283050e 0x1437d883903ee 0x79c00c8c830d72)) (q (w 0x1f444b080bf0226 0x140c01c87a10f7a 0x2dc433487bb125a 0x1aec3ec86aa8033) (w 0x2584279801b0543 0x140c0f380390f7a 0x2fc33487bb125a 0xd9c38a42c796e2))) (q (q (w 0x2c40d7819d06f2 0x914601821303a2 0x6be0f386b30496 0x74633e83670d29) (w 0x1c5413d837903c9 0x7960e881e70d66 0x7440f282630305 0x126c5dc82c7035e)) (q (w 0x20e423984970932 0x320c09880050d5a 0x64279801b053a 0x1c4405f811303ce) (w 0x25843e286cd0dd6 0xe43d087bd0fa2 0x19a43dd892d0a06 0x25a417c400596e2))))) (q (q (q (q (w 0x6640488bf118a 0x26464480310009 0x1f0412440058362 0x2c040c182448073) (w 0x79c01c409983ce 0x91410887148073 0xc3c1f2836906c2 0xa9c15541af85de)) (q (w 0x1bc16083ad0422 0x1b0c20584d70cfe 0x17cc27a8c8109e6 0x258439c84270852) (w 0x1ae43dd87230f7a 0x19a43e286bb0f62 0x1cba0d8c1f105de 0x11cc55a41e5842e))) (q (q (w 0x794163cbb9054f 0x6bc0f881b109ea 0x1f1436087110e72 0xbbc39187bd12c2) (w 0x6be35986690f76 0x1c520d8c3490ed1 0x1b0c108827f0692 0x7a4123824b061e)) (q (w 0x13d427984510d9e 0x1f1436087110852 0xbbc39187bd12c2 0x1ae435986690f76) (w 0x79c0d786bb0fb2 0x1a642be41e58062 0x79c150427f8c92 0x1624154806e8693)))) (q (q (q (w 0xd2434a86190cfa 0x12645dc82171952 0xc3427986ad08e6 0x1e843e8873903e2) (w 0x6bc3dd82ef0e46 0x1ef44b081e509ea 0x49c09786690f8a 0x7a21a4c03103ce)) (q (w 0xd941ba86c30132 0xbbc39182a10d22 0x207a150c1e70d72 0xa8418743618ab6) (w 0x79c0d781e50692 0x1c4409781270062 0x1eec17787c50d82 0x7cc4bb41af8cd2))) (q (q (w 0x1b040d781e581da 0x214a0d7c6690f8a 0x18b42b889b91826 0x2a6c2f0873d04fe) (w 0x2124150c02d0c92 0xc9c3618679084a 0x10242288249041e 0x1eec0f78b2b09e6)) (q (w 0x25843e28711025a 0x7a437d86690f7a 0x10a409781270d72 0x92c22884f28693) (w 0x6741a786c286c7 0x102c1238089064e 0xb241f384f308a2 0x1b1c375812d07ca)))))) (q (q (q (q (w 0x1ae40f486b30dc6 0x121c1a483630852 0x24b428181af1912 0x1f1438887bd12c2) (w 0x19a43dd8127025e 0xc40f3800516e2 0x4bc35d87d90d56 0x79c0028b71024e)) (q (w 0xb1435540898062 0x1c441a483630112 0x6bc3de89610f8a 0x79c09786bb0fb2) (w 0x140c5b881270062 0x1433487bb125a 0x1b0c33d8c8c8113 0x11441dd83270e46))) (q (q (w 0x1c440f4808909e6 0x121c3de89610f8a 0x1ae437d81af1912 0x4bc01881e7024e) (w 0x24b4281842916e2 0x22600286690f76 0x7dc1228217058d 0x4bc09386b90df6)) (q (w 0x300c0ef819c858f 0x11cc23a859d030a 0x1c4409684f30d5a 0x1ef44b087c50dd6) (w 0x49c35986e30cd2 0xa1435581e7025e 0x4bc35d87d90506 0x121c1638265024e)))) (q (q (q (w 0x1ef44b0892d0a06 0x19a43dd87c50e22 0x1b0a142c1e716e2 0x2ee40f4847b0ed2) (w 0xa141228217064e 0x1f1438882c704ca 0x24b428187bd12c2 0x1ae435d86690f76)) (q (w 0x2dc409781e7024e 0xb1e16486aa850b 0xb1c60182a70b39 0x25843e28711050a) (w 0x140c0d78c890f7a 0x1f6433487bb125a 0xc40f381270d76 0x2240028b71025e))) (q (q (w 0x1a542fa8154850b 0x9140fb828304c6 0x74410b8c030586 0x11dc24c8bb90b3a) (w 0xa1427986ad08e6 0x1f444b087c50e22 0x322424387a10f7a 0x1eec4968503035e)) (w 0x1aec3d886b30cd2 0x79c09386b90df6 0x145b8812f0062 0x58112))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,415984427043277268429660561412),(4,1053962173398220933),(6,1053962173398220935),(7,1053962173398220947),(8,702641815212294172),(12,59849060059348246672703512),(15,62871669684270893469147278),(20,792726454291046533),(22,235),(24,6198651001501764984857),(28,1814678264449886429628391664237996152915349817181549412356),(36,1035941177416278159),(40,59847953106111429574983815),(53,6752319076777224208414),(55,3456759799952514301659015063176339587286056964),(56,74960817064825511073480744),(58,10537107563),(60,972888032578576517),(72,7674768858908179153032),(76,27038962371691806019827908198121344988148683292676),(77,22972210321121080456060934),(78,130857454854342),(87,810716106271916062),(89,6641372837828102619166),(90,792725353370058887),(91,1139539361270186141),(97,15237235799160585879571),(99,15705055413),(102,2150190453584401461496005454520324),(104,116010960257179),(110,10330320812410021150725),(125,761194658957279365),(127,689132662241525788),(132,959366236432547868),(138,50779349004302458756079641),(139,1396149973036507155),(140,86321864343576),(143,14647012062339038109700),(152,163424406791147737239764647940),(166,9150553421901131186296),(172,163425616602537183589726994436),(173,83571205439512),(193,27038962371686654977368224277283319955580394717188),(199,579421832554393842440318910516),(202,56826376422338053885018252),(216,1837536825943212093),(219,7305793464273895686168),(224,2150158272886700134584118252052486),(225,1107991623957209245),(230,130857454641328),(232,1711436585125765149),(241,235235810914898493923309699076),(242,11363577185613537157125),(243,548888),(244,27112816739),(245,26643054691),(246,27381252195),(250,1315075283132653572),(251,1315079681447600132),(271,10847144907794660253702),(272,402943177485957363023024755741180993519620),(298,100617462055062),(307,1044953874296258756),(310,32038895686789422668677150),(313,8781695134059420057773),(315,6612798422729536300421297610293289),(319,1139534963693559972),(320,89464532510089730620424200),(324,7305793458776337465368),(334,27038940047802421913341589439154512993368414502918),(336,5132068658986931459984105943760926),(339,841824919302635256905738534916),(341,130870278536229392593764366),(352,14905446628855839596585),(353,14610298719827592028177),(357,32038895664264827462058000),(367,1053948428160475281),(380,1040450274668888260),(396,103366241058964),(401,139101174407316),(409,257522661221262928768196198431),(412,104465886920854),(416,99517413433477),(419,1396149423549374502),(432,139098824359964),(445,8634058124478226268212),(447,1053948428361777309),(459,16980025517),(464,1135012671898681500),(467,1400652473018236948),(477,732948758678933967724783665156),(479,1053948428495978655),(484,1950072384023330824),(488,1053969318680010888),(494,9335160492370966266014),(501,10330316306611169271816),(502,192420910833694),(508,80273342496835),(511,26374619235),(512,108311694327940),(513,109411205955716),(514,116008275722372),(515,124804368744580),(519,1053962173599064197),(520,1459208065542299652),(521,1459212463857246212),(529,954875284611965060),(536,12027736546106405347334),(538,70126220906302428560302276),(541,972895730502393991),(545,1035945575865450695),(546,963883583378350214),(547,1035941177416278150),(548,1035945575462789254),(549,1035945575865442438),(551,49183545467210357991900559577781944324),(553,1769617),(555,1491011),(558,10330559516384411435016),(561,27985092676),(572,562167075337483281328614104393804201541682),(574,402911604467305548627056548968544038076420),(576,15053020595190753755202),(578,112709740839044),(580,113809252466820),(582,73753182904654541010337960),(583,120406322233476),(584,972888033719558297),(585,26106183779),(590,15680218895398507937804),(593,113260906135695),(607,972891331717488790),(613,58034084720763887610658844),(619,144294679154210597108698960016868626284550),(627,972894630990749843),(631,981902380739747986),(637,73752334196780272759226532),(645,118761685827734),(647,74356907868128918665355417),(648,972895730502197383),(651,118211795869897),(655,136903627546777),(659,139104932954300),(661,1646745),(670,7084351412871190749207),(674,972895727280881799),(695,815235655193903188),(697,130857722839185),(700,129757942939812),(703,9076653866610255323270),(711,106115489849489),(712,9224493568417559273606),(716,74357498236005667501957255),(717,1071984270166769830),(718,27038940035552090550680900675133361399526603145220),(728,16712106215),(734,1139538264241643693),(737,972870438781919365),(738,2072764),(740,136903694819497),(741,12953493680),(746,1540283305202147350),(747,1012738319093439244299231444996),(748,15054074434754645131268),(749,8486326530506013008022),(751,200118431744044),(762,201218077605934),(783,229256362475570),(786,124806717800596),(810,972894627769270419),(821,4464575970687882534953),(824,14497210569),(825,136905708208297),(826,16712007896),(827,977373488384475176),(832,16980041909),(835,118211795820692),(838,126452159528988),(849,1949886),(850,8486322015906839584791),(854,22972247214609227875139588),(855,1751936540138848260),(856,1769950938648330244),(857,1787965337157812228),(858,1121526065158439108),(859,1751958533056086060),(860,1823994134176776196),(861,1842008532686258180),(862,3514711),(863,27985092628),(864,3547445),(865,227057339220018),(868,9076667379610442629270),(870,3547409),(872,163423802254450952530827460612),(873,3318037),(874,100617462063261),(878,3514649),(879,3547417),(880,3219739),(882,3318043),(883,3416349),(884,2535556242401824443232662807896093),(885,3547421),(886,3547423),(887,10920940888539839766533),(890,3219749),(891,3252517),(892,3285285),(894,3350821),(898,100617462005910),(900,2531625),(901,10957658747848140128288),(902,12953510057),(903,89464348038150891925479432),(904,3547433),(905,14757656497436332810258),(906,1783483730447679532),(907,14499618272979467206722),(908,1819512527466643500),(909,14942340130748496445506),(910,16980082875),(911,103366643851433),(912,1098981675453816980),(913,27716837426),(914,7084373967159050666048),(916,2531609),(917,9187451443338951557268),(920,257522660298858166140035997704),(922,824251650810216583),(924,3547447),(928,110514207752345),(929,3350847),(930,118758464233607),(933,74357940935341590908985522),(934,3547457),(935,3187015),(937,3318085),(939,3285319),(941,3285329),(942,3318087),(945,3481929),(946,3514697),(947,262470492037476336092465086468),(948,1837536825943212090),(950,16711852215),(951,80273342496875),(952,756685010740740136),(953,402943173672822258811090086770538495377414),(954,900800198816596040),(956,12819292332),(957,137455463809135),(959,3514709),(961,187472571580438),(964,12953493677),(968,954843394345042004),(970,864771401797632064),(971,1134987379439861884),(972,963850593599782998),(973,819735405523927094),(974,1035908187637710950),(975,684627416702812184),(976,3383655),(978,3481959),(979,128655813959837),(983,810728206269186100),(985,657604719426961424),(986,128658364006559),(987,1134992872366907445),(988,51177427936563469212387987541813526534),(991,1108016912255041711),(995,1117012568181407864),(996,118760745795717),(997,9150409303414520447096),(998,11437373174605322534943),(1000,3416445),(1001,127006882062505),(1002,1535796200598241340),(1003,1544768760739938326),(1008,127557242003632),(1011,1892550),(1013,9335178529859219923118),(1014,9298023803795214139540),(1015,900799093062967305),(1019,1860208755640942642),(1024,128655142830252),(1029,99517144965267),(1030,15973810381),(1036,1396149973305188390),(1040,8634058124478226407589),(1045,1035937876733272169),(1046,4464580473187864035348),(1055,186922681409561),(1061,711649014467035166),(1066,855784546461073558),(1069,16712106153),(1070,16443564239),(1071,626473226745202337637497864212),(1072,1139545961359835295),(1073,16711491737),(1074,139101106339868),(1075,227055460081686),(1076,117110136447123),(1077,9003074085040837787848),(1078,9335151507164628680904),(1079,16980041887),(1080,31133049971391630902763540),(1085,1053942930065424534),(1091,1044945627757707400),(1097,972888033719558280),(1103,2072807),(1107,170982246203442),(1108,8486403092793753395252),(1114,15503646879),(1118,129757943226544),(1124,9334903781686459678748),(1127,1121531563521802409),(1128,129757875667113),(1129,1108005919353659527),(1130,122407650373614628820762655),(1132,959366238378991749),(1133,129757943226576),(1134,7379517371482253041727),(1136,1139516263136411678),(1137,26296534923593984560586772),(1138,127006345134249),(1140,1116972980930379896),(1142,15503646889),(1147,6004321182859828938078344638955526),(1152,113262583849024),(1157,3991977687542609296293890848450006720660520964),(1161,139100435169308),(1165,4665429631618367272255947830181916),(1167,89464347894028006462652423),(1169,1107989974220185750),(1170,846776247090651269),(1171,128655814025388),(1172,11363577188362450542617),(1173,118761685926086),(1174,3383639),(1175,3383607),(1176,18740379517029239962648584),(1177,25691961310803128658108438),(1178,138004749852849),(1179,10330568524683647590420),(1180,9002857884217955917972),(1181,1949907),(1182,154487222747158),(1183,1396149973036736534),(1184,11437373172956055117855),(1185,118761685926038),(1186,1540278906014588959),(1187,118211393167510),(1188,11363464594523139842073),(1189,981885336094474395),(1190,130304208502836),(1191,130306355986516),(1192,134702322122872),(1193,119307280253000),(1194,119305065267224),(1195,188571948974100),(1196,2941271),(1197,2548021),(1198,2287643992259098345492),(1199,100617260621974),(1200,3416405),(1201,1139544861714432196),(1202,106115489980583),(1203,2793757),(1204,977386682523910208),(1205,139104597409980),(1206,1053947328648847525),(1207,1053948428160475305),(1208,16712106216),(1209,12953551017),(1210,977366891314610204),(1211,1387138925356941332),(1212,9150274193224595308596),(1213,131407344517292),(1214,16040542380),(1215,139103724642463),(1216,136903694672053),(1217,106115624304809),(1218,846776247359185044),(1219,129757942775983),(1220,139103791612079),(1221,12953452703),(1222,3088693),(1223,104465887019158),(1224,106113543618702),(1225,6198817625339981004823),(1226,3416373),(1227,1265544484197122068),(1228,2793781),(1229,139100503294127),(1230,7969961814377993781383),(1231,139104194724016),(1232,100617260679318),(1233,16712106200),(1234,1044930232648499336),(1235,12953567401),(1236,1139538263033618601),(1237,968374537145335958),(1238,905329639316308104),(1239,139101174366365),(1240,16712007863),(1241,886458763938104537795170590758),(1242,16980558062),(1243,886458763716739078921877053478),(1244,1139539361270243502),(1245,1121496924677243028),(1246,136905574121655),(1247,1098977826827305021),(1248,1396149973036736550),(1249,2810167),(1250,3210048751038095368212),(1251,8633932011042128601238),(1252,74355948493290008633311256),(1253,12654934865557425012774),(1254,1044931881915711621),(1255,106115624206397),(1256,12953510069),(1257,130857454665901),(1258,28790398996),(1259,16845750444),(1260,3210048751039303434262),(1261,1071984268556165296),(1262,257515709381291302889053274120),(1263,128655813763229),(1264,810733700538114069),(1265,136905708339381),(1266,855786744209186966),(1267,74357940935341591244529842),(1268,1098981675453816996),(1269,15975348768584749072392),(1270,8634116660276118233255),(1271,11363577185613537116185),(1272,108202919607636519910301769),(1273,99135754459968184181399577),(1274,1053948428361834670),(1275,1053946228801650845),(1276,7379400237759766667285),(1277,1098977826827509908),(1278,10330568524683177787400),(1279,139104194322604),(1280,1139538264241578148),(1281,93695551328666361425813529),(1282,2793753),(1283,2810165),(1284,58828167495708),(1285,382823562190438420),(1286,18858287124),(1287,7895855029175781105673),(1288,22818627669),(1289,11437274089914821238809),(1290,1067469673342738564),(1291,1265540635704983572),(1292,1396146124611698710),(1293,12101951365465422479368),(1294,1044959372659425413),(1295,10367340402996542652436),(1296,936843839980814476),(1297,135255903658143),(1298,22818234453),(1299,6494042135699504857224),(1300,110512261243028),(1301,188026622500934),(1302,7084252354570109820981),(1303,170979897163798),(1304,623995531359238162279860240532),(1305,99517748904069),(1306,1000343805319901705229530447876),(1307,2040009),(1308,249),(1309,9335151503865019818162),(1310,20737335316),(1311,2039991),(1312,6715317451105014849557),(1313,186922681212953),(1314,7969898756286629200020),(1315,7674638264415529607304),(1316,954862087519248519),(1317,127008023060648),(1318,1071984270166646959),(1319,1040451924943102153),(1320,1053948428496052372),(1321,137455463833783),(1322,137453383458999),(1323,23019036692),(1324,423386199433068564),(1325,869298644079460476),(1326,7822131103828367581207),(1327,128655814000799),(1328,3136090621464071536648),(1329,33249297426088228964057110),(1330,1107994922022486151),(1331,1044953874296242312),(1332,16712122584),(1333,16712122569),(1334,1765463286771990558),(1335,102265051635858),(1336,1697904892972556313),(1337,391859901523214356),(1338,3800421139085892173844),(1339,9002983985007522160773),(1340,2040024),(1341,2039961),(1342,1769679),(1343,609136019573621941037767655577),(1344,1387141674270367764),(1345,118757524684933),(1346,106115624198311),(1347,972870438513442949),(1348,2040039),(1350,15973556400),(1351,1053948428294742161),(1352,75564874335441879278280861),(1353,106115154460838),(1354,8523251546600475107475),(1355,1035937873579024425),(1356,106115422920873),(1357,16980590780),(1358,118207768871048),(1359,130857723289776),(1360,32040039506528530462162974),(1361,1540287703248609302),(1362,124807187701924),(1364,76473782345463345558896668),(1365,120410953269398),(1366,1107991623487602863),(1367,1130537662727880868),(1368,257522661221276439567078309910),(1369,118757524660360),(1370,841824919191954792463481225220),(1371,15839338672),(1372,1107986125795221654),(1373,1040435979809628310),(1374,130855844028592),(1375,74357940935336641697374386),(1376,99517748945029),(1377,1053942930266751126),(1378,96766755176584),(1379,139102181204144),(1380,106115154485398),(1381,1139539361270259893),(1382,1108016365921902769),(1383,14429986975),(1384,1053948427489345695),(1385,1121500773102297223),(1386,106115154444463),(1387,1139539361538744494),(1388,186922681409565),(1389,1135011022027219100),(1390,1108016365787996358),(1391,73752444949314401467441285),(1392,1540287703718486089),(1393,139101643276316),(1394,2040023),(1395,16510337196),(1396,1396251132669911062),(1397,100617461948569),(1398,9297978755151536250903),(1399,1108014162871943327),(1400,139101711401124),(1401,1121499673590669476),(1402,74357424264358147099312296),(1403,136904701305013),(1404,11437373174605322436639),(1405,609121814252488070783233523847),(1406,3136252754899148898312),(1407,229253879201812),(1409,16980558014),(1410,11437260579116744433689),(1411,1139518462696398876),(1412,64079746868077093224218708),(1413,9224218816401206665373),(1414,9298050833638241566792),(1415,1396163716931960851),(1416,9150454357554480742416),(1417,1396149973036482579),(1418,103375259109585343207776264),(1419,106115690315806),(1420,3136194208104395776020),(1421,887303695062114436),(1422,108202698242201285109932073),(1423,981897982156210240),(1424,614073574335811092039934705784),(1425,106115489988767),(1427,959366238378950809),(1428,139104597016749),(1429,1315079681783144452),(1430,1139542110049312935),(1431,981902380337037398),(1433,1396146124343336982),(1434,972877035583185029),(1435,1697874653382606856),(1436,4464580457792821968904),(1437,1396220891536703526),(1438,11732683208822041722910),(1439,127558852673712),(1442,1892542),(1443,99135754491495030974652441),(1444,10330415389101976133654),(1445,10330505466592283009044),(1447,16779108542),(1448,968378385771700374),(1449,1071986467646464175),(1450,74356870862035935812698271),(1452,11437229051169768464409),(1453,16980558031),(1454,70730204196258027646017668),(1456,9076843046387410460847),(1457,972895729159970963),(1458,135255635271852),(1459,89464348038150891455676424),(1460,106115624304785),(1461,127007351972016),(1462,8523368657784785150088),(1463,1117012568382709880),(1464,544992735825420310),(1465,1139539363015073951),(1466,117108257226888),(1467,2150098845719447346883892655210500),(1468,9261373541367982907558),(1469,135251675676831),(1470,9076852030493900923037),(1471,19647073881740212246355976),(1472,15827450544176243048456),(1473,128655813984433),(1474,17613609726801645310645872814238875652),(1475,1130537659036631188),(1476,215421516141055859897210675204),(1477,1108003719926571031),(1479,8560262142083443769477),(1480,137455463686303),(1481,7895918079571503816727),(1482,139101174407337),(1483,118211594469526),(1484,11437274089915626545177),(1485,4706088535477877643381044008779910),(1486,137455463833759),(1487,1121527164670107874),(1489,4381525421418350378097667254435984),(1491,69521204589668203077222534),(1492,3136252770294190981140),(1493,128658364178609),(1494,127557309145264),(1495,972894631594852500),(1496,9076770979996205768857),(1497,1540281106178498585),(1498,16980541628),(1499,16980123829),(1500,252563344724350999821138575364),(1501,10330469432297236119560),(1502,118757524668551),(1503,9003056050848098713748),(1504,135805256892580),(1505,16980582646),(1506,1099005867595309229),(1507,1099008067021627556),(1508,117110136520837),(1510,10330568530181138620424),(1511,99517748977797),(1512,227054990180374),(1513,2040021),(1514,1035925232349929606),(1515,129757942980784),(1516,12544884947949322608725),(1517,1769673),(1518,1761481),(1519,15089819494550180372486),(1520,1540278906014588953),(1521,3088695),(1522,1062977069301235887),(1523,1535760461839351828),(1524,1556655),(1525,104465349992598),(1526,20871848040),(1527,9150292209824074612856),(1528,136905708437720),(1529,1695934),(1530,9076843046387410657481),(1531,1044962122311262409),(1532,103366241099924),(1533,2048231),(1534,127557309161648),(1535,609136020532996765652872659078),(1536,11363577191111095369757),(1537,178283313818643190094904737796),(1538,15089828501747556081668),(1539,11363757329598631878676),(1540,1067452079008948356),(1541,1108005919353659542),(1542,16980123821),(1543,1107986124788383891),(1544,8560329682331811217544),(1545,139104731127967),(1546,14497210513),(1547,16711876777),(1548,26297272838392929216364569),(1549,11437260579116945760281),(1550,761192459732680849),(1551,10330505461644010897425),(1552,1098977826827477140),(1553,1108004270019068039),(1554,136905574121687),(1555,93091900179186579986096153),(1556,16712007895),(1557,604184865207686419244234604676),(1558,16510337203),(1559,1112523260527190164),(1560,206716306792489),(1561,262470492037476332790507159556),(1563,113945317250806005604073494),(1564,9150562459340244230296),(1565,22885113960),(1566,139103792021700),(1567,7932955736241568268438),(1568,135252212441238),(1570,100617461989524),(1571,118761685704851),(1572,972888031773270166),(1573,110512261243030),(1574,8560140525649903517832),(1575,127556839121065),(1576,824256599485046934),(1577,100617462030484),(1578,84628017489329076144701465),(1579,981901280825409620),(1581,591805464962424588981524570308),(1582,1071984270166999238),(1583,127558852591782),(1584,1540287703248461831),(1585,1098977826827477013),(1586,7822122094977765023765),(1587,130305081458861),(1588,981897982155882520),(1589,1860038328989442073),(1590,120411020517574),(1591,118210789040281),(1592,1697904891965882375),(1593,3468379733113528819743),(1595,1108003719927611415),(1596,4464580457792821968916),(1597,16712106185),(1598,136901480063145),(1599,1062977068563013765),(1600,245138425051357206955090681877),(1601,163423802254450953630540414980),(1602,15503794352),(1603,96766755192968),(1604,66527433498644),(1605,139104597156028),(1607,7969948315127138263193),(1608,11474370266987869519910),(1609,10330307299411780313096),(1610,11437373172956055117849),(1611,4464580470438883541014),(1612,25300738068),(1613,117108257128581),(1615,16778715295),(1616,36573843357957120254713887),(1617,1108016365720846502),(1619,137454927274174),(1620,11437445230550093045801),(1621,71335183601388607151308932),(1622,10330316306611035054088),(1624,954875284611965077),(1625,1072180899449401205105204060198),(1626,1387199398966370354),(1628,1860043276791914518),(1629,100617462030357),(1630,15089756444154457636868),(1631,106115154444447)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612836,get4 s2612836 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612836 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd1c195834b0339 0x300c05682c305ea 0x126c5dc859d042e 0x79c35986ad08e6) (w 0x1400d84f28113 0x19a43de89611912 0x226c4bf8842800b 0x21540238238815b)) (q (w 0x1a8c31b85ff0bee 0x20da0aac65f0d42 0x2c1c187419d8ab6 0xb0424082f10816) (w 0x4ac1f486bb0d72 0x36c07681ab0376 0x1594075819d0812 0x10ac26b41af8ac6))) (q (q (w 0xd444bd41bb8816 0xa443168ae7136a 0x19242dc8af10aea 0xb43418a9b0bc2) (w 0x6bc0dd850684c7 0x3ac0ce80db0ac6 0x17fc2c38aa8835f 0x15f4309856d0be2)) (q (w 0x116c15f81ef0992 0xdc0198249048e 0x1a0c0f385010262 0x1dca142c5e10c92) (w 0x1ac436186ff0616 0x6ec640842b0a72 0x2b8c0d782850a0e 0x79c54d835f04c6)))) (q (q (q (w 0x36c07687a1125a 0x3ac0ce84090d06 0x4ac5ef419d89e6 0x102c0dd84810a0e) (w 0x15942b181af81b6 0xf640aa81ca850b 0xa1427941558276 0x14ac47d815510b2)) (q (w 0xb1e40e88b9123a 0x1c443a681e7033a 0x1ef44b087c50d82 0x1f0c3b287bb125a) (w 0xc40028c890cd2 0xd1e01a891e833b 0x12045ef812b0a0e 0x91a1a4c5650ac6))) (q (q (w 0xd1c28380370066 0x25ac32f88c8868f 0x2c5c32485e11606 0x98c571434b91c2) (w 0x28240f3834b050a 0x79c163840901d6 0x67449684f509e6 0x1ef44b080050062)) (q (w 0x2c0a0cec6690f76 0x20f2163c65f078e 0xb446688b90f4e 0x7c41b983148697) (w 0xcbc10b8bb8869f 0x4b42b282850a0e 0x17d21b1c0db05de 0x85c654858d0552))))) (q (q (q (q (w 0x17643618c8103d2 0x1e8423d84750a72 0x2022154c7b105de 0xd343b4436782de) (w 0x27042c681ed0d86 0x1b0a1a6c2ef0f42 0x8fc0f6830f0362 0xa9c22d834d042e)) (q (w 0x159c25a84b3096e 0x2f7c154879305de 0x1c8c1b180db0d72 0x13cc0f3892d05de) (w 0x1d943de89610e72 0x1464487bb0f86 0x31c43e286c103ca 0xc40ce866905de))) (q (q (w 0x196c2ad8834833b 0x141a0d8c6830d42 0xd2435681310ee6 0x186c34a85cd0932) (w 0xd1c35886ff0612 0x79c06d80ed0616 0x1f443e2871109e6 0x1ef44b087bb125a)) (q (w 0x1b0a153cc890cd2 0x141c0dd8c810a72 0x24b40f382850262 0xc2639180db01da) (w 0xc2e404852b117d 0x196c2b885f71945 0xd3632f8a528693 0x201c1b7c52b1155)))) (q (q (q (w 0x1a5433c830b069a 0x2c21d8c30d06e7 0x19428382a50356 0x60c47b8431048a) (w 0xd941ba87190132 0x1ae42b383b1061e 0x1ac437f86af0d8a 0x125c24c849b03ce)) (q (w 0xc24208847308ea 0x1d543af87930d52 0x1b0438881e717be 0x24b43e887c50d9a) (w 0x1c8c06d80ed0f7a 0x322433487bb054e 0x1a8458b891a80cb 0x188431186290b52))) (q (q (w 0x15b42ee857d0af2 0x158c29c86c30d2a 0x1c5c1428a6c8133 0x22c20c1c0ed0ece) (w 0x2c5c1a686a10cb6 0x124c36186790616 0x116c2c684110ea2 0x15942838033006e)) (q (w 0x60c25a84b3096e 0x1c8c07687a103ce 0x12641b940ed925a 0x1f4404c80ed0816) (w 0x258456c87c30eca 0x1aa40f784090f7a 0x1c444968347061a 0x1eec15380650f8a)))))) (q (q (q (q (q (w 0x140ce8c890cd2 0x1ef44b084f30062 0x85c2c640658cd2 0x258439c82a88133) (w 0x1b040f280db0d72 0x31c46448bdf0f8a 0x19a43de87bb05de 0x60e3c9856681db)) (q (w 0x1a943fa837f0b1d 0xb4350865b106a 0x1bc155829b0752 0xc3c0f88243047e) (w 0xc94360873903ce 0x8fe25b84b905de 0x8444e0829f0489 0x8fc18683750e32))) (q (q (w 0xd9c36186790cfa 0x44c029806103da 0x1044283845b0132 0x11cc25a84b3096e) (w 0x1aa41b180ed0306 0x2f7c35c875509e6 0x79c64480d301b6 0x1c4439c80050062)) (q (w 0x1f0c3b287a1125a 0x1ef44b0819d15b2 0x1c8c3e286c103ca 0x19a41778c710f76) (w 0x1144110406580ca 0x28d2076c5071546 0x1a0445941838df6 0x1bea110c91d033b)))) (q (q (q (w 0x116c1dd84110ea6 0x12cc2838033006e 0x141a11fc001096a 0x10ac02b83bb006e) (w 0x8fc38d87670df6 0x4fc3cb40018002 0x28cc4fd8ac3026a 0x207445c864f05f6)) (q (w 0xdea121c02d1146 0xb42a4855716b6 0x2234152c65f053f 0x15940008c32854f) (w 0x1c0c07642a98ac6 0x1d9c076c0bf0df6 0x6c15488d50002 0x244a155c5630aca))) (q (q (w 0x98c45543098d02 0x1304306430d8d02 0xaac205830c86c7 0x34c12181e7033a) (w 0x1f1438882a70812 0x1f0c3b287bb125a 0x2584069824309e6 0x141a0cec6690f7a)) (q (w 0x6c0f38131053a 0x9fc3168860853b 0x2a6c14e834703de 0xc343408845072e) (w 0xc2406c84090d06 0xb40698243015e 0x90e14e86ac815f 0x1c44279819d015d))))) (q (q (q (q (w 0x24b43de89610f8a 0xa72057c6690f76 0x102c000871b01da 0x79c3b381e70036) (w 0x7bc1a340ed8036 0x1c8c0608159188a 0x24b406981e704d6 0x1401880ae82b3)) (q (w 0x211a057cc8900ca 0x2620cec80915d6 0x1a8c44d88a90be2 0x1a0c5ce83cd0cb6) (w 0x9fe1a4891084d7 0x2c4a153c5a90ae9 0x5c1234309824e 0x5e58786bb003a))) (q (q (w 0x2ee2186c3491135 0x13cc1b2c01b0376 0x83c10a821704fe 0x79c1d78af90612) (w 0x1ef44b087c50e72 0x1eec496812d0a0e 0x133c0c7427f8cd2 0x6ec44a852f0ad6)) (q (w 0x156c2a4882501b2 0x13cc016889d0aae 0x11e20c7c1e7100a 0x1d9c06083090766) (w 0x141c2b185650552 0xd9e00d892d025a 0xdce0168a5107e1 0xc74149863116c9)))) (q (q (q (w 0x6dc1c6896b0632 0xd9c205802d0c96 0x63c212873903ce 0x1f0c3b2812d0a0e) (w 0x1ef44b087bb125a 0x9fc33487c50e22 0x322406985650ac6 0xc8c46341b78812)) (q (w 0xec40db84f28763 0x1ef44b0827f031e 0x158c2b28c8901a6 0x1eec496812d0a0e) (w 0x102c586418f8cd2 0x1c4439c840906ce 0x10943e187650f8a 0x1eec496812d0a0e))) (q (q (w 0x2074279891d0cd2 0x1ef44b081e7031e 0xa7a0c7cc890cd2 0x6de22688a90cb6) (w 0x85413fc0350775 0x176435686fd06cf 0x1f1438881e7036e 0x36400d87bd12c2)) (q (w 0x3224334855b104a 0x85c19387f6836f 0x1ae402986f30776 0x44c097816f0d5e) (w 0x11d429c81b70a0e 0x24b43e2871103ce 0x36400d80d30f76 0x19a4402855b104a))))))) (q (q (q (q (q (q (w 0x9fc28341b79912 0x1bd4358812f042a 0x1e340db8566842b 0x156c41280d9042a) (w 0x24b4644801b031e 0x19a43e287110f76 0x12c41bd41b783ce 0xb42ab8549036e)) (q (w 0x1940188005015e 0x19a43de896109e6 0x1d3c10b8430836f 0x1bf43a88367002e) (w 0x9fe23a85d90822 0xb0412581ef0541 0x1ae40f686c305ea 0x6c20481e70d76))) (q (q (w 0xea45a742a18d06 0xa8406c8309106a 0x1c4439c86830ab6 0x24b4551842b0f8a) (w 0xa8622886690f76 0x9fa1bdc3970f69 0x1ce40f385010542 0x1ef44b087c50e22)) (q (w 0x14e423f801b0cd2 0x187459d86a28543 0x85c04c858b0be2 0xf745c88aee8763) (w 0xe1434c857d0c5a 0x7bc0fb832104f6 0xbd419382c1048a 0xec40f686c305da)))) (q (q (q (w 0xf7c06987a1064a 0x1ae435d84090c96 0x79c05f86af0de6 0x1ce401686830036) (w 0x4bc03287c50e22 0x19a43dd892d0a0e 0x11fc29c82a10062 0xa8603280050062)) (q (w 0x85c550840b0861 0x30458785070e46 0x8543ab8003024e 0xa842b3878d0f1e) (w 0x194002803103ce 0x24b43e287110e72 0xa8600d86690f76 0x3c3ce837b1095))) (q (q (w 0x155c2a4800d0012 0x12d425b8099005a 0x1eec3d082a10962 0x2bc0c78c890cd2) (w 0x6dc018800500ca 0x19a423187bc836f 0x83c1a441b7836e 0x1abc37983bb0543)) (q (w 0x159c13f842b08a2 0x1c4439c82150f1a 0x24b43de89610f8a 0x2c3a1bdc6690f76) (w 0x1f1439c837b0542 0x9fc0f142a18cd2 0x85c2178aa3161e 0x1404150891706f7))))) (q (q (q (q (w 0x25843e287110e72 0x19a43dd892d0f7a 0x7bc2d4857a8543 0xbd419382c1048a) (w 0x245c0f685710d86 0xede451864f123a 0x1e342b385390762 0x4bc10a86bb0d72)) (q (w 0x79c1508507017e 0x24b43e287110e72 0x63c33487bb0f42 0x322400d8409036e) (w 0xc40028065015e 0xedc33c869c8543 0x1aec35c865b0bee 0x141c04c80bf122e))) (q (q (w 0x11cc25a84b7047e 0x79c204801b0542 0x1e8449687c50e22 0x19a43e187650f76) (w 0x19405781b71912 0x25842798031000a 0x23120dbc6690f7a 0xc341a482a18646)) (q (w 0x1abc37983bb041e 0x159c13f842b08a2 0x24b40f382150f1a 0xc241d481b0876f) (w 0x34c00d83b701b2 0x24b40f3850106f6 0x2b444741b18036 0x2b444f82a0815b)))) (q (q (q (w 0x34c3d081b10762 0x210c135888e8363 0x155c1918b1e84d7 0x1ab4226826b0a92) (w 0x12d411f8507017e 0x79c0d884b108e6 0x6c06987a1125a 0x9ae2b882a68363)) (q (w 0x9e2150c02d124d 0xb41df4279805a 0x2de01680b6854f 0x27d2191c02d13ed) (w 0xb41bf437b805a 0xede0168a5e86ff 0x25b21dfc02d0f69 0xb456843e5805a))) (q (q (w 0x109e0168ad687cf 0x2bba23cc02d1371 0xb4565447b805a 0x121e016887a88ff) (w 0x221e8c02d07a1 0xb45474009805a 0xb7e01682de8967 0x3a006c02d0019)) (q (w 0xb45b9400f805a 0x12e60168acc896f 0x2d9226bc02d0fd5 0xb45be4501805a) (w 0x17660168a508b3b 0x31a2f9c02d1705 0xb45d540c7805a 0x186601687a68beb)))))) (q (q (q (q (q (w 0x200233fc02d16b9 0xb44ef4691805a 0x1b16016896e8d57 0x2082207c02d081d) (w 0xb44f646c7805a 0xb601689c68d97 0x2ccc161827d0595 0xd9c13b82f50dee)) (q (w 0xd940dd8c71068e 0x1c4439c82150eb2 0x6c3dd892d0f8a 0x1ce40d884f28597) (w 0x1ef44b087c50e22 0x19a43e187650f76 0x2bc64481b7031e 0x45400280650d1e))) (q (q (w 0xbd436141b1847a 0x1b3e295889486cf 0x3041848b3d0d85 0x6c00b86bb0422) (w 0x74438940178e86 0x1eb436180ef0bbe 0x1be413e84930da6 0x92437986fb0dfa)) (q (w 0x15c28380370776 0x24b41a380030856 0x124c0c186c28dc7 0x1b8c20887510ea6) (w 0x24b41a380030036 0x174c29c80ec8307 0x1408a823f0306 0x1c4411e80af00ca)))) (q (q (q (w 0x24b43de87d10f8a 0x19a43e187650f76 0x1b0c228844e8307 0xa7405f80c10a0e) (w 0x1c4411e8065022a 0x19a43dd892d0f8a 0x124c361429d8036 0x2ad420880c10ea2)) (q (w 0x140768539053a 0x8f408a81e700ca 0x1ef44b087c50e22 0x1f0c3b287bb125a) (w 0x3b60c1801b0cd2 0x4c60f380bf0261 0x56644e81591165 0x60c07681310ba9))) (q (q (w 0x6c0ac892d000a 0x19a43dd87c50e22 0x3b611e811500ca 0xdc019c0330775) (w 0xd1c59582770a0e 0x4c42188506806f 0x1e3c37a8757006e 0x11d420585670f1a)) (q (w 0x1408a80ed08e6 0x1f14388823d00ca 0x6c33487bb125a 0x60e1bd831881db) (w 0x60c13bc6cf1009 0x74435b829b0032 0x1bec13e86d301de 0xec1dd82490de6))))) (q (q (q (q (w 0x7bc2838425006a 0x34c00183470256 0x300c16180b08007 0x320c23e86b303a2) (w 0x79c05f81ab0372 0x19e41a68288806b 0x1d641ff80190d86 0x10941b284310182)) (q (w 0x126c00180350a0e 0xaac24b840b0932 0x56407685650ac6 0x140f384090036) (w 0x1f143668711015e 0x1eec49687bd0fa2 0x19433487c30eca 0x1c92001c23d022a))) (q (q (w 0x20a417d84cb179e 0x13ca01ac8a51012 0x19a43de89610006 0x141c215827e8007) (w 0x194002812f0002 0x1ce411e811503ce 0x1ef44b087c50e22 0x1f0c3b287bb125a)) (q (w 0x14d422940018cd2 0x13fc058c16f0fb6 0x14c030866709e2 0x45408983270776) (w 0x19a43e2871100ca 0xa0205fc23d089a 0x1c641bc8695050e 0x141c04d83bb0422)))) (q (q (q (w 0x14e436182f5017e 0x1ab40f684810de6 0x435d86af0d72 0x24b43de87d1000a) (w 0x19a43e287110f76 0x8f408a81e700ca 0x14c03080b08137 0x1ab4089844d162a)) (q (w 0x26c25a823f0a0e 0x199c27f84f101b2 0x1408a81e700ca 0x1f1438880d3047a) (w 0x1f0c3b287bb125a 0x26e00d80030cd2 0x9941a285df0d29 0x7ac3a187a90772))) (q (q (w 0x2a8429c86c303da 0x30458783090422 0x141c25a80010da2 0x194002809b1712) (w 0x1ce411e811503ce 0x24b43de87d10f8a 0x6c00186690f76 0x1a541af83728003)) (q (w 0x17342e9889d118e 0x34c11e80650002 0x633487bd0fa2 0x1a8c1f8860514b5) (w 0x233448b8859079a 0x8f403280011146 0xdc00b40018362 0x1e4c37a83ff0eae)))))))) (q (q (q (q (q (q (q (w 0x24b42b3878d0f1e 0x11cc23a840b0036 0x79c03280050002 0x1ce43dd823d022a) (w 0xc33487c50e22 0x5e5a788c48003 0xdcc1fa82b106f5 0x5c18680378d46)) (q (w 0x1b0c10783a90cf2 0x7a40608b0f0612 0x34c0f388d50552 0x1d943e287110e72) (w 0x14032801b0f86 0x24b4000823d022a 0x5e00186690f76 0x1a54176864f137d))) (q (q (w 0x17342e9889d0e46 0x26e3de87d10f76 0xb2c18483a9006d 0x15943e2873903ce) (w 0x5c20580190ac6 0x34c002818f0136 0x40968507084a 0xc33487bb125a)) (q (w 0x8f408a80650812 0x2c3c107830c802f 0x141c04d82cb002e 0x4b42b28563031e) (w 0x79c03280050002 0x1ce4069823d022a 0x19a43dd892d0f8a 0x19f41b340018006)))) (q (q (q (w 0x258400084f28007 0x2292000c6690f7a 0x182c5df4017833a 0xafc12286a303de) (w 0x1f1438883f50c9e 0x90a00ccb170cd2 0x79c03280190432 0x1c44069823d022a)) (q (w 0x3643dd892d0f8a 0x2584279840901d2 0x141a00cc6690f7a 0x1ac421782190066) (w 0x274440340338dea 0x159c23a80188163 0x3a4019878d000a 0x1c443dd892d01b2))) (q (q (w 0x4540f386690f8a 0x141a00cc23d00ca 0x11cc25a823f0262 0x400c80168067) (w 0x1ef44b084f30066 0x24b43e1876501d2 0x19a43e287110f76 0x8f408a800500ca)) (q (w 0x22340aa8842802f 0x19408a8017100a 0x1c944c74017847a 0xbec3278ac11462) (w 0x2bd200cc8a51012 0xbec32f83c7155a 0x9dc00c80b106de 0x19400b82ab0816))))) (q (q (q (q (w 0x8f4002811503ce 0x42c080d30362 0x1eec49687c50e22 0x13cc0cb87c30eca) (w 0x5e33487bd12c2 0xd400cc5d9006d 0xfd431b8a7e8067 0x197c1e38035869a)) (q (w 0xcc402888d111e 0x8f40328115002e 0x5e000858101a6 0x5bc4b481131545) (w 0x9fc2b3403382f2 0x1e341d884b50852 0x1bbc2798005042a 0x19408a81e70e22))) (q (q (w 0x1eec49687a1047a 0x1ce40008217161e 0x1ef44b080170f8a 0x22401c40378cd2) (w 0x125c24d81ad037a 0xaa41988aa30a0e 0x1b343758005025a 0x1bbc36887c30eca)) (q (w 0x19408a81e70e22 0x1eec4968c61047a 0x1f1439c8217161e 0x5c27980370cd2) (w 0x19a43de89610002 0x8f403286690136 0x2a8c47d400581a6 0x5e40b7852f0226)))) (q (q (q (w 0x1abc37983bb00a6 0x24b458786ef18c2 0x1f143dd87390e22 0x2bc40e82170cd2) (w 0x1940698001000a 0x6c411e811503ce 0x243d740019912 0x5e1d68718800b)) (q (w 0x40db86a90001 0x2b44514001847a 0x24007879a806f 0x19600787968073) (w 0x24007800d0f39 0x401888028113 0x26e2ff837a8063 0x32fa056c37b07e1))) (q (q (w 0x188c4f440af85ce 0x1a441a681f90712 0x31a205fc2fb0163 0x3062ac85fd0a96) (w 0x202406cc0e71911 0x258456c40ed911e 0xfc4166837e81df 0x223408ac3c707ea)) (q (w 0x31c2095c0e713c2 0x197c23d413185de 0x4c60988bde82ab 0x1ef400c89611449) (w 0x26c1f740198cd2 0x17dc2da8adc8137 0xa841f841598cb6 0x172c16682d906f6)))))) (q (q (q (q (q (w 0xfdc1c782a08307 0x676173818f87ea 0x6ae04085c714cd 0x224c0ba84251455) (w 0x2efa0d8c52f0102 0x6de10085bb0c9e 0xc7c1c486310a01 0x34c100864f17f2)) (q (w 0x17fc54641b98062 0x6e60dc8c88837b 0x1a8c59185ff06fd 0xa820f4c3cd05ce) (w 0x1a8c30781eb8bca 0x1ff406082e70b76 0x6e4018880501d6 0x3c00680048183))) (q (q (w 0x6ec44a87e1000b 0x15642a588430ac6 0x224417385bb03d2 0x258449684f317c2) (w 0x39c33487bd0f76 0x3044f0812b01ae 0x30664481b90062 0x2c8c304860b0ae9)) (q (w 0x188431685ff06fe 0x4ae1e681c30d46 0x2104142852b10f9 0x10240ab81e70256) (w 0x6443980eb1046 0x258449684f509e6 0x433487bd0f76 0x10240db40198182)))) (q (q (q (w 0x2344036823a8257 0x7f42f2826104b2 0xf1c17385bb0542 0x6e617383f50796) (w 0x15e200cc0c10032 0x16ec0fe80c18bca 0x7b639c894083d3 0x2ba4190835f0d29)) (q (w 0x15e4316863b0bba 0x193c10085bb0af6 0x25843e884f30812 0x19a43e287bd0e72) (w 0x34c62988a50246 0x443b8809119a 0x3b6644801901da 0x85632f813b1881))) (q (q (w 0x71c0d38351073d 0x44c3ca8093030e 0x2a8c03b807d00da 0x15641df88c50066) (w 0x3ac1428829108e 0x6dc0d8888f117e 0x10240f480d31176 0x1eec4b0892d09e6)) (q (w 0x3b400088770f7a 0x1de457340338032 0x9820c3c65f01db 0x19a20d8c42300ee) (w 0x15fc0e540338066 0x4ec1ec895f183a 0x322210cc65f0e6a 0x3c3b840338066))))) (q (q (q (q (w 0x1b141fa423f8012 0x25cc1c883810542 0xfc41de86c48487 0x1b1456a426587ee) (w 0x9961328381084e 0x2fa213bcb9108f5 0xa0623c827f87b6 0xe5c13b8631063a)) (q (w 0x1c82143c64b0d06 0xf72144c64b08fe 0x308414dc63105fa 0xf6c6178b02853b) (w 0x2fe423c829d0c96 0x443b864b0512 0x3ac432429d81a6 0xcc644829d111e))) (q (q (w 0x25f435340198032 0x201a019c63705fa 0x7e44d2429d81ce 0x141a154c5c70d22) (w 0x4b457c8309197a 0xaae5508481075e 0x196004800d00c9 0x13d427980d30255)) (q (w 0x222c33487bd12c2 0xb0e00c80010d52 0x192165c52f1489 0xaae15584b10a96) (w 0xc261ed83d304f1 0x194193c5fd0d46 0x15640f482ab0a6e 0x1e4c3e6885907da)))) (q (q (q (w 0x3ac09882ef107a 0x1aa444588b91146 0x13d427984090036 0x1eec39c8961125a) (w 0xb0c33487c50f7a 0x4c600c800108ae 0x245a155c6a90031 0xd1621284290fa6)) (q (w 0x32221a3c52f0921 0xa1447d436581a6 0x207410c8a2910b2 0x13d427980d301ce) (w 0x1ef43dd8961125a 0x23ac16186691146 0x409882ab1116 0x8660f087dc8263))) (q (q (w 0x16ec155c5e10af1 0x258427984090587 0x4c410086690f7a 0xe645fc43678062) (w 0x6ae29781aa86df 0x11e43188c130535 0x8043258bf9063e 0x896112825c8537)) (q (w 0x1b454d85bb08f2 0x202c14d81010f36 0x443a86830402 0xf6c5f5429b87be) (w 0x2a8c1ed899286e7 0x227c2ff88830d46 0x2a6c131847910fa 0x34c20481b70d06))))))) (q (q (q (q (q (q (w 0x258449684f509e6 0xa6c33487bd0f76 0xd9c09880190002 0x1a444b08bd88033) (w 0xbec32586690f7a 0x201200cc1310032 0xa6e4f087fd01d6 0x13d444680eb1225)) (q (w 0x6433487bd12c2 0x16ec2ba43678262 0x1a3c14f894d0c5a 0x17c435143798c92) (w 0x41bc8872871f 0x258427984090262 0xde600c86690f7a 0x41c8c55b1045))) (q (q (w 0xb0c1af8cb48733 0xbbc07583991536 0x4c4341836706f2 0x13cc20487c50d82) (w 0x19a43de896109ea 0xde62ad829a86cf 0x19a43de896109ea 0xa142958ae28733)) (q (w 0x13d427980eb06c2 0x1ef43dd8961125a 0x79c43782a50cd2 0x641b3839902ae) (w 0x8044f440198262 0xa1635488088263 0x211a152c6a91149 0x1aa43ca43618d52)))) (q (q (q (w 0x1de4191898486cf 0x8a44d0439987ae 0xb4416e8278873f 0xec62e3825b075b) (w 0x20a21eec11d1691 0x20221f6c83d0486 0x31e21ffc7fd033a 0x2292208c11d039e)) (q (w 0x113e43a8827033a 0x1146411861910ed 0x11ce4b48c49117d 0x11f6417819d117d) (w 0x9e2098c64f0261 0x14f21e7c3d5079e 0x48c5b843d59592 0x2dc40898ac88903))) (q (q (w 0x4439887510ee 0x5cc2e187248923 0x1266260869c8927 0x2c7a016c7790059) (w 0xeb43f0449b8a9e 0x258409584f28963 0x14e60fc89e88997 0x24007800d0021)) (q (w 0x15fe0cb844e8a7b 0x172e629819d111d 0x20a22e6ca41100d 0x15fa2eac2fb0162) (w 0x20222bfc0d30b96 0xbec2ea80e10162 0x42bf829b0b9a 0x2c600c8a590062))))) (q (q (q (q (w 0xf5608982fb07a9 0x15fe45281831119 0x44c56483d51011 0xf1c616806a87ab) (w 0xf54402888f023a 0x2c4089857f0cbe 0x60c404406b8062 0xc40358481100a)) (q (w 0x32ec52c406b8032 0x1e52058c4910afe 0x8a462980f30202 0x2c408989a11592) (w 0x2c6248857f05f6 0x12442bf870d111d 0xdcc05640b18162 0x44c0968841079a))) (q (q (w 0x443b887316e2 0x1e1406984ca815b 0x1e521eac50514b2 0x5bc03b806d1016) (w 0x7e416e82568923 0x231432d822d08f6 0x1b449685030852 0x40427a87950eee)) (q (w 0xdcc24880d301e6 0x4b40c1884708e6 0x2b400c83d50226 0xf5600c806b0162) (w 0x2b41ea81b9111d 0x1ae00c806b0162 0x22e408e82871089 0x47440e40ad900e)))) (q (q (q (w 0xbec4af828910b2 0x2dc41b28113015a 0x2b600c806b0d52 0x1ff407b81070f3d) (w 0x2dc408e80b28163 0x1ac00c80ad100a 0x20745128286815b 0x1ef44b088050d52)) (q (w 0x2dc409687ff0cd2 0x64056848100d6 0x2ce17d839e815b 0x443a86811115) (w 0xd962d7857a8373 0x2fec45843d58c4a 0x22e445586830852 0xa241a288fa88e7))) (q (q (w 0x1ddc496850308e6 0x44c165812b09e6 0x10941a384728257 0x8a41cb87968513) (w 0x197c17d8255067e 0x1ddc49685030512 0x34c079810109ea 0x2dc408981b90256)) (q (w 0xdcc23c8bb48257 0x6e644588410c96 0x10a43128365122d 0x102447d864f0402) (w 0x8041ea86a48513 0x192c143884d0852 0x10240dc82cb0512 0x13d4279850301a6)))))) (q (q (q (q (q (w 0x1ef43dd8961125a 0x4ac192812d0cd2 0x1aa40008b710226 0x4ae00c806b015a) (w 0x197c0dcc29f1145 0x22a432d81b88513 0x13d428180d30596 0x1eec0898961125a)) (q (w 0x21cc3348b710f7a 0x2b435480010256 0x1852035c01900d6 0xffa056c4df0b8e) (w 0xc464480e701d6 0x46414d403180d6 0xc4354830701ce 0x20d2018cc8900d6))) (q (q (w 0x10a43e988c50c32 0x275c3bd4119884a 0xcdc16e8a630257 0x974130820f0446) (w 0xf4446285bb0406 0x674249872502da 0x422784510cbe 0x116420481e8853f)) (q (w 0xd160b7802d00a6 0x20a41a28113053d 0x140c3c387630e1a 0x1144514847d0232) (w 0x34c00c8001089e 0x466018806b01d6 0xb7c05485590019 0xdfc0c4818b07e6)))) (q (q (q (w 0xdcc0e386a3098a 0x210441183cd1322 0x19ec30f40a990ee 0x11f427981bb1902) (w 0x24b428180a90596 0x1ef43dd8113025a 0x464177866916e2 0x55c0f380190002)) (q (w 0x1ac07580db01a6 0x219206dcc3b0062 0x466227834b058e 0xfb40ce88651199) (w 0x2dc4089812d0152 0x407580db0232 0x2b62054c06b0032 0x2a464440db9876))) (q (q (w 0x4663018b1e8153 0x183a0c4c3911115 0x79e2da85f705ba 0x23ec2148159122d) (w 0x156c08982cb084a 0x34c00086a90312 0x19a43dd892d0a06 0x3ac00c80a916e2)) (q (w 0x20d20acc03100d6 0x20bc341842917f6 0x6241658159107a 0x44c00080d301d6) (w 0x1eec49685030d52 0x2a400c8b710cd2 0x8fa00cc06b0062 0x3401c4031801a))))) (q (q (q (q (w 0x258400c84f48073 0x9e200cc6690f7a 0xa8c10f406b877a 0x171c62d80ac8153) (w 0xf0c035415985ce 0x6262dd825e80d7 0x87e11685af04b9 0x2fc46386a90441)) (q (w 0x227400088851166 0x3f451440bf8032 0x8fe63184f68443 0x8fa14fc01b0d59) (w 0x60c463423f8c9e 0x227400088850d52 0x14c4fe42df8032 0x6ac14f8887102e))) (q (q (w 0x109421784090b8e 0x27c42c3823f11ea 0x1e8448882ed05ee 0x2fec36f89610c3e) (w 0x19a43e287bd0f76 0x17442e784770ba6 0x2fc000888511be 0x227416f891d0d06)) (q (w 0x44c62840bf8032 0x1d63548074847f 0x1d603a8115118d 0xbbc33487230f75) (w 0x3ac03a8836853f 0x22cc00088851912 0x600c80bf053e 0x6656c83770fa9)))) (q (q (q (w 0x1d641d80e11035 0x172205fc9591545 0x190c42d429f8a5a 0x95c146877885bf) (w 0x9521a2c65f0676 0x3843ff434b8f96 0xc8c29c4365903e 0x1f2c1cf88e88723)) (q (w 0x314c17d810101e6 0x4cc09c88e8873f 0xef62fd85968267 0x134c1e1c54b0f8d) (w 0x2c2a1eac56b0ab2 0x24da1f6c27913ae 0x274c4eb43ff940a 0x11464e58be0889f))) (q (q (w 0x206c4aa80790265 0x774505447391f2 0x13d40ee83fe88ef 0x20ec03a881b07ff) (w 0xb9c04d86a288fb 0x23e42398c4a8137 0x1804309447382ae 0x11e434c82d10903)) (q (w 0x20ec03a84768923 0xb440d844939036 0x6dc1918577094e 0x88407e83190c4a) (w 0x6c62dd82010c9e 0x96415b82b30d45 0x23a20dbc32305a2 0x98412c82218082))))))))) (q (q (q (q (q (q (q (q (w 0xc6449283ad01ee 0x8042dd81b70e3e 0x129e35f8732836f 0x2454214834711f1) (w 0x97410f8507009e 0x23a43bb806d125a 0x6c43f68101144a 0x1a3c10084f10b76)) (q (w 0x16ec2bb421f9016 0x258450844cb8bc2 0x2a94500827889ef 0x98415684790e3e) (w 0x1c4112453984ba 0xbfc015840104f2 0x2a9418d857b1402 0x80411e871f0632))) (q (q (w 0x1b43cb40718b82 0xc8c18c422580ee 0x80429c457f81fa 0xf261e4878a8a73) (w 0x15ec2bb802b1429 0x18b4318831f0b97 0xf9c14883f68b9f 0x152c2ac800e8ba3)) (q (w 0x17560c587c68ba7 0x13fc226853507a9 0x152c2fe87c68bb3 0x11ea305c5590d46) (w 0x41cf461f96f6 0xe7e00088b71036 0xe7c4318c7d100d 0xf5c1c88778873f)))) (q (q (q (w 0x257c42b43918676 0xe4233ec113023a 0x3dc08388e90452 0x432f82fb18a6) (w 0x29d415488f88723 0x298402983d1122a 0xe4441d807503ba 0x60c465867d0c9e)) (q (w 0xaa617d800102ae 0x12421c8ccb90dad 0xaa445b449189a6 0x173c4f142a98002) (w 0xa7c34cc5bf0402 0xe7c15486470d4b 0x1e0c27942a989e2 0x10242128857025a))) (q (q (w 0x11340d5834708e6 0xf4c1d682608357 0x101c42b806d0d42 0x172c09681010c66) (w 0x6c410f87ed0b9e 0x13c42dd82011016 0xaa4327868f07be 0x6dc23e41b18002)) (q (w 0x415481b1036f 0x6c40d581b68363 0x232a0d5c0010552 0x6ae00081ab0306) (w 0x132c03b806d080d 0x80440585bb0a72 0x942ab84228363 0x8042dd85390586))))) (q (q (q (q (w 0x6de000892109e2 0x17841c283ad17ad 0x25440db85c700e2 0x1c60d580011242) (w 0x11f427885d911f1 0x15641e141ab8002 0x6dc1e984b0836f 0x2a3210fc5c70c16)) (q (w 0x15e2154c5ff05a2 0x2a6a1cfc5e3082a 0xf0e34182a908f2 0x172a239c3d30759) (w 0x1a9223ecbf9154a 0x1c4258c64709e2 0x14e6323869880e3 0x17222ecc1db1415))) (q (q (w 0xb7c45045338a66 0x32038c0710002 0x155c0024437886e 0x238c45b45c98a92) (w 0x4cc3e580d310ae 0x2042e1817702f2 0x112a2e1c8f912a6 0x11b623684710976)) (q (w 0x1ba2238c1e10ff1 0x106c2bc469983a6 0x11aa352c5c10406 0x28f449446ad882a) (w 0x106c608846c8d5f 0x17043e5813f0406 0x2994201446d8102 0x1ade4cc8c008d63)))) (q (q (q (w 0x97435dc2ad0475 0x102457f46c384c2 0x1abe07386ae8d9b 0x1632367c42303d1) (w 0x88c19b82dd0256 0x80c12e8261041e 0x2a8c3c387a50b76 0x41e889150852)) (q (w 0x23e2095c1130cbe 0x1dc095895508da 0x440d84ff0f96 0x5bc0788b208257) (w 0x245434c883b01f6 0x401682dd07a2 0x185c26d842281e3 0xcfc12885e503d2))) (q (q (w 0x1dc03688e90606 0x197c27882dd01e2 0x410a8857005a 0x232c4908071089a) (w 0x1f8422540f18002 0xb742e3834707a2 0x170c1658a490102 0x4ac01680f111f2)) (q (w 0xdb418384ff09e2 0x232c40d80711242 0xb741df40f18002 0x16ec10186c304c2) (w 0x4099813900ee 0x1af40d784f28257 0x1cdc2b2856312c2 0xebc4a08c730e66)))))) (q (q (q (q (q (w 0x215a0d7c36d11c6 0x239c03881af0256 0x445b88cb1242 0xb2e35b8ad88257) (w 0x2f6c47c446d85de 0x3c409585c392aa 0x2792095c0011036 0x3ec36743d387a6)) (q (w 0x3ee2ac844d09e2 0x184a34cc4d30f8d 0x1af62fe86b78bca 0xdcc1e980fb04f1) (w 0x239c0d7800110ae 0x3c445b846d1076 0x206c03889211196 0x42e1812b0002))) (q (q (w 0x2a8c476891481e3 0x11dc1ea883a81f7 0x13fc226853501ce 0x19f2095c4f102ae) (w 0x215c1ec86a10c6e 0x22dc32f812b023a 0x1c40ab844d0356 0x75c505412b8002)) (q (w 0x20ec10f88570357 0x6be47c80e708ee 0xb7400c85dd17ad 0x1a84573883b0cf2) (w 0x215c32f83d9043e 0x6bc091811d116e 0x1c409588f90b8e 0x232c07889210002)))) (q (q (q (w 0x29d448a40f18002 0x4b407581e70257 0x215c45b883b052e 0x262c386819d0542) (w 0xb9c00083f707ea 0x3c403880010b86 0x17dc4388914835f 0x32fc1e688b70d46)) (q (w 0x73c49941e785ce 0x1c3441d83a9116e 0x474173819d07ea 0x40f3819d90ae) (w 0xd7c49441e781ce 0xb9c65f8b23116e 0x79e0f3807086e7 0x20ec396877f15b1))) (q (q (w 0x6760ce821f06e6 0x23e210fc4d90c2d 0x3c400081e7033a 0x7b2078c071035e) (w 0x29645058781035a 0x67608e80e709ea 0x282a0d6c1d702c1 0x109423541af8246)) (q (w 0xbbc3e641e780a6 0x25144e187cc83db 0x75c1d7893286e7 0x11de2f2861688db) (w 0x9b2078ca3901e1 0xa0e19782a30506 0xc44189836903e9 0xbbc253832c83eb))))) (q (q (q (q (w 0xc4e3eb85048547 0x1f1a1b4c5d5038d 0x232a2e1c5490aae 0x156c41d42438486) (w 0x19f65d4836b0bab 0x155c33885490f8d 0x5a361c8f912aa 0x3ac2ea40178756)) (q (w 0x403880f10d9f 0x17b41a2896a8da3 0x2c0c3bc8335066e 0x1f2c03b82030cbe) (w 0x300219ac649116e 0xbbc2ad883b147a 0xa8a19ac3350da7 0x295c07d42a3875e))) (q (q (w 0x22dc62588f90002 0x1b4c000881b0002 0x206c03886d1066a 0x72a07dc00101e2) (w 0x26a430683cf098a 0xcd62dd85e109a6 0x259c27a43cf8f8e 0xdac0e981b30336)) (q (w 0x156c10a883b10ae 0x1b4e00088b70d9e 0x1ae437d8a3d03e9 0x1b4433e86c3081a) (w 0x1b4c177812f024e 0x239c038823d01f6 0x3ee00080f11036 0x2454281842911f1)))) (q (q (q (w 0x13042fc892d068e 0x134c27a860d0eee 0x155c41d87c701d6 0x16ec2f0855b0a92) (w 0x7d6000881b0002 0xb2e2ad82cb1075 0x3ec0fa440d85de 0x3c412180f100e2)) (q (w 0xeb45f240fb8002 0x9e20fac387016e 0x156c0784243877a 0x22dc43780f0870f) (w 0x47424945038002 0x55c1c3850310ae 0x31521c3c00101f6 0xbbc0ee8c010e52))) (q (q (w 0x3c420683868a07 0x3c21c3c0710002 0x41c388cb04ca 0x1b461d489ce8cfb) (w 0x1fe464a892905ca 0x1e040ed87390d82 0x156c50584f51076 0xb9645b812301ce)) (q (w 0x1c407d80f10cfa 0x3c600083871196 0x3ee2a485570071 0x3c20d6c11d0359) (w 0x157c24d438785be 0x19f600384228937 0x2f0a369cc0d0541 0xf2455146e38ca6))))))) (q (q (q (q (q (q (w 0x1bbe2a480308793 0xcba378c34f0f71 0x48c379c2ef094e 0x11e4594847a8deb) (w 0x1bd237bcb0307b6 0x1ca40b146f581ce 0x1bf6320886c8df3 0x17ca37fc5f90c19)) (q (w 0x2c0a380c3f31522 0x108a389cc0d0542 0x16a44354717894a 0x1c6e2b886490bc2) (w 0x2454389c65b0e25 0x1cbe37180010e47 0x1c8a39ac2ad0b35 0x82c2bd47238dc6))) (q (q (w 0x82c38b473b8836 0x1b1c26886168e7b 0x15d434285f3082a 0x167c4cf473f8aee) (w 0x1d3e38e85f28e9b 0x17ec3a6475187ee 0x1d441c084270be6 0x18cc39f474d8e5e)) (q (w 0x17843248a9b0e3a 0xe042f98bd68e7f 0x23cc2cf85e10e7e 0x261a3a6c72f0e9a) (w 0x2a6c1c084270be6 0x1d46341859f0bc2 0x20aa39ec73d0ae9 0x1c5c2ba471b8e36)))) (q (q (q (w 0x15c426585e10406 0x25cc38d47178c92 0xfd23a9c4f1089a 0x1d5e2f0860f0576) (w 0x1c6c3a982e7084e 0x167c278874d089a 0x23e2391c7230e5e 0x1b8c47c85b90e7e)) (q (w 0x25cc39f887c8e5f 0x42d180010b3e 0x1b0a39fc7230e5e 0x17cc4c4474d8dc6) (w 0xe0421380010b3e 0xc4239fc74d0e7e 0xbbc03082490e12 0x22dc15f8b11042e))) (q (q (w 0x169436982c707ea 0x1d5a124c8a101d6 0x222407886c50b3e 0xe34213883b0492) (w 0x17141af83810726 0x1b8c48c873f0e46 0x3c42d0800081e3 0x1bd2078c7230e7e)) (q (w 0x156c03a4249842e 0x1b1626f8ac68727 0x23e439783810be6 0x1d4400046f58dc6) (w 0x2400687748e13 0xa0c64a4723801e 0x28f425386af13de 0x2442141c2ef0246))))) (q (q (q (q (w 0xa0c01b472f8e26 0x226c3698b4e806f 0x1cbc01b8683033a 0x1bd201bc0f10d1e) (w 0x1ca418a419d8e12 0x1b4e2ff89fe8507 0x1bd62cf87171135 0x1c2613287171161)) (q (w 0x215a23ec20108f9 0x92408e88b710de 0x18c38989150792 0xb92124c8a101ce) (w 0x2284124888904ca 0x24541c983c88493 0x18c0ab81230e26 0x9945ca888884cb))) (q (q (w 0x1b8c12482c7116e 0xda124c19d01e2 0x1c6c2d086f501ce 0x67422682490002) (w 0x1c2201bc0f109e2 0x1c6c2d080370b3e 0x924000819d089a 0xe3423e403789e2)) (q (w 0x167c38d80370c96 0x67422682490002 0x1a1408c403789e2 0xa2c2528a9b0c1e) (w 0x15dc24685750522 0x231432485e10ae2 0x3c62cf823d0b46 0x11342d087171189)))) (q (q (q (w 0x46607888770b3e 0x31320cec1f50935 0x2294392802d0522 0x13d43c086c11502) (w 0xd7c0ce882901d6 0x2042f08a9b0d4a 0x21dc447859f1012 0x46434188bf01e2)) (q (w 0x13c437188cb0002 0xf744704119806e 0x1abc41487810dbe 0x2a6c1af819d09ea) (w 0x167c08c80e70bc2 0x1a0c0788877111e 0xdc37188cb0002 0x9e436583bc81e3))) (q (q (w 0x134430641198cb6 0x1a1413c8b1f0bf6 0x6762f08a9b0e3a 0x1834307845f0e69) (w 0x10540ce84790bf6 0x23142b885bd0aea 0x167c2d385a3117e 0xec20cec5e10c96)) (q (w 0x183c30b8b2d08ca 0xe142d082d1117e 0x15c454d88c508f2 0x80416185770c66) (w 0x167c2f0819d10ee 0x1b8c01b88cb0002 0x291a01bc0f10c96 0xe6c36940f185ae)))))) (q (q (q (q (q (w 0x1804306419d816e 0x926145861683eb 0x2a6c24682910aed 0x1784324862b0c5a) (w 0x15da132cbc30b6e 0x18cc5b7848d0492 0x1784324869b0a9e 0x2d6c2e142498b72)) (q (w 0xa2c2bb42c38cbe 0xd4457a42e5891a 0x2a6c2ad828d073a 0x18b4319863b0ae2) (w 0x137c30682b105ca 0x16e42f086490d8a 0x99401b83df11f2 0x2dbc0fa87c68563))) (q (q (w 0x92405b855f0a9e 0x1b0a05bc5b90bc2 0x22dc05b883b0a06 0x228447c80370562) (w 0xbc448540b784ca 0x9e20fac61d05e6 0x67414d424996c2 0xac62d48bc6833b)) (q (w 0x24542d284291215 0x7c40f987a10562 0xbc442f877703de 0x1a5c27a861d05e6) (w 0xdc47389190596 0x3ac2e285e10c92 0x22242ad88a11076 0x149a05bc0b704ca)))) (q (q (q (w 0xd441ce42658bda 0xbc6148857c8597 0x17520c0c53b0301 0x7c418742f383a6) (w 0xe4e03388e8870b 0x322a1cdc0271635 0x1464527439d8c82 0xf2617d88d88763)) (q (w 0xe7a1eec2fb1581 0x1924265439f8b72 0x1196327873a88bf 0x2fd223ec66316c1) (w 0x168c387448d8b66 0xfb619183ec8937 0xca0ddc3fd0375 0x18842e740338c62))) (q (q (w 0x11b608d846c8997 0x26da281c5b70df9 0xf340e145278436 0x14ee06f84108387) (w 0x6c20f1c3fd03c5 0x18c4fe41b18c92 0x11fc132877887fb 0xbec32c899b15ea)) (q (w 0x2f0c316850284cb 0xcce1d7833288ff 0x1852281c4f108fd 0x3ea268c4d10c02) (w 0x17c0b340fb96b6 0x28dc23f454f83c2 0x18dc1a1447f89e2 0x44c19a455f8c56))))) (q (q (q (q (w 0x15242ab84930f8e 0x11fc01b80b70ab6 0xdc23f840c866b 0x215c08e81aa8927) (w 0x124c45b8037066a 0x6ae23f88a11036 0x4ec2a48557079d 0x4ee23f80b70356)) (q (w 0x17f43f084730d45 0x4ec20688b68357 0x4ee23f80371142 0xbbc1d7812d0625) (w 0x112c026802c8627 0x137c1a383d11352 0xcd632f8b5b0102 0xa8a161c2c3116d))) (q (q (w 0x4ec42b82c3025a 0x4ee01b847f1142 0xac2151c5b912c5 0x192c2d485710e7a) (w 0x32cc3bb42c38bc2 0x6c440d43cf8f02 0x15dc18b828687a3 0x9dc31685e11536)) (q (w 0x167c13bc3970c96 0x1b3413142878d06 0x245410b8af90e66 0xdc143885717f6) (w 0x4ec34088b70d06 0x9da131c47f11f2 0x9de47c86830b72 0x206c27c84090e81)))) (q (q (q (w 0x10944b086dd126e 0x2be419987330e6e 0x85c13b885705e6 0x23e41318bfb122a) (w 0x1a0445b8683006e 0x2a6a131c47f0276 0x85c19988570502 0x2fec48a84290b4a)) (q (w 0x22dc341803704c6 0x98e23f813b0d02 0x222409d83c311f1 0xf4213bc47f04c6) (w 0xa0634088b70246 0x9dc1408bfb0255 0x4ec23f82631112 0x7740b0412b8d06))) (q (q (w 0x62e0c581c68277 0x137c2f083630895 0x2762131c5c11126 0x9de09184510c3a) (w 0xd22140c05308d5 0x27ec1a542878566 0x992179c2fb07ba 0x180c5cf426595ee)) (q (w 0x203a18bc5710b56 0x384411433393f2 0x1694558434b9006 0x3c2774363842e) (w 0xe7417e85490c7e 0x16f4302847904f2 0x15c42d58317173e 0xc5e32986830c82)))))))) (q (q (q (q (q (q (w 0xc5c34680e11029 0xd941d7812d06c6 0xd2c2e683330dee 0x1904278868f09fe) (w 0x194c535855b006e 0x4ac05b826514f6 0x20bc0758894806f 0x184c15786a284cb)) (q (w 0x170c23c84d30bfa 0xdc2f0864912d6 0xde40954037816e 0x2de28180370a66) (w 0xc5e40a80e11069 0x2de01b84b1016d 0x228405b86cf0255 0x34c1b74363816e))) (q (q (w 0xd961b180370256 0xd9403a81b1006d 0xde05b83630256 0x137c23c85ff0c19) (w 0x2de2f086831536 0x42cf82e51179 0x15c42f08649006e 0x2242d180308257)) (q (w 0x18342a485570bfa 0x17842cf882b09be 0x4ac05b82c28363 0x42cf84f10362) (w 0x9cc08c40b7806e 0x137c37f4119875a 0x15242ab84230d8e 0x15c415885750406)))) (q (q (q (w 0xdc000859f09e2 0x4ae2f08649016e 0x1024187899909e5 0x192422f857503de) (w 0x2d6c04441b18bc2 0xb0e32f85490aae 0x34007840708bd 0x155c5ad81ef0012)) (q (w 0x1a0c32f885f0a92 0xb962f08649016e 0x25ac57183350339 0xb0c2d082e501d6) (w 0xdc000859f09fe 0x4ac05b85e10c92 0x2243168b5a833b 0x15242ab835f0362))) (q (q (w 0x1924458896b05de 0x2a0407d41b18bc2 0x1e0422f86c10c5a 0x1a0c42f84f503de) (w 0x1784324896b06be 0x20421b826281f7 0xa6c1328975068e 0x155c2ad80fb01d6)) (q (w 0x6740d885a10a92 0x2dc000859f09fe 0x1722040c0370256 0x225426f860d0bfa) (w 0x4ac040889b0b42 0xdc000859f0bc2 0x3c0048406806f 0x18cc54d8491001a))))) (q (q (q (q (w 0x80422f85490aae 0x72a01bc0b7006e 0x155c62b40818146 0x15743e340b78a92) (w 0xabc13c40fb8a9a 0x3400784008257 0x1ba0cec421083a 0x78460f406f83e2)) (q (w 0x115c177806e8363 0xbbc5cc406f864a 0x5843948a8084c7 0x168c10b8c9684cb) (w 0x16d44cf42c385de 0xb0e09182c285cb 0x15f219acc370cd1 0x17c47c434789f6))) (q (q (w 0xa3430943638ff2 0x48c3ff43658bd2 0xa0c0b3436f825a 0xde61b580df0507) (w 0xe0421385f30901 0x17f432f89b48703 0xe760318bcc872f 0xf345f943c391f2)) (q (w 0x10361e586a287a3 0x9da210c0df1501 0x103213bc2170852 0xe9c64a440d8c0e) (w 0x31ac36b8bcc874f 0x114650b83fc886f 0x109a13bc5a504ed 0x19244b580b7081a)))) (q (q (q (w 0x10362a980370bc2 0xd4415784d70595 0x17f4351861306ca 0x25ac2ad80b709a6) (w 0x1a3c206894f0d06 0xabe32480370aa6 0x7a165c9d30ef1 0x7a1b2c26f05ae)) (q (w 0x9e200fc0b9052a 0x28c0e442d785ae 0x37602c80dc881b 0x6aa1b2c0a106c9) (w 0x10a453841ab8b8e 0x11ce3ae870288bf 0x11fe44d85a11129 0x1d52240c42913e5))) (q (q (w 0x3740b28413180a 0x22a453840dd83ba 0x2f44194858c8827 0x2fc2c543298f42) (w 0xb3c5138256817f 0x1f404581ff0afe 0xb3e28c85088117 0x11f42ca827304f1)) (q (w 0x329c31986890d16 0x12461e385f70bea 0x189c2848c230b21 0x146c4d186750c46) (w 0x145428444938cca 0x2cdc33444b189ca 0x13ee2fc8adc89af 0x2e12281c6270a11)))))) (q (q (q (q (w 0xb8c13c45338422 0x28c0e28c8706b2 0x28e26980f10102 0x38c299811f065d) (w 0x8d206ac2ef01aa 0x38e2cb8595009e 0xedc1f3837d0be5 0x2f9c56c40f18f12)) (q (w 0xacc542411f81d6 0x14ce6118446876f 0x1d940b28b8b08b5 0x15363e287c30dbe) (w 0x15760f081d70fbd 0x157442381d50fd1 0x16ae02783428b23 0x16f628c84330a11))) (q (q (w 0x10ec6238b8f0809 0x146426784330b7a 0x146433845bd8cca 0xfae02e83ea8b83) (w 0x224200867f05f1 0x1464006800f0012 0x143e332850e8b9b 0x173e597803718ad)) (q (w 0x446088808702f1 0x26d22eacbe31381 0x29f400445e98cba 0x2e8c0a081370222) (w 0x15242ad85570a3a 0x12ec00684468223 0x17e626d80048bdb 0x17ee20184051255)))) (q (q (q (w 0x1354207800d001e 0x103e2a485570a3a 0x442300c51d0ad5 0x103e30084f1081e) (w 0x154c05b8c150221 0x4465db840f0a3a 0xb945248169174d 0x2e5428e85530312)) (q (w 0xfd415d89af076e 0x2a020b4c111059a 0x1e4439980eb132a 0x1ebc2a982ef065a) (w 0x44c09b879b0022 0xb1c0b48173177a 0xd7c4d78b950a3a 0xb341fa83a907ee))) (w 0x1698222 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,1860055372157902903),(2,981897982156111924),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(11,14905446628856175190060),(12,4612235516961259692061),(15,62871669742819887648219278),(20,792726454291046533),(22,100616858050710),(24,981897982156013608),(25,104465752809644),(26,74357424277872794607616153),(27,16979255381),(28,981897982156128310),(36,1035941177416278159),(40,59847953106111429574983815),(50,1135026966690889852),(53,106115691372716),(55,421967749017621098016838501415330152333316),(56,761165517469425716),(58,9150287705672744869909),(60,972888032578576517),(64,932349587141869713),(68,1035947774888738918),(69,6678482549341814923397),(72,7674768858908179153032),(76,108202919607636518030991401),(77,106115624247465),(78,130857454854342),(81,932332544107618440),(84,10847144917140509089798),(86,130855374028969),(87,106115154387103),(88,6678405983748827086872),(89,824258248953741447),(90,792725353370058887),(91,139102449680468),(95,257522661627167865631792218134),(96,127556503576740),(97,15237235799160585879571),(99,1581237),(102,2150190453584401461496005454520324),(104,116010960257179),(106,540419908405385789073630399235132445892629),(108,544992735221162009),(109,544992735221162013),(110,381130708009815834488214733965315358793736),(113,609138438975003871658447847592),(118,16510279852),(119,229253879078941),(120,12953493663),(125,1139547059462455416),(127,689132662241525788),(132,959366236432547868),(136,9335020885181033939097),(138,106115154387101),(139,1396149973036507155),(140,589329584920792354773838282921),(143,382838957232504861),(149,105015844151468),(152,103366375415977),(153,9150301217023463555192),(157,10330469431197724491796),(166,9150553421901131186296),(170,100616992293023),(172,569517707961677439213285941417),(173,83571205439512),(180,626462647242166089825524064388),(192,10404391531424638009371),(193,12953493673),(195,1499308),(197,986392782670373014),(199,12953452701),(202,56826376422338053885018252),(206,119861063303365),(213,113812943741087),(214,10330568530181138620436),(215,3210116305032505925652),(216,10330505479785952755729),(219,136353267556472),(220,135252010827828),(221,262470492369558262365773406226),(222,13490323631),(224,2150158272886700134584118252052486),(225,135252883529885),(230,130857454641328),(232,1711436585125765149),(241,28715308949552778044293124),(242,11363577185613537157125),(243,8560226109437797523465),(244,13154754729),(245,15906382015),(246,11437373174605322559519),(250,487301963811353665401371977905545115148292),(251,1315079681447600132),(266,12282224793),(268,5756032705080064180249),(271,1062977069167222960),(272,9150337241971252297848),(274,9297920205609078169724),(287,824256599485046807),(289,74357498236005666696560806),(292,74357498236005666696650924),(298,100617462055062),(305,11437274089915827871769),(306,18135916674775919785852948),(307,1044953874296258756),(309,134156258173124),(310,32038895686789422668677150),(313,8781695134059420057773),(315,3800421132487614603289),(316,12483674284),(319,1433759),(320,8560226109437932765193),(321,18135842811238431282331656),(322,864774699728445464),(323,15503712431),(324,100617394552884),(333,810733705034899477),(334,6715299436706505596949),(335,16711753897),(336,12953575596),(337,1139544861311574212),(338,864791192402862134),(339,106115691282591),(340,13490315433),(341,139103791775908),(343,2072663),(344,134156258173092),(352,14905446628855839596585),(353,36573806464465124410597401),(355,16980123831),(357,1071984268623208631),(359,1108003719927636166),(363,102266461061265),(367,2039977),(376,9003074081740289450157),(377,74962403651473226972954744),(380,1040450274668888260),(388,12819202207),(389,105557948629016),(390,98967187406900),(393,3468379734762796261407),(395,8486204919017993052181),(396,103366241058964),(401,103915996954781),(403,13892944031),(404,1022571721747150195295640870967),(409,7379400274594278998037),(410,36574064795469738422878230),(412,104465886920854),(416,99517413433477),(418,57128497286855859746668680),(419,604186074133510528675668705444),(420,1892518),(421,6198808653876867432469),(422,16778797239),(423,11363433064927097757716),(432,864777998263328798),(433,9150485859658302169097),(434,7674764365205096071313),(435,7084207323526202368121),(436,614080526692386123176872165496),(439,711652309847171095),(441,3210048756537197215775),(444,19647000085756718019190792),(445,106115557138606),(447,106115557081245),(448,9335115465172194959549),(450,11363464594523139973161),(451,761166618121920597),(455,1556591),(456,1265568125979009046),(457,74959046177398833338679416),(459,16980238519),(460,7047480494406002516116),(461,108313439338637),(462,84628017435291377369079833),(463,13758963876),(464,1135012671898681500),(467,215420307399717210549720915988),(470,12483698857),(472,127008291610825),(475,12953444519),(477,732948758678933967724783665156),(478,9076843046387410395302),(479,15503556767),(481,5679688767732671858479633814249497),(484,959367338091946117),(487,103064763508823717417771046),(488,13893116063),(489,102815008792726),(490,136353938645112),(494,100617461899397),(498,105015844151461),(499,106114684649631),(501,10330361345906179227665),(502,815247201609703581),(508,80273342496835),(510,84628017435285879810891796),(511,26297272815874929468842004),(512,108311694327940),(513,109411205955716),(514,116008275722372),(515,124804368744580),(518,932349587141902481),(520,36573843357940076079423508),(521,933476310235312893700679827481),(528,11363464595622852796441),(529,954875284611965060),(531,139101174472878),(536,12027736546106405347334),(538,70126220906302428560302276),(539,28412966787176825497001992),(541,972895730502393991),(545,1035945575865450695),(546,963883583378350214),(547,1035941177416278150),(548,1035945575462789254),(549,1035945575865442438),(551,1130534363924660398),(552,1764750391388116592179034271719444),(553,1769617),(555,1491011),(558,10330559516384411435016),(559,13909308950172276285465),(561,27985092676),(562,1044959371854258309),(566,3136239256746529644569),(568,9150233644881338966041),(569,2679079),(571,127557308907693),(572,139100905971886),(573,135251608567967),(574,1044962122311065775),(575,8486403092796035375156),(576,812120101642940573180854870041),(578,112709740839044),(579,100617260728470),(580,113809252466820),(582,1108012517094449353),(583,120406322233476),(584,1108013067185692855),(585,16711868599),(588,137455463948487),(589,89464975227449398050234376),(590,15680218895398507937804),(593,113260906135695),(595,20871553044),(600,135254360367302),(601,106115490046097),(603,139102650802335),(604,135255903707313),(607,972891331717488790),(613,9113736524087724253348),(616,1044948926493753519),(619,4464580457792821952520),(627,972894630990749843),(631,981902380739747986),(635,27986010197),(637,1108013067185807558),(640,16510361772),(641,1108020213004820678),(645,118761685827734),(647,7969961829224420925593),(648,972895730502197383),(651,118211795869897),(655,136903627546777),(659,108210298305266000844955695),(661,1646745),(665,609136020532996765652872659143),(668,1121512868871053481),(669,36573843357952170841579545),(670,981897982155915292),(674,972895727280881799),(678,62644859306504348157042580413921566728),(679,10330505479785952739345),(686,711647910324084761),(687,1130507972356915350),(695,815235655193903188),(697,130857722839185),(700,129757942939812),(703,815247201072816281),(711,106115489849489),(712,864777999537676313),(716,74357498236005667501957255),(717,1071984270166769830),(718,1107989424329973917),(725,74356280566225577106915463),(728,16712106215),(734,1044953324943122615),(736,14430101705),(737,139104865599608),(738,2072764),(740,139102046814260),(741,73753035303672658330419349),(742,8043748803320638677094),(743,9335034403677772824780),(744,106114684592287),(745,13825712275),(746,1697891148070559782),(747,1012738319093439244299231444996),(748,3136077110665189425169),(749,8486326530506013008022),(751,200118431744044),(756,16980492503),(758,8486484173537817460935),(761,12953534641),(762,15503728817),(764,981899631557771316),(765,972895726811005060),(768,14430109849),(773,136352193814648),(780,12953510045),(783,16510189727),(786,124806717800596),(810,972894627769270419),(821,4464575970687882534953),(824,14497210569),(825,136905708208297),(826,16712007896),(827,977373488384475176),(830,954875284611965063),(831,8043748802220925706372),(835,118211795820692),(840,12282380460),(844,1117012568382734456),(849,1949886),(853,12953313437),(854,8560226111637157363848),(855,382838957366747161),(856,9076694401208206639236),(857,1787965337157812228),(858,1121526065158439108),(859,130855843791021),(860,1823994134176776196),(861,1035927981732978822),(862,114363102265517),(863,27985092628),(864,3547445),(868,9076667379610442629270),(870,229261395533844),(872,106114683756605),(874,100617462063261),(878,3514649),(879,3547417),(880,3219739),(882,3318043),(883,3416349),(884,2535556242401824443232662807896093),(885,3547421),(886,3547423),(887,1139523969113980968),(888,51177427936563469212387985891740778502),(889,3136194219649737605140),(892,1391626030229389320),(896,75564985024914070546145437),(898,100617462005910),(901,10957658747848140128288),(902,12953510057),(904,3547433),(906,1783483730447679532),(908,1819512527466643500),(911,103366643851433),(912,1098981675453816980),(913,981897982156275784),(917,9187451443338951557268),(920,257522660298858166140035997704),(924,3547447),(928,110514207752345),(929,3350847),(930,118758464233607),(933,74357940935341590908985522),(935,139101174464689),(936,16980123753),(941,3285329),(945,3481929),(946,3514697),(950,16711852215),(951,80273342496875),(954,900800198816596040),(956,12819292332),(959,3514709),(968,954843394345042004),(970,864771401797632064),(971,1134987379439861884),(972,963850593599782998),(973,819735405523927094),(974,1035908187637710950),(975,684627416702812184),(976,3383655),(985,657604719426961424),(987,1134992872366907445),(991,1108016912255041711),(995,1117012568181407864),(996,118760745795717),(997,9150409303414520447096),(1000,3416445),(1008,127557242003632),(1011,1892550),(1015,900799093062967305),(1030,15973810381),(1036,1396149973305188390),(1045,1035937876733272169),(1046,4464580473187864035348),(1055,186922681409561),(1061,711649014467035166),(1070,16443564239),(1073,16711491737),(1075,227055460081686),(1076,117110136447123),(1079,16980041887),(1107,170982246203442),(1114,15503646879),(1127,1121531563521802409),(1128,129757875667113),(1129,1108005919353659527),(1133,129757943226576),(1134,7379517371482253041727),(1137,26296534923593984560586772),(1138,127006345134249),(1140,1116972980930379896),(1152,113262583849024),(1169,1107989974220185750),(1170,846776247090651269),(1172,11363577188362450542617),(1173,118761685926086),(1174,3383639),(1175,3383607),(1176,18740379517029239962648584),(1177,25691961310803128658108438),(1178,138004749852849),(1180,9002857884217955917972),(1181,1949907),(1182,154487222747158),(1183,1396149973036736534),(1184,11437373172956055117855),(1185,118761685926038),(1187,118211393167510),(1188,11363464594523139842073),(1189,981885336094474395),(1193,119307280253000),(1194,119305065267224),(1195,188571948974100),(1197,2548021),(1198,2287643992259098345492),(1199,100617260621974),(1200,3416405),(1202,106115489980583),(1208,16712106216),(1209,12953551017),(1211,1387138925356941332),(1212,9150274193224595308596),(1216,136903694672053),(1217,106115624304809),(1222,3088693),(1223,104465887019158),(1226,3416373),(1227,1265544484197122068),(1230,7969961814377993781383),(1233,16712106200),(1235,12953567401),(1237,968374537145335958),(1238,905329639316308104),(1240,16712007863),(1241,886458763938104537795170590758),(1245,1121496924677243028),(1246,136905574121655),(1250,3210048751038095368212),(1252,74355948493290008633311256),(1254,1044931881915711621),(1255,106115624206397),(1256,12953510069),(1257,130857454665901),(1258,28790398996),(1259,16845750444),(1260,3210048751039303434262),(1261,1071984268556165296),(1262,257515709381291302889053274120),(1264,810733700538114069),(1266,855786744209186966),(1267,74357940935341591244529842),(1268,1098981675453816996),(1269,15975348768584749072392),(1271,11363577185613537116185),(1277,1098977826827509908),(1278,10330568524683177787400),(1281,93695551328666361425813529),(1283,2810165),(1285,382823562190438420),(1286,18858287124),(1287,7895855029175781105673),(1289,11437274089914821238809),(1292,1396146124611698710),(1293,12101951365465422479368),(1294,1044959372659425413),(1295,10367340402996542652436),(1296,936843839980814476),(1297,135255903658143),(1298,22818234453),(1302,7084252354570109820981),(1303,170979897163798),(1307,2040009),(1308,249),(1309,9335151503865019818162),(1310,20737335316),(1311,2039991),(1313,186922681212953),(1317,127008023060648),(1318,1071984270166646959),(1322,137453383458999),(1324,423386199433068564),(1326,7822131103828367581207),(1328,3136090621464071536648),(1332,16712122584),(1335,102265051635858),(1336,1697904892972556313),(1337,391859901523214356),(1338,3800421139085892173844),(1339,9002983985007522160773),(1340,2040024),(1341,2039961),(1342,1769679),(1344,1387141674270367764),(1345,118757524684933),(1347,972870438513442949),(1348,2040039),(1353,106115154460838),(1354,8523251546600475107475),(1355,1035937873579024425),(1356,106115422920873),(1357,16980590780),(1358,118207768871048),(1359,130857723289776),(1360,32040039506528530462162974),(1361,1540287703248609302),(1362,124807187701924),(1365,120410953269398),(1367,1130537662727880868),(1369,118757524660360),(1370,841824919191954792463481225220),(1371,15839338672),(1372,1107986125795221654),(1373,1040435979809628310),(1374,130855844028592),(1375,74357940935336641697374386),(1378,96766755176584),(1380,106115154485398),(1383,14429986975),(1385,1121500773102297223),(1389,1135011022027219100),(1391,73752444949314401467441285),(1392,1540287703718486089),(1394,2040023),(1395,16510337196),(1397,100617461948569),(1398,9297978755151536250903),(1401,1121499673590669476),(1402,74357424264358147099312296),(1404,11437373174605322436639),(1405,609121814252488070783233523847),(1406,3136252754899148898312),(1407,229253879201812),(1410,11437260579116744433689),(1412,64079746868077093224218708),(1415,1396163716931960851),(1420,3136194208104395776020),(1422,108202698242201285109932073),(1423,981897982156210240),(1425,106115489988767),(1427,959366238378950809),(1431,981902380337037398),(1434,972877035583185029),(1436,4464580457792821968904),(1439,127558852673712),(1442,1892542),(1443,99135754491495030974652441),(1445,10330505466592283009044),(1447,16779108542),(1448,968378385771700374),(1449,1071986467646464175),(1450,74356870862035935812698271),(1452,11437229051169768464409),(1457,972895729159970963),(1459,89464348038150891455676424),(1460,106115624304785),(1461,127007351972016),(1462,8523368657784785150088),(1466,117108257226888),(1467,2150098845719447346883892655210500),(1468,9261373541367982907558),(1471,19647073881740212246355976),(1472,15827450544176243048456),(1475,1130537659036631188),(1479,8560262142083443769477),(1481,7895918079571503816727),(1483,118211594469526),(1485,4706088535477877643381044008779910),(1486,137455463833759),(1494,127557309145264),(1495,972894631594852500),(1496,9076770979996205768857),(1497,1540281106178498585),(1501,10330469432297236119560),(1502,118757524668551),(1504,135805256892580),(1506,1099005867595309229),(1508,117110136520837),(1510,10330568530181138620424),(1511,99517748977797),(1512,227054990180374),(1513,2040021),(1514,1035925232349929606),(1515,129757942980784),(1517,1769673),(1518,1761481),(1520,1540278906014588953),(1521,3088695),(1526,20871848040),(1527,9150292209824074612856),(1528,136905708437720),(1529,1695934),(1531,1044962122311262409),(1533,2048231),(1534,127557309161648),(1535,609136020532996765652872659078),(1539,11363757329598631878676),(1540,1067452079008948356),(1541,1108005919353659542),(1543,1107986124788383891),(1547,16711876777),(1548,26297272838392929216364569),(1549,11437260579116945760281),(1553,1108004270019068039),(1554,136905574121687),(1555,93091900179186579986096153),(1556,16712007895),(1557,604184865207686419244234604676),(1560,206716306792489),(1564,9150562459340244230296),(1566,139103792021700),(1567,7932955736241568268438),(1570,100617461989524),(1571,118761685704851),(1575,127556839121065),(1579,981901280825409620),(1582,1071984270166999238),(1583,127558852591782),(1586,7822122094977765023765),(1587,130305081458861),(1588,981897982155882520),(1590,120411020517574),(1591,118210789040281),(1595,1108003719927611415),(1596,4464580457792821968916),(1597,16712106185),(1599,1062977068563013765),(1602,15503794352),(1603,96766755192968),(1604,66527433498644),(1605,139104597156028),(1607,7969948315127138263193),(1608,11474370266987869519910),(1609,10330307299411780313096),(1610,11437373172956055117849),(1612,25300738068),(1613,117108257128581),(1615,16778715295),(1616,36573843357957120254713887),(1620,11437445230550093045801),(1621,71335183601388607151308932),(1622,10330316306611035054088),(1624,954875284611965077)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2612836 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xedc0b48029150d 0xa6088851d059a 0x444014842712e5 0x44631085028053) (w 0xa628e8a7d0051 0x1d020b4c65d059d 0x3c006867f0802 0xa42ab85c10012)) (q (w 0x10fc62e40298a92 0x52420041898c06 0xddc21042cf82a2 0x59400a816085cb) (w 0x15ec012825a802b 0x13c1a441658406 0xdd41c2440f8fce 0x82c3128a1c86eb))) (q (q (w 0x6941a983a2870b 0x100c2028508834b 0x184385824a8747 0xdfc1f8424b8592) (w 0xe9e17783a68843 0x4ee06f83910275 0x1ad2281c2af1131 0x16dc321857b1812)) (q (w 0x18162d186688b83 0x111a303c4470a25 0x28fc3cd460f8976 0x18ae5038be08c4b) (w 0x190628e813d0a15 0x196617d864b1475 0x1a0606b80e50d71 0x1172342c515175d)))) (q (q (q (w 0x24d41f8468d80c6 0x268a1f8c6a307ea 0x46462e46978a46 0x16d431986890d16) (w 0x248208ccbfb0bee 0x8a412b45b5855e 0x2b240258a928d37 0x4fc05946a585f6)) (q (w 0x4d409f87988167 0x18ae31589288d87 0x13ea08fc377023d 0x7741bc44fb887e) (w 0x1b1610b8a1886f3 0x2762228c2ef08a1 0x305a363c2170852 0xc0413c46cb8a46))) (q (q (w 0x130428546c98d92 0x1b3e0318b668983 0x1b4e06280cb034d 0x1b8e06f83770629) (w 0x6217cc43905f1 0x12bc2bc40198c36 0x87a04ac0950736 0x16ec30b421f8bd6)) (q (w 0x12be26d839b8bc6 0x19fe33f84330011 0x2aa343c0c50d0d 0x229c58740ab857a) (w 0xaec13c42bd85ee 0xbde53e85c88577 0x210a2e4c4d30bf1 0x17e61d483cd1406))))) (q (q (q (q (w 0x185c30a82970575 0x18424d42bb86a2 0x1bde1bf83f28deb 0x209237eca391141) (w 0x28341fe46ff86fe 0x1246331849087fb 0x42d1889b0b3e 0x1a2434f47038dfa)) (q (w 0x17dc11a80050796 0x17d42078bf716d6 0x15c4381830d0cb6 0x169c2d188951136) (w 0x8f437e80010b3e 0x16e426c8bac861b 0x226c37a87e489b3 0x1bf415f85f505d6))) (q (q (w 0x1c0e26d86008deb 0x2a7a384c30d1132 0x31dc198470b8bee 0x184c1d486890bda) (w 0x1974351869d1276 0x44c2128aaa8e1f 0x17f419a858d000a 0x226c10b870f0be2)) (q (w 0x22542d385e50e16 0x1e8437a87090a02 0x1f143dd87390e22 0x14ac44a85a70cd2) (w 0x226432e86fd111a 0x18dc52a46f5861a 0x1bd41e38143067a 0xcf618688990cba)))) (q (q (q (w 0xfcc178c4a505e1 0x1a242fe80050bd6 0xd3435186230c66 0xfd237ac3c7030e) (w 0x1ce437a888d0bf2 0xcf440286050f8a 0x140237ac6fd1136 0x197437a870985c2)) (q (w 0xfda37ac30d1132 0x46c59c81cf0dfe 0xf1c1e6888d1086 0x18c28086a304de) (w 0x17dc52588950b4e 0xcf440286f50bea 0x226437e823d0cba 0x109c3a7430d861a))) (q (q (w 0x198427d433d85aa 0x13ee2f1826a884f 0x111e63688d3088d 0x1bd60a786650a25) (w 0x11fa055c4c50155 0x15a417b44c589be 0x1bfe3328bb085ef 0x1c2e3f3840f0889)) (q (w 0x1c3e17b86a91145 0xfd41a881e90749 0x21cc17383f7191e 0xf140e34713911e) (w 0x4740918843111a 0x76c02f8a610226 0x209438988050536 0x169c2e4854b0a86)))))) (q (q (q (q (q (w 0x15a417b84a1112a 0x225c44c84e30fca 0xbde26f870f111e 0x133e26783b10009) (w 0x22542d3811910e5 0x128426282f7099e 0x13162a385c885ef 0x15045fd42f785ee)) (q (w 0x183a2a0c5c9099f 0x14fe636853f1846 0x15042b485c90cba 0x24ec495454189be) (w 0x426288968b93 0x1bf417b85411132 0x12f425d85c885ef 0xb4c050801e897b))) (q (q (w 0x1316270856a803f 0x109a2a0c5fd0bd1 0xbdc2b544278b52 0x183e32e85008bd3) (w 0x2b7a2b9c2eb0ae5 0x1544002470f8206 0xd6409547138a8e 0x23f42a080b686b3)) (q (w 0x1c5e3548905055e 0x9e01384a90845 0x185434e868b0759 0x4fc09a87908953) (w 0xd44146812a8e37 0x204c06f88328257 0x10f42cc471d9132 0x13b43a547258cc6)))) (q (q (q (w 0xbec1a8831c89db 0x1ca40678aba8e53 0x1c82064c64f0192 0x18fc1aa835b152a) (w 0xbec2b886630192 0x2f1413c40c98c9e 0x32432785710462 0xbec062833e819f)) (q (w 0xc82062c663019e 0x193c1038577052e 0x33c06282430463 0xbec2b886630192) (w 0x9e42778abe818b 0x172c2f2848b0642 0x82c2328577088a 0x8cc201864f000e))) (q (q (w 0x198c2cb8595149a 0x17dc06282fb0ae2 0x172c39284008193 0x81c118857b0056) (w 0x31432782fb0ae2 0x33e3278bc48057 0x8c62bd8a1d0801 0x165411984030416)) (q (w 0x31432785710b2e 0x3262fb86630192 0x100c119c5f70b29 0x314118820b0487) (w 0x8c632786630ae2 0xd6e33184410b31 0x8ce2b886630465 0x107c00489e70491))))) (q (q (q (q (w 0xac201820b0af6 0x31432782fb0cc6 0x10fc2b8835b0462 0x15f2015c0c90466) (w 0x316327820b083e 0x121a015c5a90055 0x2332064c2fb13f6 0x8c618787b7145a)) (q (w 0x676326819d0ae9 0x8ce48180371219 0x9262a385510061 0x2a2187c30107c9) (w 0x324a054c43108e6 0x1614198435b81be 0x151c2a887c68863 0x48c5178330887f))) (q (q (w 0x2de2a980b68883 0xe12232c1430d85 0x1a241a6410b8216 0xbe628c82f8870b) (w 0x2d52239c4e50d09 0x169424044ef8cca 0xaee09582ba8903 0x2a22cac13f1339)) (q (w 0x193c179403b8076 0xbce2d286ce8153 0x3721a3c64f068d 0x14bc23740dd87f6) (w 0x23ec2d0891687f7 0x22ac2d088b088df 0xee25a803a8a5f 0x166640e80e71145)))) (q (q (q (w 0x2f8428282410075 0x436c878513fa 0xcbc19686bf0246 0x48c07382ef094e) (w 0x11740f385068077 0x1e1436c80010b3e 0x20f4154832283cf 0x11762f28bd68483)) (q (w 0xd9223bc2e108ed 0x2da426c837b0716 0x105427d436585d6 0x18fe20187e689f7) (w 0x1a16007800d0012 0x15c4000859f17ee 0x165c15680e28d87 0x13ec31085f70c22))) (q (q (w 0x42cf86c30bc6 0x46608c857109be 0x123434285e311b5 0x42cf81190cc6) (w 0x47a08cc57109be 0x133c08c40198032 0x222c2d189168233 0x20944e786ae891b)) (q (w 0x179413c82a11532 0x208c15482e70c2e 0x184626f80010b3e 0x9a4349849d1541) (w 0x61426683b9033e 0x1b843ad87430026 0x1e343c787930bae 0xcc458780030812))))))) (q (q (q (q (q (q (w 0x16142c1846b0ace 0x2f840298425096a 0x1b7c375892d13fa 0x1df40ed81cf0e72) (w 0x296450587810eee 0x168c3088a4301c2 0x137c22680010b3e 0xd92001c6a90246)) (q (w 0x73c3fa8853079a 0xec44d8a0b03b6 0x152c0018835062e 0x14dc08c84df089a) (w 0x616091815708ae 0x8042f2841b0129 0x109430b846b017a 0x2f84174807f111e))) (q (q (w 0x1b0449687e905ca 0x282c3c0877703b6 0x167c4148a4301c2 0x9e203fc1230002) (w 0xc8431d82fd019e 0x21dc2a5807e812b 0x1aa40c288c50b46 0x1fe08c84df0002)) (q (w 0x6413c8a991009 0xb9c30b85dd0bca 0x1ff42d188030552 0x167c295854b102a) (w 0x1aa4185418589be 0x1134000807f030a 0x540f1407f8232 0x26c4668af907c6)))) (q (q (q (w 0x2c3c1d482ef1146 0x16142178331065e 0x1b7c496886717c2 0x222c3c087770e72) (w 0x25200ac1230b46 0x1664120864f0402 0x25640e80d301c2 0x14ac40e801509ea)) (q (w 0x245c2d1888b0552 0x42cf803700fe 0x223200ac5370232 0x185c0c185dd0032) (w 0x22942a582e7104e 0x137c000859f0d52 0x168c43a80371172 0x5400081191162))) (q (q (w 0x23142d18876802b 0x1fc354848c80ff 0x1de42f28bd705ba 0x197c1c286890d42) (w 0x42cf8037002a 0x7a407640158232 0x12a42fe8065082a 0x542cf84df0cbe)) (q (w 0x46448b85a31116 0x271204dc0370002 0x6ac2c883a90862 0x17f417382e90d46) (w 0x3b6091859f0fc2 0x233435783e11929 0x136410082e71146 0x129c0768065073e))))) (q (q (q (q (w 0xaa4295881d012a 0x168c445809b1172 0x42cf8037122e 0x223a04ac0150232) (w 0x1e2c35486c113de 0x1094152828517c2 0x167c173825308d6 0x8040f784150002)) (q (w 0x1f84634409b873e 0x39c35f81e681db 0x48c2008a99000a 0x240068b1f04f2) (w 0xaa43f08039001e 0x185c2f284d9002a 0x1aa426f80010b3e 0x167c26c80ed012a))) (q (q (w 0x223a002c0150002 0x6bc49980d31272 0xaec1ab86210b22 0x1a8c25481ab0752) (w 0x22942fe8123075a 0x167c3548809163e 0xba417380150002 0x1426f80950136)) (q (w 0x39c0638872800b 0x21040ea8a0a8073 0xb8417583ed0fc6 0x21cc1c583f305aa) (w 0xcc419783a905de 0x48c2c28039094e 0xe40918a728137 0x21dc00080030136)))) (q (q (q (w 0x25408c88830d52 0xc41d48bf28007 0x2ad410e85590882 0x13d4411801b01ae) (w 0x1e144b08a4309e6 0x220c09180150a0e 0xc23a844d0232 0x15641e880308037)) (q (w 0x1ddc4968bb31082 0x200c1a580e5156a 0x1ab4018403988ea 0x21044fe83d100a6) (w 0x29643c085630dbe 0x10bc15e803909ea 0x6c21285850b06 0x1aa443b80030cf6))) (q (q (w 0x21d440188830246 0x1134000859f000a 0x25400a811909be 0x31c03f400388ae) (w 0x22c401d889b0d52 0xc11e85a3102a 0x25408c844d0002 0x61c23b88c48007)) (q (w 0x137c000859f0d52 0x1600180950232 0xb74145839f0061 0x17944e98bd70bfa) (w 0x168c2cf818709be 0x40028003002a 0x102414040038a56 0x562fa8b3e800b)))))) (q (q (q (q (q (w 0x18cc4eb82ad0b2d 0x136c342401b8cb6 0x17dc26789d309a6 0x9413040398b3e) (w 0x7f430b84db0846 0x20ac16e85e503d2 0x61c01cc59f0072 0xee27880010006)) (q (w 0x2fec351828713ad 0x134c263407f8bee 0x178c1268c2a812b 0x257204dc60d0c2a) (w 0x8042f481770536 0x15ec2b4854b03de 0x26c26d800d0846 0x1a74310862d012a))) (q (q (w 0x104025804f008e 0xacc11d89d7000e 0x1a8c1d484f1041e 0x13d4075881e8137) (w 0x1cb4497877f1282 0xdc2a582310e4e 0x80423f80e585de 0x1a745e080ed83de)) (q (w 0x136c00684230d12 0x14bc415859f09a6 0xa841d4803b00fe 0xc01c86a30612) (w 0x46600384f10002 0x69a0c1ca3d12ed 0x13c42b0818301a6 0x25041b08aec830b)))) (q (q (q (w 0x3940c2419f865a 0x15ec0f7820108fe 0x188431684230126 0xaec2f182e906b2) (w 0x46430686150952 0x20ac2cf8037000e 0xea401d807f0a5e 0xe435183090542)) (q (w 0x24e27880010006 0x39604485a10e45 0x185415c82e9014d 0x20aa053c4d3098e) (w 0xc072852f01da 0x1ce40cf40ed8002 0x11fc17784f30f02 0x108c0b2812b0642))) (q (q (w 0x18c42bd85cb0812 0x1a74310862d01da 0x203405380e50d12 0xc2404d80930892) (w 0x13fc35183a90542 0x14bc415859f006e 0xec278803900fe 0x20d2049c0010006)) (q (w 0x216204dc82f0b42 0xdc3db86a911c6 0x47c46640a781d6 0xdc000809b014e) (w 0x1c7c23f40a785de 0x14bc415854b014e 0x1fc2fe80e50076 0x9e41a883090542))))) (q (q (q (q (w 0x13c401c80930bfe 0x26a053c0010006 0x11fc2a5818301d6 0x14bc41581ef0402) (w 0x24c2fe80e50076 0xc278803900fe 0x1c5cd40e58002 0x15dc21180250c12)) (q (w 0x188431680e51782 0xec2cf80a715ce 0x13c401c807f1056 0x24c2ff80030002) (w 0x11fc07581828127 0x26c2bc81ef0402 0x24c2f18559094a 0xec03f882b0a5e))) (q (q (w 0x42cf84f10072 0x169c445403b8006 0x10542e6407f91f6 0x160417c84270762) (w 0x23fc2d1887e8127 0x1014287879a8137 0x52430340a78806 0x230a005c6650016)) (q (w 0x39646588c10076 0x15ea076c3771291 0x2a6a08cc5ad0836 0x59632485e1155e) (w 0x60e26a84dd0e45 0x23e20c2c65d1845 0x20f20cfc03b1472 0xec48741a7855e)))) (q (q (q (w 0x149428e81ab920a 0x79e26d806483c7 0x1cb20f4c8631115 0x12842b542319702) (w 0x9364ab8aa28483 0x22e2129c5330221 0x7a440e8123137a 0x222c2df890f0c86)) (q (w 0xa0614f888a84d3 0x1664126845502c5 0x1e2c36f881d0a72 0xe1c47d89051546) (w 0x7a414085b1122e 0x190c445891d120a 0x222c3658269121e 0x195c28d88ce83d3))) (q (q (w 0x7a6321888b03d2 0x10da126c05f0ff5 0x28dc47d426980c6 0x9dc572890e8503) (w 0xa040f48a7b103a 0x7a4544891683d3 0x7a451f88b883d3 0xa0629684c483d3)) (q (w 0x8944348b630355 0x18dc34e41ab83c6 0xec49041e38c62 0x3cc3cb428783d2) (w 0x2b6c4b2429b8202 0x23440f588e4853f 0x85c37941eb85ce 0x1a2435042a58246)))))))) (q (q (q (q (q (q (q (w 0xab636686d88553 0xa1c48281ab16e9 0x2e20d5c1e91242 0x18f453b41e9895a) (w 0x2ef43cb42b98e1e 0x1e629484e700f2 0x5e45de8453010d 0x19c3cb41ab8356)) (q (w 0x24c487406780e6 0xb5626f807e857b 0x151c290843500c9 0x193420c84fb05aa) (w 0x1fc2cf8287120a 0xaf444585a3122e 0x222c03f85a3122e 0x50409b879680ff))) (q (q (w 0x5040d5890e8283 0x5cc0bc80790572 0x1e62928651020a 0x1ac2071c5a901c5) (w 0x6ae17d810101e6 0x89215ec623170d 0xa1c487817916c6 0x243c28e8079120a)) (q (w 0xb5603c8905050e 0x3cc0a082251539 0xa1c48782d50202 0x243a0a0c079120a) (w 0x1e44828287153a 0xb5617d89aa844b 0x147409b84eb1285 0x29f426781e6826f)))) (q (q (q (w 0xcc410b89170ad6 0x147444588cd075e 0x1ce40638287121e 0x216445c86690f8a) (w 0x1fc089813d0286 0x2414143890f0282 0x130434e407f80f2 0x147403f89430c6a)) (q (w 0x2414143890f0cba 0x314043413d80f2 0x5040b8854500ce 0x250c31c852b026e) (w 0x302c09e80650956 0x243c28e865d00fe 0x19e03c8905050e 0x19c14d80430449))) (q (q (w 0x243c28e807f0a16 0x10e03c8905050e 0x243c021851f1241 0x10e03c8905050e) (w 0x1bf2033c6a91141 0x1efc57a40798cce 0x21e34084f480ff 0xb5a062c4090901)) (q (w 0x188c34e413785c6 0x5063138252827b 0xac20b8c6810e31 0x169c5a341e78c9a) (w 0x94e2af86a6844b 0xa2214dc5a90921 0xa2603c88a10d52 0x94a16bc0270531))))) (q (q (q (q (w 0x161c2c585f1041e 0x1ec4e642538cbe 0xbe60898c7880f7 0xc3444b8bf30e25) (w 0x223c1e3870d10e6 0x14942f442898512 0x226428e85e88617 0x228418588970076)) (q (w 0x10945cb430b80f2 0x19e03c8066862f 0x228c281865d0371 0x8ea033c88f00ce) (w 0x96413081b98082 0xd2e16e85bb03fa 0xd5e14484131119 0xd6603384770c1d))) (q (q (w 0x6fa1b0c5150bd1 0x25434a80970332 0x1ef421286ed0fa2 0x19a42088a710f8a) (w 0x19e41d485dd039e 0x1a8c30988430b3e 0x209425c86150d3a 0x1c4c2aa85fd07a2)) (q (w 0x1e4450806705ee 0x2264144888d0246 0x2561b085031146 0x1ce405685f910e5) (w 0x167c33487c506ae 0x1a8c15082e113a6 0x226c17b87130bfa 0xd8444c80950cb6)))) (q (q (q (w 0x223403c88a100ce 0x16ec1ac40958512 0x228401d889905ee 0x225c186887300f2) (w 0x2012033c09500ce 0x2ce2033c0670616 0x12203cc05f03aa 0x29f459740498986)) (q (w 0x4ac30940958aa2 0x2cbc2fe84d30d46 0x178454d85490aae 0x31c03340978d06) (w 0x6660758c06815b 0xf440c58559165d 0x1c540f286b28317 0xecc1da81250252))) (q (q (w 0x44c419818b10a2 0x32a4197819906ea 0x85c3e287390d82 0xbbc46b89090c0a) (w 0x241a094c0c700ce 0x38a094c129168a 0x38e32d85f70ae2 0xf2c071866b120d)) (q (w 0xc9411e81290752 0xa82063c0c700ce 0x7ac4d383cb0696 0x31e19280c71102) (w 0x2e7426b81d510a1 0x17cc3f9868b00ba 0x20fc409412985d6 0x18143de8961006a)))))) (q (q (q (q (q (w 0xa6c0338881120e 0x27441e3870d0cbe 0x1622063c0c7115e 0x7c40f980cd071e) (w 0x242441683150c3a 0x1c72066c5a311ae 0x273c066418b8aaa 0x1b043d0818b0252)) (q (w 0x168c40987c50f76 0x19c48380350c0a 0x22044e8865f0536 0x20cc3558850819b) (w 0x22bc17782e516b2 0x283c24d41299026 0x2520c5c2bf05d6 0x31c47e85250a8e))) (q (q (w 0x25c48786a91186 0x6fe1bd8066812b 0x1b040c5812907e6 0x1f1410b87390e22) (w 0x22040668605115e 0x241c40980c711fa 0x151c59740cd968a 0x17f406682e7095e)) (q (w 0x1a8c06388fd0bfe 0x280c5f18604818f 0x22bc44080e3120e 0x168403c87f2819b) (w 0x241c30b88f109c6 0x3340f585bb189e 0x21442f985e50236 0xf341e082a1115e)))) (q (q (q (w 0x31c1d483cb078e 0x1aa446180951026 0x19a204ac097121e 0x16cc00a40c78baa) (w 0x137c0ac40cd89be 0x5661c680668253 0x62e2b885a9019d 0x19a0f2c6270191)) (q (w 0x5b415c402b8056 0xa1c48241eb8ca2 0x188c38041f1921e 0x67c47842898c52) (w 0x23bc3298a690a36 0x1ea0cfcbd3146e 0x1b2203dc2e70b8e 0x19945a88339053e))) (q (q (w 0x10e45c7429b80d6 0x12c42b0429f8b66 0x1a8c31b807e8573 0xbde33283c714aa) (w 0x137c28c829f00f6 0xa7e02e835a80f7 0x120c24584330571 0x19c4f08c648573)) (q (w 0xc3601d8a5c8617 0x112a1a5c2e1043d 0x120c26f846b019a 0xe7c20b80070046) (w 0x204a003c07b0b72 0x1fc203dc8110006 0xc3443f884f07d6 0x2fcc004430d8076))))) (q (q (q (q (w 0x32621abc3c7070a 0x1c1ab435981ce 0x20cc01d8830800f 0x2cbc01d8c5686af) (w 0xf1c1c28bf306c3 0x55c262808286cb 0x20c01a8c688107 0x1004201812908d2)) (q (w 0x2fcc006800f019a 0x137c32f83c7070a 0x274403340358a42 0x10401f83388107) (w 0x1c01a83648253 0xb3c2018466806b 0x119a167c1510292 0x19fc006800f0802))) (q (q (w 0x14642de82cf1816 0xd426f85b90cca 0xb3c14d4035800e 0xb1c2e381150696) (w 0xbda08ac51909be 0xa6c170821f0b66 0xe7a10fc2c70c32 0xa6e2dc834b041a)) (q (w 0x121208ac115043d 0x45608a81510292 0x87e483803b11fd 0x1fca167c551019a) (w 0xc34428888107d6 0x2ee17580ba85ef 0x19a404d80030129 0x160417b86dd0f86)))) (q (q (q (w 0x1ec05d89ad0007 0x52c0258045007e 0xfe08984df027e 0xe00182eb09b1) (w 0x1ec00182e70735 0xfc2428135028a 0x154408984df059e 0x171c1a5802c8007)) (q (w 0xb4564829a805b 0x1c01a81150006 0xe145f987228007 0xc2a883c7000f) (w 0xf1c2ac8006805b 0x3bc3de40078006 0xf1c5a288f30c0a 0xd6041887d11de))) (q (q (w 0x18dc01c82f9131d 0x73c1e38a55030e 0xccc01a80af109a 0x23c44078007105e) (w 0xc01688ef0076 0x29c275850c800f 0x50c28e85951506 0xec4788665000e)) (q (w 0xc94001802d11de 0x1e021881c8007 0xfbc4c185f517a9 0xabc04a402d9526) (w 0xfe276800e806b 0x2bf2022ca7b1021 0x22025c0e103ba 0x2c2203dc54b0ab2))))))) (q (q (q (q (q (q (w 0xff204dc831020e 0x10ac0e040a781ce 0xdcc47185630aca 0xbbc19284570626) (w 0x2ee30186a2815f 0x2bc399840b08c5 0x240441440af83da 0x2841ed81c8822b)) (q (w 0x7260918b928383 0xff214dc11b1775 0x75c49842cf81c2 0xfe182803e85ef) (w 0x60217cc35f07ed 0x1bc28280c3036a 0x354372845103e6 0xc9422b87150e32))) (q (q (w 0xcbc1088c95125a 0x1be1778123125e 0x30e06f86f901d9 0xddc06ac1cf04c9) (w 0xc1c1858831109e 0x3b41ba806e8303 0x12640a0406f85de 0x1432088c6230222)) (q (w 0x8620a0c4eb028e 0xa3c63f414783ba 0x8461c58066836b 0x20aa10cc0e10bb1) (w 0x13f2147c59f0922 0x1e2182c6230c6a 0xf44124430b823a 0x1454440830b1082)))) (q (q (q (w 0x200c3f18a391112 0x2d12185c4f10cee 0xa3c1a480e30566 0x16a400a40e39056) (w 0x38c43e830b09c6 0x92200aca391112 0x29c443a83c717e6 0x19a400a88830852)) (q (w 0x19dc440880301c6 0x21f451c88890a2a 0x134c124401589e2 0x46c03c40e38ad6) (w 0x5600a80e280f3 0x188c31982f10061 0x29545f983f318ce 0x183c1708385078e))) (q (q (w 0x5443f803b1102 0x5c2071ca391112 0x220a0b8c21b043a 0x13d40b8820f0692) (w 0xea4582833105ea 0x1ef439c896107ea 0x21d408d86690f8a 0x9ec442887901c6)) (q (w 0x2204307803905c2 0x28e4444887f0076 0x2b3c42040e3802a 0x21fc01d888101c6) (w 0x38e51c8889002a 0x136c01884cf0a7d 0x200c28e860114fa 0xec440865d01c6))))) (q (q (q (q (w 0x28e4444801510fe 0xc6290856a802b 0x21fc01d8bdd1101 0x222400a84df0062) (w 0x155c37740159472 0x5443b40318a82 0xc444040158d52 0x222400a888b055e)) (q (w 0x2d4c34f40159472 0x3f403340318bfe 0x3f6245844681c7 0x43a0b8c2ff00cd) (w 0x43e2aa807b0ba6 0x180210dc623155d 0xe54033421d897a 0x81610280668493))) (q (q (w 0x19a0fcc1f900cd 0xc7c033428f8636 0xbfe1a0806685e3 0x19a185c92300cd) (w 0xdf4033430d863a 0xc6e1c480668627 0x19a082c10500cd 0xc64033431d8642)) (q (w 0xc7e49280668633 0x19a086c3070219 0x41c03343218c9e 0x3de07b8066820f) (w 0x19a079c0f300cd 0x40403340f981f2 0xcbe32380668203 0x19a199c64b00cd)))) (q (q (q (w 0x7fc03343418ca2 0xbee17d806683ff 0x19a1b2c3070749 0xe0c03342fd85fa) (w 0x806100806686e7 0x19a103c20700cd 0xc1c106420b8416 0xdd618383a0841b)) (q (w 0x19a1bdc9e900cd 0xc8c033437d95e6 0xe0e4dd80668647 0x19a1c4caeb00cd) (w 0x954033438b88f2 0xe3655c806684ab 0x2b6a1cacaa500cd 0x12dc033439b860e))) (q (q (w 0xe962ce80668743 0x19a084c10900cd 0x1b5403343ad95a6 0xed65e780668763) (w 0x19a1dcc56f00cd 0x311403343c1964e 0xf6e59a80668797 0x19a1e4c3c900cd)) (q (w 0x1c1403343dd87ba 0xce019806687c3 0x19a058c0b100cd 0x4c403343ed87da) (w 0xe661cc80668263 0x19a1f7c57f00cd 0x2a403343fd8996 0xd1e1a380668153)))))) (q (q (q (q (q (w 0x19a045c08b00cd 0x3c4033410b8216 0x10464c0806681e3 0x19a209c3070b81) (w 0x1a9403340b38166 0x106632c8066882f 0x19a215c3070b31 0x33c03340c98192)) (q (w 0x10c65e48066819f 0x19a16ac2d500cd 0xaf403340438086 0x6ae0d58066857b) (w 0x19a003c00700cd 0x7ac03341e583ca 0x26e04d806683d7 0x43a033c18b00cd))) (q (q (w 0x254486410f860e 0x240c54488fe8317 0x10ce28e80fc860f 0xd6a08cc5710231) (w 0x127c2bc435b80be 0xc7221ac5e30c2e 0x6fa1b9c2fd06e6 0x6b4465401f803e)) (q (w 0x10e65a588f8886f 0x151c0078687128d 0x100c0b444478aa2 0x111c28b800d0012) (w 0x5a627285470aa2 0xe7c5e08c0b0011 0x14643e4841b0046 0xcac30e8b1c8047)))) (q (q (q (w 0x1eec39c839f8f42 0x40418c44478f8a 0x1974344869c8633 0xa1e01b82868893) (w 0x112e2a88547163d 0x79637f814303c9 0x262223c217088d 0x111c3d083a9071e)) (q (w 0xd5c41d40998f76 0xf1c1f8834c86af 0x114601d88b7088f 0x23a4275851d0a19) (w 0x165222ac1430cca 0x2a0a22ac4550a3a 0x115622a81430a3a 0x24320b0c99702c1))) (q (q (w 0x114622888b708aa 0x10542f185b90ae9 0x115653d890c882b 0x1192231ca391219) (w 0x25422a446787ba 0x11ae04a846288d3 0x16aa132c12304c9 0x81c2bc404d809a)) (q (w 0x14845ed44758bca 0x3e607c82f088ef 0x83c10b83491229 0xb4c05081e888f3) (w 0x1bc200fc1bf003e 0x81c18e41e98426 0xb4e073854e8427 0x172223fc207030d))))) (q (q (q (q (w 0xffa241c67f0bfa 0x26344bb43ff81c2 0xa401a448b8cd2 0xd613b88ee8053) (w 0x178419e838107ed 0x2a24044433d89a6 0xdc05b40898f8e 0x8ca01bc33d08c6)) (q (w 0xcf42e140b78aa6 0xde01b8ae50703 0x592231c54918ad 0xd7c0f784f90812) (w 0x1b0449480e713de 0x19a43de89610f8a 0x31a20b2c0370ea2 0x118c19e81650a92))) (q (q (w 0xdc014833d0aae 0x5642e240298aa6 0xecc4a040298052 0x197c1cc833a806f) (w 0x4c400a415985f6 0x5961e382848263 0xa16456803b115d 0x582100c2010029)) (q (w 0x98400a416181ce 0x3cc0b882f0867b 0x118e1ed87f88767 0xc321aec2fd06b9) (w 0x52186c6230c6e 0x85c19a448d8ce6 0x124623b8902866b 0x13d403089eb0f01)))) (q (q (q (w 0x1b603680148933 0x5224ec21713b9 0x97400a449f8b7e 0x12a64d3801484bb) (w 0x17dc38585f513b5 0x952257c5a90fce 0xb8414c44b18286 0xfce15083f28533)) (q (w 0xc8a10ec51d0439 0x12d617d833b0446 0x1fa25bc6a91035 0x25c4351859f070e) (w 0xbec01d881b065e 0xe1e1ec88170cbe 0x204425b83410d2d 0x1c0a78813070e))) (q (q (w 0x197c1ec830b10de 0x12de32f89c8870f 0x12dc1eb8239067d 0x2bea25bc65f05f6) (w 0x23c40d837d0516 0xbec3bc81650492 0xb8c05a41658cbe 0x24400640b5811e)) (q (w 0xd740c68bf309c6 0xc8c05a89d704f2 0xd0c0208047045e 0x197c17d84b702ca) (w 0xec43bc40918ffa 0x204401d881b075a 0x1ff40a888130aaa 0x56c0ec87db0122))))))))) (q (q (q (q (q (q (q (q (w 0x5961c387ff03a6 0x92404786d30329 0xbec348418d84e2 0x2440b280b1031a) (w 0x1f6c0e987fd02b6 0x2461c387ff03b2 0x9e43cf80cb06b9 0x88c0c6831f061a)) (q (w 0xe640ac830b096a 0x2c63fe865f0162 0x1de416d81f90d35 0x2c411480690676) (w 0x74c0ec87db0122 0x197c17d83870ffe 0x2460a18a9c80d3 0x2c641880711066))) (q (q (w 0x213c038809110a1 0xfbc2cf80b103a6 0xb6c0fc82610782 0x1c603e82fb04de) (w 0x74c048c3dd1095 0x1c412a81350166 0xd5a058c0690712 0x22e04581ff0706)) (q (w 0x122417484a3190d 0xf24045407d80fa 0x4d4058807d0202 0x1de425882550676) (w 0xe2432f82fb00e2 0xd5a038c0690166 0xd140a18337096a 0x1dc18c816f0706)))) (q (q (q (w 0xbec08081ff0792 0x764425407d8cbe 0xd041ab408b8f66 0xc2c0648399065e) (w 0x3cc0b9851d0cbe 0xe2403e808b026a 0x74c3ef407d8166 0xe24038807d03be)) (q (w 0xec42b407180d2 0x14942988851109e 0x8e4027874518de 0xe2432f838d07c2) (w 0x4fc09a809080fb 0xe240e9807d80fa 0x1f2045c07100d2 0x118c474407d8712))) (q (q (w 0x442aa871a8123 0x1fc2058c135027e 0x5e405883db03d6 0xf6c3cc40b381fe) (w 0x244059803b0fe6 0x4d409f81430822 0x2ce23380688123 0x2a401d83dd0161)) (q (w 0x2440b585310166 0x1c4045807d03b2 0x14c41ab407d80d2 0x5bc071810518de) (w 0x8e4020804f0e8a 0x22c03e838d07c2 0x1a632f806900e2 0x197c40f83d90615))))) (q (q (q (q (w 0x1c603481dd03ae 0x8e41eb82b70d45 0x1f617d865f067e 0x3426a809f1441) (w 0x1de4047854b0ab2 0x2d44eb86a08117 0x1f40458343045e 0x197c17d85db0aba)) (q (w 0x212a03ec07100d2 0xe6411482ff01ee 0xc2c4af833f04aa 0x197c17d807100fa) (w 0xdea038c06903ae 0xfb40fc86a10c46 0xbec25a833b0446 0x1a8a03ec3d90cbe))) (q (q (w 0xf6432f82fb00fe 0x34c53a407d80fa 0x31ec348884d031a 0x213c01d8857065e) (w 0x214408982fb0aaa 0x2fcc03d407f90a6 0x212c083818d0ef2 0x157403f814902a2)) (q (w 0x1a40eb807100fa 0x14f40c9840c80f7 0xe0c1ab85510a8e 0x70203ec271040a) (w 0x20ba03fc27514de 0x26c1ab828114ea 0x55403e80d30212 0x20cc1ec883500fe)))) (q (q (q (w 0x53c0a581450022 0x44c03d8147103e 0x1a40eb81dd00e2 0xec3f840698056) (w 0x60a038c7f30ff2 0x75c40d407b89c2 0x77440d407d90ae 0x2fb460d407f9076)) (q (w 0x24616f80148117 0xa8a04dc5bb1879 0xa43cd409f8c92 0x2c63cb8029858e) (w 0x1c8a059c09b0825 0x154c3cb40b5813e 0x3fe2e380148197 0x123c20084070169))) (q (q (w 0x2d624484850f2e 0x101c2d3809b0029 0x156c008409b8802 0x1e7c0738c7903ba) (w 0x2e5c1d181130a3a 0x173c20284030cba 0x1e442448485091e 0x1e5405a809b0196)) (q (w 0x1f1a014c7970052 0x100420380290166 0x12242428797091e 0x26e32e80fc8053) (w 0x10ca005c4eb0015 0x197430f40b38cba 0x3f63748286816b 0x7a080c65d0221)))))) (q (q (q (q (q (w 0x16e4011401f8422 0x41651289788047 0x52083c0e71415 0xb7400a410985b2) (w 0x50e0fd80148223 0x520a2c1f90029 0xb9c00a4147859a 0x52e2dd80148293)) (q (w 0x520a7c5af0029 0xb4400a415585d2 0x1de03b801482b3 0x520adc2510029) (w 0x89c00a41658446 0x5ce116801482d7 0x520bcc22b0029 0x80c00a418383fa))) (q (q (w 0x64e1278014831b 0x520cac2290029 0x95c00a41c184b2 0x77e12f801483bb) (w 0x8da00ac25b0029 0x8f411a41eb847a 0x7ee11e823883f3 0x2dda0fec23d0419)) (q (w 0xcc4195812505ea 0xe844254125875e 0x91c02d8057024a 0xfe43b78217048a) (w 0x1214244848f0b9e 0x15f40f7809f0eea 0x19a43e287110e72 0x1e740a580b10f2a)))) (q (q (q (w 0x16dc47480cb04d6 0x10042f085750b3e 0xa43cb8333080e 0x15c20c879a80af) (w 0x1e5c2028029080e 0x1a404187948053 0x1e7c031868d1672 0x1f1436f811308ca)) (q (w 0x1dd447487910cd2 0x13fc2028403172e 0x167c2dc814b0b6e 0x100c0a98b9680af) (w 0x17ec02b851d080a 0x23a4354802880af 0x1aac00840838b6e 0x1e6c3c880290332))) (q (q (w 0x15c0418795015a 0x167c33487c50d82 0x100c37a85b711d2 0x43202bc057080a) (w 0x17ea041c473021e 0x31a02bc0570a2a 0x1e44613892904da 0x149c2bd864d0642)) (q (w 0xbcc24d81ef04fa 0x1004203876f042e 0x1b04388873900c6 0x19a43dd87a10f8a) (w 0x1bd43cd409f8052 0x1014201879f013e 0x100c320884b00ae 0x1464133409f9096))))) (q (q (q (q (w 0x1e7404f87750163 0x15c20184010c7e 0xc84100857a813f 0x17941538288818f) (w 0x443ca857b0af2 0xd7c1bb836d03de 0xbbc073882d0916 0x1e7c041879b0f22)) (q (w 0x27c06386410dea 0x100c0148401080e 0x212c02b8489080a 0x27e3f3879c8107) (w 0x100405887750b42 0x20e04180570806 0x15c0418c2911d1 0x142428e81528107))) (q (q (w 0x2c632e8187172e 0xa461286a911d1 0x1e52065c0570642 0x7f2065c0cb015a) (w 0x1ad42bd810f8526 0x100c05841258c86 0x1e420a9c1a9080a 0x123c2f2819d06b2)) (q (w 0x49447486050912 0x20c0a984070802 0x17ea065c0570196 0x32e065879f0a3a) (w 0x43e2bd810f0ae9 0x27e20180cb013d 0x100405881830181 0x6a402b84050806)))) (q (q (q (w 0x23a202bc09f0106 0x2b41b3408395ca 0x52c326857a8163 0xfd41a883648183) (w 0x1e540a4855507ee 0x100406081830d52 0x306014868f080e 0x1dd204fc799013e)) (q (w 0x7d2065c5a708ee 0xc54188834f03e6 0x4427e837701a6 0x1b043d085550a4a) (w 0x1f143dd84050852 0x43c2d486690f3a 0xfe423b864d0eea 0xa420384010ede))) (q (q (w 0x27e04f80c10196 0x2c2060c2b303f1 0x31a04fc029013e 0x15c3cc40b18296) (w 0x27c063c7910076 0x27c29888e8813f 0x27c33a88e88197 0x27c47485b70196)) (q (w 0x32e2db8124813f 0xce2087c4070485 0x53c087412582f2 0x19b413b849e821f) (w 0x1db43ce862f0f36 0x2a24322872b033e 0x54e04f879f0802 0x16842b5807b0f65))))))) (q (q (q (q (q (q (w 0xbbc132882d03b6 0x2fec1a6879d0f36 0x37c1bb854711d2 0x434008830502a6) (w 0x1e7c20080290aaa 0x1ee02b8799013e 0x1914395862f17e1 0xa408686a911d2)) (q (w 0x1ec3ca809f0802 0x12bc3ce407b8aaa 0x15c3ba86690b42 0x1a542ee821a821b) (w 0x1e6c30d81ef069a 0x1f4417280ed0dc6 0x4343e287bd0d82 0x441bb86a90f2a))) (q (q (w 0x148429188e90aaa 0x27c3cf840100f6 0x196c08740118052 0x1e6c17c862a80f7) (w 0x5240cf8429147e 0x443c880570f32 0x2a243ce809f0f3e 0x1ecc1408774821b)) (q (w 0x99431581e10852 0x1e64544879d01ce 0x443c8836d00ae 0x1894014809f0f3e) (w 0x31a086c10d0f2a 0x32c08640118022 0x101c200801111d2 0x1e7c13b86248023)))) (q (q (q (w 0x1e7451b8775013e 0x101c20080b11512 0x1e62058c8e90022 0x2b2041c0b10106) (w 0xa435487950022 0x55456240298106 0x4440c180148107 0x31e124831c8163)) (q (w 0x32e28984610a19 0x4362bc85770c5a 0x53408686210195 0x2442065c5790836) (w 0x9e2086c9191512 0x2a02087c11102b2 0x303c014414d86da 0x54e03b806d02b6))) (q (q (w 0x5663fc81550c2d 0x56e0a4814b0c2d 0x676214811d17a1 0x56e26d85e302b5) (w 0xf605e803d0171 0xa205ec0771935 0x4fe5598177027e 0x20720bbc1350ca9)) (q (w 0x1b401441a9855e 0x24bc131413f827e 0x5cc2cd41f38e4e 0x1aec12e4173887a) (w 0x127c33741f5867a 0x3f60e980fc83f3 0xce419f830f03bd 0xce40b2827883a7))))) (q (q (q (q (w 0x77e24387790602 0xf2a0fec1110679 0x63412e41ff8402 0xb0400b88188407) (w 0x74c12e4205858a 0x70e32e81c283a7 0xf1c17d84170059 0xe2c2508030805b)) (q (w 0xccc34185e71916 0x8362ff84488063 0x5ca108cc990c09 0x18520b9c0ff0bee) (w 0xef2111c5fd097a 0x26ca0b5c14f02d6 0x1e843e28739042e 0x3c02b42278f76))) (q (q (w 0x155c2a48009001a 0xabc04a80578a82 0x6ae0d581e48453 0x52c2f281110c2d) (w 0x17c0f0854c83cb 0x138c03287fb09d2 0x17e26984c909b6 0x20f2063c47f018d)) (q (w 0x29f403240ef81de 0x1ef407785590457 0x147402180b30cd2 0x10e11486a908de) (w 0x1aa4114842b1911 0x1fec0aa801481df 0xa6c03c820f00a6 0x2d445c88591426)))) (q (q (q (w 0x52c10081e5030e 0x81203cc6a90452 0x26424d842d010e 0x1f143888739042e) (w 0x18c33487bd12c2 0xc74191883c810f 0x9bc26b80d301c2 0x61c03482fb08fe)) (q (w 0x1e403180871172 0x1aa448e88eb0642 0x1f1436f87390452 0x19a4077805f0cd2) (w 0x23ec2378043103a 0x19743548717122e 0x36c08a40438452 0x17e45f88c50b42))) (q (q (w 0x1e60a582010af1 0x21e32e818517fd 0x15f423f82271149 0x1a842f883a900f2) (w 0x21c31a86391276 0x17c25284ab0cd2 0x2cc0808a7d163e 0x1684460865d0a3a)) (q (w 0x17e02188bf118a 0xc7203cc5a101b1 0xaec58282ed144a 0x2b9c45288470752) (w 0x8040f28187016a 0x366190865d0296 0x229417981ef0579 0x31c0c340db9012)))))) (q (q (q (q (q (w 0x1a74069863701b6 0x197448085fd0422 0x31e40480790642 0x3640638a431051) (w 0x1f14388873900f2 0x168433487bd12c2 0x24042b040799012 0x15a426984db0136)) (q (w 0x22fc462805f00f2 0x2f7411480431182 0x7c435480e48087 0x10e11486670086) (w 0x14540b48a7d010d 0x8aa02fc04309ca 0x1aa429285470aa2 0x4f203cc0430452))) (q (q (w 0x14942b5409b8c42 0x10c22584d30086 0x93422d407980f2 0x69a063c4c909c6) (w 0x12042aa849701ba 0x31c0f28063044a 0x1b7c3b288b9030e 0x19a43e287c308be)) (q (w 0x254214804309e2 0x8a4354891700be 0x36622f8668818f 0x23ec23780c70351) (w 0x25403c82290d52 0x36445240c780be 0x14ec1a340d98b42 0xf9414686330c6e)))) (q (q (q (w 0xf6435b869d108e 0x134c5f985fd1052 0x10c2f2844b0aaa 0x61c138865f0b42) (w 0x22fc462880901b2 0x31c02f809500f2 0x192021c04308ee 0x17e2d48427101a)) (q (w 0x111425d82b3089d 0x103c3f3834900be 0x1a8c5fd84cf0b52 0x1aa402182290bee) (w 0x274c00d869c80bf 0x17c26f85b3190a 0x17e021865b0bee 0x2c7c032c5a91019))) (q (q (w 0x10c02f85f7099e 0x2cfc4e9801a80bf 0x1e62d4801b8bee 0x10c5fd805f09a6) (w 0x8601080848087 0xcd404c8113062d 0x22e4045885880bf 0x107c10d4085903a)) (q (w 0x10a045c5ef0412 0x17b428540c787ea 0x147430087030166 0xf3449f80850226) (w 0x1f1439c80c70752 0x7c423788b90cd2 0x21602181490452 0x24007800d0021))))) (q (q (q (q (w 0x3662548042818f 0x36e10e80b3018d 0x152c06384d303c9 0x1f1436081990ffa) (w 0x21440888070cd2 0x36c06c82a10072 0x1b343de40858086 0x60c2f286690af2)) (q (w 0x376456829d0296 0x2584582883f109d 0x19a43e287bd0e72 0x36c04280dd05de) (w 0xa8401c83cd0752 0x10c0ad804301b2 0xec650884e810b 0x36a06ec095050a))) (q (q (w 0x21406e40e18e06 0xea415083cd0072 0x22c201cc04301b2 0x216456829d0422) (w 0x2fcc3508689018d 0x46c42940d98cba 0xf34654832d102a 0x1f1439c80d90752)) (q (w 0x36c04282ef0cd2 0x36601c8a970086 0x1974350863500bd 0x20d202fc6a30be2) (w 0x36e48b881505ca 0x36c65483a900bd 0x1f1439c86c10ab2 0x36438180850cd2)))) (q (q (q (w 0x17e01c8a970452 0x19a447784290131 0x25410f82850076 0xe601c8a9700be) (w 0xe601c80ad0085 0x31a02fc4d30d79 0xe4042c5510a8e 0xde01b806e8133)) (q (w 0x212037cbf30131 0x1bc15082e100be 0x10c05680390086 0x3400480288073) (w 0x7342698009801e 0x133c0a78149167e 0x17ac309400d8bee 0x18dc147400f89b6))) (q (q (w 0x1be3098bfb0526 0x1ada042c3f1169d 0x17dc26780c709a6 0xe404282a105c2) (w 0xc6c03740998086 0x2404c84d310ba 0x21415082e1001e 0x10c01c84cf0bee)) (q (w 0x2fcc0ad8008801f 0x3c01cc385078e 0x1345cb406f8086 0x61c045801102a2) (w 0x295400586350c6e 0xf1c5f980090cbe 0x157c1a6400b870a 0x2f442c68113041e)))))))) (q (q (q (q (q (q (q (w 0x1e842f186130be2 0x87c61884290f76 0x1bc54b800b012a 0x2fcc00484db0006) (w 0x10c0078385078e 0x2c17081868017 0x2af2005c043001e 0xc4c0df85f30bfe)) (q (w 0x1544004402d805a 0xe141e38bf3009b 0x2426d802d0016 0x3c1e3838517e6) (w 0x17dc032400b8086 0xe145f980090016 0x2e021800f078e 0x14940bb80bd027d))) (q (q (w 0x29f42a3804c801f 0x17940f3402d8a2a 0x541078a18809b 0x30c3938053125e) (w 0x204200ac2ef05ca 0x2f7404a803b0a56 0x1be00584770016 0xfcc1a5854b06c1)) (q (w 0x17fc3f0804306fe 0x2c5ee84df0c2a 0x6042e88014810b 0xa14091808506ae) (w 0x241407f81490006 0x113402182290cce 0x2f7404a806f0076 0xb0c14240158016)))) (q (q (q (w 0x540668003043e 0x2f7404a806f08ee 0xe005844d0086 0xb84005c5b908b9) (w 0x10c00180ac802b 0x1b403b80108007 0x322021c3030023 0xb52037c13501e6)) (q (w 0x2d2042c19502a2 0x22045c14b08ea 0x14740598a7d0482 0x26626d81e4812b) (w 0x2fcc059c2a90011 0x242698bfc817b 0x30e0a58201086a 0x31e1d4838f0651))) (q (q (w 0x7f2064c5e51955 0x6ac63740d9828a 0x120c00440db8cba 0x37628c85590a96) (w 0x13e12e804f03e9 0x3be1fa81470841 0x6c0c484db0011 0x3ce2678bfb0c66)) (q (w 0x150401884490011 0x9e417e82f08063 0x804190816b0b96 0x4060a7857100ce) (w 0x2fdc13c803f00f5 0xc8427d811902d6 0x196c2b880670402 0x196c0808173029e))))) (q (q (q (q (w 0x2740878272807f 0x17dc32d8a23077e 0x7ea03dc4cf029e 0x924109409d856a) (w 0xbf44f341158642 0x36e28e80da8233 0x30204ec0470139 0x2f2060c349081e)) (q (w 0x17fc1c5413d8cba 0xc632e85c50062 0x152c2ac805f0011 0x194004413f85c6) (w 0x88a032c5f7099e 0x1a74345810f0296 0x5a427280870bfa 0x3ca043c65d0a2a))) (q (q (w 0x27a043c087029e 0x52c155409f8206 0x2bfc18a840903de 0x7e2079c99501ce) (w 0xb5c2bc41038c86 0x51608885e50306 0x215a0a3c0c11229 0x8c454041519632)) (q (w 0x32b20b9c37701be 0x28320c0c7f906c6 0x164c277418581ce 0x27461f41898dea) (w 0x12602486f50c7a 0x46c04eca0d0d19 0x69e40d80e7116e 0x20a0b9c11b02e5)))) (q (q (q (w 0x46c047816300a6 0x240a041c8570302 0x37c0768087147a 0xbbc46583811242) (w 0x20c280408f9036 0x39c32e81c3030a 0x23c41d802d1206 0x15ca041c8cb1036)) (q (w 0xa5c01e80b90156 0xfd41e2806b052a 0x4f201ec4e30966 0x20c45b83c702b6) (w 0x215a035cbdd1196 0xb448181a7159e 0x10d2041c06b1196 0x9e400481890522))) (q (q (w 0x150c4a580d10092 0x71c0e5839b06a6 0xbac1e2858f0102 0x44c0e787f910ae) (w 0x1b64346843906b6 0x232c1c081970d7e 0xb448180e70106 0x126035881b11f2)) (q (w 0x20a035c6ab1075 0x12441d88f90c32 0x256c36240499196 0x122041c11b0332) (w 0x2db448a404997ba 0x73c0b9808300a6 0x134c16981588107 0x240c07985c30db2)))))) (q (q (q (q (q (w 0x206c02485e10aa6 0x215a047c14b11f2 0x61c05a88b708da 0xdd40438903028a) (w 0xf7c40d814b011e 0x21e024883b06d6 0x55430a85fd036d 0x1b6416987f909c6)) (q (w 0x155448180e70d7e 0x23e440d80490296 0x283421c4087810e 0x17a055c903011f) (w 0xb405540b985c6 0x12441d807f01be 0x1fe2068c81b010e 0x197413f847b027e))) (q (q (w 0x39c055807d03c2 0x21c06885551206 0x532043c81b0092 0x2d445b885703e6) (w 0x137c49081e5030e 0x5a448180e700ae 0x34604380491036 0x1b1401481130045)) (q (w 0x215c49785110282 0x1240a680830e4e 0x5a448180e70a32 0x137c41d80d11036) (w 0x197402b82b91242 0x8e0438093122a 0x2c014841b0369 0x22dc0c3843b188e)))) (q (q (q (w 0x21c28c85b90046 0x8ea011c08701ba 0x1260e0833d00da 0x29f403280e10045) (w 0x8a041c0230a3a 0x240a011c0830a56 0x2b94011408388a2 0x7040dc833c8047)) (q (w 0xd8c0ed815e810f 0x16d448640d18ff2 0x352076c02301c3 0xe4421b40d581be) (w 0x8c486811d07be 0x3461c880d081e7 0x10fa09ec6191075 0x185a09fc8cb07a2))) (q (q (w 0x524368414189c6 0x1cb40538c951252 0x232c45b89d50e6e 0x8c486881b01ce) (w 0xf1404e84a8814f 0x4fc48180e7014e 0x27640d88f91196 0x29e1e289e50be5)) (q (w 0xd6a09fc55906d1 0x1fe40bd81db143e 0x206c06f8081038e 0x155441d8377087e) (w 0x44c47c83811242 0x27409188b7078a 0x232c011890d1036 0x1b040f4858a829b))))) (q (q (q (q (w 0x1afc3c0861d0f46 0x39c1bb8a43023e 0x4fc41d4159850e 0x12fc25485a502b2) (w 0x246447389150852 0xf14090811311f2 0x206c04e8123116e 0x14d448188cb121a)) (q (w 0x502090c023029a 0x17740ed87f905d6 0x206c07380190156 0x8c4868903050e) (w 0x20ec05386f68157 0x16a42b8847d0156 0xf140a68121024a 0x2740898123116e))) (q (q (w 0x232c40d8023121a 0x240c08f806a813b 0xbbc157892108ee 0x232c011890d116e) (w 0x19c421f406b813a 0xa7c3fc40a78a42 0x177436f8ab705d6 0x248452180190f02)) (q (w 0x1f1a00cc81b0702 0x1bdc2dc84d909a2 0x12a400c813c8157 0x1ac0538903078a) (w 0xda035c8cb013a 0xddc06a4037925e 0x2742aa883a813b 0x215c011890d023a)))) (q (q (q (w 0x206c1c0892100d6 0x306448140a79196 0x243447c8429014e 0x15aa06ac81b0046) (w 0x1fe427180a70a6a 0x1ac42b80d503aa 0x342053c0231036 0x186401e883b01be)) (q (w 0x47448a80a7116e 0x8c486806b10ae 0x52401ec8f91036 0x29e465800d1196) (w 0xfaa01ec03d1195 0xbac3fc819d0dae 0x4744658915007a 0x8c486806b10ae))) (q (q (w 0xf605388f91036 0xf44658023095d 0x5243f081b6807b 0x39c15288cb01fe) (w 0x27441d85551206 0x24340358857023a 0xe04490881b0046 0x232a035c03d1196)) (q (w 0x245403588b70072 0x232c00c84908073 0x2aa00cc039007a 0xf1c32f83850e12) (w 0x1ac45b80191076 0x33401e88cb122a 0x2f200cc8cb007a 0x61c32f83d90132))))))) (q (q (q (w 0x20ec06f8265116e 0x206c011807f121a 0xe600c80ed06da 0x2fec0a7817916f1) (w 0x3cc48a85f70cb6 0x99445b803910ae 0x243441d807f01be 0xdb440d802311f2)) (q (w 0x240a01cc01901da 0x48c0b0803d8aaa 0x8c48688b705de 0x64076836d1036) (w 0xf642ac80bc80d7 0xe403580998cbe 0x138c61c856a813b 0x2740f087f9014f))) (w 0xe400c881b0046 0x13b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,121),(2,8560226109437931724809),(3,138546787024920),(4,14631420108),(5,13490323629),(6,15503728680),(7,117110270533672),(8,689131016530862120),(10,13490462893),(11,14905446628856175190060),(12,1116976278525182005),(13,138004280434896),(15,7674714833305776300084),(16,7379382258550462029958),(17,14429388853),(19,116561655931021),(20,9798992004),(21,15503646772),(22,1761493),(24,16980303924),(25,104465618534452),(26,524947026748403106550892535833),(27,562197647966791730944219000640852363304985),(28,74960780216381605459435560),(29,8120885333),(30,136349978918996),(31,127007820513320),(33,6752314559432829083688),(34,136903425425432),(36,574473698178451860763951964200),(37,3136252773041359233032),(38,127007888613540),(39,70126183936238790938525736),(40,59847953106111429574983815),(43,2072791),(47,13892976813),(50,1892558),(51,15503564852),(52,100609676443681),(53,74960116138098551542947872),(54,84121834545192),(55,1098978924661202996),(56,1117010369560313872),(58,9150287705672744869909),(59,84121834528808),(60,16846217424),(61,15503450152),(62,9150296712871999447073),(63,9150287705672744706081),(64,932349587141869713),(65,9150539929794080866358),(66,968374534258720808),(67,70126183859674299409661992),(68,981897982155620454),(69,968381682694914088),(71,614078710204130754009455861780),(72,2039848),(73,15503909065),(74,126458267238553),(75,16980295766),(76,12282224797),(77,2007278),(78,74960780229892404341547048),(79,959350843269857414),(81,932332544107618440),(83,9150548940841895002257),(84,9150409303414319022132),(86,1581108),(87,2150150845246279905318837460312095),(88,1044930232446943272),(89,135253756313790),(90,14429814943),(91,139104865665144),(92,13892952209),(93,15503843518),(94,16510451902),(95,257522661627167865631792218134),(96,127006412292137),(97,119858579013672),(98,99139185689483229163495449),(99,124825428261896388948254775),(100,70125519875980031740379268),(101,5030621959529787548095291619270776),(103,127558516842548),(108,1044930230432989224),(109,118209782161460),(110,14430052509),(112,136353804157048),(113,86321931657268),(114,1117010369560707136),(118,136347764326453),(119,106115624050728),(120,12953313332),(121,5030334718447576128879471869763604),(123,86321663205428),(124,9002970472558433034292),(125,1139547059462455416),(126,255041945365640245854876196893),(128,9076838532340676722728),(129,16712122408),(130,12544902946952722710580),(131,382835107532316694),(132,106114751766568),(133,127557644099636),(134,8053940326),(135,12483698728),(136,11879686184),(138,801735851965055028),(139,1396149973036507155),(140,74357940935341591244529716),(143,562996686222671901),(148,104465886683271),(149,12819341489),(152,103366374359080),(153,9150301217023463555192),(155,12483698833),(157,255041944922882352690147565590),(159,74961001730436728079171704),(161,95118829854760),(162,8560244123286015156264),(163,9150445348152377393193),(164,12953460776),(165,1908776),(167,15638257704),(168,614066016483024808099702841364),(169,74357534913280897411260456),(170,11879456808),(178,100617059360808),(181,1108012517094187048),(184,12013690932),(187,972894629782560915),(188,127005875298344),(193,11611185192),(195,1499308),(197,16644751446),(198,11074052136),(199,12953452701),(201,91820295004200),(202,100616522227752),(207,2039880),(210,1135012671898615963),(214,10330568530181138620436),(215,3210116305032505925652),(216,10330505479785952755729),(219,136353267556472),(221,262470492369558262365773406226),(222,13490323631),(223,106115557081140),(224,1044931881714614312),(228,963857185367072791),(232,1711436585125765149),(233,74357498019799896817729576),(238,792724804889280552),(239,100616857894952),(241,1949875),(242,13960060968),(245,1035927981531652137),(246,11437373174605322559519),(250,70126183859667699789512744),(251,1315079681447600132),(255,100615246479400),(256,11073388584),(257,1044926382142955560),(259,11611185204),(261,11074052148),(262,14698602671),(266,12282224793),(268,382821912922996753),(269,138004548583588),(272,9150337241971252297848),(281,1139547059529613432),(287,824256599485046807),(293,2109551357672841624852033526038545),(297,886422498856947899816890613830),(298,100616857894964),(302,1044926384022028328),(306,26296350433634148407255060),(308,232759024215745508842280312857),(313,8781695134059420057773),(315,3800421132487614603289),(316,12483674284),(319,1433759),(321,18135842811238431282331656),(323,8322211925),(327,1098981675118133300),(332,8707732500884695056524),(336,12953575596),(342,154494604845076),(344,134156258173092),(352,14905446628855839596585),(357,1071984268623208631),(359,26297272851903727293145113),(379,160950945486616464427092983816),(381,12282388532),(382,12550823988),(383,95118292983860),(387,116556286443604),(388,12819202207),(397,106115557072948),(398,9002857882567748780084),(400,2007092),(403,13892944031),(414,1044931881580167208),(427,1117010369560412188),(433,9150485859658302169097),(434,9298010295745312423989),(439,711652309847171095),(441,9002853371271070253108),(444,2398315440155648008200),(445,1098981675453677620),(448,139104865493112),(456,1265568125979009046),(457,74959046177398833338679416),(458,124807187562548),(459,16980238519),(461,1135011021691519029),(462,84628017435291377369079833),(463,8377402720568368475406257415856166),(466,1107989422853562420),(467,26296424243129542303227924),(473,1098968479300739124),(474,97867072053300),(475,12953444519),(476,689132665597231156),(477,732948758678933967724783665156),(481,5679688767732671858479633814249497),(487,103064763508823717417771046),(488,13893116063),(489,102815008792726),(490,136353938645112),(494,100615582687284),(496,100616455241780),(499,106114684649631),(502,783720903834050612),(509,8560226109437932413064),(510,9113736524087724113972),(511,3210116310531607601177),(522,134155586871497),(529,954875284611965060),(531,15503909071),(536,117109934825524),(538,127557107581092),(540,693321382779867144933582512148),(543,136353737719928),(544,3210048754887929675801),(545,1035945575865450695),(547,1581239),(553,1769617),(554,117658012811350),(555,1491011),(564,14362550358),(565,1753174),(568,9150233644881338966041),(570,127556503576628),(571,1745097),(572,1116958681976872999),(573,135251608567967),(582,136905708208168),(584,136352931709012),(585,16711868599),(588,257517220538466738135227334673),(590,2109625638609076444636702149255176),(595,20871553044),(599,127007955943617),(615,1892571),(635,27986010197),(661,1646745),(700,129757942939812),(741,73753035303672658330419349),(744,106114684592287),(751,200118431744044),(773,136352193814648),(775,14429986988),(780,12953510045),(830,954875284611965063),(844,1117012568382734456),(860,1823994134176776196),(863,27985092628),(867,31133049917338539434254358),(878,3514649),(879,3547417),(883,3416349),(885,3547421),(901,127007955992776),(920,257522660298858166140035997704),(945,3481929),(995,1117012568181407864),(997,9150409303414520447096),(1015,900799093062967305),(1114,15503646879),(1134,7379517371482253041727),(1140,1116972980930379896),(1174,3383639),(1175,3383607),(1176,18740379517029239962648584),(1182,154487222747158),(1193,119307280253000),(1194,119305065267224),(1200,3416405),(1226,3416373),(1240,16712007863),(1257,130857454665901),(1281,93695551328666361425813529),(1285,382823562190438420),(1293,12101951365465422479368),(1307,2040009),(1308,249),(1311,2039991),(1313,186922681212953),(1328,3136090621464071536648),(1338,3800421139085892173844),(1340,2040024),(1341,2039961),(1348,2040039),(1361,1540287703248609302),(1370,841824919191954792463481225220),(1392,1540287703718486089),(1394,2040023),(1420,3136194208104395776020),(1425,106115489988767),(1460,106115624304785),(1467,2150098845719447346883892655210500),(1471,19647073881740212246355976),(1510,10330568530181138620424),(1512,227054990180374),(1513,2040021),(1518,1761481),(1527,9150292209824074612856),(1529,1695934),(1533,2048231),(1554,136905574121687),(1583,127558852591782),(1603,96766755192968),(1608,11474370266987869519910),(1615,16778715295),(1624,954875284611965077)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2612836 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x60c2bc84c91435 0x10a40a581e50bca 0x133c1398c5e8157 0x24540a781790bee) (w 0x22dc0c381110156 0x1b6c497876303da 0x206c47c8bcd0dae 0x2ae011890d0032)) (q (w 0x215c05580a706c5 0x206c0118039013a 0x2454062821a8073 0x22d464f87630bca) (w 0x7bc45b86db030e 0x37c1bc826502ce 0x8c486883b00fe 0x18c00c80ed06da))) (q (q (w 0x27640d88f90072 0x264053847100d5 0x6440d8023013a 0x2454026890280d7) (w 0xde409d84f503de 0x258408e806301be 0x265401b88b7030e 0xe41ce86d70db2)) (q (w 0x206c42b891911f2 0x8c486801900d6 0x26c2bb404d81da 0x17dc2b885a90bca) (w 0xa0c07981ef122a 0xdc45b818700c6 0xe7436b86d9132a 0x215c48c88f90072)))) (q (q (q (w 0xdb4035807d1036 0x3b4011890d0032 0xe634487c6806f 0x20ec01b80e70079) (w 0x124201bc81b009a 0x59c36c89611486 0xf640d80df006e 0x1360c384df03c9)) (q (w 0x1743fc82e30015 0x22dc0c3803d009a 0xdc011890d04ca 0x206c06f801906d6) (w 0xde00c883b00fe 0x26442b811d020d 0x3841b68265116e 0x240c40d80e70032))) (q (q (w 0x8c48680370aaa 0x22dc1f183a6807b 0xdb4486807d0132 0x39c00c802301c2) (w 0x206c01b85551206 0x12bc48a4019807a 0x10c0e940378d8e 0x198c0a78179067e)) (q (w 0x10e07a809e807b 0x9e202ec0730725 0x71c3e380a10322 0x3ea035c0810396) (w 0x4241504073872e 0x122040c18f01de 0xd94148800d0296 0xfd41a883810736))))) (q (q (q (q (w 0x232c00c814907ee 0x1a62006c8cb0102 0x14942b585510a8e 0x15e204dc0190093) (w 0x60c2f2823b0cfa 0x9e404ec14b0162 0x156413f807b07a6 0xdb448c80af10ae)) (q (w 0x3447c811f1076 0x240c14388b705de 0x27e011890d0136 0x4e411d814b0405) (w 0x9fc03d809f0266 0x246405788570032 0x8c486828706da 0x240c45b800d11f2))) (q (q (w 0x79413c407b8136 0x1ec0b683d30ad2 0x9fc177811f1076 0x246405788570032) (w 0x22dc006828706da 0x8c486809b1206 0x47c41d83d511f2 0x243404d8903050e)) (q (w 0x14ac45b82ef0046 0x3c041400d8032 0x3e00683250032 0x197c03dc14b03a5) (w 0x14940ba8043032a 0x1a82021c019001a 0x77419b8bf30072 0x197c0c381110286)))) (q (q (q (w 0x3402187cb0aa2 0x5dc00840398032 0x6400685250072 0x2fbc0ca807a8073) (w 0x215c07e883b02de 0xf448a865f042a 0x3c4658019001a 0x243447c80391206)) (q (w 0x4440c3400f8046 0x1f2c0a5818d067a 0x3e00c800d001e 0x64c01ec4350191) (w 0x77c0a9833f0222 0x1dc09a83030cbe 0x3401c800f0022 0x14ac00c400d8032))) (q (q (w 0x2940e2400d801a 0x10a424e400f8346 0xf341e8813e8023 0xbbc01b88f88073) (w 0x34011890d116e 0x4b401c8856806f 0x47c41d80370226 0x240c14388b705de)) (q (w 0xde011890d0136 0x2fba008c5a50021 0x1b1c0a3400f801e 0x243445b82ef001a) (w 0x1cc448a40398046 0xea445b800d0182 0x10c15f805e8087 0x167c007816f00a6)))))) (q (q (q (q (q (w 0x9fc1e9827913a6 0x17f45f983d50ad2 0xdb40578857036e 0x6401b88cb1232) (w 0xbbc47c811f1076 0x26c4818287116e 0xe2007c023121a 0x6dc5f9800f0226)) (q (w 0x240c143811f1076 0x243445b82ef0136 0x20a007c8f90046 0x3c19280190092) (w 0x215c107823e806f 0x3f424c8a7505da 0x26c48180eb023e 0x243416480b71242))) (q (q (w 0x232c41d800f0046 0x3448a85a5006e 0x1cc119403991f2 0x17e29284528087) (w 0x1e8c08983d904a5 0x1afc53a861d10ae 0x240c075811f01fa 0x169401c87f900be)) (q (w 0x6448689150852 0xdc46588f9001a 0x3c02189211076 0x1e45fd40378046) (w 0xdc032803709a6 0x179427b821a806f 0xfa4125874903de 0xdb400682c903b2)))) (q (q (q (w 0x186446580b71242 0x1554481809910ae 0x2fcc1d4802311f2 0x274c2cf865f0d3a) (w 0x134c00781870bfa 0x1fe2006c037036e 0x6dc0c3800d0172 0x64295800f006e)) (q (w 0x3e22a8812801b 0x17441f3826f010d 0x3651c800c8033 0x8e5f985fd0595) (w 0x66192801906dd 0x243a006c0030019 0x8c0604037812e 0x1c2c2d484d30176))) (q (q (w 0x134c00d8bfa8047 0x3408c401b80ca 0x10e23488128073 0x232a02fc0031035) (w 0xb2400840658006 0x24bc1cf401180c2 0x17c001804880e7 0x1e60b880f88093)) (q (w 0xb6001802d1219 0x70203cc00d00f1 0x524085833d0442 0xc8410080790296) (w 0x10fa03dc8cb001a 0x55427186150bfa 0x2f4436b81b10ff2 0xb409188f90852))))) (q (q (q (q (w 0xc0a5804908ee 0x25e00d89148107 0x1ec001814b0106 0x13fc011407b8006) (w 0x1240168277122a 0xc23b88f900f6 0x974095812880f7 0x52c041c1950382)) (q (w 0x1e421888e90137 0xbec19082010262 0x34001807b116e 0x47449e839c80f3) (w 0x107405e409f8852 0x215c64f83d90436 0x61c10385e5013e 0xb402480790cbe))) (q (q (w 0xac48a847711f2 0x34001807b116e 0xb422388ca805b 0x2f4c03d8003116e) (w 0x1b1c30e80be805b 0x1162024c429042e 0x1c1c02d8247003a 0x1dc0fa401d8ec2)) (q (w 0x18ec08a405b8052 0x32a03bc00d019e 0xc448640798c72 0xb448182871242) (w 0xc9c0594031801a 0xc8420a80cf0612 0xb4022407b801a 0x27e0018902808b)))) (q (q (q (w 0xa3a022c02d008a 0x3417f40a1801a 0x29e006831a814b 0x5c2055c00d0639) (w 0x3419040af801a 0x2ce00682fa8163 0x7da05bc00d05f9 0x3410340b9801a)) (q (w 0x2fe006820a8177 0x6fa060c00d06f5 0x3408240c5801a 0x32e00683948193) (w 0xed2066c00d0749 0x341ee40d1801a 0x37e00683ba81ab 0xca070c00d07c1))) (q (q (w 0x341f64033801a 0x3ae00683fc81cf 0x33a054c00d0151 0x3401540cf801a) (w 0x1e00680068057 0x3da033c00d00cd 0x341dc40ed801a 0x38e00680e281df)) (q (w 0x7a078c00d01e1 0x341b9401f801a 0x3d6006847481e7 0x2b207bc00d0401) (w 0x3403440ad801a 0x3e6006825480d3 0x30a07dc00d0765 0x3409840c3801a))))))) (q (q (q (q (q (q (w 0x3fe00681fe81fb 0x362037c00d00dd 0x3404540d9801a 0x21600680848117) (w 0x452080c00d0201 0x3406d4105801a 0x36006803e81b7 0xda01fcae500bd)) (q (w 0x114003828700ae 0xde26f83fa800f 0xd5401b80eb0d41 0x43c05b80a106a2) (w 0x16c036833d009e 0x160401680b101f6 0x17a01bc14b01ee 0xdc0a580b1184a))) (q (q (w 0x40c51b80ea809f 0x13c409803b1036 0xb407b814b006e 0x14ac04a4037808a) (w 0x29e41ea404f8b02 0x4142fe81e280af 0x215c13f80e7036e 0x254c2d28049025a)) (q (w 0x15e07180570a62 0x114c264801100e1 0xb453c88f90ad6 0x234184806a8023) (w 0xa405f802f095a 0x174051844300a2 0x14610b8072805f 0xb1416085df03a1)))) (q (q (q (w 0xc240e3405b8f56 0x2e4055827b034a 0x2bc02d824503de 0x37c03087f9005e) (w 0x1bec02887cf0e0e 0x3a4204840b0d72 0xf3c27a84f30192 0x85c34785810162)) (q (w 0x44c2148919015a 0x4b442b8127025e 0x2aa017c5a50092 0x9e401981ef06a6) (w 0x5c160827b048a 0x1ddc00e80c90d72 0xeac06381c70e0e 0x9fc0f5802f0752))) (q (q (w 0x4bc096812710ae 0x169421480490226 0x14c44a9891906ae 0x2c429580570022) (w 0xc00782170b02 0xdc027802d08ae 0x392003c045000e 0x2b4027800714f6)) (q (w 0x3e01f8007805a 0x4601d8a791035 0x1a841d483cf09e5 0x3d406784090c66) (w 0x85c329827f08f6 0xdbc2d284290b6e 0x444aa85a50092 0x3c409803b1036))))) (q (q (q (q (w 0x1e0228037000e 0x1c48a85a90035 0x17a007c00314f6 0x1c00788151512) (w 0x2d40668144800f 0x3e32e814b005a 0x43c13c820d0185 0x3dc058807701e6)) (q (w 0x34c58c40118296 0x3c42b807d0022 0xb4481815701ba 0x9404e400f95ca) (w 0x9fc088803d086a 0x3dc01680b50116 0x1fc5ee81510296 0xc481800f00ea))) (q (q (w 0x1c0ab802d0b02 0xe4044400f95ca 0x5ac15882790bc6 0x15c403384270cc2) (w 0x4607b80b1122a 0x3e572800f0006 0x5e57280030061 0x1ec05d85e500f1)) (q (w 0x6e2dc865d016a 0x5fc0be805516ed 0x66c0ae83e90026 0x1b9c36e87470342) (w 0x280c3998737125e 0x6c42b811b075e 0x20ec03a807f06e2 0x55c04980dd122a)))) (q (q (q (w 0x2b9448c802d1206 0x108c065857c8027 0x156405d85e5014a 0xb405880b5019a) (w 0x1f45bf401b8cba 0x23a00ec15710ae 0x7400d807500fe 0x11e400988f900c6)) (q (w 0x3c00b80031206 0x55c22b802d15ca 0x3ac081400f800e 0x4e0a580f7005a) (w 0x39a00bc03511f9 0x6f413c401b84fe 0x9626f81e5021e 0x9407980d3035d))) (q (q (w 0x7941ab801b00fa 0x28dc481890d07fe 0x55c01680b109be 0x152c061402f81ee) (w 0x1b7c0d887f902aa 0x24541ab8aa30f16 0x23e4091800d07fe 0xbc0098903121a)) (q (w 0xea4305400d805a 0x7400284f28027 0x258406980770036 0xcc42128733094e) (w 0xffc1ab80130882 0x240c486812308f2 0x137c2dc800d005a 0x8c48a4005946e)))))) (q (q (q (q (q (w 0x4e48688f904ee 0x760e482f710a1 0x6c07a8cb100ed 0x12a011c02d0ab2) (w 0x11ec41980f50812 0xb447e827f0046 0x21441d7801c805f 0x194c0318217005e)) (q (w 0x16dc54488f1120e 0x18543458136803b 0x125400485fd0d3a 0x35c271854b156a) (w 0x10bc3f7805912c2 0x11044988733094e 0x213446e81d71406 0x9dc1ff882f0046))) (q (q (w 0x115c0168217002e 0x6ec27940098246 0x25844978bd1022e 0x9a436c86d70ac6) (w 0x8c429839d075e 0xc1c47982cf106a 0x48c3298009021a 0x4c54485b7003a)) (q (w 0x3c001800d000a 0x21a002c007005a 0x5242c081c1076e 0x52c00188cb0022) (w 0x26572800501ee 0x36271801f16d1 0xea42f88c911405 0x16942b686a10d3a)))) (q (q (q (w 0x23e442b857d0436 0x24540058b23004e 0xb842f280a70532 0x11e430780bb00ce) (w 0x2400188cb0cba 0x1c01680b115ca 0x73c5304009800a 0xd5c03a885700a6)) (q (w 0x240c0788019067a 0x2440a48081121a 0xb40ab80f70296 0x231454480e4801f) (w 0xd5c10c80708023 0x3ac080400d801a 0xb407b814b001e 0x24413b819e802f))) (q (q (w 0x66235802d01ca 0xd5c03a81cf1415 0x240c0918157036e 0x215c00d800c803b) (w 0x541508bf3003a 0x9dc0cf890311f2 0xc2c08019001e 0x1423580070246)) (q (w 0x25a006c02d0012 0x3e22685b9033e 0x3c00b8a390025 0x24001800d0022) (w 0x16003802d000a 0x1e32b851b0919 0x140018a39116d 0x204404d80ee800b))))) (q (q (q (q (w 0x3fc07e80f7005a 0x3ec0144009800a 0x1407b80b101aa 0x214007c05f001b) (w 0x3a003c007000a 0x199c000859f0106 0x10c00280fd01ee 0x206c04d800c8003)) (q (w 0x24400280fd01ee 0x600480070002 0x52c00189b11205 0x82003c005005a) (w 0x79406c802509c6 0x2140a5818704e2 0x40ab800501fe 0x34407680288013))) (q (q (w 0x3600280ff0166 0x215a007c04d0009 0x2b8431981b3193e 0x3c47c85cb14ea) (w 0x1ddc375892d0336 0x341ab8a430f02 0x243448a814b0106 0x3dc015802d0162)) (q (w 0x3fc06980fd06be 0xc004800500d2 0x60488001000e 0x52406281650381) (w 0xb40a5809101ca 0x400280fd01ee 0xb404f40018012 0x260028493000f)))) (q (q (q (w 0x2cc069810500e9 0x1a4047400d800a 0x61c006881b0002 0x24001800501b6) (w 0x1262004cae517ba 0x1c447c859f0592 0xa34643800b007a 0xa406080470082)) (q (w 0x1bc069820f0176 0x1f2c05480e101f2 0x1c01d881b01aa 0x24021802d0162) (w 0x28e4005c001000a 0x460c38004801f 0x47447c83910785 0x3d415681ac8027))) (q (q (w 0x4c2dc8011001a 0x27c0c58003122a 0x24002802b005a 0x28fc000800f02ae) (w 0x1b7c21c4009800a 0x18cc52184150f02 0x2f464f80751076 0x197c42b83d90132)) (q (w 0x2c0ab80070006 0x1403480010162 0x60028a3f0012 0x28fc00080ad00c9) (w 0xa 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2329 110)
  have u48 := (R u112 Z2435 112)
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2612836 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3920,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u114 Z924 114),(R u101 (R u65 Z1692 65) 101),(R u120 Z2842 120)⟩,⟨⟨Z187,Z4024,Z187,Z187⟩,(R u21 Z1080 21),(R u37 (R Z1888 u5 5) 37),(R Z3129 u63 63)⟩,⟨⟨Z499,Z4119,Z499,Z499⟩,(R u121 Z1274 121),Z2188,Z3503⟩,⟨(R Z642 u5 5),Z1530,Z2594,Z3715⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3941,(R u65 Z63 65),(R u65 Z63 65)⟩,Z962,(R u114 Z1758 114),(R u121 Z2930 121)⟩,⟨⟨Z334,Z4047,Z334,Z334⟩,(R u21 Z1133 21),(R u110 (R u101 Z1933 101) 110),(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩,⟨⟨Z521,Z4165,Z521,Z521⟩,Z1339,(R u112 Z2260 112),Z3545⟩,⟨(R Z697 u46 46),Z1549,Z2655,Z3784⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3963,(R u65 Z117 65),(R u65 Z117 65)⟩,Z999,Z1811,(R u121 Z2973 121)⟩,⟨⟨(R u1 Z414 1),Z4068,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1187,(R u101 Z1996 101),Z3339⟩,⟨Z547,(R Z1392 u92 92),(R u110 (R u101 Z2310 101) 110),Z3610⟩,⟨Z748,(R u127 Z1583 127),(R u114 Z2689 114),Z3862⟩⟩,⟨⟨⟨Z160,Z3987,Z160,Z160⟩,(R Z1041 u92 92),Z1846,(R u121 Z3039 121)⟩,⟨⟨Z472,Z4092,Z472,Z472⟩,(R u120 Z1223 120),(R u112 Z2055 112),Z3443⟩,⟨(R (R Z588 u28 28) u44 44),Z1501,(R u110 Z2380 110),Z3652⟩,⟨Z794,(R u64 Z1610 64),(R u120 (R u114 Z2790 114) 120),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3925,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u114 Z928 114),Z1712,(R u120 Z2889 120)⟩,⟨⟨(R Z270 u5 5),Z4031,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1102,(R u101 Z1894 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z504,Z4127,Z504,Z504⟩,Z1294,(R Z2217 u111 111),Z3509⟩,⟨Z647,Z1537,(R Z2616 u59 59),Z3722⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3946,(R u65 Z69 65),(R u65 Z69 65)⟩,Z970,Z1773,(R u121 Z2934 121)⟩,⟨⟨(R Z349 u69 69),Z4052,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1144 21),(R u101 Z1938 101),(R u64 Z3277 64)⟩,⟨Z529,Z1358,Z2264,Z3564⟩,⟨Z724,Z1553,(R u120 (R u114 Z2674 114) 120),Z3813⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3967,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1014 u28 28),Z1815,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R u65 Z441 65),Z4074,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1199,Z2011,Z3384⟩,⟨Z554,(R u21 Z1456 21),(R u112 (R u110 Z2358 110) 112),Z3615⟩,⟨(R (R Z774 u80 80) u111 111),Z1587,Z2693,Z3868⟩⟩,⟨⟨⟨Z173,Z3997,Z173,Z173⟩,(R u21 Z1052 21),Z1866,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z477,Z4098,Z477,Z477⟩,(R u120 Z1227 120),(R u121 Z2102 121),Z3454⟩,⟨Z593,Z1511,(R u112 (R u110 Z2472 110) 112),Z3663⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1627 u28 28),(R u120 Z2794 120),Z3903⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3929,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z941,(R Z1735 u50 50),(R u120 Z2908 120)⟩,⟨⟨Z288,Z4036,Z288,Z288⟩,(R u85 Z1107 85),(R u101 Z1901 101),(R u64 Z3162 64)⟩,⟨⟨Z510,Z4148,Z510,Z510⟩,(R (R Z1311 u28 28) u58 58),(R Z2221 u111 111),Z3515⟩,⟨Z660,Z1541,Z2626,Z3756⟩⟩,⟨⟨⟨Z88,Z3950,Z88,Z88⟩,Z980,Z1788,(R u121 Z2938 121)⟩,⟨⟨Z377,Z4058,Z377,Z377⟩,(R u85 Z1159 85),Z1958,Z3319⟩,⟨Z533,(R (R Z1366 u28 28) u59 59),(R u112 Z2268 112),Z3572⟩,⟨Z736,Z1561,(R u120 Z2678 120),Z3825⟩⟩,⟨⟨⟨Z139,Z3971,Z139,Z139⟩,Z1025,Z1822,(R u121 Z2982 121)⟩,⟨⟨(R u65 Z450 65),Z4080,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u120 Z1215 120),(R u120 Z2043 120),Z3412⟩,⟨Z558,(R u85 Z1475 85),(R u112 (R u110 Z2366 110) 112),Z3632⟩,⟨Z779,(R u127 Z1592 127),(R u37 (R u21 Z2719 21) 37),Z3874⟩⟩,⟨⟨⟨Z177,Z4013,Z177,Z177⟩,(R u85 Z1062 85),Z1870,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨Z486,Z4104,Z486,Z486⟩,(R u57 Z1242 57),Z2117,Z3471⟩,⟨(R Z613 u80 80),Z1516,(R u121 (R u114 Z2516 114) 121),Z3675⟩,⟨Z894,(R (R (R Z1655 u80 80) u92 92) u128 128),Z2806,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3935,(R u1 Z43 1),(R u1 Z43 1)⟩,Z946,(R u114 Z1752 114),(R u57 Z2923 57)⟩,⟨⟨(R Z323 u5 5),Z4040,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1128,(R u37 Z1911 37),(R u110 Z3204 110)⟩,⟨⟨Z516,Z4156,Z516,Z516⟩,(R Z1335 u92 92),(R u112 Z2254 112),Z3524⟩,⟨Z677,Z1545,Z2644,Z3767⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3956,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z985 u81 81),Z1799,(R u121 Z2942 121)⟩,⟨⟨(R Z403 u80 80),Z4063,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u85 Z1169 85),(R u37 Z1973 37),Z3325⟩,⟨Z543,(R Z1388 u92 92),(R u37 Z2290 37),Z3579⟩,⟨Z742,(R Z1577 u63 63),(R u120 (R u114 Z2685 114) 120),Z3854⟩⟩,⟨⟨⟨Z155,Z3979,Z155,Z155⟩,(R Z1037 u92 92),(R Z1842 u44 44),(R u121 Z3029 121)⟩,⟨⟨Z466,Z4084,Z466,Z466⟩,Z1219,(R u120 Z2049 120),Z3433⟩,⟨Z566,(R u85 Z1487 85),(R u112 (R u110 Z2370 110) 112),Z3644⟩,⟨Z785,(R u127 Z1598 127),(R u101 (R u85 Z2745 85) 101),Z3892⟩⟩,⟨⟨⟨Z182,Z4020,Z182,Z182⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1878 37),Z3105⟩,⟨⟨Z495,Z4111,Z495,Z495⟩,Z1256,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3493⟩,⟨(R (R Z617 u80 80) u92 92),Z1520,(R u114 Z2590 114),Z3708⟩,⟨Z920,Z1659,(R u120 Z2838 120),Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3922,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u114 Z925 114),(R u101 (R u65 Z1698 65) 101),(R u127 Z2849 127)⟩,⟨⟨Z188,Z4027,Z188,Z188⟩,(R u21 Z1081 21),(R u101 Z1889 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z500,Z4121,Z500,Z500⟩,(R u121 Z1277 121),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3505⟩,⟨(R Z643 u5 5),Z1532,Z2597,Z3716⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3943,(R u65 Z64 65),(R u65 Z64 65)⟩,Z967,Z1760,(R u121 Z2931 121)⟩,⟨⟨Z335,Z4048,Z335,Z335⟩,(R u21 Z1140 21),(R u101 Z1934 101),(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩,⟨Z522,(R Z1340 u92 92),(R u112 Z2261 112),Z3559⟩,⟨(R u110 Z704 110),Z1550,Z2656,Z3786⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3964,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1001,Z1812,(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨(R Z429 u41 41),Z4069,(R Z429 u41 41),(R Z429 u41 41)⟩,Z1188,(R u101 Z1997 101),Z3341⟩,⟨Z548,Z1393,(R u110 (R u101 Z2311 101) 110),Z3612⟩,⟨(R Z771 u80 80),Z1584,(R u120 Z2690 120),Z3863⟩⟩,⟨⟨⟨Z161,Z3990,Z161,Z161⟩,(R u21 Z1044 21),Z1855,(R u121 Z3040 121)⟩,⟨⟨Z473,Z4093,Z473,Z473⟩,(R u120 Z1224 120),(R u120 (R u112 Z2057 112) 120),Z3445⟩,⟨(R (R Z589 u28 28) u44 44),Z1503,Z2395,Z3656⟩,⟨(R Z801 u48 48),(R u64 Z1616 64),(R u120 (R u114 Z2791 114) 120),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3926,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u114 Z929 114),Z1723,(R u120 Z2892 120)⟩,⟨⟨Z284,Z4032,Z284,Z284⟩,(R u85 Z1103 85),(R u101 Z1895 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z505,Z4128,Z505,Z505⟩,Z1296,(R Z2218 u111 111),Z3510⟩,⟨Z648,Z1538,(R Z2618 u59 59),Z3724⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3947,(R u65 Z70 65),(R u65 Z70 65)⟩,Z971,Z1774,(R u121 Z2935 121)⟩,⟨⟨(R Z352 u69 69),Z4053,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1154,(R u110 (R u101 Z1939 101) 110),(R u64 (R (R (R Z3288 u48 48) u56 56) u63 63) 64)⟩,⟨Z530,(R (R Z1363 u28 28) u59 59),Z2265,Z3566⟩,⟨Z731,Z1554,(R u114 Z2675 114),Z3816⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3968,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1015 u28 28),Z1817,(R u121 Z2979 121)⟩,⟨⟨(R u65 Z443 65),Z4076,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1206 u56 56),(R (R Z2035 u48 48) u56 56),Z3385⟩,⟨Z555,(R u21 Z1461 21),(R u112 (R u110 Z2359 110) 112),Z3616⟩,⟨(R (R Z775 u80 80) u111 111),(R u127 Z1588 127),Z2700,Z3871⟩⟩,⟨⟨⟨Z174,Z4003,Z174,Z174⟩,(R u21 Z1057 21),Z1867,Z3086⟩,⟨⟨Z478,Z4099,Z478,Z478⟩,(R u120 Z1228 120),(R u121 Z2106 121),Z3458⟩,⟨Z595,Z1512,(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),Z3665⟩,⟨(R u21 (R u1 Z847 1) 21),Z1634,(R u120 Z2795 120),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3930,(R u1 Z36 1),(R u1 Z36 1)⟩,Z943,(R Z1737 u50 50),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R Z296 u69 69),Z4037,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1109 85),(R u101 (R Z1904 u69 69) 101),(R u64 Z3173 64)⟩,⟨⟨Z512,Z4149,Z512,Z512⟩,(R (R Z1312 u28 28) u58 58),(R Z2222 u111 111),Z3517⟩,⟨(R Z669 u69 69),Z1542,Z2630,Z3757⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3951,(R u1 Z90 1),(R u1 Z90 1)⟩,Z982,Z1796,(R u121 Z2939 121)⟩,⟨⟨Z385,Z4059,Z385,Z385⟩,(R u85 Z1166 85),(R u37 Z1960 37),Z3321⟩,⟨Z539,(R Z1367 u59 59),Z2269,Z3574⟩,⟨Z737,Z1565,(R u120 Z2679 120),Z3830⟩⟩,⟨⟨⟨Z141,Z3974,Z141,Z141⟩,Z1027,Z1828,(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨Z459,Z4081,Z459,Z459⟩,Z1216,(R u120 (R u112 Z2045 112) 120),Z3418⟩,⟨Z559,(R u85 Z1481 85),(R u112 (R u110 Z2367 110) 112),Z3639⟩,⟨Z780,(R u127 Z1595 127),(R u37 (R u21 Z2720 21) 37),Z3875⟩⟩,⟨⟨⟨Z178,Z4017,Z178,Z178⟩,(R u85 Z1064 85),(R u37 Z1873 37),(R Z3102 u92 92)⟩,⟨⟨Z488,Z4107,Z488,Z488⟩,(R u57 Z1245 57),(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),Z3488⟩,⟨(R (R Z614 u80 80) u92 92),Z1517,(R u114 Z2583 114),Z3690⟩,⟨Z897,(R (R Z1656 u80 80) u128 128),(R (R Z2827 u56 56) u63 63),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3937,(R u1 Z44 1),(R u1 Z44 1)⟩,Z954,(R u114 Z1754 114),(R u57 Z2925 57)⟩,⟨⟨(R Z326 u5 5),Z4043,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1129,(R u37 Z1912 37),(R Z3206 u128 128)⟩,⟨⟨Z518,Z4157,Z518,Z518⟩,(R Z1336 u92 92),(R u112 Z2255 112),Z3528⟩,⟨(R Z694 u46 46),Z1546,Z2645,Z3769⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3958,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z988 u81 81),Z1800,(R u121 Z2943 121)⟩,⟨⟨(R Z404 u80 80),Z4065,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u85 Z1170 85),(R u101 Z1985 101),Z3327⟩,⟨Z544,(R Z1389 u92 92),(R u37 Z2291 37),Z3603⟩,⟨Z743,(R Z1579 u63 63),(R u120 (R u114 Z2686 114) 120),Z3858⟩⟩,⟨⟨⟨Z157,Z3981,Z157,Z157⟩,Z1038,(R Z1843 u44 44),(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨Z469,Z4089,Z469,Z469⟩,Z1220,(R u120 (R u112 Z2051 112) 120),Z3436⟩,⟨Z567,(R u85 Z1488 85),(R u112 (R u110 Z2371 110) 112),Z3647⟩,⟨Z788,(R u127 Z1599 127),(R u101 (R u85 Z2746 85) 101),Z3895⟩⟩,⟨⟨⟨Z183,Z4021,Z183,Z183⟩,Z1076,(R u37 Z1879 37),(R u57 Z3111 57)⟩,⟨⟨Z496,Z4112,Z496,Z496⟩,(R u121 Z1265 121),(R u110 Z2161 110),Z3495⟩,⟨Z618,Z1521,(R u114 Z2591 114),Z3710⟩,⟨Z921,(R u37 (R u1 Z1666 1) 37),(R u120 Z2839 120),Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3923,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z926,(R u101 (R u65 Z1703 65) 101),(R u127 Z2850 127)⟩,⟨⟨Z189,Z4028,Z189,Z189⟩,(R u21 Z1082 21),(R u101 Z1890 101),(R u121 Z3137 121)⟩,⟨⟨Z501,Z4122,Z501,Z501⟩,(R u121 Z1280 121),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3506⟩,⟨(R Z644 u5 5),Z1533,Z2604,Z3718⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3944,(R u65 Z65 65),(R u65 Z65 65)⟩,Z968,Z1765,(R u121 Z2932 121)⟩,⟨⟨Z344,Z4050,Z344,Z344⟩,(R u21 Z1141 21),(R u110 (R u101 Z1936 101) 110),(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩,⟨Z524,Z1341,(R u112 Z2262 112),Z3560⟩,⟨(R u110 Z707 110),Z1551,Z2657,Z3789⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3965,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1011 u28 28),Z1813,(R u121 Z2975 121)⟩,⟨⟨(R u65 Z434 65),Z4072,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1193,(R u101 Z2000 101),Z3351⟩,⟨Z550,(R u21 Z1449 21),(R u101 Z2320 101),Z3613⟩,⟨(R (R Z772 u80 80) u111 111),Z1585,(R u120 Z2691 120),Z3864⟩⟩,⟨⟨⟨Z163,Z3993,Z163,Z163⟩,(R u21 Z1046 21),Z1857,(R u121 Z3041 121)⟩,⟨⟨Z474,Z4094,Z474,Z474⟩,Z1225,(R u121 Z2093 121),Z3447⟩,⟨(R (R Z590 u28 28) u44 44),Z1507,Z2400,Z3658⟩,⟨(R Z803 u48 48),(R u64 Z1621 64),(R u120 (R u114 Z2792 114) 120),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3927,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z930 u81 81),Z1727,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z285,Z4034,Z285,Z285⟩,(R u85 Z1104 85),(R u101 Z1896 101),(R u121 Z3150 121)⟩,⟨⟨Z506,Z4130,Z506,Z506⟩,Z1305,(R Z2219 u111 111),Z3512⟩,⟨Z654,Z1539,(R Z2619 u59 59),Z3752⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3948,(R u65 Z71 65),(R u65 Z71 65)⟩,Z972,Z1775,(R u121 Z2936 121)⟩,⟨⟨Z370,Z4054,Z370,Z370⟩,(R u85 Z1156 85),(R u110 (R u101 Z1940 101) 110),Z3317⟩,⟨Z531,(R (R Z1364 u28 28) u59 59),(R u112 Z2266 112),Z3569⟩,⟨Z734,Z1558,(R u114 Z2676 114),Z3817⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3969,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1016,Z1818,(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨(R u65 Z446 65),Z4077,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1213,(R (R Z2036 u48 48) u56 56),Z3399⟩,⟨Z556,(R u21 Z1462 21),(R u110 Z2361 110),Z3619⟩,⟨(R Z776 u111 111),(R u127 Z1589 127),(R u37 (R u21 Z2710 21) 37),Z3872⟩⟩,⟨⟨⟨Z175,Z4006,Z175,Z175⟩,(R u21 (R Z1059 u5 5) 21),Z1868,(R Z3099 u128 128)⟩,⟨⟨Z479,Z4100,Z479,Z479⟩,Z1235,(R u121 Z2109 121),Z3467⟩,⟨Z600,Z1513,Z2488,Z3668⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z1653 u80 80) u92 92),(R u114 Z2797 114),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3933,(R u1 Z37 1),(R u1 Z37 1)⟩,Z944,(R u114 Z1750 114),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R Z298 u69 69),Z4038,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1110 85),Z1905,(R (R Z3183 u46 46) u58 58)⟩,⟨⟨Z513,Z4151,Z513,Z513⟩,(R (R Z1314 u28 28) u58 58),(R u112 Z2250 112),Z3521⟩,⟨(R Z670 u69 69),Z1543,Z2641,Z3763⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3954,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z983 u81 81),Z1797,(R u121 Z2940 121)⟩,⟨⟨(R Z400 u80 80),Z4060,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u85 Z1167 85),(R u37 Z1969 37),Z3322⟩,⟨Z541,Z1379,Z2273,Z3577⟩,⟨Z740,Z1570,(R u120 Z2680 120),Z3833⟩⟩,⟨⟨⟨Z149,Z3976,Z149,Z149⟩,Z1028,Z1834,(R u121 Z3027 121)⟩,⟨⟨Z462,Z4082,Z462,Z462⟩,(R u120 Z1217 120),(R u112 Z2046 112),Z3424⟩,⟨Z564,(R u85 Z1482 85),(R u112 (R u110 Z2368 110) 112),Z3641⟩,⟨Z782,Z1596,(R u101 (R u85 Z2736 85) 101),Z3876⟩⟩,⟨⟨⟨Z180,Z4018,Z180,Z180⟩,(R u85 Z1066 85),(R u37 Z1875 37),(R (R Z3103 u92 92) u128 128)⟩,⟨⟨Z489,Z4108,Z489,Z489⟩,(R u57 Z1248 57),(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),Z3489⟩,⟨(R Z615 u92 92),Z1518,(R u114 Z2588 114),Z3692⟩,⟨(R Z906 u50 50),(R (R (R Z1657 u80 80) u92 92) u128 128),(R (R Z2830 u56 56) u63 63),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3938,(R u1 Z45 1),(R u1 Z45 1)⟩,Z956,(R u114 Z1755 114),(R u57 Z2927 57)⟩,⟨⟨Z331,Z4044,Z331,Z331⟩,(R u21 Z1130 21),(R Z1931 u46 46),(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩,⟨⟨Z519,Z4158,Z519,Z519⟩,(R Z1337 u92 92),(R u112 Z2256 112),Z3534⟩,⟨(R Z695 u46 46),Z1547,Z2646,Z3773⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3959,(R u65 Z115 65),(R u65 Z115 65)⟩,Z989,Z1801,(R u121 Z2944 121)⟩,⟨⟨(R Z405 u80 80),Z4066,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u85 Z1171 85),(R u101 Z1987 101),Z3328⟩,⟨Z545,(R Z1390 u92 92),(R u37 Z2296 37),Z3608⟩,⟨Z744,Z1580,(R u114 Z2687 114),Z3859⟩⟩,⟨⟨⟨Z158,Z3983,Z158,Z158⟩,(R Z1039 u92 92),(R Z1844 u44 44),(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨Z470,Z4090,Z470,Z470⟩,(R u120 Z1221 120),(R u112 Z2052 112),Z3437⟩,⟨(R Z586 u28 28),Z1496,(R u110 Z2372 110),Z3649⟩,⟨Z789,Z1600,Z2753,Z3896⟩⟩,⟨⟨⟨Z184,Z4022,Z184,Z184⟩,(R u21 Z1077 21),(R u37 Z1882 37),(R u57 Z3112 57)⟩,⟨⟨Z497,Z4114,Z497,Z497⟩,(R u121 Z1268 121),Z2167,Z3496⟩,⟨Z619,Z1527,(R u114 Z2592 114),Z3712⟩,⟨(R u114 Z922 114),(R u37 (R u1 Z1672 1) 37),(R u127 (R u120 Z2840 120) 127),Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3924,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u114 Z927 114),(R u101 (R u65 Z1704 65) 101),(R u127 Z2852 127)⟩,⟨⟨Z190,Z4029,Z190,Z190⟩,(R u21 Z1083 21),(R u101 Z1892 101),(R u121 Z3138 121)⟩,⟨⟨Z502,Z4126,Z502,Z502⟩,Z1288,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3508⟩,⟨Z645,Z1536,(R Z2615 u59 59),Z3721⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3945,(R u65 Z68 65),(R u65 Z68 65)⟩,Z969,Z1770,(R u121 Z2933 121)⟩,⟨⟨(R Z347 u69 69),Z4051,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u21 Z1143 21),(R u101 Z1937 101),(R u127 (R Z3263 u111 111) 127)⟩,⟨Z528,Z1355,Z2263,Z3563⟩,⟨(R Z718 u80 80),Z1552,Z2667,Z3791⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3966,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1013 u28 28),Z1814,(R u121 Z2976 121)⟩,⟨⟨(R u65 Z437 65),Z4073,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1194,(R Z2009 u111 111),Z3375⟩,⟨Z551,(R u21 Z1452 21),(R u112 (R u110 Z2356 110) 112),Z3614⟩,⟨(R (R Z773 u80 80) u111 111),(R u127 Z1586 127),(R u120 Z2692 120),Z3866⟩⟩,⟨⟨⟨Z172,Z3995,Z172,Z172⟩,(R u21 Z1048 21),Z1865,Z3052⟩,⟨⟨Z475,Z4097,Z475,Z475⟩,(R u120 Z1226 120),(R u121 Z2100 121),Z3452⟩,⟨(R (R Z591 u28 28) u44 44),Z1510,(R (R Z2406 u48 48) u63 63),Z3661⟩,⟨(R u21 (R u1 Z836 1) 21),(R u64 Z1626 64),(R u120 Z2793 120),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3928,(R u65 Z32 65),(R u65 Z32 65)⟩,Z936,Z1730,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z287,Z4035,Z287,Z287⟩,(R u85 Z1106 85),(R u101 Z1898 101),Z3158⟩,⟨⟨Z509,Z4131,Z509,Z509⟩,(R (R Z1310 u28 28) u58 58),Z2220,Z3514⟩,⟨Z656,Z1540,(R Z2620 u59 59),Z3754⟩⟩,⟨⟨⟨Z87,Z3949,Z87,Z87⟩,Z979,Z1785,(R u121 Z2937 121)⟩,⟨⟨Z376,Z4055,Z376,Z376⟩,(R u85 Z1157 85),(R u101 Z1941 101),Z3318⟩,⟨Z532,(R (R Z1365 u28 28) u59 59),(R u112 Z2267 112),Z3570⟩,⟨Z735,Z1559,(R u114 Z2677 114),Z3823⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3970,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1018,Z1819,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨(R u65 Z447 65),Z4079,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1214,(R u112 Z2042 112),Z3401⟩,⟨Z557,(R u21 Z1467 21),(R u110 Z2365 110),Z3620⟩,⟨Z778,Z1591,(R u37 (R u21 Z2716 21) 37),Z3873⟩⟩,⟨⟨⟨Z176,Z4011,Z176,Z176⟩,(R u85 Z1060 85),Z1869,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨Z480,Z4103,Z480,Z480⟩,(R u57 Z1239 57),Z2112,Z3470⟩,⟨(R (R Z612 u80 80) u92 92),Z1514,(R Z2511 u50 50),Z3670⟩,⟨Z883,(R (R Z1654 u92 92) u128 128),(R u114 Z2798 114),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3934,(R u1 Z39 1),(R u1 Z39 1)⟩,Z945,Z1751,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z300,Z4039,Z300,Z300⟩,(R u85 Z1111 85),(R u37 Z1906 37),(R u110 Z3194 110)⟩,⟨⟨Z515,Z4152,Z515,Z515⟩,Z1331,Z2251,Z3522⟩,⟨Z671,Z1544,Z2642,Z3765⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3955,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z984 u81 81),Z1798,(R u121 Z2941 121)⟩,⟨⟨(R Z401 u80 80),Z4062,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u85 Z1168 85),(R u37 Z1972 37),Z3323⟩,⟨Z542,Z1384,Z2276,Z3578⟩,⟨Z741,(R Z1575 u63 63),(R u120 (R u114 Z2684 114) 120),Z3835⟩⟩,⟨⟨⟨Z151,Z3978,Z151,Z151⟩,(R Z1036 u92 92),(R Z1840 u44 44),(R u121 Z3028 121)⟩,⟨⟨Z463,Z4083,Z463,Z463⟩,(R u120 Z1218 120),(R u112 Z2048 112),Z3432⟩,⟨Z565,(R u85 Z1484 85),(R u112 (R u110 Z2369 110) 112),Z3642⟩,⟨Z783,(R u127 Z1597 127),(R u101 (R u85 Z2742 85) 101),Z3881⟩⟩,⟨⟨⟨Z181,Z4019,Z181,Z181⟩,(R u85 Z1068 85),(R u37 Z1876 37),(R (R Z3104 u92 92) u128 128)⟩,⟨⟨Z491,Z4109,Z491,Z491⟩,(R u57 Z1251 57),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3491⟩,⟨(R (R Z616 u80 80) u92 92),Z1519,(R u114 Z2589 114),Z3707⟩,⟨(R Z908 u50 50),(R (R (R Z1658 u80 80) u92 92) u128 128),(R u127 (R u120 Z2837 120) 127),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3940,(R u65 Z62 65),(R u65 Z62 65)⟩,Z959,(R u114 Z1757 114),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨Z333,Z4045,Z333,Z333⟩,(R u21 Z1131 21),(R u101 Z1932 101),(R (R u127 Z3259 127) u128 128)⟩,⟨⟨Z520,Z4159,Z520,Z520⟩,(R Z1338 u92 92),Z2259,Z3543⟩,⟨(R Z696 u46 46),Z1548,Z2647,Z3774⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3961,(R u65 Z116 65),(R u65 Z116 65)⟩,Z992,Z1808,(R u121 Z2945 121)⟩,⟨⟨(R u1 Z408 1),Z4067,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1182,(R u101 Z1988 101),Z3331⟩,⟨Z546,(R Z1391 u92 92),(R u110 (R u101 Z2307 101) 110),Z3609⟩,⟨Z745,Z1582,(R u114 Z2688 114),Z3861⟩⟩,⟨⟨⟨Z159,Z3985,Z159,Z159⟩,(R Z1040 u92 92),Z1845,(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨Z471,Z4091,Z471,Z471⟩,Z1222,(R u120 (R u112 Z2054 112) 120),Z3439⟩,⟨(R Z587 u44 44),Z1500,(R u110 Z2375 110),Z3651⟩,⟨Z791,Z1606,(R (R Z2776 u50 50) u56 56),Z3897⟩⟩,⟨⟨⟨Z186,Z4023,Z186,Z186⟩,(R u21 Z1078 21),(R u37 Z1885 37),(R u57 Z3124 57)⟩,⟨⟨Z498,Z4117,Z498,Z498⟩,(R u121 Z1271 121),Z2170,Z3500⟩,⟨Z621,Z1529,(R u114 Z2593 114),Z3713⟩,⟨Z923,(R u37 (R u1 Z1678 1) 37),(R u127 (R u120 Z2841 120) 127),Z3919⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
