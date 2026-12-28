import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2739497 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 11732696716321784971294) (lf 140754603163886) (lf 141838207991812)) (node (lf 99516339658901) (lf 62128917192783) (lf 3506497) (lf 99516339658901)) (node (lf 6509830173) (lf 17114587355) (lf 86871619387416) (lf 6509830173)) (node (lf 925745) (lf 140203773452463) (lf 925745) (lf 925745))) (node (node (lf 4764917767) (lf 15503777927) (lf 3227907) (lf 4764917767)) (node (lf 12282175639) (lf 132505178579089) (lf 3211609) (lf 12282175639)) (node (lf 368677) (lf 1153045214564941984) (lf 1294366) (lf 368677)) (node (lf 11363716799950764785684) (lf 1007715) (lf 11363716799950764785684) (lf 11363716799950764785684))) (node (node (lf 4899086345) (lf 1794255) (lf 3408153) (lf 4899086345)) (node (lf 828750302635278484) (lf 6376104027) (lf 3408231) (lf 828750302635278484)) (node (lf 100067236438150) (lf 131407277777095) (lf 1966192) (lf 100067236438150)) (node (lf 12416639157) (lf 2097384) (lf 12416639157) (lf 12416639157))) (node (node (lf 113810124972175) (lf 5436465223) (lf 3309867) (lf 113810124972175)) (node (lf 103914654638229) (lf 1135030266232520908) (lf 3375485) (lf 103914654638229)) (node (lf 12685025453) (lf 68727060930637) (lf 12685025453) (lf 12685025453)) (node (lf 95509714816837451367415836) (lf 14020088513050675347548) (lf 95509714816837451367415836) (lf 95509714816837451367415836)))) (node (node (node (lf 1409359877) (lf 4899512325) (lf 17249067261) (lf 1409359877)) (node (lf 1237015) (lf 53331750363153) (lf 3227973) (lf 1237015)) (node (lf 6509830161) (lf 17114587295) (lf 123155503644696) (lf 6509830161)) (node (lf 132503030833297) (lf 1974385) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 13355786375) (lf 12101460469257547055112) (lf 3326211) (lf 13355786375)) (node (lf 12282224791) (lf 8855446076609906966672) (lf 3408225) (lf 12282224791)) (node (lf 3557138469) (lf 1859683) (lf 138549069316126) (lf 3557138469)) (node (lf 846777897163571348) (lf 2056419) (lf 846777897163571348) (lf 846777897163571348))) (node (node (lf 110511187370119) (lf 7315529805) (lf 3522841) (lf 110511187370119)) (node (lf 32437673631771) (lf 68725987057741) (lf 3285391) (lf 32437673631771)) (node (lf 162730271342600) (lf 1071984270166999206) (lf 131956428636256) (lf 162730271342600)) (node (lf 499771) (lf 2056315) (lf 499771) (lf 499771))) (node (node (lf 7674638256168252850316) (lf 7449731143) (lf 3424565) (lf 7674638256168252850316)) (node (lf 1302559) (lf 53332690034719) (lf 3539325) (lf 1302559)) (node (lf 401455) (lf 139104396091565) (lf 401455) (lf 401455)) (node (lf 851282596235411612) (lf 14020088509751603462204) (lf 851282596235411612) (lf 851282596235411612)))) (node (node (node (lf 4630683653) (lf 1630279) (lf 17249067233) (lf 4630683653)) (node (lf 30238247673863) (lf 132505178595529) (lf 3424585) (lf 30238247673863)) (node (lf 88521357598865) (lf 53332689952801) (lf 86871887822876) (lf 88521357598865)) (node (lf 3557187603) (lf 1657386792527724592) (lf 3557187603) (lf 3557187603))) (node (node (lf 13355901063) (lf 1044949476249747652) (lf 3514795) (lf 13355901063)) (node (lf 10330573015638421454868) (lf 14161600663) (lf 3539297) (lf 10330573015638421454868)) (node (lf 6912598055) (lf 1603345246266867748) (lf 126456051843126) (lf 6912598055)) (node (lf 3691307031) (lf 1728691) (lf 3691307031) (lf 3691307031))) (node (node (lf 110511187435657) (lf 7315496973) (lf 3408169) (lf 110511187435657)) (node (lf 120407194837147) (lf 12839492374438441746460) (lf 3457393) (lf 120407194837147)) (node (lf 163831125229612) (lf 16175145191) (lf 139654083887216) (lf 163831125229612)) (node (lf 8389107771) (lf 8523833435) (lf 8389107771) (lf 8389107771))) (node (node (lf 1220629) (lf 16040730831) (lf 3359031) (lf 1220629)) (node (lf 999887088878043286) (lf 15101321435) (lf 83572547584016) (lf 999887088878043286)) (node (lf 11745419407) (lf 62129856897103) (lf 11745419407) (lf 11745419407)) (node (lf 1040443) (lf 1139548160517701820) (lf 1040443) (lf 1040443)))) (node (node (node (lf 11074183301) (lf 127007486189767) (lf 141304224686305) (lf 11074183301)) (node (lf 87421443301511) (lf 132505178579145) (lf 3244363) (lf 87421443301511)) (node (lf 123705863938201) (lf 12986944728738332016672) (lf 123155772080156) (lf 123705863938201)) (node (lf 1482805) (lf 1007733) (lf 1482805) (lf 1482805))) (node (node (lf 40133852209159) (lf 745549) (lf 3490065) (lf 40133852209159)) (node (lf 88520954929301) (lf 14899789974) (lf 3457381) (lf 88520954929301)) (node (lf 56628540137479) (lf 13208400242012121219142) (lf 1638472) (lf 56628540137479)) (node (lf 101167352135830) (lf 958517) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 112710479126669) (lf 14027432077) (lf 3522857) (lf 112710479126669)) (node (lf 33537050976269) (lf 139103322218701) (lf 3252619) (lf 33537050976269)) (node (lf 1417261) (lf 1941613) (lf 1417261) (lf 1417261)) (node (lf 8389107765) (lf 16980598971) (lf 8389107765) (lf 8389107765))) (node (node (lf 86321931657363) (lf 16040845519) (lf 3375425) (lf 86321931657363)) (node (lf 53328528793625) (lf 17114603743) (lf 1179664) (lf 53328528793625)) (node (lf 401455) (lf 140203907735783) (lf 401455) (lf 401455)) (node (lf 385055) (lf 8523735135) (lf 385055) (lf 385055))))) (node (node (node (node (lf 1106053) (lf 175925887369248) (lf 140754603163870) (lf 1106053)) (node (lf 99516071190661) (lf 53331750395977) (lf 3522881) (lf 99516071190661)) (node (lf 2214797329) (lf 14967070879) (lf 100065759117336) (lf 2214797329)) (node (lf 7583703057) (lf 1080995317645164718) (lf 7583703057) (lf 7583703057))) (node (node (lf 4765048839) (lf 1035941177416278150) (lf 3252619) (lf 4765048839)) (node (lf 10671546515) (lf 132506252353737) (lf 3277149) (lf 10671546515)) (node (lf 3557072901) (lf 9445746397716005126304) (lf 123155906297886) (lf 3557072901)) (node (lf 11363716796102272647188) (lf 1007667) (lf 11363716796102272647188) (lf 11363716796102272647188))) (node (node (lf 4899151881) (lf 14631420108) (lf 3424537) (lf 4899151881)) (node (lf 828746454143238280) (lf 9224371956933029675162) (lf 3424615) (lf 828746454143238280)) (node (lf 126455515504774) (lf 128108608413863) (lf 2064508) (lf 126455515504774)) (node (lf 12416639129) (lf 2097336) (lf 12416639129) (lf 12416639129))) (node (node (lf 927837190414786694) (lf 6376005711) (lf 3326251) (lf 927837190414786694)) (node (lf 6936696433977169445004) (lf 1135028616763637916) (lf 3391869) (lf 6936696433977169445004)) (node (lf 12684992677) (lf 68727060930605) (lf 12684992677) (lf 12684992677)) (node (lf 139100906021021) (lf 14020088513050675347516) (lf 139100906021021) (lf 139100906021021)))) (node (node (node (lf 4630585349) (lf 1459208065542299652) (lf 141304359002353) (lf 4630585349)) (node (lf 17044108140563) (lf 62127843385361) (lf 3293509) (lf 17044108140563)) (node (lf 88521357631641) (lf 140202699514015) (lf 131951596797976) (lf 88521357631641)) (node (lf 97318457409680) (lf 1657386792662171696) (lf 97318457409680) (lf 97318457409680))) (node (node (lf 11208351879) (lf 12101460473106039095304) (lf 3350935) (lf 11208351879)) (node (lf 12282159239) (lf 6107586579) (lf 3440993) (lf 12282159239)) (node (lf 3557072901) (lf 843875) (lf 1474612) (lf 3557072901)) (node (lf 828761849185206420) (lf 2056403) (lf 828761849185206420) (lf 828761849185206420))) (node (node (lf 84122371432581) (lf 6241755205) (lf 3490077) (lf 84122371432581)) (node (lf 50029859676187) (lf 68725987057693) (lf 3375473) (lf 50029859676187)) (node (lf 162730942447624) (lf 1044962122311188646) (lf 131956831289446) (lf 162730942447624)) (node (lf 12685107355) (lf 8523849851) (lf 12685107355) (lf 12685107355))) (node (node (lf 1543675923) (lf 7449862223) (lf 3473717) (lf 1543675923)) (node (lf 6375596055) (lf 69825498701903) (lf 3383707) (lf 6375596055)) (node (lf 385063) (lf 132507057627309) (lf 385063) (lf 385063)) (node (lf 1135011022429847708) (lf 1153060609606910172) (lf 1135011022429847708) (lf 1135011022429847708)))) (node (node (node (lf 10000343173) (lf 56629748359175) (lf 141304358904033) (lf 10000343173)) (node (lf 10256632915856606773254) (lf 132506252353743) (lf 3457353) (lf 10256632915856606773254)) (node (lf 123705863954585) (lf 12986944728738600517712) (lf 100066027552796) (lf 123705863954585)) (node (lf 12282405043) (lf 141303419363537) (lf 12282405043) (lf 12282405043))) (node (node (lf 13356032135) (lf 1044945627757707400) (lf 3547567) (lf 13356032135)) (node (lf 10330573011789929414664) (lf 14899888326) (lf 3375461) (lf 10330573011789929414664)) (node (lf 3691307015) (lf 1603345245595533348) (lf 131953610063926) (lf 3691307015)) (node (lf 11437512780695877238806) (lf 137454121795762) (lf 11437512780695877238806) (lf 11437512780695877238806))) (node (node (lf 900799099506311300) (lf 14027432133) (lf 3424553) (lf 900799099506311300)) (node (lf 837756402579759250) (lf 139103322218715) (lf 3482023) (lf 837756402579759250)) (node (lf 1433773) (lf 15638257865) (lf 139654889193596) (lf 1433773)) (node (lf 68723570860085) (lf 8255135803) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 29138736029715) (lf 14966972615) (lf 3522871) (lf 29138736029715)) (node (lf 999887088878010510) (lf 140202833862875) (lf 86871082516496) (lf 999887088878010510)) (node (lf 16040452263) (lf 62129856897071) (lf 16040452263) (lf 16040452263)) (node (lf 450607) (lf 1153060608667254972) (lf 450607) (lf 450607)))) (node (node (node (lf 2617319431) (lf 15503794375) (lf 17248952545) (lf 2617319431)) (node (lf 100615985504407) (lf 114912724066449) (lf 3260747) (lf 100615985504407)) (node (lf 123705863938193) (lf 12986944727638820388896) (lf 126454307012636) (lf 123705863938193)) (node (lf 33538661720085) (lf 958515) (lf 33538661720085) (lf 33538661720085))) (node (node (lf 1677795333) (lf 181425459019852) (lf 3211543) (lf 1677795333)) (node (lf 101715094462613) (lf 122059885166742) (lf 3506533) (lf 101715094462613)) (node (lf 10847144912193109417990) (lf 13208400242012121219110) (lf 123158724870216) (lf 10847144912193109417990)) (node (lf 828762948696850582) (lf 8523800679) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 112710479093893) (lf 15906611405) (lf 3195179) (lf 112710479093893)) (node (lf 85837127663781805736280084) (lf 123709890863261) (lf 3449251) (lf 85837127663781805736280084)) (node (lf 4094042157) (lf 8389533805) (lf 4094042157) (lf 4094042157)) (node (lf 8389107757) (lf 17114816731) (lf 8389107757) (lf 8389107757))) (node (node (lf 99516071190675) (lf 16040714383) (lf 3408193) (lf 99516071190675)) (node (lf 6509830175) (lf 15101321375) (lf 123154966773776) (lf 6509830175)) (node (lf 401453) (lf 140203907735759) (lf 401453) (lf 401453)) (node (lf 1040431) (lf 14093884496544902529118) (lf 1040431) (lf 1040431))))) (node (node (node (node (lf 1204359) (lf 1613893) (lf 140754603065566) (lf 1204359)) (node (lf 99516339626117) (lf 62128917192781) (lf 3547567) (lf 99516339626117)) (node (lf 53328528744465) (lf 17114587343) (lf 109961363914776) (lf 53328528744465)) (node (lf 7583703057) (lf 1144046262788145326) (lf 7583703057) (lf 7583703057))) (node (node (lf 10134560903) (lf 1646665) (lf 3260675) (lf 10134560903)) (node (lf 12282159251) (lf 132505178546321) (lf 3293533) (lf 12282159251)) (node (lf 434213) (lf 1153045214564843680) (lf 126454441230366) (lf 434213)) (node (lf 11363716799950764670996) (lf 811059) (lf 11363716799950764670996) (lf 11363716799950764670996))) (node (node (lf 84122371432583) (lf 1679437) (lf 3473689) (lf 84122371432583)) (node (lf 828750302635278472) (lf 1810525) (lf 3506535) (lf 828750302635278472)) (node (lf 3288637449) (lf 131407143297191) (lf 2080894) (lf 3288637449)) (node (lf 12416622745) (lf 1900728) (lf 12416622745) (lf 12416622745))) (node (node (lf 82209907429036952849055752) (lf 7449747535) (lf 3375413) (lf 82209907429036952849055752)) (node (lf 8117288054694580748428) (lf 1826911) (lf 3416479) (lf 8117288054694580748428)) (node (lf 12684992653) (lf 8389500973) (lf 12684992653) (lf 12684992653)) (node (lf 139100905971869) (lf 14020088513050675216444) (lf 139100905971869) (lf 139100905971869)))) (node (node (node (lf 1409392645) (lf 112713432342661) (lf 141304359002337) (lf 1409392645)) (node (lf 30238247673875) (lf 62128917192721) (lf 3342661) (lf 30238247673875)) (node (lf 88521357631633) (lf 9371954918371161129118) (lf 138548666662936) (lf 88521357631633)) (node (lf 3691421747) (lf 13577312605488510795824) (lf 3691421747) (lf 3691421747))) (node (node (lf 13355835527) (lf 12101460473106039078920) (lf 3416479) (lf 13355835527)) (node (lf 1253401) (lf 1794259) (lf 3490145) (lf 1253401)) (node (lf 11544076420) (lf 1884387) (lf 1490998) (lf 11544076420)) (node (lf 846777897163456660) (lf 2056371) (lf 846777897163456660) (lf 846777897163456660))) (node (node (lf 110510650499205) (lf 7315497029) (lf 3211559) (lf 110510650499205)) (node (lf 87421711769747) (lf 12839492374438441861148) (lf 3408241) (lf 87421711769747)) (node (lf 162730942431240) (lf 1071984270166769830) (lf 138553901154406) (lf 162730942431240)) (node (lf 1548349) (lf 8389615707) (lf 1548349) (lf 1548349))) (node (node (lf 10403111059) (lf 14027448519) (lf 3506485) (lf 10403111059)) (node (lf 88521357615255) (lf 53332689936415) (lf 3441023) (lf 88521357615255)) (node (lf 7449468967) (lf 1957999) (lf 7449468967) (lf 7449468967)) (node (lf 483383) (lf 1153060609606910140) (lf 483383) (lf 483383)))) (node (node (node (lf 11074084997) (lf 1468216364308684806) (lf 17249050865) (lf 11074084997)) (node (lf 87421443301523) (lf 123709085573265) (lf 3490121) (lf 87421443301523)) (node (lf 123705863954577) (lf 12986944728738600517664) (lf 109961632350236) (lf 123705863954577)) (node (lf 12148170899) (lf 8892402629997261095088) (lf 12148170899) (lf 12148170899))) (node (node (lf 1122313) (lf 1044949476249747592) (lf 3383707) (lf 1122313)) (node (lf 10330573015638421454856) (lf 14899888278) (lf 3391845) (lf 10330573015638421454856)) (node (lf 6912663591) (lf 1892455) (lf 138550679928886) (lf 6912663591)) (node (lf 101717107859607) (lf 1024117) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 9887797121271134789636) (lf 14832771277) (lf 3457321) (lf 9887797121271134789636)) (node (lf 981886983952621714) (lf 123709890977949) (lf 3539313) (lf 981886983952621714)) (node (lf 1532079) (lf 16175145161) (lf 1532079) (lf 1532079)) (node (lf 4094074925) (lf 17114833147) (lf 4094074925) (lf 4094074925))) (node (node (lf 29139004497941) (lf 16040714439) (lf 3277117) (lf 29139004497941)) (node (lf 1318945) (lf 123710025195679) (lf 100065222246416) (lf 1318945)) (node (lf 16040452239) (lf 69826438291535) (lf 16040452239) (lf 16040452239)) (node (lf 450591) (lf 2089087) (lf 450591) (lf 450591)))) (node (node (node (lf 4764803079) (lf 13490512007) (lf 1157564759124345056) (lf 4764803079)) (node (lf 10671562903) (lf 132506252353741) (lf 3293515) (lf 10671562903)) (node (lf 1351717) (lf 123710025113761) (lf 131951865233436) (lf 1351717)) (node (lf 11363464594523139899412) (lf 1007735) (lf 11363464594523139899412) (lf 11363464594523139899412))) (node (node (lf 40133852209157) (lf 1695949) (lf 3277079) (lf 40133852209157)) (node (lf 101715631349911) (lf 53332287234073) (lf 3539301) (lf 101715631349911)) (node (lf 127005338427527) (lf 13208400238163494748198) (lf 1835104) (lf 127005338427527)) (node (lf 101167352037526) (lf 7986798647) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 87420906365063) (lf 8707854109071898083468) (lf 3244331) (lf 87420906365063)) (node (lf 103914654638235) (lf 139103322218653) (lf 3187075) (lf 103914654638235)) (node (lf 7315267629) (lf 7584194637) (lf 7315267629) (lf 7315267629)) (node (lf 8389107741) (lf 17114816699) (lf 8389107741) (lf 8389107741))) (node (node (lf 99516339626131) (lf 1712209) (lf 3440961) (lf 99516339626131)) (node (lf 2214830105) (lf 140202833862863) (lf 131951059927056) (lf 2214830105)) (node (lf 7583703085) (lf 140203907735727) (lf 7583703085) (lf 7583703085)) (node (lf 1040415) (lf 141304358985951) (lf 1040415) (lf 1040415))))) (node (node (node (node (lf 9798992004) (lf 5167980613) (lf 140204511707358) (lf 9798992004)) (node (lf 810733704834072708) (lf 62128917192777) (lf 3178821) (lf 810733704834072708)) (node (lf 6509830169) (lf 14966972575) (lf 1245208) (lf 6509830169)) (node (lf 132503030849681) (lf 1144045712428351662) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 11208302727) (lf 40136939708425) (lf 3293443) (lf 11208302727)) (node (lf 10671546503) (lf 132506252353681) (lf 3318163) (lf 10671546503)) (node (lf 303109) (lf 1153045214430625952) (lf 131951999451166) (lf 303109)) (node (lf 846777897163571364) (lf 111830139851395718072385586) (lf 846777897163571364) (lf 846777897163571364))) (node (node (lf 110510650499207) (lf 6241787981) (lf 3490073) (lf 110510650499207)) (node (lf 828750302635262088) (lf 68725987057755) (lf 3539303) (lf 828750302635262088)) (node (lf 162730942447652) (lf 1071984270166999238) (lf 126458870415456) (lf 162730942447652)) (node (lf 101717040857240) (lf 17181769912) (lf 101717040857240) (lf 101717040857240))) (node (node (lf 7674566190327676371080) (lf 6375989319) (lf 3391797) (lf 7674566190327676371080)) (node (lf 8117414157133615890572) (lf 69825498701915) (lf 3441021) (lf 8117414157133615890572)) (node (lf 3288719399) (lf 139104396091597) (lf 3288719399) (lf 3288719399)) (node (lf 139100905906333) (lf 14020088513050138345532) (lf 139100905906333) (lf 139100905906333)))) (node (node (node (lf 2483200005) (lf 13691822212) (lf 17249067249) (lf 2483200005)) (node (lf 17044108140551) (lf 123709085573321) (lf 3211591) (lf 17044108140551)) (node (lf 123705863954589) (lf 1843297) (lf 139648178307096) (lf 123705863954589)) (node (lf 3959857203) (lf 1657386792661942320) (lf 3959857203) (lf 3959857203))) (node (node (lf 11208417415) (lf 128106595147913) (lf 3449251) (lf 11208417415)) (node (lf 10330320810210796666888) (lf 1728659) (lf 3514795) (lf 10330320810210796666888)) (node (lf 1368103) (lf 1603345246266867780) (lf 123157516910646) (lf 1368103)) (node (lf 1499191) (lf 1859795) (lf 1499191) (lf 1499191))) (node (node (lf 110511187370117) (lf 7315628109) (lf 3375401) (lf 110511187370117)) (node (lf 102815008792731) (lf 12839492372788972978204) (lf 3441009) (lf 102815008792731)) (node (lf 385069) (lf 1071983720075411622) (lf 139653412798566) (lf 385069)) (node (lf 4094124085) (lf 8389615675) (lf 4094124085) (lf 4094124085))) (node (node (lf 7748434236364146507923) (lf 14966989007) (lf 3522869) (lf 7748434236364146507923)) (node (lf 720663361889681550) (lf 69825498701855) (lf 3539327) (lf 720663361889681550)) (node (lf 909359) (lf 69826572574823) (lf 909359) (lf 909359)) (node (lf 483359) (lf 1153060609606779068) (lf 483359) (lf 483359)))) (node (node (node (lf 13221568645) (lf 13893181639) (lf 17249050849) (lf 13221568645)) (node (lf 10268893331) (lf 123709085556937) (lf 3162443) (lf 10268893331)) (node (lf 88521223381137) (lf 12986944728738600452128) (lf 1277980) (lf 88521223381137)) (node (lf 12282388627) (lf 9445818464107209818288) (lf 12282388627) (lf 12282388627))) (node (node (lf 1677795335) (lf 1044949476249731208) (lf 3293453) (lf 1677795335)) (node (lf 10330573015638421438472) (lf 14094483606) (lf 3424613) (lf 10330573015638421438472)) (node (lf 6912532487) (lf 61029808136231) (lf 139650191573046) (lf 6912532487)) (node (lf 101167352135846) (lf 8389566517) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 86321394720901) (lf 15906513101) (lf 3506473) (lf 86321394720901)) (node (lf 1286173) (lf 139103053766813) (lf 3539315) (lf 1286173)) (node (lf 12483674284) (lf 131957033582792) (lf 12483674284) (lf 12483674284)) (node (lf 4094074909) (lf 16980599003) (lf 4094074909) (lf 4094074909))) (node (node (lf 29138736029701) (lf 13893165199) (lf 3277119) (lf 29138736029701)) (node (lf 2214846493) (lf 15101321423) (lf 109960827043856) (lf 2214846493)) (node (lf 1450033) (lf 69826438291503) (lf 1450033) (lf 1450033)) (node (lf 1040439) (lf 8523833439) (lf 1040439) (lf 1040439)))) (node (node (node (lf 2617434119) (lf 15503843527) (lf 3195139) (lf 2617434119)) (node (lf 10268893319) (lf 123709085556881) (lf 3342667) (lf 10268893319)) (node (lf 3557138469) (lf 1153045214564942032) (lf 100066161770526) (lf 3557138469)) (node (lf 11363716799950764785700) (lf 974899) (lf 11363716799950764785700) (lf 11363716799950764785700))) (node (node (lf 1677860873) (lf 1794253) (lf 3375385) (lf 1677860873)) (node (lf 720660063086346376) (lf 189122443157576) (lf 3359079) (lf 720660063086346376)) (node (lf 127005875298439) (lf 13208400242012120989734) (lf 1884262) (lf 127005875298439)) (node (lf 100617260679318) (lf 17248886969) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 96217938927759) (lf 1695823) (lf 3260715) (lf 96217938927759)) (node (lf 103914386186381) (lf 139103053652125) (lf 3219847) (lf 103914386186381)) (node (lf 7315365933) (lf 7584194605) (lf 7315365933) (lf 7315365933)) (node (lf 68723570810909) (lf 2072701) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 86321931657349) (lf 53331750412361) (lf 3473729) (lf 86321931657349)) (node (lf 2214830097) (lf 123710025097375) (lf 85772107743256) (lf 2214830097)) (node (lf 401425) (lf 140203773452495) (lf 401425) (lf 401425)) (node (lf 8523309111) (lf 1153061709118554334) (lf 8523309111) (lf 8523309111))))))
set_option maxRecDepth 65536 in
private def p2739497 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ae22184db0955 0x64c0dc4555862a 0x12d627284b48aaf 0xc141594559899a) (w 0x157627584708ab7 0x12a42afc4e509c5 0x18e0ba80628ac3 0x3522b1c3ab07fd)) (q (w 0x35607280e70396 0xad22b2c3d507d5 0x157c2664567813a 0x159620485648ad3) (w 0xfba2b5c4e508f5 0x10241e0456d87aa 0x11a626d84688adf 0x1204256c4af0959))) (q (q (w 0x15ac23345718632 0x15d610d82b68ae7 0xae22bbc3d507d9 0x15ee1848579843a) (w 0x6722bec40d0ad9 0x112a0cec1a50736 0x129c24e41a58862 0xe6e0a8823b08c2)) (q (w 0x118a218c21d000d 0xcca225c1510856 0xc242b34463874a 0x8cc12982348acf) (w 0x15fe272846684a7 0xb7c2c0c36707e5 0x15ce2b982028b07 0x148a2c2c3b1056d)))) (q (q (q (w 0xfca2c3c1190216 0x13ac25f458986b2 0x6ea2c6c4b30b17 0x163419e458f8762) (w 0x16461eb82c28b1b 0x5422c9c2d9063d 0x11a4273446188c2 0x16560ce846987ca)) (q (w 0x4940c085730339 0x165e16583e48ae7 0xaf42ccc21b0a71 0x14602880be8b37) (w 0x10b42338125033d 0x7d4290459d88f6 0x159c1d584068b3f 0x7dc2a245a18612))) (q (q (w 0x141c2cf85a10b47 0x141c0e2852a8b4b 0x141c0e1852c8b4f 0x51a2d2c5a50b53) (w 0x16941e245ab824a 0x166e1a183450b36 0x11422b5c56b09c5 0x51c2d2c46709ca)) (q (w 0x16b60928181033e 0x16be22984db08f9 0xe42234c469033d 0x4740a345b186b6) (w 0x124626d84908b67 0x13c22dac3d507fd 0x136421040418082 0x114a2dbc00108ba))))) (q (q (q (q (w 0x16ee26785b989b6 0xc6c2b0c56107c9 0x16fe1d083308b7b 0xb0a2e0c1930355) (w 0x55a161c0d105ae 0xcca2e1c1e303ce 0x10ac21445c5824a 0x10ae0cc81c68853)) (q (w 0xc6a2e3c3430781 0x158418a45c9850e 0x172e1ee81568ac3 0xedc101856b07c5) (w 0x12bc24a45cd83b2 0x173e1158457092b 0x17460c082870296 0x7641db859d0405))) (q (q (w 0x112621984488b3b 0x22e7c5cf0291 0x2da210c4230842 0x10c2e844238aaa) (w 0x33e06780f08aab 0x69a2e8c3430789 0x10cc22c45d38326 0x11ce219847288b3)) (q (w 0x11ba115c2870455 0x16dc0a844338866 0x16de0e085c088df 0x101a22ec45d02a1) (w 0x8ea2e0c3e10792 0x15ac1f444998932 0x175e0e083c48bab 0x2d2268c4d309a1)))) (q (q (q (w 0x8442aa45d98086 0x119c27284408bb7 0x16aa2eec0b709cb 0x640d445df8302) (w 0x58e0b181a88bc3 0x1114249c4d30925 0xa3427b45e3816e 0x7042e9428d850e)) (q (w 0x10c2f1822a8ba7 0x2dc255831a8bc7 0x179e0e085568bcb 0xf022f4c1d70ae5) (w 0x134c22a45eb882a 0x110a2f6c44508ab 0x17be23e844389b6 0x173a2f8c3d50801))) (q (q (w 0x15542cc45cf824a 0x15042cd812f0422 0x166628385c7082a 0x175a2f9c5ef0169) (w 0x7dc29645f58686 0x103c2a285f50bef 0x86c29c85550a82 0x171c2cd812f0422)) (q (w 0x1dc05b45558a0e 0x176e2ed85388beb 0x8441ca827d0b9d 0x4940a443958a72) (w 0x138c21684510b9f 0xedc097835907c6 0x15141e581d90086 0x114c2e745f9881e)))))) (q (q (q (q (q (w 0x5dc101847d085e 0x41c0ec85f9072a 0x4bc02185db0a82 0x141c2cd83450686) (w 0x150c2e385550a56 0x5de10d85390b32 0xe5621a84710365 0x684217c3a307c9)) (q (w 0x10b6216846709c6 0xf1221ac0430b9d 0x70c2e844538386 0x13ac227446782ee) (w 0x138e2d185a888e3 0xf141e08409015a 0x13ae2a181770686 0x16a2233c4670bed))) (q (q (w 0x119c2a2455583ee 0x16660bf820288cf 0x16722cdc5a90789 0x168429080fb0302) (w 0x2b42a0859b031a 0xd141a18467081e 0xf121a2c4eb02ee 0xd0c233c52b038a)) (q (w 0xd0c1e0834502ee 0xd1622c814682ef 0x171c2a284110a79 0x26c0dc44eb82ee) (w 0xe94198459b8386 0x2da2d0c1a30b3b 0x16a6021814b0bda 0xfea2e3c0430295)))) (q (q (q (w 0x32c1cd45d186de 0x136c27640c98192 0x176e1c081568197 0x174e0c985e10ba5) (w 0x178615682f10565 0x17e605282af056d 0x13de021803f09ed 0xdd61ba83770735)) (q (w 0x133a1bbc3530789 0x133e261838b09b6 0xcea0dcc3b10371 0x27415c44cf899e) (w 0x15662ac838a8bf7 0x12ea25bc4db096d 0xd641f644bb895e 0x32e06584c28bfb))) (q (q (w 0xc922ffc2fb0649 0xc9a300c29305ee 0xb54190460385b6 0x11c425f460585e2) (w 0x14e41aa854088e3 0x181e1ad83e2897f 0x30225cc4d30971 0xf1a009c0c50026)) (q (w 0x2040d643c786a2 0x134e1028332835b 0x18262a0836f0a7d 0x2200c3a90801) (w 0x17c07944298852 0x1836195833a8c17 0x13f20b1c1630355 0x120a307c18102fe))))) (q (q (q (q (w 0xa2c1c84483890a 0x18461e583e4890b 0xf0a25dc4bb088d 0x136c26146138822) (w 0x100c1be85ca8987 0x9ec03144db880a 0x15ee053857a80c7 0x17122e5c1c10ba5)) (q (w 0x109c00045c58772 0x107e20f8000884f 0x542000c4250001 0x117c0a8442588b6) (w 0x116e24b823a82a3 0x8ea22fc49b0475 0x127c11d4497893a 0xe9e26b83a68477))) (q (q (w 0x111a21cc4af0871 0x137422d4447895e 0x107e26f841e88b7 0x1222212c4df0849) (w 0x1324000448989b2 0x54626481508003 0x10da22fc4c908bd 0x129c2454437894e)) (q (w 0x126e25384a48917 0x125a213c4a7084d 0xee42d64497894e 0x127e09285a0893b) (w 0x118e0928463033d 0x12960c8818f08dd 0x129e0ce81a10246 0x6ac0b180150259)))) (q (q (q (w 0x15fc25a8462895f 0x16740cf44638772 0x13a42738433096e 0xedc092835b07c6) (w 0x13261da8606896f 0x12160c2835b0909 0xe4226bc3d50805 0x12e419844d98b76)) (q (w 0x12dc0cf83a108d6 0xe8c1ad81250772 0xaf42e443a3896e 0x640d344b7820e) (w 0x49c243820a8033 0xa04198832f08b6 0xe841e682c9050e 0x134426483e90722))) (q (q (w 0x11ec23f84b50abe 0x6041ad83b50406 0x11ba0d3c107024f 0x8ea22dc131026e) (w 0xada140c281050a 0x4d430642858756 0x12e61748314890f 0x6c605a81b10295)) (q (w 0xfe61c783f90631 0xb0a26ec1810405 0xb0e1eb8303055a 0x65415780a300dd) (w 0x6c2037c07d019a 0xfe203ec4590892 0x10f20d8c4b109aa 0x135a000c0930002))))))) (q (q (q (q (q (q (w 0x54423a43f98612 0xc2415941e183c2 0x96e12d83ee887b 0xcac1b783bb0671) (w 0x137e053857888eb 0x1232273c3cf07c9 0x442bcc20b0852 0x168620585b48b3b)) (q (w 0x139a2d6c15b07d1 0x8419e41d183a2 0x99c135833889cf 0x139e00f84e684cf) (w 0xcba2dac3090805 0x9941fd432f849e 0x5222ddc2eb0632 0x5742d6400f801e))) (q (q (w 0x17262f6814c8b5b 0xe842dd45d3816e 0x181e05481be8b77 0x2d230ac12103c1) (w 0x5ec23046178956 0x11dc100461982f2 0x87405582b68403 0x186e1de848688ef)) (q (w 0x8a230ec4710295 0xaec21082110412 0x8a6044808d0122 0xcac24382690679) (w 0x179a134c135077a 0x10c29c461f8152 0x188e20a83c28c43 0x151225dc4bb016d)))) (q (q (q (w 0x189e290862583fa 0xf0a314c1c10785 0x7040fe8545081e 0x187e296861f0a42) (w 0x112424a82290169 0xef424384c7098a 0xeac0ac853f08ba 0x100c26d836d06f2)) (q (w 0x103c0f681f3080a 0xbac17384968453 0x14e411485a285d7 0x1482114c61f0c42) (w 0x7d424bc5450612 0xd441e0462b83ee 0x187a317c40f0c5b 0xcf2114c2290c56))) (q (q (w 0xcac1de81350c3a 0x187e15e85388c3b 0x10242bb42298452 0x17b62f680b48aef) (w 0x155c09780890296 0x6040e08193036e 0x155a0a5c5410a5a 0x18840a545578152)) (q (w 0x102426b414b8452 0x13542d885428c57 0x7dc2a2807d0c56 0x18842a082870302) (w 0x16c6114814b0a72 0x154418481f50a4d 0x16c4114814b03ee 0xc6403e84b08453))))) (q (q (q (q (w 0xb9411482870302 0x52c31085390b62 0x88415b407d8c3e 0x1f6083807c8297) (w 0x69a10bc2170485 0x7d429641a783ba 0x16c629081c10453 0x69e29a81a70a65)) (q (w 0x8de14d820d046d 0x38c07380d105c2 0x1c026808500ae 0x144c0e6810d00de) (w 0x14cc27a81a7024e 0x150202bc30f0a6a 0xdc4267406f881e 0x8ec19583bd026a))) (q (q (w 0xd6c16482c70a7e 0xdb42af85c081a3 0x4d419e84cf0982 0xd6c1da832b077a) (w 0x112c06840e38a7e 0x60409381db01c6 0x1852071c1ed03e6 0x80c0a381ed03e6)) (q (w 0xcf4263848308b2 0x153419583bd026a 0xacc108821b01c6 0x38e0c083090332) (w 0x86c1a583810281 0xe74243853e81cf 0x112c07380d107c2 0x157c2c5820303b6)))) (q (q (q (w 0x135426684cb0906 0x7cc203836d0716 0xd6c1da818103da 0x120c0f0820281a3) (w 0x121c26784c706be 0x153419583bd026a 0x7cc203836d01ce 0xebc068818103da)) (q (w 0xc240cc80e30756 0x175410140e78af6 0xefc0e080e6834f 0xefc02b806f0812) (w 0x103c2bd84090382 0x80a02bc07d0b62 0x7740d340e78ad6 0x150c1da835b0596))) (q (q (w 0x15c03781a78302 0x70429640578812 0x786051800680df 0xd2c1a381730281) (w 0x8de02682368283 0x1ba170c2ad0485 0x8c202bc0570b46 0x149200bc235002e)) (q (w 0x83c118439d83ea 0x8a61148520841f 0x15021f0c40f0b45 0xebc1d5854301a2) (w 0x14fa068c2b30812 0x84410d803f0c3a 0x5fc184857b01a2 0x16c403783e10b46)))))) (q (q (q (q (q (w 0x1f40e083bf00ae 0x3460fa852880af 0x172a1f0c1810a81 0x150c0038127039a) (w 0x10241aa85410156 0x1f42f383c50bf2 0x16e42d940ab80ae 0x80c042847d0b6e)) (q (w 0x54c2e581cd03d6 0x2940978143000e 0xff41ee82b5036e 0x21620481930766) (w 0x212052c2b10371 0x874052832d07c2 0xf141a983550156 0x189a042c07d00ae))) (q (q (w 0x21602b80850aae 0x640d440a58452 0x150409385428033 0xabc0038019039a) (w 0x69c07140198762 0x150429684090157 0xf1404280a506aa 0xd5400c807d00ae)) (q (w 0x15ec2048057078a 0x14b200cc07d014a 0x21400c80578b46 0x2161c185f08033) (w 0x135a052c25b0aed 0x1bc1e140e3860a 0x2ac2cf406f8032 0x641e083550a82)))) (q (q (q (w 0x167a03ec06f00fa 0x6403e83ab0b6a 0x294121407d80de 0x167c03740ab8602) (w 0x6600c807d07f2 0x1ba03ec1cd0bf9 0x1a00cc0190b46 0x41c00c406f855e)) (q (w 0x61c02f80688033 0x49e20783c080d3 0x8520d3c2670631 0x98419c40238046) (w 0x69e0d381b784ca 0xd220f5c2ed0631 0x8561fa834709d6 0xd0410ec2750445))) (q (q (w 0x414144831884b7 0x9861478324820b 0x105c1e1426585fe 0x13c04180c684cf) (w 0xbfe20c83ea8563 0x31a196c25b07fd 0x163c15b43b38096 0xd041c143dd8142)) (q (w 0x9cc111427584ea 0x9ce15782b7056a 0x11408880990189 0x30401280c6808b) (w 0x26604e80c0804b 0x31e0d581630259 0x4b61a381770691 0x8c20b1c3bb0ba1))))) (q (q (q (q (w 0xcac19842318436 0x76c2d682028693 0xe8e0ec83a287c3 0x1012151c2a3063d) (w 0x86c11943f585fa 0xdec18584048467 0x5e00b820e8617 0xc82107c3450979)) (q (w 0xd1608782dd05f6 0x12f21fec1c50785 0x44402844878866 0x49e1aa812680a3) (w 0xf02265c3530781 0x120c25e44cf8822 0x144e20d83c089d7 0xc615980310569))) (q (q (w 0xadc15c826f05c1 0x9c017823504a6 0x94e0878320846b 0xc2170c0f90629) (w 0xbe418f45578756 0x163e17885908af7 0xd2a2c8c181071d 0xd4c10d8141046a)) (q (w 0x8d615682b48283 0xf0a024c0490189 0xa41ee45ad8812 0x8fc1864027804e) (w 0x8fe25780c28053 0xc3603d8083000d 0xae415a822100dd 0x1e403f800680df)))) (q (q (q (w 0x42407d84f287bb 0xb4c156858e895f 0x163e14b824289e7 0x12940d045b1851e) (w 0xf2c0ef8596894b 0x5d413d838283bf 0x156128805482eb 0xf02128c0a10bcd)) (q (w 0xa2418d427b882e 0xe0e0e685888513 0x131a2c4c1c304cd 0x9bc19345978866) (w 0xf1e20783c68b67 0xfca153c2a70bfd 0x32c0b145b786d2 0x1600282728197))) (q (q (w 0x412052c3d50149 0xedc0ef4105857a 0x77e1dc849e82c7 0x1712052c4090149) (w 0x10428242738656 0x139c237404189ee 0x67c0b481c900d6 0x10cc0d981470346)) (q (w 0xef40c6847308b2 0x56c0cf4473826a 0x11642198473028e 0x186a239c135031a) (w 0x1ac213416f82de 0xccc0d9801109ce 0x15fc25a855d0346 0x6341dc8451089e)))))))) (q (q (q (q (q (q (q (w 0x4d409283bd0656 0x11cc00481a280d7 0x82a0d9c18d0866 0xcc40058227049a) (w 0x5240d984bd0666 0xee4230848b00d6 0xcac1de8135067a 0xe9a005c12502de)) (q (w 0x82a035c3d30556 0x5be12684990912 0x2c0b7806b0af1 0xcc4113824d02ba) (w 0xee40d984bd0666 0x52400e814704d2 0xcac1de8135067a 0x1ae09581a2803b))) (q (q (w 0xde09b80370291 0xee40d184870665 0x57604183b28257 0x25e04b807b0181) (w 0xd3a0b7c5bf0991 0x16cc19041b38bb6 0x59c0b6838e844f 0x93625a81de82db)) (q (w 0x9a614f82950485 0xa5618c82470629 0x150214fc27f0735 0x128a155c543082a) (w 0x84c19e433388be 0xcf609281a28427 0x90a1a7c287071d 0x145a1d3c2df05ae)))) (q (q (q (w 0x5540f443b380ea 0x4940a6415382a6 0x7a61b1839a82ab 0x67c0ff815f0015) (w 0x113c2c5857f031a 0x49422884b50662 0x83c19841ff8656 0x51e0ff8146841f)) (q (w 0x6340a685a5033d 0x112a0ffc3b9024a 0x51a1b1c1cf03aa 0x51e09a81250772) (w 0xf4e0c7819108b5 0x88a22fc1c30785 0xdcc1cd40338066 0x66e0cd820288e7))) (q (q (w 0x11c62d584710c19 0x67a0a3c181028d 0x15fc244c1250772 0x16bc0a6448b88f6) (w 0xb4111449f8406 0x67e0c7819e805b 0xa0c116824b0635 0x81c197831a845b)) (q (w 0x7c4230432f8506 0x4bc19f44a383f6 0x9ac131838e89ef 0xe3e20684d684d7) (w 0xae01581710285 0x4ea0b8c36507c5 0x5260a4814d02ce 0xf8a01fc03f0299))))) (q (q (q (q (w 0x75c0ce43e3879e 0x76c0b84505824a 0x4fe09f834a82e3 0x522004c009001d) (w 0xb7428a400f889a 0x74c0cf41498a76 0x7bc0fc845c833f 0x1176089851083a7)) (q (w 0x118219fc135067d 0x14622aec1cf03aa 0x3c222ec58708ba 0x55a04ac095019a) (w 0x10242b640cd819e 0x3c60848288819f 0x13520d6c1e50359 0xd840f442898906))) (q (q (w 0xb5416d824283d3 0x94e16e82528adb 0x15e616982d90485 0x5d60798175080d) (w 0x11ba0e9c42103a5 0x720f6c1ed03e6 0x12f425984590b16 0x63419581250662)) (q (w 0xcc6268834e83e7 0x77a059c5c90165 0x6720efc19d0706 0xdf42f8434f89ca) (w 0xb5c1f8437d8b86 0x7c41ba438387ae 0xe042e1446f87f6 0x13341c544b38be2)))) (q (q (q (w 0x15662ac83488b0f 0x2122d5c1070bc5 0xdc4239408581c6 0x11ce2b8820286e3) (w 0x1aa2b8c0fd0ae5 0xef419f406b8772 0xdf6205837c867f 0x11ba00ec1250039)) (q (w 0xee40f9446f8776 0x16ce20b84ca83e7 0x762c584550039 0x3321d6c3ad037d) (w 0xe5421f40cd8c16 0x98617e8260872b 0xc8a17ec04b017d 0x10543164323821e))) (q (q (w 0x15fc25a81de887f 0x15fc12641df824a 0x4ea2c3c587049b 0x5ac212844d0036) (w 0x80200dc1cf03aa 0x5f4251413b82a2 0x5ae16e851682a3 0x15720a8c1510405)) (q (w 0x53e2518151029e 0x3a0a8c3b90679 0x66c0a6400f883e 0x80c0f886188337) (w 0x7561be8582839f 0x66e24184590335 0x806143818108e5 0x67202ec05d00cd)))))) (q (q (q (q (q (w 0x2a033c14d0b4a 0x6442ce433d8b16 0x5841cb441f833a 0x240a8416186d2) (w 0xd2425e84590866 0x6341dc812503e6 0x1f42444009826a 0x2da03ec18d0012)) (q (w 0x75c03a81f3869e 0xda6243819c869f 0xd3a147c28f063d 0x5321a7c0fd024a) (w 0x55a020c60f0082 0x1c40ce4187830e 0xb3e19982ce889b 0x494244841f08c5))) (q (q (w 0x107e01d85f48667 0x90a0b2c16502ad 0xfa148c2910532 0x242a7403f8306) (w 0x75c24582028533 0xbe415944638202 0xe3e17c838e88e7 0xc5a243c353068d)) (q (w 0x60423142818502 0x122e1ad838a862f 0x1b40e580dd01a5 0xa241c640d381da) (w 0x8d406983ee81bb 0x13cc169832107ae 0x173c0b3814c81a7 0xa3a076c1250086)))) (q (q (q (w 0x9b4121416785ee 0x34e17880d28397 0xa3e1f3839907d1 0x41c0bd81db093d) (w 0xe361d882b285a7 0x18b2153c115054d 0xe8c2a043998836 0xf1c1f3c54307af)) (q (w 0x70c128852b0b5a 0x166c2908625078f 0x3d42f48540893f 0x70c229801306a2) (w 0x35c04382510a56 0x127c0cb807104a2 0x127c1d8814a810f 0x21e043851707ba))) (q (q (w 0x15121eec3a30a85 0x16b41ee43c7878e 0x70c128852b0a8a 0x14840fe83510a82) (w 0x70c1e280870136 0x75c0858516810f 0x11fc0fe82030a42 0xd407a814d08aa)) (q (w 0x21c0e180c30182 0x14ac0c083c7024a 0x2841a8854104a2 0xaac1e1408788a6) (w 0x117a04dc3890386 0x9c00343c78836 0x58a013c013018a 0x13e428b817f01ce))))) (q (q (q (q (w 0x9c07a81110216 0x140ec81fd0a42 0xf1420783550a8a 0x26c29581c30786) (w 0x21c05083c70a7a 0x4bc238402784a2 0x18240c083bb037a 0x70c2a185ad0a8a)) (q (w 0x21c29f82510a56 0x14ac1d180270a82 0x284013854104a2 0x21e0818598804f) (w 0xeac1bd82230575 0xc4a04dc403080a 0x8c19c40a185da 0x6042e940238676))) (q (q (w 0x7423540c5820e 0x122a00ec18d08ca 0x58e0c084c90ad2 0xbcc128c3db0805) (w 0x61408182028627 0x33605480cc878f 0xd2c1a381730709 0xc6178803082e7)) (q (w 0x89c19382f30b1d 0x172113c4110642 0x15ac26e4047808e 0x1760ee80fd051e) (w 0x5e1a98219002d 0x15fc2af842f0911 0xa3e08485988433 0xc6a179c5ed0299)))) (q (q (q (w 0x83a1a3c2830592 0x8d2107c1350656 0xe5405a43038606 0x2d209cc0390272) (w 0x173a00fc039003e 0x4aa1a5c0430bda 0x42c04a412b8656 0x77407f8202812b)) (q (w 0x4ae092812a81ff 0xa4e149841b063d 0x16321c2c2bd0bb1 0xe561958273026a) (w 0x12241ca82090039 0x17aa00ec3bd031a 0xbe4201439586aa 0x11cc12d840487b7))) (q (q (w 0x132c1ed83ab0aae 0x5a12dc2f90822 0x121c0b9823d04e2 0xc642558384802f) (w 0xf6e03f80be82e7 0x4bc1088585037d 0x1a2097c33b0672 0x29c0f042a18542)) (q (w 0x100409640a780de 0xf0413a82b283c3 0xaea13ac4030756 0xe421043398152) (w 0x158c2ad4039807a 0x9b6138826d0803 0x142138c36d080d 0x8f40144051813a))))))) (q (q (q (q (q (q (w 0x83402d825c8053 0xdec18285a080b7 0x33608680cc86f7 0xb82174c2e90735) (w 0x9fc0f542e185de 0x11e14d804683d7 0xec410884f70c0d 0xa6e05482b50572)) (q (w 0x74e045808f03a5 0x8e616882390599 0x137209fc221027d 0x104431442cd8be6) (w 0x5a4124839a85a3 0xf840e8820307d2 0x74612d84ce82d3 0xc5418c82c7053d))) (q (q (w 0xab40184249852a 0x96e182826c8063 0x16aa136c3050801 0xed410c4295857a) (w 0x5ce15e81728433 0xcca09cc0910271 0xbd4191429f8afe 0xb041f242ad85aa)) (q (w 0xedc0d042c1879a 0x16402342d5831a 0xbe42068320808f 0xc9c302826885df) (w 0x153a17ac11b05ba 0x384292857d03fa 0x1492070c2dd021e 0xc8e2a7831983fa)))) (q (q (q (w 0x38419082ef05f6 0x12070c41705ba 0xc7406a80e500da 0x88c159400585f6) (w 0xfac1d580050aae 0xb7412b8259052e 0x1611e841701a6 0xc7c08782f90645)) (q (w 0x1b620b82dd064e 0xbdc2a782530631 0x1b4002824304b6 0x16070841701a6) (w 0x155c15982970445 0x1b61d5823d063e 0x14aa06ac1f70aa5 0xd5428940e187fa))) (q (q (w 0xc8412a832481cb 0x13e02783da84a7 0x78203dc07b000d 0x10a20f0c40f06f2) (w 0x27c02442558246 0x27e0c981ba8093 0x64e15e80430845 0x8c207fc18501fd)) (q (w 0x4c419d418586a6 0x13ac26e41bb86e6 0x61e0c481868463 0xcb20c4c10f0c05) (w 0x6e415b4257877e 0x5ec07381708373 0xbf2073c3b503b6 0x9dc016417180fe))))) (q (q (q (q (w 0x76e20c8592805b 0x57c06c800d00a9 0x15603d80c6801b 0x8d203dc30104a1) (w 0x12400340c78602 0x59a024c2b1012e 0x36611e824105c6 0xa8a0afc3b30a55)) (q (w 0xb2c28b416785e2 0x37606e8202846b 0x73e0fd855d039d 0x34a11ec0270a0d) (w 0x136401f40d3882e 0x87c13641838306 0xe8c295425186fe 0x96e11e852c84b3))) (q (q (w 0x2a415c8343013d 0x7f4290409f85f6 0x175c04f862684db 0x704309852d0382) (w 0xc9a04fc2590a5a 0x1144020811b04d2 0x52428a81df01a6 0x1060928417061e)) (q (w 0x6040ef845102a9 0x105c020804302d6 0x60c21b800c8083 0xa2c1e38065039e) (w 0x13e421c847f0206 0x55417a845708aa 0x7440c080430a8a 0x494020815f0a72)))) (q (q (q (w 0x16cc2c4852b082e 0x27c2a1852d047a 0x1060e08266801b 0x27c2a1852d001a) (w 0x35c0af8570801b 0x14ac0eb823d0a56 0x150c296800d0082 0x532006c541013e)) (q (w 0x114426e85df0036 0x6e0c0812508f6 0x5e1a9821b002d 0x6d412182790699) (w 0x90a020c2b70566 0xefc16f8041043e 0xea41d783ed07e2 0x10c06240418706))) (q (q (w 0x10400b8539057a 0x9340e683590aee 0xcd4092801b0ae6 0x150429681c10a56) (w 0xffa020c25b020e 0xaa2032c30506fe 0x2a4026826f0052 0x6142fc82b3000e)) (q (w 0x86c23b85750466 0x6c2014c3af06a6 0xa1c15e80430336 0x134a026c181020e) (w 0x14e400b80290652 0x4941dc8545009a 0xb5c0328242802f 0xf5425980a507de)))))) (q (q (q (q (q (w 0x6c25a80170812 0x14ac00683350082 0x41c2a0852d0382 0xd642bb401784b6) (w 0x17a428b401b839a 0x1504083801702be 0x96c29681c10a56 0x7041f3852a802f)) (q (w 0x6e200bc52d002e 0x5c29681bd02ee 0x1062ee81508053 0xbca026c0190a55) (w 0x10c15e81070302 0x14ac29c8089024a 0xa412d85410032 0x5ba00bc01706ee))) (q (q (w 0xd6c1da84b50abe 0x75c03a85708053 0x3400b853c80cb 0x5e29e8399001b) (w 0x7ec124822d05d5 0x10c08382d3039e 0x27e316800c8113 0xe6c12482ed0275)) (q (w 0xb2416380ed0112 0x124c24084b1033e 0x11242bf821908aa 0xedc2208445088e) (w 0x10c169810703b2 0x173c00f800e818b 0x8340c2400f8086 0x1104228800e803f)))) (q (q (q (w 0x11fc04440ed824a 0x115c22a8495095a 0x15fc0cf80c5001e 0x7cc039807701da) (w 0x10c15e8107024a 0x6429581d9076e 0x14b411e8017066a 0x10542a1400f8a72)) (q (w 0x3e007800d013e 0x90c1c9801f000d 0xebc183812d027e 0x2a42ba83030572) (w 0x86c2fc81fd0a42 0x27c296801706a2 0x103c2a2800f001a 0x29a006c00d013e))) (q (q (w 0x7dc006400f8612 0xdb41e48162802f 0x3200fc4050806 0xdfc1fa40898b46) (w 0x3fc1448484813f 0x7e00f8526814f 0x7c08982530485 0xbe4315854303b2)) (q (w 0x27c0fa83fd0a56 0x3420883130c5e 0xe8c1fc8542803f 0x18bc1fe85490a56) (w 0x7c00681f50a46 0xf7204fc5070112 0x3b620785490812 0x156003819500a9))))) (q (q (q (q (w 0x117408880a709f5 0x20404c40ff8a46 0x14ec2a480a70a32 0x57402280548133) (w 0x14ec07f809909f6 0x3b429581c506ee 0x102420785430a92 0x7c0fa8523013e)) (q (w 0x7e283800d0112 0xec40378083047d 0x7dc0f08544808b 0x1561a8801f001a) (w 0x2040ae8025000d 0x12bc12c81c5012e 0x3d428085270a22 0x168a012c01f0202))) (q (q (w 0x206006806f801e 0x132c1d7843d0839 0x340d781410436 0x20e1ef801f061e) (w 0xff4009800f0839 0x964283809d038a 0x3d41ef801f061e 0x2740b8806e801f)) (q (w 0x3c285851d09fa 0x3d40808109004a 0x112007c01f001a 0xff420e85670612) (w 0xf7c00f830f038a 0xd042034013813a 0xae42b383ab078a 0x372012c09d0612)))) (q (q (q (w 0x4440c0828d06b6 0x11ec26e404583b2 0x2fc03881a10afe 0x11407980630096) (w 0x7c1df821506da 0x764006818d013a 0xebc1848003076e 0x95c1e040458ace)) (q (w 0xc2958025008a 0xc2415c85670756 0x150404085a3013a 0x148400680830026) (w 0x340fa8507001e 0x3e2a1800380aa 0x541d8814b00a5 0x30406181a9022e))) (q (q (w 0x4e0e281e5035a 0x79c0f1813d0365 0x90c1d780a50b86 0x5606382210296) (w 0x31c05282510485 0x7d400640258812 0x10fc2a040458a42 0x942a2404b801e)) (q (w 0x6040ff81cd03ee 0x2fc29580350096 0x11404e810b0026 0x168a009c00f001a) (w 0x3407080258812 0x63418b8516806b 0x7c007800d006a 0x1a009c0130096))))))))) (q (q (q (q (q (q (q (w 0x2ec03c807f002a 0x145c20482510b5a 0x1024070818d08c6 0x340c080170a8a) (w 0x7c0258013001e 0xc240fa85008027 0x7dc2a2840909ae 0x4c001850d001a)) (q (w 0xd4c2b785a28007 0xe006800f0006 0x14ac00180190a79 0x10141c08274801f) (w 0xb6c02e85168027 0x56162824306b6 0x168c20882f90025 0x222007c00f001a))) (q (q (w 0x3e007862d081e 0x4e1ea84090155 0xf42fa84e500d5 0x7e02180408033) (w 0xd2a00cc0770031 0xdda01ac0910266 0x71c1e1403d838e 0xc056800d035e)) (q (w 0x34012800f0332 0x340d7803c804b 0xc0078199015a 0x960128542807b) (w 0xd403982d303d9 0x64021801f024a 0x14e401ac18d020e 0x3c001800d0c3e)))) (q (q (q (w 0x1512001c025007a 0xc29e801703a2 0x3601c80b48007 0x3e05884e505a9) (w 0x104411382610ad9 0xe441238370802f 0xf2c2e640258716 0xabc05182b48073)) (q (w 0xd7c0948558807b 0xb040b4404182fa 0x12e17b8292808b 0x136a029c29d03b5) (w 0xedc21640558612 0x1ae2f3852a80c7 0x14aa037c40f0615 0xc3429540718356))) (q (q (w 0x1fe0cc815280f3 0x14aa040c2d10a55 0xc29f40498092 0xcac1b780228107) (w 0x22619e844e8047 0x1502048c38f0a85 0xbe406c831f002a 0x104418985b107be)) (q (w 0x14c200ac5070122 0x2041144097873a 0x5400b810f07ae 0xc242fd40158122) (w 0x246125820a802f 0x1c203ec59700f9 0x1c61c682b9017a 0x129204cc40f01c1))))) (q (q (q (q (w 0x47c09183a50376 0x137204fc19d0342 0xc411140a3839a 0x1b40e540318bc2) (w 0x1b61d582b3063e 0xc600182410061 0x11613181d90089 0x141a052c2d90b01)) (q (w 0x1fc1f740a78766 0x11d2042c3d5010a 0x109c0e740ab8196 0x7ac17440b5883e) (w 0x116c10940bb8492 0x63c0c88123013e 0x6840ce839f074a 0x2f611a8542813f))) (q (q (w 0x2fe03b803b03e5 0x112422c80370169 0xcc422240c18906 0xa542d480b7066e) (w 0x31e08381810086 0x112a033c12500cd 0xd8c10181f102f6 0x2a403540cb83f6)) (q (w 0x29620c80a480d7 0x141a06cc4130af5 0x104418940dd8c3e 0x11e086804681c3) (w 0x102076c3b7033d 0xaf406340418772 0x3fe1de8138818f 0x17c201ac2bd0069)))) (q (q (q (w 0xb1c25c41018816 0x2be27380ae8213 0x1482088c40b03a9 0x6440d1411385f6) (w 0x9c419f411780e6 0xc1ab411b8b16 0x3dc06480da8247 0xf3409080248193)) (q (w 0x1324014805d07c6 0x157c0c083b506b6 0x137423f84d108f6 0x188a012c1dd01fa) (w 0x95411d40298856 0x1760f4836101da 0xe1c0b0818b072d 0x3b62db84da81b7))) (q (q (w 0x3de14e836b072d 0xeac2ab821d0565 0x282090c403080a 0xd9c12140a184fe) (w 0xc0416b80ec8253 0xdec088837d0486 0x84408d40ed8816 0x44615a82b90756)) (q (w 0x46e26e80f502e9 0x2ea096c1d908d1 0xbc15d40bb83de 0xa84121402f8066) (w 0x334077830701be 0x2a42e181e700be 0x3ca019c2c3021a 0x4340548061060e)))))) (q (q (q (q (q (w 0xc44065823a80bf 0x69a030c2e70506 0x12c426384ef0b76 0xc0409440cd8776) (w 0x37e1bd85650c56 0x37c00184090109 0x5b4039805c810b 0x2dc1c8826b0042)) (q (w 0x110c268822b0b8e 0x11fc2bf84910b72 0x1374100847b08fa 0x7640c08287059a) (w 0x74a010c1070086 0xbb42248173083e 0x2ec1cd84b104fe 0x1760f781f9020e))) (q (q (w 0x9ca05dc11f05a5 0x172077c12506d2 0x187c29080430176 0xbc1d6405d8a72) (w 0x1bc201809b0756 0xbe20780030152 0x125c01780350a59 0x842a080e90a8a)) (q (w 0x8616385390c3e 0x406084c709cd 0x7cc05f838500e6 0xeec092832b018a) (w 0x187c021802103ee 0x17407480830a72 0x41c16482c703b2 0x8609385408003)))) (q (q (q (w 0x7f42a280358746 0x13b4261812e80bb 0x39c237837500df 0x7c41dd83cb0656) (w 0x14b4054810705ca 0x5fc01c409b83ee 0xa4402d84f906b2 0xae40038217046e)) (q (w 0xd5404d84df007a 0x14b4054830307ae 0x148401a854503ee 0x405e808300ba) (w 0xb2416383df020e 0x7429c4001858a 0x13c218401d8422 0x27400b8095003a))) (q (q (w 0x7d429084970216 0x8f429681f70a8a 0x405e80830a0e 0x12c2000c3df03b2) (w 0x112405a40178336 0x8c41a4401d8906 0x73407d81250772 0x18ac0678359092e)) (q (w 0xd62a085450aca 0x7c4020845b08e1 0xe61b783bb0302 0x14b411e807700e6) (w 0x150c2a08035028e 0xf60418001058a 0xa1417582110155 0x4c41f8855d0792))))) (q (q (q (q (w 0x11c40e68359049e 0xeec16285730b0e 0x8f405481070302 0x51c0fe852d0a42) (w 0x150c01a85410c12 0x401e8003058a 0x37c2a240358106 0xcc27c403d8a86)) (q (w 0xd6417383f3020a 0x3341978349059e 0x14b429084b1097a 0x1cc0fb81fd0182) (w 0xb1428380dd020e 0x49429c854301ae 0xf0a027c32b0772 0xf402780ad0aaa))) (q (q (w 0x150c1c482ab072a 0xe5430f404f858a 0x10c048812a80b7 0x2d420f80b70322) (w 0xdc065848d00b6 0x110423d8125020e 0x150c20a81df08a2 0x20c01a803d009e)) (q (w 0x13e28382c50002 0xf402780270bed 0x13e0008035058a 0x14e406e8043069d) (w 0x150c1ca85070a2e 0x214271862280b7 0x13c02d8543015a 0x601a8001058a)))) (q (q (q (w 0x44a017c309005d 0x90c029803583fa 0xf429e80310096 0x151a01ec39507be) (w 0x16bc0a7404f800a 0xe3c081803f0a8a 0x141c20b82f509f2 0xfe09285410a7a)) (q (w 0x4640a382ef0a89 0x9c2a0853d0a5a 0xf4001804f007e 0xb141ef82390936) (w 0xc201ec0d70002 0x1892018c41b02ce 0xa740c4852101b2 0x12c20d80310486))) (q (q (w 0x1b4201403f8a7a 0x13e20880e105f2 0xf42a1803f07ad 0x28a01ec001058a) (w 0x1b426a83ef0906 0xc7c07a827d0b22 0x65c303403f8642 0x11c0348143000e)) (q (w 0x4341218059046e 0x2a418182a500be 0x13a003c3550006 0xf640b240478006) (w 0x81417f807f04ba 0x3bc1b3829d014a 0xecc069804b0486 0xd401f404f8a0e))))))) (q (q (q (q (q (q (w 0xc02785410c12 0x34c20b80850a8a 0x20c29e851703ae 0xd42a2403f8a86) (w 0x90c14e80d9063e 0x13e025841b0062 0x162c089829b0a41 0xeec30481fd0a5a)) (q (w 0x13742a281f708f2 0xc0278541008e 0x145c28380fd03b2 0xfe01f80830a7a) (w 0x55c1c3818701ed 0xbfc03f80db07b2 0x90c1b3829d014a 0x105c04280030096))) (q (q (w 0xb1401f404f81a6 0xc7a01ec03d0002 0xc4121829d006a 0x14b2018c04b0836) (w 0x15040a38035804e 0x14f4001853f0062 0xf429e80470a8a 0x12ea000c001058a)) (q (w 0x9ea018c2730086 0x11418d403d8246 0x157c24084b1062a 0xedc22084470892) (w 0x1264075800c807f 0xc541a380a10212 0xb82006c107007e 0x182022c0f90c2e)))) (q (q (q (w 0x1584274827f0906 0xedc1e586110b7a 0x23c00e404783b2 0x41c17080450962) (w 0xec401581be803b 0xae079802d0672 0x5a016c5ef00c1 0x41c25b80c70302)) (q (w 0xc2a080430a7e 0x1161ab856e802f 0x14e400080170a0d 0x47c219809e802f) (w 0xf942ca84c109d2 0x12e1db83cb00c6 0xf600b803d0a79 0xecc054810f0055))) (q (q (w 0x7f402585210226 0xc29f85f703b2 0xf42a185410a8a 0x141c00b80010a7a) (w 0xc022402b8a72 0x5e00b853c807b 0xc17c84110241 0x153a00bc02b002e)) (q (w 0x1512015c00303ee 0xae01a802b028e 0x9c2994045802e 0x5c022855103ee) (w 0x46c0ec8542808b 0xc241d5811108f2 0x7d4290809d0ace 0xd4001803d0a7e))))) (q (q (q (q (w 0x5e00b80450a82 0x177c24e81c90111 0x154414c813506be 0xc0fb818d0a9e) (w 0x12b40658280807b 0x4bc26384c50906 0xeec1d083d107ee 0x1bc1fd404586de)) (q (w 0x148417580a9008a 0x11c41ae813108c2 0xcac0f885590082 0xeec08381250772) (w 0x141c0c081fd06de 0x150401e852d0106 0x146a022c5450002 0x162a3800500ca))) (q (q (w 0x133401181b70b21 0xcac1b783bb0982 0x24c15f80b28047 0xe40fe80110076) (w 0x15fc25a811704e6 0x10ec24784a10046 0x11c40988137084a 0x4941dc81f10082)) (q (w 0xc00283bb06de 0x1140c0803d044a 0x150428383dd002e 0xdc29f40058a8a) (w 0x11f4092829f0b72 0x41c00184dd08f6 0x4c12281cd097e 0x1ec07184d70486)))) (q (q (q (w 0xf9c11284090ade 0x441c7853c8023 0x542a4401387ba 0x1428380110026) (w 0x15040158005802e 0x70c2da80968023 0x15342d683d50812 0x4e001854b0746)) (q (w 0xc24088844f0bbd 0x560098135013a 0x2424e801b0a51 0x4d40fa80150746) (w 0x4e01a8013031a 0x2e26083cf0015 0x76410c812d06ca 0x440098540802b))) (q (q (w 0x115421a4005800a 0x8240ad844507a6 0x7cc2e980b7003e 0x3e402181250062) (w 0xb405b40118a42 0x10c15e81070326 0x10c08385e504fe 0x41c02385428027)) (q (w 0x6e0148004802f 0xcc02f83a707e5 0x3c41a484f906b2 0x148406084b1097a) (w 0x1cc00e81250772 0x10c08380130766 0x4001801b0a7e 0x14e4002841501ba)))))) (q (q (q (q (q (w 0x4c00b85388027 0x4e2a280dd0002 0x5e28b834504d9 0x69408a80c90a41) (w 0x11b412f860109f2 0x81c0bc817b02fe 0x3bc03385050af2 0x35c0eb8075009e)) (q (w 0x10c29e853f002e 0x5e29c84150006 0x106c27c82a70a41 0x120c04381fd0a7a) (w 0xedc0ec861109d2 0x4c2a280170a86 0x13fa009c001000a 0x141a00bc0a70a0a))) (q (q (w 0x2340f640138026 0x7b2007c1d9001e 0x150c00c800f00e6 0x3e083818d01fe) (w 0x167c007815900a9 0x3e29c80dd0a5a 0x2c4254808b0019 0x41c01f81d900c6)) (q (w 0x66c0f786188033 0x3404784b1084e 0xfc03b8073070a 0x41c2a185210032) (w 0x4429f400d8086 0xbc07680a70a72 0x4c06e80030036 0xbc0064011800a)))) (q (q (q (w 0x4429c853f001e 0x4c207800301ba 0x482006c001000a 0x3429e800f85f2) (w 0x14009840f0006 0xe542a1400d8a0e 0x5141d280ae8023 0x29c2ca81a1094e)) (q (w 0x80c27c817b000e 0x1124219858b010e 0x13a427081fb0906 0x151430883cb0776) (w 0x41c00883b703b2 0x168c29680030a7e 0x39429e40118c4e 0x1400680010022))) (q (q (w 0x13c400380168023 0x14040fb8503051e 0x13a4219848303fa 0xf2c0ec83b707ca) (w 0x1e1ca850d0a1e 0x4400380e50a11 0x49c002800d0002 0x15a003c005001a)) (q (w 0x1f430d400d804e 0x103c1ea810106da 0x4e18481208023 0x24009801501a1) (w 0x63400883b9024a 0x20c006840f0006 0xd542294009806a 0x864005812c801b))))) (q (q (q (q (w 0x153c14c8365024a 0x3541db81d903ee 0x241ca8003031a 0x144092844c8017) (w 0x120c219828f09ea 0x7641f2851f09d2 0x14d41e581fd076e 0xe54006800b0a6e)) (q (w 0x39429740118012 0x24008800d0016 0x140038009024e 0x162d380018002) (w 0x132003c00108cd 0x404040098002 0x3600080488017 0x1c2008c00100f1))) (q (q (w 0x404c40138002 0x6000806a802b 0x43c15682650485 0x2e415c40178312) (w 0x429040138026 0x14e2000c5f703fa 0x6600085450042 0x42a280150a0d)) (q (w 0x562a0853d0012 0x3a00dc0010a89 0x104c00c82250006 0x3e2a080150036) (w 0x274008822f0185 0x3429084df0026 0x1c29c81f5092e 0x20c1ad820f023a)))) (q (q (w 0x142d68543076a 0x3c0c085450a0e 0x14f2002c00104b6 0x1482006c0050012) (w 0x940fa8517002e 0x16c4296838f0a86 0x3420880e10016 0x142a280830a72)) (q (w 0x141a002c001001e 0xd5c29e8009000e 0xe2400282250006 0x133c2a24007801e) (w 0x8940018357000e 0x40078389000a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2739497 : (runProg 5 (evenMask 217) (s2739497,get4 s2739497 0) p2739497).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h31 h32 h42 h50 h52 h64 h96 h106 h107 h108 h114 h122 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u107 Z3028 107) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u33 := (R (R Z4081 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u53 := (R (R Z4118 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have good : Claims4 f s2739497 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u31 Z1579 31),(R (R Z3259 u95 95) u123 123),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z497,Z2019,Z3618,Z497⟩,⟨(R u32 Z793 32),(R u107 Z2420 107),Z3919,(R u32 Z793 32)⟩,⟨(R u32 (R u20 Z1200 20) 32),Z2850,(R u32 (R u20 Z1200 20) 32),(R u32 (R u20 Z1200 20) 32)⟩⟩,⟨⟨(R u1 Z103 1),(R u107 Z1811 107),Z3321,(R u1 Z103 1)⟩,⟨(R u107 Z548 107),Z2053,Z3726,(R u107 Z548 107)⟩,⟨(R u50 (R u20 Z896 20) 50),(R Z2484 u108 108),(R (R Z3970 u42 42) u106 106),(R u50 (R u20 Z896 20) 50)⟩,⟨(R Z1311 u28 28),(R u57 Z2923 57),(R Z1311 u28 28),(R Z1311 u28 28)⟩⟩,⟨⟨(R u20 Z160 20),(R u101 Z1895 101),Z3433,(R u20 Z160 20)⟩,⟨(R Z614 u108 108),(R u37 Z2278 37),Z3786,(R Z614 u108 108)⟩,⟨(R (R Z983 u81 81) u84 84),Z2626,(R (R Z4120 u42 42) u106 106),(R (R Z983 u81 81) u84 84)⟩,⟨(R u124 Z1424 124),(R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124),(R u124 Z1424 124),(R u124 Z1424 124)⟩⟩,⟨⟨Z335,(R u37 Z1959 37),Z3524,Z335⟩,⟨Z709,(R Z2376 u106 106),Z3873,Z709⟩,⟨(R u85 Z1104 85),Z2767,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1525,(R Z3179 u64 64),Z1525,Z1525⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u50 Z1728 50),(R u124 Z3291 124),(R u1 Z37 1)⟩,⟨Z512,Z2029,Z3635,Z512⟩,⟨(R u32 Z797 32),(R u107 Z2427 107),Z3931,(R u32 Z797 32)⟩,⟨Z1224,Z2859,Z1224,Z1224⟩⟩,⟨⟨(R u65 Z118 65),(R Z1842 u52 52),Z3327,(R u65 Z118 65)⟩,⟨(R u107 Z557 107),Z2061,Z3759,(R u107 Z557 107)⟩,⟨(R u50 Z901 50),Z2488,Z3979,(R u50 Z901 50)⟩,⟨(R Z1337 u122 122),(R u121 Z2939 121),(R Z1337 u122 122),(R Z1337 u122 122)⟩⟩,⟨⟨Z176,(R u37 Z1908 37),Z3439,Z176⟩,⟨Z621,Z2343,Z3823,Z621⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),(R Z2642 u123 123),Z4137,(R (R (R u20 Z1013 20) u28 28) u52 52)⟩,⟨(R u31 (R u21 Z1449 21) 31),Z3105,(R u31 (R u21 Z1449 21) 31),(R u31 (R u21 Z1449 21) 31)⟩⟩,⟨⟨Z403,(R u37 Z1970 37),Z3566,Z403⟩,⟨Z724,Z2386,Z3879,Z724⟩,⟨(R u31 (R u21 Z1131 21) 31),Z2794,(R u31 (R u21 Z1131 21) 31),(R u31 (R u21 Z1131 21) 31)⟩,⟨(R Z1547 u96 96),(R Z3184 u64 64),(R Z1547 u96 96),(R Z1547 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1765,(R u124 Z3296 124),(R u1 Z44 1)⟩,⟨Z520,Z2043,Z3654,Z520⟩,⟨Z808,Z2444,Z3940,Z808⟩,⟨(R u57 Z1245 57),(R (R Z2885 u52 52) u64 64),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1865 u108 108),Z3337,(R u65 Z129 65)⟩,⟨(R Z588 u28 28),(R u107 Z2211 107),Z3764,(R Z588 u28 28)⟩,⟨(R u20 Z943 20),(R (R u50 Z2563 50) u52 52),Z4058,(R u20 Z943 20)⟩,⟨(R u31 Z1358 31),(R u121 Z2944 121),(R u31 Z1358 31),(R u31 Z1358 31)⟩⟩,⟨⟨Z185,(R u37 Z1915 37),Z3509,Z185⟩,⟨Z648,(R Z2355 u42 42),Z3829,Z648⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u124 Z2678 124),Z4164,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u32 Z1504 32),(R u57 Z3117 57),(R u32 Z1504 32),(R u32 Z1504 32)⟩⟩,⟨⟨Z459,(R u101 Z1987 101),Z3572,Z459⟩,⟨(R Z773 u95 95),(R u107 Z2409 107),Z3895,(R Z773 u95 95)⟩,⟨(R u85 Z1167 85),Z2812,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R u32 (R u31 Z1557 31) 32),(R Z3209 u122 122),(R u32 (R u31 Z1557 31) 32),(R u32 (R u31 Z1557 31) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1797,Z3304,(R u65 Z69 65)⟩,⟨Z543,Z2049,Z3665,Z543⟩,⟨Z816,(R Z2460 u64 64),Z3952,Z816⟩,⟨Z1288,(R u57 Z2915 57),Z1288,Z1288⟩⟩,⟨⟨Z150,(R u37 Z1875 37),Z3397,Z150⟩,⟨Z592,(R (R (R u107 Z2221 107) u108 108) u123 123),Z3780,Z592⟩,⟨Z956,(R Z2615 u52 52),(R (R Z4103 u42 42) u106 106),Z956⟩,⟨(R (R Z1390 u95 95) u123 123),(R u57 (R u50 Z2955 50) 57),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z288,(R u101 Z1935 101),Z3515,Z288⟩,⟨Z688,Z2369,Z3854,Z688⟩,⟨Z1076,Z2753,Z1076,Z1076⟩,⟨(R u32 Z1513 32),(R u121 Z3138 121),(R u32 Z1513 32),(R u32 Z1513 32)⟩⟩,⟨⟨Z486,(R u101 Z1998 101),Z3614,Z486⟩,⟨Z784,(R u107 Z2414 107),(R (R Z3907 u42 42) u106 106),Z784⟩,⟨(R u32 (R u20 Z1187 20) 32),Z2837,(R u32 (R u20 Z1187 20) 32),(R u32 (R u20 Z1187 20) 32)⟩,⟨(R u32 (R u31 Z1561 31) 32),(R u31 Z3231 31),(R u32 (R u31 Z1561 31) 32),(R u32 (R u31 Z1561 31) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R Z3260 u95 95) u123 123),(R u65 Z19 65)⟩,⟨Z499,Z2022,Z3619,Z499⟩,⟨(R u32 Z794 32),(R u107 Z2421 107),Z3924,(R u32 Z794 32)⟩,⟨(R u20 Z1201 20),(R Z2855 u117 117),(R u20 Z1201 20),(R u20 Z1201 20)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1814 u97 97),Z3322,(R u1 Z104 1)⟩,⟨(R u107 Z551 107),Z2054,Z3746,(R u107 Z551 107)⟩,⟨(R u20 Z897 20),Z2485,Z3972,(R u20 Z897 20)⟩,⟨(R Z1312 u28 28),(R u57 Z2925 57),(R Z1312 u28 28),(R Z1312 u28 28)⟩⟩,⟨⟨(R u20 Z161 20),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3434,(R u20 Z161 20)⟩,⟨(R Z615 u108 108),Z2325,Z3787,(R Z615 u108 108)⟩,⟨(R (R Z985 u81 81) u84 84),Z2630,(R (R Z4122 u42 42) u106 106),(R (R Z985 u81 81) u84 84)⟩,⟨(R u124 Z1430 124),(R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124),(R u124 Z1430 124),(R u124 Z1430 124)⟩⟩,⟨⟨(R Z349 u69 69),(R u37 Z1960 37),Z3525,(R Z349 u69 69)⟩,⟨Z718,(R Z2380 u106 106),Z3874,Z718⟩,⟨(R u85 Z1107 85),Z2768,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1536,(R Z3180 u64 64),Z1536,Z1536⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1734 u33 33) u42 42),Z3292,(R u1 Z39 1)⟩,⟨Z513,Z2030,Z3639,Z513⟩,⟨Z804,Z2428,Z3936,Z804⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z2881 u52 52) u64 64),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1843 u52 52),Z3328,(R u65 Z126 65)⟩,⟨(R u107 Z558 107),(R u57 Z2083 57),Z3760,(R u107 Z558 107)⟩,⟨(R u50 Z903 50),(R u57 (R u50 Z2490 50) 57),(R (R Z4039 u42 42) u106 106),(R u50 Z903 50)⟩,⟨(R Z1338 u122 122),(R u121 Z2940 121),(R Z1338 u122 122),(R Z1338 u122 122)⟩⟩,⟨⟨Z178,(R u37 Z1910 37),Z3456,Z178⟩,⟨Z622,Z2345,Z3826,Z622⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),(R Z2644 u123 123),Z4150,(R (R (R u20 Z1014 20) u28 28) u52 52)⟩,⟨(R u85 Z1481 85),(R u57 Z3106 57),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨(R u1 Z408 1),(R u37 Z1972 37),Z3568,(R u1 Z408 1)⟩,⟨(R u31 Z743 31),Z2390,Z3881,(R u31 Z743 31)⟩,⟨(R u31 (R u21 Z1140 21) 31),Z2795,(R u31 (R u21 Z1140 21) 31),(R u31 (R u21 Z1140 21) 31)⟩,⟨(R Z1550 u96 96),(R Z3205 u122 122),(R Z1550 u96 96),(R Z1550 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1775,Z3298,(R u65 Z63 65)⟩,⟨(R Z538 u43 43),Z2045,Z3656,(R Z538 u43 43)⟩,⟨Z810,(R Z2456 u64 64),Z3945,Z810⟩,⟨(R u121 Z1265 121),Z2893,(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1868 u108 108),Z3339,(R u65 Z130 65)⟩,⟨(R Z589 u28 28),(R (R (R u107 Z2217 107) u108 108) u123 123),Z3775,(R Z589 u28 28)⟩,⟨(R u20 Z944 20),(R (R u50 Z2565 50) u52 52),Z4061,(R u20 Z944 20)⟩,⟨(R Z1365 u28 28),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z1365 u28 28),(R Z1365 u28 28)⟩⟩,⟨⟨(R Z190 u84 84),(R u101 Z1932 101),Z3510,(R Z190 u84 84)⟩,⟨(R Z665 u69 69),Z2358,Z3830,(R Z665 u69 69)⟩,⟨(R u85 Z1060 85),(R u124 Z2681 124),Z4167,(R u85 Z1060 85)⟩,⟨Z1507,(R u57 Z3124 57),Z1507,Z1507⟩⟩,⟨⟨Z462,(R u101 Z1995 101),Z3579,Z462⟩,⟨(R Z775 u95 95),Z2411,Z3897,(R Z775 u95 95)⟩,⟨(R u85 Z1168 85),Z2813,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u32 (R u31 Z1558 31) 32),(R Z3210 u122 122),(R u32 (R u31 Z1558 31) 32),(R u32 (R u31 Z1558 31) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u107 Z1799 107),(R u124 Z3307 124),(R u1 Z91 1)⟩,⟨Z544,Z2050,Z3666,Z544⟩,⟨Z818,(R Z2461 u64 64),Z3954,Z818⟩,⟨Z1305,(R u57 Z2918 57),Z1305,Z1305⟩⟩,⟨⟨(R u20 Z155 20),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3424,(R u20 Z155 20)⟩,⟨Z594,(R (R u107 Z2222 107) u123 123),Z3782,Z594⟩,⟨(R Z962 u17 17),(R Z2616 u52 52),Z4105,(R Z962 u17 17)⟩,⟨(R Z1391 u123 123),(R u57 Z3010 57),(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩,⟨⟨Z291,(R u101 Z1939 101),Z3519,Z291⟩,⟨Z694,Z2370,Z3861,Z694⟩,⟨(R u21 Z1078 21),(R u50 Z2764 50),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R u32 Z1515 32),(R u121 Z3143 121),(R u32 Z1515 32),(R u32 Z1515 32)⟩⟩,⟨⟨Z488,(R u101 Z2000 101),Z3615,Z488⟩,⟨(R u32 Z787 32),(R u107 Z2415 107),Z3909,(R u32 Z787 32)⟩,⟨(R u32 (R u20 Z1193 20) 32),Z2840,(R u32 (R u20 Z1193 20) 32),(R u32 (R u20 Z1193 20) 32)⟩,⟨(R u32 (R u31 Z1562 31) 32),(R Z3232 u64 64),(R u32 (R u31 Z1562 31) 32),(R u32 (R u31 Z1562 31) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1712,(R (R Z3262 u95 95) u123 123),(R u65 Z25 65)⟩,⟨Z502,Z2025,Z3620,Z502⟩,⟨Z795,(R u107 Z2425 107),Z3928,Z795⟩,⟨(R u32 Z1202 32),(R Z2856 u117 117),(R u32 Z1202 32),(R u32 Z1202 32)⟩⟩,⟨⟨(R u65 Z116 65),Z1818,Z3323,(R u65 Z116 65)⟩,⟨(R u107 Z554 107),Z2056,Z3747,(R u107 Z554 107)⟩,⟨(R u50 (R u20 Z898 20) 50),(R Z2486 u108 108),Z3974,(R u50 (R u20 Z898 20) 50)⟩,⟨(R Z1314 u28 28),(R u57 Z2927 57),(R Z1314 u28 28),(R Z1314 u28 28)⟩⟩,⟨⟨Z172,Z1905,Z3436,Z172⟩,⟨(R Z616 u108 108),Z2329,Z3791,(R Z616 u108 108)⟩,⟨(R u20 Z1001 20),Z2639,(R (R Z4123 u42 42) u106 106),(R u20 Z1001 20)⟩,⟨(R u124 Z1436 124),(R u124 (R (R (R Z3102 u108 108) u122 122) u123 123) 124),(R u124 Z1436 124),(R u124 Z1436 124)⟩⟩,⟨⟨Z379,(R u37 Z1961 37),Z3563,Z379⟩,⟨Z719,Z2382,Z3875,Z719⟩,⟨(R u85 Z1110 85),(R u50 Z2771 50),(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨Z1545,(R Z3181 u64 64),Z1545,Z1545⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1751,Z3293,(R u1 Z40 1)⟩,⟨Z515,Z2031,Z3641,Z515⟩,⟨Z805,Z2432,Z3938,Z805⟩,⟨(R u57 Z1239 57),(R Z2883 u64 64),(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1844 u52 52),Z3331,(R u65 Z127 65)⟩,⟨Z565,(R u121 (R u107 Z2102 107) 121),Z3762,Z565⟩,⟨(R (R (R Z932 u81 81) u84 84) u114 114),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),(R (R Z4054 u42 42) u106 106),(R (R (R Z932 u81 81) u84 84) u114 114)⟩,⟨(R Z1340 u122 122),(R u121 Z2941 121),(R Z1340 u122 122),(R Z1340 u122 122)⟩⟩,⟨⟨Z180,(R u37 Z1911 37),Z3500,Z180⟩,⟨Z645,(R Z2352 u42 42),Z3827,Z645⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),(R Z2645 u123 123),Z4152,(R (R (R u20 Z1015 20) u28 28) u52 52)⟩,⟨Z1500,(R u57 Z3111 57),Z1500,Z1500⟩⟩,⟨⟨(R u65 Z443 65),(R u101 Z1985 101),Z3569,(R u65 Z443 65)⟩,⟨Z751,Z2391,Z3883,Z751⟩,⟨(R u21 Z1142 21),Z2806,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R u32 (R u31 Z1554 31) 32),(R Z3206 u122 122),(R u32 (R u31 Z1554 31) 32),(R u32 (R u31 Z1554 31) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1787 u33 33) u43 43),(R u124 Z3301 124),(R u65 Z64 65)⟩,⟨Z539,Z2046,Z3658,Z539⟩,⟨Z812,(R Z2458 u64 64),Z3949,Z812⟩,⟨(R u121 Z1271 121),Z2908,(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨Z141,(R Z1869 u108 108),Z3341,Z141⟩,⟨(R Z590 u28 28),(R (R (R u107 Z2219 107) u108 108) u123 123),Z3776,(R Z590 u28 28)⟩,⟨(R u20 Z945 20),Z2594,Z4063,(R u20 Z945 20)⟩,⟨Z1375,(R u57 (R u50 Z2951 50) 57),Z1375,Z1375⟩⟩,⟨⟨(R Z272 u5 5),(R u101 Z1933 101),Z3512,(R Z272 u5 5)⟩,⟨(R Z670 u69 69),Z2359,Z3832,(R Z670 u69 69)⟩,⟨(R u85 Z1066 85),(R u124 Z2690 124),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R u32 Z1511 32),(R u121 Z3132 121),(R u32 Z1511 32),(R u32 Z1511 32)⟩⟩,⟨⟨Z471,(R u101 Z1996 101),Z3602,Z471⟩,⟨Z777,Z2412,Z3902,Z777⟩,⟨(R u85 Z1171 85),Z2823,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R u32 (R u31 Z1559 31) 32),Z3211,(R u32 (R u31 Z1559 31) 32),(R u32 (R u31 Z1559 31) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u107 Z1800 107),(R Z3314 u96 96),(R u1 Z92 1)⟩,⟨(R u107 Z545 107),Z2051,Z3668,(R u107 Z545 107)⟩,⟨Z883,Z2470,Z3957,Z883⟩,⟨(R Z1309 u28 28),(R u57 Z2919 57),(R Z1309 u28 28),(R Z1309 u28 28)⟩⟩,⟨⟨Z156,(R u101 Z1889 101),Z3427,Z156⟩,⟨Z597,Z2241,Z3783,Z597⟩,⟨Z981,(R Z2618 u52 52),(R (R Z4115 u42 42) u106 106),Z981⟩,⟨(R (R Z1392 u95 95) u123 123),(R u57 Z3014 57),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z331,Z1957,Z3521,Z331⟩,⟨Z700,Z2371,Z3866,Z700⟩,⟨(R u21 Z1080 21),(R u50 Z2765 50),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R u32 Z1516 32),(R u121 Z3144 121),(R u32 Z1516 32),(R u32 Z1516 32)⟩⟩,⟨⟨Z491,Z2011,Z3616,Z491⟩,⟨(R u32 Z789 32),Z2416,Z3914,(R u32 Z789 32)⟩,⟨(R u32 Z1197 32),Z2841,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u32 (R u31 Z1563 31) 32),Z3240,(R u32 (R u31 Z1563 31) 32),(R u32 (R u31 Z1563 31) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u50 Z1724 50),(R (R Z3263 u95 95) u123 123),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R Z510 u106 106),Z2028,Z3632,(R Z510 u106 106)⟩,⟨(R u32 Z796 32),(R u107 Z2426 107),(R (R Z3929 u42 42) u106 106),(R u32 Z796 32)⟩,⟨Z1218,(R Z2858 u117 117),Z1218,Z1218⟩⟩,⟨⟨(R u65 Z117 65),Z1822,Z3325,(R u65 Z117 65)⟩,⟨(R u107 Z556 107),Z2057,Z3756,(R u107 Z556 107)⟩,⟨(R u50 (R u20 Z899 20) 50),(R Z2487 u108 108),Z3977,(R u50 (R u20 Z899 20) 50)⟩,⟨(R Z1336 u122 122),(R u57 Z2929 57),(R Z1336 u122 122),(R Z1336 u122 122)⟩⟩,⟨⟨Z174,(R u37 Z1907 37),Z3437,Z174⟩,⟨(R Z617 u108 108),Z2332,Z3792,(R Z617 u108 108)⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),(R Z2641 u123 123),Z4134,(R (R (R u20 Z1011 20) u28 28) u52 52)⟩,⟨(R (R Z1441 u84 84) u96 96),(R u124 (R (R Z3104 u108 108) u122 122) 124),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩⟩,⟨⟨Z401,(R u37 Z1969 37),Z3564,Z401⟩,⟨Z723,Z2385,Z3876,Z723⟩,⟨(R u21 Z1130 21),Z2793,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1546,(R Z3182 u64 64),Z1546,Z1546⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z1763 u97 97) u106 106) u114 114),(R u124 Z3295 124),(R u1 Z43 1)⟩,⟨Z517,Z2042,Z3644,Z517⟩,⟨Z807,Z2435,Z3939,Z807⟩,⟨(R u57 Z1242 57),(R (R Z2884 u52 52) u64 64),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z128 65),Z1854,Z3333,(R u65 Z128 65)⟩,⟨(R Z586 u28 28),(R u121 (R u107 Z2106 107) 121),Z3763,(R Z586 u28 28)⟩,⟨Z936,(R (R u50 Z2562 50) u52 52),Z4056,Z936⟩,⟨Z1341,(R u121 Z2942 121),Z1341,Z1341⟩⟩,⟨⟨Z182,(R u37 Z1913 37),Z3508,Z182⟩,⟨Z647,(R Z2354 u42 42),Z3828,Z647⟩,⟨(R u21 Z1044 21),(R Z2646 u123 123),Z4153,(R u21 Z1044 21)⟩,⟨(R u32 Z1501 32),(R u57 Z3112 57),(R u32 Z1501 32),(R u32 Z1501 32)⟩⟩,⟨⟨Z455,(R u101 Z1986 101),Z3570,Z455⟩,⟨(R Z771 u95 95),Z2392,Z3886,(R Z771 u95 95)⟩,⟨(R u31 (R u21 Z1144 21) 31),Z2811,(R u31 (R u21 Z1144 21) 31),(R u31 (R u21 Z1144 21) 31)⟩,⟨(R u32 (R u31 Z1556 31) 32),(R Z3207 u122 122),(R u32 (R u31 Z1556 31) 32),(R u32 (R u31 Z1556 31) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u107 Z1796 107),(R u124 Z3302 124),(R u65 Z65 65)⟩,⟨(R u107 Z542 107),Z2048,Z3661,(R u107 Z542 107)⟩,⟨Z814,(R Z2459 u64 64),(R (R Z3950 u42 42) u106 106),Z814⟩,⟨(R u121 Z1277 121),Z2909,(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨(R u20 Z149 20),(R Z1870 u108 108),Z3378,(R u20 Z149 20)⟩,⟨(R Z591 u28 28),(R (R (R u107 Z2220 107) u108 108) u123 123),Z3778,(R Z591 u28 28)⟩,⟨(R u20 Z946 20),Z2613,Z4064,(R u20 Z946 20)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u57 Z2953 57),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z284,(R u101 Z1934 101),Z3514,Z284⟩,⟨Z671,Z2365,Z3841,Z671⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2696 u84 84) u114 114),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u32 Z1512 32),(R u121 Z3137 121),(R u32 Z1512 32),(R u32 Z1512 32)⟩⟩,⟨⟨Z473,(R u101 Z1997 101),Z3610,Z473⟩,⟨(R u32 Z780 32),(R u107 Z2413 107),Z3906,(R u32 Z780 32)⟩,⟨Z1182,Z2824,Z1182,Z1182⟩,⟨(R u32 (R u31 Z1560 31) 32),(R u31 Z3227 31),(R u32 (R u31 Z1560 31) 32),(R u32 (R u31 Z1560 31) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u107 Z1808 107),Z3319,(R u1 Z102 1)⟩,⟨(R u107 Z547 107),Z2052,Z3670,(R u107 Z547 107)⟩,⟨(R u20 Z894 20),(R Z2482 u108 108),Z3965,(R u20 Z894 20)⟩,⟨(R Z1310 u28 28),(R u57 Z2922 57),(R Z1310 u28 28),(R Z1310 u28 28)⟩⟩,⟨⟨(R u20 Z158 20),(R u101 Z1891 101),Z3432,(R u20 Z158 20)⟩,⟨(R Z613 u108 108),(R (R (R Z2244 u42 42) u43 43) u60 60),Z3784,(R Z613 u108 108)⟩,⟨Z982,(R Z2619 u52 52),(R (R Z4117 u42 42) u106 106),Z982⟩,⟨(R (R Z1393 u95 95) u123 123),(R u124 Z3096 124),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z334,Z1958,Z3522,Z334⟩,⟨Z705,Z2375,Z3868,Z705⟩,⟨(R u21 Z1085 21),(R u50 Z2766 50),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1519,Z3158,Z1519,Z1519⟩⟩,⟨⟨Z496,Z2016,Z3617,Z496⟩,⟨(R u32 Z791 32),Z2417,Z3918,(R u32 Z791 32)⟩,⟨(R u32 (R u20 Z1199 20) 32),Z2849,(R u32 (R u20 Z1199 20) 32),(R u32 (R u20 Z1199 20) 32)⟩,⟨(R u31 Z1566 31),(R Z3258 u123 123),(R u31 Z1566 31),(R u31 Z1566 31)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2739497 ok2739497)
