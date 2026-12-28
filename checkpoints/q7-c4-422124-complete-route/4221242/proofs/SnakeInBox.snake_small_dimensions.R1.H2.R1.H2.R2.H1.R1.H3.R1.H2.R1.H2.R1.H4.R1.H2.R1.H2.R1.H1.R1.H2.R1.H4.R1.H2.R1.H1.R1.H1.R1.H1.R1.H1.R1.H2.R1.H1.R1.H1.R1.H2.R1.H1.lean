import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2733475 : Store4 := (node (node (node (node (node (lf 57349) (lf 4362477615) (lf 15101321431) (lf 3490145)) (node (lf 1543675923) (lf 68723839311931) (lf 201218077605934) (lf 98966650126366)) (node (lf 7969714099905612644488) (lf 5839052807) (lf 114852675792889672658288700) (lf 7969714099905612644488)) (node (lf 123708011454617) (lf 6107619411) (lf 3457321) (lf 123708011454617))) (node (node (lf 1105927) (lf 3959873587) (lf 53332555735073) (lf 3309933)) (node (lf 99516339626131) (lf 139100906021045) (lf 958547) (lf 1572928)) (node (lf 6936696433977169445004) (lf 745551) (lf 3187075) (lf 6936696433977169445004)) (node (lf 6912663591) (lf 972895731106496662) (lf 3522869) (lf 6912663591))) (node (node (lf 1122313) (lf 9002857884217955877012) (lf 1884387) (lf 3506553)) (node (lf 47832447000599) (lf 12953542815) (lf 1728691) (lf 47832447000599)) (node (lf 53328528793629) (lf 13758931085) (lf 3195149) (lf 53328528793629)) (node (lf 483375) (lf 104576584825608357357961242) (lf 3506497) (lf 483375))) (node (node (lf 9887797121271134789636) (lf 136901614297241) (lf 1071984270166999238) (lf 85772107743256)) (node (lf 118208171532435) (lf 1581121) (lf 25233924212) (lf 118208171532435)) (node (lf 88521357631641) (lf 16040714439) (lf 3408153) (lf 88521357631641)) (node (lf 15906218149) (lf 123709890863261) (lf 3359063) (lf 15906218149)))) (node (node (node (lf 9798992004) (lf 4362477585) (lf 14967070935) (lf 3391845)) (node (lf 10403111059) (lf 35738221977629) (lf 1958063) (lf 123155906297886)) (node (lf 7969822190145161560200) (lf 12027736550504854511622) (lf 1139548161054703836) (lf 7969822190145161560200)) (node (lf 3557072901) (lf 14698602707) (lf 3244331) (lf 3557072901))) (node (node (lf 4764803079) (lf 12148170899) (lf 12987084341976450596896) (lf 3244399)) (node (lf 99516339626117) (lf 139101174472885) (lf 1007667) (lf 1835104)) (node (lf 8117414157133615890572) (lf 1794255) (lf 3260675) (lf 8117414157133615890572)) (node (lf 10847144912193109417990) (lf 123709622509721) (lf 3522871) (lf 10847144912193109417990))) (node (node (lf 1677795333) (lf 170427993702438) (lf 7315431461) (lf 3391869)) (node (lf 47832447049751) (lf 1581239) (lf 991349) (lf 47832447049751)) (node (lf 35736342749201) (lf 8707854109071898083468) (lf 3490065) (lf 35736342749201)) (node (lf 12483674284) (lf 9224371956933029675162) (lf 3211591) (lf 12483674284))) (node (node (lf 112710479126669) (lf 136902151184537) (lf 16712016103) (lf 105563317338136)) (node (lf 7895918115861830975622) (lf 1441222253865304096) (lf 136905573990584) (lf 7895918115861830975622)) (node (lf 106113677910169) (lf 6510223439) (lf 3522841) (lf 106113677910169)) (node (lf 1433647) (lf 1135028616763637916) (lf 3539287) (lf 1433647)))) (node (node (node (lf 2483200005) (lf 11879702673) (lf 122609976598687) (lf 3359079)) (node (lf 29138736029715) (lf 68723570810925) (lf 16040927441) (lf 100067638165556)) (node (lf 10404369013426501148690) (lf 4765294601) (lf 1139544861982818492) (lf 10404369013426501148690)) (node (lf 3557072901) (lf 1540282755446358086) (lf 3211569) (lf 3557072901))) (node (node (lf 9597689991) (lf 11363716799950764785700) (lf 123709890961617) (lf 3482023)) (node (lf 17044108140563) (lf 103915996946589) (lf 13651140117477859147826) (lf 126458870415456)) (node (lf 10551960966121102983190) (lf 6241787981) (lf 3326211) (lf 10551960966121102983190)) (node (lf 3288653861) (lf 123159866687640) (lf 3244349) (lf 3288653861))) (node (node (lf 139273) (lf 12416639143) (lf 1603345246266621988) (lf 83572547584016)) (node (lf 100615582834835) (lf 12550856863) (lf 958517) (lf 100615582834835)) (node (lf 35736342732825) (lf 5436465167) (lf 3277077) (lf 35736342732825)) (node (lf 3288702989) (lf 68725987057741) (lf 3457353) (lf 3288702989))) (node (node (lf 113810124972175) (lf 4094124083) (lf 8389500973) (lf 136349643374616)) (node (lf 1261025489527685140) (lf 869298094524989600) (lf 8389615675) (lf 1261025489527685140)) (node (lf 88521223381137) (lf 5436448785) (lf 3522847) (lf 88521223381137)) (node (lf 7449468967) (lf 53332690001999) (lf 3162463) (lf 7449468967)))) (node (node (node (lf 10000343173) (lf 1466419) (lf 1843297) (lf 3178861)) (node (lf 10182728842672787832836) (lf 106115557187765) (lf 130857723101360) (lf 123157516910646)) (node (lf 981886983952621714) (lf 180325276237832) (lf 70926889590849) (lf 981886983952621714)) (node (lf 1368103) (lf 12617996332616565440534) (lf 3375413) (lf 1368103))) (node (node (lf 11208351879) (lf 6936804533563976614036) (lf 1013431976446263456) (lf 3408249)) (node (lf 30238650343447) (lf 7084401006900703232156) (lf 2007219) (lf 30238650343447)) (node (lf 10671579279) (lf 7315628109) (lf 3514795) (lf 10671579279)) (node (lf 162730271342600) (lf 8255152219) (lf 3375425) (lf 162730271342600))) (node (node (lf 79174032212100) (lf 101717107974297) (lf 1612345298024710182) (lf 1179664)) (node (lf 118208171548823) (lf 1499311) (lf 2039929) (lf 118208171548823)) (node (lf 35736342700049) (lf 14027448519) (lf 3227927) (lf 35736342700049)) (node (lf 12685025453) (lf 139103322218715) (lf 3244363) (lf 12685025453))) (node (node (lf 6493974569610265067656) (lf 1548475) (lf 15906480301) (lf 105563585773596)) (node (lf 119307280507029) (lf 1630279) (lf 2072701) (lf 119307280507029)) (node (lf 123705863938193) (lf 15101206733) (lf 3309863) (lf 123705863938193)) (node (lf 1433743) (lf 12913148743045081579550) (lf 3318163) (lf 1433743))))) (node (node (node (node (lf 141838207991812) (lf 3288719377) (lf 123710025162911) (lf 3514795)) (node (lf 1812111379) (lf 68723570860085) (lf 1958119) (lf 100066161770526)) (node (lf 7969822190145161576596) (lf 6912794631) (lf 114852675792889672121417788) (lf 7969822190145161576596)) (node (lf 1351717) (lf 5839151123) (lf 3506473) (lf 1351717))) (node (node (lf 1006706695) (lf 3691405331) (lf 12987084341976450695248) (lf 3342701)) (node (lf 86321931657349) (lf 139100906021021) (lf 958515) (lf 126456722931776)) (node (lf 8117288054694580748428) (lf 181425459019852) (lf 3195139) (lf 8117288054694580748428)) (node (lf 6912532487) (lf 999917878962077846) (lf 3359031) (lf 6912532487))) (node (node (lf 1677795335) (lf 9002857885867424645268) (lf 7315677253) (lf 3539321)) (node (lf 30238650327059) (lf 1581243) (lf 1126034062429536434) (lf 30238650327059)) (node (lf 18144022437905) (lf 15906611405) (lf 3244301) (lf 18144022437905)) (node (lf 163831125229612) (lf 14967087323) (lf 3522881) (lf 163831125229612))) (node (node (lf 86321394720901) (lf 106115288703129) (lf 1071984270166999206) (lf 86871619387416)) (node (lf 118209782145171) (lf 35738221944865) (lf 25233981561) (lf 118209782145171)) (node (lf 88521357631633) (lf 16040714383) (lf 3424537) (lf 88521357631633)) (node (lf 15906349229) (lf 139103322218653) (lf 3408215) (lf 15906349229)))) (node (node (node (lf 1089541) (lf 11215908654132681342992) (lf 122610245099679) (lf 3457381)) (node (lf 7748434236364146507923) (lf 68723839311925) (lf 16040911055) (lf 126454441230366)) (node (lf 50029859676187) (lf 127008023109831) (lf 1139548161054703804) (lf 50029859676187)) (node (lf 434213) (lf 14430134419) (lf 3309867) (lf 434213))) (node (node (lf 2617434119) (lf 1482805) (lf 12987084341976316379168) (lf 3260783)) (node (lf 702645114753925252) (lf 106115557073053) (lf 811091) (lf 1884262)) (node (lf 52229017165847) (lf 14631420108) (lf 3285391) (lf 52229017165847)) (node (lf 127005875298439) (lf 136903762043033) (lf 3359035) (lf 127005875298439))) (node (node (lf 73733) (lf 170427993702422) (lf 1603345246266867780) (lf 3416479)) (node (lf 47832446984199) (lf 12953444511) (lf 8121131061) (lf 47832446984199)) (node (lf 53328528793617) (lf 5436465223) (lf 3522833) (lf 53328528793617)) (node (lf 1417261) (lf 1810525) (lf 3293511) (lf 1417261))) (node (node (lf 112711552966797) (lf 864792845495992472) (lf 16644907238) (lf 1245208)) (node (lf 1253401) (lf 1441222253865205792) (lf 136904768684216) (lf 1253401)) (node (lf 123705863954585) (lf 5436465169) (lf 3195163) (lf 123705863954585)) (node (lf 3288719399) (lf 1826911) (lf 3359067) (lf 3288719399)))) (node (node (node (lf 4630683653) (lf 106114751766673) (lf 14967038111) (lf 3457383)) (node (lf 15944596496389) (lf 68723570810909) (lf 16040927409) (lf 1474612)) (node (lf 87421711769747) (lf 5436399625) (lf 1958111) (lf 87421711769747)) (node (lf 99517413499013) (lf 1540282755446358038) (lf 3244337) (lf 99517413499013))) (node (node (lf 10134560903) (lf 11363716799950764785684) (lf 1013431976714764496) (lf 3391859)) (node (lf 30238247673875) (lf 139100905971885) (lf 2056437) (lf 136354877866086)) (node (lf 10551960966121102983182) (lf 7315529805) (lf 3350935) (lf 10551960966121102983182)) (node (lf 3288653833) (lf 136354006220952) (lf 3277117) (lf 3288653833))) (node (node (lf 204809) (lf 12416639127) (lf 1892455) (lf 85771570872336)) (node (lf 118207768879251) (lf 1532087) (lf 16980582645) (lf 118207768879251)) (node (lf 53328528777241) (lf 6375989319) (lf 3293461) (lf 53328528777241)) (node (lf 7315267629) (lf 53332555702301) (lf 3490121) (lf 7315267629))) (node (node (lf 927837191354310790) (lf 4094124059) (lf 1639378441399271468) (lf 138548666662936)) (node (lf 1261021641035644936) (lf 630853) (lf 2072827) (lf 1261021641035644936)) (node (lf 106113677893785) (lf 6510223377) (lf 3162407) (lf 106113677893785)) (node (lf 1450159) (lf 53332690001951) (lf 3211615) (lf 1450159)))) (node (node (node (lf 11074084997) (lf 3691421747) (lf 53332690051153) (lf 3195245)) (node (lf 10182836931262867980292) (lf 106115557187741) (lf 130857454665904) (lf 126456051843126)) (node (lf 1286173) (lf 180325276221448) (lf 70926889394241) (lf 1286173)) (node (lf 3691372583) (lf 122610110881991) (lf 3391797) (lf 3691372583))) (node (node (lf 11208417415) (lf 9002857885867424759972) (lf 1013430876934635680) (lf 3424633)) (node (lf 47830836387863) (lf 9298023808194401697948) (lf 2056419) (lf 47830836387863)) (node (lf 1318945) (lf 14832771277) (lf 3522821) (lf 1318945)) (node (lf 162730942447624) (lf 6241869851) (lf 3408193) (lf 162730942447624))) (node (node (lf 42333143965709) (lf 136901614297269) (lf 131407277777095) (lf 123154966773776)) (node (lf 100615582834823) (lf 1499295) (lf 206716776947828) (lf 100615582834823)) (node (lf 53328528744465) (lf 14966989007) (lf 3277079) (lf 53328528744465)) (node (lf 15906250925) (lf 123709890977949) (lf 3293515) (lf 15906250925))) (node (node (lf 7674638256168252850316) (lf 12685107355) (lf 139104127393965) (lf 1277980)) (node (lf 119307817394325) (lf 5839118407) (lf 68726792364093) (lf 119307817394325)) (node (lf 123708011454621) (lf 14027432081) (lf 3375401) (lf 123708011454621)) (node (lf 1958063) (lf 123710025195735) (lf 3375457) (lf 1958063))))) (node (node (node (node (lf 1106053) (lf 4362477613) (lf 15101321423) (lf 3539297)) (node (lf 5570207763) (lf 68723570860061) (lf 16040911055) (lf 105563719991326)) (node (lf 7969822186296669536392) (lf 56630687948871) (lf 114852565098911132447113276) (lf 7969822186296669536392)) (node (lf 3557138469) (lf 6107586579) (lf 3522857) (lf 3557138469))) (node (node (lf 1543577607) (lf 12282405043) (lf 12986944728738600452128) (lf 3162479)) (node (lf 99516339658901) (lf 106115557138605) (lf 1007715) (lf 138551351017536)) (node (lf 8117414157133615939732) (lf 1695949) (lf 3227907) (lf 8117414157133615939732)) (node (lf 56628540203047) (lf 999917328870719638) (lf 3473719) (lf 56628540203047))) (node (node (lf 1677795335) (lf 1499191) (lf 7315677221) (lf 3187075)) (node (lf 47832446984211) (lf 12953510063) (lf 2007157) (lf 47832446984211)) (node (lf 35736342749209) (lf 14832738445) (lf 3260687) (lf 35736342749209)) (node (lf 1433773) (lf 14832853147) (lf 3547567) (lf 1433773))) (node (node (lf 95117487743109) (lf 136902151184565) (lf 1071984270166769830) (lf 98966247473176)) (node (lf 118208171532423) (lf 1441187618913386528) (lf 136905574121688) (lf 118208171532423)) (node (lf 106113677910173) (lf 8781650092566125265038) (lf 3473689) (lf 106113677910173)) (node (lf 15906218125) (lf 139103053652125) (lf 3473751) (lf 15906218125)))) (node (node (node (lf 1409359877) (lf 106114751783057) (lf 14967070879) (lf 3506533)) (node (lf 1220629) (lf 68723839311917) (lf 16040960233) (lf 136350046027806)) (node (lf 10404368998033204142098) (lf 117661570228358) (lf 1139548161054572732) (lf 10404368998033204142098)) (node (lf 303109) (lf 1761367) (lf 3326251) (lf 303109))) (node (node (lf 4764917767) (lf 33538661720085) (lf 123710025212121) (lf 3285391)) (node (lf 810733704834072708) (lf 139101174472877) (lf 811059) (lf 2031736)) (node (lf 52228882882575) (lf 1679437) (lf 3293443) (lf 52228882882575)) (node (lf 100067236438150) (lf 136904298930329) (lf 3440955) (lf 100067236438150))) (node (node (lf 1677860873) (lf 1396146124410372118) (lf 1603345246266867748) (lf 3441021)) (node (lf 84023517438318590189256710) (lf 1581231) (lf 1024117) (lf 84023517438318590189256710)) (node (lf 53330676293663) (lf 6376005711) (lf 3178773) (lf 53330676293663)) (node (lf 3288703013) (lf 68725987057755) (lf 3342663) (lf 3288703013))) (node (node (lf 43432789811215) (lf 1116994424628740248) (lf 1941613) (lf 123155503644696)) (node (lf 18143619768341) (lf 11806492703664571285536) (lf 2056315) (lf 18143619768341)) (node (lf 106113677910161) (lf 53331750412305) (lf 3244315) (lf 106113677910161)) (node (lf 3288719375) (lf 53332690034775) (lf 3277149) (lf 3288719375)))) (node (node (node (lf 4630814725) (lf 12953460909) (lf 14966972575) (lf 3506535)) (node (lf 29139004497941) (lf 95507501207548606221221916) (lf 15906709713) (lf 105565330604086)) (node (lf 102815008792731) (lf 180325276237892) (lf 16779165918) (lf 102815008792731)) (node (lf 11544076420) (lf 1540278906820018198) (lf 3260721) (lf 11544076420))) (node (node (lf 11208302727) (lf 11363716796102272647188) (lf 1013431976714764448) (lf 3252619)) (node (lf 47830433718291) (lf 139100905971869) (lf 2007267) (lf 138553901154406)) (node (lf 10551960966121102950414) (lf 6241755205) (lf 3416479) (lf 10551960966121102950414)) (node (lf 3288637449) (lf 1794139) (lf 3326269) (lf 3288637449))) (node (node (lf 84122371432583) (lf 828762948696850582) (lf 1612349146651181126) (lf 86871082516496)) (node (lf 87421443301511) (lf 1532063) (lf 16712114357) (lf 87421443301511)) (node (lf 53328528777233) (lf 5302181903) (lf 3162391) (lf 53328528777233)) (node (lf 7315234853) (lf 68725987057693) (lf 3162443) (lf 7315234853))) (node (node (lf 82209907356971112272592904) (lf 8254890043) (lf 16980484301) (lf 86871887822876)) (node (lf 1261025489527685128) (lf 565253) (lf 16980599003) (lf 1261025489527685128)) (node (lf 123705863938201) (lf 15101206735) (lf 3211559) (lf 123705863938201)) (node (lf 1433767) (lf 53332689936415) (lf 3244383) (lf 1433767)))) (node (node (node (lf 11074117765) (lf 3959857203) (lf 70925010329681) (lf 3244397)) (node (lf 86321931657363) (lf 139101174472891) (lf 129757943038128) (lf 136351656640566)) (node (lf 51129237020685) (lf 647245) (lf 70926620958785) (lf 51129237020685)) (node (lf 6912598055) (lf 999917878962176198) (lf 3473717) (lf 6912598055))) (node (node (lf 13355901063) (lf 9002857885867424759956) (lf 1859683) (lf 3449251)) (node (lf 30238247673863) (lf 9298023808193998979228) (lf 2056403) (lf 30238247673863)) (node (lf 18144022470681) (lf 15906513101) (lf 3547567) (lf 18144022470681)) (node (lf 162730942431240) (lf 6376087635) (lf 3440961) (lf 162730942431240))) (node (node (lf 9887797121270329483268) (lf 106115288719513) (lf 128108608413863) (lf 126453501706256)) (node (lf 118207768879239) (lf 1433759) (lf 206716776947828) (lf 118207768879239)) (node (lf 53330676293657) (lf 16040730831) (lf 3293463) (lf 53330676293657)) (node (lf 12684992677) (lf 139103053766813) (lf 3342667) (lf 12684992677))) (node (node (lf 7674638256168252833928) (lf 1548349) (lf 138554371571884) (lf 123155772080156)) (node (lf 119307280490633) (lf 6912860231) (lf 114852675792889672658419804) (lf 119307280490633)) (node (lf 106113677861009) (lf 15101206673) (lf 3408169) (lf 106113677861009)) (node (lf 16040452239) (lf 15101321435) (lf 3408225) (lf 16040452239))))) (node (node (node (node (lf 1204359) (lf 3288702993) (lf 15101321375) (lf 3375461)) (node (lf 10134659219) (lf 35738221977645) (lf 1958095) (lf 1294366)) (node (lf 7969822190145161576584) (lf 56630687883271) (lf 114852675792886373586534460) (lf 7969822190145161576584)) (node (lf 368677) (lf 1522266157846519826) (lf 3162411) (lf 368677))) (node (node (lf 2617319431) (lf 12550840499) (lf 12987084341976450695200) (lf 3211631)) (node (lf 99516071190661) (lf 106115557138589) (lf 1007699) (lf 1753174)) (node (lf 8117414157133615939724) (lf 1794253) (lf 3252619) (lf 8117414157133615939724)) (node (lf 56628540137479) (lf 136904298930391) (lf 3506487) (lf 56628540137479))) (node (node (lf 1677795333) (lf 30239992635415) (lf 6644342821) (lf 3219847)) (node (lf 47830836371463) (lf 12953510047) (lf 8389599349) (lf 47830836371463)) (node (lf 53328528793625) (lf 15906480269) (lf 3326223) (lf 53328528793625)) (node (lf 1532077) (lf 14698569883) (lf 3162439) (lf 1532077))) (node (node (lf 95118293082253) (lf 136901614280857) (lf 1071983720075411622) (lf 100065759117336)) (node (lf 118209782145159) (lf 1441222253865304112) (lf 136905574121656) (lf 118209782145159)) (node (lf 123705863954589) (lf 1712209) (lf 3490073) (lf 123705863954589)) (node (lf 8707709976289488437388) (lf 1135030266232520908) (lf 3490135) (lf 8707709976289488437388)))) (node (node (node (lf 1409392645) (lf 12953460911) (lf 14967038159) (lf 3539301)) (node (lf 15944596496403) (lf 68723839311901) (lf 16040960209) (lf 138549069316126)) (node (lf 10404369013426366930962) (lf 126457663250566) (lf 1139548160517701820) (lf 10404369013426366930962)) (node (lf 3557138469) (lf 52232641372183) (lf 3178801) (lf 3557138469))) (node (node (lf 4765048839) (lf 11363464594523139899412) (lf 123710025179345) (lf 3342703)) (node (lf 1237015) (lf 139101174472861) (lf 679987) (lf 2064508)) (node (lf 86441664234464075638292494) (lf 5436448837) (lf 3318163) (lf 86441664234464075638292494)) (node (lf 126455515504774) (lf 136354476007638) (lf 3178813) (lf 126455515504774))) (node (node (lf 1677860873) (lf 170427993604118) (lf 1603345245595533348) (lf 3383707)) (node (lf 84023517546408279781031942) (lf 1581215) (lf 8389566517) (lf 84023517546408279781031942)) (node (lf 18143888220177) (lf 7449747535) (lf 3195157) (lf 18143888220177)) (node (lf 4094042157) (lf 53332555816989) (lf 3375433) (lf 4094042157))) (node (node (lf 9961593105864873598982) (lf 1116998273120780440) (lf 8389501005) (lf 126454038577176)) (node (lf 18143619768329) (lf 12953526433) (lf 8389615707) (lf 18143619768329)) (node (lf 123705863954577) (lf 6510223437) (lf 3522845) (lf 123705863954577)) (node (lf 7449485359) (lf 53332690034719) (lf 3293533) (lf 7449485359)))) (node (node (node (lf 78582687194285503361908741) (lf 11879686289) (lf 8265145767599913156766) (lf 3539303)) (node (lf 29138736029701) (lf 95509714830349899516968988) (lf 130857723297968) (lf 1490998)) (node (lf 120407194837147) (lf 180324605132808) (lf 70926889590881) (lf 120407194837147)) (node (lf 12080947332) (lf 1540282755446259734) (lf 3326257) (lf 12080947332))) (node (node (lf 13355786375) (lf 11363716799950764670996) (lf 1013431976714698912) (lf 3375481)) (node (lf 17044108140551) (lf 139100905906333) (lf 2007251) (lf 17044108140551)) (node (lf 88521357615255) (lf 7315497029) (lf 3482023) (lf 88521357615255)) (node (lf 162730942447652) (lf 6376104027) (lf 3350935) (lf 162730942447652))) (node (node (lf 84122371432581) (lf 106115288719541) (lf 1612349146651181094) (lf 100065222246416)) (node (lf 100615985504407) (lf 12282355871) (lf 16980549813) (lf 100615985504407)) (node (lf 53330676293661) (lf 7449862223) (lf 3211543) (lf 53330676293661)) (node (lf 11879686309) (lf 12839492372788972978204) (lf 3195211) (lf 11879686309))) (node (node (lf 82209907429036952849072136) (lf 11585104750433446281242) (lf 16980484269) (lf 100066027552796)) (node (lf 1261025489527668744) (lf 5167947781) (lf 2056411) (lf 1261025489527668744)) (node (lf 106113677893777) (lf 14027448465) (lf 3227943) (lf 106113677893777)) (node (lf 11745419407) (lf 52232909938719) (lf 3277151) (lf 11745419407)))) (node (node (node (lf 11074183301) (lf 3557187603) (lf 70925010329633) (lf 3260781)) (node (lf 99516071190675) (lf 103916399665309) (lf 1007733) (lf 138550679928886)) (node (lf 85837127663781805736280076) (lf 745549) (lf 3162371) (lf 85837127663781805736280076)) (node (lf 3691307015) (lf 999917878962176150) (lf 3506485) (lf 3691307015))) (node (node (lf 13356032135) (lf 9002839869819446395028) (lf 843875) (lf 3473785)) (node (lf 47830433718279) (lf 12953542839) (lf 2056371) (lf 47830433718279)) (node (lf 35736342749213) (lf 14832738501) (lf 3383707) (lf 35736342749213)) (node (lf 483373) (lf 6376087579) (lf 3473729) (lf 483373))) (node (node (lf 9887797121271134814221) (lf 136902151184567) (lf 131407143297191) (lf 138548129792016)) (node (lf 118209782161559) (lf 864793395251757214) (lf 206716776947828) (lf 118209782161559)) (node (lf 53330676293649) (lf 14966972615) (lf 3375385) (lf 53330676293649)) (node (lf 11611185293) (lf 139103322218701) (lf 3162451) (lf 11611185293))) (node (node (lf 1204243) (lf 35738222026781) (lf 1957999) (lf 126454307012636)) (node (lf 6789122479188201341064) (lf 6912925767) (lf 114852675792889672658419772) (lf 6789122479188201341064)) (node (lf 123705863905425) (lf 1008921229322190992) (lf 3424553) (lf 123705863905425)) (node (lf 1450033) (lf 123710025162959) (lf 3440993) (lf 1450033))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe4235bc13f05d1 0x12e4121439185fe 0x64c15882398472 0x77c09042438152) (w 0xb340e446b983ba 0x192c30442c38586 0x14fc2f083968c13 0xfcc29fc0f50abe)) (q (w 0x1444259850e8d77 0x14461f983968a1f 0x178235ec40f0739 0x12b412646bf8c9e) (w 0x14e430985a708b2 0xe5c2f285e70a6e 0x168a29bc2ff0342 0x192c32445398c9e))) (q (q (w 0x1b0625e85148b47 0x92a361c4af0725 0x1b1e06486c58436 0x1442364c4f30a11) (w 0x134c36445118176 0xb0416581c88d93 0xb2e279850c8583 0x175a365c64b0b75)) (q (w 0x18b430f46cd8c8e 0xaa416545ed8bda 0x1b3e26b82ca8c3f 0x1392368c64f0bf5) (w 0xb740e446d389a6 0x184c31885e48dab 0x1b6629c85988daf 0x178236dc2c90d05)))) (q (q (q (w 0x180c30045e18da2 0x166a368c5c10c03 0xb6c34a46dd8d96 0x1b8626984e88dbf) (w 0x142a371c403073d 0x14ac2a246e589e6 0x1516323856a8a57 0x8d22b5c5390b71)) (q (w 0x128c11746e78436 0x14bc2ae422f846e 0x128e26986ac846f 0x176a297c4d70d25) (w 0x70c191858b0bf2 0x1ba626484de8abb 0x1bae26b82a90a19 0x16360e185330b19))) (q (q (w 0x137c2cd864b0c71 0x113a377c6e70ddb 0x135c28646f1895a 0x58408046f3856a) (w 0x156631a85588203 0x1a4a377c4cb0ddd 0x1bde33d86f5814a 0x166a37cc1d70391)) (q (w 0x11d428746fb8c96 0x132c26f46fd87ca 0xad615a823c8dff 0x1a82380c2d30391) (w 0x18ea381c6a90302 0x1c1e2de87058c7a 0x193c308470989ba 0x1c3627a83c88e17))))) (q (q (q (q (w 0x70a387c3df0865 0xf8c379458b8b16 0x89426b82b48e23 0x15ae2b582e8856b) (w 0x1a4a326c63d0c99 0x1c56335871384ce 0x192238bc5b905d1 0x16f2365c2e90d96)) (q (w 0x198a2bfc57f0c7a 0x7d40d64719829a 0x145238ec2510e37 0x18d4292471f89e6) (w 0x1c8e00185890e43 0x1c9615082b30391 0xc8c00187210bb1 0x1c9e10d82308e43))) (q (q (w 0xf22394c4a50899 0x922395c11707ba 0xadc0e4472d8436 0x14cc29842a38546) (w 0x14ce30185e68a63 0x13d426145e78b4e 0x109c36882e88e5f 0x1b2e36585008da3)) (q (w 0x8cc36ec6dd05d1 0x12cc1cd85148e63 0x1c6a399c4e709d6 0xec4275471b807e) (w 0x10641c6871b04a2 0x1ccc353425188ba 0x1c7601f871c8e6b 0x117c22e82510e6a)))) (q (q (q (w 0x179e2f3824c84a3 0x174a35dc0bb0d75 0x14f42b445d38c06 0xbc415582c08ad3) (w 0x1494001416582ca 0x14c18b45258a4e 0x1cd6112823a8a4f 0x16a22c2c53d0b09)) (q (w 0x14f42d045a98a7a 0x168639181c28a7b 0x70a391c46d09f9 0x12b412445898b12) (w 0x1ce6252844a8e6f 0x7222ecc5d90645 0xa7c0e442998532 0x19e633c829f8562))) (q (q (w 0x1cee2cd864b0ac1 0x18242be473d81ee 0x1cfe00f823c8afb 0x17420eec1dd0479) (w 0x1d062b285d18c62 0x1cd23a1c2190481 0x16f4175474584b6 0x148428f80028e8f)) (q (w 0x148631885808a3f 0x179c1ca45818aca 0x1d2605e80f48bcf 0x158a35dc1470d75) (w 0x12bc12645638c7a 0x1d2e25783948c7b 0x3da3a6c05301e9 0x62c0dc474f812e)))))) (q (q (q (q (q (w 0x1d4e2b5872c8ea3 0x14023aac06700f5 0x192411987578952 0x3d229ac5350b36) (w 0x85c03d459b8e82 0x1d0602987508c93 0x15ea3acc05301ed 0x1b74118475b8c9e)) (q (w 0xc8c36685f28dbb 0xa9414c46cd87f2 0xaec0e382bc8533 0xc341af85148577) (w 0x13ac25983ab057b 0x117401f826109ce 0x94638d825108be 0x139c39984b30579))) (q (q (w 0x117c22e803f0e3a 0x135412d84e6857b 0x8d4256844c861b 0x126c19e849686bf) (w 0x7de0fb8072867b 0x1a4a22ec0530375 0xe9c274445f89aa 0x12fc0eb823a8e37)) (q (w 0x139a0edc1db0a16 0x135438d471d88d2 0x89439f87448e67 0xe241fd839c8e7f) (w 0xbc40eb82388ebb 0xa6c15581c88ebf 0xaae36f86848537 0x71c11381950475)))) (q (q (q (w 0xf401f82548dbf 0x1d860fa81ae807f 0x1d823b1c035020d 0x37c1d08255007e) (w 0xbc4162829a807f 0xafe15f81c88743 0x18323b0c215041e 0x18c4309460d8c06)) (q (w 0xdd41ff84388c27 0x18463ad861087ff 0x1d6e0cc80af04a9 0xb02305c6310c15) (w 0x84c1604631854a 0x18c6318876585e2 0x18ea3b0c76105e1 0x18ee26d85010c9a))) (q (q (w 0xe5c326c6bf0c6d 0x11623b3c2ff09b6 0x6c11c476985f2 0x131c35740198032) (w 0x1be60f986f88ed7 0xe8a298c5310005 0x6ac12a476d8802 0x1c0616c87008edf)) (q (w 0x1dc611281f504a9 0x8fa3b9c43f08ad 0x10041cf41dd83ba 0x170e2e285c28eeb) (w 0x1dde17f843f08b1 0x159a3bcc2d90e49 0xe403c460d8c1a 0xa740e4477b806a))))) (q (q (q (q (w 0x17142b8429d855a 0x1df638382ea8ae3 0xb5436a477f89be 0xa9410a82f08dab) (w 0x1e0e16a81c88f03 0x7600e81df0329 0x1d1201cc03903ed 0x132c37341df89aa)) (q (w 0x1b9e12d873e83ef 0x76a39fc0c9049d 0x5b43b241db8566 0x5b60b686308e8b) (w 0xa296c52d0005 0x14a400145238a46 0x5e29d80168007 0x9da0e1c5870385))) (q (q (w 0x16b413b45298b56 0x14ee2ea832284ef 0xc8a2c3c5d70645 0x177419145ab8bb6) (w 0xe1e2ef83868647 0x12c21e0c5eb0781 0x193c29444b18c66 0xf0632783c08a53)) (q (w 0x1522258c64b0961 0x180c2b345498c06 0x15be2e2856e8acf 0x5a2a5c5c50a95) (w 0x19142aa40178b8a 0x15ce32285728aab 0x17c22d6c6450b8d 0x191431245c58c8a)))) (q (q (q (w 0x70e32281c28b8f 0xe1a29dc6450a75 0x191c2a043878c8a 0x153e323854e8a83) (w 0x148a2eac6470c35 0x191c2c345238c8e 0x15de31a85768b0f 0x16522ebc62d0c55)) (q (w 0x18b400145958c5a 0x154e2fc85528007 0x17ba2e5c5f90b95 0x17e429645db8bf2) (w 0x16ae2fc85aa8a5b 0x16d22a3c5b70a8d 0x16dc2cb45b58b6e 0x16de26a86e68b2f))) (q (q (w 0xd7a0edc4d703b5 0x1c24176435f8316 0x62c37882308bbb 0x87c10e85a08bbf) (w 0x77400d81948bd7 0x18242ef401b847e 0x222efc4d10df6 0x92a2f7c0db01a2)) (q (w 0x101419545f18192 0x1c1c17445f987fa 0x186e14485dc8c07 0xb7a312c60309b9) (w 0x1ada16fc71f03f6 0x84c15f462b8e12 0xa72109c2f1041a 0x7e403c429d858a))))))) (q (q (q (q (q (q (w 0x7c11d407983e6 0x4a200fc6df044e 0x16820fcc239003a 0x8f20cec19d0346) (w 0x149200fc227003e 0x6843b941a38166 0xb161f78426857f 0x1682316c0b30e41)) (q (w 0x6e4124818d0442 0x102c1c4872a8c63 0x384045440b89ea 0x28408982290716) (w 0x386001855a8117 0xe2e0158229819e 0x14c2319c0bd0a61 0x92a31ac0470086))) (q (q (w 0x163429882210166 0x6340c3819f0336 0x92a322c1bd0376 0x192e05986478446) (w 0x18d632586350c89 0x1a0a322c5210c7d 0x92a327c2c9059e 0xc2a846df895e)) (q (w 0x23c049838a8dcf 0x15a407b80f50376 0x23c078438b8b0a 0x68422c46f18166) (w 0x16a42c286348e13 0xd0e1a1850c8c6b 0x1cae02180b701e9 0x1cd20d1c0bd0345)))) (q (q (q (w 0x24c31947658306 0x18ce07b86f101ea 0x9d40e185af0529 0x11340d882488b5f) (w 0x6a2378c4a9094a 0x16bc27e4785887e 0x13bc36645af8a0e 0x13c428047878a02)) (q (w 0x1b92142c2850f13 0x1e36161878b88ee 0xb0a3c7c0b70e41 0x894137479188ee) (w 0x6e23c9c2390482 0x15a402180f50056 0x17542c847958b0a 0x74c199820b08e6))) (q (q (w 0x14ec30c84728f2f 0x1e6e02381b88f33 0x51c3cec2cf0d0d 0x1e623cfc15d0d42) (w 0x70c2c747a183a6 0x4c22841c38416 0x1e96167868e8f47 0x1a1a3d3c1d308e5)) (q (w 0x120c38f47a98172 0x6cc126469b8d36 0x1eae2b485a901ea 0x11443d6c01301ed) (w 0x2f4291818d008e 0x135c3c647af8166 0x60c3a147b18552 0x1ece304844d0962))))) (q (q (q (q (w 0x1e5401684490a4d 0x18641f78555019e 0x174c0e984730f32 0x3d407b80810c82) (w 0x1e66321856900a6 0x60c22882f50e41 0x2dc174827d0f26 0x1ed626b80eb0d9a)) (q (w 0x114406782f501c1 0x20431c86090f2a 0x15a402980f501ee 0x9f417440e18c86) (w 0x3840c187930f6f 0x1e6435087b507de 0x3dc07a808d0102 0x1324075805306de))) (q (q (w 0x182432185690b86 0x135c1a684e30c72 0x7a433c86e481c3 0x11b426b87970c66) (w 0x149c17a851e8c67 0x80424082bf0612 0x188c2d685c70c66 0x1c2c0e984730c32)) (q (w 0x19042e9834d0c6e 0x3d405e80f70102 0x18ce321856900a6 0x11fc24182bf0d45) (w 0xbd429146798e3e 0x162c13f809a8d47 0xba4001852d0aa2 0x1e4e040845105ea)))) (q (q (q (w 0x8143c981b10c61 0x2f431986790402 0xdbc07b80f50102 0x1ec41b980e100a6) (w 0x16a42e184c90456 0x182432185850ad2 0xfac31b870b0c72 0x18043cf842b084e)) (q (w 0x1162070c4e30c82 0x2e43d24633895a 0xb2434f805301ea 0x1b323c9c6430ad2) (w 0x384357478f8f1e 0x1e660f5824e81c3 0x5743dac64f0d41 0x5c29247b9828e))) (q (q (w 0x111407780ed017a 0x12c4125805f0886 0x16442c982710a82 0x18e410581c30c96) (w 0x9c60e986430b52 0x2f4001818d0371 0x192c12785b301de 0x9c40e081eb052a)) (q (w 0x1b343c384ef077a 0x16a426481d308de 0x190c31c85a30b0a 0x1bc427e444389c6) (w 0xe1a222c5a30c12 0x13c428082710c96 0x16a410581c30b1e 0x74c31c85a30c86)))))) (q (q (q (q (q (w 0x14942d8438788de 0x6e4280818d052a 0x92407780bd0952 0x7040f5864b049e) (w 0x110c19083870963 0x16a4264844503a6 0x190c31c85a30b0a 0x51c0ad87b909c6)) (q (w 0xe1e115815302ba 0x110e23881cf0a0d 0xc22222c2810f11 0xbd40678527057e) (w 0x26c1f780018002 0x3dc07a85870102 0x13f4240846f00a6 0x153c2aa85ad0b8e))) (q (q (w 0x16442c784f1050a 0x190c2b4820b0386 0x110c2e986370e16 0xd3426486390b46) (w 0x138c32086010856 0x8a401685268a9f 0x6e4040818d0892 0x16142b480f701ea)) (q (w 0x155632085d30c86 0x17342d8c3090a4d 0x112405e82bf0a62 0x6e42aa80b3031a) (w 0x13bc27e805301ea 0x190c2c285690d9a 0x19042e986370e16 0x132427186390b46)))) (q (q (q (w 0x6342924555869a 0x3d40dc80b1016e 0xfbc378c5d900a6 0x190c2c285690aaa) (w 0x1904300842b069a 0x1ce427e455589c6 0x155239cc46f065e 0x8ac2a781ef03d6)) (q (w 0x18041c3842b0e72 0x18e430485a30c82 0x26a2a7c4c909c6 0xfbc280828f0002) (w 0x3d42ae808109de 0x18bc240805301ee 0x16342a982370b96 0x1c2c32185690b16))) (q (q (w 0x1ce41a685d30c6e 0x182432086010856 0x138c31c85a3088a 0x8ac2a782010992) (w 0x18e42d183870886 0x26a000c4c909c6 0x1e1422744458dce 0xdcc000454f8372)) (q (w 0x190430083870856 0x1a12000c4e301c2 0x16a425843878826 0x168c22186430b0a) (w 0x1a8c22744b18c72 0xe1412481b1033e 0x140413885870956 0x1644278822106d2))))) (q (q (q (q (w 0x12c410585af0386 0x54c22186430b52 0x168c39c815b02ba 0x108c3dc86390c12) (w 0x18040708001084e 0x132411584e30c82 0x38634d869e8003 0x1162138c2c70db5)) (q (w 0xb6c3424385805a 0x9c607082710963 0x154e0f781eb0ee5 0x88429180bd0f55) (w 0x155610581c30b22 0x18fa2e5c6790d49 0x10fc270844d0c16 0xa6411c460b8992))) (q (q (w 0x6c4305425784ae 0x120418f87730f4e 0x18dc385855307f2 0x115214cc4c909c2) (w 0xa641abc35306ae 0x17542e285c70c5f 0x154c10585910b1e 0x10fc27086370e16)) (q (w 0xbdc22745c78992 0x17d43668525031a 0x92405e84ad07f2 0x82c0f5864b049e) (w 0x16a41fc85f70b2a 0x165631c86090c86 0x17543d587a70f5d 0x82c0e185910442)))) (q (q (q (w 0xc6233cc31f0ad2 0x14c42e686858612 0x6e234dc1b5031a 0x2f434d86a380a6) (w 0x16a40f5864b049e 0x19042e986430b0a 0x165433c84c909c2 0x18e430486430b8e)) (q (w 0xc622cac4c909c2 0x2f40598523008e 0x70c2c882210f56 0x6d418c46798416) (w 0x7ac35186410ba6 0x174c2ca83530cf2 0x138432186410b0a 0xfac26485c704e2))) (q (q (w 0x171e22287588b2b 0x171a33cc0470f59 0x19e41df869b823e 0x1b34088869a8d9b) (w 0x2cc33c85250ada 0x113422884ad0f56 0x15a42b787950c12 0x9c427086430c72)) (q (w 0x7440e681cf0c16 0x8ac2ca81bf03a6 0x14c2088c3eb0992 0x63407b80f50102) (w 0x7ac35181bf836a 0x74619185970416 0x7a42a9825701c1 0x20429285930416)))))))) (q (q (q (q (q (q (q (w 0x63407b80f5011a 0x153a0f4c183036a 0x148c2b9804705ee 0x95e10585910b1e) (w 0x2c412b81eb0d45 0x1cac0e881e90e9a 0x15a42c286090e16 0x138432186390c6e)) (q (w 0xb2407041d18992 0x7440e981cd0c16 0x15a43a641d18d42 0x138412bc64303d3) (w 0xfbc1fa81d10172 0x107420f84c90222 0x428e851707d6 0x74601583848223))) (q (q (w 0x17542eb85f50c5d 0x33c2ab855b0ab2 0x3d407b808103a2 0x190c31b85690e16) (w 0x1324138843f09c2 0x1bc03a427187d6 0x17dc291852b001e 0xa6434242f78be6)) (q (w 0x14c430e86290b9a 0xbdc32085d30a4a 0x132427086430a96 0x151c31142998406) (w 0x114403a847300de 0xa640c68013001e 0x81c17b83f9063e 0x1824321854b0406)))) (q (q (q (w 0x1be26484e10c72 0x1bc14cc3530631 0x3d407b80bd0166 0x190c32085690ba6) (w 0x134264827109c2 0x111402d878e80df 0x4b40588075001e 0x152c39580f501ee)) (q (w 0x8ac27086430ad2 0x16e037804d0992 0x3d4138c5690c85 0xc7e05c84e105ef) (w 0x1bc1f783f500b5 0x147420f841d0222 0x109202dc0010a2e 0x1e5c226406f86e6))) (q (q (w 0x1eac3cc81b5095a 0x4462b485a901ea 0x1e9a1c2c4130d1d 0x145c3c9441d8666) (w 0x6c43a18248883f 0x72c161452b8306 0x114433c85550a8f 0x14ac0dc81eb0f2e)) (q (w 0x107c295c4d70552 0x1c2c2c285a90b96 0x182408880b30c6e 0x23428e85170c72) (w 0x1384321856901ee 0x14ac1c2441f8992 0x16142d4841f070e 0x18e430481110166))))) (q (q (q (q (w 0x3dc046851d0a2e 0x132427086430ad2 0x10941b9879f00a6 0x138432086010f3e) (w 0xe1628e84c90f6a 0x1a8a087c10f0265 0x82c0e6860b0352 0x149429185930aea)) (q (w 0x6343d1441f8f2e 0xcbc1e086f08a57 0xd442268451094a 0x3d409781b50366) (w 0x107c04280830162 0x1e5c3ac852b0e56 0x6fc3cd40838992 0x21630c86230a3e))) (q (q (w 0x42c1b783690bb1 0x1d6429584450a4a 0x4cc0588085083a 0x20c0f581ed026a) (w 0x1824300872b084a 0x19042b485850ae2 0x138432186390c6e 0x20e0a384c90456)) (q (w 0x1382085c72b037d 0x4be26485ff0e0a 0x4ce34f87b10d29 0x20c0a3812f00dd) (w 0x1094026811080df 0x15a4304860101ea 0x138432186390c82 0xe140a3806f0172)))) (q (q (q (w 0x428e851700b6 0xce422840018992 0x2cc291405b866a 0x18b43d5406f817a) (w 0x113422884ad0cf2 0x15a43ca805b0f42 0x18608e80608107 0x44612084bf0a19)) (q (w 0x1e8208ec4d70552 0x1634311412f8672 0xf3c04d41bf8f4e 0x1d42a18060865f) (w 0x152c05e85550a4a 0x15a407a80f70102 0x15342e283f880c3 0xf4c222809b016e))) (q (q (w 0xc7604083b7063a 0xedc097852b0f1d 0x1bc126412f8102 0x70c10582210b22) (w 0xcd6224831a80df 0x135c27987790a19 0x4cc16486a506a3 0x159c32084e0870b)) (q (w 0xe161e583848783 0xcbc19183d30889 0x2f429880030aa2 0x15a407a80f70166) (w 0x138a1e7c4e10c86 0x135c08843d384e2 0xfe61c385ca8223 0x2341fc811d0f49)))))) (q (q (q (q (q (w 0x1c2c07a80f70172 0x138432186370ad2 0x13240c181b5070a 0x16d414b411d8796) (w 0x1e9c0df862304ee 0x24c1dd83b903a6 0x1c141e780830a56 0x7ac2b480f700b6)) (q (w 0x7a42c281b9048e 0x138432186390c12 0x151c03040838992 0x16c1b4831906aa) (w 0x1862c281b903d6 0x24c3d385ed07ad 0x20c19080610a56 0x174c2b4822b01ee))) (q (q (w 0x2e41fc805b0c82 0x190c31c860903d2 0x132427086370e16 0x1e9c39b844c80c3) (w 0x2cc03081b3010a 0x1e54304805b03d2 0x18e42d485690b0a 0x4741c284e10c86)) (q (w 0x18600084c90f3e 0x20e07a812f01ed 0x1a3a042c43f03a1 0xa64041411d85b6) (w 0x182400084c90836 0x6d432085d30c72 0x147427186430ad2 0x1a0a041c06102ba)))) (q (q (q (w 0x442070c0e10826 0x214070811d0f6e 0xcbc19140858452 0x1cac08580030aa2) (w 0x170c1e5822b010a 0x6340c186370e16 0x3d407b8081011a 0x138c3218569036a)) (q (w 0x10a41b4815d0a3a 0x190430080010106 0x1840ae851d09c6 0xcc418e84288107) (w 0x63407a80f70106 0x574000822b036a 0x190430086430ad2 0x20e030851d09c6))) (q (q (w 0x6a2042c25709c5 0x188c2ba87a70c16 0x3dc04085310a46 0x16142b480530372) (w 0x182402d86430f2a 0x21426484e30c72 0x38628e815d0402 0x10fc30c85730351)) (q (w 0x6e4228844f0f4e 0x16c07080470cf2 0x426480830f2a 0x16142b4820102ba) (w 0x138c31c86090c86 0x8e2041c0610a3a 0x6d407b808d0f6e 0x9fc2e340e18306))))) (q (q (q (q (w 0x804296858b05d2 0xc842d8410b840a 0x18842d685db07ae 0x68404987a70c32) (w 0x19e40dc80f708a2 0x214059810b008e 0x9bc070879500b6 0x8ac0758083048a)) (q (w 0x57417080010992 0x190c2c285690b86 0x19042e986390c12 0x16e030851d09c6) (w 0x18623881cf09fd 0x16cc14a833509fd 0x92405e80030952 0x1bc0e087990c96))) (q (q (w 0x8ac0ad84210f72 0x18e42d186430b52 0x138c32085d30992 0x6d40e683d50a2e) (w 0xc62001c18d0362 0x1534016853b06d2 0x3dc040809b088a 0x8ac001806f81ea)) (q (w 0x190c2b483cd07a2 0x145c27186410ba6 0xe0c681b507aa 0x634001815d00dd) (w 0xf341e8822b036a 0x19042e986430ad2 0xe1ea851709c6 0xba2037c0810889)))) (q (q (q (w 0x20e33c845109f6 0x20c042c06f0eb1 0x18242b485c30456 0x1e5426483d50c72) (w 0x145c271864302ba 0x26e14082e88107 0x5742b480830e99 0xc28b84e30c86)) (q (w 0x43a041c00100b6 0x8ac04240e183da 0x82c2bb85928217 0x7ac21f81d30352) (w 0x19e40dc844f08a2 0x1d2085c10b008e 0x8dc1b680cf00da 0x6a42ba85790b0e))) (q (q (w 0x3c33c844f087e 0x6e407b8081088a 0x8ac085804d0406 0x15a43dc87950e9a) (w 0x432007c54b0b0a 0x82c13b85910a8a 0x12940e984fb0386 0x113c22881eb048e)) (q (w 0x21402386790372 0xc6a036c0b30172 0x1bc33c807586e6 0x7a4036804d01ee) (w 0x15a41e6822b0f2a 0x182036c3d50b0a 0x5a030c4710e52 0x1504291805f05ea))))))) (q (q (q (q (q (q (w 0x6e40f5820b0b22 0x3bc07680b3017a 0x88412540178b0a 0x18400b87990386) (w 0x20c007806d02b6 0x18242d185d30006 0x18e432087050b52 0xf341ea84e30c86)) (q (w 0x402d851707a2 0x10c3a440018992 0x63402381bc8007 0x14743be84e2801f) (w 0xac03740178002 0x16e0dd80f501ee 0x15a42c2800f00a6 0x145c1ea84e30c86))) (q (q (w 0x135c357405f8456 0x1b632281bc80c3 0x1be07b85810379 0x1aba041c48308c9) (w 0x17c35080610c3e 0x5e00b83cb0002 0xe9202fc15d0d41 0x1e7c00b40858826)) (q (w 0xefc02e811e802f 0x149429883230a86 0x61c1b7836906e6 0x10ac213802b0102) (w 0x3dc00781bd0376 0x16142b7860101ea 0x138c32186410ad2 0xbe41d2405d80a6)))) (q (q (q (w 0xc2431a85cc817b 0x112418b831b06d2 0x6840cd819f0b5e 0x19042e9815d02a6) (w 0x16140de81870376 0x18e42d180530c86 0x193c067c4c909c6 0xe2a076c1470456)) (q (w 0xc8c2c583ef0336 0x3be2c281bb050a 0x9f413a83bd0f65 0x132402e83230b12) (w 0xdbc213834d0c72 0x61c04686010856 0x2042928531037a 0x15a407a802b01ee))) (q (q (w 0x3c32080530376 0x111c27186430b0a 0x6840cd83090a4e 0x11cc29185c90716) (w 0xd34298852d01de 0x132431c85a3084e 0x3dc040851f0c32 0x6ec2b480f50056)) (q (w 0x10ac1b7800f0ba6 0x6f40c386410c02 0x138c321858500a6 0x1741f7832280bb) (w 0x14c429680ef00c2 0x16c0158081030e 0x3d407b81bd0376 0x109c1a6805306de))))) (q (q (q (q (w 0x168c300800f0856 0x18e432085690b0a 0x411584e30c86 0x1c7a007c0170992) (w 0x176207805b890e 0x1e92040c51d0d41 0xc7c09940ef8f62 0x14c04080ef0592)) (q (w 0x1324007851d0a2e 0x206309863e801f 0xaac1c385cb09c2 0xacc3c5410b8992) (w 0x33c1fc410f89ae 0x51c11584b10d2a 0x138c31b870b02ba 0x33e00780170002))) (q (q (w 0x57406785170215 0x3b2067c00f028e 0x4067800f002e 0x33c007814701de) (w 0x428b80ee8003 0x6067800f028e 0x3e038837700f5 0xddc242830b06c9)) (q (w 0x162a00bc41100e2 0x1a9a038c201040a 0x1c02000c6ad0002 0x16f417440cf821e) (w 0x18440dd40ed8ac6 0x1134252850481df 0x13340e981cd039e 0xb0a085c5a30c12)))) (q (q (q (w 0x15f40dc4111842a 0x47621f81a1089e 0x47e2af8539049d 0x1e0a097c2d9053d) (w 0x4ce087871f03f6 0x1eda0c3c60d01ed 0x242b185b70b7a 0x2bc07380e301ea)) (q (w 0x4bc3b281b88367 0x142b280ab0a42 0x6640d780f7000e 0x6cc0ee8255011a) (w 0x1abc16c87010a36 0x89426a80eb019e 0x2ae186846904b6 0x135439a85b70329))) (q (q (w 0x11dc285412f84b6 0x1a5a0cac1c90e4a 0x1a8400080530156 0x145425d84628157) (w 0x1aac0d9c4690906 0x14e412781990342 0x70605c80f50abe 0x94428a84bb08c1)) (q (w 0x6ce23481b30906 0x9240e6c5a90c2d 0x11fc10c81d18ee6 0x171a0f6c5150986) (w 0x14e42b3864b0006 0xa7a105c57b0b06 0x60c120822985ba 0x8ac08d820b0372)))))) (q (q (q (q (q (w 0xf5414786ca848f 0x192c31842518a36 0x242af80210a72 0x2a4100820501ee) (w 0x82c12381bb011a 0x8633d822b05ea 0x39438587690749 0x2a407b80090abe)) (q (w 0x60c1148241011a 0x19ec0458021023a 0x7b425f84ed04a2 0x10fc09986af099a) (w 0x80431840218342 0x1614175864b0006 0x72c2e185a90ad2 0x12243b987830c2e))) (q (q (w 0x68401086c108fe 0x146c0d986ab0882 0x1a1c26a81330d5e 0x47c07a40038382) (w 0x1a8400180008043 0xb92001c0ab00a6 0x104c343408b8afe 0x39601080b9011b)) (q (w 0x11a4041839b09c9 0x6840cc84d50d56 0x2ac029800101ca 0x3bc22c40038006) (w 0x3d2055c43f0342 0xb2434b40e58b02 0x4761ea842681df 0x47e10a820f0391)))) (q (q (q (w 0x68416787a90041 0x139c23480530d56 0x1962010c26509aa 0x8407741c186e6) (w 0x2f2001c0010006 0x5b432c4021815e 0x56c02f82650d0e 0x60008003028e)) (q (w 0xe2dc85390495 0x1b9205ec5630e8d 0x2bc127416d8686 0x85c108878283db) (w 0x83e03481288417 0x1a9a114c4190761 0x1de409740018002 0x142c0f081de825f))) (q (q (w 0x13542798779025e 0x77e105849a825f 0x91e13284d509cd 0x112a03ac04f00e9) (w 0x94626682f308de 0x93212bc3570851 0x162429681a3034e 0xd2c22a41a78b16)) (q (w 0x120212bc257069e 0xfd421442758c4e 0x9fe204839c84ef 0x18ea14ac0b9049d) (w 0xaf42314297894e 0xa2c27f429988c2 0x116c1b0830e8557 0xaf604481188567))))) (q (q (q (q (w 0x1902184c3ab09d1 0xa943af431d8c02 0xeb4370431f8586 0xa7614e87608643) (w 0x1b8a159c2b30a29 0x412197c3a901b2 0xe4a082c255006a 0xb0a19ac4270bc2)) (q (w 0xfcc21443438f02 0xd9c24c434b829a 0x2d405f8530869f 0xd5e36b845886ab) (w 0xf341f683810669 0xd960608394866b 0x1d321b6c5390c6d 0x10da1bbc0c102ba))) (q (q (w 0x120c28a438586fa 0x182431c84e0870f 0xe6e27987108717 0x9aa1dcc2670479) (w 0xc17443bb8456 0xefe10482ea8007 0x13aa1dcc4d50771 0x13921e7c3ad04d2)) (q (w 0x5bc21c43d788d2 0xe7401e839e87eb 0x10460a682ea87f3 0x10d220dc3a709c9) (w 0x86c119441d8302 0x10860f98498883f 0x13a2223c3fb0e19 0x112e133844989aa)))) (q (q (q (w 0xfe21fac40707e9 0x1a403e44518712 0xfcc213445b86f6 0x118e187839c88c3) (w 0x412232c389073d 0x134c273410581b6 0x11c61d684e888df 0x16a237c46908dd)) (q (w 0xa2c174405b880a 0x27c053800888e7 0x27405180088903 0xf840348122813b) (w 0xce41db832280d3 0x57c0a686548147 0xce60ae87188247 0x111e1ec8389088d))) (q (q (w 0x92a242c4cb09c1 0x14e406084a58d86 0x9e40e444b18d7e 0x78e286850903c6) (w 0x9fa261c5eb0465 0x354080427f8712 0xdcc0a5842881ab 0xebe1d781028203)) (q (w 0x3c21e0c3c101e1 0x96c22440ed81da 0x1416147862a8893 0x8fa138c27101ed) (w 0x99c18444c18982 0x120c14c452b89aa 0xc8613083208a77 0x10ea2a0c3e30a19))))))))) (q (q (q (q (q (q (q (q (w 0x12d414c454386b6 0xa66234848309ce 0xfa29dc4690a75 0x1b8201fc4b70972) (w 0x1bb4118454584d2 0x152e23b850e8a8f 0x190c2a7c5a90e59 0x5fc1be84388aa3)) (q (w 0x155e26986e48aab 0x1a22acc4c909c1 0x13cc0b6406982f2 0xa5e250829682db) (w 0xd7a250c4cb0c35 0x135c0ca435f89a2 0x156e0c586ee832b 0x49e19f8341024d))) (q (q (w 0x10fc0c584d1089d 0x14521a0c38b067f 0xe2e259848b080a 0x113a2a7c1a10a9d) (w 0x13442a7860f0622 0x10fc0d084590372 0xe0c05a83948623 0xecc21a456f85fe)) (q (w 0x7bc39b84568ae7 0x115617f845483df 0x3040794457887e 0x10041d485548aef) (w 0x2d605a83928aab 0xc7626d831d0855 0x2b22bcc36d0495 0xe52003c007000a)))) (q (q (q (w 0x73412640ad85fe 0x40a2bfc7770afb 0xc72081c0d3013e 0xf5432f458186e6) (w 0x55433a458d8ca6 0x52c329458f8caa 0x10d20a0c58f0282 0x10041d2414b8a86)) (q (w 0xde41f084368a87 0xd7e304835e8b1f 0xce01980370745 0xfde05d83f70725) (w 0x164605d814501e9 0xcc62148331084d 0x15721e1c3c3082d 0xeac335459386d2))) (q (q (w 0x15b407045958d4e 0x38629685250b16 0xafa08ec1570239 0x62c11a40818102) (w 0x16b604a867a8b2f 0x10ee0c083a90875 0xc3a2d7c2590ee1 0x17622d8c3590906)) (q (w 0x92a1f8c3f107da 0x119a2d9c21b0182 0x62c0de45b5835a 0x17160d0872c8b6f) (w 0x11522e3c4b70749 0xec3b145c9895a 0x30436f83648b97 0x18dc35f86430b52))))) (q (q (q (q (w 0x87410f819c8b9b 0x118e1fc8462833b 0xe8a2eac6330491 0x8b417645d781b2) (w 0x15ae2b585b2845b 0x176e12484af0721 0x17860c584d10461 0x1c822f5c0130889)) (q (w 0x87411845ed8122 0x17d611082488be7 0x67e2c4819f0a49 0xc522fbc15d08e5) (w 0x15406a431585e6 0x164e1e6859281ab 0x10aa2ffc34f0851 0x17c2305c3d106de))) (q (q (w 0x18361f980c90d86 0x1cb2065c0cb0a49 0x138a308c2e70362 0x6c411846198c06) (w 0x16a429e82e70e5a 0x57c1df41b18b86 0x14c418383948c37 0x101c1c2435586aa)) (q (w 0x6f40f581a88c3b 0xbc0dc41a98372 0x1a4416d86808c3f 0xa1c0c7822e8c43) (w 0x19841cd8672831f 0x1a22143c6650cda 0xac40fc439b85b6 0x29415381f88c47)))) (q (q (q (w 0x96415a462784c6 0xe6c34c42b5814a 0x18a612c82548737 0x189a154c2a905e1) (w 0x894314462782e6 0x6a62ba81a88c53 0xaa2101c2030b11 0x1a52154c2630302)) (q (w 0x80a2bac677055e 0xa0c2f94203840e 0x17ce1318238840f 0x6e2014c0290c3d) (w 0xa41ca802b004a 0x187e06286468053 0x18b61318181063d 0x1b1a317c4bb0a29))) (q (q (w 0x1c92318c6430b52 0x10fc226463385ba 0xb7e11382de8c6b 0x10dc287848f0e3d) (w 0x14042548230891f 0x18ce31986ce8c77 0x722247c2a3091d 0x4a40928067022a)) (q (w 0xb5c16881c8822b 0xb461b08514824b 0x198405080a90011 0xd861ba843685af) (w 0x78a31fc6d70159 0xd5c1b2464585b2 0x29414f823886af 0xd9636b8456814b)))))) (q (q (q (q (q (w 0x191e1ed83e10655 0x92a05ec0bd01e9 0x17942d486130b92 0x1c7c23f80ad0bd2) (w 0xf641ef832a8b93 0xc0618087208bd3 0x3c21b2c3650721 0xa6c178464f828a)) (q (w 0xc1439042f182e6 0xeb421c4305860e 0x193e05d864e860f 0xc4232fc4770f05) (w 0xabc2a046658e16 0x181c2c286648a83 0x10fc0c5844d0c1e 0x150626985408c1f))) (q (q (w 0x3ca332c4770e01 0x1e4424b46738e76 0xb0a33cc1110906 0x1cec11742ad855a) (w 0x1a161ee850c8d03 0x197e2ab82dd0cbd 0x11dc347c1d9092d 0x1a6e15b87008d23)) (q (w 0xec234fc6650dc9 0x139e27384e504c2 0x13a2351c3e30595 0x10c07a46a584c2) (w 0x9e613c82b88087 0xa8c0e4847b0a1d 0x6160c282308573 0x187223dc4d302d9)))) (q (q (q (w 0x132c20f461d82de 0x4ce2098132883f 0xd020dfc1d3037d 0xe041fb43418992) (w 0x47628d811c87ef 0xb7a155c4cf0555 0x6940f742df844a 0x123e1f1848e83df)) (q (w 0x17da188c18b0621 0x134430745f78a36 0x15de02985768c1f 0x1b2e16e82d50329) (w 0x1162366c6d90b89 0x13cc36546cf839a 0x97612e829c8d97 0x3041ab84ad0bcd))) (q (q (w 0x1340ac80bc853b 0x135c150801e809b 0x78c0f9849a803f 0x11a41eb842d085e) (w 0x13cc26983870906 0x1e0ba8006817b 0x120c38086910d3d 0xa86189842883e7)) (q (w 0x1ab2189c4a303e5 0x11ba189c31308d2 0xb84189869d04d6 0x8bc0c884c28627) (w 0xd7a0c7c4d1031e 0x7cc34a41918df6 0xc4c23486790946 0xb6c34343138d5a))))) (q (q (q (q (w 0x14c1e980f686af 0x1a1a1e9c31306bf 0x51c02f82c7858e 0x195c2ba874480bf) (w 0x17c34a826d0d06 0x5740a3815b02a6 0x17e18984d907a6 0x19aa079c05301e5)) (q (w 0x11b40c8405f80be 0x19ec1f182b70a1e 0x1a843438151024a 0x138c02f86390d52) (w 0x188418983d30176 0x190c2b480f30176 0x17e34b831309c6 0x15a407980bb058d))) (q (q (w 0x17c18984e30c86 0x19ea02fc66b0d2e 0x5142b540f387c6 0x56e2688596824b) (w 0x15dc2af85390b65 0x17e335869300be 0x6f20c8c1790709 0xbcc18042b78412)) (q (w 0x6a2163c31b0632 0x2fc02141a98a46 0x2fe11681bc8087 0x1bf2116c6850655) (w 0xcac34b83018d36 0x18dc1f583fd0962 0x1bfc279838700b6 0x254356867b0d52)))) (q (q (q (w 0x8c070431380be 0xba417580f504e6 0x4d41fb81cb0d42 0xb2405d81470262) (w 0x12c434b83570e02 0x170c2b485710d7e 0xe1c321863707d6 0xc4c35686ff09e6)) (q (w 0x17c0488097012a 0x170c2c280be8047 0x3860f48604817f 0x4c624584150e3d) (w 0x4d61928327082d 0x4c4151847b0459 0x4c627984d305ba 0x7a634d86650aad))) (q (q (w 0x17c04a822d8cf6 0x49435042738046 0x134c351854104fa 0xa84288412589e6) (w 0x159c299860101ea 0x51c1f985b30b4e 0x9cc34b81250d52 0x19ec09886870176)) (q (w 0x8e011805f012a 0xe041c9405f8d26 0x147c2a68098824b 0x17e02f866a8133) (w 0xc42139c21b0bc1 0xa862d285210c26 0x1212188c2ad0f19 0xdbc18a43138c62))))))) (q (q (q (q (q (q (w 0x16a435f84a4862b 0xc6e27086430c6e 0x1afc30643278992 0x1e442ab43818a72) (w 0x76424c43d3855a 0x1c7c1ad83e388ee 0x10b615085c4882f 0x3da23dc53d0bc1)) (q (w 0x166c18c44a58d02 0x93425586ce8987 0x12bc2e444d78bce 0x68429b84d707d6) (w 0x12bc26b451185fe 0x73415f429d853a 0x121c20b870089af 0x147e1fe8386882f))) (q (q (w 0x1dda291c0530b21 0xbd422745378342 0x1d6c3bb444f831a 0xbfc35f870b072e) (w 0x107e04a841e8a83 0x11fc1c884ab08a9 0xa76060829c88ab 0x12ae31b870b0a6d)) (q (w 0xa722a6c1a10539 0x164214ec1a105fe 0x14da258c4b10abe 0x1a1a2b5c54f0c2e) (w 0xb3c34b85718d8e 0x121432185a90592 0x147435083110a5e 0x15d61e986ac8623)))) (q (q (q (w 0x6522bbc6a90622 0x1a4c38a82dd003e 0x185c064854f0d0e 0x13cc29b854d0a22) (w 0x7e17f83110d5a 0x115c257847b0c2d 0xf0c38f847f06ca 0x1aa41c6868707e6)) (q (w 0x9f420b82db032b 0x199434985090a16 0x1aac00f8697025e 0x13cc18886ad0946) (w 0xe04343401f8d52 0x178413c85990262 0x120c234827d0d22 0xe0430341318436))) (q (q (w 0x197c2368687089a 0x62c26881310aae 0x1a5c07582670e2a 0x14ec27383b1087a) (w 0x7c237846907ae 0x1ab4251838d0aee 0x97200fc6a90622 0x32418d41318302)) (q (w 0xe1c1f584070d0e 0x18dc38585370d56 0x191212ec4f309c2 0x9e602d85e909e6) (w 0x11b4380868f0a1d 0x11ac22b863508fe 0x1c2c31c86090d56 0x16c2f484e10c6e))))) (q (q (q (q (w 0x1a5c13c852f0316 0x7c35684c904ba 0x143c1bc83e28623 0xff423b831b8656) (w 0xc4424183870e02 0x97434b805b0bd2 0x1ab4264801f09e6 0xc461bc832a84bb)) (q (w 0x1cfc34986330d0d 0x68430b85a90a9e 0x16c35585e90a6e 0x2f600f825d017a) (w 0x2f434b84d304f1 0x78a00fc25d003e 0xff405ec71f0912 0x17a428484750656))) (q (q (w 0x97626984f300b6 0x1ba213cc54f0c85 0x14415b43658956 0x17ec0a68460856f) (w 0x8440e443c38702 0x31606280ca8393 0x1ddc2c381f104e9 0xbfc29340cb88ae)) (q (w 0x84604a83c083e3 0x1ada13ac6df0159 0xe0c05a43c18512 0xf8e31f8458816b) (w 0xf9a21ec5410e2d 0x48419d8431078a 0x13aa218c07d0252 0xaca22bc3a704a6)))) (q (q (q (w 0x12cc25b839d07f2 0xe9c20084e909d6 0x9c613884e088b3 0x67a230c4b70739) (w 0x11b4155419b8336 0x142424a86d2833f 0x1ab427a83d909a6 0xb1a155c3d90866)) (q (w 0x24c2e9831905f6 0x1ba41388641011e 0x19ac32c804f0992 0xd9c1da801f0cf6) (w 0x111c09b8464811f 0x5bc155808f0d4e 0x10d409d816702d6 0xc3a047c3d90866))) (q (q (w 0xe1c231409387f2 0x4de27a83290712 0x18aa0b5c3c10a5d 0x170c0b5850d04fa) (w 0x7c26484db0c86 0x1a1c33d86a10d4e 0x10d427a841d02ea 0x9c609b808f07b2)) (q (w 0x7c26482f709b5 0x196435380bb009e 0x9c41be86870cd6 0xf6421a813b0866) (w 0x1392047c137011e 0x1ab42848433092a 0xf6427a808f0946 0x3d40108318811f)))))) (q (q (q (q (q (w 0x190c32085690ba6 0x2c405b85308043 0xdc407a874f0646 0xecc027802106d6) (w 0x190c2b4866b0286 0x23c1da84d9090a 0x13d41ec86f30d26 0x1a82010c3c70cb2)) (q (w 0x143413e82af0c32 0xf2435384b7003e 0x13d41ec8021088e 0x64433586590286) (w 0x15ca010c3d90d0e 0x136401081670816 0x7c02f402187b2 0x17e16d8696809f))) (q (q (w 0x941728553031d 0x15a429e870b01ee 0x18dc04a82110b86 0x138429780258c86) (w 0x1c7c35581fb03c6 0x143209bc3870992 0x4dc13e82890a5e 0x1a1c05c8210826f)) (q (w 0x132c16482cf0d2e 0x4dc35086eb0d26 0x10dc1be8658826f 0x19ec09b813b029e) (w 0xf6427a80210cd6 0x4de16785708043 0x1a5c34983a90d4e 0x136c32185a90262)))) (q (q (q (w 0x1a8437586930996 0x1a9c00f84f507b2 0x4c604780210752 0x190c1c3854f0d55) (w 0xea4353801f09c6 0x50e01084f5011e 0xf640a186330d25 0x9d41c386aa8287)) (q (w 0x1afc0a186870192 0x138c32186370b52 0xea4353801f09ea 0x123a0a1c08f0042) (w 0x170c0b5867b02ea 0x1bfc16c864303c6 0xd4416d86930d0e 0x1a5c1d486a7003e))) (q (q (w 0x13d401081310286 0x1952010c08f07b2 0x6f2098c159028a 0x62c029875103d6) (w 0x6041ff85e88287 0xc4421d414f8752 0xea421a83fb0296 0x141a0a5c14f0302)) (q (w 0x107a0a7c503093e 0x3407841598526 0x85c03e40f181ea 0x5ae148818482cf) (w 0x1dfc26f836d0f31 0x88401385a0830b 0x92c12780f101ea 0x16a43258569030a))))) (q (q (q (q (w 0xa7a013c4df0c86 0xee400d801d00f2 0x19ec37b8171047e 0x17ec080811d0cb2) (w 0x8ac13083f30a82 0x112200dc4d5044a 0x146c00d4079875a 0x6c03c86a88037)) (q (w 0x6e355812f0d5e 0x1a9c13084d50611 0x1c0407c81dc80f3 0x1c0207cc22504aa) (w 0x6ac240812f83ba 0xb243504185844a 0x3e40c2801b031f 0x135413082db0d0e))) (q (q (w 0xa6200dc44900f2 0x95c065407984c2 0x1abc28d8251066a 0x184c2fd843f03d2) (w 0x178c2f286bf0c12 0xbfc1f9814d072e 0x1a1c05783ad0d52 0x1aac06f86a701ae)) (q (w 0x6f207cc67b00f2 0x8240c5808b8116 0x10402b86590292 0x2406b86870212) (w 0x36c33d809d01a2 0x3e437086af0516 0x27600d869304c2 0x146c35284b90879)))) (q (q (q (w 0x4ec0ba86a907e6 0x1b84357828b013a 0x1a4c130867b01f2 0x1a9c03c86ab0036) (w 0x27606b868701be 0xfcc28d83d50da1 0x14404540f9827e 0x1940b3408b8412)) (q (w 0x19641be817f00ae 0x1c0407c86a90116 0x2406f86a70316 0x1a4c14480d101b6) (w 0x1a1c04e813f0036 0x105c0ca406581ae 0x13cc33285570a12 0x19435784d30642))) (q (q (w 0x1a9c06b80790d56 0x1a4c04e828901be 0x1b72032c18f0036 0xa2404ec43d0432) (w 0x8b40a684d10316 0x1aac00f85750d42 0x1b84075859500f2 0x136413083210d52)) (q (w 0xd5c357801b0d26 0x35c1f9835681af 0xc8437086a90b2a 0x35e13080eb0d5e) (w 0xa2c0a6818b0139 0xfcc16486a10a36 0x1aac13082db0d0e 0x1a4c06b84cf00f2)))))))) (q (q (q (q (q (q (q (w 0x1c2e5409d8036 0x9540fa81af020a 0x9841d686a50972 0x1c04e86a8800f) (w 0x1e00d807900ca 0x1e4130803f0611 0x3ac00385950d4e 0x2b41de80ca800f)) (q (w 0x182435f870b04a2 0x130c2b0855f069a 0xbfc21f853f01ea 0xfe0a283568037) (w 0x14c16486a10036 0x1c335825d0d5e 0x6c05d83568037 0x126a00dc0070cd6))) (q (q (w 0x11a4241837d042e 0xa2c0a2808b0cb2 0x19ac16487010d42 0xb6c343818b000e) (w 0x1c115804f0d5e 0x1a4c12d8298809f 0x6e00d86ab009e 0x139c027c4b50a75)) (q (w 0x196355838d08d2 0xbfc02986bb06ad 0x19ac00d86a900ca 0xa2c2a3401b800e) (w 0xea421c4065898e 0x22e200871e80f3 0x27628c828f0c31 0xa03cc40100f1)))) (q (q (q (w 0x482065c21b0516 0xfec1fc40d780ce 0x168c3ab85e081f3 0x168c31d41058df6) (w 0x52417641098df6 0x83414d41678412 0x616115819682eb 0x656267828b0db9)) (q (w 0x3d20cbc1a10afd 0x1d42015c0450056 0x482072c05301ca 0x4620d5c0870112) (w 0x28c27f4119878a 0xd541a985a30212 0x87c3618097072a 0x8c411784a9095e))) (q (q (w 0x18e431b853d0d7e 0x28e26386ff0c86 0x25c084c2830335 0x7dc393816b0122) (w 0x131c2d4853d049a 0x86c032416b8436 0x131c1ea8580837b 0x1b603684dc83bb)) (q (w 0x55628b815503b9 0x77610d86cd0bc1 0x1dd20f1c149077d 0x7a620d84b708ae) (w 0x1ca0f5c48308d5 0x14e40f641fd83fa 0x7b617c857b0746 0xf5a106c62f08cd))))) (q (q (q (q (w 0x8840cd4211809e 0x8c616682f0845b 0x5d61d081750425 0xc3a0f5c1eb0939) (w 0x7f2109c27f08a2 0x11429241fd86c6 0x1b0435e40458092 0x1c7a024c35d06b2)) (q (w 0xfbc2ae423f881e 0x2f627980bc84a3 0x10ca12ac36904ed 0x19ea12bc5130b62) (w 0xa8c270866b004a 0x143c1d4813b04fa 0xde423a8433086e 0x2f419584c90a5e))) (q (q (w 0x10042f481fb0042 0x7c353805d0116 0x146428e86af0d52 0x960a286188043) (w 0x7ee05880b70a49 0x976350828f0cf5 0x19d2138c3890e5d 0x36c3b74275828a)) (q (w 0x4be112812e84ef 0xcc421385930851 0xb9c0e984fe84ff 0x134c1eb41d3851a) (w 0x99613287328507 0x3e203cc18100f1 0x103c02440f98712 0xa6e1f282b88093)))) (q (q (q (w 0x192011c01f0045 0x82402640658a32 0x4162668104809b 0x1402151c4f70a3d) (w 0xd22155c4ef076e 0x29c2f942af88f2 0x132c14585dc8573 0x95c28a42c78a32)) (q (w 0xcac3ae845109ee 0xe9c20084330092 0x10041d3843306f2 0x7a61d381e884af) (w 0xb9621a833b0871 0x1cc2049c09308c1 0x14c25842ed8436 0x936150824c85e3))) (q (q (w 0x1842150c7070c35 0x138a17bc5a90b86 0x12dc26042a18542 0x137438381e285f7) (w 0x7941a3847c8613 0x1afc3a5824a83cb 0x85c0e443118a72 0xc8625985148393)) (q (w 0xf9a049c4b70125 0x1922191c3250652 0x3c4182432580ce 0x136c32680ac866b) (w 0x108c19984fc815b 0x2ec1cb433387a2 0xd0e1318342868f 0x1a4a1a4c40506c1)))))) (q (q (q (q (q (w 0x154424243438686 0xf7c02d832a869b 0x145c357435187b2 0x8b21aac01f06a7) (w 0x684126422d8446 0x62c0b5424d8436 0xd662d6869282d7 0x19ea0c9c1930571)) (q (w 0x7c35342b987aa 0xd8604b85ec86bb 0x17da1b1c0070cd5 0x56a1b4c5670b82) (w 0x4349436b8e7a 0xdc608c812086db 0x7a400dc01b0d4d 0x7a634b84690d52))) (q (q (w 0xe261ee83e50655 0x1a5c02781f30d5d 0xac0d441f388d2 0x17da015c0530ea2) (w 0xda401585210b7e 0x14c2528091012e 0x1a84145815d0316 0x1c7412f81e908a6)) (q (w 0xc3434981f3009e 0xf5c2ca84690d2e 0xe34114402b809e 0xf5c38e802b04c2) (w 0xae0f48697009e 0x492027c469048d 0x13c4294412587da 0xf3c335410d821a)))) (q (q (q (w 0x8b412741e98d52 0xeb410841f38496 0x6c610d81b08453 0x8a633582290d51) (w 0x8b634984d507ad 0xa62084c2910211 0x91e33586a104d2 0x6ca130c3b90d25)) (q (w 0x62c0ca4291881a 0xda6349830d8436 0xda433582670531 0xac12382290a36) (w 0x77c1bd832a84cf 0x1a1c32c8291082a 0x11a4123815f029a 0x57e24182290366))) (q (q (w 0x1c5423741b384ce 0x1a1a0efc1b30d5e 0x1e2c1e586d50786 0x57c36e827d0596) (w 0x77c10d84d10316 0xac1238229003e 0x16540d986af09a6 0xa7c06b415f8422)) (q (w 0x28408982dd0f06 0x48403387828143 0xbc434340d785ba 0x12ec1c383eb080e) (w 0x1aa41d386a70a76 0x8b40af802b0d42 0x6ce245823e8227 0x92c0f984ad089d))))) (q (q (q (q (w 0x1a4c027811283bf 0x13c000815e809f 0xe341d840018d26 0x8b40af80eb0002) (w 0x832000c04f0832 0x1a9a027c2f907d6 0x3ac000822b0046 0x14c1b5402382be)) (q (w 0xd6433d81530227 0xac10d822b0712 0xe9c35481b302be 0xcaa0a9c0010046) (w 0x2f40f9c40908ea 0x8c0d981530d92 0x19cc0ad402389a6 0x8e011828282a7))) (q (q (w 0x11e04b804702a5 0xc320d9c0230d5d 0x112106c15d0a36 0xaa114c0f50122) (w 0x1a84000815f041a 0x14c0a9422d8366 0x394048810882a7 0x86c05c814702a6)) (q (w 0x39437d827281cb 0x51c023874d0ac2 0x1e74023c21b0172 0x57c0d9802b0002) (w 0xe9c10840e5845a 0x39635380e50d52 0xd6c1bf81e50ef5 0x126c19e8497085e)))) (q (q (q (w 0x9ac0d6811105de 0xe5c17c808303ea 0xfac2d985a70a66 0xa6424184bb070e) (w 0x3ac122853b0422 0x30401180010456 0x11a40af80e50056 0x118416880928003)) (q (w 0x1a4a011c4010966 0x13b4391402b854e 0x1c3a041c5150932 0x1224210409386f2) (w 0x54e267853481cb 0x84a022c0450e9d 0x1ba20afc3290812 0x3240ef41ad803e))) (q (q (w 0xb0c16781cb0d0e 0x18e430486430b52 0x1a4a0d6c4c9035a 0x12403c41b384c6) (w 0x77e15886928093 0x1a4a0f2c23b0d25 0x8f434941f58486 0x84e12d86928423)) (q (w 0x1a4a116c2a50d25 0x8e4349423b8482 0x2a605486928473 0x1a4a04fc09f0d25) (w 0x96434940a7814e 0x8961128692847b 0x9b2113c2270d25 0x8ac15d423f8456))))))) (q (q (q (q (q (q (w 0x90614f86928457 0x1a4a00cc0190d25 0x1c9434941db83b6 0x18603086928487) (w 0x1a4a067c0cf0d25 0x4cc349410f821e 0x91e18f86928267 0x1a4a12cc7b10d25)) (q (w 0x14ac34941f983f2 0x98e240869284b7 0x1a4a081c1030d25 0xaa434942678b5e) (w 0x9b615a869284d7 0x1a4a141c62d0d25 0x18a434942918c4e 0xa7e16f86928533))) (q (q (w 0x1a4a152c2d70d25 0x29434942a78c46 0xaa63658692814b 0x1a4a158c5f30d25) (w 0x4bc349426584ca 0xad617d8692825f 0x1a4a0c9c1930d25 0x28434942bb8896)) (q (w 0xb4600086aa8143 0xea40af42d78d5a 0x7460d081d082bf 0x175a08ac2410229) (w 0xb7412042df8826 0xf6c0c840d781ae 0xd4436442f187fa 0xaec356860f08da)))) (q (q (q (w 0x175217dc6ad075a 0x190c31b85a90e16 0xb5c0d686a6861b 0xcf60be8342863f) (w 0xd6627b84090a29 0xda617f863d0731 0x7a43818491060d 0xfac1f985150d52)) (q (w 0xb3c34380c906d2 0x185433585a90a66 0x1c240d0829d0c2e 0x1a9c00d82ff0d2e) (w 0x4355843f05c2 0x19ec14981dc83d3 0x151435781110462 0x1aac134825b0756))) (q (q (w 0x99435442318002 0x1aac05c824d06da 0x19aa126c38d0002 0xc32118c24d0462) (w 0xdc4094424d8342 0x1e419d841c84d3 0xfbc2d540798802 0xa4e215842706de)) (q (w 0xc1e389845f08e1 0x3a186c28b0ea5 0xc3a007c20b00c6 0xca41d3875d01f2) (w 0x15e424240638002 0x1bfa07cc21b0172 0xd74353831f0956 0xc7a187c66b0296))))) (q (q (q (q (w 0xc3c335814b05f6 0xbee21682d68297 0x56c0ff81650b59 0x1a1c11f80530b6e) (w 0x1364075821b048a 0x1214321853d0b0a 0x52c07c814b05f6 0x16b433540f985f6)) (q (w 0x1a9c14e831e8297 0x76c161415b8cd6 0x59607c81b304d6 0x4f4079415b82b6) (w 0x3d416782cb0d0e 0xab4335852f00a6 0x159c320855881e7 0x994356816501e6))) (q (q (w 0x1e72079c0f902b6 0x59433580f30172 0x1464263850481e7 0x3e61e5808281eb) (w 0x7f41a4813d880a 0x1d5403e803100e6 0x19b4328837d00ce 0x4ec19c814903fe)) (q (w 0x190c2e1862505ce 0x131c26e86390b46 0x198c07a86610a32 0x7f409e812882b7) (w 0x1f401882a500e6 0x19b41be80318eaa 0x1984033813b0672 0xdf40bc803080e7)))) (q (q (q (w 0xa4a018c66100ce 0x954128407d84aa 0x1f41e8812984fe 0x19b409ec0710402) (w 0x724039803105d6 0x168c30081e30ca2 0x190413e82810b86 0x3d40ad86430c72)) (q (w 0x19a428c84c709ba 0x198c16982d90592 0xc638081cb05b6 0x1c04018828b02b5) (w 0xb2433482db05b2 0x1ce15c86ae8063 0x29c3548181048d 0x40c00440a78366))) (q (q (w 0x40e1d481b30302 0x56e29782ad0421 0x29c35381030d51 0x41c2008032814f) (w 0x6cc0c083a901ba 0x29e35380a70d52 0x1972081c0730855 0x162c04181ef0906)) (q (w 0x110c213828507d6 0x19542c6865300fa 0x13e4081836706e6 0x18e42d186430b52) (w 0x190430086370e16 0x7fc28b84c709ba 0x4ec0b9816902fa 0x66a03ec0a70686)))))) (q (q (q (q (w 0x53c27881d5031a 0x9f401582b90a02 0x168c03f809f0562 0x145c26384dd0c72) (w 0x8b4161407f8306 0x40e0d98019013f 0x40c03fc07f0011 0x137432185850376)) (q (w 0x10428b84c700da 0xe9407e82b48207 0x37421383eb0066 0xac1584033806e) (w 0x504019402b8dea 0x6cc08180550572 0xac26e86410c02 0x145c263806d0306))) (q (q (w 0x8b4160402b8082 0x21200cc1b30032 0xce06c81b3056a 0xdc01980fd05bd) (w 0x1fa019c01900b2 0xac00c803300aa 0x1f403681bb0306 0x1a9c26e86430b0a)) (q (w 0x10426380a70a2e 0x8b40c9401981de 0x55419e86588057 0xde05386f70067) (w 0x5f4020c1c10639 0x16626385170276 0x374004802b0585 0x6cc02c80ff01a6)))) (q (q (w 0xf2c14880728057 0x7aa015c4f90056 0x85411c808303c2 0xdc0154059845a) (w 0x6605386a70032 0x6600c82590d5d 0x1ab2015c1cd0e11 0x66353801904b6)) (q (w 0x84201bc1690685 0xd0a036c4b3097e 0x4ec020407d82e6 0x1cc28b8343067a) (w 0xa0c03e86a90d5e 0x6cc10884c502b6 0x83 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2040039),(1,38688024574643933400006678),(3,16711606425),(7,7637672709877845336197),(11,1040449725315408017),(12,106113140441140),(13,16711860407),(14,1351821),(15,16979599447),(16,70926621007937),(17,1103508367644229847),(18,4722911454162711732249),(19,2596448045818167969567772969738262),(20,12618906059741294002183),(21,1400676115538296887),(24,824242303082111000),(25,58336316063108893187145757),(27,106113543643188),(28,113260906135695),(31,100609676288025),(32,58337607573902428715556916),(33,1261055726567235591),(34,119996218012141597053042693),(35,4612122897831369629721),(36,8302007728900203356313),(38,576496488109228049),(39,1071983716048035911),(44,34713429481218867773251496304981603367624374976564),(45,16980385999),(46,16980304079),(47,1302582),(48,16442687540),(49,136904298946775),(50,4612230989719984816164),(52,8301958157414907936913),(54,1130506872912248884),(55,1771049578256566222856),(56,222105711362097),(58,1477234008655077393),(60,8302007728900069138585),(64,207265324654647),(69,139104194666711),(70,14967037982),(71,1139534415682822360),(73,1139534415682797773),(76,1033125766064871882756),(77,11806492736650255753248),(78,563016478237130781),(79,12953559092),(80,5903674262249337397300),(81,21270183533371732982184723540311482390),(82,6789185535630768283700),(84,86321663090740),(85,463909248217513992),(86,38690090862208158765039638),(90,1540282755445891091),(94,139104597295324),(95,1072094762045682432949151244296),(98,1787976884513071108),(101,38690238206450776884379670),(103,16980041780),(106,65287861030954679141539975),(107,48362899556350420451467316),(112,194065949990934),(114,15839396015),(118,38688024574631287338483732),(119,1581110),(120,1261025489527685125),(121,139103321989175),(122,563016478237122589),(124,7707904975949871988448794397089908),(128,12987084341976450195473),(130,15385161086951720714293),(132,37781182613461273455771652),(133,1878069770264649773),(134,68627115231416724575880019206012633106),(135,16979959860),(136,1581233),(137,238718270189019156),(138,544746211462394819574118883380),(140,995397782834733202),(142,12987070831177568362525),(143,12953534641),(145,711647912471830561),(146,1540284404982276118),(147,7564052382712339865754),(148,58488628272479894898218832656727277599),(151,1098979476430290996),(152,711647910324084761),(153,139102650622004),(154,1008928926440464542),(155,1396221993195855925),(158,58488628272479894492390464684384583711),(161,162731278065689),(165,85772107948053),(169,126035239624308496091488276),(172,93091900341310668878880793),(175,1035951624051941529),(179,11806492703664571146257),(181,130870832204267830588416022),(182,139104597156028),(186,7121271975399375741073),(194,11074043957),(195,1607802660835196936),(199,1499200),(200,1013431976714281105),(202,38690238206449677171458080),(203,463918594066366486),(205,2140070034721686568964),(206,3800267998004917886980),(207,114856697196610189892526133),(209,1787959290313760772),(211,51509674068472335329081600336944316420),(212,732891332857755795227595030532),(213,6936696433976968110220),(214,1139516816717701175),(216,130870942862219772737019957),(217,106115288473652),(222,38690238458657853709656100),(223,4575283464424686755886),(225,2361444477154332344336),(228,12483698833),(232,60480052191282),(233,940931148645387679158371885101),(238,56628875812917),(239,103915459944500),(241,1441222253865066513),(242,9002857885867223318580),(244,137455665332417),(246,89770933433650665040044070),(248,1477237308465381401),(249,1139541012819665102),(250,828757449729155124),(251,11363739315200122454036),(252,66497856883326622303944756),(253,1787946096174227460),(257,217707195015185),(259,11363757363134139375652),(261,11879571601),(262,4612122903329062166553),(263,66498484090639526938181777),(265,136901614297140),(274,12282388532),(275,12550823988),(276,119996218012141597053075477),(277,1135012671898484789),(278,106115557072948),(279,1387141674136010772),(280,1121514517667700767),(283,3318039),(284,846777896022474804),(285,9002857882567748780084),(286,101717107744820),(288,103915527053364),(289,139100905914420),(294,207264854622263),(298,12987084341975443570719),(299,136904298954967),(300,16980123700),(302,105563586273341),(304,9187325323304106098740),(305,84122639843380),(307,824254949345116212),(308,465521675725584822268471689356),(310,1139511321576022068),(312,9335151503865624060082),(313,169328817659957),(314,5829873724570430832665),(315,8523224525002509590663),(316,207264854499381),(321,1013416029299310644),(323,5608368697541545656344),(330,1396146123605008409),(331,4722929499349694701628),(332,824250001542791220),(333,1139523418150256797),(334,56630687752217),(335,9335052405979439415348),(336,576527279266996241),(337,15503991003),(339,66497709259834436726456372),(340,16979845172),(341,114852675792886372714111036),(342,16980123837),(343,8117504253867792375948),(344,7121289979352054923316),(345,1126028014847058054),(347,162732083281937),(349,136903694426164),(350,981886983952621719),(351,196819964190775),(353,1581228),(354,106390194929469984516341791),(355,4612230989719984799776),(360,2039910),(363,983142),(370,1013431976446238880),(374,316947711304173150420253016084),(376,123709756252305),(379,130870942632533442626494501),(384,139101979730077),(386,31133160660864922755940356),(387,136904298405940),(388,4722911482200593784849),(390,38690238206450776884428832),(392,1860034479557894166),(393,544983387359059999),(394,180326417145926),(397,626469599672546123202829074605),(398,38690090862204860565684256),(400,16443621598),(401,138553499295951),(402,7674624745370176069774),(403,544987237797257238),(407,1013428127752511641),(408,12987084341976450572320),(409,7708187197865530132002978174582861),(410,46525069163516735685856853714345836562),(412,711652310518341665),(414,106113140924468),(415,195719982514229),(416,66527366250549),(417,106113610752052),(419,12617996332615759814681),(421,106390194929467234999345183),(422,66524144902182),(423,130857722839121),(424,16980386013),(425,138547123134561),(426,70926620958807),(427,1499166),(428,15973703895),(431,576527274904592404),(432,27203708975707365537128454),(433,16711606296),(434,576527279669829687),(438,53332085735449),(443,10330613578274322178073),(448,1860039978256883743),(450,1013431976714305681),(451,16779108574),(453,134705678393551),(456,1540287703718486098),(461,123151745204254),(471,614085967227482249434072531092),(477,864792845495762997),(480,11806492703664101384221),(489,16980582593),(497,31133455808773400576704534),(504,1783478785128718412),(506,1013428677374107793),(507,1540281106178498585),(511,1013428677844263072),(520,11806492721257092874271),(534,6912663605),(536,41875083615627495819983196100263772296),(546,1918587496001439842308),(554,13209409119247152169047),(556,136904298913976),(557,7563957791726800871560),(558,162730942447641),(559,16712114228),(569,11806492736650255704096),(578,25233924149),(592,38690090632497087360794653),(594,18135842811238431282331656),(597,207264854761527),(619,170981440938039),(647,139104060407996),(656,3481897),(657,1261055728781877273),(658,218254266122244),(662,222652312633348),(663,16980549684),(665,3514711),(667,196819494297655),(668,3383607),(670,3547445),(673,1013428127752831126),(676,3514641),(677,139102986404013),(682,123709487784081),(685,576527276448325652),(689,3449113),(691,3514649),(692,3547417),(693,56630687752245),(695,1540287703248216083),(702,1616822506151526422),(706,3547433),(708,217707194990636),(711,1013431975707672733),(712,10330568530181138620424),(714,136903760986136),(721,3416445),(724,3547447),(726,85765463941141),(730,71939609680754869359984774),(731,162731278073864),(737,3547457),(738,170431214968885),(739,1103503968926482582),(742,1697904892972556313),(744,3481929),(745,3514697),(748,217709342736460),(749,103374595022298938863968294),(750,38690090862187266231894048),(751,229252738285621),(752,169328817643570),(756,139103322218702),(757,2545884884747113611270),(759,100615582834820),(760,1396163716932059167),(762,170428262178854),(763,11806479210458210803737),(764,15101321420),(767,871581727450830690665458548768),(768,3514721),(769,1697927432625422368),(772,3416421),(773,12987084357369814687776),(780,576527277119471648),(781,1441222256012828689),(782,123709823377553),(783,170430141227027),(786,4722911482200594022432),(794,1603345246266908708),(803,123709890871453),(807,10330568530181138620436),(818,16980484279),(845,139100905988253),(860,6383316631413488566420),(863,3383639),(864,15973728467),(865,1540282755446104086),(866,170427993726998),(868,139104932954332),(872,38689205319407380113883168),(874,1409183),(884,25233981561),(890,86321931657268),(891,84122639171612),(892,12483698853),(893,3416373),(895,206716776947765),(896,1499308),(901,3383655),(909,1121530462735098040),(911,16980492510),(918,170427993727014),(920,316947711304173149320540061716),(927,1396163716931960863),(928,162731277991961),(934,153933775577110),(938,62870636653085369849487502),(947,38690090862208159234842646),(949,16912425077),(950,1013428677844189334),(954,1013428677844287638),(959,4722911482200593924128),(974,1581086)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2733475,get4 s2733475 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2733475 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xafa039c2610d59 0x120c35981a10afa 0xd6c1bf407d88fe 0x1fe28a8499026a) (w 0x32416181e100fa 0x1a3434e833d023e 0x1b400c838d006e 0x86415882830366)) (q (w 0x7a40398225044e 0x6cc0368019071a 0x1a640e886b0806f 0xc741b3805880e7) (w 0x144c26c84c70276 0xb0c37486390b46 0x1abc01b85170686 0x19d202cc1b304b2))) (q (q (w 0x1641ea86770be2 0x145c37486430b52 0xd0c0b981690432 0x10411282590d5e) (w 0x120c0398019006e 0x104112821908fe 0x78403f8283006e 0xcf408f81690586)) (q (w 0x1b400c838d0686 0x89c15882830366 0x1a1a01bc0370082 0xda020c6a907e6) (w 0xd8c3564037813e 0x1b60c0834280b3 0x1b4354835506c9 0xb2434b86ad0032)))) (q (q (q (w 0x13a407d834280e7 0xdc0d9807308be 0x1f6112827680e7 0x1abc03680330d51) (w 0x6416b86f7035a 0x1cc355807d0d2e 0x6601b81b304c6 0x122019c33b0931)) (q (w 0x5341ab40378752 0x19c0d582688093 0x1b638081c703be 0x1c02039c13f06ad) (w 0x36c068800903ea 0x19ac039867b047a 0xd437b80fe80fb 0x1f41338299035e))) (q (q (w 0x4ec335823d00e6 0x71c3804035807e 0x90400e8121057a 0x8f437a82d9014a) (w 0x1ac1bc82ae80e7 0xaf42fc812707c2 0x1c04169851503be 0xec01e84670976)) (q (w 0x120c151807301d2 0xf616d80350276 0x1c0412086b90471 0x21c044825305b2) (w 0x198a01ec13b007a 0x1982035c151027e 0x19ea039c06b04ea 0xb6c343803d027e))))) (q (q (q (q (w 0x19c40188286807b 0xd400081450063 0xf406f806b0832 0x2a4036406b85b6) (w 0x1ac33180090262 0x37c07180e700e6 0xf609d82db007a 0xce434481450cd9)) (q (w 0x1b601e806b85b6 0x7409082d30231 0xb6412080a503f2 0xb6c11e80d10dea) (w 0x19d200ec13b00da 0x19f2036c157029a 0x1b6036839b027e 0x7401e824505b6))) (q (q (w 0xf616d8072803b 0x420c803f0061 0x1ac01e811b006a 0x196c0a4839a8063) (w 0xf9c19d87550246 0x1ae419183c50072 0x1bd405282a70df2 0x4ec122806d04da)) (q (w 0x8f414c826705b6 0x740188701038e 0x4bc1c58646803b 0x1c0411e86f5054e) (w 0x19ec09f86868073 0xc400e803905b6 0x81a00ec13b006a 0x134c05e4031899e)))) (q (q (q (w 0xf61d480788073 0x6f201fc17702e9 0x58c06b406b8a32 0x1ce0b1811480db) (w 0x1dfc17481cf004d 0x1e61e682c4804f 0x8bc25684fb0899 0xfd203ec4cf046a)) (q (w 0x1a1c354865906fa 0x12ec2da407f8766 0xcaa041c3870906 0xe9c17283ff00c6) (w 0x5400981f6810b 0xe4409586248027 0x137c31b86bf015a 0x2262fa8070810f))) (q (q (w 0x27e140828d0335 0x1424121833b01c9 0x14bc279847502da 0xd340d086aa814b) (w 0x1aa428e818f0d2e 0x9c4161829e814f 0x43c052832b0812 0x110405381330a5e)) (q (w 0x29e00f86a700ba 0xab408880330a1d 0xd6419584750d42 0x1a9c02e80a70906) (w 0xd4c354851d003e 0x8435540338d52 0xcc20084f3070e 0x3ba00fc01f0d4e)))))) (q (q (q (q (q (w 0x1c02010c6a101e6 0x7c01040a78a96 0x1464350401f8066 0x1382054c01f0d5e) (w 0x5ec2c740ad8b9a 0xdc0af832a81a3 0x34e1898686806f 0x1a2a06bc6a70d2e)) (q (w 0x1714125866f0172 0x121432185a9059e 0x2a401b86970436 0x56433f40378066) (w 0x3442e286b50cde 0x121432185a90a7a 0x100401b803d0d2e 0xde054801f0066))) (q (q (w 0x1aac34b84ab09c1 0xde26580370d4e 0xdd4243846b0935 0x2bc3608542807b) (w 0x20412782f908fe 0x16a420081a1049a 0x36635580d18c86 0x1dac019869709c2)) (q (w 0xbfc05640db803e 0x1a9c35586970cd6 0xdc00c876b01b6 0x150a00fc0a9003e) (w 0x1b0404184670076 0x10041c384bb0906 0xde423c8498806f 0xc2c041c32b0077)))) (q (q (q (w 0x85406b80ad806e 0x2a416182cf059a 0x7c24180330546 0xecc185803681af) (w 0x12fc0f282ef0872 0xe2c24c838703c2 0x642418375080a 0x20c1168215059a)) (q (w 0x35c1618215006f 0xcc15180a909b2 0x2a4164801f0906 0x7c05c8026803f) (w 0xce22d832a804f 0x199a041c0a50655 0x180a054c15d003a 0x8ac0f340d784ba))) (q (q (w 0x9e0a2802681b7 0x2f2049c0930655 0x29a05ec40106a2 0xc0434d832b07ba) (w 0x55c06b40a780ba 0x189206bc6a10cf6 0x7c2658687029a 0x1aba06ec28b0d52)) (q (w 0xcaa06fc01f01ae 0x29602e80a506b2 0x1282041c05b0105 0x5c410740e3827e) (w 0x39e00e82ea81cb 0x4a2074c5c70475 0xccc18240ef8c16 0xe5c00584a70706))))) (q (q (q (q (w 0x2bc2f781250726 0x3ce08b806c8017 0x1a0a071c01f01c5 0xc9207dc7010daa) (w 0x1cc1f381390676 0x1bd4079806d038a 0x2a432b80fb0d06 0x19dc34c861b029a)) (q (w 0x4ec145828f003a 0x190c2e182eb05ce 0x2a627c801f09c6 0x2bc10c818301d1) (w 0x93c12481b705f2 0x16142d481a1049a 0x23c04940e98c86 0x17fa047c40100b6))) (q (q (w 0xcac0d8847505c6 0x29438f835907d6 0x24e24181ff00ba 0x71424182a30159) (w 0x3ee16482c3015b 0x534077c09b01dd 0x2a40e586870402 0x1aa4357870105b6)) (q (w 0x180432185c30d2e 0x2a600f84e30c82 0x33c34383c10cf5 0x170c05482db014e) (w 0x7c27186970c86 0x3f62fb836c8153 0x7c102828d0bb9 0x1c7c23f808081ff)))) (q (q (q (w 0x10440a6813c8207 0x90404480e8820f 0x1a1c06682dd046e 0x88411181d3020e) (w 0x92437a802d0952 0x3ac396824d049e 0x16a42e181a1071a 0x180431c85a30c86)) (q (w 0x37c357876b0c82 0xb8400f84e30206 0xb407e866a805b 0x170c1c681030d5e) (w 0xb600f84e30c86 0x88405281290d5d 0x204124833108fe 0x5343968201040a))) (q (q (w 0xb41f5808d0822 0x19042e185a90c02 0x68400f84e30c86 0xb635586a90152) (w 0xb6c38f804108a9 0x1c2c35f86a70d56 0x7c01684e30c6e 0x15bc2f5835e8103)) (q (w 0x226021801f03e2 0xb6c06e40a98cd6 0x37604086af019b 0x5c4020800b075d) (w 0x136411e82db0dea 0x2e35386a9003e 0x196406e80350152 0x1abc06f811b0c36))))))) (q (q (q (q (q (q (w 0x1aa417080810ed6 0x15a42e186a70d56 0x1afc31c85a30c86 0x190430085d30c6e) (w 0x1a5c00f802d09c6 0xd2c0e4834e8103 0x186c23b86870cb2 0xb4c289870105b6)) (q (w 0x190c2e186af0153 0x7c27186410c02 0x1a5c04080cd01bb 0x33601686a90d4e) (w 0x174c32185690111 0x138c31b86bf0c82 0x186c32c4089803e 0xd4044866b0016))) (q (q (w 0x131c06b811d019a 0x1a5c04083eb01ba 0x1a9c35586a905c2 0x18e42d186430b86) (w 0x190430086370d7e 0x2e00f802d09c6 0x138c00584ab0d55 0x2e01686a7003e)) (q (w 0x3e00780570065 0x1a9c1e080a70cf5 0x1c7c16d80a90d0e 0x1862016c483019e) (w 0xb435780338516 0x1aa400586410c02 0x7c27186430b86 0x3ba024c6a90092)))) (q (q (q (w 0x39c0e586870402 0x12400e870105b6 0x1904300802d0d5e 0x2c27186430b86) (w 0xca016c01f0d52 0xb434b4033803e 0x24c208808c805b 0x1262e184830e3e)) (q (w 0x1abc035828b05ed 0xb400586a90092 0x138c32086010c86 0x19ea024c4cb003e) (w 0x6c419582890536 0xb7416a840d082a 0x1aa02bc4830e3e 0x1a1c02b86af0316))) (q (q (w 0x132c02486a70702 0x18dc016800b0d52 0x12600f84e30c86 0x104404d80ff0279) (w 0x1ea02bc01f029a 0xcac09c833b0416 0x5c036807300ce 0x1b5430d865901e6)) (q (w 0x15c343816105ba 0x190430086430b86 0x19ac37a86af0ed6 0x1a9c05280df06da) (w 0x138c024800b0906 0x2e17086a9003e 0x10c200bc01f0541 0x35402a824100ce))))) (q (q (q (q (w 0x3c00482dd0daa 0x1bd4079820b0142 0x19aa004c68702c2 0x190c2b4800906ee) (w 0x18dc1c086870552 0xaa406f80170cb2 0x12400583810d0e 0xb8400f84e30c6e)) (q (w 0x6fa005c02d0d52 0x19ec10e80e30402 0x143c13e869b0bc2 0x62c31a846d066e) (w 0x16c34385e90682 0x14f400586af05b6 0x138c31c86090c86 0x19aa007c4cb003e))) (q (q (w 0x59c32c8555004a 0x138c32185c30016 0x3c1ab828b003e 0xa5c04340178d56) (w 0x2c0bf83850796 0x190c2e181670cb2 0xb1a012c01f09c6 0x16440a280a3036a)) (q (w 0xb6145801f0176 0x19411981890131 0x1d9c2578383018e 0xfac019813f0722) (w 0x15a4016866b004a 0x18dc35f86430a7a 0xa2c265801f09c6 0x5c1ab86a7001e)))) (q (q (q (w 0xf4195400f8d56 0x85c0bc82f10b1e 0x9607a867a802f 0x1a1c0f18659002e) (w 0x190c2e184d905b6 0x33c357801f09c6 0x5e0058701001e 0x902016c1e30d0d)) (q (w 0x39413d82bd04ce 0x941f086f500d2 0xcd41a340258d0e 0x19ac05d83f7016a) (w 0xcb40168659004a 0xff435386870656 0xfac2028401080e 0xd406786af002e))) (q (q (w 0x170c00586ab001e 0x18dc35f86430ad2 0xc6a007c01f09c6 0x16c33287010bd2) (w 0x126200bc2a30906 0xe1c10b84ed033e 0x262019c4830e02 0x12bc10f80290782)) (q (w 0x41403e852305ea 0x1a9c0c585df0bc2 0x19641be80330802 0x15a42e1828b02ce) (w 0x1824321853d0b0a 0x18dc35f86390b46 0xb6c343801f09c6 0x1a5c00780170d5e)))))) (q (q (q (q (q (w 0x3e40c840298016 0x196412e81ff06fa 0xb840f1861905d6 0x18e42d186430b86) (w 0x1a1c241801f09c6 0x5c3b586af05b6 0xa400e800b001e 0x27422240338d2e)) (q (w 0x193c02180b501e2 0x1964012866b0176 0x100419586a7005a 0x7401983eb080a) (w 0x1a1c00b86af0052 0x1a5c00782a305b6 0x190c2b485c30016 0x7c27186370d7e))) (q (q (w 0x1cfc36a8686801f 0x18408780bd0d4e 0x190c2d481a104f2 0x34c35340178d5e) (w 0xe1c0458083080e 0x5c35584830546 0x138c00586af09e6 0x138a00bc00f003e)) (q (w 0x3c005801f01a2 0x7417f86a6803b 0x3c00f84e3049a 0x1b0c0278310803b) (w 0x1cfc2f880c90332 0x19ac32c85550d4e 0x170c00580270612 0x18dc35f86430b52)))) (q (q (q (w 0x131c007801f09c6 0x743558483002e 0x9e14581b0804b 0x9bc0ec81d703c9) (w 0xc84360832f015a 0x101c1c384bf0906 0x63404f81ba8053 0x82415b805105ce)) (q (w 0x72401d83e8805b 0xb432c80090c3a 0x1fa004c68709f2 0x2433580c1009a) (w 0x9c01486a70c3e 0x9434382d50daa 0x7435584830546 0x3c1228017098e))) (q (q (w 0x190c2e185a90b0a 0xb8400f84d909c6 0x63c004c00b0832 0x3e13c80188017) (w 0xdb200bc0090d42 0xe3400b866b04f2 0x1a9a00bc01f09c6 0x2c34b80170956)) (q (w 0x1aa400f86ab09c6 0xbe400983168017 0x156c2338109001a 0x1a1c0cc80c304e6) (w 0x12ec167834d0d8a 0x120c38f83870d5e 0x174c321853d0b52 0x6434b86ff0c82))))) (q (q (q (q (w 0x3600f80090d42 0x1264080837b0cb1 0x234207832b08f2 0x120c1ac811107d6) (w 0x1904300800d0027 0x1aa400f82c30dfe 0x2435080190016 0x3600486a10592)) (q (w 0xb3c1b680470d0d 0xe34241871f0d5e 0x2e407040178d2e 0x5c0468013028e) (w 0x1aa400f86970586 0x19ac00486a10016 0x2435082c9001a 0x190c2d481368017))) (q (q (w 0x1a8400f80190dfe 0x3600586a70012 0x1a841678041064d 0x3433580c10012) (w 0xb2434b800b0d4e 0x1382005c0090d42 0x843b586a1001e 0x93a006c0090016)) (q (w 0x19ac06c86a70182 0x16a434b81a1001a 0x1dac35584e10c86 0xb24004800b0042) (w 0x62006c0090d42 0xb0a007c6a1026e 0x19ac060816b006e 0x1abc26c8697001e)))) (q (q (q (w 0x1a9c15184830042 0x190c2d4811101f6 0x7c005800d09c6 0x1a8416480090d42) (w 0x7cc01c40098012 0xa005c05d0d92 0x8a407640038172 0x2c402281fa801b)) (q (w 0x180412a85d9001a 0x17dc2de85c10ac6 0x360ae828b0a36 0x432007c21b0005) (w 0x14e40d181a70ada 0x16e40598011034a 0x32c0ca830d0e62 0x3c10d84cf08e6))) (q (q (w 0x34343400f8516 0xb6c10686968023 0x461e883cd0022 0xb5c02c81dd0d2d) (w 0x1aba008c28b0022 0x4435683cb0016 0xf2c12b86a88017 0x1a5a005c6ad0016)) (q (w 0x61a008c2d7085a 0x1e72009c33f00a6 0xb2434b80178462 0xbf418183608033) (w 0x2c00c86a0803b 0x1704239400b8d5a 0x1e400640198ace 0xc62006c15d0c16)))))))) (q (q (q (q (q (w 0x16241b98525005e 0x16dc3a0810b0386 0x14842e880310286 0x14c2b085650df6) (w 0x4b4212401f8316 0x160c2a4860100ee 0x72010c3730b6e 0xc6421282f307de)) (q (w 0x174430081a900ea 0xc42ce859f0a42 0x14c1b980210406 0x11c0c58091028e) (w 0x7604b81fb016e 0x1392003c0070d2d 0x14843a040218046 0xbd40e78565033a))) (q (q (w 0x129403780f70226 0x51c029818b0026 0x743a640138d0e 0x7c01f81470cb2) (w 0x25c2d680910d0e 0x17c34b825f0026 0xf4c16886af002e 0x5e356800b0cd6)) (q (w 0x8c04282ef0e35 0x7600083a70802 0x1a8435680170d52 0xa2c28d8002802f) (w 0x86c0ae86af0d0e 0x7e14582ec8007 0x3c2dd85a30555 0x7c04a85f70da2)))) (q (q (q (w 0x1abc268828b0a36 0x72c36a400f82ba 0xe34b8003001e 0xa2c0a985fd0019) (w 0x26c038400f8a36 0x181429685c3017e 0x2443a6800d016e 0x146c0078019012e)) (q (w 0x14c0ae86af0d0e 0x52c00986aa801b 0x400882db014e 0xb6c006400f8d5a) (w 0x400786ab0006 0xe00586ad002e 0x2e00083a70041 0x6141f0834501b5))) (q (q (w 0x121c24980050656 0x12f436082b3091a 0x1c0412987750eda 0x8c274808f0776) (w 0x18c12b84010016 0x400186a9074e 0x19ac356801705c2 0x1c21682d08007)) (q (w 0x19aa001c6ad0006 0xc3534005800e 0xb5c14e8696800f 0xc00d4007800e) (w 0x12003c6ad000e 0x1a9c00086ab0ad6 0x635680070006 0xe1f8838f0629))))) (q (q (q (q (w 0xf8a000c0090001 0x6840cb84ad095e 0x5418b400785fe 0x173c2bd804b0372) (w 0x36000836c8017 0xc1a007c0010425 0x415d40118002 0x4e14e86a68003)) (q (w 0x56350801d0d59 0x93a00bc0090d59 0xe7405782f90056 0x2aa00cc1a1073e) (w 0x1964104845d03da 0x2140d0805302de 0x100c35682d7074e 0x31400185da803b))) (q (q (w 0x16a42e985330016 0xbfc30b86150e16 0x42ca80070a6e 0xb5c0d080170cd6) (w 0xa7400640018012 0x600482d70002 0x1400d838d0019 0x5c35480010d2e)) (q (w 0x5c008866a8003 0x11fc26b40038002 0x6434386c1052a 0x6841d38401003a) (w 0xb5c34b8013087e 0x400180170012 0x6c0078458800b 0x160008005002e)))) (q (w 0xb5c34b80150025 0x1400180010012 0x2400a801a8007 0x40028003002e) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  intro h20 h28 h36 h42 h44 h56 h59 h63 h95 h106 h114 h123 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u95 Z1553 95)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u33 := (R (R Z4081 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u50 := (R (R (R Z4116 u42 42) u106 106) u114 114)
  have u53 := (R (R Z4118 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have u120 := (R (R (R Z4120 u42 42) u56 56) u106 106)
  have u52 := (R u50 (R u36 (R u20 Z2663 20) 36) 50)
  have good : Claims4 f s2733475 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u20 Z1187 20),(R u127 Z2414 127),Z3762⟩,⟨(R u1 Z408 1),Z1504,(R (R (R Z2830 u53 53) u56 56) u63 63),Z3964⟩,⟨Z613,(R u36 Z1774 36),Z3181,Z613⟩,⟨Z822,(R u57 Z2076 57),Z3512,Z822⟩⟩,⟨⟨Z88,(R u57 Z1248 57),Z2450,Z3816⟩,⟨Z491,Z1533,(R u57 Z2917 57),(R (R Z4068 u42 42) u106 106)⟩,⟨Z718,(R u37 Z1879 37),Z3318,Z718⟩,⟨(R u20 Z945 20),(R Z2220 u123 123),Z3570,(R u20 Z945 20)⟩⟩,⟨⟨Z141,Z1339,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3863⟩,⟨Z522,(R u95 Z1582 95),(R u121 Z2944 121),Z522⟩,⟨Z781,(R u101 Z1938 101),Z3373,Z781⟩,⟨(R u21 Z1050 21),Z2299,Z3618,(R u21 Z1050 21)⟩⟩,⟨⟨(R Z272 u5 5),Z1430,(R Z2641 u123 123),Z3918⟩,⟨Z551,Z1606,(R (R (R (R Z3076 u28 28) u44 44) u52 52) u59 59),Z551⟩,⟨Z804,(R u101 Z1996 101),Z3433,Z804⟩,⟨(R u85 Z1109 85),Z2370,Z3716,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u20 Z1199 20),(R u127 Z2420 127),Z3776⟩,⟨(R u65 Z443 65),Z1512,(R u127 (R u120 Z2841 120) 127),Z3972⟩,⟨Z617,(R Z1791 u33 33),(R Z3205 u128 128),Z617⟩,⟨(R u20 Z897 20),(R u121 Z2102 121),Z3521,(R u20 Z897 20)⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z1271 121),(R Z2460 u44 44),Z3821⟩,⟨Z502,Z1539,(R u57 Z2925 57),(R (R Z4115 u42 42) u106 106)⟩,⟨Z723,(R u101 Z1895 101),Z3323,Z723⟩,⟨(R Z962 u17 17),Z2256,Z3579,(R Z962 u17 17)⟩⟩,⟨⟨(R u36 Z156 36),(R (R (R Z1363 u28 28) u31 31) u59 59),(R u50 Z2560 50),Z3874⟩,⟨Z531,(R u127 (R u95 Z1586 95) 127),(R u57 (R u50 Z2948 50) 57),Z531⟩,⟨Z785,Z1957,Z3397,Z785⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2325,Z3644,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z288,Z1439,(R u120 Z2678 120),Z3925⟩,⟨Z560,(R (R Z1629 u28 28) u31 31),(R (R Z3101 u123 123) u128 128),Z560⟩,⟨Z809,(R u36 Z2016 36),Z3439,Z809⟩,⟨Z1129,(R Z2380 u106 106),Z3724,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u120 Z1218 120),Z2426,Z3784⟩,⟨Z462,Z1518,(R u120 Z2891 120),Z4034⟩,⟨(R Z644 u5 5),(R u36 Z1822 36),(R Z3210 u128 128),(R Z644 u5 5)⟩,⟨(R u50 Z903 50),(R (R Z2191 u44 44) u59 59),Z3546,(R u50 Z903 50)⟩⟩,⟨⟨(R u65 Z115 65),(R Z1310 u28 28),Z2472,Z3830⟩,⟨Z513,Z1543,(R (R u57 Z2929 57) u59 59),Z4134⟩,⟨(R Z747 u31 31),(R u37 Z1907 37),Z3327,(R Z747 u31 31)⟩,⟨(R u20 Z990 20),(R (R Z2271 u100 100) u106 106),Z3601,(R u20 Z990 20)⟩⟩,⟨⟨(R u36 (R u20 Z160 20) 36),(R u95 Z1372 95),(R (R u50 Z2567 50) u52 52),Z3895⟩,⟨Z541,(R u95 Z1591 95),(R u57 (R u50 Z2955 50) 57),Z541⟩,⟨Z789,(R u37 Z1962 37),Z3417,Z789⟩,⟨(R u21 Z1079 21),Z2343,Z3656,(R u21 Z1079 21)⟩⟩,⟨⟨Z335,(R u21 Z1452 21),(R u50 Z2771 50),Z3937⟩,⟨(R (R Z588 u28 28) u44 44),(R Z1658 u128 128),(R u57 Z3112 57),(R (R Z588 u28 28) u44 44)⟩,⟨Z814,(R u36 Z2024 36),Z3467,Z814⟩,⟨(R u21 Z1142 21),Z2387,Z3750,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1235,Z2435,Z3810⟩,⟨(R Z481 u42 42),Z1527,(R (R u120 Z2909 120) u128 128),Z4056⟩,⟨(R Z670 u69 69),(R (R (R u36 Z1843 36) u44 44) u52 52),Z3277,(R Z670 u69 69)⟩,⟨Z936,(R Z2196 u59 59),Z3563,Z936⟩⟩,⟨⟨(R u65 Z126 65),Z1335,(R Z2486 u128 128),Z3859⟩,⟨Z518,Z1547,(R u121 Z2934 121),Z518⟩,⟨(R u95 Z764 95),(R u37 Z1913 37),Z3337,(R u95 Z764 95)⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),(R u37 Z2284 37),Z3614,(R (R (R u20 Z1013 20) u28 28) u52 52)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z1423,(R (R Z2618 u52 52) u59 59),(R (R Z3907 u42 42) u106 106)⟩,⟨Z545,(R u127 (R u95 Z1597 95) 127),Z3052,Z545⟩,⟨Z794,(R u101 Z1985 101),Z3425,Z794⟩,⟨(R u85 Z1104 85),Z2358,Z3665,(R u85 Z1104 85)⟩⟩,⟨⟨Z400,(R u95 (R u85 Z1475 85) 95),(R u120 Z2795 120),Z3946⟩,⟨Z595,Z1765,Z3158,Z595⟩,⟨Z818,(R u120 Z2051 120),Z3505,Z818⟩,⟨(R u95 (R u85 Z1169 85) 95),(R Z2408 u63 63),Z3756,(R u95 (R u85 Z1169 85) 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u20 Z1188 20),Z2415,Z3763⟩,⟨(R u1 Z411 1),Z1507,(R u127 (R u120 Z2837 120) 127),Z3965⟩,⟨Z614,(R u36 Z1775 36),Z3182,Z614⟩,⟨Z883,(R u57 Z2080 57),Z3514,Z883⟩⟩,⟨⟨(R u1 Z89 1),(R u57 Z1251 57),(R Z2456 u44 44),Z3817⟩,⟨Z496,Z1536,(R u57 Z2918 57),Z4072⟩,⟨Z719,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3319,Z719⟩,⟨(R u20 Z946 20),(R Z2221 u123 123),Z3572,(R u20 Z946 20)⟩⟩,⟨⟨(R u20 Z149 20),Z1340,(R u50 Z2547 50),Z3864⟩,⟨Z524,(R u127 (R u95 Z1583 95) 127),(R (R u121 Z2945 121) u123 123),Z524⟩,⟨Z782,(R u101 Z1939 101),Z3375,Z782⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z2304 101),Z3619,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z284,Z1432,(R Z2642 u123 123),Z3919⟩,⟨Z554,Z1620,(R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59),Z554⟩,⟨Z805,(R u101 Z2000 101),Z3434,Z805⟩,⟨(R u85 Z1111 85),Z2371,Z3718,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨Z35,(R Z1206 u56 56),Z2421,Z3780⟩,⟨Z455,Z1513,(R u127 Z2849 127),Z3974⟩,⟨Z622,Z1808,(R Z3206 u128 128),Z622⟩,⟨(R u50 (R u20 Z898 20) 50),(R u121 Z2106 121),Z3524,(R u50 (R u20 Z898 20) 50)⟩⟩,⟨⟨(R u1 Z102 1),Z1288,(R Z2461 u44 44),Z3822⟩,⟨(R Z507 u106 106),Z1540,(R u57 Z2926 57),(R (R Z4117 u42 42) u106 106)⟩,⟨Z731,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3324,Z731⟩,⟨Z982,Z2259,Z3589,Z982⟩⟩,⟨⟨(R u36 (R u20 Z157 20) 36),(R (R (R Z1364 u28 28) u31 31) u59 59),(R (R u50 Z2562 50) u52 52),Z3875⟩,⟨Z532,(R u95 Z1587 95),(R u57 Z2950 57),Z532⟩,⟨Z786,(R u37 Z1959 37),Z3399,Z786⟩,⟨Z1076,Z2329,Z3649,Z1076⟩⟩,⟨⟨Z293,(R Z1441 u84 84),(R (R (R Z2697 u84 84) u100 100) u114 114),(R (R Z3929 u42 42) u106 106)⟩,⟨Z565,(R (R Z1631 u28 28) u31 31),(R (R Z3103 u123 123) u128 128),Z565⟩,⟨Z810,(R u36 Z2018 36),Z3443,Z810⟩,⟨(R u21 Z1130 21),Z2382,Z3733,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1222,(R u127 Z2427 127),Z3789⟩,⟨Z470,Z1519,(R u120 Z2892 120),(R (R Z4039 u42 42) u106 106)⟩,⟨Z645,(R u36 Z1825 36),(R u127 (R u95 Z3257 95) 127),Z645⟩,⟨Z926,(R (R Z2193 u44 44) u59 59),Z3547,Z926⟩⟩,⟨⟨(R u65 Z116 65),(R Z1311 u28 28),(R Z2482 u128 128),Z3835⟩,⟨Z515,Z1544,(R u121 Z2931 121),Z4151⟩,⟨(R Z748 u31 31),(R u37 Z1908 37),Z3328,(R Z748 u31 31)⟩,⟨(R u20 Z995 20),(R (R Z2273 u100 100) u106 106),Z3602,(R u20 Z995 20)⟩⟩,⟨⟨(R u36 (R u20 Z161 20) 36),(R u95 Z1373 95),Z2594,Z3896⟩,⟨Z542,(R u127 (R u95 Z1592 95) 127),(R u121 Z2973 121),Z542⟩,⟨Z790,(R u37 Z1969 37),Z3418,Z790⟩,⟨(R u21 Z1080 21),Z2344,Z3658,(R u21 Z1080 21)⟩⟩,⟨⟨(R Z352 u69 69),(R u21 Z1455 21),(R (R Z2777 u53 53) u56 56),Z3938⟩,⟨(R (R Z589 u28 28) u44 44),(R u50 (R u36 Z1724 36) 50),(R u127 (R u121 Z3132 121) 127),(R (R Z589 u28 28) u44 44)⟩,⟨Z815,(R u36 Z2029 36),Z3498,Z815⟩,⟨(R u95 (R u85 Z1157 85) 95),Z2389,Z3752,(R u95 (R u85 Z1157 85) 95)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u57 Z1239 57),Z2437,Z3811⟩,⟨(R Z484 u42 42),Z1529,(R (R u120 Z2910 120) u128 128),Z4058⟩,⟨Z671,(R (R (R u36 Z1844 36) u44 44) u52 52),Z3280,Z671⟩,⟨(R u20 Z941 20),Z2201,Z3564,(R u20 Z941 20)⟩⟩,⟨⟨(R u65 Z128 65),Z1336,(R Z2487 u128 128),Z3860⟩,⟨Z519,Z1549,(R u121 Z2939 121),Z519⟩,⟨Z777,(R u101 Z1933 101),Z3338,Z777⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),(R u37 Z2285 37),Z3615,(R (R (R u20 Z1014 20) u28 28) u52 52)⟩⟩,⟨⟨Z262,Z1424,Z2626,Z3909⟩,⟨Z546,(R u127 (R u95 Z1598 95) 127),(R (R (R Z3073 u44 44) u52 52) u59 59),Z546⟩,⟨Z795,(R u101 Z1986 101),Z3427,Z795⟩,⟨(R u85 Z1106 85),Z2359,Z3668,(R u85 Z1106 85)⟩⟩,⟨⟨Z403,(R u85 Z1481 85),Z2799,(R (R Z3950 u42 42) u106 106)⟩,⟨Z604,(R u36 Z1770 36),Z3178,Z604⟩,⟨Z819,(R u120 Z2053 120),Z3508,Z819⟩,⟨(R u95 (R u85 Z1170 85) 95),Z2409,Z3758,(R u95 (R u85 Z1170 85) 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u20 Z1193 20),(R u127 Z2416 127),Z3764⟩,⟨(R u1 Z415 1),Z1510,(R u120 Z2838 120),Z3966⟩,⟨Z615,Z1782,Z3183,Z615⟩,⟨(R u20 Z894 20),(R u57 Z2083 57),Z3515,(R u20 Z894 20)⟩⟩,⟨⟨(R u1 Z90 1),(R u121 Z1265 121),(R Z2457 u44 44),Z3818⟩,⟨Z497,Z1537,(R u57 Z2923 57),Z4077⟩,⟨Z720,(R u101 Z1889 101),Z3321,Z720⟩,⟨Z954,(R Z2222 u123 123),Z3577,Z954⟩⟩,⟨⟨(R u36 Z150 36),Z1341,(R u50 Z2548 50),Z3866⟩,⟨Z528,(R u95 Z1584 95),Z2946,Z528⟩,⟨Z783,(R u101 Z1940 101),Z3386,Z783⟩,⟨(R u85 Z1060 85),(R u101 Z2311 101),Z3620,(R u85 Z1060 85)⟩⟩,⟨⟨Z285,Z1433,(R Z2645 u123 123),Z3923⟩,⟨Z556,(R (R Z1627 u28 28) u31 31),(R (R Z3099 u123 123) u128 128),Z556⟩,⟨Z806,Z2009,Z3436,Z806⟩,⟨(R u85 Z1112 85),Z2375,Z3721,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1216,(R u127 Z2424 127),Z3782⟩,⟨Z459,Z1515,(R u120 Z2886 120),Z3978⟩,⟨(R Z640 u5 5),(R (R Z1813 u97 97) u100 100),(R Z3207 u128 128),(R Z640 u5 5)⟩,⟨(R u50 (R u20 Z899 20) 50),Z2170,Z3525,(R u50 (R u20 Z899 20) 50)⟩⟩,⟨⟨(R u1 Z103 1),Z1305,Z2462,Z3823⟩,⟨(R Z510 u106 106),Z1541,(R u57 Z2927 57),(R (R Z4121 u42 42) u106 106)⟩,⟨Z742,Z1905,Z3325,Z742⟩,⟨(R (R Z983 u81 81) u84 84),Z2268,Z3593,(R (R Z983 u81 81) u84 84)⟩⟩,⟨⟨(R u20 Z158 20),(R (R Z1365 u28 28) u59 59),(R (R u50 Z2563 50) u52 52),Z3876⟩,⟨Z534,(R u127 (R u95 Z1588 95) 127),(R u57 (R u50 Z2951 50) 57),Z534⟩,⟨Z787,(R u37 Z1960 37),Z3412,Z787⟩,⟨(R u21 Z1077 21),Z2332,Z3651,(R u21 Z1077 21)⟩⟩,⟨⟨Z309,(R Z1444 u84 84),Z2753,Z3931⟩,⟨Z566,(R Z1632 u28 28),Z3105,Z566⟩,⟨Z811,Z2020,Z3445,Z811⟩,⟨(R u21 Z1132 21),Z2383,Z3746,(R u21 Z1132 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u120 Z1223 120),(R u127 Z2428 127),Z3791⟩,⟨Z471,Z1521,(R u120 Z2897 120),Z4050⟩,⟨Z647,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R u127 (R Z3258 u123 123) 127) u128 128),Z647⟩,⟨(R (R (R Z932 u81 81) u84 84) u114 114),(R (R Z2194 u44 44) u59 59),Z3548,(R (R (R Z932 u81 81) u84 84) u114 114)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1312 u28 28),(R Z2484 u128 128),Z3854⟩,⟨Z516,Z1545,(R u121 Z2932 121),Z4152⟩,⟨(R Z749 u31 31),(R u37 Z1910 37),Z3331,(R Z749 u31 31)⟩,⟨(R u20 Z1001 20),Z2276,Z3604,(R u20 Z1001 20)⟩⟩,⟨⟨Z172,(R Z1391 u123 123),(R (R Z2615 u52 52) u59 59),Z3897⟩,⟨Z543,(R u127 (R u95 Z1595 95) 127),(R u121 Z2976 121),Z543⟩,⟨Z792,(R u37 Z1971 37),Z3422,Z792⟩,⟨(R u21 Z1083 21),Z2345,Z3661,(R u21 Z1083 21)⟩⟩,⟨⟨Z375,(R u21 Z1456 21),(R u120 Z2793 120),Z3940⟩,⟨(R (R Z590 u28 28) u44 44),(R u50 (R u36 Z1728 36) 50),(R u121 Z3137 121),(R (R Z590 u28 28) u44 44)⟩,⟨Z816,(R u120 Z2045 120),Z3500,Z816⟩,⟨(R u95 (R u85 Z1166 85) 95),Z2391,Z3753,(R u95 (R u85 Z1166 85) 95)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u57 Z1242 57),Z2443,Z3813⟩,⟨Z486,Z1530,(R (R u120 Z2911 120) u128 128),Z4062⟩,⟨Z689,(R u37 Z1873 37),Z3283,Z689⟩,⟨(R u20 Z943 20),(R Z2217 u123 123),Z3568,(R u20 Z943 20)⟩⟩,⟨⟨(R u65 Z129 65),Z1337,Z2488,Z3861⟩,⟨Z520,Z1552,(R u121 Z2940 121),Z520⟩,⟨Z778,(R u101 Z1934 101),Z3339,Z778⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),(R u37 Z2287 37),Z3616,(R (R (R u20 Z1015 20) u28 28) u52 52)⟩⟩,⟨⟨(R Z270 u5 5),Z1426,Z2630,Z3911⟩,⟨Z547,(R u127 (R u95 Z1599 95) 127),(R (R (R Z3074 u28 28) u52 52) u59 59),Z547⟩,⟨Z796,(R u101 Z1987 101),Z3428,Z796⟩,⟨(R u85 Z1107 85),Z2365,Z3670,(R u85 Z1107 85)⟩⟩,⟨⟨Z405,Z1500,(R (R Z2804 u114 114) u117 117),Z3952⟩,⟨Z606,(R u36 Z1771 36),Z3179,Z606⟩,⟨Z820,(R u120 Z2057 120),Z3509,Z820⟩,⟨(R u85 Z1171 85),(R u127 Z2411 127),Z3759,(R u85 Z1171 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u20 Z1194 20),(R u127 Z2418 127),Z3775⟩,⟨(R u65 Z434 65),Z1511,(R u127 (R u120 Z2840 120) 127),(R (R Z3970 u42 42) u106 106)⟩,⟨Z616,Z1785,Z3184,Z616⟩,⟨(R u50 (R u20 Z896 20) 50),(R (R Z2086 u33 33) u42 42),Z3517,(R u50 (R u20 Z896 20) 50)⟩⟩,⟨⟨(R u1 Z91 1),(R u121 Z1268 121),(R Z2458 u44 44),Z3820⟩,⟨Z499,Z1538,(R u57 Z2924 57),(R (R Z4114 u42 42) u106 106)⟩,⟨Z721,(R u101 Z1891 101),Z3322,Z721⟩,⟨Z956,Z2255,Z3578,Z956⟩⟩,⟨⟨(R u20 Z155 20),Z1355,(R u50 Z2551 50),Z3868⟩,⟨Z530,(R u95 Z1585 95),(R u57 Z2947 57),Z530⟩,⟨Z784,(R u101 Z1941 101),Z3390,Z784⟩,⟨(R u85 Z1062 85),(R u101 Z2320 101),Z3642,(R u85 Z1062 85)⟩⟩,⟨⟨Z287,Z1436,(R Z2646 u123 123),Z3924⟩,⟨Z558,(R (R Z1628 u28 28) u31 31),(R (R Z3100 u123 123) u128 128),Z558⟩,⟨Z807,Z2011,Z3437,Z807⟩,⟨Z1128,(R Z2376 u106 106),Z3722,Z1128⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u120 Z1217 120),(R u127 Z2425 127),Z3783⟩,⟨Z460,Z1516,(R u120 Z2888 120),Z3979⟩,⟨(R Z643 u5 5),(R (R Z1814 u97 97) u100 100),(R Z3208 u128 128),(R Z643 u5 5)⟩,⟨(R u50 Z901 50),Z2188,Z3545,(R u50 Z901 50)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1309 u28 28),Z2466,Z3825⟩,⟨Z512,Z1542,(R u57 Z2928 57),(R (R Z4122 u42 42) u106 106)⟩,⟨Z746,(R u37 Z1906 37),Z3326,Z746⟩,⟨(R (R Z985 u81 81) u84 84),(R (R Z2270 u100 100) u106 106),Z3598,(R (R Z985 u81 81) u84 84)⟩⟩,⟨⟨(R u36 Z159 36),(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R u50 Z2565 50) u52 52),Z3881⟩,⟨Z538,(R u127 (R u95 Z1589 95) 127),(R u57 Z2953 57),Z538⟩,⟨Z788,(R u37 Z1961 37),Z3413,Z788⟩,⟨(R u21 Z1078 21),Z2333,Z3652,(R u21 Z1078 21)⟩⟩,⟨⟨(R Z326 u5 5),(R Z1445 u84 84),(R u50 Z2770 50),Z3933⟩,⟨Z570,(R u95 Z1638 95),(R u57 Z3111 57),Z570⟩,⟨Z812,(R u36 Z2022 36),Z3458,Z812⟩,⟨(R u21 Z1133 21),Z2386,Z3747,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨Z61,(R u120 Z1224 120),Z2430,Z3792⟩,⟨Z473,Z1526,(R (R u120 Z2907 120) u128 128),(R (R Z4054 u42 42) u106 106)⟩,⟨Z648,(R (R (R u36 Z1842 36) u44 44) u52 52),Z3276,Z648⟩,⟨(R (R (R Z933 u81 81) u84 84) u114 114),(R (R Z2195 u44 44) u59 59),Z3551,(R (R (R Z933 u81 81) u84 84) u114 114)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1314 u28 28),(R Z2485 u128 128),Z3858⟩,⟨Z517,Z1546,(R u121 Z2933 121),Z517⟩,⟨Z751,(R u37 Z1911 37),Z3335,Z751⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),(R u37 Z2278 37),Z3613,(R (R (R u20 Z1011 20) u28 28) u52 52)⟩⟩,⟨⟨Z178,Z1421,(R (R Z2616 u52 52) u59 59),Z3902⟩,⟨Z544,(R u95 Z1596 95),(R u121 Z2979 121),Z544⟩,⟨Z793,(R u37 Z1972 37),Z3424,Z793⟩,⟨(R u85 Z1103 85),(R Z2354 u42 42),Z3663,(R u85 Z1103 85)⟩⟩,⟨⟨Z378,(R Z1470 u31 31),(R u120 Z2794 120),Z3945⟩,⟨(R (R Z591 u28 28) u44 44),(R u50 Z1731 50),(R u127 (R u121 Z3143 121) 127),(R (R Z591 u28 28) u44 44)⟩,⟨Z817,(R u120 Z2047 120),Z3501,Z817⟩,⟨(R u85 Z1167 85),Z2395,Z3754,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u57 Z1245 57),Z2445,Z3814⟩,⟨Z488,Z1532,(R u57 Z2915 57),Z4063⟩,⟨Z695,(R u37 Z1875 37),Z3317,Z695⟩,⟨(R u20 Z944 20),(R Z2219 u123 123),Z3569,(R u20 Z944 20)⟩⟩,⟨⟨(R u65 Z130 65),Z1338,(R u57 (R u50 Z2490 50) 57),Z3862⟩,⟨Z521,(R u95 Z1580 95),(R u121 Z2941 121),Z521⟩,⟨Z780,(R u101 Z1936 101),Z3341,Z780⟩,⟨(R u21 Z1046 21),(R u37 Z2291 37),Z3617,(R u21 Z1046 21)⟩⟩,⟨⟨(R Z271 u5 5),Z1427,Z2639,Z3916⟩,⟨Z548,(R u95 Z1600 95),(R (R (R Z3075 u28 28) u44 44) u59 59),Z548⟩,⟨Z797,(R u101 Z1995 101),Z3432,Z797⟩,⟨(R u85 Z1108 85),Z2369,Z3697,(R u85 Z1108 85)⟩⟩,⟨⟨Z406,Z1503,Z2806,Z3954⟩,⟨Z612,(R u36 Z1773 36),Z3180,Z612⟩,⟨Z821,(R Z2059 u100 100),Z3510,Z821⟩,⟨Z1182,Z2413,Z3760,Z1182⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
