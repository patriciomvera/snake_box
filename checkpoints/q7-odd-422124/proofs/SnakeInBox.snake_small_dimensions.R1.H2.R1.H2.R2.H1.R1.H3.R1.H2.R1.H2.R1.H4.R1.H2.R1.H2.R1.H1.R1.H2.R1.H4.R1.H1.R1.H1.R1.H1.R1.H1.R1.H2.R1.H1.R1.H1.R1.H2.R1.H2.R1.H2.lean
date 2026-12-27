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
private def s2751070 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441009) (lf 57349) (lf 57349)) (lf 123705863938201) (lf 745551) (lf 1135037413930401964)) (node (node (lf 84122371432583) (lf 109961632350236) (lf 84122371432583) (lf 84122371432583)) (lf 3288703013) (lf 101553901350691461298487312) (lf 17181769912)) (node (node (lf 86321931657363) (lf 13422362691) (lf 86321931657363) (lf 86321931657363)) (lf 103916265447573) (lf 1810525) (lf 3547567)) (node (lf 102814874558611) (lf 1040431) (lf 141302345474257) (lf 3506497))) (node (node (node (lf 872488965) (lf 3473789) (lf 872488965) (lf 872488965)) (lf 3557072901) (lf 6241755205) (lf 140203773452495)) (node (node (lf 95118293082253) (lf 126454441230366) (lf 95118293082253) (lf 95118293082253)) (lf 15906218125) (lf 132506252353681) (lf 1711436586065690716)) (node (node (lf 30238247673863) (lf 126457259802696) (lf 30238247673863) (lf 30238247673863)) (lf 828762948696850582) (lf 139103053766813) (lf 3408153)) (node (lf 121506572230805) (lf 1859779) (lf 195719646969892) (lf 3293515))) (node (node (node (lf 13221798021) (lf 9664225296) (lf 13221798021) (lf 13221798021)) (lf 56628540137479) (lf 1695823) (lf 141303419314353)) (node (node (lf 114910844559503) (lf 15033720928) (lf 114910844559503) (lf 114910844559503)) (lf 401453) (lf 1531274456747098132) (lf 141304358985951)) (node (node (lf 12282224791) (lf 139653412798566) (lf 12282224791) (lf 12282224791)) (lf 1548349) (lf 12913288357382577569822) (lf 3309863)) (node (lf 87421577519247) (lf 12027736546106338197510) (lf 1071984270166999206) (lf 3391835))) (node (node (node (lf 13355901063) (lf 13087473688) (lf 13355901063) (lf 13355901063)) (lf 162730942431240) (lf 1712209) (lf 13651140118577370775602)) (node (node (lf 14161240211) (lf 126455917625396) (lf 14161240211) (lf 14161240211)) (lf 12282405043) (lf 53332287234073) (lf 17248952545)) (node (lf 88520954912905) (lf 139100906021045) (lf 140202699514015) (lf 3424565)) (node (lf 53328528777241) (lf 12101424440460528091144) (lf 1925347) (lf 3457381)))) (node (node (node (node (lf 9518817198302440767492) (lf 3539313) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1335331) (lf 1794253) (lf 62129856897071)) (node (node (lf 110510650499205) (lf 15771861020) (lf 110510650499205) (lf 110510650499205)) (lf 7315234853) (lf 132506252353743) (lf 8389615675)) (node (node (lf 99516339658901) (lf 15435874371) (lf 99516339658901) (lf 99516339658901)) (lf 846776247694688404) (lf 6241869853) (lf 3178765)) (node (lf 981871590655615122) (lf 11732696716321784971294) (lf 1013431976714698912) (lf 3227975))) (node (node (node (lf 4630618117) (lf 3383707) (lf 4630618117) (lf 4630618117)) (lf 3557072901) (lf 7315496973) (lf 9372026984762365821102)) (node (node (lf 43432789811215) (lf 138549069316126) (lf 43432789811215) (lf 43432789811215)) (lf 385063) (lf 1728595) (lf 1711436585126035516)) (node (node (lf 10268893331) (lf 138551887888456) (lf 10268893331) (lf 10268893331)) (lf 12416639157) (lf 139103053652125) (lf 3522841)) (node (lf 6936696433977169445004) (lf 598085) (lf 13208400242012121219142) (lf 3244369))) (node (node (node (lf 2617319431) (lf 126453501706256) (lf 2617319431) (lf 2617319431)) (lf 127005338427527) (lf 6375989319) (lf 9445818464107209818288)) (node (node (lf 7674638256168252850316) (lf 1925283) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 925745) (lf 14967005383) (lf 140754603163870)) (node (node (lf 18143619768341) (lf 16913358972) (lf 18143619768341) (lf 18143619768341)) (lf 68723570860085) (lf 15101321423) (lf 3457321)) (node (lf 999887088878043286) (lf 13490512007) (lf 16175145191) (lf 3318163))) (node (node (node (lf 1140924423) (lf 10201423896) (lf 1140924423) (lf 1140924423)) (lf 10994736881380318609442) (lf 53331750412305) (lf 1859795)) (node (node (lf 29138736029715) (lf 138550545711156) (lf 29138736029715) (lf 29138736029715)) (lf 12282388627) (lf 6241869907) (lf 3195139)) (node (lf 828750302635278484) (lf 139100905971869) (lf 53332689952801) (lf 3359031)) (node (lf 2214797329) (lf 114912455614661) (lf 7584194637) (lf 3408231)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (lf 811043) (lf 1794243) (lf 69826438291503)) (node (node (lf 900799099506311300) (lf 10603487262) (lf 900799099506311300) (lf 900799099506311300)) (lf 90673421238059478307602444) (lf 132505178579145) (lf 16980599003)) (node (node (lf 810733705035423890) (lf 1925315) (lf 810733705035423890) (lf 810733705035423890)) (lf 3691307031) (lf 68725987057741) (lf 3211535)) (node (lf 1286173) (lf 1597507) (lf 1153045214430625952) (lf 3408201))) (node (node (node (lf 10000343173) (lf 3539327) (lf 10000343173) (lf 10000343173)) (lf 94569074278532) (lf 14027432077) (lf 62129856946225)) (node (node (lf 113810124972175) (lf 12214255651) (lf 113810124972175) (lf 113810124972175)) (lf 11879702671) (lf 1728659) (lf 1153060609606910172)) (node (node (lf 100615582834823) (lf 15772418144) (lf 100615582834823) (lf 100615582834823)) (lf 499771) (lf 1135028616763637916) (lf 3391773)) (node (lf 8117414155484147122316) (lf 565253) (lf 13208400242012120989734) (lf 3391829))) (node (node (node (lf 4765048839) (lf 139647641436176) (lf 4765048839) (lf 4765048839)) (lf 1035923583015338118) (lf 14966989007) (lf 974931)) (node (node (lf 1812111379) (lf 16912769148) (lf 1812111379) (lf 1812111379)) (lf 132503030833297) (lf 14899888326) (lf 141304359002353)) (node (node (lf 10330573015638421454868) (lf 139654083887216) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 4094009373) (lf 123710025097375) (lf 3195179)) (node (lf 1318945) (lf 8486430125394151096454) (lf 131957033582792) (lf 3440993))) (node (node (node (lf 1677795333) (lf 139648178307096) (lf 1677795333) (lf 1677795333)) (lf 1925293) (lf 62128917192781) (lf 8523800679)) (node (node (lf 29139004497941) (lf 109963377180726) (lf 29139004497941) (lf 29139004497941)) (lf 1387141674136125476) (lf 14832853203) (lf 3260675)) (node (lf 17044376608787) (lf 1135011022429847708) (lf 12986944728738600517664) (lf 3277117)) (node (lf 87046200935750735069642768) (lf 114912455614601) (lf 8389501005) (lf 3539303)))) (node (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (lf 1859747) (lf 5436448837) (lf 140203907735783)) (node (node (lf 9887797121270329483268) (lf 10603749406) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12684992677) (lf 132505178579089) (lf 9372081034554964132026)) (node (node (lf 17044108140563) (lf 16913031292) (lf 17044108140563) (lf 17044108140563)) (lf 101717107859607) (lf 8389369885) (lf 3178773)) (node (lf 88521223397525) (lf 811075) (lf 6644342821) (lf 3539273))) (node (node (node (lf 11074117765) (lf 9663963152) (lf 11074117765) (lf 11074117765)) (lf 6912598055) (lf 15906611405) (lf 1657386792527724592)) (node (node (lf 1187857) (lf 1597603) (lf 1187857) (lf 1187857)) (lf 16040452239) (lf 6241853461) (lf 1153060608667254972)) (node (node (lf 10671546515) (lf 15435915366) (lf 10671546515) (lf 10671546515)) (lf 12685107355) (lf 53332690034719) (lf 3211553)) (node (lf 6375596055) (lf 1630279) (lf 128108608413863) (lf 3539285))) (node (node (node (lf 13355786375) (lf 10939990040) (lf 13355786375) (lf 13355786375)) (lf 1333091880531165192) (lf 13893165199) (lf 1007667)) (node (node (lf 10403094675) (lf 12080144436) (lf 10403094675) (lf 10403094675)) (lf 3691421747) (lf 122059885166742) (lf 141304358904033)) (node (lf 101715094462613) (lf 68723570810909) (lf 140202699612319) (lf 3326251)) (node (lf 53328528793625) (lf 48933166964745) (lf 876643) (lf 3539297))) (node (node (node (lf 40133852274697) (lf 98966515908636) (lf 40133852274697) (lf 40133852274697)) (lf 1532067) (lf 62127843385361) (lf 2097384)) (node (node (lf 3556974613) (lf 15772074038) (lf 3556974613) (lf 3556974613)) (lf 1387141674136010772) (lf 16846151899) (lf 3416479)) (node (lf 10404369013426501148690) (lf 450607) (lf 141302345490653) (lf 3375425)) (node (lf 88521357598865) (lf 1044945627757707400) (lf 139104396091565) (lf 3285391))))) (node (node (node (node (node (lf 286725) (lf 3457393) (lf 286725) (lf 286725)) (lf 123705863938193) (lf 12175328519692063703106) (lf 1957999)) (node (node (lf 110510650499207) (lf 123155772080156) (lf 110510650499207) (lf 110510650499207)) (lf 4094042157) (lf 123709085573321) (lf 2056315)) (node (node (lf 99516071190675) (lf 13423370312) (lf 99516071190675) (lf 99516071190675)) (lf 846777897163571364) (lf 6510321755) (lf 3383707)) (node (lf 120407060603027) (lf 1040415) (lf 123709890896033) (lf 3522881))) (node (node (node (lf 1409359877) (lf 3506557) (lf 1409359877) (lf 1409359877)) (lf 434213) (lf 7315497029) (lf 140203773452463)) (node (node (lf 112710479126669) (lf 10604077086) (lf 112710479126669) (lf 112710479126669)) (lf 8707709976289488437388) (lf 8855446076609906966728) (lf 1711436586065690684)) (node (node (lf 10256632915856606773254) (lf 13422649416) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 101167352037526) (lf 139103322218701) (lf 3424537)) (node (lf 103914654638229) (lf 1613893) (lf 195720318058532) (lf 3342667))) (node (node (node (lf 7231862348606289805445) (lf 13087408144) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 88859811120685952352403462) (lf 5436465223) (lf 9445818464107210014928)) (node (node (lf 6493974569610265067656) (lf 15435874339) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288702993) (lf 1531272257321074708) (lf 141304358887647)) (node (node (lf 12282159239) (lf 16107044971) (lf 12282159239) (lf 12282159239)) (lf 4094124085) (lf 15101321435) (lf 3375401)) (node (lf 122606218076311) (lf 13893181639) (lf 1044962122311188646) (lf 3178845))) (node (node (node (lf 13356032135) (lf 109961363914776) (lf 13356032135) (lf 13356032135)) (lf 385069) (lf 53331750412361) (lf 2056419)) (node (node (lf 7748434236364146507923) (lf 12080472116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550840499) (lf 1549291054346862616) (lf 1157564759124345056)) (node (lf 101715631349909) (lf 139100906021021) (lf 9371954918371161129118) (lf 3473717)) (node (lf 2214830097) (lf 12101460469257547055112) (lf 2056427) (lf 3506533)))) (node (node (node (node (lf 1106053) (lf 3359091) (lf 1106053) (lf 1106053)) (lf 303139) (lf 1695939) (lf 69826572574799)) (node (node (lf 110511187370117) (lf 131951865233436) (lf 110511187370117) (lf 110511187370117)) (lf 4094009357) (lf 123709085573265) (lf 8523833435)) (node (node (lf 99516071190661) (lf 15436636262) (lf 99516071190661) (lf 99516071190661)) (lf 846777897163456660) (lf 6510321741) (lf 3244301)) (node (lf 981886983952629915) (lf 499761) (lf 1153045214564941984) (lf 3293511))) (node (node (node (lf 2483200005) (lf 3408255) (lf 2483200005) (lf 2483200005)) (lf 99517413499013) (lf 14027432133) (lf 9372022478413690945710)) (node (node (lf 9961593105864873598982) (lf 139648580960286) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 7449468967) (lf 745555) (lf 141304224768237)) (node (node (lf 87421443301511) (lf 139651399532616) (lf 87421443301511) (lf 87421443301511)) (lf 12416639129) (lf 1135030266232520908) (lf 3195163)) (node (lf 8117288054694580748428) (lf 4899512325) (lf 13208400242012121219110) (lf 3293521))) (node (node (node (lf 4764803079) (lf 15771762704) (lf 4764803079) (lf 4764803079)) (lf 127005875298439) (lf 7449731143) (lf 9445818464106941382832)) (node (node (lf 7674638256168252850312) (lf 16107044899) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7583703057) (lf 14967005335) (lf 140754603065566)) (node (node (lf 13745439023113) (lf 17046683755) (lf 13745439023113) (lf 13745439023113)) (lf 4094074925) (lf 17114603743) (lf 3506473)) (node (lf 999887088878043278) (lf 15503843527) (lf 132506789404873) (lf 3342687))) (node (node (node (lf 1677795335) (lf 15771828248) (lf 1677795335) (lf 1677795335)) (lf 1433773) (lf 62127843434513) (lf 1859763)) (node (node (lf 1677893651) (lf 139650057355316) (lf 1677893651) (lf 1677893651)) (lf 6863008549520194945170) (lf 8255152219) (lf 3219847)) (node (lf 828746454143238280) (lf 139100905906333) (lf 53332555735073) (lf 3408183)) (node (lf 53328528744465) (lf 128106595147973) (lf 7584194605) (lf 3424615)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (lf 1351843) (lf 1925339) (lf 110620845065368920025317422)) (node (node (lf 900803497552822404) (lf 10940039198) (lf 900803497552822404) (lf 900803497552822404)) (lf 11879686309) (lf 114912724066449) (lf 16980598971)) (node (node (lf 810733704834072708) (lf 16107044931) (lf 810733704834072708) (lf 810733704834072708)) (lf 11437512780695877238806) (lf 68725987057693) (lf 3440913)) (node (lf 85837127663781805736280084) (lf 565315) (lf 1859683) (lf 3424585))) (node (node (node (lf 11074084997) (lf 83572547584016) (lf 11074084997) (lf 11074084997)) (lf 1368103) (lf 14832738501) (lf 1657386792662171728)) (node (node (lf 113811198713999) (lf 12215148598) (lf 113811198713999) (lf 113811198713999)) (lf 16040468655) (lf 14698569875) (lf 1153060609606910140)) (node (node (lf 10268893319) (lf 131956428636256) (lf 10268893319) (lf 10268893319)) (lf 8254890043) (lf 1135030266232406172) (lf 3440925)) (node (lf 8117414157133615890572) (lf 112713432342661) (lf 108203214782563297027211302) (lf 3424597))) (node (node (node (lf 9597689991) (lf 85772107743256) (lf 9597689991) (lf 9597689991)) (lf 3288653861) (lf 16040730831) (lf 974899)) (node (node (lf 1812127763) (lf 17046683683) (lf 1812127763) (lf 1812127763)) (lf 97318457409680) (lf 14899888278) (lf 141304359002337)) (node (node (lf 10330573011789929414664) (lf 139654889193596) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 8389107757) (lf 140202833862815) (lf 3244331)) (node (lf 2214846493) (lf 1646665) (lf 1925227) (lf 3473761))) (node (node (node (lf 40133852209157) (lf 86871887822876) (lf 40133852209157) (lf 40133852209157)) (lf 1433763) (lf 53331750395921) (lf 8523800631)) (node (node (lf 1946361877) (lf 123157516910646) (lf 1946361877) (lf 1946361877)) (lf 1387141674136125460) (lf 16846135515) (lf 3293443)) (node (lf 32437673631771) (lf 483383) (lf 12986944728738600452128) (lf 3211583)) (node (lf 88521357631641) (lf 128106595147913) (lf 8389500973) (lf 3178861)))) (node (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (lf 1351717) (lf 6241787981) (lf 132507192058063)) (node (node (lf 9887797121271134789636) (lf 13087522846) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11611185293) (lf 132506252353737) (lf 2072701)) (node (node (lf 30238247673875) (lf 17046683715) (lf 30238247673875) (lf 30238247673875)) (lf 100617327796375) (lf 105181121531399715726917660) (lf 3227925)) (node (lf 88521223397517) (lf 1614019) (lf 7315431461) (lf 3162443))) (node (node (node (lf 13221601413) (lf 10939924496) (lf 13221601413) (lf 13221601413)) (lf 3691307015) (lf 14832738445) (lf 132507192107241)) (node (node (lf 82209907429036952849072136) (lf 13422362659) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1450033) (lf 5973254165) (lf 2089087)) (node (node (lf 12282159251) (lf 15772467302) (lf 12282159251) (lf 12282159251)) (lf 12550824091) (lf 69825498701903) (lf 3293473)) (node (lf 88521357615255) (lf 56630151028807) (lf 127008828350631) (lf 3211609))) (node (node (node (lf 11208351879) (lf 98966247473176) (lf 11208351879) (lf 11208351879)) (lf 162730942447652) (lf 16040845519) (lf 811091)) (node (node (lf 14161191059) (lf 13087703092) (lf 14161191059) (lf 14161191059)) (lf 3959857203) (lf 6510288969) (lf 17249050865)) (node (lf 88520954929289) (lf 68723570745373) (lf 17114587343) (lf 3522861)) (node (lf 2214846481) (lf 44535120437257) (lf 1007723) (lf 3375461))) (node (node (node (lf 4899086345) (lf 100066027552796) (lf 4899086345) (lf 4899086345)) (lf 1925307) (lf 62128917192721) (lf 17181769912)) (node (node (lf 3557007381) (lf 131953610063926) (lf 3557007381) (lf 3557007381)) (lf 103916265447603) (lf 14967070875) (lf 3449251)) (node (lf 87421711769747) (lf 450591) (lf 141302345490641) (lf 3408193)) (node (lf 123705863954585) (lf 1044949476249747592) (lf 132507057627309) (lf 3342703))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 548869) (lf 548869)) (lf 123705863905425) (lf 1695949) (lf 69826572574823)) (node (node (lf 110511187370119) (lf 126454307012636) (lf 110511187370119) (lf 110511187370119)) (lf 7315267629) (lf 132505178595529) (lf 8523849851)) (node (node (lf 99516339626131) (lf 15033172035) (lf 99516339626131) (lf 99516339626131)) (lf 846777897163571348) (lf 68725987057755) (lf 3178761)) (node (lf 102815008776339) (lf 8523309111) (lf 141302345375905) (lf 3547567))) (node (node (node (lf 2483101701) (lf 3539325) (lf 2483101701) (lf 2483101701)) (lf 303109) (lf 5167947789) (lf 140203773255855)) (node (node (lf 112711552868493) (lf 15771877406) (lf 112711552868493) (lf 112711552868493)) (lf 1433647) (lf 8855378520966094717072) (lf 1711436586065559612)) (node (node (lf 87421443301523) (lf 15772221512) (lf 87421443301523) (lf 87421443301523)) (lf 100617260679318) (lf 123709890863261) (lf 3473689)) (node (lf 121506840682645) (lf 5167980613) (lf 1892455) (lf 3178833))) (node (node (node (lf 1105927) (lf 109960827043856) (lf 1105927) (lf 1105927)) (lf 100617059360903) (lf 6376005711) (lf 9445818464107210014896)) (node (node (lf 7674566190327676371080) (lf 15436374118) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7583703085) (lf 1531274456344330260) (lf 1153061709118554334)) (node (node (lf 6715326495144419672198) (lf 16108052592) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4094124061) (lf 140202833862875) (lf 3408169)) (node (lf 122606218043535) (lf 127007486189767) (lf 1071984270166769830) (lf 3211615))) (node (node (node (lf 7305658333200028598407) (lf 123155503644696) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 368675) (lf 62127843434569) (lf 2056403)) (node (node (lf 1220629) (lf 15772057652) (lf 1220629) (lf 1220629)) (lf 12148170899) (lf 1794139) (lf 3162371)) (node (lf 101715631349897) (lf 103915996946589) (lf 1843297) (lf 3506485)) (node (lf 53328528777233) (lf 12101460473106039095304) (lf 1941613) (lf 3539301)))) (node (node (node (node (lf 1204357) (lf 3424627) (lf 1204357) (lf 1204357)) (lf 319523) (lf 1794255) (lf 69826572574767)) (node (node (lf 110511187435657) (lf 138548935098396) (lf 110511187435657) (lf 110511187435657)) (lf 7315365933) (lf 132505178595473) (lf 8255135803)) (node (node (lf 99516339626117) (lf 1925187) (lf 99516339626117) (lf 99516339626117)) (lf 1499191) (lf 8389402717) (lf 3293453)) (node (lf 981886983818403986) (lf 499745) (lf 9445746397716005126304) (lf 3342663))) (node (node (node (lf 4630683653) (lf 3441023) (lf 4630683653) (lf 4630683653)) (lf 810742502000967812) (lf 14832771277) (lf 1974385)) (node (node (lf 87420906365063) (lf 12080021539) (lf 87420906365063) (lf 87420906365063)) (lf 909359) (lf 679955) (lf 141304224768221)) (node (node (lf 100615985504407) (lf 126458870415456) (lf 100615985504407) (lf 100615985504407)) (lf 12416622745) (lf 1008927827197264028) (lf 3277083)) (node (lf 8117414157133615939732) (lf 4899512325) (lf 13208364209366475784230) (lf 3342673))) (node (node (node (lf 2617434119) (lf 131951059927056) (lf 2617434119) (lf 2617434119)) (lf 819750800901554310) (lf 7449862223) (lf 9445818463007429755056)) (node (node (lf 7674638256168252833928) (lf 16107462768) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7583703057) (lf 14161600663) (lf 140204511707358)) (node (node (lf 48929945329673) (lf 17047576702) (lf 48929945329673) (lf 48929945329673)) (lf 4094074909) (lf 15101321375) (lf 3522857)) (node (lf 999887088878010510) (lf 13893165191) (lf 15638257865) (lf 3375457))) (node (node (node (lf 40133852209159) (lf 131951596797976) (lf 40133852209159) (lf 40133852209159)) (lf 1417379) (lf 53331750395977) (lf 1728691)) (node (node (lf 3556941843) (lf 12214362166) (lf 3556941843) (lf 3556941843)) (lf 1482805) (lf 104576584825608357357961242) (lf 3227907)) (node (lf 828750302635278472) (lf 851282596235411612) (lf 12986944728738600517712) (lf 3473719)) (node (lf 6509830169) (lf 110514274869385) (lf 68727060930637) (lf 3457383)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (lf 1368227) (lf 1053962173398220994) (lf 110621361578709332567638062)) (node (node (lf 900803498022609030) (lf 98966650126366) (lf 900803498022609030) (lf 900803498022609030)) (lf 12685025453) (lf 132506252353741) (lf 17114816731)) (node (node (lf 810733705035423876) (lf 16107724912) (lf 810733705035423876) (lf 810733705035423876)) (lf 101717107957927) (lf 8389369933) (lf 3490065)) (node (lf 85837127663781805736280076) (lf 581699) (lf 843875) (lf 3457353))) (node (node (node (lf 13221568645) (lf 85771570872336) (lf 13221568645) (lf 13221568645)) (lf 3691372583) (lf 15906480325) (lf 1657386792662171696)) (node (node (lf 927837190414786694) (lf 1597475) (lf 927837190414786694) (lf 927837190414786694)) (lf 11745419407) (lf 5973368901) (lf 1153060609606779068)) (node (node (lf 12282175639) (lf 138553498501216) (lf 12282175639) (lf 12282175639)) (lf 483355) (lf 1826911) (lf 3490077)) (node (lf 1302559) (lf 109964384813188) (lf 131407277777123) (lf 3473749))) (node (node (node (lf 10134560903) (lf 86871619387416) (lf 10134560903) (lf 10134560903)) (lf 2617548809) (lf 14966972615) (lf 1007715)) (node (node (lf 5570224147) (lf 17046986878) (lf 5570224147) (lf 5570224147)) (lf 131953275027628) (lf 14094483606) (lf 17249067249)) (node (lf 10330573015638421454856) (lf 8389107741) (lf 17114587355) (lf 3260715)) (node (lf 18144022437905) (lf 48933166964805) (lf 893035) (lf 3490145))) (node (node (node (lf 4899020805) (lf 10469269532) (lf 4899020805) (lf 4899020805)) (lf 1532079) (lf 62128917192777) (lf 7986798647)) (node (node (lf 29138736029701) (lf 126456051843126) (lf 29138736029701) (lf 29138736029701)) (lf 1387137825643986964) (lf 14832853147) (lf 3326211)) (node (lf 50029859676187) (lf 483359) (lf 12986944728738332016672) (lf 3277119)) (node (lf 88521357631633) (lf 1044949476249747652) (lf 110016824881924623630434348) (lf 3309933)))) (node (node (node (node (lf 873787397950718084) (lf 3416479) (lf 873787397950718084) (lf 873787397950718084)) (lf 3557138469) (lf 7315529805) (lf 140203907735759)) (node (node (lf 86321394720901) (lf 109961766567966) (lf 86321394720901) (lf 86321394720901)) (lf 15906218149) (lf 123709085524113) (lf 68727732019261)) (node (node (lf 17044108140551) (lf 17047249022) (lf 17044108140551) (lf 17044108140551)) (lf 101167352135846) (lf 139103322218715) (lf 3277079)) (node (lf 103914654638235) (lf 1630403) (lf 195720318304324) (lf 3195211))) (node (node (node (lf 11074183301) (lf 98965710602256) (lf 11074183301) (lf 11074183301)) (lf 6912663591) (lf 15906480269) (lf 132507192074449)) (node (node (lf 82209907429036952849055752) (lf 13423108168) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 401455) (lf 6241689621) (lf 8523735135)) (node (node (lf 100615985488007) (lf 131956831289446) (lf 100615985488007) (lf 100615985488007)) (lf 16845856923) (lf 53332689936415) (lf 3211559)) (node (lf 122606352326811) (lf 56629748359175) (lf 131407143297191) (lf 3293529))) (node (node (node (lf 13355835527) (lf 100065759117336) (lf 13355835527) (lf 13355835527)) (lf 162730271342600) (lf 16040714383) (lf 811059)) (node (node (lf 10403111059) (lf 109963242962996) (lf 10403111059) (lf 10403111059)) (lf 3557187603) (lf 6510288921) (lf 17249050849)) (node (lf 101715631349911) (lf 95509714816837451367415836) (lf 14966972575) (lf 3375413)) (node (lf 6509830175) (lf 12101460473106039095364) (lf 1941739) (lf 3391845))) (node (node (node (lf 4899151881) (lf 10469531676) (lf 4899151881) (lf 4899151881)) (lf 1053944579064430754) (lf 101553310987325458780586000) (lf 2097336)) (node (node (lf 3556941829) (lf 138550679928886) (lf 3556941829) (lf 3556941829)) (lf 101716973740197) (lf 14698569883) (lf 3482023)) (node (lf 102815008792731) (lf 1040439) (lf 123710025113761) (lf 3440961)) (node (lf 123705863954577) (lf 1044949476249731208) (lf 139104127393965) (lf 3375473))))) (node (node (node (node (node (lf 286739) (lf 3506545) (lf 286739) (lf 286739)) (lf 725166411895472272) (lf 1679555) (lf 62129856897103)) (node (node (lf 84122371432581) (lf 10469859356) (lf 84122371432581) (lf 84122371432581)) (lf 4094009381) (lf 114912858284177) (lf 8389615707)) (node (node (lf 86321931657349) (lf 15033983072) (lf 86321931657349) (lf 86321931657349)) (lf 828761849185206420) (lf 8389369947) (lf 3326217)) (node (lf 837756402579759250) (lf 8523276319) (lf 1153045214564942032) (lf 3211591))) (node (node (node (lf 4630585349) (lf 3359103) (lf 4630585349) (lf 4630585349)) (lf 3557138469) (lf 7315628109) (lf 8855513644349823500462)) (node (node (lf 112710479093893) (lf 131951999451166) (lf 112710479093893) (lf 112710479093893)) (lf 401455) (lf 8855446076609906966672) (lf 14020088513050138345532)) (node (node (lf 100615582834835) (lf 131954818023496) (lf 100615582834835) (lf 100615582834835)) (lf 101717107974297) (lf 139103322218653) (lf 3490073)) (node (lf 103914654638221) (lf 5167980613) (lf 61029808136231) (lf 3211601))) (node (node (node (lf 1543577607) (lf 123154966773776) (lf 1543577607) (lf 1543577607)) (lf 127005875364007) (lf 7449747535) (lf 8892402629997261095088)) (node (node (lf 7674638247921714299016) (lf 1335403) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 401425) (lf 1531274456746983444) (lf 140754603163886)) (node (node (lf 1253401) (lf 16912449643) (lf 1253401) (lf 1253401)) (lf 8389107771) (lf 123710025195679) (lf 3424553)) (node (lf 720663361889681550) (lf 15503794375) (lf 1071983720075411622) (lf 3293535))) (node (node (node (lf 1122313) (lf 126454038577176) (lf 1122313) (lf 1122313)) (lf 483373) (lf 62128917192783) (lf 2056371)) (node (node (lf 15944596496403) (lf 131953475846196) (lf 15944596496403) (lf 15944596496403)) (lf 12550856883) (lf 6376104027) (lf 3187075)) (node (lf 720660063086346376) (lf 139100905971885) (lf 53332690051153) (lf 3522869)) (node (lf 6509830173) (lf 12101460473106039078920) (lf 8389533805) (lf 3359079)))) (node (node (node (node (lf 1335429) (lf 3539315) (lf 1335429) (lf 1335429)) (lf 417827) (lf 1925327) (lf 69826438291535)) (node (node (lf 684626317392527492) (lf 139648446742556) (lf 684626317392527492) (lf 684626317392527492)) (lf 7315234829) (lf 123709085556937) (lf 17114833147)) (node (node (lf 702645114753925252) (lf 1597547) (lf 702645114753925252) (lf 702645114753925252)) (lf 3691405351) (lf 6510321693) (lf 3326221)) (node (lf 981886983952621714) (lf 175925887369248) (lf 1153045214564843680) (lf 3375433))) (node (node (node (lf 9463472261) (lf 3506559) (lf 9463472261) (lf 9463472261)) (lf 98967590576290) (lf 15906513101) (lf 62129856946257)) (node (node (lf 96217938927759) (lf 12080930868) (lf 96217938927759) (lf 96217938927759)) (lf 11879702695) (lf 1794259) (lf 141304224768189)) (node (node (lf 10671562903) (lf 15033262176) (lf 10671562903) (lf 10671562903)) (lf 101717040857240) (lf 1135030266232520860) (lf 3293467)) (node (lf 8117414157133615939724) (lf 630853) (lf 13208400238163494748198) (lf 3375445))) (node (node (node (lf 4764917767) (lf 138548129792016) (lf 4764917767) (lf 4764917767)) (lf 1035927981531652258) (lf 14027448519) (lf 1007735)) (node (node (lf 1543675923) (lf 16912449571) (lf 1543675923) (lf 1543675923)) (lf 132503030849681) (lf 14966907031) (lf 17249067261)) (node (node (lf 10330320810210796666888) (lf 138554572243056) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 8389107765) (lf 140202833862863) (lf 3162411)) (node (lf 999886538786652302) (lf 15503777927) (lf 16175145161) (lf 3408225))) (node (node (node (lf 4899020807) (lf 138548666662936) (lf 4899020807) (lf 4899020807)) (lf 1532077) (lf 62127843418185) (lf 137454121795762)) (node (node (lf 15944596496389) (lf 13087719478) (lf 15944596496389) (lf 15944596496389)) (lf 33538661720085) (lf 14967087323) (lf 3252619)) (node (lf 828750302635262088) (lf 1135011022429913260) (lf 106389051217826615441096736) (lf 3522871)) (node (lf 6509830161) (lf 128107132035271) (lf 68727060930605) (lf 3506535)))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (lf 1466531) (lf 1679437) (lf 110621361574202983892762670)) (node (node (lf 1155085) (lf 100066161770526) (lf 1155085) (lf 1155085)) (lf 15906250925) (lf 123709085556881) (lf 17114816699)) (node (node (lf 1237015) (lf 16912449603) (lf 1237015) (lf 1237015)) (lf 101717107957911) (lf 6241755165) (lf 3522833)) (node (lf 85837127663781805736230924) (lf 680003) (lf 1053968771877191842) (lf 3490121))) (node (node (node (lf 10000375941) (lf 86871082516496) (lf 10000375941) (lf 10000375941)) (lf 3154436103) (lf 13758931085) (lf 1657386792661942320)) (node (node (lf 927837191354310790) (lf 1335363) (lf 927837191354310790) (lf 927837191354310790)) (lf 16040452263) (lf 6241853509) (lf 1139548160517701820)) (node (node (lf 100615985488019) (lf 139653010145376) (lf 100615985488019) (lf 100615985488019)) (lf 1007675) (lf 69825498701915) (lf 3522845)) (node (lf 6375596059) (lf 112163408068740) (lf 131407277777095) (lf 3490133))) (node (node (node (lf 11208302727) (lf 10200834072) (lf 11208302727) (lf 11208302727)) (lf 3288653833) (lf 16040714439) (lf 1007699)) (node (node (lf 10134659219) (lf 100067638165556) (lf 10134659219) (lf 10134659219)) (lf 1466419) (lf 14899789974) (lf 17249067233)) (node (lf 10330573015638421438472) (lf 68723570810925) (lf 14967070879) (lf 3309867)) (node (lf 2214846489) (lf 40136939708425) (lf 909419) (lf 3514795))) (node (node (node (lf 1677860873) (lf 10940022812) (lf 1677860873) (lf 1677860873)) (lf 1925295) (lf 53331750363153) (lf 17248886969)) (node (node (lf 1677893637) (lf 12214689846) (lf 1677893637) (lf 1677893637)) (lf 11363464594523139899412) (lf 14967070931) (lf 3350935)) (node (lf 10404224882845128286226) (lf 1040443) (lf 12986944727638820388896) (lf 3350935)) (node (lf 123705863954589) (lf 936859236700815496) (lf 139104396091597) (lf 3211631)))) (node (node (node (node (lf 1089541) (lf 3441021) (lf 1089541) (lf 1089541)) (lf 368677) (lf 5436448781) (lf 140203907735727)) (node (node (lf 112709673787525) (lf 123155906297886) (lf 112709673787525) (lf 112709673787525)) (lf 15906349229) (lf 132505178546321) (lf 68727731888189)) (node (node (lf 30238650343447) (lf 123158724870216) (lf 30238650343447) (lf 30238650343447)) (lf 101167352135830) (lf 123709890977949) (lf 3375385)) (node (lf 121506840682651) (lf 1728707) (lf 195720318304292) (lf 3244363))) (node (node (node (lf 13221666949) (lf 100065222246416) (lf 13221666949) (lf 13221666949)) (lf 6912532487) (lf 8707854109071898083468) (lf 141303419347177)) (node (node (lf 114909770817679) (lf 15033172003) (lf 114909770817679) (lf 114909770817679)) (lf 7583703087) (lf 1531274456747098180) (lf 14093884496544902529118)) (node (node (lf 10671546503) (lf 138553901154406) (lf 10671546503) (lf 10671546503)) (lf 1126003273486450842) (lf 69825498701855) (lf 3227943)) (node (lf 122606352326807) (lf 12027628456416746422278) (lf 1071984270166999238) (lf 3359067))) (node (node (node (lf 11208417415) (lf 10201096216) (lf 11208417415) (lf 11208417415)) (lf 162730942447624) (lf 8781650092566125265038) (lf 679987)) (node (node (lf 12013756563) (lf 123157382692916) (lf 12013756563) (lf 12013756563)) (lf 3959873587) (lf 5973286937) (lf 141304224686305)) (node (lf 101715094462601) (lf 103916399665309) (lf 17114587295) (lf 3391797)) (node (lf 2214830105) (lf 99135164195684672269221896) (lf 1958123) (lf 3424613))) (node (node (node (lf 79791760533807327459983364) (lf 13087506460) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1417261) (lf 101553901283135817486237712) (lf 1900728)) (node (node (lf 83417800140907063963435012) (lf 139650191573046) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 103916265447589) (lf 9224371956933029675162) (lf 3514795)) (node (lf 120407194837147) (lf 385055) (lf 141302345490593) (lf 3473729)) (node (lf 88521223381137) (lf 745549) (lf 1080994218401956012) (lf 3408241))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c8c4aac8130fa1 0x8ac1b2830a92af 0xb8418f4959821a 0x41c084822c92b7) (w 0x1a8432b84be845b 0x1bf440f87b512bb 0x168c3ef87e10df6 0x1f724afc5e70752)) (q (w 0x258e3ff8961903a 0xb644b2c0f905e5 0x25a62ad84d092cf 0x206a4b5c8290ed1) (w 0x25be3e7896d903a 0x224b8c5710d42 0x10524b9c06b00e2 0x6a40d6843b09de))) (q (q (w 0x25de33286c492eb 0x6cc4bcc339031d 0x151c20a497b8356 0x1a3c358497d8aa2) (w 0x260609784d292ff 0x20644c1c829104d 0x15241e184d6930b 0x77c079814e930f)) (q (w 0x262e4b687fe9313 0x25fa4c6c6330d42 0x23a4475898f8d9e 0x264e2ca85a89323) (w 0x1cca398c81d0e61 0x1dea4cac7611026 0x205c3ce4997903a 0x2ac20187111333)))) (q (q (q (w 0x1ad2000c0050002 0x20a43e640058d1e 0x202c33040ab904e 0x1b3c33c47118e06) (w 0x247c49a85cd1017 0x1d824cdc92d126e 0x196c2d0499d9026 0x268640e87b0933f)) (q (w 0x265417b49a38f9e 0x1f5c3ea49a5832e 0x1d7a4d4c781134f 0xf1c26a49ab932e) (w 0x26be40987b2935b 0x26c60cb84c50e66 0x1aca4d9c54d09a5 0xf2426b49b58d1e))) (q (q (w 0x124dcc55f136f 0x20a440c49bb8da6 0x26fe0f981c6937b 0xe224e0c5cf0d01) (w 0x270e32c82db0d7e 0x271649486cf1255 0x1f9c4e3c8290ff9 0x1cd637f87349393)) (q (w 0x18e24e5c81d0ffd 0x1f243d049cd92c6 0x273e13484030eae 0x724e8c2e50609) (w 0x1bdc3ac49d38792 0x1f3c2bb475984d2 0x275e32e85a093ab 0x26024ecc3690d69))))) (q (q (q (q (w 0x7cc0b349818abe 0xfe421583fa93b7 0x277640e875e8857 0x14a44efc5f70d71) (w 0x1edc3eb876493c3 0x279626182f513c7 0x279e3f088050f69 0x15da4f4c5a10986)) (q (w 0xf2426a49eb9346 0x27be1b4830493db 0x13124f8c9ab071d 0x131a17bc2f70cbe) (w 0x199c4ec49f393d6 0x27de3eb87b693eb 0x274a4fcc50d10dd 0x19b426a49d3873a))) (q (q (w 0x8040f9889e93f7 0x27fe2f286b893fb 0x1f9a500c54d09ad 0x28163ed8a039052) (w 0x16ba503c66d0641 0x1a4427f4a09940a 0x283629185869417 0x1052507c2d70641)) (q (w 0x197c2614a118a42 0x1d5e3ab82689427 0x163a50ac5010b21 0x209a50bc1fb0aa6) (w 0x149c4ec49c7938e 0x12cc0c184fe9433 0x4cc094801c8307 0x224c44d801c8967)))) (q (q (q (w 0x4bc09981291137 0x85c19088b29437 0xb844f74a1d842a 0x287e367892893df) (w 0x207a510c99d103d 0x28843524a239026 0xbe2512c2f91443 0x289e11182c913e2)) (q (w 0x59a514c9ab05e5 0x7441c74a2b811a 0x7942b94a2d8576 0x28be26d892883cb) (w 0x1a62518c4db11b9 0x9dc13a84f90d82 0x28ce26d88628d33 0x157c4c086650d99))) (q (q (w 0x28d41bd889c946b 0x136c431837d1256 0x21c436a886c946f 0x216c194885c9473) (w 0xcac19688d69477 0xcac4784a3b9476 0x28de51b84db10c6 0x24aa51ec4db11e1)) (q (w 0x88c12d4a3f86fa 0xf1c51b867e9483 0x28de2dc85bd09ba 0x1d124cbc9971035) (w 0x29163af8a43903a 0x88c16482f104b6 0x2926083816e948f 0x292e3a388130ef9)))))) (q (q (q (q (q (w 0x144c510ca2105e1 0x197c1794a4d86b2 0x29462f38638949f 0x2152529c4750592) (w 0x86c12d4a5583ba 0x1bf44018a5294af 0x29661c1885494a7 0x1f4452dc8130f25)) (q (w 0x15d452fc3e514bb 0x1b12530c1ef00f6 0x1ec4194a638d1e 0x299e40886ec94cb) (w 0x9f2534c0090ea6 0x204c3a34a6b86ce 0xd861b08a6a94db 0x100c0048a670f3d))) (q (q (w 0x1afc1c0861294cf 0x25bc35246138d0a 0x29be32a859e94d7 0x28e2538c2e1060d) (w 0x1a9435486850bce 0x1ec440e87909473 0x12fa53ac3dd14e7 0xdf442e4a779346)) (q (w 0x5fc29084fe94f3 0x29f61d483dc94f7 0x29fe3e886fb0f26 0x15d40a081d10399) (w 0x21741c186bd10aa 0x1f44400863706fa 0xb241ee87930df6 0x21c451b83b90752)))) (q (q (q (w 0x1b6c43684750d9e 0xd8c1b5827c9503 0x143c42981b31507 0x1ec426184bf01ca) (w 0xea41ee87910df2 0x128c2168431017e 0x11d41e9886b0aca 0x14a450840bf90da)) (q (w 0x17f401f843e9423 0x36420a827d003a 0x6cc0d7817f02fa 0x60a2feca111506) (w 0x27420a801d0d22 0x60e50885fd0146 0x79c53fca7f0aed 0x21b423a83b90a1e))) (q (q (w 0x214c0fa8182950b 0x2d405b80bf150a 0xee41ce8a81056a 0x21ac51b8063042a) (w 0xa8a05fc6db0796 0x36413e801d007a 0x1adc0d981af0d26 0x128c21784310182)) (q (w 0x2d405b8a830306 0x3065088215056a 0x1f740c1c2230b41 0x4343c8885b0df2) (w 0x6bc06c801d07ba 0x128c21883a90366 0xe7450883d30772 0x29e2540c86b1506))))) (q (q (q (q (w 0x1bdc37a4a85848e 0x1bde0a084d28deb 0xe0c42a837d10ba 0x2fc25486cf10e2) (w 0x2a1e32d859c817f 0x1be43d887dd097e 0x14fc37b88549513 0x1e7437587f70c26)) (q (w 0x12a432884ab0806 0x217c43485a5097e 0x1b54438862d0a1a 0x41400e46f79056) (w 0x214c1708305021a 0xd3c1aa885b1476 0x1bda545c30d0682 0x206c37c846d08c6))) (q (q (w 0x1a9440f86fb0f66 0x1b5443886851516 0x1e441d483dd0a1a 0x2a2c352881b0df2) (w 0x8541dc839d049a 0x1a142868a3700c6 0x2fc43786d510e2 0x1bde36a8871150a)) (q (w 0xf92529ca530fa5 0x30c37c80670f22 0x214c35280a31036 0x7bc0f3838d1066) (w 0x1054529857703a2 0x1b8c36686830d2a 0x21ac2b283b9073a 0xabc436847510de)))) (q (q (q (w 0xf2c51b85bd056a 0x2fc37b886f0a1a 0x2a163c88a7c94a7 0x2a1437c881b1471) (w 0x11d4529824d1516 0xee41ce86f710da 0x143451b8063042a 0xcba05fc0bf10de)) (q (w 0x274217ec2fd062a 0xb9c13e46f7820a 0x274608689ee85cf 0x2fc4f7c3c710c5) (w 0xabc545824c817f 0x1a8423085e50c8e 0x1f3440c856d0d4a 0x3440bb4a39842a))) (q (q (w 0x12ac27684c101a3 0x1cac3ce87b30806 0x1fdc40f86eb0df6 0x79c1c686130d4a) (w 0x1a142b6857108c6 0x184e1c183770a1a 0x206c395ca8b0d49 0x105c30987cf0df2)) (q (w 0x217442a8557082a 0x21a4435837d0706 0x1434342853510be 0x1bec40f872a8c27) (w 0x21741d484bf0f66 0x209c30986510ce6 0x218c51c87030f7e 0x21bc342850d078e))))))) (q (q (q (q (q (q (w 0x18b436a86db10e2 0x18c10a85a5073a 0x14d451b85bd0b72 0x1a82309c0bf08aa) (w 0xee453e472b8d0a 0x15b43e886fb0f26 0x14d4309886d08ea 0x256a413ca37017e)) (q (w 0x28e642e885b1476 0x28ea413c82713dd 0x4340d949ef86fa 0xbb4186832e94a7) (w 0x2a0432d84c2951b 0x7d40d985fd01ca 0x20cc3d883a90146 0x298437c84150ac6))) (q (q (w 0x2a0c3378a850d22 0x2a3442e8247062a 0x218c33f847513de 0xee41ce83c70992) (w 0x14d44358063042a 0x1404309886d08aa 0x1b3c438850f10a6 0x2fc413850d10de)) (q (w 0x15942dc85bb146e 0x184e348866e817f 0x209e28780fb0981 0xcba530c3a9097d) (w 0x25bc2bb4a8185da 0x2a3640c86a492df 0x2fc547c5b90cf1 0x2a462f388fa817f)))) (q (q (q (w 0x1052549c4750aed 0x192c322844f0bf6 0x29ac2b84645873a 0x192c14b864294d7) (w 0x93214bc6430c02 0x1a5c13e4601855e 0x2a5e4cb86a2952b 0x1a8a54cc34f071e)) (q (w 0x1f5c3cb4a9b8bde 0xf9454fc74b153b 0x2a86164847504be 0x55c394c7010e51) (w 0xb242f38a989547 0x2a9e0798878954b 0x207a554c4610aed 0x195c2604aab935e))) (q (q (w 0x1bfc40f87b70d4a 0x1d863b087650df6 0x2ab637786ed0011 0x1d84557c22305f1) (w 0x1ecc2604ab1869e 0xbcc40f865f0df6 0xf7a559c7610d4a 0x55a539c4c714e6)) (q (w 0x290c3d84ab58e42 0x290e1d484c704ba 0x2a8255bc65f0981 0x5f40e44ab980fa) (w 0x2af62f389269577 0x24aa55fc37d11e1 0x1dc0aa4ac1878e 0x14d425484d29587))))) (q (q (q (q (w 0x15c425f8117158b 0x1f3c3d98ac782aa 0x207c37c86fb0e42 0x1f41f14ac99036) (w 0x1a941a788dd1597 0x1be437d8791103e 0x2b3625f87b10f66 0x2aca567c3a911b9)) (q (w 0x15c2559c0f9069e 0x134c37d85350fa2 0x2b341f184a90f26 0x2374567831900fa) (w 0x2acc0f683b9065e 0x1f445544acd8a1a 0x1e4c2f286fb0c8e 0x1f456483e30d42))) (q (q (w 0x1a14554c50d0772 0x23c2564cabf03da 0x2b241be8ad18752 0x2b34194824d055e) (w 0x16f42dc8063042a 0x2fc1e38685146e 0x159435d869b0dc6 0x1f44404ac9951e)) (q (w 0x91c173831e959b 0x16e433f42e7842a 0xed602083b495a7 0x1d1a56ac2e10605) (w 0xb84472495592aa 0x1d36380874c95af 0x2b4a3b7c7010edd 0x11d41f24ac99592)))) (q (q (q (w 0x1c06380876695b3 0x9a23b3c81f0d41 0xca45384a6994d2 0x2b6e52e857694e3) (w 0x19643b0c76105e5 0x2ace07c8ab3069e 0x11d41d48a75098d 0xf7253ac92b12a2)) (q (w 0x28dc5594add88ea 0x9a256fc50d017e 0x1f40ab47538ea6 0x131c3d886f90e42) (w 0x7b42868ae18752 0x1a8434186cc95c7 0x1ecc37d881f15cb 0x1a8455584c08f67))) (q (q (w 0x2ba6327865115cf 0x206426086570d41 0x197c5734aeb8f5e 0x14d43d94aed8cb2) (w 0x1ec437c87cf0ae2 0x119c53347b383da 0x55c0a88577008e 0x206c37c87210f9e)) (q (w 0x195c25584ad0d42 0x131c26083b1075e 0x24040f6850d0f66 0x249c2f388bb1246) (w 0x16f41dc8a7515c6 0x1ece28683c7146e 0x24aa53ac6550b39 0x7b43d986d515c2)))))) (q (q (q (q (q (w 0x1ece28683c7146e 0x1ec437c87911595 0x2bbe3cf840295c7 0x2a3c05f8ac90f65) (w 0xd941af827c8f67 0x2bc64cb86a886bf 0x1a92579c3290cfd 0x206c25f8af58cae)) (q (w 0x185a57bc6f90f62 0x1be43ff8635055a 0x100c34386a11036 0x1bac3fb846708e2) (w 0x1bb4377879f0dd2 0x1bae40288028dd3 0x15dc31c879f8fa6 0x1a0c29a86cc9007))) (q (q (w 0x1a8457dc57115f3 0x1be437d881b0fa2 0x25cc12f87450e8e 0x7b416488030dd2) (w 0x248c45d8927157a 0x1c9456346e99202 0x1bec37e87b10fa2 0x1e443c987950df2)) (q (w 0x2b1e03e83a91596 0x2bf62bb8a5d07b9 0x2b1a53fc47514fd 0x169436a86e903da) (w 0x2aa2374c50d0466 0x29c412681ed055e 0x16842f3821b12a2 0x12fc32b865b0d42)))) (q (q (q (w 0x1be43d887dd1036 0xea403e83e30f22 0x8541dc86e91256 0x28dc2de85b900c6) (w 0x3ac072850d078e 0x7b423a8afc8dd3 0x23ac56786d511ce 0x1ecc56486e911ba)) (q (w 0xee4547850d15be 0x1ba61e380bf146e 0x1ece36786d5129d 0x1ecc4a986db12a1) (w 0x2aa633383088fbb 0x552563c36913b2 0x19c0ab4ac980fa 0x8cc1dc8ab895bf))) (q (q (w 0x27143ee8aff946e 0x1c824e2c3c7151e 0x55c580c75f103a 0x2c164b087909607) (w 0xa641174b078b46 0xb2452042ff85fe 0x2c2e49388dd1613 0x2c2c586c3a91595)) (q (w 0x1f4437d87470f26 0x97237dc1ed0aea 0x1d1e56587990e9a 0xed421f84610df5) (w 0xbd21dac3b9073a 0x2c3e3af87b11426 0x134c14d85350769 0x91c194831904fa))))) (q (q (q (q (w 0x8cc51b83c7042a 0xe741e58415017e 0x2c461be88fa876b 0xed41dc8abf1572) (w 0x178c35686910d26 0x1ba44e285bb0cde 0xf1c54786db05fa 0xbf605f8233146e)) (q (w 0x284426080f31101 0x1d1440e89250f62 0xe7455c82c904b6 0x222a1dac5010772) (w 0x1f45088a4301e6 0x14041da8927128a 0x12a433282ff0d6e 0xf2c10a839d05fa))) (q (q (w 0xf1c10d8a8f0db6 0xbf61198a37017e 0x168c1dac9610e89 0x249c03e83a904ba) (w 0xea45838a7c9423 0xca45088abf08ea 0xbf42f2829d045e 0x28dc11982150772)) (q (w 0x2fc37489c5078e 0xbf654786db0436 0x19fa508c03d0609 0xc1217ec5b905fa) (w 0xea43a342998532 0x3e417a474780fa 0xc0c357866e9487 0x2c1e40287949573)))) (q (q (q (w 0x3e45534b138e4a 0xbae06f82ea954f 0x211258acb1302ad 0x2b5258bc47508f6) (w 0x2bfc05f4b198652 0x1f458a8ad895ff 0x1bbc3768972962b 0x1bbe194895a8ddb)) (q (w 0xe8c04a80430039 0x7d40cd817b0332 0xd3437c8881161e 0x2c2c1118a270e8a) (w 0x2afc37788dd01f2 0x7b43168233042a 0x18c1ce81cf039a 0x2fc37489c505fa))) (q (q (w 0x25657f83c7146e 0xad405a81f50181 0x22041a68a268183 0x1bbc46e80f90182) (w 0xe7404a82b5049a 0xf2c03182150aca 0x2fc0f689250c5a 0x2afa04ac3c715fe)) (q (w 0x7d42fe40c18282 0xd3442280a51102 0x289c230847b04fa 0x237437d869301f2) (w 0xc5412386ef0cde 0x155c33f8abf082a 0x30404a85350992 0x8cc10a83b9073a)))))))) (q (q (q (q (q (q (q (w 0x18b41e585bb00c6 0x1ba44e281ed124a 0x2bfc2dc8a37017e 0xe8c2614095878e) (w 0x3061c1889c814b 0x27141e38aff012a 0x19e204ac0bf0dd2 0x16e449381998db6)) (q (w 0x88c3a3419b878e 0x19fc36d832911ce 0x16e41dc82330cf2 0x3cc53942fd946e) (w 0x19e436d8b10862b 0x27140cd82fd0b72 0x25605f80950dd2 0x130c0cdc9a10e41))) (q (q (w 0x17f628584be85fb 0x2237dc37d11f9 0x24a2372c6e70dca 0x1bec4e246e78752) (w 0x86c53888e88e8f 0x55c12e80e501f2 0x1bf437f87250e96 0xea456587950f2e)) (q (w 0xee40f6874700fa 0xf1c4948a370466 0x25605f86e9012a 0x2fe37c87b10981) (w 0x1d22374c77b071d 0x1d1e39286fd900a 0x2a523cac7011485 0x2bec35249738bc6)))) (q (q (q (w 0x1be437f881b0faa 0x1bfe1c7877b0f02 0x2716260819b02a1 0x29ce105820f1485) (w 0x1c8a54ac12102a9 0x2afe3be87239026 0x1a3c3634afb82a2 0x180610a860095ff)) (q (w 0x55a585c50f10f5 0x1da41894b0f81ea 0x28406447038e06 0x2c4632c86a48ed3) (w 0x1be43af881b05e6 0x1d7e58981548df3 0x2272589c2d7063d 0x28c2514b1b80fa))) (q (q (w 0x2c760ff80c30196 0x23aa58fc9a90aed 0x23a43678b2186fa 0x2540a38a3b065a) (w 0x16e433c85b90cfe 0x2c96195867e9647 0x2c9e3eb87e30b45 0x2b4e04a832b15a5)) (q (w 0x2c22594c07b1541 0x2cae23a8a7d153e 0x8cc1be88f111f6 0x2cac4954b2d8772) (w 0xee41198b2d0fba 0x2cae33c86cf0db6 0x2caa596c8290e85 0x2b4c5918a370b72))))) (q (q (q (q (w 0x2c744274b2b878e 0xad4550806700f6 0xf2c4948601049a 0xee410a8233078e) (w 0x1b543ee856500c6 0x28dc04a86fb12a6 0x28a2597cad31656 0xb64164838f01f6)) (q (w 0x79c1a688fd0fba 0x2cac37d8b2f111a 0x16e433c8b2315a6 0xd6407d87608df7) (w 0x2c8e2f386a09453 0x134c25784b10319 0xad40e681cf03e6 0x18c10a824d04ea))) (q (q (w 0x2cbe1be88969657 0x28a44df837d10f5 0x1a6433782d705d6 0xad45978b2b0992) (w 0x18c10a824d04ea 0x2b4c28682ed0d36 0x1bec04a8a370b76 0xcac0978b2e937f)) (q (w 0x26fc04a85b90cfe 0x144c51449bf8706 0x19ba569c1f3111e 0x73417584c90d32) (w 0x85413a812f038e 0x2b4c15a82ed0b76 0x93416c837b1156 0x18c10a832b11fe)))) (q (q (q (w 0x1bec34d8095146e 0x71e2dc867f137e 0x150420189990f89 0x266634b86cc8f8b) (w 0xe3a05ac2b50169 0x201441049bf858e 0x2c2432c87490d46 0x1d262f3834f148e)) (q (w 0x28d437f81dd112d 0x143433f832b0592 0x29c0d44ad391f6 0x12cc0c7837b10e6) (w 0x134c20a815d0252 0x28d436686650d2a 0x934135827706de 0x19fc34d82151332))) (q (q (w 0xb643b08a2901ca 0xd3c1768b2515a6 0xb2445344b38a1a 0x26661a786ff06f6) (w 0x7440ee897510e5 0x9dc175836f1332 0x934337826b04ea 0xb643b08a2901ca)) (q (w 0xbb434d8215061a 0x1b04286834f0daa 0x227423a88a686df 0x1d862b6857103ba) (w 0x195c25f8b2515a1 0x207441187b10d4a 0x1d843ea87cf0fae 0x14d42af84c906de)))))) (q (q (q (q (q (w 0x18c1ce850d0966 0xf1c1e5834f0daa 0x16f42dd85b9038e 0x71e37d8095146e) (w 0x1bfa1b7c32d0cfd 0x225443c81dd06aa 0x20f40338a35163a 0xb245948aa1056a)) (q (w 0x19fc1958601049a 0x85411986d511ce 0x14341b788dd0aca 0x16ee0a389ee8967) (w 0x12cc1b7867f11d6 0xf1c1e580630772 0x25451b85bd0b72 0x93204ac1c70df6))) (q (q (w 0x271c31a41c7842a 0x25433c424d8d7e 0xca433d40958b72 0x16f62a685888967) (w 0x1b844a882330e91 0x25449b86dd12a6 0x2a7c1f146fb951e 0x1f41d484df04be)) (q (w 0x8cc1dc8ac10dff 0x2544164836f10e2 0x2a3c04a89370dc2 0x1bee37d88eb0b72) (w 0x237a3b0c5b906dd 0x24d411987610e92 0x25436a89330d9e 0x1d8654786fb0dae)))) (q (q (q (w 0xe3a3eac74d04b5 0x1bfc48f497595f6 0xb2443283b9078e 0x8cc36a89330ec2) (w 0x25454786fb0dae 0xd540ef838e8df7 0x266626f891e8ec3 0xc7a4e3c5191451)) (q (w 0x28d61958a29825a 0xbd451bc65d0b3d 0x97c3a38156951f 0x1f412f4ac180fa) (w 0x2bee079887a95a7 0x1afa594c0af0195 0x14642604b2b8c0a 0x5cc0ba89ce965f))) (q (q (w 0x2cce409882c9663 0x1f7a59ac62304f9 0x168c3518a239446 0x2ce62a484d0966f) (w 0x28461708a111631 0x2cee257854309a1 0x4ec59ec4b109a9 0xea44cf84c2967f)) (q (w 0x1f403b88449683 0x2d163eb87ee9687 0x1f9a5a3c5530d91 0x16ac35189bd937a) (w 0x1e5a5a4c5950bce 0x8c41814797968a 0x1fa25a2c26f05c6 0x86c1854b4b903a))))) (q (q (q (q (w 0x2d3e22b8628969b 0x273a5a8cb0507c5 0x19fa308c60f0c22 0x204c4004b538b9a) (w 0x2d5e3f5863516ab 0x16aa5acc66d063d 0x4bc26b4b5796ae 0x2d7602b816c96b7)) (q (w 0x2d225afc135063d 0x2d5a5a4c6850c0a 0x2d862ca86050bce 0xbda5b1c9630c69) (w 0xbde07d83590a32 0x2d96291848f0b21 0x2d9e2628aab0d4d 0x167a3efc8130fbd))) (q (q (w 0x17cc10f86a71446 0x24942e7894496d3 0x279e4f3859c96d7 0x1faa5b6c5e50d65) (w 0x25f444a4b339666 0x1fb24bec8db11ca 0x2d2c3d847ed900a 0x2d2e2a6858e8f63)) (q (w 0x28721adc35b16d1 0x15242c74a1d826a 0x14942c84b698912 0x150c28f858a96df) (w 0x1f9e59687e696e3 0x854157813104a1 0x2922596c31d063e 0x179c3514a498116)))) (q (q (q (w 0x2dd61dc85c696e7 0x2cda5bbc2330c06 0x1eda59bc3a90bce 0x288c35347b7964e) (w 0x1d8c17b4b278b46 0x278c26242f78f6a 0x13542dc832096f3 0x1f8640287e096f7)) (q (w 0x20160b6803102d1 0xc2a5bec5c90d01 0x2d543c94b7f8212 0x11e41f386390f27) (w 0x91c18e4b5580f6 0xcfe0be833e9703 0x16545c1c3a30b41 0xc4019830a970b))) (q (q (w 0x2e1e35989488063 0x18e25c4c0590b85 0x1a825c5c6a11316 0x1b1a5c6c4bf1556) (w 0x11e41f34b8f8cc6 0x2e4e21785909723 0x2e2a37ac6f50011 0x152c26b4b958d0a)) (q (w 0x2e6603d83e6972f 0x7325cdc24b0641 0x9d41b84b9d815e 0x1b1c15b831c973f) (w 0x16542d54ba18d1e 0xa6614c83069747 0xc8a5d2c54b09a5 0x181431a4ba78466))))))) (q (q (q (q (q (q (w 0x2d361a08b4c9753 0x206e40d89cb0c69 0x272e16482c71099 0x1e0a5d5c5e7152d) (w 0x11e431c47838f0a 0x2ebe34286a4975b 0x2e861708ba106c1 0x19f25d8c6d70cf9)) (q (w 0x204c3f54bb38dc2 0x28761868a1c8fd7 0x5a259bc685166d 0xd5443d4bb5825a) (w 0x187c4b94bb791fa 0x22125dcc6cb0d92 0x28a25ddc93f06aa 0x25cc3644a2985c2))) (q (q (w 0x222c597894e977b 0xe414d8230977f 0x2d602d80b48073 0x93a01cc2130071) (w 0x177c315424f842a 0x189e2ef86268537 0x165a1e8c39d07a1 0xe6c1db45978742)) (q (w 0x94610a8250876f 0x17fa314c5df0c51 0x84c11845ff8bba 0x8be109822e8463) (w 0xbaa17fc21305fd 0xc9c51442eb8676 0x28a62ef8b4e8c57 0x90a2fac5d50be9)))) (q (q (q (w 0x84c1164243841a 0xefe1ca83be845b 0x18521e0c3950781 0x175c30b46158bae) (w 0x26e609f89b88c2f 0x1912508c3291421 0x9e45a2464584e2 0x29fe26d8a7e968b)) (q (w 0x18425a7c2cb16a9 0x218454546118bae 0x270e16c89c29517 0x22379c6f30011) (w 0x1d3c13440098de2 0x1d3e3a882688de3 0xa42134c75504d1 0x1e6c20142918eb6))) (q (q (w 0x1d563ce84028ea3 0x100a3adc7a10805 0x1efc27644038f46 0x13b63e084ec8f37) (w 0x19823cec80d0cc1 0x20a43cd4661901e 0x13b640e84ec8f37 0x1c523cec8130f39)) (q (w 0x1f5c39347158fae 0x1cde3c287368e4f 0xa4238bc7850e2d 0x205437842918f0a) (w 0x1d4640a87508de3 0x1d523a7c8170e9d 0x204438d4755902e 0x1cfe408873e8e37))))) (q (q (q (q (w 0x223c2c8110f11 0x1fe413440098ff2 0x1c363e4870c84d3 0x1cea397c7c90e5d) (w 0x1f243c5473b8f92 0x1e2e3e487aa8f13 0x1f1a3d0c7c90f79 0x1f2437947a38f92)) (q (w 0x1d6e3e4875a8de7 0x1c3a383c7770e0d 0x244400e470f8eee 0x102e205801c8eef) (w 0x721cfc39f0039 0x22d400e439b8736 0x1ef6487801c8f57 0x721c8c3910039))) (q (q (w 0xe8400e439d873a 0x101e203801c8743 0x72208c4110039 0x246400e47bf9206) (w 0x1f1e48e801c8f83 0x723e4c9150039 0x242c00e47d791de 0x2036430801c8ff3)) (q (w 0x72407c9070039 0x210c00e481191b6 0x7643f801c9027 0x105200dc01b0829) (w 0x4420a48159172 0x5e00b84148023 0x1dda20ac8c91029 0x8642cb47779192)))) (q (q (q (w 0xbae10b82ea8b2f 0x1ef2104c2090f55 0x22dc1c847ab918e 0xe8610c83a08723) (w 0x1f023dec8bd0f7d 0x23543e347bf91a2 0x1f1e46687c88f83 0x1fe23e4c8b30fad)) (q (w 0x216440647d7918a 0x2036460880e8ff3 0x204a407c8af1021 0x21dc00e48119076) (w 0xb9e1738322803b 0x2d22409c67116c1 0x216454548158ce2 0x207632989c2902f))) (q (q (w 0x168a414c223151d 0x275c178483b8446 0xd3c44648438446 0xb6c5344861869a) (w 0xbcc110887f85ba 0xcc11848b585f2 0x210a45cc3070532 0x167a421c9dd12c2)) (q (w 0x19543bd88c992c2 0x88c2f38aa5071e 0xe3c37c877a91b7 0x23be07d834d0a32) (w 0x1c043ef8a3705e1 0x179c3518825103e 0x153c00b49038446 0xa7c35a49078a8a)))))) (q (q (q (q (q (w 0x179c5d6490b8bfe 0x108c4e7490f859a 0x167c2d085d5050a 0x245634786c89223) (w 0x2466473860511c1 0x23fa48ec3a91255 0x275e1c189c386f6 0x28de1a7835510f1)) (q (w 0x161a485c90b0d61 0x2a3e2a78a8b8912 0x2a9644e837b11e1 0x2d260988127101d) (w 0x2d563b187e10b3d 0x88c48182f10caa 0x27c41784b618bce 0xb241a788da975b))) (q (q (w 0x2d825e0c1ed11b7 0x2a4a481c9030cb2 0x2d860f68a9389c2 0xc0a5e1c341071d) (w 0x2d14171803d807a 0x2f1e28686a8978b 0x179c1c7877b12da 0xe40d94bc98592)) (q (w 0x206c3504bcb8616 0x1b2436586830c06 0x167c32a86a09037 0x299a5e6c96112da) (w 0x1d625e7c4ad0956 0x1bac2018635055a 0x2f3a5e8c7b50d0e 0x13042bb8bd388ce)))) (q (q (q (w 0x834480850f01e6 0x1f40388049159a 0xb240f6826104b6 0x131a5eac5e90baa) (w 0x2d844408bd781e6 0x1e044d3877b1342 0x55c2878acc96c3 0x1ac4333830701ca)) (q (w 0x86c2cd8b610a02 0x26840f685e517aa 0x1df453687230ef6 0x2f3a5b0c781134e) (w 0x55c2608021008e 0x3cc287819712ea 0x175c44089011176 0x18d423a846708e2))) (q (q (w 0x26843988b610c72 0x1bac3be87230ef6 0x7b4164838f0efe 0xf9a398c34106d2) (w 0x24a403e8b6188ea 0x179c5e34bd58dce 0x25b452d873117aa 0xb241c7877b0efa)) (q (w 0x27ca398c1ed0682 0x131a5e3c50f01e6 0x2f660ab8bd58336 0xf9a5edc50f01e6) (w 0x46c5344adb95b6 0x45c37788f106f2 0x22ec480872902a2 0xebc5e94bdd9246))))) (q (q (q (q (w 0x1f6426384c10aee 0x1c40358bdd0f72 0x248c45d890103da 0x17a4238880297a7) (w 0xaa419889ce97bf 0x97c1c784ab043e 0x1bf43be84c104c2 0x1c8439287231342)) (q (w 0x86c2d04be182ae 0x12fc072865b0616 0x2f8e4d08961098e 0x2f3a5f2c1ed1791) (w 0x2f443884be780d6 0x1c40358bcf0982 0x2bac5768ae917c2 0x29a2574c5e70592))) (q (q (w 0xc12575c239047e 0x332576c2e3178a 0x46c5564bc580ce 0x181411e85aa97a3) (w 0x11c42014be98b2a 0x199c35b4beb88ce 0x28405183090bfe 0x13525f6c1b30072)) (q (w 0x8f45d14bef8cca 0x2fce29c857097e3 0xcfa5fac4cb0cdd 0xc4412f433f85c6) (w 0x1af42ba4bf782aa 0xb241c74bf98c6e 0x17542eb863497f7 0x834105825a97fb)))) (q (q (q (w 0x155c2578a7a97ff 0x4e40714a7b8d22 0x4140bd82e50962 0x1d343948bf681c7) (w 0x1f644048bf897ef 0x48c004871c97f3 0x3dc075804d0247 0x1ca40ab815504be)) (q (w 0x2f9a38ec74d17fe 0x55c5f3c4c100e2 0x300626e850f01e6 0x3dc07581210de9) (w 0x542601c15702aa 0x1bd2602c11b01d6 0x3014601807100d6 0x142c29d8402980f))) (q (q (w 0x30265f585770aea 0x15c2605c503097d 0x2452606c5030a6e 0x140c5f94c0f8abe) (w 0x3ac08c815097e7 0x39410d83089823 0x130c2d082e11827 0xe5c1c9839911da)) (q (w 0x305e2f58634982b 0x2f82604cc0d1811 0x137428780f317ce 0x9a43b84be783da) (w 0x142c5ef435d86ba 0x55c60982608ee3 0x134260cca6d0e46 0x39c0a84c1b8abe))))))))) (q (q (q (q (q (q (q (q (w 0x1bb43a940e78236 0xd441b9837917ee 0x1d345ff8783071e 0x16ba376c72901ce) (w 0x307e2ca8c1d847a 0x1ad25f4c67317d1 0xf0c4b44c218872 0x30963c983e69847)) (q (w 0x1814613c6710b51 0x119c2bb4c298b2a 0x1dc42878c011857 0x1f41d483e69803) (w 0x4400b87c0985b 0x2240664c2f929a 0x18142d44c31813a 0x15da61ac5951867))) (q (q (w 0x4740aa4c3788e2 0x8442cf4c3980d6 0x4845e84c3b8416 0x22041e3888497a3) (w 0x26de09f89b6987b 0x23f4548850d0e55 0x30fe2f3859c8e57 0x31061c98399122e)) (q (w 0x251a621c50d0aed 0x31162ea85db0d46 0x2faa623c68516e5 0x15dc34383330eb2) (w 0x2f32199c6a90d42 0x233c624c5e70a1a 0x3ac5564c4b8416 0x18dc2268574989b)))) (q (q (q (w 0x313e5fe8beb0806 0xccc628c5db0d41 0x27b609f89ec8667 0x1a92629c55d09ad) (w 0xe4c25f4c558d12 0x13412e4c57872e 0x1d34394806b02aa 0x1d443f985f498b3)) (q (w 0xb42d14c5b8baa 0x1d463a887a498bb 0xf1c2684c5f88fe 0x318e14285f498c3) (w 0x2b2a632c6d114c5 0x167a633c3950726 0x1b4448a4c698bb2 0x31b6112825c98d7))) (q (q (w 0x972628c5d518a1 0x1aa2637c20d0416 0xebc5444c718506 0xd1c62a4c738be2) (w 0x106453a86a098ab 0x13c2d74c758be2 0x1c407b8156809f 0x131c1d78bce98ef)) (q (w 0x16a263ccc570982 0x13a63dc449089a 0x157c364404f809a 0x254c2af88a898fb) (w 0x32062ca859c98ff 0x11fa62ec22518b9 0x1f22641c40107fe 0x321600880170036))))) (q (q (q (q (w 0x1ad2643cc4d15dd 0x1afa644c3090cce 0x1672645c5db0bae 0x157c44b4427884e) (w 0x1a3c2f286b0991b 0x324603e83e4991f 0x14ec2ba84470d7d 0x31a62ea8c689927)) (q (w 0x23fa64aca750d45 0x1041cd4c8d991a 0x316460981568083 0x2a52609c72900d6) (w 0xac12e4a9580d6 0x3ac06a84c08057 0x31661428c7081ab 0x31c6112807104c1))) (q (q (w 0x1c9464bc6fd04bd 0x55c3a382609933 0x327632a8c929937 0xc92020c2130081) (w 0x14d426b4c9f8282 0x3ac55687a89943 0x1ac03b8c7908fe 0x107454447a998ae)) (q (w 0xee46504ca38832 0x329610f835c9943 0x329e2ea85d90b39 0x298a654c11f0625) (w 0xb5c1824cab8c3a 0x2c424680c8995b 0x186c1e5845e995f 0x186e2ae80b1091a)))) (q (q (q (w 0xe72658c6d10009 0x10744ae4cb38036 0x30445334cb58832 0x299e63b8bf31872) (w 0x31dc61c8c1114d1 0xb0415e872906ea 0x32d422289ce996f 0x15dc2b88bf318aa)) (q (w 0x32dc3dc87d9104a 0x32d628682c1057a 0x30441bf835314d1 0xe3c1ba8c771872) (w 0x15c43ec87830e52 0x10744e74cb78a1a 0xd4c64986a10aee 0x107660686850a1a))) (q (q (w 0x45c2b8895702a9 0x32e626884d50a6a 0x32ee15e82c10ead 0x29762ba8a5d07cd) (w 0x32f64e783750f89 0xcd42a087a31975 0x209439b8195036e 0xffc2f8841f0d52)) (q (w 0x32f20cac355088a 0x1df41c7835306fe 0x6de3e28a670e46 0x1e9c40f8c550e9d) (w 0x1dc3d4847f135e 0x1dd41c4433580e2 0x107e091815487ff 0x2ebc1a98381139d)))))) (q (q (q (q (q (w 0x317c03b871d104a 0xd045d747a386ee 0x1dec3be896d1832 0x5e407781928f4f) (w 0x32ec343872f0de6 0x2a540738c550d4a 0x1ca439b896d06f6 0x39e1aa87d90f9e)) (q (w 0xc443a98c6d1559 0x2a540aa83730236 0x1a9441287290e9a 0x1f1411a8ca881df) (w 0x193c34385f3197a 0x31d435286a90cb2 0x1dec4b5896112da 0x1ea6222838f0ef2))) (q (q (w 0x301c1bd87cb0a81 0x11140db8c730e42 0xea456d45418aee 0x50c26a47cb80fa) (w 0x297c2bb4a678792 0x55c63b8c8694bf 0x273a636c7291826 0x12ac25f4c8786ee)) (q (w 0xa2c000809a9953 0xe3c05e80bb0702 0x55a000c77d0e26 0x12b4091428b957e) (w 0x1ca426081510706 0x15c43e789a10fb2 0x2afe39481548e27 0x97a65ec67517e1)))) (q (q (q (w 0x2c1c1f34cbf8fce 0xed412e4cc18e4a 0x330e2ca823d0b42 0x1eda662ca230b39) (w 0xc2425f85e50436 0x199433684a90d66 0x2fc422585ae8f6f 0x112e11e86750b2a)) (q (w 0xefa663c4a9097d 0x301c22585af0f1a 0x1f643e687291406 0x16ba664c23d0b2a) (w 0x317c1df8ca30fd2 0x1eb4641878d0b2a 0x1c844d08c789907 0x320c37a8c0701d6))) (q (q (w 0x320e1dc84d6980f 0xadc13e4ca3822e 0x198c34985c30b7e 0x332e35c86b50bf2) (w 0x1f6466487291529 0x172c1e383fa999b 0x334665a8cb6999f 0x5043774cd38a7e)) (q (w 0x1ee41ba8bdc99ab 0x8c4072827f18f2 0x22ec56a8a11060a 0x2f7619482e11246) (w 0x2f9a66bc3651771 0x1dec56689a118e6 0x2f741a0838f19ae 0x32dc495853d0daa))))) (q (q (q (q (w 0x1c42868cb519a6 0x22f449188bb00d6 0x24aa566c07d1202 0x24a46358cb78706) (w 0x335403e8b1b159a 0x336636d867c959b 0x2c6c66dccd11252 0x14d448089231176)) (q (w 0x335403e8329159a 0x33760fa80c4959b 0x16fa66fc07d1549 0x1b1433186950c8a) (w 0x17245dc861905a2 0x19d460346458daa 0x11142b84c07847a 0x19d46648577180e))) (q (q (w 0xdf449586451242 0x1ac038862d0a1a 0x248c45d8b4300ee 0x191603e8901117a) (w 0x24a436d8915147d 0x191603e88f10c8a 0x191466f855f147d 0x137403e8acd11e2)) (q (w 0x187c0a182508c8b 0xb84365895b063a 0xca436a84b30b92 0x336a566c89d196e) (w 0x335444e8acd0a6a 0x248c48088f10652 0x85418e4acd9176 0x29c40728bd8996f)))) (q (q (q (w 0x974616821b0ace 0x55439286fd160e 0x256c18e81170466 0x33261d4832905c2) (w 0x336e454853f12a5 0x27441b4823115a9 0x143464387dc99bf 0x15c415e82c10a06)) (q (w 0x329c637825f18ce 0x258437e8b070fa2 0x55439087250e46 0x256c18e81170466) (w 0x11b4231832905c2 0x8c2670c3a914ba 0x338e1948ad51422 0x19f2670c62d19c1))) (q (q (w 0x33246708ce58652 0x33a63a3825c99cf 0x9f41b085f90d65 0x1344030814499d7) (w 0x334c47f4ced89a6 0x22c436d86d511fa 0x1d6a677c8f711da 0x2b6c29c853d08da)) (q (w 0x9fc2868cd10eae 0xdfc48a8bb911fa 0x22cc45889d706ea 0x6da678c8f711da) (w 0x31dc5564cf3934e 0x33c261ccc391822 0x339c44b8ad119de 0x2c9a677c645159a))))))) (q (q (q (q (q (q (w 0x2c9e10f83530be6 0x273c2558a771819 0x2b6c231846d164e 0x143434283770702) (w 0x1b6c36a88fd11fe 0x29de47b88ed1162 0x33406480530f91 0xe4115829303ea)) (q (w 0x118423b8309107e 0x14345ec8adb01ca 0x1b2447e83650cce 0x38c45989151772) (w 0x1f32029cbdb10f6 0x12ac60681770f36 0x1d5c4e7872f0a6e 0x2c9c075846308da))) (q (q (w 0x14343428bd915b6 0x142c636422b97b6 0xa4e6168adb0f32 0x1ee43f2899f097d) (w 0x273c160821f0e3a 0x27d23cdc56708da 0x1e6c56d82930a02 0x1e6e1b4853b0a6e)) (q (w 0x1f942f2821f0b45 0x140c63686b9139e 0x304c20f49f58a02 0x3ac07b87d90e52) (w 0x107e4fa8bd90ae2 0x17942b88a890f9d 0x199c4ec86b30a02 0x2974231846d083e)))) (q (q (q (w 0x8ac47e83690f36 0x14c47f83770702 0x23dc47688b114ee 0x14e5ed887b036a) (w 0xa4e52e853b0525 0x118c20f8267190d 0x9f415282930ace 0x1ae433386930bf2)) (q (w 0x1404281850b13b2 0xaec37f429386d2 0x23d406483bd047e 0x14a4008861b0162) (w 0x1143e4809d0366 0x107e0fa8a7b11f2 0x339c6778ad100a5 0x19f2029c645159a))) (q (q (w 0x2b34194853519c2 0x27d60a284d48f37 0x156c65885291909 0x275c1b488f90aaa) (w 0x22c429a8cd111fa 0x2f6c43d88f711da 0xddc1c0822a98db 0x107c0918abe8457)) (q (w 0x39407580f70fb2 0xa4c1b48bd90ae2 0x20fc53b822b11fa 0x38c52e846108ee) (w 0x21ec6368897191a 0x23b447b8ad117b6 0x1e6c45888f91166 0x191456680530a6a))))) (q (q (q (q (w 0x1b1433185c080a7 0x8ae2e486d50c32 0x25436286630b7d 0x1b542e4822b0c32) (w 0x14ec29b875a8457 0x14ec29b8aee8527 0x1fc41c58bf6883f 0x9fc2868ba301de)) (q (w 0x2ee449486030d06 0xde448a86cb0d92 0x240445e89231176 0x8ac490823d0cea) (w 0x14045ec479b8daa 0x1e6e3cd8a3e94ef 0x1d5c2018687164d 0x3ac07b86f30dea))) (q (q (w 0x2b6c5ec846308da 0x55251fc3a90a1a 0x1d4c3948abf97a2 0x2e8c112821f0fe2) (w 0x24fc30186751986 0x2b3611589150d96 0x332c23b85010f95 0x172430d83cb10a2)) (q (w 0xbf230dc94d11aa 0x2ab40aa80eb095a 0x89410f875317a2 0x30bc30d89411986) (w 0xda40718a7b13c2 0x2b344a9888f1156 0x2f6c3168a3f0fba 0xdec1b9837d0752)))) (q (q (q (w 0x12ac60542fd86f2 0x118c236875b0c37 0x2c1c12f8c2d1976 0x1c8439289a10dfa) (w 0x2a5417e47cb8752 0x311217ec3730f96 0x24545fb88210716 0x252c3f287e10daa)) (q (w 0x230a566c37d194e 0x82c4698cc30456 0x242430185ac964f 0x1b5411586cb1406) (w 0xe64633891b0f1e 0x2b3459382fd072a 0x3ba17ec3a906fa 0x143451f83470d12))) (q (q (w 0x1b6c56340ef86f2 0x86c280850d122e 0x55c12e8c5701ca 0x1e44394874d1342) (w 0x2f6c633887d0f32 0xed42d04b278752 0x302e105821118de 0x1d3c65d821f04c1)) (q (w 0x118c1e087870f12 0x1bf45838c2d07c6 0xdcc18881550e4a 0x8d411e83a91816) (w 0x99c07743118476 0x3be1d48c0b147e 0x28fe4a6801b185d 0xea4566831105f9)))))) (q (q (q (q (q (w 0xbf602986450f36 0x1e6e552855f1255 0x2b36495855f1139 0x1b54636c5c90cf1) (w 0x32164b08ca698df 0x1bfc5658cbb0f22 0x300c379878d0782 0x302c54a8c0518ee)) (q (w 0x32143e546ff8752 0xea460586ff0e42 0x157c45146ff86e6 0x2afc3a94c039296) (w 0xdcc1d48c0b0f96 0x330c112821f1806 0x29741bc84630dfe 0x14d456683a9164e))) (q (q (w 0x26a42b846ff86f6 0x246c2af88989353 0x2b346018310957f 0x1bfe1be86ff06f6) (w 0x2c9e36d836913c1 0x191402986ff05f9 0x8f465f85ae80a7 0x53a17ec5950cea)) (q (w 0x137402946458e4e 0x1bfe0a0831e80a7 0xd043988bc9143d 0x287e36789b48e63) (w 0x1434668853d17b9 0x338c14e8a1f1252 0x1bfc58d873115aa 0x248c45d806b00e2)))) (q (q (q (w 0x1f419482e11202 0x33541c18b1a8e63 0x249c47887311256 0x1d1c0aa473180fa) (w 0x45c58dc25f0e8f 0xb8418e895b0466 0x249c47882c90652 0x23ec66a88a697bb)) (q (w 0xe3c1a08c149807 0x1e0c38e89a112c2 0x11d461687990f22 0x256a601cc030592) (w 0xa7456a4c058282 0x253c5d089b519be 0x254446689450fba 0x332466849b58652))) (q (q (w 0xea45ed888b136a 0x244c4a188cb11f6 0x1ca40dc8154936b 0xea46168a5d0f32) (w 0x300c1c189b508ea 0x1cc6029873117ba 0x2f4a4dac6cf1229 0x2f941a98753189a)) (q (w 0xde44da89290a1a 0x22ec035807106e6 0x24ac03e89011246 0x249c1be879b00fa) (w 0xcca56ac30d00fa 0x179c2868be506a6 0x26d43ec88251252 0xb2448088bb17ee))))) (q (q (q (q (w 0x249c1be892b06f2 0xc343cd4bd395aa 0x3ba3cdcbd306fa 0x26d43e5894f152a) (w 0x250c48983730622 0xdf41bc89511196 0x30b45fb879881df 0x2b5407784750592)) (q (w 0x3be02987310f36 0x157c188c37b114d 0x14c398837d12a2 0x2fdc3ec47cb81de) (w 0x11d45e9c2c90aea 0x1e6c07785350f96 0x1374029873115aa 0x3be286857080a7))) (q (q (w 0x15c2398c6751999 0x84c181479b8a26 0x199c18347cb842e 0x45c1dc84d895ab) (w 0x2f76087830697b7 0x1352601c50d11f9 0x179c5444c0b879e 0x7b40294c158a1a)) (q (w 0x31364b0859c80a7 0x32161e183c91965 0x1b54643c37d1155 0x32ce33a8c1c994f) (w 0x22843f48cbf8b2a 0xe8c1dc83c71512 0x1d9a664c3fd07f6 0x273c17286871832)))) (q (q (q (w 0x20c04483791136 0x11842338cc900ce 0x137428687711006 0x2f941a0834706a6) (w 0x226436788a90bce 0x321c16488911146 0x2f923b3cca7114e 0x1d9c44b4ca786aa)) (q (w 0x1d9e33b8329106e 0x332636a83291385 0x23dc45884dd19a5 0x33241c388fd11da) (w 0x14c3b383290db6 0x6c00b87c69993 0x1ca461c4ccb928a 0x14f40db8aef0fb2))) (q (q (w 0xb245ef8cd10a72 0x23dc45884dd0a1a 0x6de47e88fb11da 0x6da5efcbf3189d) (w 0x333635d86cf06f6 0x1d9c1948cc913ae 0x329c47d476780a6 0x1e7c2b94cc991fa)) (q (w 0xecc1fe4cd38c72 0x14ac66fc49319ab 0x2740d481b302fe 0x38c3e48089021a) (w 0x2f2443d834103ea 0x23f447d883f1992 0x2a546034ce18aca 0x15dc3f884450e52)))))))) (q (q (q (q (q (q (q (w 0x19d411e85af0ae2 0xf1c49e85950e62 0x250c48983d30772 0x42603c4dd1196) (w 0xfec21584af090e 0x7c0448c0709a2 0x1ecc28680e30f8e 0x1b544a2888b109a)) (q (w 0x339e02989b90abe 0x1fa4301896d15c9 0x19d411e85af16ae 0x312572c5e70b2a) (w 0x6a440181c108c2 0x224086809d09ba 0x22143eb884903ea 0xd0428685e715ca))) (q (q (w 0x2b920e0c2c91792 0xde46524ae58a1a 0x1d341c7825b06e6 0x8f42d787f10f06) (w 0x233c49f85950cea 0xee41e381c1128e 0xbb426984d10272 0x329616489b90abe)) (q (w 0xf1c2e18623038d 0x143426e833299df 0xe3c5ff8c4106a6 0x1d344b0896d134e) (w 0x20243ff88070f06 0xde436686030c6a 0x1a82678c5e70592 0xd741c74cf58d0e)))) (q (q (q (w 0x2d5c3f885eb0f06 0x165433a823d17e2 0x1b343018cef127e 0x251c164837306f2) (w 0x19a4678835d919e 0x157c1768ca50cca 0x2bc41c74cef9372 0x33de1a985ef19e3)) (q (w 0x1b3c33b832919dd 0xca433b8ce119ce 0x1d9c36a89b90d9e 0x66c5974ce780a6) (w 0x317c19a84ab02ae 0x15c42bb8445032a 0x137415e82c101ce 0x2efa073c0f30a1a))) (q (q (w 0x1dec26989a10952 0x39c4ba838f022e 0x1ecc26e80f306aa 0x1aec48989431196) (w 0x6560c886cf0daa 0x33c215ec997071d 0xcd62f3851306aa 0x1ee43ec8c2b17cd)) (q (w 0x137428787710dda 0xcd44a388cf122e 0x339c0ca86ed8592 0x157c4dc86cf19c2) (w 0xca402983d30daa 0x13420cac7670cee 0xc225dfc3c30aba 0x10413e835f05c6))))) (q (q (q (q (w 0x30c41fe82d1059e 0x23e43e48089021a 0xfea020c49f1166 0x127c02083c90106) (w 0xf0c24383fa8083 0x4345f685290022 0xfe2171c3690112 0x20c5f3c42b076e)) (q (w 0x29ec17187c90792 0x7d407180410dc6 0x1ac63c404191f2 0x1ca44d78c7702ae) (w 0x29ac412881f0a76 0x23f45db8685175e 0x143c26e88b111ee 0x2f1a5f6c87b01e6))) (q (q (w 0xfec1fc84610746 0x269c6004bc789ba 0x1fa43f787291342 0x15da600c4dd0fe2) (w 0x1c742338c2b8fb2 0x1374164877117c2 0xf1c61488f497c3 0x2f840338bc70772)) (q (w 0x1b6c47d82c91802 0x21ec28780f317da 0x23dc41f88b10082 0x14c2b288ff11da) (w 0x1d9c0da86770652 0xdf43e04041832a 0x2fb626a813917c3 0x317e24f808907f5)))) (q (q (q (w 0x170c2df82b7038d 0x339e1be885099c3 0x6a262fcbe118be 0x30c40bf82cf06be) (w 0x223c4a68c2f03ea 0xec1be849f001e 0x2241fe83b3007e 0x28fa01dcce7093e)) (q (w 0xec5f04cef86fa 0x223a01dcc5f0786 0xec67cc0e306fa 0xb8a01dc5650dc6) (w 0x21444a681f514f6 0x22466f42e3911e 0x2f841be82e299bf 0x19dc01d86db19f2))) (q (q (w 0x30bc041842a8077 0xfea171c01310a2 0xb8a67cc083093e 0x135c257855d06fa) (w 0xb8e1e4813f13da 0x345f6c4b117d9 0x6a62fc2e318be 0xff424f84911096)) (q (w 0x55c26380670746 0x1f643e787291342 0x134c29a85570ae2 0x33ee26e84b10272) (w 0x134c677c4af19dd 0x5442b881170a6a 0x1ee44d087290f9e 0x337c1fe83a3098e)))))) (q (q (q (q (q (w 0x339c26e849f0112 0x143c0798cfb17c2 0x317e1718c5f0786 0x131a5f6cbed17c1) (w 0x2245e34cfb9346 0x30042d74bc797da 0xb242ca8675047a 0x246c4a588d31282)) (q (w 0xf1c1be8bed92a2 0x317c6738bc70772 0x65402082e30076 0xee33b80530ece) (w 0x1aec36a86cf036d 0xca444b89d70083 0xfec21584a6832b 0xb8c22883fa85c7))) (q (q (w 0x165e2f0859685c7 0xfd23b3c08f17cd 0x12145e3c3fb006a 0x135426b84af0ac6) (w 0x30063b3800d028a 0xbf462fc37b1141 0xee41e38077058e 0x33fe1db83f499fb)) (q (w 0x12bc2b18405090a 0x2f9c02a84d509ae 0x1b5467e8c010016 0x300605c8565028e) (w 0x137467ec50d1005 0xb1c680c47b0bce 0x1b3c66688a71152 0x340c4eb8c869a07)))) (q (q (q (w 0xca402981951802 0x10720cac03b0cee 0x2094418838f0702 0x19c438e87a70fb2) (w 0x1076286837709ba 0x170c005805717cd 0x19a420e88f519c2 0x23b40298cb90cda)) (q (w 0x143426e88b111ee 0x324c23987a2883b 0x1f644188c0d0aee 0xf1c47a86710e3a) (w 0x23fc2868685083a 0x18b436d86d511fa 0x23b403b805307a6 0x137416388b111ee))) (q (q (w 0x43338c18883b 0x1f141b4870f0d6e 0x179443d88fd189e 0x143c2868503089a) (w 0x15dc31b86390a02 0x1dc43ec88090aea 0x107447d847b0e3a 0x23b447b82c709ba)) (q (w 0x6d401d80770cee 0x32e2000c329032a 0xdf44a9850d09ba 0x1214248807719de) (w 0x2e40a38767178e 0x14343988570883b 0x234c4a9894108e7 0xdf4387c4dd1236))))) (q (q (q (q (w 0x19a402b85350b86 0x4fc4f68be709ae 0x10761e9841d0016 0xdf43d1c2fd1281) (w 0xf1c03b82c70f4f 0x1b6c36a841d0772 0x14341ae87b2883b 0x1c8c3e885770a1e)) (q (w 0x199436784dd02aa 0x2f1c23084d10cd2 0x45c0a380b90ece 0x24fa1aec07709ae) (w 0x1dc17e893d1a02 0x30664aa825e9803 0xd741dc83c71801 0xb1c2af89b90d9e))) (q (q (w 0x1c9411e8c9686bb 0x45c67081551282 0x14d426884d70cd2 0x13741be895117a6) (w 0x51c3b38bc708c2 0x1dc23d8bd28ecf 0x313e1be895097a7 0x135c29a84dd17a6)) (q (w 0x1dc05c8767027e 0xf1c3d340b9858e 0xb1c1ae80b90772 0x1dc0ca8001083a) (w 0xbb419486770076 0x1b04337400180a6 0x2cfc26883a10077 0x10602088968173)))) (q (q (q (w 0x13420cac37b1151 0x137465a403b8076 0x250c46588a70f66 0x33ca1aec2c91226) (w 0xe3c3bd878118e6 0x50c3e38a110682 0x14d429c853d09ae 0x1ecc26e850d19a2)) (q (w 0x244c4a188cb114e 0x10761ae8b3f0d76 0x1efc3e583411791 0x1bd45ef4539873e) (w 0x5545e4806b1152 0x1c8c37589a71882 0x1e0407589611896 0x25d43bd877d0efe))) (q (q (w 0x7c5088341071e 0x50c26e87710a72 0x173c1ae841d022e 0xec59f86ff0d9e) (w 0x19fc2e6859705c2 0xee00080530dde 0x1df45388a6d14ad 0xd041b8838f021a)) (q (w 0x9441ce826b1422 0xc7409d8233042a 0x19bc360869709a6 0x2d6220ec6cf05c2) (w 0xd7420e4697899a 0x1a5c17086ff0b2e 0x17342e7803b0792 0xee02980010cfe))))))) (q (q (q (q (q (w 0x1abc2b18a110815 0x299c268866f09f2 0x254220ecb3f05c2 0x1a5e45384f98706) (w 0x1b06447838310e5 0xb2426e897501e6 0x284408b83410d2e 0x1a5e1cf8b5913a2)) (q (w 0x1bfe2b889a30981 0x165c59f86970839 0x173c2b286e30b9a 0x50c1708cb70cfe) (w 0x1abc508441d8dde 0x4ec266839d0cde 0x32dc3778143083a 0x1b8c17085cd0b2e))) (q (q (w 0x301433f85cf0aca 0xee02980010076 0x32b43ce40418082 0x12ac34380e5103e) (w 0x15c43e28ae90666 0x1cc43b886070c12 0x13741a0834716ae 0x14345e485e719ee)) (q (w 0xd7433a823d0b2a 0x224445388a11152 0x10466688991146 0x19fc2e685cf07a6) (w 0x1aec01d80530002 0x14e43e340418d9e 0xf601e830486bb 0x39c44581f51861)))) (q (q (q (w 0x1ea415d82c71396 0x1cc42b8857708c2 0x1ecc49e84dd0a1a 0x244c4a188cb11f6) (w 0x23f2073c6bb07a6 0x8f412d441d9792 0x2f24183893f0436 0x107426e897501ca)) (q (w 0xb241c7877d14da 0xd7401e834101ce 0x135c33684b1022e 0x19fc2e685cf09a2) (w 0x14c4dc855f0d9e 0xcd460081c081cf 0x1f1c3df87c90592 0xb1c60041c18d9e))) (q (q (w 0x1ecc2868539980e 0x1a5e1dc86cf11f6 0x20fc01c80af19b9 0x256423d830b04fa) (w 0x143443d8803021a 0x23f466484dd1522 0x3292357c00f11f2 0x1bb637687679802)) (q (w 0x1aba3cec2c90d9e 0x23f45e4834115da 0x4e40e086cf0f3a 0x17342af89b909a6) (w 0x1a5c164867f0b9e 0x134c09c81c1003e 0x26e42af85cd0b9e 0x39c1f783f30772))))) (q (q (q (w 0x433f803b0082 0x32fc49f41c180a6 0x1de4501841d1792 0x1a5c1a082c9071e) (w 0x12c41ae801f007a 0x39c1dc81c10cda 0x433f85cd0b9e 0x1044dc86cf0076)) (q (w 0x321c44b404180a6 0x313c47d40e793ae 0x19fc2e7803b0082 0x32120e0c0530002) (w 0xe41f583ef087e 0x135435686910d56 0xb9409c866f1572 0x22cc47c89ed0f92))) (q (w 0x14a414e86b686bb 0xc14181810f0462 0xda41188bdc883b 0x5c1b3c41d06ce) (w 0xf2409f84d70aba 0x19b425884af073e 0x22cc47c835d0cca 0x6bb)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9482459719330085208089),(2,1153061709319733436),(4,14794586003383372529668),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(21,1333086381831946245),(24,846777897163235461),(28,1351821),(29,9482450712130830467097),(30,846777897163571333),(32,9482774971304001142809),(39,13208400238163494363143),(41,109963310276633),(74,127006949040225),(82,1531332181107556372),(85,3137889),(90,113260906021007),(92,636378256962210218209528823940),(95,1878051628054626324),(96,109961767018568),(104,10404224882845128286229),(106,12544200349668402716691),(113,99516473909395),(115,17047142558),(119,12987070831177568550944),(145,163424406938748711427205283844),(193,195719646969909),(202,138549069316151),(204,16980517096),(205,2793753),(219,5111761486349851738217713976467481),(224,9482441666998424567833),(227,100067236438150),(242,106389051217826614903808017),(260,80273342496803),(277,1148550411634589793),(278,774709856154362005),(279,12081004709),(280,11544076420),(289,10847144912193109417990),(294,314473646569925404647941193776),(295,126456052433063),(296,126455515504774),(308,14794766160564486242338),(325,11843206029682604670984),(328,130870204740245898366582796),(329,122408425186410819356295234),(331,633901471333153051284107559116),(332,828761849185280148),(333,1144045712428351662),(350,209460992016416),(369,594281344819665938696702656648),(371,8634116659177344827542),(373,100067639189659),(379,15643401961846073491485),(382,463909248217513992),(383,12685090981),(392,131951999451191),(394,1866199585164077838148233710477320),(409,34714588987923846693660544102362322735008611319840),(410,4612194978514816204829),(415,9224218816401206665373),(429,4612235511464171249693),(430,2865990162484858762925977904832453348095459382),(431,8633927506343123763357),(432,9335106447525834768546),(435,5132068661707752779714373746835588),(439,15570739353),(456,80273342496835),(461,887298196832829572),(462,896305396087570564),(463,950348591616016516),(464,124804368744580),(474,2924841),(475,13691822212),(479,1468216364308684806),(480,1468229558850871302),(488,1035941177416278150),(511,14757962744410151436318),(513,15053020595190753755202),(515,923326993851793540),(517,932334193106534532),(520,986377388634980484),(522,119860593524899),(527,119688342092277903713206338),(531,1603335349655412804),(533,1044947826982305928),(549,196819494232119),(569,170158299238541453404173282782619902410777),(601,140753059111093),(630,126035018123768025208995866),(636,139654083772447),(668,23021327190478723093619341814413503746191040651268),(672,2157848017351962616966157755814961713658137490713940852761),(715,1884387),(733,101715094265908),(734,1013430876397371551),(762,13429788193594314162220),(766,12544222867670365216836),(767,131957301805228),(768,100067437764742),(776,2576140873485644109582156943425570),(777,1139534965237235890),(778,13503584177088541343790),(779,13503584176538181550126),(781,1531277205727543364),(787,1080995317645164718),(788,1144046262788145326),(789,100617461948569),(802,15827450544176243048456),(816,15938536383717355175986),(844,1157563659545469103),(864,139648581206044),(882,14351864145614343290884),(883,138551887888453),(884,228702445502496),(885,3481969),(886,1563334042395551049475595813133963521056905650812666249241),(887,12282405014),(888,14352044302795457003554),(889,14942159955973048942596),(890,15089733908562725355524),(891,846777897163399315),(892,15385147558008749203476),(893,127006949040254),(894,3481897),(895,29319919527920164615225364),(896,3547445),(897,15237542059880044871702),(899,3350793),(902,3318029),(903,42208100602881701999327224394561093657),(904,15237560108916392214578),(905,11601750960417628517703971165074721116674295119876),(906,3514641),(907,3547409),(909,3252501),(910,8782501255777356008689260380233736),(913,3449113),(915,3514649),(916,3547417),(917,114857251103366895861768246),(919,3318043),(920,7159945632336157107926279200702489),(922,3514653),(923,3547421),(925,3318049),(927,3252519),(931,10957762314144546209800),(932,68727060471846),(934,3547433),(935,14499618255385133416482),(936,12433582936723997425730),(937,14610298719827390726178),(938,14499618272979467206722),(939,14905446625006743552034),(940,15089914065743839068194),(941,14942340130748496445506),(943,12138353934861957513224),(944,1441220603456757785),(947,12806832475304354197304080901193429164498171091457361913806873),(948,62870636653085369849487502),(951,3547447),(952,4169401058205893001248),(955,129202415255684),(961,3547457),(962,3252551),(964,3318087),(965,3318097),(969,3023177),(970,1950087779065298969),(971,2941257),(973,106390084249006641569333277),(975,3023201),(976,3318105),(977,76775275615294898634620936),(981,80273342496875),(984,2941269),(985,141304357945456),(987,5192923319972479806625901632487492),(990,900800198816596040),(991,1134987379439861884),(992,1143994578694602878),(994,311992929939422357805041467422),(995,1080944183911415920),(996,819735405523927094),(997,103366442524835),(1002,238047488950308),(1003,1035908187637710950),(1006,141295700902000),(1007,3449189),(1008,3481957),(1011,2941225),(1013,3449191),(1014,3481959),(1020,684627416702812184),(1025,279807093454708266964170965024),(1026,828750302635278469),(1029,17114833128),(1030,1008886589873487968),(1031,810728206269186100),(1032,657604719426961424),(1033,4686036006804966998054),(1034,4686036006804967096358),(1035,6752192951796724375576),(1037,633902377326032514168356831280),(1038,945882303675396956763875295262),(1043,12544222867670365020189),(1044,1603450799382765588),(1053,195720318058549),(1057,229252738285621),(1072,138548934582325),(1087,2150098842092411620113824656441348),(1101,711649014467035166),(1114,51177427936563469212387987541343764486),(1116,828761849185075337),(1124,229255422951460),(1133,68727060471840),(1143,562979093700935709),(1153,68727060529205),(1155,9408893443614701092999),(1157,9445872513900076564684),(1159,1657393389932978193),(1160,59152633711422697768003349213020979234),(1162,140754603188446),(1164,8855473082259450224692),(1166,139651399532613),(1194,2892073),(1195,2892057),(1197,101167352160406),(1198,114860497212369227316133956),(1199,4612194975768721825828),(1200,3416421),(1201,3023205),(1202,1387141674136125465),(1203,1387141674270367769),(1204,140201827098822),(1205,3383607),(1206,3416445),(1207,14056855883913974382624),(1208,309521886043776935682948923424),(1209,1148555905367113890),(1210,26598581857001062967459860),(1211,1153061708313116883),(1212,981888633220063378),(1213,544759509646406076895413289100),(1214,8302039248048467902494),(1215,1153061709319864540),(1216,140201826705561),(1217,3383679),(1218,3137917),(1219,123708951306390),(1220,1261023840260243464),(1221,3121521),(1222,37783433377478385121067088),(1223,140204713017564),(1224,8707854093673433104436),(1225,1612353545167495238),(1226,2531613),(1227,3121473),(1228,1008916274136948761),(1229,8264708866751494619208),(1230,3449141),(1231,195718640336932),(1232,3416405),(1233,2892117),(1234,1866130252360779871084523250941964),(1235,3514721),(1236,11843246596168608317472),(1237,2629941),(1238,127007687516310),(1239,3449173),(1240,227805752716839498075793948684),(1241,123709152288918),(1242,17114833118),(1243,122059280867463),(1244,140201222725767),(1245,1148557008301686972),(1246,3121511),(1247,175925887238161),(1248,140753663238328),(1249,139650191573023),(1250,27808540847406207207653396),(1251,562998335490113565),(1252,3023207),(1253,16107307057),(1254,1607847196626649136),(1255,2150158270771006118241827568320546),(1256,9334881264245931221125),(1257,905332937381265540),(1258,15348127969073642995744),(1259,17047142431),(1260,9445872513898734067869),(1261,5866771764703841648776),(1262,3416373),(1263,9445872508950931939516),(1264,9445872508949925167261),(1265,2793781),(1266,26599393603823845285068820),(1267,187473981096004),(1268,3615958200298821156884),(1269,12581116358017210253344),(1270,115462211100807),(1271,101713348821016),(1272,169878573416480),(1273,29319845722925072281501716),(1274,63475911260163224456282246),(1275,3514709),(1276,1134990675491397656),(1277,13289021590),(1278,725165861937872926),(1279,1153060607593250925),(1280,123708346982550),(1281,3383655),(1282,2941285),(1283,950360688727212182),(1284,13171506750016075644966),(1285,9335052421375286984858),(1286,9445872500154973159629),(1287,828762947891413043),(1288,103366375415941),(1289,1531272256381411348),(1290,1153045213624926301),(1291,9445881507353287975065),(1292,9445872513899069612189),(1293,84122774044702),(1294,101167352012953),(1295,140204713017532),(1296,37783433282875301464260644),(1297,3121509),(1298,37783433282875301464145940),(1299,508939746798731284),(1300,1144046262788087982),(1301,7416311777694326096017),(1302,175933740032060),(1303,1135017065582436441),(1304,900818888030887988),(1305,900803494868099096),(1306,100617260621977),(1307,98966516506685),(1308,684629610356703256),(1309,101708449873944),(1310,900819987542515766),(1311,1144034165945630846),(1312,162731278073894),(1313,1387137825643986969),(1314,2531625),(1315,508939746798878758),(1316,7416419867934143488133),(1317,2629929),(1318,37783433305389451108974621),(1319,1387154318989631508),(1320,1657393389933035568),(1321,66497856869815823421767813),(1322,711652310518079512),(1324,86871620182040),(1325,3449161),(1326,240188780625112002195844497416),(1327,240188176162202194881391362056),(1328,1531274456747098185),(1329,1153061709319880926),(1330,684626313096658953),(1331,115462211297415),(1332,2150098843603384418178676142686212),(1333,309521885637935054162676383776),(1334,3449129),(1335,195721325019172),(1336,100617461989524),(1337,169328347734041),(1338,195721325019204),(1339,66796398466927603308724232),(1340,100065759715352),(1341,139102919057565),(1342,1477229061658452038),(1343,4169401060404648001568),(1344,101717040627765),(1345,9335106447525364908189),(1346,1873545828867055686),(1347,195720318181444),(1348,1878060424416133188),(1349,9445818456959444811983),(1350,1855551774141415484),(1351,9445881516150522347727),(1352,1080963974516547638),(1353,106389641527147772021833753),(1354,10330573028283274960903),(1355,1445724208050831420),(1356,4612235516959112167456),(1357,14020088513050473627693),(1358,3514697),(1359,2695465),(1360,34155733468820477919412232),(1361,15975276702193544232968),(1362,109963377885256),(1363,98966515687445),(1364,1130506872711053460),(1365,3121493),(1366,14647012050793696116740),(1367,169328817643540),(1368,563000536862203924),(1369,563000536862203929),(1370,15348087403687419478024),(1371,1531274456746844180),(1372,636377653089650264999133069476),(1373,8191196629828961018006),(1374,1080973870121197640),(1375,122604002762782),(1376,26599061472350278420471828),(1377,10330573015638421454865),(1378,10067107923),(1379,77380587498728999045275796),(1380,10330573038178879610902),(1381,12101460469257547055129),(1382,1004412676522704926),(1383,109963242938420),(1384,109963377156150),(1385,1333105625097617433),(1386,1130504673687797908),(1387,129204898652212),(1388,99136086609457797950652424),(1389,240188176162202194881257144328),(1390,99136086609457797950652484),(1391,10330793722806957973524),(1392,3394597266464088203284),(1393,12581075815173995397145),(1394,5172564132091719957990516988502064),(1395,37783433354950490037305364),(1396,766332336755215054968903056673308041362001962892546744340),(1397,2150190453584585897408795909439492),(1399,14610298737421724516418),(1400,1445724207111176252),(1401,15570755765),(1402,1711436584052219964),(1403,15385147558010628374588),(1404,140203705458783),(1405,819740897712480277),(1406,240188176162202194881391656992),(1407,140754603188462),(1408,2531609),(1409,11400484171913575432200),(1410,2924873),(1411,3481929),(1412,162735304646694),(1413,819740900598718518),(1414,1477229061188665369),(1415,84628054238689389224984581),(1416,1711436584052031539),(1417,101167351906355),(1418,279803768576577355115422490644),(1419,900799097895395409),(1420,103366375415972),(1421,26598139090107297664516104),(1422,39881383643390443131807643919503704200),(1423,11843246595068828188704),(1424,139650056773684),(1425,1711436586065731676),(1426,15570755737),(1427,1139543210634682525),(1428,62870636662092569238446216),(1429,115457101795695841719935070),(1430,8486331036855090684057),(1431,12544348968459931197460),(1432,17613853160286055090968586459025743899),(1433,3137895),(1434,77077839598069161934553250),(1435,4686036006802953830436),(1436,123709152682182),(1437,15101288646),(1438,13288784019),(1439,13289054355),(1440,13135613052737917583380),(1441,109960826658825),(1442,846779546632364164),(1443,1153061709118447775),(1444,6752319063033396625460),(1445,1153045213624926367),(1446,828761847171096613),(1447,4169450597801525805073),(1448,13171371625532701048840),(1449,15503794360),(1450,169881795051556),(1451,292188005484523999757662027814),(1452,116010826260630),(1453,122059079540889),(1454,6789154008234084974727),(1455,101167352135833),(1456,99136086609457797950636040),(1457,1607847196761096240),(1458,9445872500153832251552),(1459,309521886043754411086131462164),(1460,1153054010859184288),(1461,129208253546568),(1462,1153060609606516845),(1463,9445746390018416705693),(1464,1153045214363123869),(1465,1711436586065731644),(1466,1071983720075149383),(1467,1040455766186188839),(1468,1391662867895844884),(1469,70428452334171292339421334),(1470,140753663484088),(1471,6936804533563037032601),(1472,1040432681274720431),(1473,195726290993188),(1474,195726291034148),(1475,9445858995404277252220),(1476,8560329705971109666951),(1477,37783433377477284535599152),(1478,37783433354950490037305412),(1479,140754603065571),(1480,99136086568917154631131144),(1481,9445800442560800989344),(1482,38388006967749041380261936),(1483,140202833658006),(1484,12101460473106039078929),(1485,8523224525002509566087),(1486,8191142586633432514705),(1487,1135011021691650204),(1488,5192928284428055190603983178080418),(1489,1612353545167495206),(1490,140202833756310),(1491,101167351906343),(1492,13577375657532561612848),(1493,1445724208050872380),(1494,2213848007116409045024),(1495,1711437685778513980),(1496,17114603704),(1497,16175079608),(1498,6789226065828525580436),(1499,1135007172124975158),(1500,9445881516150320627874),(1501,1135033560404377661),(1502,9445881505701738938530),(1503,115462614098079),(1504,563012082338275353),(1505,175934544412704),(1506,7674638256168252833801),(1507,1044949476249747589),(1508,563012082338332704),(1509,66497856883338167377436820),(1510,1878069771338743844),(1511,262468376417292007190525165572),(1512,119988322814686348131360772),(1513,279803768798005829748010459153),(1514,1265562078732124180),(1515,12544200349671288447001),(1516,27808540784355812424450056),(1517,122059884126231),(1520,1143994578694602807),(1521,126037453499358649667747908),(1522,563012082338332697),(1523,1044945627757215876),(1524,1612358493171146807),(1525,123314603042287727034376258),(1526,42207857213966458179174041289096405017),(1527,16845947030),(1528,1612353545167495223),(1529,12986944727089064181791),(1530,1126024166623297687),(1531,130869466847964950975160328),(1532,1069618581506742380195234578464),(1533,175929444237344),(1534,202317723689008),(1535,19864616995),(1537,1135007168165814326),(1538,101167352160415),(1540,8276094666465102655044034885074976),(1541,127007687098503),(1542,12987079838376621965344),(1543,140754603188383),(1544,10330573015638824132627),(1545,1072112900213184249431041712135),(1546,15385147569556104609860),(1547,1657386792661680173),(1548,194067023839240),(1549,140201827025055),(1550,13208400238163494748215),(1551,1612353544697462839),(1552,9445872513899875115196),(1553,140201827098825),(1554,13614093487150222311432),(1555,13208440774408767553606),(1556,1612358493171146822),(1557,15938423779432348647456),(1558,1477229061658451993),(1559,9371927887426608054398),(1561,108203546859990918712016966),(1562,13208440778807485194310),(1563,106389641527147773028835360),(1564,983009019246889175554267013145),(1565,23891640355),(1566,896302094599389212),(1567,1603350194404737092),(1568,195729982103619),(1569,12987070831177165832224),(1570,208924121587772),(1571,1711437685778686012),(1572,1878069771674329124),(1573,1878139590662692899),(1574,229255422951492),(1575,139654083772471),(1576,208915598762076),(1577,113812742332566),(1578,208915598639163),(1579,186923151458371),(1580,1711436584051941421),(1581,307042983687519092713074475052),(1582,195720317673477),(1583,126454441230391),(1584,127008492896457),(1585,13429788193594314162225),(1586,1148557009375576286),(1587,1477229061188640793),(1588,23891632164),(1589,140204713058526),(1590,17181843687),(1591,17114734823),(1592,162730942341125),(1593,1878069770264969293),(1594,14021128846212254539853),(1595,1261056276323049477),(1596,6896281736338437274153251925704708),(1597,13208400238163494953039),(1598,140754603163807),(1599,1135029710100594718),(1600,195720318345284),(1601,14899396679),(1602,70730204146716782342979716),(1604,77380587498732848476881044),(1605,1720444884563615838),(1606,1004402780917907486),(1607,1153061709319733357),(1608,12101460473106039095321),(1609,7748752016770491319457928652120096),(1610,14021128846213328175164),(1612,154484605239304),(1613,26598139081100098409758728),(1614,7748752016770343659936946055667744),(1615,100617260679327),(1616,10067107911),(1617,14898749463),(1619,563012082338078745),(1620,1531274456948473924),(1621,9445881522748665872591),(1623,72845418376549429549342860),(1624,1148557009375428796),(1625,1612345298024710199),(1627,101167352135843),(1628,519994661907013369447810539528),(1629,1819512527466668066),(1630,196819964190775),(1632,10367466530177341227016),(1633,463908148705787912),(1634,209464213651524),(1635,1531339877957435460),(1637,8855419053362740494448),(1639,1085494517749588104),(1641,279807093454717276362448961568),(1642,8560226111637156855941),(1643,633902378027445679919516106909),(1644,16980517048),(1645,9372080983420290474079),(1647,1044947826981871749),(1648,8560329705973257519238),(1649,103366375415980),(1650,17181368501),(1651,139647640854544),(1652,154483934134280),(1653,5192923331761462141452026243301538),(1654,8191300224714951295122),(1656,4612172457768705720352),(1658,1711436585126035547),(1660,8892375589155761168519),(1661,1589821251902799892),(1662,309519165960682799467965317152),(1663,8560226111087401549956)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751070,get4 s2751070 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751070 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x199c217842d0d6d 0xecc018803d07ee 0xda457d8974883b 0x45c008841d0682) (w 0x23e426884d50aae 0x17ac3ac441d977e 0x302431a83770702 0x1fbc50189a70ffa)) (q (w 0x143c07980be8d2f 0xe3c43d80bf8ef6 0x12a401e834106d2 0x16a41dc841d0cda) (w 0x1654338835d0d2e 0x23d447f84dd0c0a 0x51c47688f71162 0x10fc00d435d8b2e))) (q (q (w 0x1aac01c83eb07de 0x13542f186ad0d22 0xb9409c866f1572 0x1b8c5df89ed17c2) (w 0xdf4617441d8aca 0xf2409f84d70aba 0x12c4257836717c2 0x51c20e86650cda)) (q (w 0xd9e2b286e30b2e 0x1184044809f0189 0x1cc45e9857519ce 0x246c4698941185e) (w 0x6fc0e2837d09ba 0x134426a85350aae 0x7165df800d07a6 0x27400885290365)))) (q (q (q (w 0x29ec1b4810d03ea 0x2fb403b888f19ce 0xee420ec94d0f46 0xd9c1be8bbf038a) (w 0x1b8c07382c906ba 0xec02085cf0aca 0x433f85cd0382 0x2fc44741c580a6)) (q (w 0xf41a08369071e 0xdf40e2866d0952 0x17341ae836709ba 0x10407385650dc6) (w 0x433f85cf0076 0x60e082c900a6 0x3234548850d1035 0xb2435d81b711fa))) (q (q (w 0xca433c85cf11f6 0xee02980010cfa 0x9ac020c62715fd 0x287c35a84390bfe) (w 0xec347866f05f6 0x165c2e7867d1846 0x14c00086790b9a 0x6de6108a1e817f)) (q (w 0x1e0428789a70ae1 0xd041b4838f10f6 0x70648a8535036e 0xfda0e2c8f9002e) (w 0x298c26b845300aa 0x714202855b076e 0x19f419487c90792 0x23e40e08010838b))))) (q (q (q (q (w 0xd762ad89148383 0x12bc01d81c50382 0xb2405f86650962 0x19f419488fb09ba) (w 0x14c00086790b9e 0x134c09c87c68077 0x2fe188855f1372 0x224445084dd08e5)) (q (w 0x7060ca837b1132 0x6541bd8ae51141 0x14d426883b90592 0x1d9a0e2c3d30382) (w 0x4e41dc87bf194e 0x157c4dc84d309a2 0x173c05f82c9038a 0x433c80530b9a))) (q (q (w 0xee429c40bf8076 0x253c286855f09a2 0xb2437643678622 0x7142af84d10772) (w 0x19e42e685cf06ce 0x7c01d80530002 0x14d436440bf817e 0x31f433283d30382)) (q (w 0x19e42e680bf0cca 0x2fe01d80530002 0x44642801713e9 0x155450f81b70bba) (w 0x85c17282fb0abe 0xca4611866f122a 0x229a0e0c68f0cfa 0x19e42e7837b181e)))) (q (q (q (w 0x17fc50f41c580a6 0x143c1b4887285f7 0x1cc400b8571036e 0x229444c88911136) (w 0x317c1bd84dd0d1e 0xecc24983f686cf 0x229441b80110112 0xf4c5e9836706f6)) (q (w 0x14d42ad84c909ba 0x70425784b1122a 0x51c33c85cd0b2e 0x14c01d80bf038a) (w 0x405f8c0f0002 0x1ffc4b6872a8077 0xb243028a910c6a 0x23ec47a88ff11fa))) (q (q (w 0x16bc4de8332817f 0x19d426883b906f2 0x7062f38595047a 0x3dc4128c130de5) (w 0x1a84336875701d6 0x7041a3860915d2 0x15045ab84010d0e 0x179c286834106a6)) (q (w 0x1cc433a823d0b2a 0x234c4a089531792 0x1c3c3b8891b1296 0x313c16484dd06fa) (w 0x19f419485cd017e 0x19e42e7803b07a6 0x1c3a0e0c0530002 0x2fc0e0837d0a6a)))))) (q (q (q (q (q (w 0xec1e985cf0b9a 0x433c867d0652 0x1e141df40bf80a6 0x21ea0e0c53b083e) (w 0x716280850f13b2 0x3ac3758c1715d5 0x7142b887130fa6 0x12c409f87c9003e)) (q (w 0xee426884d70cca 0x1a5c5d1823f186a 0x137447688f71162 0xb2430283770ce2) (w 0xda408681ac8667 0xd9e280850f10f6 0x1dc1fb8493107d 0xecc1b38cb900ce))) (q (q (w 0x70c09c87c90022 0x23e44f684d5037e 0x6fe2ae855709ba 0x167c1b3c34116d9) (w 0x1c744b0838f04aa 0x15c43ec87cf0f06 0xccc0df8665038a 0x2e8c1dc823f0382)) (q (w 0x137434b8771186a 0x165433889d7112e 0x23d447f82c90c0a 0x23b447b88b111f6) (w 0x173c33e832907a6 0x14c00086790b9a 0x313c0dfc0bf0076 0x433c85cf0076)))) (q (q (q (w 0x10743e041c180a6 0x134426983b90272 0x223a0e2cbbf13da 0xcce280850f13b2) (w 0x1edc48583690a59 0x19941d183b3007e 0xee41e1841c876f 0x339c04483b707ee)) (q (w 0xccc2bb846108f6 0x199425884af073e 0x250426e8731038a 0x159448d88d511a6) (w 0x39c4db82c907a6 0xec05f81bf0382 0x19f419485cf0b9a 0x71602980010cf2))) (q (q (w 0x7d44f68a530f81 0x19941b480e30146 0x14042878333111e 0x2f4c2b88a3f19ce) (w 0x14d42ab855d0e62 0x234c4a081c509ba 0x704073837d1236 0xec05f81bf07a6)) (q (w 0x19e433e83290b9a 0x18d201dc0530002 0x1bac2cf8ba304a6 0xf240a184d680a7) (w 0x6fe258839e817f 0x2ae2b880ab0d7d 0xea0e0c6850d7d 0x2bc064403b83da))))) (q (q (q (q (w 0x2e8467141c5859e 0xa7458c43338652 0x1a3c5d083330d66 0x19e2199c3290d9e) (w 0x2f0c50f43b78daa 0x2d5c3f885e50f06 0x19d42ca82c917e2 0x114c314441d847a)) (q (w 0x13263c683c088e7 0x118c1ee84490ae9 0xe9c2f8859c8a5b 0x150663d85748a73) (w 0xc4a2f8c051077d 0x110c2d442418482 0x15062a08697888e 0xe541c983dd1201))) (q (q (w 0x32c01780c88d57 0xb0e161838e8197 0x1342356c53d0ae9 0x3dc26346af8aaa) (w 0x1bec2e046ed8762 0x1a8a37dc6bb0b7e 0x115c1e8470f869e 0x63a38ec5b70e27)) (q (w 0x1024297472b81ba 0x120c2c7452f8a66 0x1814342824c8a67 0x1b7433e424d8ce2) (w 0x22c085816e8e63 0x1dc636f86b08ecf 0x243a3cec8b902dd 0x2d9a3d1c479184a)))) (q (q (q (w 0x1a9a3d3c6550cb6 0x27dc41084c50cae 0x1e9c2ce87e30fc2 0x1ede4fb84c48f53) (w 0x1a9c2ce86570fc6 0x1c7436246a78f4e 0x256602c83d09037 0x134a4dec0571711)) (q (w 0x21c0b749f5826a 0x4d450384d494a7 0x115c2db862694af 0x2b9623d86389573) (w 0xf42574c085073d 0x2bb626a84d308aa 0x4ac0b64b678962 0x15da5b6c08103f2))) (q (q (w 0x27ca3cfc6370f3e 0x21c0b54b898752 0x2f4e51186a89787 0x2f760b4805502dd) (w 0x1aa25efc12f02d1 0xa64118496f92de 0x2840664bed860e 0x30064e485b097e3)) (q (w 0x301e2df80950b81 0x302605782af0185 0x2f5a077c4dd01dd 0x182c35f4bd78752) (w 0x305e1448c5a9827 0x30fa595c6711655 0xf1c1fa4c218b2a 0x30be03c8b90984b))))))) (q (q (q (q (q (q (w 0x2f5a326c49b0c99 0xb3431b4bd789be 0x30d60a186ee9863 0x131a61fca870985) (w 0x167a63dc4db0752 0x31641c74c878b2a 0x126c2c74c5986a6 0x55403c8840992f)) (q (w 0x23b2652c1d10406 0xdf448d4ca786f6 0x162c65ac6d7195b 0x240a65fc9051973) (w 0xdec44c4cc9869e 0x319a668c12f199b 0x2f540a84cdd960e 0x78428784dd17ab))) (q (q (w 0x21f465f8ce781e6 0x51c0a281bb02fe 0x37408b88ed0726 0x13f427a84fb09a6) (w 0x33be2e7871c997f 0x134c65f8cd110bd 0x32fe27d84fd11da 0x542679c50d18ad)) (q (w 0x143c2634cf783da 0x30744844d0181e6 0xf7423a89130b92 0x2c1c1cc8393072a) (w 0x146462b4d038fda 0x341e30f86ca9a0b 0x2262684c49b0b0d 0x341c6754d0b823e)))) (q (q (q (w 0x1a3c48688b70da2 0xd3c3888a8c99d7 0x2a361cc839705b2 0x622683c0a712f5) (w 0x1b2a686c20103f6 0x344630e8d0f8a9e 0x344e00d80110721 0x3ec1794d158912)) (q (w 0xe641ca8c1c9a2f 0x345624a8d14983b 0x1b2a68cc3c707f1 0x33fa68dc61d0ac2) (w 0x15840084cff978e 0x9d419c8bbd036e 0x22dc0c6818904de 0x62634786cf121a))) (q (q (w 0xcb45dec03b10bd 0x32b268fc03d1a3b 0xda468f41898312 0x348e2e689089a43) (w 0x34961cc83930305 0xe5c25f87b50fc2 0x1f543f24d278726 0x88c692823d0fab)) (q (w 0x173448989090592 0x349c26d89010b9e 0xf2694c6cf0cf2 0x34a446c8369065a) (w 0x47c55f8914807b 0xec46c80f917aa 0xf442f81ed09ba 0xe4c1be891b0d9e))))) (q (q (q (q (w 0xec46c403d8312 0x1c44339891a9a53 0xe641cb86830d1e 0x34b63678cac9a57) (w 0x259c1a08d2b0d6a 0x130c3dc87af0e02 0xe4c1cb84dd01f2 0x34b44764d2f85b2)) (q (w 0x34ce3478cac9a63 0x34d64768d310d6a 0x136c1f188430f21 0x59c033808b1202) (w 0x41c1c98395025e 0x63c2808d2f10be 0x34d41a08339033a 0xf42808d2111b2))) (q (q (w 0x23b465f83910312 0x1b743478b46807b 0x154421780109a43 0x15342c54d2f8b22) (w 0x63c0c681f70a4e 0x162a69ac6dd0672 0x1a4c0c781f71a5e 0x243429386b90d6a)) (q (w 0x24140c48d350dba 0xe4465f88ed007a 0x62636e8a18807b 0x1884489841d1211) (w 0x15843628ceb0c06 0x10760f6837d1236 0x217c50cc32d0cf9 0x27642948011083a)))) (q (q (q (w 0x10760c48905121a 0x33ae196803102dd 0x217c697c1ed0001 0x4341b4819f19d6) (w 0xcec20e8189120a 0x34bc482419f8cce 0x199c19d841d0312 0xcb40f98bca883b)) (q (w 0x4340cf841d10be 0xcec0c7818d06d2 0x32fc476803d05d6 0x122c2c7403d8722) (w 0xbae38087e4833f 0xcee48083c309a9 0x1076269845509a9 0x374070890d0036))) (q (q (w 0x143c0f38a7e99d7 0x5ec4d6887d1202 0x24142b189130b2e 0x1ad436e86db0d9e) (w 0x101406f866f072a 0x37e06e80e109a6 0x37c21c8a1f1959 0x7e451540df99d6)) (q (w 0x28ae19683048873 0x158a53fc5cf076d 0x33ae26984d508aa 0x19e206fcd3301bd) (w 0x2de41794d2f8b9a 0x2de61c9839701f6 0x6d4699c37d157d 0x3842698d358316)))))) (q (q (q (q (q (w 0x13746804d3781ba 0x34d40bd8ccc9a03 0xce406e80e109a6 0x32fc476803d01be) (w 0x1b545498912807b 0x34d633a8c1c81bf 0x134a06fc1ed01bd 0x34d44844d398ab6)) (q (w 0x157426c83cb1a77 0x1ebc50183871132 0x34e448d84db19e6 0xe1c48d433b8676) (w 0x23b45df8c231132 0x34e61c38898977f 0x25a4268891b0386 0x34f60f68ac88387))) (q (q (w 0x37e42f80df0d95 0x26040c7833d0d99 0x3742868cbf01be 0x136c67989a10f9e) (w 0x37e01e8917120a 0x34f444c812f10bd 0x115c06f891b070e 0x1ee439481c3099e)) (q (w 0x2efc48084db19e6 0x2414476833b022e 0x16a206fc03d122e 0x188450189090cea) (w 0x33cc36687af0c06 0xe641ca885f09ba 0x241401e891711da 0x132c1be891b19a2)))) (q (q (q (w 0x70e06f866511da 0x11d43da8b070d55 0x1b5426d891319e6 0x115c1e189771202) (w 0xcee2ad84d70ab6 0x136c26b83c31201 0x2efe1a08d1e8997 0x208c16c86a511b2)) (q (w 0x33cc3d789f70e22 0x1a1469c855d0996 0x70c19d891b0ce6 0x37c33684b1073e) (w 0x23b41cc8397116e 0xf448b89050a1a 0x5ec1aa887c81bf 0xb6446c8bbf0722))) (q (q (w 0x1a1438886a505ae 0x245c1cc83970ce6 0x70e4fb88230f5e 0x3102070c0e109a5) (w 0x245c67987b50fc2 0x244c1158d3a8677 0x33cc3d78a030676 0x70c48d8917120a)) (q (w 0x245c4828cf30a1a 0x13445e381be8677 0x11d448083c70b9a 0x189c0ee857708c2) (w 0x1b2436686d51226 0x132e45b8275067a 0x132c0c7872b01c1 0xcec44c83871236))))) (q (q (q (q (w 0x33cc4d087cf0a1a 0x15c2070c917120a 0x1f3c286889903ba 0x245c4828cf31342) (w 0x70c55f433b8a6a 0x33cc070833b036a 0x38648b89050a1a 0xe440bd81851a6d)) (q (w 0x131407281670116 0xe5c0de8abf0386 0x6d448b850d0726 0x3ec46c4185825e) (w 0x5ac0f9832d10fa 0x30720e1c0e502ce 0x131419dc7af1406 0x22c48486750386))) (q (q (w 0x135c258839f078e 0x22dc097818509a6 0x245c2868393072e 0x132e6538898830b) (w 0x136c42f8901030a 0x23b406f80e109ba 0x37e01e8905197e 0x2ee2070c90d1a29)) (q (w 0x285c100818b04de 0x61645b80e10b1e 0x19e20c5c33d0d91 0x152c656433d8dae) (w 0x61448189128e57 0x1cac1be891b0dae 0x2ec419688d9069e 0x32fc01e80df122e)))) (q (q (q (w 0x6164768cad11da 0x23b255fc9611881 0x1b8433c4bbf86fa 0x31045028c1c994f) (w 0x1f426f8b50997f 0x173448989011882 0x33461c983950b92 0x173c48084df1595)) (q (w 0x258454e8c411226 0x19d460e87e90fde 0xe4c1ca8cd11212 0x2efc48d86d70cf2) (w 0xf406f818510be 0x7f42c7403d91da 0xdec250889901bf 0xbf42e882c71082))) (q (q (w 0x24220c2c3950b4a 0xf4c03e818519a2 0x63a5dfc54b0dae 0x26e42688d15895e) (w 0x240268fc0130792 0x152c0c58d1f177e 0x2efe01e88ed0dae 0x347e268806109a5)) (q (w 0x2efe4768bbf1959 0x34a269bcd030f69 0x241428684dd1a4e 0x315a5dfc917177e) (w 0x34de28684db1a6e 0x19dc08985250b15 0x34340b68167065a 0x240400b8d37120a)))))))) (q (q (q (q (q (q (q (w 0x12bc1e48059079a 0x4c4868d1f09ae 0x244a686c1330016 0x240465fc5cf197e) (w 0x343439589051a6e 0x1cac4824d39922e 0x24242e689011a6e 0x217c48b8d0d1a72)) (q (w 0x2efe01e88ed177e 0x3494072830911b1 0x1e44394896102a6 0x137c03e83e30f32) (w 0xe5408b813310be 0x19dc6444d0d8726 0x236410d83691796 0x143c69285a110fa))) (q (q (w 0x29844b080e50a02 0x29f43da87910986 0x241426d84751a06 0xe54265854d037a) (w 0x23b41cc8393072e 0x24042e48913177e 0x9bc11844cb8b9a 0x19b409f8d0d031e)) (q (w 0x2c0098d1f09ae 0x340c09f89789a07 0xf3c00984cb09ae 0x132e2e68901007a) (w 0x132c27e84fb1a3d 0x19dc35944cb807a 0x1ada27ec339168a 0x6341b483090342)))) (q (q (q (w 0x199433684af09fa 0x347c46c821b0bca 0xe4c69285a10b3a 0x68600580130732) (w 0xe4c1ca84db15b9 0xf361e684d689fb 0xdec6994979827e 0x1fa44b081a115bb)) (q (w 0x2efc2658909183a 0x22620d0c03d11da 0x13f41c18901136e 0x1b7436d89051226) (w 0x18142d987ef153a 0x1b6c36789131236 0x8f433c8399072a 0x1c041a789668997))) (q (q (w 0xcec62b45b38f72 0x1b5c482850d09ba 0x245c33c837d1236 0x70c44c433b8996) (w 0x1fc4380837b05e6 0x16416c834f1a6a 0x4cc1b784d711b2 0x132c48b833b10be)) (q (w 0x1a742ce41c395ba 0x132e197867e8677 0x68401e81c311d9 0x92422d86288387) (w 0x5a34ec5c30b7e 0x135426b8451095e 0x15c02f83fb0856 0x1b0c22d85628857))))) (q (q (q (q (w 0x4fc02f84fb0b8a 0xf3c33c84d51a3e 0x32d433c44fb8cd2 0x32b227dc4fb15bb) (w 0x19e25a2c5bf0c32 0x2d1426b869d0d86 0x13ec2e185bf00be 0x6840e18909079e)) (q (w 0x135a0d0c03d11da 0x170c2df805f0d86 0x70e1e7867909f6 0x323a27dc05f09a9) (w 0x31042ce85010d9e 0x1e444d0896114c2 0x244c48084db09fa 0xe5c0e185c90b9a))) (q (q (w 0x70e48d83990726 0x4fc68f818b1a29 0x24145cb854b0dae 0x242448d83cf0386) (w 0x23b40d086750ce6 0x18ca01ec03d0026 0x23620c5c59d12c6 0x162a0d0c36f1992)) (q (w 0x3e426141c383ee 0x60a34ec393072e 0x172448984fd160a 0x347a361c3990726) (w 0x2e4c35c4b458cca 0x26de2a689b69727 0x32925dfc48f0b11 0x38260ec1f71a16)))) (q (q (q (w 0x152c2c340e1802e 0x323e00b8d1298af 0x386244890d01c1 0xf32647c90d191d) (w 0x150c50543cd8266 0x150c2a48c8e9417 0x151434a84fe994b 0x342e3428a8c9a07)) (q (w 0x161a686c35916f1 0x1f7c6204d13996a 0x244c1aa8baf103e 0x2ec448d89170dc2) (w 0x1404196867d065a 0xb646864d159a26 0x21f468a88d91a1b 0x14042918525122e))) (q (q (w 0x343448b4d139a26 0x345650c88d89a1b 0x15e4686c87d1a1a 0x344c28085230a4a) (w 0x16440fd8ccc9a27 0x2b22666cd13196a 0xd4c54d4d1389be 0x34ce65a88ec9537)) (q (w 0x244a69cc5c91a75 0x19e41aa8d3917f6 0x1ee43d787831406 0x245c43e80f3098a) (w 0x1404291852503a2 0x1cac69985870b1e 0xe4c1cb8ccd10be 0x1a6c620472b91da)))))) (q (q (q (q (q (w 0xd541c7877b12c2 0xe5c2624ccd8592 0x45c6894d338726 0x1ee439483cb09ae) (w 0x147464780f31a66 0x161c2808ccd122e 0x34d448485cd1202 0xcb442f81df1406)) (q (w 0x21f42938cd0999b 0x217c6528587199a 0x280c69a8909065a 0x3346100832e999b) (w 0x1cac6688ca50b1d 0x33441a6887c99a3 0x88c3f2870105e2 0x333446c82d90306))) (q (q (w 0x1cac47683990726 0x37a666c6790cfa 0x210444c80df8aa6 0xb2412f807706f6) (w 0x3346196885f047a 0xcbc1bd8a171131 0x1d0c5d88cd111da 0xdf448d88ed199a)) (q (w 0x137c633489991da 0x236433e832d10be 0x24242e689010306 0x1e3c3ed86791132) (w 0x22661cc8393199a 0x173c0c2807d1201 0x616196885f194e 0x80443e834d16f1)))) (q (q (q (w 0x236416c8501065e 0x161c2c7818511da 0x244c6368909194a 0x19f4476872b1132) (w 0xc520c2c8ed196a 0x140428f887d09be 0x32e218ac393072a 0x23b4682887d183a)) (q (w 0x1e444d087990e52 0xe4c0c2846107be 0x1f418a807d072a 0xc5626f818508c2) (w 0x34321efc4af1a3d 0x1cae280851f0b02 0xf44768d031959 0xc5442f872b095e))) (q (q (w 0x1a6c0c288ed1202 0x2de665f8d229133 0x19d448484af18c1 0x30745bc8adc983b) (w 0x226634d88ed1132 0x34d411985c71211 0x1e3c3a68a0304be 0xb2c03d83e10f32)) (q (w 0x113c48989011082 0x384241848b08a6 0xe4c1ca8899191e 0x22660c2846111da) (w 0xf8455fcabf0f21 0x244c480884100f6 0x323c07084830916 0x1a6c2308393072a))))) (q (q (q (q (w 0x240460e8b7895bb 0x19e4395885f062a 0x198c33484ff0b02 0x2b7434d803d1132) (w 0x134218ac8ed030a 0x24242e3872b8cd2 0x280c12f8d350466 0xf843cc878f0e9a)) (q (w 0x240442082cb00f6 0x122c229844f1226 0x147464780e10906 0x22662308393072a) (w 0x24242e386631215 0x280c12f8d350466 0xf843cc878f0e9a 0x240442082cb00f6))) (q (q (w 0x122c229844f1226 0xe5464780e10906 0x38636e84610726 0x38434884af09fd) (w 0x61401e88ed1132 0xf66528315122e 0x10b4358830f1a55 0x258412f8c41085e)) (q (w 0x1e643c8878f0e9a 0xe5403d82cb07c2 0x240423088ed0726 0x210424a8913091e) (w 0x3860c2803d092e 0x3842c2857b1971 0x23b40c2803d085a 0xf468e8904807b)))) (q (q (q (w 0x349446c80e18cfa 0x242469a87e912c2 0x13f20c2c8ed0b9a 0x240469a87ef153a) (w 0x23b401e8905030a 0xc3c3618908861f 0x61448080e111b2 0x18da070c03d120a)) (q (w 0x38433c41858592 0xc3e1a782f081c3 0xc5634d8abf0d55 0xf448287af19e5) (w 0x23b42d98cf287c3 0x68442f803d120a 0x13f400088d889fb 0x24140d0885f03da))) (q (q (w 0x2422000c0e1007a 0x13f65bc85cd0cea 0x1a6c47683150002 0xc561b78bbc8003) (w 0xf8427fca030b5d 0xe544848675047a 0xcba1f0c8ed0732 0x23442f85858076)) (q (w 0x19fc1f083c707f6 0x11d4420890109fa 0x1a6c000846108f6 0x601e890511da) (w 0x170a1f0c4b11359 0x17341e38ce10856 0x469889168857 0x34b448b400181c2))))))) (q (q (q (q (q (q (w 0x13740d0885e8b67 0x2404476869b09fa 0xf4482800109b6 0x607088ed0b66) (w 0x173c01e83151209 0x2a32070c0011226 0x245c33986850a1a 0x19e41db86db1236)) (q (w 0x244c01e890511da 0x19cc68541a18002 0x2aca18ac6d51236 0x173c0d044fd89ba) (w 0x38446c80011226 0x25840c18d1481c3 0xe644768d390fd2 0x6861c980011226))) (q (q (w 0x68436d8d37122d 0x23b42e489090cea 0x4489803d120a 0xc520d0c0e11202) (w 0x23b41b788d90a1a 0x245c0d0803d120a 0x19e400089130db6 0x28c06640018342)) (q (w 0x33743da41a18932 0x24142708d290d3a 0x2404000885f007a 0x45c189400181c2) (w 0x38625784d2807b 0x4c418ac08502d9 0x1aae367867c8b67 0x21f2361c32b0001)))) (q (q (q (w 0x5ac69381070a1e 0x18c1e8839107e6 0x134c26a84550b72 0x19b417488d90cfe) (w 0x4d4191831f0dde 0x1eda420c6c30002 0x349443e87e30a1e 0x23641c880e5020e)) (q (w 0xfcc17082e902d6 0xe5c26a8a6716be 0x1b0c00081350726 0x409a867f16b2) (w 0x210426d89010d86 0xd3c4ad88d88d87 0x31043f0882116e6 0x1b8448d89130d0a))) (q (q (w 0x245c09a867d1762 0xcac36189050e62 0x16452b46c38002 0x10242b1484180ae) (w 0x23b6174831e9133 0x2d645334a8d826a 0x22e645c816a957f 0x32aa56ec54b0d89)) (q (w 0xe546194b798a9e 0x1cfc12143958732 0x1cfe1b483088733 0x9f44b9835f067d) (w 0x6fa5dec2d1059e 0x6fe26b84d3079e 0x307629280a30355 0x25c2619c2b30c51))))) (q (q (q (q (w 0x2aa4b8c50d0d0a 0x2952620c50d0d0a 0x3f437a4a5583da 0x6c3fc4c6181da) (w 0x319e4358011002e 0x282e28e84af1415 0x323e241848f002d 0x32964a280111995)) (q (w 0x1aba43fc87f05e5 0x4ac4ed46af895e 0x276e14486a88257 0x32ae15c845d0c4d) (w 0x27741ab89db05e1 0xdf446949db92da 0x22fa65ac6d7195b 0x215c65a8cb98076))) (q (q (w 0x32fe19488b1065a 0xc3e105820f061d 0x7cc4568a4d10e9 0x83c195816912b6) (w 0xdf44584a4d8416 0x22443428a4d1997 0xcac6654a4d8706 0x22c437788ac999b)) (q (w 0x1e0c1c7837d069a 0x7e41c1889099a3 0x18dc35e857299bb 0x2fe44d388090972) (w 0x83412c874b0e9a 0x337441c847b0416 0xb24033816903a2 0x232c0728ccd02d6)))) (q (q (q (w 0x39452688cf0db6 0x18e4214809a8d7b 0x1d3438a8809017a 0x26e13280030e96) (w 0x2f61a789f1061d 0xe3c38d834f01fd 0x1bf404d877f0e16 0x7fc41c847b04b2)) (q (w 0x5a40e8833510ea 0x82c0038003041a 0x19c467814701ca 0x291418740038592) (w 0x83419688ad04b2 0x19c16480030416 0x1b3c46786d51196 0x22b2001c6bd11a6))) (q (q (w 0x5ac0e8832d017a 0x233c00182c902ce 0x234c36a86cf1196 0x2dca001c0e50d7a) (w 0x21d41aa8cd1104a 0x5a416481d10402 0x233c4698685199a 0x1b8436e86d71196)) (q (w 0xe0728003117e 0x224409a837b1161 0x29aa001c003025e 0x215a003c51306aa) (w 0x26e45f803b026a 0x26a05ec1430411 0xca433e86ef0dba 0x4f408682088137)))))) (q (q (q (q (q (w 0x75c0ef889110ea 0x43405e420981ae 0x2bd459740bd81ae 0x54439089a112da) (w 0x230a12cc51906aa 0x2d4c46988cb102a 0x22fc45d86d70dc2 0x137426f867d04cb)) (q (w 0x2f443a835504b2 0xca410680e50412 0x2f608b809b119e 0x83426e84df04c9) (w 0x288c61d42098cfa 0x232c34285e716e6 0x233c36b86e111a6 0xb8418283410136))) (q (q (w 0x966194867d0652 0x9962e78be51195 0x83403e8ce902a9 0x96445f81ed0416) (w 0xb8418283410412 0x2f4194809b119e 0x99433f4209822e 0x96445f82091176)) (q (w 0xb8405e83050682 0x1bbc04d88cf0652 0x2f609a86ee8137 0x30ea04dc09b10ae) (w 0xb242f38bff076a 0x288c35042099196 0x135212cc5e71876 0xea42d04265826a)))) (q (q (q (w 0xed6108820b066b 0x2ffa35ec07702ad 0x173c46547158592 0x19b4183471b9176) (w 0x20e636e8678902b 0xdf44488d2111a5 0x21d604d88b106f6 0x19f4196803b10ad)) (q (w 0x21d63678875117e 0x332a38ac7151195 0x21d643a88d30136 0x962448c4750309) (w 0x1b5445f88cb0a1a 0x193c43a88cf0dae 0x26c458867311a6 0x8262e4820884b3))) (q (q (w 0x19d446182590cf2 0x21d4467809b1162 0x82465f867884b3 0x22c2104c875119e) (w 0x2e5a339c09b196a 0x16bc08b88d30772 0x25ac501831306fa 0x846108820f041a)) (q (w 0x2ffc03e82c90e35 0x19e4108874304ba 0x83410488c30ce6 0x96404d88b10416) (w 0x215c65c832d10ae 0x1d145ff4209865a 0x1b544658c4b0592 0x83610488750cfa))))) (q (q (q (q (w 0x846366866509b1 0x22fa12cc66509a5 0x32b41048bb1041a 0x2caa04dc09b1162) (w 0x1b5c33d42098a6a 0x19ce4648744841b 0x22b233dc4770aed 0x1bea187c09b061e)) (q (w 0xd044ff46fb8c32 0x10f415085fe8e37 0x22c62858c3690eb 0x215a461c3b51175) (w 0x83c53982f50006 0xe04d88ad0416 0x1fc2464c32b0e61 0x11442c849f18e02))) (q (q (w 0x293636a8b7c93ff 0x164237dc5c90df5 0x230a326c64d145a 0x1d8c3f086790b9e) (w 0x1d341c58bfe9187 0x173c45d83b50fca 0x83c46182f10cf2 0xed604d88ad0416)) (q (w 0x143434288250d49 0x22fc4698701069e 0x1b8436a8003119e 0x26c45683b50db6) (w 0x1d8c37e8715076b 0x215a001c0030e2b 0x26c4568a73199a 0x258461d48578e2a)))) (q (q (q (w 0xd0450f87450bca 0xb2417888d317fe 0x82c107867d10ae 0x26c45683b51196) (w 0x233a001c0030e2a 0xe38a8003061e 0xf8204dc54b0b15 0x12845a5420b8252)) (q (w 0xc3e2fc86b8841f 0x2caa1dac5231725 0x1b0c42f43e19666 0x2a3a34ec69d0d87) (w 0x80c60e47158db2 0xe56338839490af 0x2d9a42fc51518e5 0x1a3c0db48ad8026))) (q (q (w 0x4440068114836f 0x45636781b68223 0x31d245dc4df1859 0xfc5f348bf8836) (w 0x35c59e48c387f2 0x140c28584029197 0x234e2ca8182919f 0x28b65a18a6510c5)) (q (w 0x1ae443ac8750365 0x33c0278a6894cb 0xbd417882a70662 0x1d34380831304b6) (w 0x8f433a82d90ede 0xa0c17842a78006 0x1d3438082a704b6 0x32f2141c23d05b2))))))))) (q (q (q (q (q (q (q (q (w 0x33c37942a7855a 0x1684189802d009e 0x27744b0896b05ea 0x416c87450e86) (w 0x88c33a8595061a 0xbd2016c003047a 0xb6438082830046 0x1982067c30d0002)) (q (w 0x318c3798687095a 0x244401384230c62 0x33c3f285a10b3e 0xb412e825b0096) (w 0x43ab86f10fe6 0x8f42d7844b061a 0xb6415385950cea 0xc65e85d70446))) (q (q (w 0x1a245e78660805b 0xa0e001842318b6 0xa0c34684ab0cc1 0x167c3188285005a) (w 0x406787e50b42 0x32f42eb844b061a 0x16bc12e804b04b6 0xa0e2ca8675047a)) (q (w 0x195432d85991719 0xa9e3698a62850b 0xd0426089e305f1 0x166635886b30a02) (w 0x6cc00681f7031d 0x8c601c82310362 0x18c6348852113b1 0x198617a82eb0b41)))) (q (q (q (w 0x197c3528aab165d 0x149c532468d8cb2 0x4cc09487c08edf 0x4c00581128fe7) (w 0x278e25784d88227 0x632534cbab071d 0x6360e681cf03e6 0xc372871901fd)) (q (w 0x73e0858a5281ff 0x1c66094810302d1 0x2dca529c6230d99 0x2f4c6434a6f94de) (w 0x171c2ef8b3494e7 0x167414485f4951f 0x162a144c65b0b42 0x1b3c53145f593fe))) (q (q (w 0x298e29386b693ff 0x2bd624a85250b19 0x2cbe32b86511825 0xb0a599c9611051) (w 0x18c26b42c383d2 0x16426b4b3580be 0x17ac4e74b3d80aa 0xc2d0859f0846)) (q (w 0x2d9e1e38b3a9687 0x424b2c2db12c9 0x2cc25bec4970916 0xc3084b318006) (w 0x22d600188b48c23 0x2442575c00315d5 0xc37249118006 0x2600180088dcb))))) (q (q (q (q (w 0x1bd25c6c003179d 0xc55646f58006 0x1bce00186f2955b 0x1d623abc0030ead) (w 0xc3a947598006 0x1bc600186f08ea7 0x9a23a7c0030e9d 0xc63c42698006)) (q (w 0x48e00181229727 0x32ea4e7c003139d 0xc61c4bcf8006 0x2f460018bd097a7) (w 0x318243fc00310fd 0xef42d740038006 0x24a423b884e97cb 0x1c16372870497cf))) (q (q (w 0x18da5ffc22305e9 0x5c4064c1388ea 0x3076498801b0022 0x319a616c6f50805) (w 0x2f3a61bc5290a42 0x1e6a61cc38f06e6 0x19742d5479b83ce 0x134a61dca030626)) (q (w 0x6ca625c4b10276 0x1ac20d8c1b1037a 0xa7c0d941bd8cce 0x2d442ce429f8542) (w 0x2d46193895a8543 0x196434282f311d5 0x9d41b64c618d4a 0xd3468b427584d6)))) (q (q (q (w 0x30b61d28c2c98c7 0x3244569823316e9 0x9825bac5e10bbe 0x4244354c738446) (w 0x5b406b816e98eb 0x17742f186b298f3 0x7560ea81549923 0xc72641cc830b61)) (q (w 0xa340164cad84a2 0x277416c82f1070a 0x25842cf87431406 0xe162ca82230e8a) (w 0x32b23eac7d50b3d 0x96a656cc3505c2 0x296c5ba4cb5870a 0x18e440488010e9a))) (q (q (w 0x88c56b831c96eb 0x2b5e12f82610466 0xb641308a4505e1 0x1dc12f4cb98446) (w 0x32fe01d88e49977 0x6323d2c7a508f9 0x636009806100ba 0x2d720e3c05f038d)) (q (w 0x12843214b5d80be 0x172460389310dc2 0x177c13882d305aa 0x190e2f085dd04ee) (w 0x332e030805d0399 0xfe01f80d90739 0x59c08381010739 0x31d444440d983fe)))))) (q (q (q (q (q (w 0x79c0f688e50616 0x31d650384d28617 0x22944a6855f0d99 0x177c2f1837b06fa) (w 0xa1c146859e999b 0x33460a08322850f 0x33761a1834b0eb1 0xc0c183810906e1)) (q (w 0x33a613d82710607 0x1b84679c03b1261 0xb54435832f0cf2 0x340e186827704e2) (w 0x32d611e82231969 0x32d4472832d1a05 0x19fc15d86431276 0x341604683fa9a07))) (q (q (w 0x342e16d82dd15d5 0x29b41788c7104b6 0x1dec3be85f313ba 0xd3c111838f1532) (w 0x24c44a481ed0d0a 0x24342e986e10db6 0xb54321893b0576 0x19e4472827704e2)) (q (w 0x23e4195832910d6 0x234a681c67f1a06 0x1c1403f4d0d8752 0x340c1db894c8e0b) (w 0x340e13b827105aa 0x1b1a689c32b0cf9 0x1dda68ac5df0bc6 0x190416a4d1d8202)))) (q (q (q (w 0x340c13b82711a2a 0x1a1c28386a09a2b 0x1d144b08d0c9a43 0x239403e822304c2) (w 0xaec195832910d6 0x2f62321c6431276 0xec03e88e501f2 0x19f2691c3a903da)) (q (w 0x18b45b586410c86 0x340c13b827105aa 0x190e1be88f88c83 0x190668a894d0c82) (w 0x23e2681c3290c85 0xe0c1be88a519a2 0x345603e826099a3 0x178c1a0834f170d))) (q (q (w 0x25640b34b878bba 0x15c1284d2789aa 0x13ee03184fa9a53 0xf423fdc7590ff5) (w 0x18244e74d2b80c6 0x34c6177838e9a5b 0x2e8a27ec50d09f9 0xb23f3ca410fce)) (q (w 0xd241118c87140a 0xd262f3890306ae 0x2392699ca031979 0x154c36243498692) (w 0x32d269ac5df0bc6 0x23e44728cb58592 0x253433f832b065a 0x24ec36d89450d9e))))) (q (q (q (q (w 0x19e436e8931180e 0x253269bc5e10bbe 0x34e633c86cf06fa 0x2ac3ec86590f29) (w 0x200a69dc4dd0ae2 0x14dc1498beb0bd2 0x1d5c3ac85011a76 0xd0c1a582390d6e)) (q (w 0x289c3f382230682 0xca447280f90592 0x19fc26e8d3911f2 0x181469b886b03da) (w 0x2514603893b0ce2 0x1b3c36d8931129a 0x174c2ef85e30dba 0x19e448685e10bba))) (q (q (w 0xdf436a894c8ba7 0xcb447c8349128a 0x301c49d867f0656 0x252433c85e10bbe) (w 0x240c4a243498ba6 0x23941a786790dc2 0x25241a4893106de 0x13f447243498ba6)) (q (w 0x21ac36b8cf28bc3 0x2392481c6790692 0x174c4a489031782 0x1b5c49886d5128a) (w 0x240e1a4886b0cf2 0x17841a4803b10d5 0x174c1a4886b1292 0x2534681867e8693)))) (q (q (q (w 0x332447249039206 0x25142e989491206 0x19e41a489310dc2 0x280c3ef80528693) (w 0x165440c881f1042 0x2dcc1c5863480a7 0x1fa4501896d0ffa 0x174e34286050bce)) (q (w 0x240e2ce8b0507b9 0x2392486c23319a1 0x9c41a0834f19c6 0x24c401d85e0960b) (w 0x19f436d89490dc2 0x2f8c47245e1928a 0x15c41a0834f0f9e 0xf42668c50d14d6))) (q (q (w 0x229409784d7031a 0x103c13d85350a7e 0x1dda0c6c94d0826 0x2db409788ad100a) (w 0x7bc0ee884b114a 0xd242e785c903a2 0x251433e86e11262 0x3342207c5e110d6)) (q (w 0x25343428b6b0752 0x21ac0c686db1292 0x1b5437089310bc2 0x25142e485cf0cfa) (w 0x24c426d840f0692 0x25145b5867d0dc2 0x26a41c7418d8692 0x104e29a8cd2881f))))))) (q (q (q (q (q (q (w 0x2db45248c790eed 0x212c4528889011a 0x7440f781dd03ce 0x1dde5e08cbe8bc3) (w 0x26a6472890d0fcd 0x253430286710076 0xb243bb89490d56 0xd242e6893b031a)) (q (w 0x33a411688b88eef 0x4d467182e106e2 0x236c4728ccd11f2 0x63413d82711292) (w 0x8b63bb886b0bc2 0x23e44d482771959 0x25343388605199a 0x173449d822d0d56))) (q (q (w 0x8b60c682c90692 0x2dd213bc6cf15fd 0x249431685d10bce 0x177c13b89490bc3) (w 0x63423a82c90692 0x1dde116892509c2 0x32fa4d4c74d17f1 0x13844d482610446)) (q (w 0x249403e847503da 0x8b43bb894d0592 0x179c67e4777831a 0xb242ef82771292) (w 0x634116892508ea 0x9de2ef827696eb 0xd041a7821b0615 0x25b428686a9179a)))) (q (q (q (w 0x25242f386390ffe 0x249423a82c904ee 0x2dd213bc18d045a 0x8b4492827709b6) (w 0x8cc58488e484ef 0x229409683230dde 0x6341be838311f2 0x9dc4a6877710d6)) (q (w 0x11d413b894d1352 0x634164822d124a 0x17ac2f489ce84ef 0x249426d82768617) (w 0x201468e422d845a 0x21ac0978b6d02d2 0x7bc42581d10eee 0x79c44481dd114a))) (q (q (w 0x2ec4498422d845a 0x333447c4277845a 0x2394534834119c6 0x1cc44a488db0d0a) (w 0xb241388277129a 0x1dde1168931031a 0x34d2145c28b071d 0x1d3456b48db8dae)) (q (w 0xb245828b73104a 0x249403e8643031a 0xd24126893b0b9a 0x1a140c685e70592) (w 0x236c4a687311292 0x24c43bb81d7114a 0xa142ce49a9845a 0x207c1d4895f0fbe))))) (q (q (q (q (w 0x11842c485010d42 0xa162f389250bc2 0x181428080530d41 0x127449d85890ce2) (w 0x26a429a82850b9a 0x1cc44a485e70d0a 0x7440c682c90692 0x236c4a681e91096)) (q (w 0x24c43bb81d7114a 0x149c3584285845a 0x29822f0c5dd0bc6 0x229635087779556) (w 0xd242e684df1249 0x24344094285850a 0x1cc44a482851276 0x8b4498818d0592))) (q (q (w 0x21aa142c277129a 0x33244728285017a 0x20140df418d831a 0x190a142c1fb025e) (w 0x252413b894d031a 0x63611689310e62 0x2774116c22305e1 0x1b1c4a642778ef6)) (q (w 0x63433b85df0bc6 0x140469148db8692 0x19dc2ee85e30d62 0x24360c684e10692) (w 0x239448684fd1291 0xd245b5886b0076 0x1dec4d08bd6921b 0xd042808889071e)))) (q (q (q (w 0x178c64886b10bc2 0xd240c686770bba 0xe3c5258260929b 0xca44728b870446) (w 0xb1c0f4837d11f2 0x243449884a11096 0x25145b5864900fa 0x19dc32085dd0bbe)) (q (w 0x21ac46d8349031a 0x239407c8a268bbf 0x24ec5f488f90652 0x269c54989250b9a) (w 0xe3c3bc87811406 0xd0443588db03da 0x177435885011922 0xd240c686770bc6))) (q (q (w 0x24ea2eec5df0592 0x1de42e68a0317d2 0x25341c788f9124a 0x22241b681df0652) (w 0x9c42ee89310bc2 0xd0443588db04f6 0xd240c686771922 0x2392138c5df0592)) (q (w 0x25240c68cc91a06 0x9c62ef88db04e2 0x190a02ec05d07a1 0x63446d82710656) (w 0x9c626f8bd8831b 0x1afa13dc7850781 0x32a21a4c53b0c1e 0x16ba2eec3a90a0e)))))) (q (q (q (q (q (w 0xb0413045df95d6 0x1d4424045e1843e 0x8941d885a08903 0xf9c21085768bc7) (w 0x109c2bb460f88da 0xf9a1d3c46d074e 0x12742c4442780fa 0x1d4c11d8aac8c83)) (q (w 0x1a1c27386a08c87 0x212e1a086b88ea3 0x15da435c6851655 0xddc3ab48898a16) (w 0x8cc2d848db8702 0x2cac32a85aa91cb 0x2744bd48f98c0a 0xaa415685aa921b))) (q (q (w 0x249623083f6855b 0x88c2ca80cf04b9 0x24c61d4899e819f 0x18da49dc0fd1559) (w 0x24524a2c44d088a 0xad412849498da6 0xc940e6894d80b6 0x267e2938ac692bf)) (q (w 0x1a8a275c4eb0e21 0x1dc13049a98be6 0x29a634486a29497 0xbe2549caeb1611) (w 0xbe2563c223069a 0x26a256bc34b044e 0x94c5d149a986a6 0x2c16315889e84a7)))) (q (q (q (w 0x2dae2e5849b07e9 0x23ca5bac0850f7d 0xd1c5344b05960a 0x8e011802a970f) (w 0x2bba015c0ad00c9 0x2202032c5150a0e 0x1d4a5e0c91f0a4e 0x1c425fcc37506fe)) (q (w 0x16c1284337866e 0x24bc293888680b7 0x32460fd88728e23 0x2fac20184230c71) (w 0x32b657585aa9953 0x32fe32e82dd05b6 0x16c265bc217196d 0x2c144324ccd847a))) (q (q (w 0x334631182a6960b 0xb9a13ec18d04f9 0x63454142e7831a 0xd7e0c6835e9507) (w 0xd8214bc18d052d 0x6345d04361831a 0x460c680109743 0x6a00bc18d002d)) (q (w 0x634483401b831a 0xcce0c68332920f 0x10aa642c18d1909 0x6345de442b831a) (w 0x323e0c68c8e977b 0xcda0c6c18d16f9 0x2c1446f42df85be 0x2c16008880e866f))))) (q (q (q (q (w 0x2df643d862b10e5 0x1d5a671c2c90c71 0xa7c2ff4ce986f2 0x6cc65886b7087a) (w 0x4400d87c8853f 0x33ce00d87be9963 0x123c2418c8f0022 0xda4347829e99fb)) (q (w 0x6c00b87d6853f 0x5c5824d038022 0x1ac2691c01b1a3b 0x3e444a4d35885e) (w 0x2740214d3790aa 0x4400b8cf29a73 0xd0c1a5875699e7 0x219407c88de9a77))) (q (q (w 0x34fe2ca85a09a7b 0x350643680f911cd 0x2a9c42980fb10b5 0x27f464888829a87) (w 0x7cc0fc88349923 0x21cc0ff88369a8b 0x352623d8d479a8a 0x9f26a5c5e70b45)) (q (w 0x6cc0d680a102fa 0xdfc4e7417d9506 0x15d403389249a9b 0x5c00e492582ae) (w 0x21726a7c0110036 0x5ec0e44afb95f6 0x41408687f88393 0x1a1c2764d5190a6)))) (q (q (q (w 0x354e11382f089db 0x32c2618c4791861 0x143c4474cb1802e 0x49609281c89aab) (w 0x20320e4c3ab1859 0x1bd2616c137027a 0x348a6abc0eb01ee 0x16322a3c5470aa2)) (q (w 0x9f22a8c6df0912 0x3cc438458d9576 0x1e43d14abb911e 0x1b3c00247a38752) (w 0x35664c58b72800b 0xcfe13e8973067d 0x19ea0c0c18104f9 0x12842c8467b83de))) (q (q (w 0x298423a89ea9ab7 0x2dfe1b48b7e93d7 0x2c8a3bbc7770d49 0x164c2d74a7594ea) (w 0x143c0f389ea9abb 0x357e3c1880893d7 0x6a17dc11505f5 0x12fa6b0c51f0a4a)) (q (w 0x31e440749e793ce 0x35961008d639492 0x359e31c84470c69 0x21e2660ccc102a9) (w 0x149c0e14d698a4e 0x35b631082a69ad7 0x35be4998bb112a1 0x34724f3c3a913cd)))))))) (q (q (q (q (q (q (q (w 0x348a68ec51f1ac2 0x18e26b8c51d0a46 0x32ac3664d7388c2 0x26744004d75839a) (w 0x145428389ce9aef 0x7ac23d85769af3 0x35f65568bf89af7 0x35fe26089a30ad9)) (q (w 0x70a6c0c4950b21 0x1ffc31b41c38aa6 0x361600188ce9b07 0x33a26c3c2cd15c9) (w 0x23244964ce986e6 0x1ec41ca4d8991ea 0x3ec447469d8d3a 0x362e50182828f63))) (q (q (w 0xbd4330875d0762 0xb641118595070a 0x22045a988849b1b 0x25564aa82609b1f) (w 0x364647a8d2f11e1 0x2e625c8c07b1721 0x1d346c54d9388ee 0x88c2cf87e50fb6)) (q (w 0x2b0a6c5c2d90b2a 0x7ac35e4ac383d6 0x7261c981c883d7 0x1ed438087e11051) (w 0xadc1914d958f72 0x36663018c069b2f 0x20a617c871b1051 0x1ad201cc0391551)))) (q (q (q (w 0x17c2e14aa98d22 0x36763e7856c9b37 0x1bf43f685e30505 0x16543b5876d12c2) (w 0x1ef23b6c2d90446 0x367e00d8011002e 0x9f2580cb0105f1 0xb3c5944da18bf2)) (q (w 0x2a0c30f8afe9653 0x36963f08c869b47 0x2bfa6d3c7630bca 0x77c441463b8c76) (w 0x1a4429086b69b53 0xb7416d85de9b57 0x18426d6c65d0bbf 0x26ea35fc6bf06ee))) (q (q (w 0x121c0624daf8a4e 0x36ce3ff86349b63 0xb525b1cb63190d 0x36d606680c50562) (w 0x20142d981010fad 0x5b22d9c32b02d2 0x326a096c32b025a 0x2ed26dbc07703d2)) (q (w 0x36e64798bb58656 0x7fc5248b4902d9 0x2c560f68b149b77 0x1642485c42f1215) (w 0xd740204dbd8402 0x242e48586b08083 0xa2a6dfc2470649 0x2b62145c07d03be))))) (q (q (q (q (w 0x258c6714ad980de 0x2a7e54f8b6092c7 0xdec1bf839917f1 0x34b63038d2c8733) (w 0x34a26e0c1df144d 0x15544f14d29855e 0x2de63698b7893c7 0x2e326e1c6e1192d)) (q (w 0x1b0c07f4b8d872e 0x1c16361870481ff 0xd22666c6751999 0xd7c19f43498ce2) (w 0x368e3688da2867f 0x1a3231dc63f0c75 0x1534142463f8a32 0x1a3626f87a2850b))) (q (q (w 0x34b2185c5d50615 0x19c447c47a38bae 0xa0e111828291f3 0x1afa654c3931951) (w 0x31a45a146bf8ce2 0x34b61b486f69687 0x34ba654cbfd1951 0xea42614dc58dba)) (q (w 0x319c1b081149b8f 0x372e1da8cb09b93 0x36826e6c9a11b8d 0x2a0c35a86b90d26) (w 0x7a403c81569b43 0x36966d2876280f3 0xd043588da705f1 0x1a3c1118daf0a4e)))) (q (q (q (w 0x280c37e82829b4f 0x373e33383249b5f 0xc922c6cb9d0b19 0x120c0084b9d8466) (w 0x1c0c38f4dd1891e 0x185e3fd86168e07 0x214a3fdc54f0a65 0x21da6e9c1e703da)) (q (w 0x9826eac85901e6 0x21c0b34a9f953e 0x36c60588db09baf 0x3224349829d0461) (w 0x21ea118c6310d72 0x376646b863181f6 0x22126edc7b111d5 0x8c44ec4ddd81f6))) (q (q (w 0x298a118c3690a4e 0x149c43a81b30072 0xe611886df06d2 0x2c12118c6db18d9) (w 0x21d62a289070036 0xafe16282bf0eb1 0x88c4ee89611051 0x241e1a588da9053)) (q (w 0x2cca45acad71169 0x298e6d989d993ba 0x1cf4582c0490485 0xd0c1a582a90e9e) (w 0x283e1198a0e9667 0x236a1ffc26907fd 0x34ec45a4db3858a 0xd141a88756916b)))))) (q (q (q (q (q (w 0x36ce6d9838e868b 0x236c6d982631a75 0xbe4140838e84c7 0xb1c1304db38696) (w 0x34c669882609bbf 0x2f3e1c78377179d 0x27826f0c43d12f5 0x1d346984de39b46)) (q (w 0x7d40be4d318f06 0x379616e86f282fb 0x3126f3c46119c5 0x291417c4de9815a) (w 0xb641164a4584c2 0x37b6501802c9bd7 0x1922561c7291585 0x21ea6f7c5f9052a))) (q (q (w 0x8c5ff4df1869a 0x321c3f2874d0e02 0x8f416c82231b16 0x8c1b3822c8047) (w 0x2c040ab436785b2 0x1d7e3af83e49603 0x1bee10c86fb1189 0xfea462c2eb05f1)) (q (w 0x120c2c34d8b890a 0x272c51682609be7 0x153e2a78d6c9beb 0x33e3a6823d019d) (w 0x35b623684630805 0x30e61bc83451871 0x9f26efc07b1bbd 0x39417c42cf859e)))) (q (q (q (w 0xa5614a82d49bef 0x33a23e5c7cb115d 0x2d826fcc38f058a 0x2c3a6fdc075075a) (w 0x197c1164b0f80e2 0xd44160838e9bfb 0x124c2438a3e86a3 0x37e41bc8344890f)) (q (w 0x37e60ff883e868b 0x37fe24284910021 0x292a320c2030c81 0x80c01c4a4b8596) (w 0x380601189408073 0x321a701c68f06cd 0x25542ba496392c6 0x7bc163847700f6))) (q (q (w 0xd3413b838e92ab 0x2ddc609427783ce 0x1e443ff8a4107ba 0x1ba25bbc4750e8a) (w 0x2e7456946e99086 0x2e7616487250dfa 0x3052702c4570c4d 0x152c2684e078752)) (q (w 0x4d401d88689c13 0xca45d8892f12b6 0x250c66489469c17 0x21a41958a4d0d56) (w 0x23dc70588e301f2 0xb2431a4e0b9296 0x1754706c9d90ffe 0x31bc4a14e0f8bae))))) (q (q (q (q (w 0x197c4f44e119c1e 0x384e11183a90cc2 0x2632708ce111295 0x175c2ed85d50a1a) (w 0x385419989469c2b 0x29344a18475118e 0x2d4c49789230652 0x384447183291762)) (q (w 0x24e44a588f71c16 0x382e33286c8949b 0x20843874e118dae 0x17541118c690fc2) (w 0x1bbc4714e158bb6 0x1aac4a381351c2a 0x13744348e178656 0x2ec270cc94b11ee))) (q (q (w 0x387647b8e1b8656 0xf4416485cf1285 0x251c22b8a99067a 0x228c4da86cb03ae) (w 0x2e942688d1f0282 0x1b5c2a585db0baa 0x382a54cc32911c6 0x169454c86d70a96)) (q (w 0x24bc70e88691762 0x29344a588f71c32 0x1aac27e89469c33 0x17647094e1d9296) (w 0x17fa710c0f91c3f 0x287c08a829d0c76 0xa762598ba11632 0x24bc70e803b11c5)))) (q (q (q (w 0x1eaa259c94b1762 0x17fe00b80110036 0x202c2e78e0f1285 0x13f44a38e211246) (w 0x23dc19488e301f2 0x21a42598e191296 0x25262a589488c77 0x280c17986530b51)) (q (w 0xd3c41288190e02 0xca4471870f01f2 0x2e5c1dc8949128e 0x17642eb85db0baa) (w 0x2a625cbc8f7125e 0x1342266c5a5099a 0x152c2668a999c22 0x18ec4978b9711ee))) (q (q (w 0x29344a588690966 0x12ce47b894b1c2e 0x2ff2266c70f11c5 0x238a31dc9430592) (w 0xc8c11986ef1482 0x18ec404874d0592 0xcac09a8cd91286 0x24bc1118c488c77)) (q (w 0x16b42bf89430fd2 0xf4449c88050b9e 0xee422a85b90f56 0x2c9426984d509f6) (w 0x238c33682e90cfa 0x17642eb86ef063e 0x251c119832b026a 0x4d419583230c76))))))) (q (q (q (q (q (w 0x384c47144fb91ee 0x1eac2e78bc68c77 0x122405f83c31896 0x1764672863a949b) (w 0x1c4426f80f30dbe 0x159427d886911ee 0x23dc52685871246 0x298a31dc4890dbe)) (q (w 0x339447182c901f2 0x21a42eb85d50dba 0x23dc27d863b1286 0x312c5e387aa8c77) (w 0x238a388c0bf0786 0x29361a08a111c2a 0x250c33880530d46 0x17343d585cf1272))) (q (q (w 0x175405f84830e22 0x1c4662585d70bb6 0x86c1a08b1911c5 0x25b413086a30e1e) (w 0x18d440487ff0e9a 0x176c2ea807d0592 0x1c4449189470bae 0x7dc29846a3928e)) (q (w 0x163c2c383831146 0x1a8c4a184890dc2 0x21a431d840d080a 0x18ee47b84b309f6) (w 0x1a8e52d84df1619 0x248c1e38c271271 0x17662ec85d70d46 0x2064501881f0772)))) (q (q (q (w 0x207c50185d88d47 0xee45268c451032 0xe0c45145d9928e 0x176426b81410e23) (w 0xca435184cc8bb3 0x50c59a84d718ea 0x176c2ea85d90f56 0x13ec43489471896)) (q (w 0x17fa266c8f70966 0x17fa2ecc51d0a46 0x38433285db9a6a 0x12bc2ed45ff89a6) (w 0x1f43af45db8cca 0xee41f7892309be 0x17fc08b85db09a2 0x162c33c846103a2))) (q (q (w 0x13342ec86dd0b0e 0x133627d88690c76 0x12cc266854d0e21 0x21a401d892e899b) (w 0x176e52784c08bb3 0x238c07c8e1f1245 0x31a22ffc92309c2 0x175c1118993140a)) (q (w 0xf1c49c86710772 0x135c0a088a28c77 0x2492351c5350a7e 0x12a426e80f9014a) (w 0x20ac4d088310e52 0x542052c82f134e 0x45c388c4dd01f2 0x20c439480a509aa))))) (w 0x18ec35181ed1916 0x14b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,1842008535035191302),(2,140204712886460),(3,37783433305411993647448093),(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(17,59380540563509),(21,59847953106111429574983815),(22,13208332659427186745388),(24,846777897163235461),(28,9335065910729531097233),(29,12147499033),(30,11437661434118532382758),(31,7342691439533838475398),(32,9445881522748598829230),(39,13208400238163494363143),(41,14056950471052497879143),(45,126455515504783),(46,1035941177416278159),(50,14610384314611744227394),(60,10330573038178409807889),(74,127006949040225),(77,1153061707440685216),(82,497707208834974718102828654617),(85,2576168112700718175857000131002400),(90,113260906021007),(92,636378256962210218209528823940),(94,12282405017),(95,122059281064071),(96,109961767018568),(101,7674638256168252850309),(103,15976492714780099272757),(104,10404224882845128286229),(106,12544200349668402716691),(108,492749102924242514252317917318),(111,9445881507353287975057),(112,14899962006),(113,99516473909395),(115,17047142558),(119,12987070831177568092185),(127,15717068780756244143063044),(136,98966516727957),(137,98966516703367),(138,140204712763580),(145,19949268407121976427069444),(146,8191075032089131950227),(149,5866771764703707332743),(150,824246703410585736),(190,626464157218677831915835392145),(192,6420241645857810899091),(193,195719646969909),(194,202317723713616),(196,1139548159779184797),(197,4169459615997574643780),(198,1013429776952729733),(202,138549069316151),(204,16980517096),(205,2793753),(207,9445746397715132317841),(208,72845344589573134576918664),(216,67405731857672160349945996),(219,1153061709319610556),(222,1153060608667254963),(223,1040453570586132612),(224,14093884498194169970782),(225,9445881507354093281437),(226,72845455265533977341075596),(227,100067236438167),(228,32039854985041848588976134),(231,6789217058628868120709),(234,84628054139606348930883592),(242,106389051217826614903808017),(245,10330613578821393350673),(260,14094316844858177626215),(261,127007083143315),(262,140203303641272),(263,9445818456955283562641),(264,1148548761762971798),(277,1148550411634589793),(278,169328817643570),(279,12081004709),(280,16980517095),(288,93696104915636158038458375),(289,10847144912193109417990),(294,38388006967749042118574128),(295,126456052433063),(296,126455515504774),(297,13208400242012120817701),(300,16846143638),(305,122113314269304002955354144),(306,115462009970841),(308,1806001728584532012),(312,27807987382033601137901576),(314,103915929854108),(315,436878304268910621),(317,1787985132394176518),(318,102266259734690),(321,108209781791901948936863748),(322,8523409173135913902233),(323,195719646912557),(324,110025384225219668114767940),(325,26599061526398971305730068),(328,130870204740245898366582796),(329,122408425186410819356295234),(330,131954080358574),(331,77380550699847784446165196),(332,828761849185280148),(333,1144045712428351662),(334,77380661434325732129415330),(335,77078356043825341483163796),(336,32644613087790338870378504),(339,1148557009174143198),(342,1612353544697692207),(350,209460992016416),(351,1842034377115516977),(353,1441184869127495697),(359,8892168410377017901201),(367,15237542083521692524599),(369,594281344819665938696702656648),(371,1040432681274671254),(373,2924853),(379,15643401961846073491485),(381,1148557009308057772),(382,463909248217513992),(383,12685090981),(385,623978001639660807331530440857),(389,34156176199688194714189870),(391,9445872508950931800237),(392,131951999451191),(394,7416419867933875028103),(409,1148557005482795170),(410,195719647010852),(411,8264573720276410548248),(413,13134644798061164396605),(414,17114661089),(415,77075699505508196780597405),(418,122113314206249756458745885),(420,14093884496543895789647),(424,175924880605213),(429,4612235511464171249693),(430,140754603188431),(431,851279847053607069),(432,1139514621721690274),(435,93096733982840337333674037),(439,15570739353),(450,1337638915230064693),(456,80273342496835),(458,1612358493171146819),(460,3911169134980290043910),(461,887298196832829572),(462,896305396087570564),(463,950348591616016516),(464,124804368744580),(467,881519697059315579090157248544),(474,9445872500153832145056),(475,17114734824),(479,1468216364308684806),(480,1468229558850871302),(486,122059683471495),(488,1035941177416278150),(495,14899961991),(496,13245334269153927553118),(511,38085074288842913716994078),(513,15053020595190753755202),(515,923326993851793540),(517,932334193106534532),(519,29319919527920163138961440),(520,986377388634980484),(521,552155413660617335547216920608),(522,119860593524899),(526,14094557334),(527,119688342092277903713206338),(531,12101460473106039078937),(533,127008761258166),(540,7416307274094698725521),(549,196819494232119),(569,1144046262788169902),(576,2271892347914856037619194541916176),(579,9371927889075674161278),(601,8456593462),(612,1837524728295251974),(613,127555564109976),(614,15100370998),(629,124825944748215754623172658),(630,126035128804232467466305562),(636,139654083772447),(637,10268532790),(638,68725986730009),(639,15237542086271545425958),(662,871608923153180823623779778592),(663,138553499295900),(665,9445746397715132653728),(668,1603350193397932105),(672,7261974183562067068803485467795488),(675,8302039248048468779060),(679,1148557008704381135),(680,76473450434700800018735264),(706,833265996823011353),(710,549697367230418014353709252753),(715,1884387),(716,5192923331761277016428560355983380),(729,569513173345939554809632964710),(733,101715094265908),(734,1013430876397371551),(745,1616862093603905639),(748,123157450260587),(749,102770058275972433190494228),(750,1531292598890332233),(751,487303957693912170445113044266919074824196),(752,19864592392),(753,23891558405),(760,1468216364308684839),(762,1153045214430617760),(766,12544222867670365216836),(767,900818888702042137),(768,100067437764742),(775,871608923153180822524267855880),(776,314470321470415540720478142508),(777,1139534965237235890),(778,13503584177088541343790),(779,311994441502579288907440308268),(781,1531277205727543364),(787,1080995317645164718),(788,1144046262788145326),(789,100617461948569),(792,819740897712709653),(799,4612082368183368130580),(800,8302034753246343700625),(801,2150098843603716468584701136879620),(802,15827450544176243048456),(806,53174312725013603862994049607858200636),(816,3615868112362147184660),(825,163284725284900),(829,12986944727638820331537),(838,563012080727433233),(843,13208400238163494838351),(844,1157563659545469103),(846,4685981958110873935925),(851,114852565035847540839776276),(853,17114833080),(854,106389051190798420002734111),(855,17114554566),(862,10330573015638421438481),(863,7748194942240954539450896461873196),(864,139648581206044),(865,548888),(882,1751936540138848260),(883,138551887888453),(884,306277763567190048),(885,3481969),(886,1531274456746631173),(887,12282405014),(888,1751958533056086060),(889,1823994134176776196),(890,1842008532686258180),(891,846777897163399315),(892,15385147558008749203476),(893,140203907113062),(894,3481897),(895,29319919527920164615225364),(896,3547445),(897,10367601624420723245078),(898,21761550277852453192908804),(899,3350793),(902,3318029),(903,1711436586065690677),(904,10330613559580409667606),(905,1076486768202145926),(906,1148550411231920335),(907,3547409),(908,828761847977156755),(909,1153060607592603709),(910,1076488417469587590),(913,3449113),(915,3514649),(916,3547417),(917,15235530950),(919,3318043),(920,16980385976),(922,3514653),(923,3547421),(925,3318049),(927,9334867750697129189524),(931,10957762314144546209800),(932,68727060471846),(934,3547433),(935,1769972931565568044),(936,1711436585126060123),(937,1783483730447679532),(938,14499618272979467206722),(939,1819512527466643500),(940,1842030525603495980),(941,14942340130748496445506),(944,1441220603456757785),(947,7416419879479216906373),(948,62870636653085369849487502),(950,170980970782773),(951,633901773527655894705226621076),(952,9335178533710866424028),(955,37783433282890696573395004),(961,3547457),(962,3252551),(964,3318087),(965,3318097),(969,3023177),(970,1950087779065298969),(971,2941257),(973,12987070831177568550941),(974,6789217068524942598292),(975,279807697917618074278758318112),(976,3318105),(977,279808000370424893023302664236),(978,117269346642315638051766288),(979,37782916805584028181168148),(980,4612172457769242689556),(981,80273342496875),(984,1144000075715223573),(985,141304357945456),(987,1932094823180304404),(990,900800198816596040),(991,1134987379439861884),(992,1143994578694602878),(994,311992929939422357805041467422),(995,1080944183911415920),(996,819735405523927094),(997,103366442377268),(1002,486442639047311396),(1003,1035908187637710950),(1006,141295700902000),(1007,3449189),(1008,3481957),(1011,4353927053982870929446),(1013,3449191),(1014,3481959),(1017,1143998428126150782),(1020,684627416702812184),(1021,9445881507353221210272),(1025,279807093454708266964170965024),(1026,828750302635278469),(1029,17114833128),(1030,1008886589873487968),(1031,810728206269186100),(1032,657604719426961424),(1033,4686036006804966998054),(1034,950360688592978068),(1035,6752192951796724375576),(1037,633902378359536630985406341254),(1038,945882303675396956763875295262),(1043,12544222867670365020189),(1044,15385737618081358192660),(1052,16980443361),(1053,195720318058549),(1056,828762947018891399),(1057,229252738285621),(1061,1153060608667254845),(1067,8301958157414907936913),(1071,229256563720269),(1072,138548934582325),(1077,14093884498193834369118),(1082,77077323039681759478710324),(1087,51177427936563469212387987540404125700),(1092,12986944725439260237856),(1096,1657386792662081609),(1100,9371954918370355814558),(1101,711649014467035166),(1106,37783433354950490037305417),(1110,126457260195987),(1112,12987016787981637361696),(1114,1000348642941704598906921451526),(1116,6789217068524472811668),(1117,180325276262425),(1119,1711563579859804237),(1121,1044945627757322376),(1122,1607818055877165076),(1124,139103321907353),(1125,13288775827),(1127,15053020599040051101762),(1129,195719982514229),(1133,222109872504876),(1138,13208620922792378687558),(1142,101167351906451),(1143,562979093700935709),(1148,115465624213973144219402278),(1153,32644613087794187362418756),(1155,1819524075560083509),(1157,9445872513900076564689),(1158,4462669903023358581927225664348293),(1159,1657393389932978193),(1160,7220780482351403536133221339480100),(1162,140754603188446),(1164,8855473082259450224692),(1166,139651399532613),(1176,195718640377892),(1181,14647012061239258005510),(1186,1657386791655301168),(1188,17114833121),(1190,15436406927),(1194,3579091737048036704273),(1195,2892057),(1196,1035941177416278153),(1197,101167352160406),(1198,114860497212369227316133956),(1199,69521425806466503668916374),(1200,3416421),(1201,508966138433634340),(1202,1387141674538803225),(1203,1387141674270367769),(1204,140201827098822),(1205,3383607),(1206,3416445),(1207,309517654397557393561750044704),(1208,38388006945224996063739936),(1209,1148555905367113890),(1210,26598581857001062967459860),(1211,1153061708313116883),(1212,122059683520647),(1213,544759509646406076895413289100),(1214,8302039248048467902494),(1215,1153061709319864540),(1216,140201826705561),(1217,3383679),(1218,3137917),(1219,123708951306390),(1220,1261023840260243464),(1221,3121521),(1222,37783433377478385121067088),(1223,140204713017564),(1224,8707854093673433104436),(1225,1612353545167495238),(1226,2531613),(1227,3121473),(1228,1008916274136948761),(1229,8264708866751494619208),(1230,3449141),(1231,77380587521246997182128276),(1232,3416405),(1233,2892117),(1234,1866130252360779871084523250941964),(1235,3514721),(1236,208915598884909),(1237,2629941),(1238,127007687516310),(1239,3449173),(1240,227805752716839498075793948684),(1241,123709152288918),(1242,17114833118),(1243,123708548309127),(1244,140201222725767),(1245,1148557008301686972),(1246,1044962122310688903),(1247,175925887238161),(1248,140753663238328),(1249,139650191573023),(1250,27808540847406207207653396),(1251,562998335490113565),(1252,3023207),(1253,16107307057),(1254,1607847196626649136),(1255,262470492037476332793191841836),(1256,9334881264245931221125),(1257,905332937381265540),(1258,15348127969073642995744),(1259,17047142431),(1260,229255422582804),(1261,15385147558008279416877),(1262,3416373),(1263,9445872508950931939516),(1264,9445872508949925167261),(1265,140202431004822),(1266,26599393603823845285068820),(1267,3984938123268186587209),(1268,3615958200298821156884),(1269,4169401058206228750365),(1270,115462211100807),(1271,101713348821016),(1272,2941237),(1273,29319845722925072281501716),(1274,122059885043865),(1275,3514709),(1276,1134990675491397656),(1277,13289021590),(1278,725165861937872926),(1279,140204713033950),(1280,123708346982550),(1281,3383655),(1283,950360688727212182),(1284,13171506750016075644966),(1285,139103322202266),(1286,9445872500154973159629),(1287,828762946816860199),(1288,103366375415941),(1289,1531272256381411348),(1290,1153045213624926301),(1291,9445881507353287975065),(1292,17181352089),(1293,84122774044702),(1294,101167352012953),(1295,140204713017532),(1296,37783433282875301464260644),(1297,3121509),(1298,37783433282875301464145940),(1299,508939746798731284),(1300,1144046262788087982),(1301,846776247694598292),(1302,109961364504585),(1303,1135017065582436441),(1304,900818888030887988),(1305,900803494868099096),(1306,100617260621977),(1307,98966516506685),(1308,684629610356703256),(1309,101708449873944),(1310,900819987542515766),(1311,1144034165945630846),(1312,162731278073894),(1313,1387137825643986969),(1314,2213848006016091979784),(1315,508939746798878758),(1316,7416419867934143488133),(1317,1333127614524760081),(1319,1387154318989631508),(1320,1657393389933035568),(1321,1148555359436914863),(1322,86871619936289),(1323,891813893571395737),(1324,86871620182040),(1325,3449161),(1326,240188780625112002195844497416),(1327,240188176162202194881391362056),(1328,1531274456747098185),(1329,4169459615994554482708),(1330,633901773527633376707089768596),(1331,115462211297415),(1332,1711436585125773371),(1333,309521885637935054162676383776),(1334,3449129),(1335,114861087508182335874367524),(1336,100617461989524),(1337,4612172463818167255076),(1338,114861087508182335874629700),(1339,66796398466927603308724232),(1340,100065759715352),(1341,139102919057565),(1342,1477229061658452038),(1343,17114734793),(1344,101717040627765),(1345,1139514621251829917),(1346,1873545828867055686),(1347,195720318181444),(1348,1878060424416133188),(1349,9445818456959444811983),(1350,101167351931027),(1351,631419243840446821342454792354),(1352,1080963974516547638),(1353,49183728018801520539785917897690464260),(1354,10330573028283274960903),(1355,1445724208050831420),(1356,140202833854662),(1357,1711436586065731629),(1358,3514697),(1359,279803768576577354016984694792),(1360,34155733468820477919412232),(1361,15975276702193544232968),(1362,109963377885256),(1363,98966515687445),(1364,1153060607593504956),(1365,3121493),(1366,1787965337157812228),(1367,169328817643540),(1368,563000536862203924),(1369,563000536862203929),(1370,15348087403687419478024),(1371,1531274456746844180),(1372,1080995317846433966),(1373,1144000077460652053),(1374,1080973870121197640),(1375,905324692453376135),(1376,26599061472350278420471828),(1377,15975317265376516161553),(1378,10067107923),(1379,169328347684884),(1380,10330573038178879610902),(1381,12101460469257547055129),(1382,1004412676522704926),(1383,109963242938420),(1384,109963377156150),(1385,1333105625097617433),(1386,1130504673687797908),(1387,169328347815956),(1388,99136086609457797950652423),(1389,240188176162202194881257144328),(1390,1153061709118554337),(1391,10330793722806957973524),(1392,3394597266464088203284),(1393,12581075815173995397145),(1394,13577312604388260708369),(1395,37783433354950490037305364),(1396,63778253305456582278062212),(1397,262474420603587145679784525828),(1398,1035943376439132294),(1399,14610298737421724516418),(1400,1445724207111176252),(1401,15570755765),(1402,77380144799411770892746909),(1403,15385147558010628374588),(1404,140203705458783),(1405,819740904289386517),(1406,240188176162202194881391656992),(1407,140754603188462),(1408,217895582757038166813528195080),(1409,11400484171913575432200),(1410,10847144912193109417993),(1411,3481929),(1412,162735304646694),(1413,819740900598718518),(1415,10330573027183763333125),(1416,1711436584052031539),(1417,101167351906355),(1418,34155733468820477919305748),(1419,900799097895395409),(1421,26598139090107297664516104),(1422,39881383643390443131807643919503704200),(1423,11843246595068828188704),(1424,139650056773684),(1425,1711436586065731676),(1426,15570755737),(1427,1139543210634682525),(1428,72845455265533977341075592),(1429,14093884496544566927454),(1430,8486331036855090684057),(1431,14093884491595489370191),(1432,2150128559605231334346751075393563),(1433,32040297630327977518882825),(1435,4686036006802953830436),(1436,123709152682182),(1437,15101288646),(1438,14899290247),(1439,13289054355),(1440,13135613052737917583380),(1441,7220817622970876512676089870794788),(1442,16846143623),(1443,1153061709118447775),(1444,6752319063033396625460),(1445,1153045213624926367),(1446,828761847171096613),(1447,4169450597801525805073),(1448,100617461899414),(1449,15503794360),(1450,169881795051556),(1451,292188005484523999757662027814),(1452,116010826260630),(1453,122059079540889),(1454,828754151395762311),(1455,101167352135833),(1456,99136086609457797950636040),(1457,4169459615997909925924),(1458,9445872500153832251552),(1459,127008694296777),(1460,1153054010859184288),(1461,8892371098750475092164),(1462,828749752879423623),(1463,9445746390018416705693),(1464,1153045214363123869),(1465,1711436586065731644),(1466,76169742915970285777748092),(1467,69124541577017122417326603681814454320),(1468,1148557009375469775),(1469,70428452334171292339421334),(1470,6678424000340991131676),(1471,9334881263145278742681),(1472,1040432681274720431),(1473,195726290993188),(1474,195726291034148),(1475,208915598770235),(1476,29319845722925072617046036),(1477,37783433377477284535599152),(1478,3911083585281550499844),(1479,140754603065571),(1480,12101573067494769852433),(1481,841831266642875643816595996676),(1482,38388006967749041380261936),(1484,12101460473106039078929),(1485,8523224525002509566087),(1486,84933791137981881846931481),(1487,1135011021691650204),(1489,1612353545167495206),(1490,140202833756310),(1491,101167351906343),(1492,13577375657532561612848),(1493,1445724208050872380),(1494,2213848007116409045024),(1495,1711437685778513980),(1496,17114603704),(1497,16175079608),(1498,824246703410585748),(1499,1135007172124975158),(1500,9445881516150320627874),(1501,1135033560404377661),(1502,631422264494694302494345109649),(1503,8302034753246612496544),(1504,9335047906772287815708),(1505,6789090952341408063621),(1506,7674638256168252833801),(1507,1044949476249747589),(1508,563012082338332704),(1509,66497856883338167377436820),(1510,1878069771338743844),(1511,14906410433264178659360),(1512,14647012062339038109700),(1513,119996218169786276178550809),(1514,27808540784355812424466452),(1515,1531274455740031001),(1516,27808540784355812424450056),(1517,122059884126231),(1518,828750302635262087),(1519,828750303037956244),(1520,1143994578694602807),(1521,126037453499358649667747908),(1522,108203214751035349178564615),(1523,9298059812248247607377),(1524,1612358493171146807),(1525,123314603042287727034376258),(1526,828761849185075332),(1527,16845947030),(1528,62870636653085369849487496),(1529,12986944727089064181791),(1530,1126024166623297687),(1531,130869466847964950975160328),(1532,217710416199711),(1533,175929444237344),(1534,202317723689008),(1535,169328347856916),(1536,13614228611633731125286),(1537,1135007168165814326),(1538,101167352160415),(1539,1071984270166999137),(1540,52896666541324006669254792),(1541,127007687098503),(1542,12987079838376621965344),(1543,140754603188383),(1544,10330573015638824132627),(1545,13577312605487772540976),(1546,15385147569556104609860),(1547,307042983687519092713074475045),(1548,194067023839240),(1549,140201827025055),(1550,1008926177124515936),(1551,1612353544697462839),(1552,1603350194404778052),(1553,140201827098825),(1554,1044962121103253700),(1556,1612358493171146822),(1557,15938423779432348647456),(1558,8264965591174996852832),(1559,99136086568917154631196689),(1560,1657386792661884945),(1561,1144046262788145329),(1562,12282404999),(1563,9335047910074916995096),(1564,14906410421715883786269),(1565,1022632168554671294810721402902),(1566,896302094599389212),(1567,13135613063734040756244),(1568,314474553264276597673174958112),(1569,12987070831177165832224),(1571,1711437685778686012),(1572,1878069771674329124),(1573,14899667091),(1574,229255422951492),(1575,139654083772471),(1576,208915598762076),(1577,113812742332566),(1578,208915598639163),(1579,1153061707440685264),(1580,14020966716625668907040),(1581,307042983687519092713074475052),(1582,195720317673477),(1583,126454441230391),(1584,940927526516756041472816939028),(1585,169328347856925),(1586,1148557009375576286),(1587,981897982155882520),(1589,140204713058526),(1590,17181843687),(1591,17114734823),(1592,162730942341125),(1593,162731278073864),(1594,999900284628287638),(1595,1261056276323049477),(1596,828750302635253896),(1597,1531277205794529300),(1598,140754603163807),(1599,1135029710100594718),(1600,195720318345284),(1601,108207051885482860851552294),(1602,8043699260975622668420),(1603,195720318345252),(1604,77380587498732848476881044),(1606,1004402780917907486),(1607,1013429776953188487),(1608,725163659088871452),(1609,7748752016770491319457928652120096),(1610,14021128846213328175164),(1611,9445818456959444656288),(1612,154484605239304),(1613,26598139081100098409758728),(1614,7748752016770343659936946055667744),(1615,100617260679327),(1616,10067107911),(1617,14898749463),(1618,1080983771162443888),(1619,16175136993),(1620,1010270297401675909507230244912),(1621,131957436235919),(1622,487303957775049238012145730433519987081220),(1623,72845418376549429549342860),(1624,981897982156128310),(1625,1612345298024710199),(1626,572019281995685941),(1627,12349530275),(1628,270246217769156616),(1629,1333091880531075089),(1630,196819964190775),(1631,59485346408087065186885385774189346820),(1632,217901628124150118095859662856),(1633,463908148705787912),(1634,209464213651524),(1635,1531339877957435460),(1636,8389533749),(1637,999908529421934727),(1638,1612349146650951735),(1639,1085494517749588104),(1640,9408979015306290380975),(1641,279807093454717276362448961568),(1642,8560226111637156855941),(1643,633902378027445679919516106909),(1644,16980517048),(1645,9372080983420290474079),(1646,1842030525804879918),(1647,1044947826981871749),(1648,8560329705973257519238),(1649,202317723697232),(1650,17181368501),(1651,436886549196644374),(1652,222108462800940),(1653,9371954915621844795542),(1654,8191300224714951295122),(1655,1085498917473804422),(1656,4612172457768705720352),(1657,1135026966690889852),(1658,1711436585126035547),(1659,10330613578821393367060),(1660,8892375589155761168519),(1661,1589821251902799892),(1662,9298172442926567202940),(1663,1044949476451098822),(1664,1531277204183556121),(1665,1035947774888738918),(1666,8560226109437932413073),(1667,4462669916623847844076646281920645),(1668,9445818456959444811977),(1669,262474420603564631530274086916),(1670,195719982555189),(1671,1153061708313141455),(1672,1153061708514468047),(1673,17181368473),(1674,1333105625097601049),(1675,1387141674136125469),(1676,1044962120633450632),(1677,1153061708514320543),(1678,68010231742057156204273716),(1679,14899888263),(1680,208915598770267),(1681,981897982156111924),(1682,23891304501),(1683,569515894277764060750277689492),(1684,126455716831369),(1685,1035941177416278183),(1686,1139511872942481555),(1687,17181761737),(1688,15975119085003149058056),(1689,227056533954615),(1691,810734804546076693),(1692,59243416400319521383055493),(1693,1819512527668027438),(1694,1008905282778824725),(1695,195719982514212),(1696,1080962876816883733),(1697,98966516727829),(1698,725166961448943632),(1699,725163654659670032),(1700,48664909452135469047595036),(1701,1603350194404491300),(1702,262470492037476332793191825439),(1703,981897982155915292),(1704,6678405983748827086872),(1705,1387141674136125485),(1706,1144000075715584093),(1707,1842008533156143110),(1708,1661896990164656188),(1709,9445818456959310102673),(1710,13208891138769550884902),(1711,3023169),(1712,1013431426018943123),(1713,4077219946676008323065723569094708),(1714,4564039868334647805547381726953524),(1715,1657386792527716400),(1716,9335065932721306370076),(1717,9445872500154972758173),(1718,123314344747334449559576642),(1719,1080965074095308896),(1720,9335065932723052249140),(1721,1657439569421631536),(1722,631424986754742959873381884054),(1723,3023157),(1724,309517049787010571166598676524),(1725,106389641527147773028409361),(1726,32038969388180830033068036),(1727,29319919527920164615618580),(1728,9445818456959310471328),(1729,1873559574775726128),(1730,262472608211071987804453117958),(1731,1657386792527863825),(1732,9335088413330813747254),(1733,8892375592454497812616),(1734,572013781216305172),(1735,828748100188831772),(1736,1153021567010668598),(1737,12101501009900731924497),(1738,187473980727316),(1739,1076461478293659798),(1740,1044962122310475873),(1741,8560329705973257265287),(1742,15348127970173423124560),(1743,981897982156275784),(1744,77380587593326032367927453),(1745,9408979020801432109213),(1746,169881795092516),(1747,633902378470181030890006028308),(1748,1008892084880678937),(1749,1139540462795194525),(1750,59485346398182636960752523738284916740),(1751,128463605808560235648270340),(1752,62569327476838052316414088),(1753,11807303344999421444116),(1754,72543223797119520225722504),(1755,3246843149547882053649),(1756,67705749572679284164395062),(1757,4077219947583440557539644436185140),(1758,9445746396615687774361),(1759,1040432131183337622),(1760,4169234405775005392916),(1761,1085491220154228896),(1762,139103724904649),(1763,1531272257321115668),(1764,5172640912485112403328507330101272),(1765,5192923324204827092533513274261558),(1766,1878049428628643860),(1767,138000991568022),(1768,1013429776953188485),(1769,85772108308513),(1770,89620667891733),(1771,5903647236803349586053),(1772,819754098697355285),(1773,1144013271868620821),(1774,1035913683047718933),(1775,162732620152849),(1776,4807475835576752512526777442271378),(1777,77380661434357069687046301),(1778,14942159966420623998980),(1779,202324166189164),(1780,62870046294216368882516103),(1781,169328817659957),(1782,15237474507535237423148),(1783,77380587593335930254500013),(1784,819740898182479925),(1785,9445746397716005118153),(1786,10921553465507987980324),(1787,1387190602873348132),(1788,6715340008692214317072),(1789,12101573072443578851333),(1790,169330361204789),(1791,1085487370991116421),(1792,9371981886635228192821),(1793,93096733991849185855856693),(1794,1080995317645107374),(1795,15385147569556104609865),(1796,140202833756358),(1797,140754602934483),(1798,508967238280585236),(1801,441401146893312020),(1805,140202833535129)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751070 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x251c1188e0d1285 0x19c449c80f909fa 0x176447185ff014a 0x13ec43484cd125e) (w 0x17542eb88f70966 0x12ce2e685be814b 0x15ca266c3831151 0x8d432144fb8a7a)) (q (w 0x24d4370894e8bab 0x17fe66489328bb3 0x33244a8463b926a 0x1a8e16482768c87) (w 0x22aa3afc37b10e5 0x10a404c482f86f6 0x24962f386348853 0x37419c819d030d))) (q (q (w 0x1a4407086b50376 0x61e505851d0b16 0x20da0cecacf187d 0xc920ddc1e903ae) (w 0xf0c268406380c6 0x28162a48df28673 0x3202505c9611901 0x2d545ff4a4d8752)) (q (w 0xce62a48338961b 0x2fc6258bc7073d 0x152424183c30672 0x130c2f28a86817f) (w 0x2c664d089610d72 0x26844b088290339 0x14ce2a48532833b 0x2daa0eac07703a9)))) (q (q (q (w 0x3294681839b190a 0x2cd600b801b0022 0x2d56227801707a1 0x61a0cfc549033d) (w 0x15340a24b6b8a86 0x13dc2b14b9789aa 0x131a27bc4d709aa 0x1ca407b8157004e)) (q (w 0x2e863e789a10fb2 0xe6e0a1813b0735 0x309e62c8c550ea5 0x1f1261fcbfd1285) (w 0x15d42bb894509ce 0x55c0238b9289cf 0x167a376c6ed02a2 0x20b44b087eb04a6))) (q (q (w 0x21ac302824d1056 0x2372126c5e70b2a 0x354a129c83d011a 0x9c5c6435786ae) (w 0x55c26384c1008e 0x19b4268482b82a2 0xe741cf84d0928b 0x31a60fe820e988b)) (q (w 0x1342645c6e118d9 0x702677c67919de 0x300460941c19b32 0x34d60f489be9803) (w 0x354e567842711b9 0x3666709865b1b8d 0xf1c10a82190b85 0x156c2aa8d229be7))))) (q (q (q (q (w 0x383e28f84149c1b 0x2e343c382df0e9d 0xdf43e44e11877e 0x3c00a8a1d1c2b) (w 0xcac70a4e178032 0x3c00c8e159c2e 0x33244684e17802a 0x380a70cc8cd1016)) (q (w 0x1d243a288d113ba 0xb2470c86771482 0x29fc3eb88cd047a 0xcac215880f0f92) (w 0x3c00c8219065a 0x9b41814749802a 0xc0e13c8213042e 0xc0c701ccc9101d))) (q (q (w 0x1aac53f88d1119a 0x5400780190e92 0x1d2470b88d48e93 0x385670a88d48e93) (w 0x1b3c2e785cd0081 0x1b544e04e179016 0x386666488cc9383 0x88c11682eb0669)) (q (w 0xd3c70c86fb0b2a 0x1f24468880f05b2 0x1ef450e86ab0606 0x6400a800f0e92) (w 0xc0e38e84d685d7 0x202c2af812f13fe 0x28761bd889a8df7 0xcac3e487490df6)))) (q (q (q (w 0x6400a800f05d6 0x199418186c48df7 0x224c50d89810abe 0xcac3e4867706f6) (w 0xc0e00c8015001e 0x234418183b71c31 0xbac196880f0df6 0x1d2400a800f0032)) (q (w 0x5400780191c2a 0xc0e367804085d7 0x383a175c2eb10b1 0x1bc5c646fb8a4a) (w 0xa9e2a582a68e93 0x1a5c707c3bb07b9 0x2efe2928bbe9c2b 0x73422c845d0421))) (q (q (w 0x24ee076893a8423 0x136270ec3f307a1 0x1b2c332861d07a2 0x113c1e84e1f8d92) (w 0xd041a787ca9c43 0x388e01d88ae8f97 0x224a70cc2eb1c32 0xdf41c187c9193e)) (q (w 0x5400782170032 0x89c1cc4e25842a 0x2c545608c9b00a2 0x226c07c807d0592) (w 0xc941948141101e 0x3c10b8019196e 0x7b44638215002a 0x3864468439985d6)))))) (q (q (q (q (q (w 0xdec449855f136a 0x389446a83990f92 0x5400780190c5a 0x234427e82ea8733) (w 0x18b471288d50606 0xe6613983990b4a 0x1f64404860f09cd 0x1f41648bf70f32)) (q (w 0x11d446388b706f6 0x139e71282eb03da 0x139c3e48329196d 0x3c00c8399115e) (w 0x381c6ce4399802a 0x15b2273c4750a1a 0x3e46cc460f99f6 0xe942f6895c9583))) (q (q (w 0xe6427082ea92bb 0x375439f88ae8733 0x84c10b80e501f2 0x17c42d4473f828e) (w 0x141467a45f18b56 0x7b41648c9a97ef 0x1d746d78762996f 0x17346f94cf585b2)) (q (w 0x7b45e488d099f7 0x36741a78e229b3b 0xc0c46a4d9d91a2 0x22f26d7c27306fa) (w 0x23521ccc39919f6 0xe6418188bd9c4a 0xbac139862d1b3a 0x2b0626f8ac08733)))) (q (q (q (w 0x17042e1833d1451 0x9cc10c82150c5a 0x162a514c3991182 0x152c3654cfb885a) (w 0x196c6e64d9d8dae 0x137c56582a10f22 0xd0418480e50752 0xbac03e8213042e)) (q (w 0x23046ce88bc9b9b 0x28a42e6871d0732 0x1cfc4e24d9d802a 0x12a428081d109be) (w 0x13442c3858f022e 0x18a4239854909ae 0xbac36e894904e6 0x271610a82190b8e))) (q (q (w 0x162c2c8854b08e5 0x224c0fb887688e7 0x7441c7837b06aa 0x3941ea815290ef) (w 0x19541848bd10b3a 0x2c8c1a08dcd0ea6 0x11cc28086a918aa 0x33943e4823510ee)) (q (w 0x9cc10982170c5a 0xe6446088c7116e 0x1e0c66488af0bce 0x1ffc4b689610e52) (w 0x1d342f08c7115a6 0xb2430189251012 0x1f400a800f0032 0x1b5c45e423585d6))))) (q (q (q (q (w 0x171c4e288d1046a 0x28a42e687bd1b3a 0x230410c82150c5a 0x5400780190732) (w 0x2dcc4c58924842b 0x154c50e42198592 0x5400780190b0e 0x9ce34a86c8846b)) (q (w 0x120c20a84738a8a 0xcf411a85d1091e 0x43c18442358dae 0x85c00c826d06e2) (w 0x51c13c8213001e 0x343c37d421385d6 0x180c46a86d7046a 0x19d411e8b571026))) (q (q (w 0x18b419487c90592 0x1f5c2ca83991182 0x540078019042a 0x356431a42178bce) (w 0x8d62f386050d0a 0x8d21b8cbb11181 0x1f2c1b888d50592 0x1f5c1cc8213042e)) (q (w 0x540078019042a 0x644688e0311a2 0x22f2109c015001e 0x9e4136836d1b4e) (w 0x230436e82150fae 0x84c175873f0732 0x640078015101e 0x85c17d88bc842f)))) (q (q (q (w 0x85e109826d0c5a 0x85c6728daf0f91 0x18b410a82130dba 0x230400a800f0032) (w 0x7a435e42138732 0x85e0a0858c842b 0x1352136c12f1401 0x141c35242798282)) (q (w 0xe7c1ce8e0885f7 0xb8405c436d8426 0x13f43fc40b999ca 0xe6626d84e686e3) (w 0x84c273c55f1889 0x1a8235ec37b1136 0x2e43e446fb8bda 0x84c1cf839d0d7a))) (q (q (w 0x135409a83708173 0xdb460e839f073a 0x84c20884070816 0x226a05cc0b9101e) (w 0x2e43e4837b09ce 0x26d43df40b98426 0xc5c355436d8172 0xdb42af81450cde)) (q (w 0x1a3c109839f0742 0x13540a380b90f7e 0x516109839f073a 0x344c44d837b0f91) (w 0x2e43df86cf181e 0x2e40a287f88173 0x1f041c1889a8173 0xe7c1ce82790172))))))) (q (q (q (q (q (q (w 0x2e45f041458426 0x257205cc1450f92 0x3dc37941458a2a 0x153444d427981d6) (w 0x16fc15b862886db 0x17342e143718b86 0xe84119823d0fae 0x11d47038a8489cf)) (q (w 0x170e2a18d1e8b7f 0x279a35ec6d3030d 0x1a8439fc6570caa 0x318c07d8a128f97) (w 0xab2409c9a113ba 0x1b5c0e148778b2a 0x329400880b8916f 0x123c647801b117b))) (q (q (w 0x17d42c88545118f 0x37a24aec6d70b16 0x25b4354498b8106 0x1aa44cb8bfa938b) (w 0x279e1aa81df132f 0xf162e683c519fd 0x269c63084bb0aed 0x1dec3c089dd12da)) (q (w 0x21440f782c7071e 0xe8c1fe8461093e 0x2806475834f0a1a 0x27744b68b110459) (w 0x26fe0f789be9427 0x287616381db071d 0x28a62458497147d 0x254a542c5950a81)))) (q (q (q (w 0x24c425f4b118a1a 0x982498c9a112c2 0x16543ea47478e8e 0xb2412d4bd1847a) (w 0x31862ab80e097c3 0x2c7e23b8b1f137d 0x323e22b845b09ad 0x32861ee8ca10ad9)) (q (w 0x2ce2670cd9b19c1 0x16543304b398796 0x35c06e81a89a3f 0x63e27a818e9b37) (w 0x15dc2b8844508fd 0x4960f98124888b 0x11fe1aa81e3071d 0x38268fc2231a3d))) (q (q (w 0x1b842c34d9d8a86 0x13745e94da78912 0x2b262708ac89b5f 0x24ac6e6c5cf0cfd) (w 0x284c3bd4dd589b6 0xd3c0468851137e 0x127c66789409be7 0x26fc3f0885111a6)) (q (w 0x284c116877b0ec6 0xd3c19588ff05b2 0x23ac2868df31402 0x254c26e8871065a) (w 0x136c49585cf0332 0x8f45044a019baa 0x33d2504c59511a6 0xb641168a09075a))))) (q (q (q (q (w 0x195419d43ad8cea 0x6662e781988677 0x37563558bb11269 0x1b2a6f9c54b0d91) (w 0x2d147048e038e3a 0x34bc70ccdf30cca 0x265a711c54b0dae 0x14042928e25946e)) (q (w 0x239c69185870bce 0x33bc22b81d707de 0x50436588950e3a 0x1a3c5d28e0911d2) (w 0x1b5c3328b450d2a 0x2ec41868a3b0a96 0x1c766a18bd888af 0x152c36b84570d91))) (q (q (w 0x36bc5fc4457867a 0x1e0c394896d18b2 0x3bc44a87d90f9e 0x238c46c85350abe) (w 0x3532677c50d03da 0x15dc5f9846d08c6 0x1e043ec8c5518b2 0x1c84393872912da)) (q (w 0x17745774e278a1a 0x38a64d0846d08c6 0x1f643c18c5917f1 0x14344b68e290aee) (w 0x15dc5f98d6c98b3 0x47437a8c590f9e 0x36bc6088c771592 0x2b2628681ed1c4e)))) (q (q (q (w 0x30461c082930ead 0x216a62cc12909a9 0x31de0f781ed04a6 0x42621c4dd1885) (w 0xf12642cc850786 0x12cc1b8840508a6 0x11442168d228967 0x12544be4d6d89de)) (q (w 0x23aa4bec58b0b22 0x19f451d837d1302 0x12542448d2309e2 0x6d40fd897d028e) (w 0x1ffa4bec1fb1696 0x35cc50b49c5938a 0xdf441088eb0dd6 0x9b250bc5e70d52))) (q (q (w 0x151c691858f089e 0x151e0fd85250a3e 0x70c2308b9511d5 0x285c51b85471b7a) (w 0xb240a38a3b0bce 0x151e33e897d11ce 0x285e24b848b1a45 0x161c0ae844f09ad)) (q (w 0x341a6b9c5490bea 0x235a683c4090a4a 0x36be592833d1642 0x2da713c10702cd) (w 0x58c0214e298572 0x10f4217859102ca 0x1ad435882ff086a 0x58c3478b2082c7)))))) (q (q (q (q (q (w 0x235c5b58d731a46 0x23a436e867d1192 0x14cc0ae898682c7 0xf2c17e88e082cb) (w 0x135c163807b0772 0x1524102815d107a 0xa9c4eb889485ff 0x163c227845304da)) (q (w 0x15240b288dd05fe 0x19f446b81631ae2 0x58e47486dd1192 0x340838d071a39) (w 0xbfe1bd8894854f 0x51c51d86770a8e 0x10d628081631b5e 0x12840b780370199))) (q (q (w 0xb1c41e8205010e 0xb2447340378576 0x2b3c3d44037806e 0xaee0728107146e) (w 0x2e5421ecbb111d5 0x5bc043883d08f2 0xaec46e8435006e 0xde0b185010bce)) (q (w 0x20f451b89c5121d 0x179c01b82050402 0xde46e850102c6 0x23aa15dcaf108fd) (w 0x10d45d887a98706 0x239c370897d112a 0xe0c44a4037806e 0x2716370897d086b)))) (q (q (q (w 0x235c44a83870879 0x10f64028135025e 0x2252578c1d11c49 0x23ac0e986d70a8e) (w 0xb2451b8235132e 0x10f2715c8790bce 0x14040058d6515e2 0x173c47385e70116)) (q (w 0x10f60b18daf006e 0x151c1008165054d 0x238421e86771c56 0xdc2e785cd11ce) (w 0xde0b18daf0a02 0x80443c851915e1 0x21e433b8a48854f 0x2c8c29a85190b16))) (q (q (w 0x24643388053049a 0xa9c4ae88eb0d0a 0x173447388e10bce 0xdc0b18daf0b9e) (w 0xd046ac8638887b 0x20f40d982cb08f2 0x41c2f38087005e 0x27bc0b7402f8d0a)) (q (w 0xdc0b18147005e 0x41c100843d11ba 0x17d46838874805f 0x23ac36b81c30b16) (w 0x341008107005e 0x379c2c4402f806e 0x1bac2f382a7006e 0x14643428b231042))))) (q (q (q (q (w 0x17d6017887902c6 0x5a41c3813511ad 0x17d42a685bb112a 0x167432d84c501ca) (w 0x2c8c40f89af0fbe 0xa9c21e8acf0d0a 0x21e40b185190bce 0x1b5c04d402f805e)) (q (w 0xa9c01788eb0137 0xbe0b185e7006e 0x58e01789c511cd 0x18f469186950d89) (w 0x152c38a8587092a 0x239c370816311d6 0xbe6d78037005e 0x23aa01bcb4f1079))) (q (q (w 0x2dec70e41638a96 0x203c2588b3f05d2 0x344a153cb491082 0x2d24153816d0afe) (w 0x16ec33f8549005e 0x58c1be88d702c6 0xa9e1028d5a82c7 0x134a21ec37d11ad)) (q (w 0x242c33e866502ba 0x17d60b185870b16 0x179c51b85190575 0x21e416685f511d2) (w 0x162c1028201107a 0xaea2fac8e702c6 0x20f443c8a37059a 0x18f62f382050402)))) (q (q (q (w 0x2ec447582c91729 0x58c31e858f08c2 0x23a42f385f50a02 0xdec51d463d91ce) (w 0x151c44a863d0e2b 0x17d4280814711d2 0x203c2588b388a8f 0x5941e686790ba2)) (q (w 0x17d42a38d710cfa 0x203a1e6c163005e 0x1c5433e45478252 0x51c1e6897d112a) (w 0x151e0998546879b 0x23842fac5d31851 0x151c26b81bf0772 0x2fa451d4547915e))) (q (q (w 0x151c474463d828e 0x1b5c36e88e711d6 0xbc0b183cd0dc2 0x1ffc32a8c4c805f) (w 0x58e2f38633131a 0xcba1e6c2c90f3d 0x197c530454788ae 0x242e35588e890eb)) (q (w 0x303c44a81dd15c1 0x237c26e850f0d9e 0x216c6a188e91292 0x383408a8a8310f2) (w 0x385c46e88af136a 0x51c38a497d91d2 0x1b3c607889512fa 0x18d238ac90b11d2)))))))) (q (q (q (q (q (q (q (w 0x17941648bfb1abe 0x9d447385291322 0xd040ee87150c3e 0x180c44a88df022a) (w 0x2bfc60789491c1a 0x23a435d86cf136a 0x2c823d4c7a90e2b 0x1a2c595490b8e2a)) (q (w 0x1e143aa841f12fb 0x16542f849918f0e 0x61423884671322 0x1dfc50189830dd6) (w 0x239c47188d90ef2 0x19c447488dd0332 0xc924e2c71511d6 0x16a411983b913f6))) (q (q (w 0x30444be49fb8b56 0x11c4233828d139e 0x280c3fe81850c6a 0x238c46c859513f6) (w 0x23ac1c083770ce2 0x239c1648715071e 0x27ea4bec8e90332 0x25f441687eb0b2a)) (q (w 0x238448c8671138a 0x242c46b814111d6 0x225446e81990e2a 0x12ca3f5c8e90f52) (w 0x17341e389ad0cd2 0x235c0a087eb105b 0x23740cc87151216 0x1fae3d4889511d2)))) (q (q (q (w 0x10f2485c47b0309 0x31dc42d897d825a 0x23ac3f581d103da 0x1ea63d488950e2a) (w 0x135c6b883ef0b0d 0x22542a68141130e 0x1cc433c832f0706 0x1ea446f802f0dba)) (q (w 0x237438a88eb11d2 0x15d4458841e8f53 0x4fc09c8c448fd7 0x2a8c3dc49c5837e) (w 0x29263d4807d09c2 0xf4c5248acf1a01 0x51c6a181e10f52 0x24644484a4990f2))) (q (q (w 0x27bc66c489191ce 0x292438a88eb11d2 0x246423a83cc9493 0x1c544758a4911ce) (w 0x1ea41e98a3103ce 0x2d821e6c8790a1e 0x37ec2f487498e92 0x182c52d8acf13d6)) (q (w 0x15dc3cf88030fa2 0x8c447384750592 0x79c518850f079a 0x23ac47488e310f2) (w 0xf363d483d30e2a 0x238c567874914c1 0x1d262f48dfb07a6 0x1f4430589a114b6))))) (q (q (q (q (w 0x15dc3cf88030f9e 0x239c23a871511d6 0x1d245444a498f52 0x11d465087cf1342) (w 0x15b23a4c3d3159e 0x26843e98a61158a 0x182c3a48791160e 0x1ea423a871511d6)) (q (w 0x269c5678ca08e93 0x614400880714b6 0x216c44a812f0e92 0xf4c52481ed03ba) (w 0x239c16487a908ea 0x109c25e81568e93 0x11d442d807d03da 0x200452d88090e52))) (q (q (w 0x1fac296827a9493 0x25f444a427b88ea 0x1bc0ff827b03ba 0x2e445b0883d00ce) (w 0x269c5248acf14fa 0x614400880714b6 0xf341e988e311b2 0x11d438a88eb0b4a)) (q (w 0x1bc1e0427b8f52 0xf3623a8a7d16c2 0x201c67185eb11b5 0x1d543c383cd153a) (w 0x140c2858acf0eb6 0x23ac1e988e311b2 0x182c3d484750e2a 0x1c54475874904f6)))) (q (q (q (w 0x136c11888e70b4a 0xcba13dc8e90f52 0x1e7a1e6c12f0282 0xb2430288911492) (w 0x7b4470862d08ea 0x23ac33f85bb10b6 0x174438a88e709b6 0x14b63d483d304f6)) (q (w 0x293454283a718b5 0x280c3e985e10c36 0x2c1c3a689a112c2 0x16543cc87910f1e) (w 0x25841448dc6874f 0x355c0ab87211342 0xa263ad84030fea 0xa2460689a30c35))) (q (q (w 0x2b2c231846d077a 0x236456783a71aa6 0x1f433883d311c6 0x136c38a88eb03da) (w 0x18b413d88e10f52 0x1c5447589ef0a5a 0x9ee474852d19b2 0x16542d787971595)) (q (w 0x35c46c08d228513 0x348a1d3cb6b16d2 0x29da296c489092a 0x15340fb85871a86) (w 0x149c38e45bb83a2 0x16ec21a460b8a02 0x19e42e883a70a5a 0x23ac26f8acf16d6)))))) (q (q (q (q (q (w 0x23a436e83d30e2a 0x216c3d4807d0b4a 0xe9e13d88df005e 0x22522ddc1fd1695) (w 0x7440eb858b0a9a 0x89407b8c9a8e2b 0x17944258bfa8e3b 0x1c84393819d0f02)) (q (w 0x80c01b419d82ae 0x239c35c8a650bca 0x1d261018590806f 0x354c6178461107a) (w 0xd041c7877d14b6 0x6740728d43006e 0x2b3c26f88e70c16 0xde42d807d07a6))) (q (q (w 0xdc0ef8d690e29 0x8c447382c910b6 0xbc36e83a711c2 0x23a43d4827b11be) (w 0x16442a18a16806f 0x1494691419d8b16 0x80c0ce851f033e 0x28dc54b8760833b)) (q (w 0x2aac5eb427b90f2 0x28dc6a185190d4e 0x1a3441e819d10f2 0x216c01b85e7159e) (w 0x162a0cec3d3005e 0x7dc5b48af51a3a 0x151a1d3c4350a9a 0xe9c4754547805e)))) (q (q (q (w 0xe9e0ce88e70a8e 0x182e43c8519006d 0xb1c29685bb1079 0x22540a087611b3a) (w 0x20941c188d70f06 0x28dc3058baf06fa 0x151c47583a710f2 0x216c01b819d11ce)) (q (w 0x1e4c671419d805e 0x15ec5e3880e874f 0x134419781430276 0x19a433c8b53135a) (w 0x18b42e683c70966 0x151e46e852d805e 0x23822ddc3bd07c5 0x182e1dc83c71852))) (q (q (w 0x31c2353cb8f180d 0x1342339c2250ce6 0x1b2433286791572 0x48411d87028e2b) (w 0x1c0e328865f152a 0x32ea39fc73f1149 0x2b3c56542cb8596 0x1e4e1dc83c711ba)) (q (w 0x260c3cbc9910be1 0x196c66247a99406 0x1abc1ef83d08fd7 0x212e0a084d88feb) (w 0x2ab222ec45d1c51 0x25a2036c07300da 0x1ca40a8489192ee 0x45c0ef86a5104a))))) (q (q (q (q (w 0x38443c8a371a86 0xbc42d85010a3e 0x19f2452c0370d0a 0x120c0cec8dd033a) (w 0x10b46b688a51a46 0x137c46e48a58b02 0x182c47349698906 0x237440c8dc31406)) (q (w 0x134451b84df0d4a 0x25a469184f10a3e 0x160c2168d6d0a02 0xdc342802f10b6) (w 0x13cc364460b914a 0x16046b6860b11d6 0x114c2278890914b 0x114c4528d2288a7))) (q (q (w 0x237c2c0860b11d6 0x19e22c0c42d1ada 0x3882305c6af07de 0x1abc30584a30456) (w 0x15942168d6d07be 0x10f2115c40d0b02 0x10f61c188950282 0x8ac4758d6d01c2)) (q (w 0x182e09780e08457 0x8ac29548a5912a 0x16042b2869b085a 0x2346dd422b806e) (w 0x14ae206852a92d3 0x14aa251c42d0946 0x10f42694977885a 0x8ac25186d511d6)))) (q (q (q (w 0x15944bb8d2309e2 0x35b401b869b0b02 0x229442d443d885a 0x25ba251c1ed03ba) (w 0x2740d483410bce 0x1b5447384a703ea 0x394297837d11d6 0x15dc3ec872919ee)) (q (w 0x13d4115850108c2 0x216c0a088d7022e 0x38409c84110c16 0x348c25183df115e) (w 0x1a6c2c0856512ee 0x13742168d6d006e 0x25dc691860b10b6 0x10b401b869b0aca))) (q (q (w 0x235a27acd6d0b02 0x216c4fa852f86f6 0xdc41189a71886 0x1e8a452c4a309e2) (w 0x180c366496f875e 0x18ca4c8c5a912fb 0x25843fe8c8112de 0xd4c4c887e91406)) (q (w 0x2c8c2ca86a90c9e 0x1b544738c550bce 0x236401b838311d6 0x238427a8895114a) (w 0x10f426883b9078e 0x348c27284f309e2 0x16042b2822b12ee 0x35b421680370d36))))))) (q (q (q (q (q (q (w 0x792115c4610a02 0x13c12041e588f6 0x9062ab8894809f 0x10f62ab855d1a45) (w 0x22bc6428d8b1a45 0x10e6097843889cb 0x13c6336831b09b1 0x196c26883b90b51)) (q (w 0x127406f44f38952 0x16060458ae889eb 0x10fa2d4c4051131 0x319244cc3b3014e) (w 0xda30ec61d0ab6 0xe942fe48a58d36 0x85e0fa82168bfb 0x25de29d84630ad9))) (q (q (w 0x268e07b8b8d097d 0xc86174813b0641 0x179c4f7ca0b0ffd 0x27243194a0b921e) (w 0x272602c8de88c67 0x209a47ccba711f1 0x1c0407d8a17949e 0x293e3e789a10fb2)) (q (w 0x29de4b0896d1929 0x18144f7c9ef0c69 0x179c5438dc6952f 0x2a1e4b089a10752) (w 0x18d41558465139d 0x109e1648ad3084e 0x232c26a80dd0355 0xfcc4ac48cb8962)))) (q (q (q (w 0x262a4acc41d09aa 0x79c003498b8926 0xee44728c9e800f 0x50426984d70cda) (w 0x46408e8d7c91cb 0x46408e8aac9547 0x197c32d86608233 0x2e43e34aab8986)) (q (w 0x84e10988cc8f8f 0x1a82309c4af0c25 0x1a864378d510a32 0x21ca466cb9d02ad) (w 0x4c45cd4ab983ae 0x2ba60a18b9a95c3 0x2bc6082810d0f8d 0x18fa466c07d1199))) (q (q (w 0x339231fc9c701f6 0x141c27649c78dae 0xb1c23f44ed8956 0x2d26711833c9657) (w 0x1d546ab84ab0985 0x131a5c7c7870f1a 0x19544c849a39346 0xa3c21446558d06)) (q (w 0x1af62a286bc8853 0x170a305c5570c15 0x12c462c45c3895e 0x114e2ad84529323) (w 0x381a14ec6cf0539 0x15841084b9d89b6 0x15860068d068423 0x28222dfc4db0b7d))))) (q (q (q (q (w 0x156c4484a098cea 0x17f626d85fc9123 0xa0a31fc3590c7d 0x7d42c6428385b2) (w 0x2cd620a8b348b1b 0x24c21e2c4050789 0x138458a49318752 0x2fa61638db6962b)) (q (w 0x13a15dc3550575 0x1944279404f8cea 0x313620e8d2689e7 0x1c7258fc1ef163d) (w 0x3144613471d80e2 0x31415880b6984f 0x3e447440b7819a 0x7dc69b40cd90de))) (q (q (w 0xd4c16142b19a86 0x2e7e1358b9e98a3 0xe741cf82650f91 0x3156469892c84cb) (w 0x7f466f86771695 0x11b44444c59891e 0x316e16c82f29113 0x319629383690365)) (q (w 0x3600680130125 0x2032009c6851645 0x262a049c1290266 0x125c6cf498b8146) (w 0x1b4c2c54c778916 0x33ec5a54ca18a96 0xe0c4a04cbb8a9a 0x7dc0d188a11376)))) (q (q (q (w 0xe0c45041a38a4e 0x1534662c9411377 0x149c0d1858b1942 0x37445641a38dba) (w 0x15342be897b0356 0x2d141e884d08afb 0x123c35886650afa 0x2dac293842f0862)) (q (w 0x3312217c4050dba 0x16442c381f70a96 0x26ea218c6dd0a4e 0x114c2a489411ad6) (w 0x2dac218842f1a06 0xf420d1c1a30dba 0x161c5a284d1091e 0x1bea217c665080a))) (q (q (w 0x141423e44318842 0x254a23ec41b0806 0x15f636b850586fa 0x329a358ca19006d) (w 0xc3426546fb8b9e 0x114c1398cf28997 0x162c2c7842d1943 0x652653c54b0dae)) (q (w 0x329e4378ca703f6 0x137c03e86e717b1 0x37c4544cf79252 0xbf403b884f06f6) (w 0x199416484d10772 0x1bec49f86c9129e 0x152c36b8cf71a5e 0x3cc0e885010b06)))))) (q (q (q (q (q (w 0x32842c34583911a 0x2a62650c6d70a96 0x1b5c6f94a998a96 0x329c70d88fc99ef) (w 0x9ac1174ca790de 0x1efc36587150086 0x8be6728c4b0222 0x10ec117858311f9)) (q (w 0xfac1f985870a4a 0x51c36b8cfd0df6 0x2d1419e8409194e 0x380c54c854b19ee) (w 0x2a6467b8b45067a 0x23f2117c54b0dae 0x102645483eb86f6 0x160e2a58e0b0671))) (q (q (w 0x130412f823f1719 0x8841d289a10dfa 0x2fa45ec87210e4a 0x160c49484df00f2) (w 0x11044a38e23127e 0x152c229858f03a2 0x329c03b8147019a 0x1b5c67288e9058e)) (q (w 0x7dc42784090cf2 0x33cc229858f0406 0x14042a586d70a3e 0x152c36b82730a62) (w 0x10b42c744539942 0x114c117842d8b16 0x16ba117c6d70a96 0x1b42dd44538b2a)))) (q (q (q (w 0x12b470a8aef171a 0x1b626f86510956 0x22ea2c1c39b09a9 0x113c67945bb874e) (w 0x9b43058cbb1696 0x4d447e444f83f6 0x1ede32d87b69533 0x19f4195838711f9)) (q (w 0x8bc4a9844f1152 0x113e09487be870f 0x2a661c3857d1531 0x389a2bec57d070d) (w 0x2d743df4ca18116 0x22a417481fb100a 0xcac1c1831f0646 0x1b5c4a9857d11fa))) (q (q (w 0x17521c3ca99070e 0x15f61648c710bc2 0x141254ccb8f0781 0x19743ca4b5d845e) (w 0x88c5608e130f72 0x2d023cac4df01f2 0x34543a289a112c2 0x2e041af4ac189be)) (q (w 0x256c0a084cc9683 0xdc4e3832912a6 0x24a45ae88fd0f2a 0x2d1a5c7c38710de) (w 0x173c33c4b478dae 0x15942ec8b8f129e 0x2ffc2f185de8bb3 0x1d0c4ee89611406))))) (q (q (q (q (w 0x165433882610e8a 0x251c1dc83c7127e 0x19744f445df922e 0x1b5c27a49e593ca) (w 0x5045ac89b289eb 0x23f419483831152 0x26ce117895316ba 0x329e4d9822311d1)) (q (w 0x177c62c8077109d 0x135c63a8cf30f7e 0x15346ce89871896 0x22a411989b70282) (w 0x2d8c1c187e70bd6 0xe1c43786710c0a 0x254c5c78b5d11fa 0xb244d988e9045e))) (q (q (w 0xfd22efcca70bb2 0x33f43348bc70b06 0xf1c5b380bf06e2 0x2d7447e88d10b9a) (w 0x8bc2ec862d171e 0x8bc2ef893e845f 0x8bc1c380cc845f 0x2efc642422f9366)) (q (w 0x42c08187be86e3 0x160e1d88cf4870f 0x2dd22ecc5011795 0x5ac17285df8116) (w 0x186435348d19172 0x164c19a46198daa 0x1ed44d087e116ee 0x22d2353c3a90446)))) (q (q (q (w 0x2043df49b38de6 0xf1c6824b5d810e 0x113e099844e96eb 0x7222ecc3410bb1) (w 0x131c26084ab095a 0xc560998314971f 0x1efa5ccc3a91731 0x1b9c3074bcb8066)) (q (w 0x2f9c517850f0a6a 0x2042ef888d167a 0x5b40728109070e 0x1c64117893502d2) (w 0x296c5cc45df865a 0xc41a08a1d0efa 0x24a4517884f17ce 0xe1c3b381cf02de))) (q (q (w 0x4bc099844f1152 0x8bc19689350bbe 0x12c45e588148063 0x29722efc4d3167a) (w 0x24d40e88be70dce 0x14d40338929045e 0xc40ad81610bbe 0xb945f6415b865a)) (q (w 0x5840ad8b5d010e 0x15c20adc32d0062 0x11d43e787b319b6 0x1b9c63d89f31342) (w 0x7e4494822f126a 0x8bc49a850f03a2 0x1ec3738ada82c3 0x143c0b0884f17ce))))))))) (q (q (q (q (q (q (q (q (w 0x5ac0728109111a 0x24d4196803103a2 0x5864948a19045e 0x1bc3c186f31871) (w 0x177e2bb8adb0fb2 0x58409781350811 0x17a4708415b82b6 0x16bc67182870096)) (q (w 0x21dc12f85e30896 0x258450186eb071e 0x1f343e987830e9a 0xb242ca87d90f9e) (w 0x6520b0c675047a 0x15dc287888d03e6 0xc40e8894702c2 0x24fc1e9822f126a))) (q (q (w 0x173c4a7832d16a6 0x2d7a0b0c36f02b6 0x58447e828785c2 0x2f41f54161865a) (w 0x213c0fc80bd9152 0x173c4a7816108f6 0x8bc49a803102b6 0xe1c468403186de)) (q (w 0x1b8c05e812f1372 0x28bc2e7832d1432 0xdbc11789350062 0xd0410d8a728063) (w 0x2f62f38305060e 0x27dc3aa88231a41 0x2e341e08dc70f0e 0x11bc232804d0b4e)))) (q (q (q (w 0x18d40a98c711596 0x1e443ff863915a6 0x179c16487210e8a 0x13603e83a9150e) (w 0x110c0adc5e31719 0x22ec565865b0e06 0x26844b08b071b8e 0x2f6439087250a2e)) (q (w 0x1f41d481df02ae 0x141c28a848082c3 0x5145348426870f 0x1ffc54e83a90bce) (w 0x17743f0882112c2 0x51626f87e313ee 0x56e32d853902b5 0x29821f5cd570991))) (q (q (w 0xedc47544098cb6 0x33c2240c377084f 0x132616083530be6 0x238c3ac8381084d) (w 0x239c2e784810992 0x2294474850d03da 0xc546b1442791ba 0x11fa2d3c8dd04a6)) (q (w 0x8cc12d447f859a 0x17822e0c5cd0b82 0x180c2e088dd07b6 0x167c49286390b26) (w 0x1f7c37588e11a96 0x207c41082350e9a 0x2a6c10f8353104a 0x237a1edc6850bce))))) (q (q (q (q (w 0x9ec289885b005e 0x79c712427b90f2 0xbc42d45c190f2 0x2e7452d88df1176) (w 0x179c31c87ff1002 0x604407460f806e 0x11404e80a1054a 0x2ab40d681b30eb2)) (q (w 0x100c1a0834706a6 0x3174075850100ca 0x2a242ee8c9501ca 0x26844b0896d150e) (w 0x179c46c88e3115e 0x12fa0c0c4df006e 0x5144fb83471af2 0x2e342c9859d0fc6))) (q (q (w 0x14430182ab0b8e 0x2b2c49282330772 0x1ffc6388ad30bc2 0xb242f387450f22) (w 0x6020a2c4df00fa 0x5145438aa70406 0x20f4017885b09be 0x11bc232847911be)) (q (w 0x2374567860f08ea 0xb2401b88d911c6 0x171e4ae85468303 0x60428083d30c5a) (w 0x46411b8b1a8c1f 0x100c5778d791aae 0xac441e846b00ee 0x130c30781d10406)))) (q (q (q (w 0xd1c1a9822511be 0x352c60a8a890cb6 0x2364471859d192a 0x34844d0885b0592) (w 0xdc4b688bf0bce 0x1734612411992c2 0x60408c83a3046f 0xcf42a3411988c2)) (q (w 0x17341e984dd11be 0x14644f3460f90b6 0x238429681808eab 0x23840c085cd067a) (w 0xf1c29a872a8a5b 0x237c0f680ef180e 0x1ffc49286030a5a 0x1d5443c81190f9e))) (q (q (w 0xdc2f3885b0c1e 0x23840c085cd0592 0x11ec5ba883c8233 0x118408c802f11be) (w 0x46647081810b9a 0x21404584e704bd 0x82c1fc88d700ce 0xcec1d183c7164a)) (q (w 0x237c2868b8b0d52 0x1d340c085cd005e 0x1ffc4b689611012 0xdc2f382c90c72) (w 0x139e0f68c428417 0x75c296cbd317f1 0x1a0c10f8b47112a 0x2e545c58bcd11d6)))))) (q (q (q (q (q (w 0x1ca43ff88d911c6 0x216c27388df1012 0xb2431c8807134e 0x151a395c0370bce) (w 0xd4c2968895116e 0xb2446c88e3071e 0x7442e345478a02 0x237c39585010a8e)) (q (w 0x183c3aa887909ce 0x1ca44d3820b10b6 0x18e440488070f06 0xb240c083d30232) (w 0x238401b85e70c5a 0x249430487588233 0x60634486871952 0x82e164827b0b81))) (q (q (w 0x9ee46b8a3b12d1 0x87c0c0820b1966 0x238c3f087ed190e 0xb240a381190b2a) (w 0xfdc1dc883d08ce 0x11846c382530746 0x179c671847511ba 0x82e01788df006e)) (q (w 0x94e43c85130b81 0x2c8c35483530301 0x238c10588210a1a 0x338c23382c90232) (w 0xbc46f80370bce 0x894025807e8417 0x8f45e88cb304be 0x100c383827b0b2a)))) (q (q (q (w 0x1d34501882117ee 0x32043f287db0fc2 0x11d441e88dd0416 0x338c6c3846708e2) (w 0x51c08c88d911c6 0xbc46f82530592 0x169a03fc0370bce 0x179c129883d03fe)) (q (w 0x82e01b802f11be 0x195430184490be1 0x309c29a87850d9a 0x11ec0f782ad19a6) (w 0x23ac341864f0416 0x165428680131646 0x1e0c01788df0592 0x1ff4501896d1012))) (q (q (w 0x179c08c807f0ffe 0x258464083a9006e 0x179c08c807f0ffe 0x1a0c363420b806e) (w 0x14341fc8b230cee 0xee403383d711ba 0x32f4659825f0c06 0x18f451d88eb047a)) (q (w 0x280c64083a30416 0x1ff43a6896112da 0x237c03f88090ffe 0x179c0a382c9005e) (w 0xbe08c8595006e 0x1e8c36284190825 0x14f4669407f8c06 0x1e245f583ff077e))))) (q (q (q (q (w 0x8fc11c87570eb2 0x1a0c327807f0b56 0xd1c16485951646 0x2fdc0f68bc906a6) (w 0x143401b420b8bce 0x193c03f899284a7 0x94c591820b0d06 0xb2408c85e717ee)) (q (w 0x2f241a9834711d6 0x2364017885b03da 0x3ba03fc03711c6 0x249430186cb0a6a) (w 0x208441186eb134e 0xbc42d81ed00fe 0x1fe47582c9006e 0x82e20c8d21139d))) (q (q (w 0x8e42d5427b970e 0x115c46f42ad8c12 0x1fe475807f07af 0x1d4422484310eb5) (w 0x19c4126805311b6 0x1a141ed8c291232 0x179c31688d911c6 0xb2401b81190b4a)) (q (w 0x1fe186807f00a7 0x87c303860904f5 0x1ff46438ce3124a 0x1fa4501896112da) (w 0xcba13dc2c90bce 0x464017827b00fe 0x1fe47188d9006e 0x269c65484dd17e5)))) (q (q (q (w 0xb2441088230dd6 0x2be466943db83da 0xf6c129820b1646 0x1d6413487750712) (w 0x23ac30186070c12 0x179c164827b00a6 0x2f241a983470232 0x2364017885b03da)) (q (w 0x15ca134c03711c6 0x2fac2f883898892 0x264c3ab87590f12 0x2fdc591864f055a) (w 0x201c4b689a704a6 0xd4c13489250ffe 0x237c0f68bc9068e 0x14c475807f0dae))) (q (q (w 0xc3446c88e304f6 0xbc42d82c9065e 0xdc2f381190b2a 0x179c5fb8bea80ff) (w 0x238c3ac83d704d3 0xf5e01b88eb11b2 0x20f403381d11b69 0xb0c2f08bfb012e)) (q (w 0x9fc10f83530522 0x338c2308b8707ae 0x1e0c3a687ff1042 0x1f944b087e10c12) (w 0x1fc64089ef152e 0x216c08c85e70c5a 0xb2401b802f065e 0x2f241a987a280ff))))))) (q (q (q (q (q (q (w 0x2e1c0f68bf708e2 0x292440140978bce 0x138416481ed19c6 0x179c148c47510b6) (w 0x1fe017807f006e 0x179c54b85d300a5 0x14e1648119006e 0xcbc029845711d5)) (q (w 0x1fe03f88df005e 0x2ec2105c20b19c5 0xb0e02988eb00fe 0x9a41298389077d) (w 0x8fc3ab87590f12 0xd1c4c98b57055a 0x25b40f68bc906a6 0x9ec40389a70ffe))) (q (q (w 0x23642f3859513de 0xb24492811911c6 0x237c01b802f10b6 0x143459142698586) (w 0x1ffc4b682690c9e 0x237c1648037124a 0x14443d142698586 0x9ee2f38bf71646)) (q (w 0x13745738a9504f1 0xf6c23e84ab07fe 0x338c6c381811952 0x1ca43ef86eb1902) (w 0x179c412881f1042 0x1e2c3ac81ed0592 0x104c36641818eae 0x25c13d86830d3e)))) (q (q (q (w 0x180c30386090302 0x2f241a3835304d2 0x238c16188df03da 0xbc42d82c911b2) (w 0x14c47585e70232 0x273429c4097806e 0x8320c0c5e708de 0x174414888df00fe)) (q (w 0x23ac2d2862d07a6 0xbc01b85e700a6 0x239c029c119012e 0x25e16882ce80ff) (w 0x67208cc1f716dd 0x67603f86fb0dc2 0x83625181dd0481 0x237a120c6771035))) (q (q (w 0x2932129c19d04a6 0x239a134c7cb1446 0x157c17f402f805e 0x2d6426a427b9642) (w 0xb0e09a832b0523 0x6c41158237159d 0x203c35f80a711c2 0xe8c0bb804509da)) (q (w 0x12fc07280eb04f2 0x135420b84a90dfe 0x1cbc44a8141087a 0xe043a9875717a6) (w 0x1f3439489a11306 0xd041a387d90f9e 0x25c45358571051a 0x21e4161885b03da))))) (q (q (q (q (w 0x237c46c88e3000e 0x2cfc29a8253033a 0x23ac342827b11ae 0x173c03f4045806e) (w 0x137442d8b25014f 0x67446f80451462 0xda022c27b11ae 0x216c0ce88df19de)) (q (w 0x235c161804502ef 0x1b54017404584f6 0x157c44a852f1a26 0x3ac575402f82ee) (w 0x16541a485af0dda 0xd1c3c988e10ce2 0x2684501898314b6 0x2e84535828d0e52))) (q (q (w 0x1f643e787cd0fa2 0x7b407784dd12e2 0x237c46c88e310b6 0xee429a8253033a) (w 0xbc4758685008a 0x34437f4177806e 0x184439784ab09da 0x1f3c1a3835311b6)) (q (w 0x15c453580071882 0x6a2068c6710d0a 0x5ec08081ad0876 0x28dc0f98ca1101e) (w 0x2e9a0d6c0370682 0x32cc2d788d71476 0x6b45d788191406 0x16540688a310792)))) (q (q (q (w 0x237c46c88e30ce2 0x133c1dc853504a6 0x51c01b88eb008a 0x16a40da841702ee) (w 0x3fa0d6c02f033a 0x8941f184ad00de 0x24c452d8a6118f6 0x1c3e787d11342)) (q (w 0x23745188acf0ae2 0xdc129819d11be 0x6b421e843481ff 0x14d407f83c711c2) (w 0x23ac34280450772 0x5dc0a38037005e 0xf2404680d881ff 0x2bdc1a081a8835b))) (q (q (w 0x203c3c8817b0202 0x364033808707c6 0x27241dc8037115e 0x6b446e8a31159e) (w 0x20f443c84990146 0x7bc0f38d230ac6 0x239c07f81d1041a 0x67446f88af00a6)) (q (w 0x114267845504a6 0x3352017c177005e 0xf24642880f0922 0x135c07084b10b02) (w 0x235a022c8af09a6 0x36609a812f05fe 0x14c47385cf008a 0x3fe2658045805e)))))) (q (q (q (q (q (w 0x1fbc42f89a70889 0x1b5414b41778fd2 0x16b4338860311d6 0x165401b869b0b5e) (w 0x5dc39481d4835b 0x6b20bbc4dd0fe2 0x3dc075817715d6 0x137446c88e317aa)) (q (w 0x1eb401b81ed0992 0x67446f862d084e 0x3840a08895022e 0x312c40783b309ca) (w 0x94c24080ff11ae 0x11442d83d3005e 0xfa41e483b90746 0x1fc1e388e107da))) (q (q (w 0xecc272807e81ff 0x12bc197839b006a 0x3fc26884d70cfe 0xd6022802f115e) (w 0x3843ec81171585 0x127c64284e7107a 0xff41fc84610922 0x137401a802f115e)) (q (w 0x67446f803700fe 0x23aa01ac04510b6 0x1f640778c1114fe 0x554390872910be) (w 0x132426e88d911c6 0x237c01b825303da 0x304406840ef833a 0x238420b88eb0706)))) (q (q (q (w 0x3841e38c8514fe 0x19c077811709ae 0x137424084c9006a 0x236447188af00fe) (w 0x7b40178253006e 0x67446f804510b6 0x2b8c5304035814e 0x134c26b84a90772)) (q (w 0x2bdc1c58b1a808b 0x235c390823d014f 0x11408b814102aa 0x1f45648acf112a) (w 0xdc46c88e303da 0x28c446e802f04a6 0x23840ce88df006a 0x2d62068c07f0b92))) (q (q (w 0x280c65988d71476 0x12a41dc8a610f5e 0x216c06c84d309ae 0x1724470859501a2) (w 0x2374017825300fe 0x67446f80351462 0x239c1db8b2080ff 0x19fc51d807f00a6)) (q (w 0x101429540d180fe 0x1754053872081b3 0x3ac240815511ae 0x239c08b814101ee) (w 0x14c264804517b2 0x7b403f8253159e 0xbc564889500fa 0x237c51888d911c6))))) (q (q (q (q (w 0x23740688037033a 0xaf44d4402f806a 0x222201ac3530582 0x2bf201bc85f0f9e) (w 0xf02029c4630776 0xf8c1f3878d0886 0x375a03fc14b1aae 0x2f6c2d740a7820e)) (q (w 0x197c254865b0626 0x17622c805c81a3 0x3be44580f310d9 0xa8a07fc6df1419) (w 0x302c3e3414b8436 0x2fb408187c682ef 0x6b62aa8272833b 0xb645ff85831a3d))) (q (q (w 0x75628684c08363 0x2242106c9b70f8d 0x382112cc85191e 0xc543e340e18aaa) (w 0x1f1a115c7670e32 0x4d418a8805151a 0x50c09d87c684a7 0x172c1e38bc684f7)) (q (w 0xa5e2988a04851b 0xa8e1e1854908bd 0xa5e202840d052d 0xaf602b80550645) (w 0x4ec1cd839d07e9 0x150c68442c38286 0xbfe018886e859f 0x2172025c04b077d)))) (q (q (q (w 0xd0c4b2431589fa 0xe0469d8bce8713 0xf06592886e8737 0xf5e43684fd129d) (w 0x2daa1edc4e11465 0x196438743e98dba 0xfd6117893487db 0x98a1fcc5e70e7d)) (q (w 0x12a426842638526 0x2242209c3b90a6a 0x2752213c6210796 0xd0453285011262) (w 0x1a9c6cc8dd90dd2 0x88c23a8a3d03ba 0x23ec66488fd0592 0x1dbc6f8443195a2))) (q (q (w 0x27c65844358682 0x20fc0cf818d016e 0x210c3a28c7300f6 0x10c447983e9086a) (w 0x5640af88970172 0x4cc1e6812902ba 0x19dc6c882c9065a 0x28ec47d8cc911fa)) (q (w 0x173456885a5028e 0x2de24b8590813f 0x8140cf8cb10a46 0x179429386b88863) (w 0x210c41d83411be2 0x1ec130874512c2 0x88c1f48431107e 0x364c69887988863)))))))) (q (q (q (q (q (q (w 0x2a7a21ac07b03de 0x20fc0ff816700ce 0x36640728dd9086a 0x10c44798a3d0d4e) (w 0x17346c88ad1013e 0x88c19685a50cee 0x23ec66488fd0592 0x225a04fc1471476)) (q (w 0x59c1e684318706 0x37640ff8a9f00ce 0x28f43538d9901ca 0xb2411188f115a2) (w 0x230c21c8430887b 0xcb421e83c7011a 0x1b74479880b11fe 0x28ec66488fd0cf2))) (q (q (w 0x57c171443d828e 0xf1c33484d109aa 0x1ec54f415f8856 0x57c4788ad1147a) (w 0x1b74479843d107e 0xb2447e809f0cf2 0x51c51d82231992 0x86c4cf409f91f6)) (q (w 0x1e468a80e515f6 0x1e6436e87290e9a 0x137c3468c2f11fa 0xb2442e8795005e) (w 0x32241a0828a80f3 0x2bec0ef8bd90a02 0x137c03e803910f6 0xb2442e8795005e)))) (q (q (q (w 0x1c842808b1882bf 0x372a145c15717b2 0xc0414581d1033e 0x86c560428b81ca) (w 0xa2c01c815f15f6 0xbc26f807d07d2 0x1e5403c883f0592 0x125c5b7403990ba)) (q (w 0x80c0cf8b711962 0xe447e804d15f6 0x20fc26f88f70002 0xbc01d88f300f2) (w 0x23c4568885d0f2a 0x25ec0068db48073 0x16240d9854d06ca 0x80c24b80a30a4a))) (q (q (w 0x57e3348ce0801b 0xf2c2a48b3909ae 0x360068cb08517 0x16245658461074d) (w 0x147c59d85430772 0x2bec101828b001a 0x23f42f3804d01ca 0x20fc01c86dd0cee)) (q (w 0xbc01d88f300f2 0x23c4568879509be 0x217447d88f70002 0x232c43d400d813e) (w 0x15421b80b90eaa 0xfec11b8bc70bce 0x15e42bd88fd1962 0x37145b3828b0afe))))) (q (q (q (q (w 0xf1c26a84d10b9a 0xe62158d2f0cd2 0x3401c858511e5 0x3647d809f10ba) (w 0x80c64a80e50bb1 0x25844b68a871512 0x179c3aa814510f6 0x137c1d488f70002)) (q (w 0x11942378795005e 0x11e441f847511e6 0xe439888fc8073 0x23ca01cc47511e6) (w 0x16ea03cc7310076 0xe403c88fd0bce 0x23c201cc795005e 0xfe201cc03916a6))) (q (q (w 0xe447d40798a1a 0x2ec44eb4039801a 0xb8e664802e813f 0x84c142809f112d) (w 0x27e006803910ba 0xe642df841300f1 0xddc1c0830a8603 0x240c3c78983165e)) (q (w 0x135429a83b914fa 0xe0c44b812f09a6 0x11d4000865b0956 0xe9e09788968617) (w 0x3940e881dd02d2 0x26843e984c30aea 0x2e21fcc791160e 0x5bc209c133020e)))) (q (q (q (w 0xee40ff899109aa 0x364c53e8067107e 0x134a21ec47516c2 0xfe429a853f074e) (w 0xc2c4f5887b087a 0x20144e2430b88ea 0x14fc44b812f03e6 0x104c0b643a78a6a)) (q (w 0x19c41f81ff02de 0xe9c1fc8b611b26 0x12a425889eb10f6 0x23f435588ff0616) (w 0x23cc51e84750602 0x2d4c4788ad1013e 0x23ec109803910ba 0x208c64a400d801a))) (q (q (w 0xe63da89f70fc2 0x4d44318b3710e1 0x29c4182821b0682 0xbc4e382e112b6) (w 0x4d45cd80b8813f 0x40e170810b0206 0x14643ef87a70b39 0x1a8440b8d51103e)) (q (w 0x21c41d48685186a 0x179c34d810310c6 0x2d4c04f80e516a6 0x33240178a3b138e) (w 0x4243ce409f801a 0x86c53841038402 0x2a1c6a580e50617 0x371a1d3c3a912c2)))))) (q (q (q (w 0x179c1d484df0072 0xfb61f682f28073 0x84c1708b410609 0x2ba457843f98652) (w 0xca41fcc2e107f2 0x104e0068cc9005e 0x1d8444083a91a95 0x1d1437e89610efe)) (q (w 0x86c18e823304b6 0xb24170832914e2 0x10f63aa888084b7 0x13201cc5e70072) (w 0xe5c440804d89be 0xe62f380390eaa 0xe2221c2330639 0x2d4c12d80e5014a))) (q (q (w 0xd0404f84130652 0x10f201cc00d1422 0x35c377443d957a 0x51c12d8039021e) (w 0xca45a98413013e 0x164201cc2e3001a 0x1d146fa820318ee 0x2f04440882907d2)) (w 0x27e11186dd0aca 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491011),(1,1842008535035191302),(2,140204712886460),(3,4612235510914550005789),(4,1805979735667294212),(6,131956898971702),(8,119860593524869),(9,1711437685778686044),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(17,59380540563509),(21,59847953106111429574983815),(22,13208332659427186745388),(23,1474612),(24,138550613057660),(26,68727664386080),(27,4612122915974922444832),(28,8855477610597955018806),(29,12147499033),(30,11437661434118532382758),(31,7342691439533838475398),(32,9445881522748598829230),(34,67100917426213581190889497),(37,1468216364308684809),(38,37783101304539517173309460),(39,108210298300759652438523911),(41,255044967938511261152081117216),(45,126455515504783),(46,126457260597391),(49,896316943107276935),(50,14610384314611744227394),(54,3992279858616742088599604671243554105139077124),(60,4612194978517500969033),(63,54500416850860635578928672801154048006),(73,1008890439305035872),(74,127006949040225),(75,1085469776657268881),(77,140202833838240),(79,5132043908952186335329710388772884),(82,876598),(83,5903665252851260727429),(85,2576168112700718175857000131002400),(90,113260906021007),(91,9445746396615486472337),(92,80273342496881),(94,455616644918064994845545259100),(95,8560302673930334167202),(96,109961767018568),(101,7674638256168252850309),(102,1135006072345427989),(103,15976492714780099272757),(104,886458768070238260702302625830),(106,12544200349668402716691),(108,138553499295951),(111,9445881507353287975057),(112,17114554518),(113,99516473909395),(115,17047142558),(119,1080949682677350421),(127,9335137992517187403981),(129,8301863595018483376281),(136,98966516727957),(137,98966516703367),(138,140204712763580),(140,9445746390018416697501),(145,19949268407121976427069444),(146,999886538988003475),(149,5866771764703707332743),(150,824246703410585736),(162,566268242550400899593634997307741749919769),(165,8707709976289488240677),(173,107599010109147619405668358),(175,8560329697726920310935),(176,32039781175537657324970004),(177,4612194985664594968644),(178,9445746389468392661145),(187,8855477602353295802500),(190,626464157218677831915835392145),(192,4612194979066518511664),(193,195719646969909),(194,202317723713616),(195,1153060607929073883),(196,1139548159779184797),(197,4169459615997574643780),(198,1013429776952729733),(199,995397782834733202),(202,138549069316151),(204,16980517065),(205,2793753),(206,72542338393946274955051140),(207,1153045213557817489),(208,72845344589573134576918664),(209,1139537164662710374),(214,17181958363),(216,56628540252180),(219,1153061709319610556),(221,86871082541081),(222,1153060608667254963),(223,1040453570586132612),(224,7748454942596971101487434813939806),(225,9445881507354093281437),(226,72845455265533977341075596),(227,100067236438167),(228,32039854985041848588976134),(231,6789217058628868120709),(234,12544348973408136609812),(242,106389641527148872808505361),(245,10330613578821393350673),(260,14094316844858177626215),(261,4237642504136405632161615609970006817314816044),(262,8855450575808333234308),(263,9445818456955283562641),(264,1148531715171672214),(265,1966243),(266,1261056275853246481),(267,67102135271651103913255057),(268,563017031214809148),(274,633902377178827906782145560726),(277,8855342480072904016025),(278,169328817643570),(279,16913277052),(280,16980517095),(282,4686036006804967096368),(283,127007553298628),(288,631424986496452501952418750598),(289,10847144912193109417990),(294,4686036009554417606750),(295,126456052433063),(296,126455515504774),(297,8855342480073038233753),(300,16846143638),(305,53171695977222787670108087562583580704),(306,5977434210898224906294),(308,4612172463818167484489),(310,123708346982553),(312,27807987382033601137901576),(313,140754602934491),(314,103915929854108),(315,436878304268910621),(316,1823994134646661126),(317,131953677492356),(318,102266259734690),(321,13209201878894280876036),(322,8523409173135913902233),(323,101167352160409),(324,292184982358160579810591817753),(325,1044962122244153526),(326,1085494517749588101),(328,108864000680086),(329,122408425186410819356295234),(330,131954080358574),(331,9445867996554339098780),(332,828761849185280148),(333,1144045712428351662),(334,9408978989464948220066),(335,77078356043825341483163796),(336,32644613087790338870378504),(337,8781663603365007401102),(339,9445818456959310045329),(342,13208400243661388660783),(344,8301845569623111745557),(349,4612172457767900258321),(350,101167351799943),(351,1842034377115516977),(353,70125372288507296594714756),(357,1333127614658977809),(359,9445818456959310586057),(367,15237542083521692524599),(369,12080619633),(371,1040432681274671254),(373,1335320),(379,15643401961846073491485),(381,1711436586065551420),(382,463909248217513992),(383,138550612819992),(384,563012082338562121),(385,1148557009308401838),(389,100617461858341),(391,9445872508950931800237),(392,131951999451191),(394,6715299458699623841845),(400,101167352037523),(409,1148557005482795170),(410,195719647010852),(411,8264573720276410548248),(412,123709152682185),(413,1603350195075579965),(414,17114661089),(415,77075699505508196780597405),(418,122113314206249756458745885),(420,14093884496543895789647),(424,175924880605213),(427,1387177408264028205),(429,4612235511464171249693),(430,140754603188431),(431,851279847053607069),(432,1139514621721690274),(435,93096733982840337333674037),(438,8302039216159544344606),(439,15570739353),(440,557140121105095484698547978397),(450,1337638915230064693),(451,2535578531065335141704109979615248),(452,169328750534681),(456,80273342496835),(458,1612358493171146819),(460,563012082338611273),(461,14906410433264178602016),(462,896305396087570564),(463,950348591616016516),(464,124804368744580),(467,126037269018376328773828681),(470,3800358080443899633717),(474,9445872500153832145056),(475,17114734824),(479,1468216364308684806),(480,1135034661728124952),(482,127007553347785),(486,101716906467479),(488,1035941177416278150),(491,9298239960630583631925),(493,900803494868099145),(495,14899961991),(496,13245334269153927553118),(500,16980386011),(501,30830486412040401749975046),(502,114859316620748507757060116),(506,16912449632),(508,8855477588061859520669),(511,38085074288842913716994078),(513,15053020595190753755202),(515,923326993851793540),(516,1531278305306280009),(517,932334193106534532),(519,29319919527920163138961440),(520,986377388634980484),(522,119860593524899),(526,14094557334),(527,119688342092277903713206338),(531,140754603008207),(532,1207024624592855044),(533,127008761258166),(534,1153045214564819104),(535,77380513756812893629415629),(536,100066162368566),(538,240186966682926203848808898577),(540,905310946544746641),(542,72542928577137503233441817),(545,101167352135719),(549,196819494232119),(551,1134991228871409788),(553,1612353544697462822),(558,131402243891334),(569,140754602959067),(575,1441220607818833937),(579,9371927889075674161278),(601,76775645027646455489831110),(614,138549069340796),(629,124825944748215754623172658),(632,999907981209788583),(633,1612410719772139603),(634,1148541613527785617),(635,9371954909023969722518),(636,139654083772447),(637,106389051208812818512216095),(638,68725986730009),(639,15237542086271545425958),(642,139654889177143),(662,693278461780956960356330364953),(665,1153045213558153376),(672,7261974183562067068803485467795488),(679,1148557008704381135),(680,76473450434700800018735264),(688,68009641239055924328562821),(702,49183728018790337680793058901733031944),(704,7785431311701242953865),(706,833265996823011353),(710,67101729398243836627697809),(715,1884387),(716,5192923331761277016428560355983380),(724,1144037465621373086),(729,569513173345939554809632964710),(733,508966136890073113),(734,1013430876397371551),(737,15101288583),(745,1616862093603905639),(749,102770058275972433190494228),(750,1531292598890332233),(751,9683530058697894725954293220248846681222022316036),(753,23891558405),(760,886463599936557923091402571848),(762,572025879736934470),(766,1531277205123473481),(767,1080987064260624437),(768,100067437764742),(773,14698143897),(776,314470321470415540720478142508),(777,139103389311154),(778,13503584177088541343790),(779,311994441502579288907440308268),(780,1148550411701772385),(781,1531277205727543364),(782,140204713058511),(787,1080995317645164718),(788,1144046262788145326),(789,100617461948569),(792,819740897712709653),(793,1616854396015837264),(797,1135039062525870133),(799,68725382750237),(800,8302034753246343700625),(801,1144046255204180021),(802,15827450544176243048456),(806,53174312725013603862994049607858200636),(816,3615868112362147184660),(825,486442639047204869),(829,12986944727638820331537),(843,13208400238163494838351),(844,1157563659545469103),(846,4685981958110873935925),(849,508960087763992605),(851,844344926428113150521666609200),(853,17114833080),(854,106389051190798420002734111),(855,17114554566),(856,140747757027380),(862,140204712927451),(864,139648581206044),(865,548888),(882,1751936540138848260),(883,138551887888453),(884,306277763567190048),(885,3481969),(887,12282405014),(888,1751958533056086060),(889,1823994134176776196),(890,1842008532686258180),(891,846777897163399315),(892,15385147558008749203476),(893,16175079625),(894,3481897),(895,29319919527920164615225364),(896,3547445),(897,3247000785980670287879),(898,21761550277852453192908804),(902,3318029),(903,1711436586065690677),(904,10330613559580409667606),(905,1076486768202145926),(906,9445881515601706074286),(907,3547409),(908,828761847977156755),(909,1153060607592603709),(910,396343157635358725),(913,3449113),(915,3514649),(916,3547417),(920,16980385976),(922,3514653),(923,3547421),(925,3318049),(931,26598139081100098409775112),(932,9445746396615687774353),(934,3547433),(935,1769972931565568044),(937,1783483730447679532),(938,563012083076276249),(939,1819512527466643500),(940,1842030525603495980),(941,14942340130748496445506),(943,86871888027676),(944,1441220603456757785),(948,62870636653085369849487502),(950,170980970782773),(952,9335178533710866424028),(955,37783433282890696573395004),(961,3547457),(964,3318087),(970,4899381273),(971,285879038751120547468202322205146520944163863147380802),(973,12987070831177568550941),(975,279807697917618074278758318112),(976,3318105),(977,279808000370424893023302664236),(978,117269346642315638051766288),(980,37726427271556093034153049777485050658019930079298),(981,80273342496875),(984,1144000075715223573),(987,1932098672142090260),(990,900800198816596040),(991,1134987379439861884),(992,1143994578694602878),(994,311992929939422357805041467422),(995,131951194325124),(996,819735405523927094),(997,14020088505352483176521),(1002,486442639047311396),(1003,1035908187637710950),(1006,141295700902000),(1007,3449189),(1008,3481957),(1011,4353927053982870929446),(1013,209464213528644),(1017,1143998428126150782),(1018,9408875427566655750344),(1020,684627416702812184),(1021,9445881507353221210272),(1026,828750302635278469),(1029,17114833128),(1030,1008886589873487968),(1032,657604719426961424),(1033,1878049427688955933),(1035,6752192951796724375576),(1038,945882303675396956763875295262),(1043,12544222867670365020189),(1044,15385737618081358192660),(1045,56497869158019043935460539569312833556),(1046,1144046262251233430),(1047,139648580960311),(1052,16980443361),(1053,195720318058549),(1056,828762947018891399),(1057,229252738285621),(1061,999914579286220959),(1067,8301958157414907936913),(1072,138548934582325),(1077,14093884498193834369118),(1082,1531274456747024435),(1083,196820501061679),(1087,51177427936563469212387987540404125700),(1092,12986944725439058878496),(1100,71334740861516989435453573),(1101,711649014467035166),(1110,126457260195987),(1112,12987016787981637361696),(1114,1000348642941704598906921451526),(1115,1148541614802854045),(1116,6789217068524472811668),(1117,180325276262425),(1118,8855419053362740609158),(1122,1607818055877165076),(1123,8855450585157538005193),(1124,139103321907353),(1125,8117459193129889587340),(1126,3712121709461128879026365014417428),(1127,15053020599040051101762),(1129,195719982514229),(1133,222109872504876),(1138,108207052034124189080076391),(1142,101167351906451),(1143,562979093700935709),(1148,7748766889280406320438368174661726),(1155,1819524075560083509),(1157,1657386792662081553),(1158,4462669903023358581927225664348293),(1159,1657393389932978193),(1160,7220780482351403536133221339480100),(1162,140754603188446),(1166,139651399532613),(1170,1657393389933281328),(1176,1878051628054552612),(1181,1787965339506745350),(1186,14899790003),(1188,17114833121),(1190,15436406927),(1194,3579091737048036704273),(1195,2892057),(1196,1049465171108610185),(1197,101167352160406),(1198,9408920465212263964832),(1199,69521425806466503668916374),(1200,3416421),(1201,508966138433634340),(1203,1387141674270367769),(1205,3383607),(1206,3416445),(1207,279808000370424889175011967020),(1209,1148555905367113890),(1210,26598581857001062967459860),(1211,106390158035981836896297033),(1212,122059683520647),(1213,544759509646406076895413289100),(1214,140204511576175),(1215,1153061709319864540),(1216,140201826705561),(1217,3383679),(1218,3137917),(1219,123708951306390),(1220,1261023840260243464),(1221,61964864567030738534408327),(1222,37783433377478385121067088),(1223,140204713017564),(1224,13288808595),(1226,2531613),(1227,4612194984565083176992),(1228,1008916274136948761),(1229,8264708866751494619208),(1230,3449141),(1232,3416405),(1233,6896281736338437274176344891269126),(1234,1866130252360779871084523250941964),(1235,3514721),(1237,2629941),(1238,127007687516310),(1239,3449173),(1240,227805752716839498075793948684),(1241,6247244621162274576883805788880900),(1242,17114833118),(1244,140201222725767),(1245,126454441435238),(1246,1044962122310688903),(1247,175928370495505),(1248,140203907424440),(1249,139650191573023),(1250,1040453570586206340),(1251,140202833535157),(1253,16107307057),(1255,262470492037476332793191841836),(1256,9334881264245931221125),(1257,905332937381265540),(1260,229255422582804),(1261,15385147558008279416877),(1262,3416373),(1263,9445872508950931939516),(1264,9445872508949925167261),(1265,140202431004822),(1266,3246996289529277874196),(1267,4612194984565082923033),(1268,3615958200298821156884),(1269,4169401058206228750365),(1270,115462211100807),(1272,2941237),(1274,122059885043865),(1275,3514709),(1276,1134990675491397656),(1277,108205613039445111506526306),(1278,725165861937872926),(1279,140204713033950),(1280,1144046804959764569),(1281,3383655),(1283,950360688727212182),(1284,463909249089986613),(1285,4612194981815029104657),(1287,828762946816860199),(1288,103366375415941),(1289,1878069770264739893),(1290,1153045213624926301),(1291,841892317581233613433624305684),(1292,17181352089),(1293,84122774044702),(1294,175925887229969),(1295,140204713017532),(1296,37783433282875301464260644),(1298,37783433282875301464145940),(1299,508939746798731284),(1300,9371959419221404950654),(1301,846776247694598292),(1302,109961364504585),(1303,1135017065582436441),(1305,900803494868099096),(1306,100617260621977),(1308,684629610356703256),(1309,101708449873944),(1310,900819987542515766),(1311,1144034165945630846),(1312,162731278073894),(1313,1387137825643986969),(1314,2213848006016091979784),(1315,508939746798878758),(1317,1333127614524760081),(1318,195720318345289),(1319,13023838213585336967197),(1320,1657393389933035568),(1321,1148555359436914863),(1322,86871619936289),(1323,891813893571395737),(1324,86871620182040),(1325,3449161),(1327,240188176162202194881391362056),(1328,1531274456747098185),(1329,4169459615994554482708),(1331,115462211297415),(1332,1711436585125773371),(1334,3449129),(1335,114861087508182335874367524),(1336,100617461989524),(1338,114861087508182335874629700),(1339,1878069771338547260),(1340,100065759715352),(1341,139102919057565),(1343,17114734793),(1344,101717040627765),(1345,1139514621251829917),(1346,886471457954353889684440604704),(1349,9445818456959444811983),(1351,631419243840446821342454792354),(1352,1080963974516547638),(1353,49183728018801520539785917897690464260),(1354,10330573028283274960903),(1356,462801633352444141041747759099189485838342),(1357,1711436586065731629),(1358,3514697),(1359,279803768576577354016984694792),(1360,34155733468820477919412232),(1361,32038969388180830502969348),(1362,109963377885256),(1363,98966515687445),(1364,1153060607593504956),(1365,12544182324276656111636),(1366,1787965337157812228),(1367,169328817643540),(1368,563000536862203924),(1369,563000536862203929),(1370,15348087403687419478024),(1371,1531274456746844180),(1372,711654505246326809),(1373,1144000077460652053),(1375,905324692453376135),(1378,10067107923),(1379,169328347684884),(1381,12101460469257547055129),(1382,1004412676522704926),(1384,109963377156150),(1385,1333105625097617433),(1386,1130504673687797908),(1387,169328347815956),(1388,99136086609457797950652423),(1389,240188176162202194881257144328),(1390,1153061709118554337),(1391,10330793722806957973524),(1392,8523224525002509590663),(1394,13577312604388260708369),(1396,1040432681274720391),(1397,262474420603587145679784525828),(1398,1035943376439132294),(1399,14610298737421724516418),(1400,1080963426908545158),(1401,15570755765),(1402,77380144799411770892746909),(1403,15385147558010628374588),(1405,819740904289386517),(1407,140754603188462),(1408,217895582757038166813528195080),(1409,11400484171913575432200),(1410,10847144912193109417993),(1411,3481929),(1412,162735304646694),(1413,819740900598718518),(1414,3984938101825159331860),(1415,10330573027183763333125),(1416,1144052852273717341),(1417,101167351906355),(1418,4169401049959085842452),(1419,900799097895395409),(1421,26598139090107297664516104),(1422,39881383643390443131807643919503704200),(1423,3579082729848782159889),(1425,1711436586065731676),(1426,15570755737),(1427,1139543210634682525),(1428,72845455265533977341075592),(1429,175930249289745),(1430,8486331036855090684057),(1432,2150128559605231334346751075393563),(1433,32040297630327977518882825),(1434,68010121061592715355881574),(1437,15101288646),(1439,13289054355),(1441,7220817622970876512676089870794788),(1442,16846143623),(1444,17114652897),(1445,1153045213624926367),(1446,828761847171096613),(1447,4169450597801525805073),(1448,100617461899414),(1449,15503794360),(1450,8486484173537817460935),(1451,292188005484523999757662027814),(1453,122059079540889),(1454,9297848144166682435708),(1457,4169459615997909925924),(1458,9445872500153832251552),(1459,127008694296777),(1460,1153054010859184288),(1461,140754468741339),(1462,828749752879423623),(1464,1153045214363123869),(1465,1711436586065731644),(1467,69124541577017122417326603681814454320),(1468,1148557009375469775),(1469,70428452334171292339421334),(1470,6678424000340991131676),(1471,9334881263145278742681),(1472,1040432681274720431),(1473,195726290993188),(1474,195726291034148),(1475,208915598770235),(1476,29319845722925072617046036),(1478,3911083585281550499844),(1479,841831266642875643820152881158),(1480,12101573067494769852433),(1481,841831266642875643816595996676),(1483,557140423041388963031086678150),(1485,8523224525002509566087),(1487,138551150108828),(1489,1612353545167495206),(1490,140202833756310),(1492,13577375657532561612848),(1493,1445724208050872380),(1494,2213848007116409045024),(1495,1711437685778513980),(1496,17114603704),(1497,16175079608),(1498,824246703410585748),(1499,1135007172124975158),(1500,9445881516150320627874),(1501,1135033560404377661),(1502,631422264494694302494345109649),(1503,8302034745000006516893),(1504,9335047906772287815708),(1505,6789090952341408063621),(1506,7674638256168252833801),(1507,1044949476249747589),(1512,486445388296224804),(1513,119996218169786276178550809),(1515,1531274455740031001),(1516,27808540784355812424450056),(1518,828750302635262087),(1519,828750303037956244),(1520,162735304523812),(1521,126037453499358649667747908),(1522,108203214751035349178564615),(1524,396336560095789073),(1525,123314603042287727034376258),(1526,828761849185075332),(1527,16845947030),(1528,62870636653085369849487496),(1529,12986944727089064181791),(1530,1126024166623297687),(1531,1711436585126076507),(1533,175929444237344),(1534,202317723689008),(1535,169328347856916),(1536,2393604140929036111538690053242918),(1537,1135007168165814326),(1538,101167352160415),(1540,52896666541324006669254792),(1541,127007687098503),(1542,12987079838376621965344),(1543,140754603188383),(1545,13577312605487772540976),(1547,307042983687519092713074475045),(1548,194067023839240),(1549,140201827025055),(1550,1008926177124515936),(1551,1612353544697462839),(1552,1603350194404778052),(1553,140201827098825),(1556,1612358493171146822),(1557,15938423779432348647456),(1558,8264965591174996852832),(1560,1657386792661884945),(1561,1144046262788145329),(1562,12282404999),(1563,9335047910074916995096),(1565,1022632168554671294810721402902),(1566,896302094599389212),(1567,202326246514736),(1570,999888187517091972),(1571,1711437685778686012),(1572,1878069771674329124),(1573,14899667091),(1574,69520983161160032230490260),(1575,139654083772471),(1576,1441220603255398417),(1577,113812742332566),(1578,13135117731547241283637),(1579,1153061707440685264),(1581,1387141674270367764),(1583,126454441230391),(1584,14698143894),(1585,169328347856925),(1586,76472859940697968619978892),(1587,981897982155882520),(1588,1153054010858791057),(1589,140204713058526),(1590,17181843687),(1591,17114734823),(1592,162730942341125),(1593,162731278073864),(1595,8302016732800453058632),(1596,828750302635253896),(1597,1531277205794529300),(1598,140754603163807),(1599,1135029710100594718),(1601,108207051885482860851552294),(1602,981896882443313314),(1603,195720318345252),(1605,16175128801),(1606,1004402780917907486),(1608,725163659088871452),(1609,7748752016770491319457928652120096),(1611,9445818456959444656288),(1612,154484605239304),(1613,26598139081100098409758728),(1614,7748752016770343659936946055667744),(1615,100617260679327),(1616,7416311779893550694533),(1617,14898749463),(1618,1080983771162443888),(1621,131957436235919),(1622,487303957775049238012145730433519987081220),(1623,72845418376549429549342860),(1624,981897982156128310),(1625,1612345298024710199),(1626,572019281995685941),(1627,34155733468800133934252040),(1628,270246217769156616),(1629,1153045213423599775),(1630,196819964190775),(1631,59485346408087065186885385774189346820),(1632,217901628124150118095859662856),(1633,463908148705787912),(1634,139653413060710),(1635,1531339877957435460),(1636,8389533749),(1637,999908529421934727),(1638,1612349146650951735),(1639,1085494517749588104),(1640,9408979015306290380975),(1641,279807093454717276362448961568),(1643,633902378027445679919516106909),(1644,16980517048),(1646,1842030525804879918),(1647,1044947826981871749),(1649,202317723697232),(1650,17181368501),(1651,436886549196644374),(1652,222108462800940),(1653,9371954915621844795542),(1654,8191300224714951295122),(1658,1391668913397735428),(1660,8892375589155761168519),(1663,1044949476451098822),(1664,1531277204183556121),(1665,1035947774888738918),(1669,262474420603564631530274086916),(1670,195719982555189),(1671,1153061708313141455),(1672,1153061708514468047),(1673,17181368473),(1675,1387141674136125469),(1676,1044962120633450632),(1677,1153061708514320543),(1679,463908148571684884),(1680,208915598770267),(1682,23891304501),(1684,126455716831369),(1685,1035941177416278183),(1686,1139511872942481555),(1687,17181761737),(1688,15975119085003149058056),(1689,227056533954615),(1690,175925887180817),(1691,810734804546076693),(1692,59243416400319521383055493),(1693,1819512527668027438),(1694,1008905282778824725),(1695,195719982514212),(1696,1080962876816883733),(1697,98966516727829),(1698,725166961448943632),(1699,725163654659670032),(1700,48664909452135469047595036),(1701,1603350194404491300),(1702,262470492037476332793191825439),(1703,981897982155915292),(1704,6678405983748827086872),(1706,1144000075715584093),(1710,13208891138769550884902),(1711,3023169),(1712,1013431426018943123),(1715,1657386792527716400),(1719,1080965074095308896),(1721,9445746396615620894873),(1722,631424986754742959873381884054),(1723,3023157),(1724,309517049787010571166598676524),(1725,106389641527147773028409361),(1727,29319919527920164615618580),(1729,1873559574775726128),(1730,262472608211071987804453117958),(1732,9335088413330813747254),(1734,572013781216305172),(1735,828748100188831772),(1737,12101501009900731924497),(1738,187473980727316),(1739,1076461478293659798),(1740,1531272256716972052),(1741,6936696433976968110220),(1742,15101288598),(1743,981897982156275784),(1744,77380587593326032367927453),(1745,9408979020801432109213),(1746,169881795092516),(1747,1085491220154384591),(1748,1008892084880678937),(1749,1139540462795194525),(1750,59485346398182636960752523738284916740),(1752,62569327476838052316414088),(1753,11807303344999421444116),(1756,67705749572679284164395062),(1758,9445746396615687774361),(1759,1040432131183337622),(1760,4169234405775005392916),(1762,139103724904649),(1763,1531272257321115668),(1764,5172640912485112403328507330101272),(1766,16174883000),(1767,138000991568022),(1768,1013429776953188485),(1769,85772108308513),(1770,140200081588320),(1773,1144013271868620821),(1774,1035913683047718933),(1775,162732620152849),(1776,4807475835576752512526777442271378),(1777,77380661434357069687046301),(1778,14942159966420623998980),(1781,169328817659957),(1782,15237474507535237423148),(1783,77380587593335930254500013),(1784,819740898182479925),(1786,10921553465507987980324),(1787,1387190602873348132),(1788,6715340008692214317072),(1790,169330361204789),(1791,1085487370991116421),(1792,9371981886635228192821),(1794,1080995317645107374),(1796,140202833756358),(1799,99135717634039529469452356),(1801,441401146893312020),(1802,7261914762440181370545341903478852),(1804,9445881511752475853000),(1807,633902378027481726859751899270),(1808,1035942826683719814)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751070 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x43e414874518e5 0xbc07c8795013d 0x319a04fcdc51192 0x80c0cf8591092e) (w 0x210c38d85a284b7 0x96c6fa874512c2 0xfa411183a90a4e 0xbc04f886310a6)) (q (w 0x1b746e2800d1192 0x1cc204fc039045e 0x3404f825b8652 0x370204fc039045e) (w 0x104e0178191154e 0x20cc65d819f18cd 0x7440e981e310aa 0x6442098d43144e))) (q (q (w 0xbc1f4834d005e 0x34464809f04b6 0xe601c822f0dba 0x229c1958bb109f1) (w 0x21b41958213050a 0x27e01789270f2a 0x123c4d68bc70585 0x2fc2598b350cd2)) (q (w 0x17341e38b67067a 0x27e10985a5013e 0x146407981df17b1 0x78e1c188a6817f) (w 0x8bc05f83f91115 0xea403e84df0e62 0x27c1948b53124e 0x8140e7819c84b7)))) (q (q (q (w 0x20943c18b2b109a 0x222c1aa8519175e 0x40c6b7822f186a 0xb8412d886d1192) (w 0x159401c809f0652 0xa1c4364039801a 0xd7c182409f8652 0x27c01d89328207)) (q (w 0x136c2048334813f 0x27dc3b187e10a1a 0x9ec0bb425b8eca 0xb0e0ff816882ef) (w 0x25540728bc31099 0x12a41cf853513ca 0x295c26a84d70496 0x136c1118213167e))) (q (q (w 0x1e5443681350752 0xcd42dc8322866b 0x1e544368135164a 0xbc4998b53124e) (w 0xcd60068039013e 0x9ec0bb82e916f5 0x13540a081e287f3 0x202c25989510cd2)) (q (w 0x1e5449385cd078e 0xcac436802f07ae 0x34499809f066a 0x1794531409f8072) (w 0x2c245998260866b 0x88c3bd874517f6 0x118411b44098592 0x12f44d388630aee))))) (q (q (q (q (w 0x1e041d184bb0752 0x104e1648bfb0dd2 0x1184438860d0f3d 0x218c2e682371016) (w 0x111625d83a9097a 0x179450f88db10e1 0x168c1d1844488ab 0xd041a58d3b08aa)) (q (w 0x88c36186f30826 0x21bc07e80ed0592 0x34c461544139992 0x346411b806708c2) (w 0xea425e88630b9a 0x12ca222c3a30976 0x2a7a22ac5cd078e 0x11544318a3300de))) (q (q (w 0xb241118341143e 0x210c22bccc910de 0x20ec2d085e50b26 0x10244b08413088a) (w 0xbc11180a50b4a 0xcac04f82c90652 0xaa41214445801a 0x1bcc3a0838d148e)) (q (w 0x3f407686c30b4a 0x1114194802f013e 0x115222cc65d001a 0x218c22fc5cd1016) (w 0x12413044798752 0x115c42187451612 0x1c1222bc2c90446 0x98412182ab1826)))) (q (q (q (w 0x25843a687ff1612 0x11643a085a10fca 0x169423c84570de6 0x3b416482230d86) (w 0x27c664886f01fa 0x7bc1958329005e 0x30da121c00d088a 0x19a46df817d083a)) (q (w 0x84c12182ab8cd6 0xbc04f8cc910de 0x7bc4198dd301ca 0xcac2228a55079a) (w 0x1c12121c00d0652 0x984671804908ea 0x25843a687ff1612 0xaac23c85a30fca))) (q (q (w 0x20cc1e682430bca 0x11146e981ef14aa 0x84c07280ed01fa 0x332443782c90446) (w 0xcac194802f013e 0x1a9c6cc4049801a 0x117c121c8631466 0x115e52c8870888b)) (q (w 0x17344d6880b0282 0x12422282430cd2 0x27c66482c910de 0x34194802f0656) (w 0xe8422880108093 0x299c11b8b3f09a2 0x1712222c669078e 0x5dc18c801108b6)))))) (q (q (q (q (q (w 0xc6659f84d509a2 0xee41e58b151b3d 0x19dc29484450632 0x198c33486b30d6e) (w 0x1bcc48343199b56 0x137438e8cb700d6 0x289c11182c91256 0x1f465b43cb83da)) (q (w 0xc6422a83cb09c2 0x197416e85a10746 0x2ffc69285e5143e 0x27744b089d90682) (w 0x16941118409144e 0x2940068329005e 0xc6602481ed013e 0x22422885a9094d))) (q (q (w 0x2cfc26883a10282 0x299c4d68d19046e 0xe8633485cd078e 0xca401780f90631) (w 0x287a18cc049001a 0x2764222c3410bca 0x7b422cc409144e 0x294017809f0b4a)) (q (w 0xca40248319154e 0x339c360445b801a 0x26b41d181170282 0x115622a86690742) (w 0x370222fc7951101 0x116c22a845f069a 0x27c01c8319154e 0x1240068329005e)))) (q (q (q (w 0x1e5466489288633 0x2aac1d18d1888ab 0x102464d89a100ce 0xb2426e80f90446) (w 0x169422a85cd03da 0x294194802f013e 0x12600683190092 0x135218cc6cf181d)) (q (w 0x28d4191866d012a 0x254190445b826a 0x92c50343219322 0xa420bbc1770172) (w 0x1240068323012a 0x92e1c18870812b 0xa4603789610825 0x1f2c03c83a90fd5))) (q (q (w 0x14345a98a3310c6 0x1bc20944798bce 0x90c1488a9e8827 0x169416481dd0812) (w 0x218c1d48a33014a 0x88c024809f16a6 0xa460068095026a 0xa4401783330495)) (q (w 0x25409a847910de 0x12404f800d0426 0xa1c6028854812b 0xa4603d8d468497) (w 0x88c1d48a9f1026 0x136c0e882c90812 0x5dc402845b113a 0x169409a832116a6))))) (q (q (q (q (w 0x254125802f014a 0xc86006809f0092 0xea41218413153d 0xb24431822309b6) (w 0x2942d2840912c2 0x1245a9824b005e 0x254190800d013e 0x5dc25883f88667)) (q (w 0x14044988b7682ef 0x90c072817d0556 0x7bc4198a330752 0x332443783331ba6) (w 0xbc11182130592 0xb9c135809f0496 0x21540a08b5310c6 0xc84024800d012a))) (q (q (w 0x5f65818bfe812b 0x90e495830112a5 0xba125c03b005d 0xb741e5426b92b6) (w 0x102422c89dd1486 0xbc22a822301f2 0x294480803b03da 0xb9e3ca824a8557)) (q (w 0x25404f85a50556 0x2792024c04916a6 0x29ba04ace130cb6 0xaae2f3896112da) (w 0xc861708ae10339 0x84c5088b8106c1 0x77c466433385c2 0x219457884df1106)))) (q (q (q (w 0x2fb41908b9b01ca 0x247c170833304f6 0x11bc0a2432196a6 0x137c2dd83a708ca) (w 0x2192199c5e70752 0xc841fa8333050e 0x24bc4828b53123e 0x3242171c2e3050f)) (q (w 0x1ba41a683218706 0x5dc164880503a2 0x1aac09a8b25126e 0x247c3ca83a910ca) (w 0xbc171893516a6 0x63c0d44177850e 0xd340788dc0831f 0x27c0bb800c81e3))) (q (q (w 0x26b20bbc0390092 0x20b448f42878cd2 0x227c1e683190f2a 0xca4017886503ae) (w 0x25845c142e38656 0x12cc20485930742 0x266c2e683c70d76 0x24d41718795123e)) (q (w 0x219401782231992 0x24bc0bb832b0652 0x3401c809f0092 0x2f1c406400d8b4a) (w 0x34d44238cf9093e 0xd3c17c89dd0ef6 0x6641e383f5167e 0x17243ca80f9123e))))))) (q (q (q (q (q (q (w 0x2c9443240398446 0x23cc00685c90072 0x34d44d582f88073 0x7e4096404981f2) (w 0x1724579408d811a 0x344798039005e 0x27e0a0889e8073 0x42096cc8b0019)) (q (w 0x60a0bbc5250a3e 0xbe43f087650f6e 0x88c1ac80fb05ee 0x21c2171c5190307) (w 0xe217bc92b0f2a 0x17943264039825a 0x20945d7870f0a02 0x126c4ee87010ef6))) (q (q (w 0x36f2096c34f0d0a 0x56a199c4950a4a 0x2c1c3f083e700de 0xec42e415b8752) (w 0x96c178435986de 0xd640178223069e 0xd6401743a18cbe 0x27dc41186a5069e)) (q (w 0x172434283a1097e 0x14341e98a3d001a 0x23fa1acc3a90072 0xd66006835918de) (w 0xe8624284911961 0x1f221d3c5570861 0x1f221e5c0550272 0x135433484b1137a)))) (q (q (q (w 0xa341e285630796 0x17241d383a1199e 0x23fc1e380390aca 0x341ac88f118de) (w 0x135c0af84d08743 0x342e483c70742 0x23f20afc35911e2 0x57e006815f0462)) (q (w 0x2561d482230129 0xe046498759119d 0x260c3ec8ad70982 0x1c7c39489dd1342) (w 0x196432f82db0e42 0x3e40be81570ca6 0x37945ff417d83da 0xd663c087650736))) (q (q (w 0x2c921d0cc6d0019 0xe9e0af800d0b92 0x21d21e2c4fd0495 0x96c40f82f1135e) (w 0xbc1a782230d4a 0xc2c2d043cb8a1a 0x298463d865b01ca 0x1a9440f89af0fbe)) (q (w 0xca41708ae9102e 0x14340af83c50796 0xf6c34283a90072 0x218a185c039074e) (w 0xe41d3830b078a 0xe9c173886e8617 0x341d086db1252 0x2d4a173c30b0072))))) (q (q (q (q (w 0xc2e173815f0652 0x19a429a86530381 0x260c4d684d705e2 0x20640a082230e02) (w 0x13f43528855104a 0x1a141c1834f0a1a 0x57c01c800d0b92 0x7061d382e7078e)) (q (w 0x1dc667849f109d 0xf0426e817d00ce 0xe42e481c1122e 0x29400683a10db6) (w 0xc2c017815f05ce 0x18b41e287dc82bf 0x57c1d388710072 0x3600683a10daa))) (q (q (w 0x28fa01cc2c91249 0x1b841458b710666 0x352c10089510b92 0x1d8c12d87e1126e) (w 0x57e1d4800d061a 0x223c0af834f0459 0xea411182f705c6 0x57e00682d91256)) (q (w 0x59c0bec12f105d 0x3946ed885103fe 0x2a7c04a806700f6 0xb2411182ed09b6) (w 0xd0403d8cb88383 0x28fc51483b510a2 0x149c1008d731b7a 0xb9e39886dd07d2)))) (q (q (q (w 0x13141028a291429 0x196c03d89f710a2 0x318c3308cb90eca 0xb9c4478ddb069a) (w 0x70449b83e90dba 0x88c11889510592 0x57c4a9891d05ee 0x3416c82ed1256)) (q (w 0x1d6c10f8ce882bf 0x26844b085dd1a96 0x16ec232846f028a 0xc34000891d0bce) (w 0x254c49584df1296 0x7060068c8b12a2 0x223a173c5270e91 0x51c4a58abb02c2))) (q (q (w 0x118417342f189be 0x137c5a785bb10a2 0x149c1b486b90bca 0x70436e891d05e2) (w 0xbc6458951001a 0x20ba0e0c92b02be 0x704438832d050a 0x57c01788d5001a)) (q (w 0x12b403a85de8383 0x79c28789eb15b6 0x11d426d830d0002 0x5bc0ff885080eb) (w 0x86c54f806700f6 0x1d44478b7f0212 0x24744a882430592 0x34196836f0b92)))))) (q (q (q (q (q (w 0x136c0af802f1296 0x1d649581c1126e 0x70449b815f0495 0x223a03ac07510e2) (w 0x21c43e087551196 0x179c21b87f300aa 0x254411b8bc707f6 0x15fc2bd8953147e)) (q (w 0x371414586fb0af2 0x26b469785cd16ce 0xc34215866909a2 0x57e03a83c7001a) (w 0x70618681470b09 0x24dc0e0817d10e1 0x10ac33489ad02be 0x1d4006830d16a6))) (q (q (w 0x29c040839e80eb 0x105c3ad415f82ce 0x25844b68a7482fb 0x157c4e241c18bce) (w 0xa161be800c8487 0x862178cc8b10c9 0x1b2c36486030d06 0x118406f88548433)) (q (w 0x243c671837b1066 0x218c1d48a770ffe 0xdf403a86d71a5e 0x37e43685e7001a) (w 0x111c1be83790c2d 0x16943ff803919c6 0x21b42f38869001a 0xbc406f834706a6)))) (q (q (q (w 0x2152185c86f10ca 0x704280837b0386 0x1b5c69788630752 0x214c185837d00ea) (w 0xbc443680df06aa 0x37e432800d10de 0x153c2a58cd11b91 0xdf403a41c387d2)) (q (w 0x19f419781c305e3 0xc3443280df0dba 0x3206fc2eb001a 0x188468741c385e2) (w 0x11fc6af890e8617 0x86610c88a68667 0x7ec2168cc91949 0x26d41fa834f0432))) (q (q (w 0xdec50c802f0a96 0x1b5c2398c6f0616 0x303c1fa4219801a 0x2864499802f1992) (w 0x341bd889f18de 0xc2e06f81c30432 0x1b3c1d0ccc907e9 0x6721d3c6d51266)) (q (w 0x211a0cec80d05ca 0x227c64881f90666 0x220c0848bde85cb 0xcce48f89330666) (w 0x211c0e78b6d0339 0x2d4c48f82e50666 0x24cc1d3802f065a 0xc2c36786d507ea))))) (q (q (q (q (w 0x70c10c837b113e 0x29da06fc0df001a 0xba0cec5e70752 0xdbc01742199432) (w 0x6fc08588b885cb 0x6c05c41bf8cda 0xc2e2918011002e 0xc02199c54b1229)) (q (w 0x24c43c8430189b6 0x4bc629436f9b26 0xed6180889c874f 0x20821e0c0fb0129) (w 0x58c3e5844d02b6 0x179c1d4839900f2 0x1e626d84750a1a 0x1d20adca2b005d))) (q (q (w 0x37c006837d0c32 0x96c49341638b92 0xd3c66482231bd6 0x31245a686a884b7) (w 0xe6628685e712da 0x4240e78bdd0171 0xbc21e5c32d0e32 0x306c37143cd8486)) (q (w 0x10ac1e38d2f0cd2 0x37c2b2800d061a 0x1e443143db8d36 0x1e61ed80df10d2) (w 0x37c006825b005d 0x157c0df425b87b6 0xcb450c86e31302 0x1a6c17580df0aca)))) (q (q (q (w 0x1dec5fd41bf825e 0x6fe0df825a87b7 0xbc1968b530769 0x37c0df88a71992) (w 0x21b403c8854837f 0xa1c2154079837e 0x1e20dfc00d061a 0x1e60b1800d06f6)) (q (w 0x1abc2aa83df0481 0x394517809484b7 0x4bc0ca42879252 0x213c0ff8167076b) (w 0x25454f843500ce 0x22341438a2f0752 0x58c4a782c90d46 0x24a401782d90446))) (q (q (w 0x1e400680df0062 0x19b4605809082c7 0x5ac18281ff0066 0xcb41b48b7f02d2) (w 0xd8c1248a8e8123 0x19a408a8a8306d6 0x3841e78c0b002e 0x45421380108493)) (q (w 0x32143c6cf01c2 0xa440b7436386f6 0x286c10d8033153e 0x37c196809116fe) (w 0x25ea0b7c19102c6 0x4405181290a52 0x59c12d84271436 0x202c355868f0d9e)))))))) (q (q (q (q (q (q (q (w 0x1d403388371a8e 0x2541be8a9f086a 0x136c0b7802f0446 0x3406f8363113a) (w 0x5be164819102c6 0xa460ff83cb005d 0x5bc1b183a91139 0x5bc1b188a682df)) (q (w 0x21320b7c1630462 0xf321b1c9cb086a 0x136c04a8363010e 0xbac06f89270752) (w 0xd8e0b18231001a 0xdf403a82870485 0xd8c1648cb90682 0x2440b3802f00ce))) (q (q (w 0xbac0b7812f03e6 0x1f72048c163001a 0xf040b7c6b106fa 0x37c493888b09b6) (w 0x58c1188079001a 0xd8e36782f0850f 0x1e4006836b8d62 0x2ddc2da8afe8783)) (q (w 0x353c08a83411086 0x1a3c367825b084e 0xdf403a880b0d56 0xb6435183a909b6) (w 0x58c00682c90782 0x96e048828701be 0x1e4006827706d5 0x220414382c902c6)))) (q (q (q (w 0x24612d80df0122 0x3404882d906d5 0x5ba048c16300f2 0x37c49384db012a) (w 0x58c1188079001a 0x2e20b7c09101ca 0xbac08081070492 0x1b3c21386ab02b2)) (q (w 0x220426d809482b3 0x1ac416c827702b2 0xb2414280750d9e 0x3940b18079001a) (w 0x24606f816f0122 0x157c06fc37b10a9 0x1d4367891502b3 0x1e4437800d06fa))) (q (q (w 0xed40df40918122 0x24403c800d10de 0x173440582f080f3 0x3403c809102c7) (w 0x2460b1800c80f3 0x72a0b1c80b0385 0x28419f416f815e 0x33a20d4c16f0352)) (q (w 0x37445e341cb84f2 0x9262e68cfe8463 0x1b8c4068dff0519 0x157c09f81390aae) (w 0x9e61bd889e84b7 0x19a426881bf04b6 0xf1c006830d0856 0xa1e01d807884b7))))) (q (q (q (q (w 0x30cc31482b90191 0x180415a80c8851b 0x23c14685c5038e 0xfec124843700aa) (w 0x15ec2bf8231046e 0x322c19e8b670516 0x19a4268828704b6 0x24421583c7037e)) (q (w 0x1e40a3800d061a 0x23e01785cd1a5e 0x582048c0171179 0x17a415040c981e6) (w 0x196c1d483eb1346 0x227a0b0c4df14c2 0x45c08f84d30abe 0x1c0c0b084651982))) (q (q (w 0xc340008a610952 0x137c03e8bd9125e 0x1fc0aa41618752 0x1ed43948b07152a) (w 0x45ec81610f72 0x1f41d484df061a 0x8ec23283ea80ff 0x54c56988bb1596)) (q (w 0x1ed4394874d160e 0x137c18680010f72 0x586164807d0752 0xa844ff85e707e9) (w 0x196c26883b90b6e 0x45c0b08a610952 0x75c44f855f008a 0x137c00685a500fe)))) (q (q (q (w 0x11603c807d0752 0xa7c1fa85e7170d 0x74407280eb0afa 0x25b40aa815315a6) (w 0x1e643c887290e9a 0x137c006830d0002 0x54e164807900fa 0x6cc3328a5306bd)) (q (w 0x157c04e810d09a2 0x7440eb889f0486 0x2c6c11d8a98837f 0x119442383b9037e) (w 0x22ec5c88acb08de 0xc3400085a502a6 0x220c164807d0752 0x140426f892f0192))) (q (q (w 0x1e4006803b008a 0x294c1208102808b 0x135c26986650cda 0x90c2af800b021a) (w 0x3408b811f113e 0x584022400b80f2 0x137c06488830016 0xec497891f1266)) (q (w 0x1e400682130b4a 0xbc047828500ea 0x29840cd81548017 0x2dc463b858e808b) (w 0x22dc55241038406 0x367a0a9c4a50a4a 0x54c2c385250a3e 0x1b5c213854b0206)))))) (q (q (q (q (q (w 0x31c2081c00d061a 0x40c17841538e9a 0x249c03c800d087a 0x1b7419981c28207) (w 0x40e2b2810307ea 0x66e36586230e29 0x14946b0851f0121 0x1b5c2a5819a837f)) (q (w 0x24600d80908337 0x24205bc203016d 0x80c05b8b71033e 0x340cd82f0838f) (w 0x40c48f400b8016 0x33a2081c0790076 0x25b40ce833b1536 0x11943ad814512c2))) (q (q (w 0x137c2dd85dd08de 0x24cc1d485e702c2 0xc3400085a5125e 0x2ab4032807e828b) (w 0x16ec07b814908ca 0x24bc1868001009a 0x514090811b0bce 0xfd40e186d71266)) (q (w 0x23c2d281030076 0x2c33c800d00f2 0x2e0058163005e 0x2c63686d50385) (w 0x1ad427780908017 0xee34786cf022a 0x242026c9a1171d 0x2d4a03fc5210a52)))) (q (q (q (w 0xcbc33e408f865e 0x1e40a3800d061a 0x341b1800b05da 0x34186808e81ef) (w 0x1e400582ed028e 0x23e3ca891e801b 0x1e400687951251 0x1e207bc00b01ee)) (q (w 0x3de07b800b09fa 0x40e0f589571af5 0x1d61428b4900e9 0x2c006808f00f1) (w 0x6fa005c0f700ea 0x3636b895d0ff6 0x1d62a586d71c31 0x1e64358985188d))) (q (q (w 0x18d431c841b0f45 0x1e2414088da81ef 0x1bac2f88c870c6a 0x207c41086970fbe) (w 0x16543388013131a 0x1a142f386050ba6 0x163c10085308237 0x48620684050b0e)) (q (w 0x516258813909a5 0x2a4430285950315 0x1ea20a4c8fb11ea 0x2c8c4c6881908e2) (w 0x165433886050bce 0x18cc3cb41618d0a 0xd240b085110ace 0x1a142ca867110d6))))) (q (q (q (q (w 0x2d8a0b0c6050bce 0x58e16285eb044e 0x2da0c5c23d17c1 0x261400940b78a4a) (w 0x8a4330401382c2 0x195c05541618762 0x66e1e183a68157 0x1da406180591c41)) (q (w 0x28620cec05d0142 0x15246d341bf8dae 0x3fe24a80fe8387 0x1dda113c61f0d8d) (w 0x157c5dc42298d0e 0x2f605e802e8463 0xba084c109005d 0x57c62642378dde))) (q (q (w 0x10342aa87f48477 0x90e36a8d1a8483 0x2e92124ca11005d 0xba06bc0db01ae) (w 0xcb401740db86ca 0xa06183802e84b7 0xba142c305005d 0xc2401742878652)) (q (w 0x436086802e8517 0xba082c105005d 0xc9c017410b8216 0xa7e170802e851b) (w 0xba150c369005d 0xd7c01742b993a2 0xb86538802e858b 0xba178c62b005d)))) (q (q (q (w 0xd8401742998532 0x38e071802e860b 0xba183cbe3005d 0x335c0174309964e) (w 0xca661a802e864f 0xba0c4c189005d 0x73c017432d977a 0x44e1768112839f)) (q (w 0xba088c2ed0221 0xbb413a432f96a2 0xcce1768d3c84eb 0x350a19dc2ed1a6d) (w 0x3544017434985da 0xcfe19f802e86bf 0xba1b0c2ed1a81 0x1bdc017436396fa))) (q (q (w 0xda6696802e86cb 0xba14ec29d005d 0x271c017436b99ca 0x33617680cc874f) (w 0xba158c2ed0561 0x319401742ed95e2 0xc6018802e876b 0xba1e0cad5005d)) (q (w 0xbfc01743c795e6 0x8ae115802e85ff 0xba1ccc399005d 0x6fc01741a98352) (w 0x6fe16c8d16805f 0x17c2089c11317b9 0x1d0a1e5c5950c0a 0xd544cb43cd9bda))))))) (q (q (q (q (q (q (w 0xa545e28832879f 0x11fc12f848f0876 0x1d344298531173e 0x744412800d0f06) (w 0x11cc1a089970d52 0xb2436b85e70d36 0x2b7214ac50110da 0x332414a828b0cce)) (q (w 0x2d5c3018bd10436 0x179c2ca82c9047a 0x1b5c00588670cea 0xdcc6bc429590da) (w 0xa2c1a0899707bf 0x25740e88add0cce 0x180c3038609052a 0x2f445ab821b043e))) (q (q (w 0xe9c42e823d0cea 0x1b0c2f38cc90592 0x2c433859510d2 0x8ba14ac6d710da) (w 0xa5614a83e79292 0x279a1f5c5e7079d 0x258461043f99522 0x8f412f874507f7)) (q (w 0x106e1f588848827 0x21ea213c3eb1069 0x272c03b841307f2 0x22413d43f98836) (w 0xacc15b80c7064a 0x199c3658cab0c4e 0x10ec202800b0d92 0x1a6c2398531091e)))) (q (q (q (w 0x120c46340c78dae 0x189c15b8c9e8827 0x31c20282070d96 0x199c2c3858f0a62) (w 0x104c005869b0d92 0x31e2a586d708e6 0x1d1c3a584bb0c89 0xfe4021821b1496)) (q (w 0x4e4213840700ee 0x1404005821309ea 0x152c2c3843b0866 0x1a6c14b80910826) (w 0x10e08b86d708e6 0x2fec3b0875f176d 0x2c8a09cc2c90d36 0x10c09c877b12da))) (q (q (w 0x152c2c385010592 0x10e36b84730826 0x33a403b870d0131 0x25840a781970bc6) (w 0x1fc43f487290e6e 0x8f41aa835b0b5e 0x23ec44585950cea 0x10c077893d1286)) (q (w 0x152c2c385010016 0xa5c04884170826 0x45c36b84730d36 0x38245d283b907e6) (w 0x1b243328683168a 0x31c36b833d0a96 0x163a021c29507ce 0x104c02181d10a96))))) (q (q (q (q (w 0x2912021c6d708e6 0x3324426822300ee 0x31e07c834f1396 0x308401c8d2112dd) (w 0x82a077c0011522 0xde42f38c210896 0x2fec5fe834701de 0x280c3bf880918a2)) (q (w 0x1bf43a6896112da 0x412f87450e86 0x1c5c05d413980ee 0x3bc23580a91012) (w 0x34841d7821f139e 0x25844b68c21190e 0x2a654888f70002 0x2a8c57580eb029d))) (q (q (w 0x2a43bd872118a2 0x8e403b800106ea 0x1654548867311ee 0x4e411e8897047a) (w 0x20fc1bd88368153 0x317c47a40a98152 0x2a600580a90177 0x272c054831111f5)) (q (w 0x80c0fb80c7074e 0xa54021800d03a2 0xebc0e0404387ce 0x25b46908d79139e) (w 0x38c10640a98bce 0x325c1398412818f 0x2d6a071c54b0b1e 0x5bc16240eb8abe)))) (q (q (q (w 0xd4446d40ef8352 0x27744b683ec8273 0x5be1df8cb2829f 0x6a628e85231909) (w 0xd9a0e0c1f715e9 0x1b8410c420793e2 0x63e0c781b28417 0xc6c122824715d9)) (q (w 0x26842ed420d8cda 0x404203421393ba 0x179c1344245820e 0x9a628684db048f) (w 0x4a139c7e11a7d 0x612009c50d04d2 0x1b5410c42698c0a 0x1974156887e852b))) (q (q (w 0xbe4179821d0442 0x1860308062852f 0xbd2031c34117f5 0xa7212ac2551a16) (w 0x1b64688429d850e 0xc6e20985868623 0xd4659d85c307a1 0x13442c3842f16a9)) (q (w 0x10341a8435b8cca 0x24ec5c743518016 0x195c10484f2874f 0x11cc18d42098c0a) (w 0x10c00686d7034a 0x1b4c35e831a801b 0x1474185431b8a96 0xf4629189de8617)))))) (q (q (q (q (q (w 0x2dac2998b65147d 0xfb665185b087cf 0x1b21fcc00b1a05 0x2f5c6e380730a2e) (w 0x280c54e89f702ae 0x1f943ed87e30e52 0x1b607983a90b2a 0x1a3c02082750d69)) (q (w 0x3ce1f08c2880e7 0x2bfc31286210081 0xea413987b48083 0x1bcc1cd427398f6) (w 0x1a1c17d439b961e 0xa5c5758be485f7 0x197416d82dd0442 0xa5e17982f90ca6))) (q (q (w 0xf86286850f1119 0x3d607a80711601 0x95c28586111745 0x303406a83770582) (w 0x1ac338839b071e 0x27dc3ae8a031602 0x5444ee877b134e 0x7b417c87650e4e)) (q (w 0x2ae05586fe81ab 0x1df44d087231055 0x119c05582630ef6 0x3ca055c79f08e2) (w 0x1441f140f3877e 0x95e2f3893280a3 0x98e332869119d5 0xcba1cdc50f1101)))) (q (q (q (w 0xea41b7432f826a 0x1f142b8436f89b6 0x2fc419f43bf9112 0xdba1f1cb29065a) (w 0x280c141436f8446 0x36341c287db01fa 0x4a445642839a1a 0xeb447941298016)) (q (w 0x1654225816e870b 0xddc160875882df 0xb061c08cdd071e 0x226c04e80870185) (w 0xc740988127056a 0x56c13582c5165a 0xa341b188370212 0xbac14f830d05e2))) (q (q (w 0x2740198c08810f 0xb8414c87f9067e 0x8dc18e835f026e 0x374c14f82870652) (w 0x7bc0438a551066 0xbac0e881e703ba 0x154c0a0895e810f 0x21c43281d1053e)) (q (w 0x56e1868a38824f 0x366c0c7428d8286 0x36e13780db0142 0x319c34a85450d99) (w 0x314159848b092e 0x128416a418f8186 0x30e06180c5031e 0x274062c13b0ff1))))) (q (q (q (q (w 0xcc17040c38186 0x36c43280c3018a 0x25cc0598c668187 0x3162a586cd0d2a) (w 0x215c062418f8ac2 0x11740c787f901ba 0xa341af80db0186 0x219417581d102b6)) (q (w 0x20cc0e98853010e 0xcbc093885503b6 0x16e057805a810f 0x25ea057c141046d) (w 0x4342a586410482 0x137c12340c3813a 0x2cc31282a3113a 0x32a059c311114e))) (q (q (w 0x25cc366845d05aa 0x5dc0c683110166 0x22a406185010a3e 0x43404e80db076a) (w 0x152c09d81431136 0x2bc0dd88931142 0x7b40eb8237013e 0x21ca059c1d1010e)) (q (w 0x77c11b80b30282 0x2152043c08703ae 0x214a059c1df03a6 0x2192059c0b31572) (w 0x30e52a889f03ae 0x2192062c1350282 0x21a06dcdd31b52 0x7b442340878016)))) (q (q (q (w 0x7bc43240dd9066 0x302418e412783d2 0xa0404e82c50066 0xd7c3fc8033850a) (w 0x56e0c8829f05d6 0x2304616810d0065 0x4f409b815b03da 0x30c09380dd046e)) (q (w 0xce19781d1053e 0x4de42c81d71125 0x9241b281431135 0x226a09ec14103ae) (w 0xd440c6415b8276 0xad40ad80cb093a 0xb14194831d055e 0x4dc14f81d7027a))) (q (q (w 0xcbc0e880330282 0x21c197814108ae 0x21e0a088548067 0xcc197883303b6) (w 0x32c0a081ba8197 0x9aa019c26b0066 0xcbc01980b30282 0x1b7c1e84033850e)) (q (w 0x15542ad80908197 0x273c5f586ac8123 0x4de0ee834b19ba 0x135c0538ccb0739) (w 0x22cc092812f03fe 0x39404a8108824b 0x4ac0ff898b11e2 0x7fc040898b147a))))))))) (q (q (q (q (q (q (q (q (w 0x1574658854d11e6 0x7fc053412b94f6 0x5ec3e440a7825e 0x4ac12281ab014e) (w 0x32c405181ff1166 0x29e0928a7b0aba 0x49629485211961 0x4ae2a185490829)) (q (w 0xd6a09ec6d918ad 0x149c0c483090256 0xa1c3e480c9003a 0x1b7c005873107d2) (w 0x137c3ca824b101a 0xbac3d587c70f7a 0x763df87c70332 0x10443e381991b3d))) (q (q (w 0x7420584070f7e 0x1db433a803c8193 0x99426a823d05b2 0x10441fc839f073a) (w 0xf600e840b080e 0xf43fc87950191 0x326125880c807b 0x1b6c10c87f90e62)) (q (w 0x4ae3e387bf007a 0x92c4068b9709a1 0x8643fc812b050e 0xe7c1ce87c70db6) (w 0x7601e801d0f7e 0x28ca01ec49b0825 0x1b5c239412b89ba 0x5ee2ae897882b7)))) (q (q (q (w 0x362206ec12701b9 0x2c18141278016 0x6360fa898a8313 0x16ca0c7c6710499) (w 0x136c01b41ab8016 0x58607e8160806f 0xe1a0a7c34f029d 0x7fc0af41bb8a1a)) (q (w 0x3be0fa80ee82bf 0x3420edc6d115fd 0xb1c21a40d18ca2 0x13540978562848f) (w 0xe7c3e3820b188a 0xbac2058411073a 0x9363e38295028e 0x37ac0b0c16119e9))) (q (q (w 0xd3c132826f85b2 0xbac3eb8595049a 0x93600e81470016 0x1b8419e812d0f81) (w 0x742e784fd101a 0x1ef412687f90f8e 0x9941a782f884cb 0x3e400e82230f2a)) (q (w 0x322132c24d0ff2 0x1fe43e382871766 0x226a064c265049a 0x7a40eb8811041e) (w 0x20343e386e103a2 0x99412687f90496 0x47c1b684d683d3 0xea414483b9022e))))) (q (q (q (q (w 0x1bec3de867509be 0x9943e3824b101a 0x1f5c06487c9047a 0x47e12687f90016) (w 0xe2c16381bb15ed 0x5546608b1b0e42 0xa241dd81e9023e 0x1ef403e83a909be)) (q (w 0x19d411e880d0df6 0x1f5c06487c90496 0x2e43d583910016 0x9343fc87c7003a) (w 0x10045c9401d84ca 0x11c004872d02f2 0x11a404c400981a6 0x2420f82670ade))) (q (q (w 0x34044138425171a 0x259c384876513ee 0x11c09186e5155a 0x293c109872102ae) (w 0x259a004c0d301f2 0x240918197132a 0x84c3908157008e 0x26c2004c0d301f2)) (q (w 0x9c01089a50cbe 0x267450b4021804a 0x240c98733135e 0x84c39081570042) (w 0x14ec467400981f2 0x2c32012c5770aea 0x3654260865f0cb6 0x14412e40278446)))) (q (q (q (w 0x11e3c8874500de 0x3532028c6d11bc5 0x1f645f9857508ce 0x76426e81510e52) (w 0x5c008801c8133 0x325c1a880118036 0x5e370842d16d2 0x31e40b681310039)) (q (w 0x6c15e801c8037 0x2104080801c8037 0x201409a816d02d2 0x3a416e82f48173) (w 0x214476801c8193 0x21609a816b0116 0x88c50483d91985 0xa5436a8d1311e6))) (q (q (w 0x19e2069c00b125a 0xa42074c00b0ba2 0x24d450588471992 0x34c49980e90d9e) (w 0x247c005892d0752 0x47e097827881a7 0x4bc65084b10039 0x227c4fe89811372)) (q (w 0x4c6195831e8247 0x19b4049837b11e6 0x55619588f282a3 0x23ca0b4c37b02d6) (w 0x5a409a816d86f6 0x16040a88169820e 0x5a20a8c8c10962 0xcac04241698116)))))) (q (q (q (q (q (w 0xf24122837b11e6 0x24c07084d5183a 0x23040a88c2302d2 0x34e06981238246) (w 0x157c17683c10d99 0x5461bd889f1372 0x1fa40b7806b04bd 0x33a405487890e8a)) (q (w 0x2f445ab821f0c0e 0x8f433a85950bce 0x2a61b983790592 0x227c2af89b5126a) (w 0x241453f893306f6 0xf4c0698865125e 0x17fa0b4c00b125a 0x1aac34089350b9e))) (q (q (w 0x1a3c5fa89b482df 0x6ee53f893282f3 0xc5c0bc89351992 0x2c1b5859702de) (w 0x766664828682f3 0x2fec10d82ab0ef5 0x92417683410502 0x24cc0ec8cc9053e)) (q (w 0x5e436786d5126a 0x4ec0a1801d018a 0x8da062c16911e6 0x24d436a89331992) (w 0x5bc1b541438d56 0x180c0a841438286 0x8f45e88b570436 0x24cc2f382c91992)))) (q (q (q (w 0x24d42ca867d0daa 0x50c47986750d56 0x1fa0a1c00b125a 0x26ca020c97f0082) (w 0x1c0413080c9029a 0x1f9411f82390e9a 0x17943398c870faa 0x88c66483f50082)) (q (w 0x18b449789050b2a 0x106164800b125a 0x1b3c0a6ccc91269 0x6ec06988650082) (w 0x5461508a1e8083 0x157c0b4c2591ae9 0xdec5fd889f03a2 0x24cc00586fd0efe))) (q (q (w 0x5442f3893482df 0x10453f89330bca 0x3214690817c82a3 0x18242af875709ae) (w 0xdec31a8d67113e 0x25b4404834706a6 0x24143a2874d02de 0x24b4070892f1182)) (q (w 0x5be49982c90016 0x227c2af81f502d1 0x97c03b884706f6 0xa1c479823d02de) (w 0x24cc164800b125a 0x3140a1804114fe 0x50e0a880d310ca 0x1408a822500fd))))) (q (q (q (q (w 0x50c1fa82a10d9e 0x384460804114fe 0x34c4328999018a 0x24ec03481f08083) (w 0xdcc3a787530e72 0x97c1ab8c5b06f2 0x1de43a1875d17f6 0xd3c16c892f120a)) (q (w 0x95c49a40698592 0x1f8435589c1190e 0x2b1c47987630656 0x220c07d82230362) (w 0x34e1d482e2818b 0x38644186ab126a 0x38419581b111e5 0x220c07d80c5123e))) (q (q (w 0x316005892d0082 0x386501897d1999 0xa540a1c00b0ba1 0x64a0a8c0c505ca) (w 0x1e920b4c1d31662 0x19d416f82bb0de2 0x87c3048169066e 0x338c1d784b50976)) (q (w 0x30842cf80391ace 0x208439b87df0dd6 0x1aa44128819103e 0x5441e985950bce) (w 0x24cc28c83550592 0x31412d82951baa 0x24bc482800b125a 0x3160a380411106)))) (q (q (q (w 0x29a4343821f01ed 0x179c5b982ab13ce 0x1bac3bd896d0592 0xd540ef8bfb0efe) (w 0x24b44828dd501ef 0x54653f89330016 0x5a64da855f04f1 0x23cc0b480f71269)) (q (w 0x29fc4998151050e 0x247c0208883120a 0x2194005892d09be 0x9d40c44151818a) (w 0x24d44da855b0076 0x24cc44182c911de 0x220c0ef891f14fe 0x137c0a8816990ca))) (q (q (w 0x10602080c510ca 0xc8c29a82331905 0x1814501898311f2 0x135c02e81cc82a3) (w 0x104190893682df 0x1de40e887a10272 0x4d40a8825309c6 0x24b43388147125e)) (q (w 0x1041e989370016 0xdf4479832b1266 0x24d40cc8041126e 0x5e61be88f28273) (w 0x24dc36d817d9a26 0x174459241898082 0x6241be88f30377 0x10449b800b0272))))))) (q (q (q (q (q (q (w 0x23146864139926a 0x5ac07281898446 0x4e41a7800b125a 0x247a0e9c32b026a) (w 0x33240e989330b9e 0x4e61978139164a 0x74e020837d126d 0x227a09cc13911e6)) (q (w 0x10449b8383015e 0x10449b817903b3 0xff2107c63b03d3 0x1d8c24f87e1170a) (w 0x88c02482f9108e 0x4e443281e901f2 0x7a4005892d069e 0x83e49a820f0b9e))) (q (q (w 0x11441c1809f09ad 0x23046428c1d07ee 0x74c4798041126e 0x227c0a089fa813f) (w 0x18dc3fe8a030706 0x11842498847059a 0x10449b86050ce2 0x24b42ca81991266)) (q (w 0x74c479820f0016 0x20a433b8322844b 0x8cc3f481410a52 0x1f9c614889f1106) (w 0xee41c182c901e2 0x3e411283fd07ee 0x24dc302867103d2 0x23cc005892d0082)))) (q (q (q (w 0x24cc09c886503a6 0x30a2112c20f0332 0xfdc1dc8bff13e2 0x2ffc6bb8184848b) (w 0x184c16b824508c2 0x7a407c8225013e 0x10449b86050b2e 0x664499800b125a)) (q (w 0x27e09c8865041e 0x347c3f281531a15 0x1f9c04f83a311a6 0x19c430281630592) (w 0x241407c800b125a 0x7a40208937125e 0x664499813910ca 0x2a0466c409f841e))) (q (q (w 0x219404f899882a7 0x15c192409f8272 0x16402a84d50cda 0x10449b8179013e) (w 0xc8c106825080ab 0x2c09a832b063e 0x154020893702f2 0x23cc174813080af)) (q (w 0x22c406809303a6 0x15e02a809f00ae 0x166174813b063d 0x97c3a18a0308a5) (w 0x24b4338809f00ce 0x22e02089370016 0x53c33787e91ab9 0x191c49a86990bca))))) (q (q (q (q (w 0xb2449981990c96 0x34a412882b70116 0x137c48f809f0466 0x24dc005892d0ce2) (w 0x15c43280f90082 0xc9402a880d0962 0xba44ac83b907e2 0x12c409d8c4b167e)) (q (w 0x2c02a809f101a 0x219426f891f03b2 0x88c024405580ae 0x7640cc8935069e) (w 0x247c02a8089108e 0x27c02b886509be 0x1d144ee80c88117 0x1f9c0b1826115d6))) (q (q (w 0x24cc302822306ee 0x22442382c70116 0x24140ec8055003e 0x247c04f8067125e) (w 0x2c496867109be 0x15c4328041126e 0x7e020893702f2 0x10603882211489)) (q (w 0x1a3c0db82270609 0x15e3808dea80ab 0x293469f8e15182d 0x147400840718b2a) (w 0x1524545408b8a46 0x37bc16986488127 0xc3c5dc409f8536 0x48624481208263)))) (q (q (q (w 0x4209cc79510dd 0x17ec324413b8912 0x2da4008414f892a 0x6de2af8d7482f3) (w 0x13420e9c2bf0805 0x1b2c3328b450e26 0x13a427541d98d92 0x83607f801083d3)) (q (w 0x42107c5f70021 0x9040908201085a 0x1ab2090c54b0db2 0x17e45dc422588ce) (w 0x30dc00886b90aaa 0x1446d186d10c3a 0x1484098422790de 0x1446d180110aaa))) (q (q (w 0x16f2028c6d10c3a 0x17b43544131807a 0x19603282fb15de 0x13fa122c5550021) (w 0xc5447942498cb6 0x95e24a8010849b 0x966431830110d9 0x13c2133cd970d99)) (q (w 0xc8c18f86cd1c0a 0x30c296426784ce 0xef456c4281836a 0x99e3338266851b) (w 0x7346e7805b0169 0x16e0a081b70422 0x135c33283b901c1 0xadc12840b589a6)))))) (q (q (q (q (q (w 0x19b403086cd064a 0x6de56b828081c3 0x8465fd81d11ae9 0x23f2148c1dd1919) (w 0x16a14ac8a900b6 0xa862af829983ea 0x4d44fa80e109ad 0x6e402801a81c3)) (q (w 0x3be2ac817f01dd 0x290413082a91609 0x154122417f8446 0x1563688c6b0c3a) (w 0x832122c06f0391 0x152c36c8b79030e 0x284c25e82f8830f 0x25841a78c550446))) (q (q (w 0xa8e1a78a20841b 0x17e695805f09b1 0x6400780150039 0x56133831e801f) (w 0x5200cc4410021 0x67442540158282 0x40408387c084cf 0xaa624680108203)) (q (w 0x29e47e80a7107d 0x2502134c47504d1 0x732159c92b1a1a 0x7d40a080b10aba) (w 0xad616088ce8163 0x11b42b482c10805 0x9141f242b78a6e 0x724663424587ba)))) (q (q (q (w 0xaee11189308393 0x976037823f04b9 0xee41de81c909b1 0x31fc00a88a88393) (w 0x21a00ac8fd12a6 0x277445a4087826a 0xe3c4ba877b023a 0x2fac3ad81d319ba)) (q (w 0x7b407c84dd08ce 0x278400c89ce823b 0xd0c55483410696 0x3c6d082a50682) (w 0x20c464e85408033 0x74e33887d90fe2 0x263c4da8555041d 0x1b3c039420f8c3a))) (q (q (w 0x42039c20f0016 0x231446942a5882e 0x17c6e742bd8446 0x90c3648e1f0cca) (w 0x17e36a800b0282 0xdfc0dc8d3b12e9 0x3e40f6853d0eb6 0xd0c55180988373)) (q (w 0x7b4513871d0696 0x2a4a04cc2c901f2 0x1f941a583430e9a 0x90e16488d30dd2) (w 0xd0c35b87a30669 0xb2451383410696 0x25843d18d82857f 0x289c469834b0686))))) (q (q (q (q (w 0x378404842c58592 0x25044c789b50aaa 0x24600581b50706 0x244450812f0475) (w 0x91c094884903fe 0x39407c84bd10ce 0x221449084db0a02 0x246007800b0a1e)) (q (w 0x25205cc32b0171 0x24fc49084db0122 0x1ba2048c00b0a1a 0xc641a088a103ba) (w 0x24f4164893f000a 0xdf447a423b8016 0x22840f98bb5059b 0x219c11d89410706))) (q (q (w 0x140407280f9097a 0x8ee005850f110a 0xd0445081dd144d 0x2c49e80050632) (w 0x2fac4d3802485a7 0x1ac06486f506b2 0x102438e8cb713ba 0x13740f682c90446)) (q (w 0x140c484893906fa 0x6ac16640258016 0x9443381f3025e 0xb4c4a083831142) (w 0x24428788850476 0x143449f8501127a 0x91c42440258016 0x7cc0978c4d02be)))) (q (q (q (w 0x3e425e88670252 0x66449084db01ca 0x143c44283831142 0x2c280820f1282) (w 0x248426d8095001e 0x143449f80250332 0x2bac3f340258016 0x19c4164837702c6)) (q (w 0x62c14a40918c0a 0x7440ee874d18fe 0x88c46982430fca 0x6ae4a9894f128e) (w 0x59c097890d089d 0x91c42781ff16ba 0x2c49481290482 0x2c0d5416781ca))) (q (q (w 0x3b44a3894f0122 0x3e436184bd01fa 0x2bbc30386368357 0x8fc121893b0ad6) (w 0x1d343ff8b09187e 0x140c46987e512c2 0x12f407e80ed0a16 0x8ee16480f90d86)) (q (w 0x23ea121c1350171 0x263c68985e50046 0x8ec4a8886d0fba 0x6ae0d580f90a02) (w 0x233a14ac1f30485 0x269c0e882c1150a 0x1f8c12187831406 0x234c47d87e50fb6)))))))) (q (q (q (q (q (q (w 0x1b0c25e84b906fa 0x250c07c886d0ce2 0x222a0d5c1ab0476 0x6ae28781ab0476) (w 0x137416481b90131 0x22a463f82988133 0x13745f4884f0132 0x254c48b80a50446)) (q (w 0x4da0dcc1b111fa 0x12dc403837f134e 0x11ec3d182c5030a 0x289c427834b0686) (w 0x90c00a81d103fe 0x23f40dc886f0656 0x142c281800b122e 0x560d581b1014a))) (q (q (w 0x6cc21f803f035d 0x121c2f28c850146 0x5040fa84d513da 0x22ac332869114c6) (w 0x214404c82bf0f46 0xd0c002891b1256 0x2fa451383410696 0x29411182c903da)) (q (w 0xfe00780950362 0x1a3c18c80c3057d 0x23fa04cc6c310e2 0x137401f8a810d56) (w 0xfe0d885650132 0x7440f98263057d 0x4d419582430d56 0xafa04cc1470d86)))) (q (q (q (w 0x23fc34789b50522 0xfc0a386c30132 0x159428081b1002a 0x560d5850b0a06) (w 0xfe1bf83750239 0xbe204cc2af049d 0x17941a082231b4a 0x254408ec98f000a)) (q (w 0x6ac2808015129e 0x260c40e8bfe802b 0x61440487fd0e02 0x27a209bc29317d6) (w 0x1b0c1cb839309ba 0x1d643a78773026e 0x58c3f382390eae 0x19c4111859506ee))) (q (q (w 0x4de16483830c0a 0x142c2818cb5014a 0x273a0d7c0150356 0x95411c870103a6) (w 0x19c438e8c9b0fce 0xe2c30884dd0446 0x137406a834b0686 0x78a06ac22303da)) (q (w 0x354436824303e6 0x142c28181b111f6 0x250c48980150356 0x74c15a4015835e) (w 0x7b439387290f02 0x4dc44741af89ba 0xf84443888b00e6 0x143c28581ab002a))))) (q (q (q (q (w 0x9428685010a06 0x1f40d78156802b 0x17a0d5c4dd03da 0x240406a405f8abe) (w 0x6be095809510c6 0x2a740238e151b09 0x1f6c3f189611406 0x12f4361886311a6)) (q (w 0xdf405281af01f2 0x88c28585030ce2 0x83c17b812b0b2a 0x27920d7c5010332) (w 0x6ce1118d1f0cbe 0x3544948a7f12a5 0x251c066886f0272 0x142c28181af122e))) (q (q (w 0xe0c0538896835f 0x23c45688095048e 0x1f92053c37d147a 0xacc47f801900ae) (w 0x83c68980a71296 0x2c28086db0332 0x51c361850b0a06 0x7cc2664019835e)) (q (w 0x15e1be88fd0486 0x1b9c51781670365 0x29fc02b89530a02 0x6bc00c805712a6) (w 0xd240d588528033 0x15e287888710fa 0x15c689837d1615 0x1b6c0cc8d550736)))) (q (q (q (w 0x5400c83e100e6 0x56280850d004a 0xd4200cc1a31259 0x95c012c6e1059e) (w 0x15e0e186e11b7a 0xd3c0f180791375 0xd6c36440798a6a 0x56c2a58587007a)) (q (w 0x66404740a78dae 0x56c0be886482b7 0x59e36d820f126e 0xe8c22b80f90579) (w 0x36f42c881a7087e 0x278424a81190682 0x70c1f480110bee 0x6436d820f02ce))) (q (q (w 0x7a428d41678016 0x1bc45ff87c30eba 0x10841d882391a16 0x6cc1bb81630fce) (w 0x64433886050b2a 0x7c00580190d36 0xb241998905125e 0x5f628081671266)) (q (w 0x640be811d126d 0x47619985010016 0x32d447983210485 0x48c074417d8322) (w 0x640be89370d9e 0x59c08e89330016 0x43a08ec501002a 0x21341b0886d00ee)))))) (q (q (w 0x43e36e81c71396 0x202435a878300c5 0x118401e818506b6 0x18e2c5858703a2) (w 0x22640de827b0649 0x2d8c119803d0bca 0x4411187e70ba2 0x19c430280630a92)) (q (w 0x272c41c83e90016 0x1cc454086dd038e 0x20a43a24191821e 0x21c442880f91496) (w 0x64411185d10636 0x1b740e3800b021e 0x1919072 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1491011),(1,1842008535035191302),(2,140204712886460),(3,4612235510914550005789),(4,11601851317854410308559371451457149022976398794775),(5,231),(6,77077876451019965911507096),(7,163),(8,14631420108),(9,38388006967747942606970946),(10,6510321717),(11,132506252460192),(12,1139537160098857056),(13,6789226065828122902674),(14,9798992004),(15,15033172057),(16,227799103071303192964608630789),(17,59380540563509),(18,132506252443867),(19,486439343196905492),(21,59847953106111429574983815),(22,13208332659427186745388),(23,140202833289268),(24,138548733771828),(25,12281348129),(26,68727664386080),(27,563003284903239712),(28,202318529044590),(29,9408979020253958357180),(30,123709689569481),(31,18777495616067495222851165422025433113),(32,2213848006015353782277),(33,9408920465210988494996),(34,227807566622136300878310850568),(35,15348087426230293659655),(36,270245117116489745),(37,1468216364308684809),(38,1032474032692824206154618011654),(39,108210298300759652438523911),(40,1148557009374953629),(41,255044967938511261152081117216),(42,1148557009374953524),(43,1085491220019650713),(44,12349530259),(45,77077876473537962840424607),(46,126457260597391),(47,1148550409553895583),(48,109413689344135),(49,5192923325716242693544020315873390),(50,980563363679079550956335546428),(52,560822561605169569353669009891656703639576),(54,7241082702925061652800180282695705),(56,32705069114395362073534234682714558508939367448642),(57,1148557007965618229),(58,140203370750152),(60,72544035683541243722178613),(63,1139542661952815261),(66,905324692453400724),(67,100615447625752),(69,139103322218702),(70,905324141086974097),(71,1008916274136653849),(72,314470926044064353774047739908),(73,1153054010859290831),(74,48383411003412),(75,1085469776657268881),(76,126456052457639),(77,140202833838240),(79,348491351847953545823378260834463079841936),(82,876598),(83,140203169423580),(84,309519165886922835973858844697),(85,95043462300521792334962140848132396646273478987816980),(87,12282224692),(88,932345738851229841),(89,86871888822305),(90,15238159144844926967863),(91,1153045213423575185),(92,824246703276368022),(93,126456052301926),(94,455615737116792050061920665652),(95,4612082372579938213896),(96,109961767018568),(97,123155906756641),(98,1148541060550230105),(99,72543851117021866593648692),(100,1387137824704372755),(101,1139543211977056444),(102,1134990677303009301),(103,15976492714780099272757),(104,108210298836690758753771558),(105,68724376117277),(106,21103644623548494424083110004133142548),(107,140202833256595),(108,138553499295951),(109,123155772538913),(110,123155504037921),(111,86871619592216),(112,9408965503957450809497),(113,1153061707440529568),(115,17047142558),(116,17181835464),(117,140201021399193),(119,631415614701629079690111230004),(120,62125963976729),(121,6612380004436829971125920384745478),(122,26598581879521260597354501),(123,4612194981814559023129),(127,1139543211977195725),(128,9371653138708589232254),(129,34155733486843119746056209),(130,86321663205428),(132,86321931657268),(133,84122639835188),(134,86321663090740),(135,626470203729605008258623209525),(136,85772108734517),(137,6789122480837670002741),(138,140204712763580),(140,9445746390018416697501),(141,38388006967747942606929992),(142,1139533861563899957),(143,1008890439304740919),(144,631425591254546256987340120217),(145,9408848394419858251872),(146,9335047910076594757686),(147,1139494825210150966),(148,13423026323),(149,109961364119641),(150,6267898465674821210152483607781429),(152,8302025744947577356447),(155,2576145826152975325748932391641108),(156,1134990677303173173),(157,1085491219885859020),(158,1148550411231920336),(161,16108036296),(162,14899470483),(164,594280738806797241836924076086),(165,8707709976289488240677),(166,1135030258983764021),(167,77380144857960215316136109),(168,1022594089789610320757422694503),(169,1139543209090940981),(170,1008908031625003062),(172,1148540510726971416),(173,9335137991958974603289),(175,522459663867091640850098307217),(176,11400551762193883242546),(177,508967237945040941),(178,9445746389468392661145),(179,9335137989764045340725),(180,77077285844422742963191861),(182,123157516910623),(183,8486502182985571491990),(187,1013431426018943109),(188,9445818456959176245408),(189,13892837511),(190,554644593583545943187033686069),(191,10921796606005218811952),(192,4612194979066518511664),(193,563000535520026653),(194,202317723713616),(195,140204713058529),(196,463910897820540948),(197,1333127619021299748),(198,7564070381167729320071),(199,572025879736934494),(200,626470203729605008258623135797),(202,138549069316151),(204,16980517065),(205,113812943659161),(206,569512871704852527901645709457),(207,1153045213557817489),(208,72845344589573134576918664),(209,1139537164662710374),(212,9335065932722716860578),(214,17181958363),(216,56628540252180),(217,463919144694620180),(219,419274403570084776072127224182162426372116),(221,1080990367829385369),(223,1387141674270367773),(224,77380144799411770892738717),(225,132506252443855),(226,72845455265533977341075596),(228,3791428879417206838845243984462707676099960850),(229,32038969437727573229608966),(231,6789122479187865673780),(234,12544348973408136609812),(236,1153061707776245960),(237,140204713058542),(241,131951999574128),(242,106389641527148872808505361),(245,10330613578821393350673),(259,108510538182926859311177781),(260,14094924830807268581459),(261,132506251894836),(262,126041880925125564533833781),(263,140204713058524),(264,53174292464888129770479564605247856700),(265,15384998937022022721556),(266,1261056275853246481),(267,67102135271651103913255057),(268,17181122612),(274,106389641527145573401231391),(275,77077913060745599389761560),(276,37782326473742674372927548),(277,8855342480071494672436),(278,169328817643570),(279,16913277052),(280,9445881516146965102751),(282,4686036006804967096368),(283,12282150964),(288,140203169374408),(289,100616052646041),(290,6652892820490154328289962390765586),(292,15237542086270538792998),(293,6509985817),(294,8264961083725333315637),(296,126455515504774),(297,8855342480073038233753),(300,8855337958877331988504),(301,12416393268),(302,1333122119449739271),(306,80273342496821),(307,313096667903947665899192941115969595744401),(308,13577375657532226019401),(309,101167351906356),(310,123708346982553),(311,463924641715904565),(312,27807987382033601137901576),(313,3800466178930456690708),(314,103915594154037),(315,436878304268910621),(316,123155906297911),(318,102266259734690),(320,5679629332103159820520974276878361),(321,572013782424281141),(322,846777896961998900),(323,12416639028),(324,292184982358160579810591817753),(325,846774597487591476),(326,99136086636484344523857927),(329,122408425186410819356295234),(330,100615985537177),(331,487335527000796358574159869920458037362708),(333,1144045712428351662),(334,1148557005482639412),(335,12282388532),(336,77077876473516520753045649),(337,4612235508163019161636),(338,14631419981),(339,9445818456959310045329),(340,1085487370991141009),(341,1878069771674026020),(342,13208400243661388660783),(344,8301759996275745603605),(345,13135225821243812855861),(347,53171695959888906963168605208712855605),(348,9334881264244320411700),(349,1878051628054552629),(350,463908149041471508),(353,6789108968389319229585),(357,1333127614658977809),(358,126456052047974),(368,100616321007668),(370,15570509876),(371,9445872500154033217681),(382,463909248217513992),(383,138546787024920),(387,126037453499309721131712564),(388,1139543210634485812),(389,1139534415615606897),(400,725163661169786908),(403,633902378027445679918240997428),(404,12282028084),(406,631422264347052794260856381492),(407,12282175540),(409,1008889885857587221),(412,123709152682185),(413,711652307565264917),(414,17114661089),(418,122113314206249756458745885),(420,85772107948053),(424,15101288648),(430,140754603188431),(431,5608481308422950846488),(432,1080947480969256981),(435,93096733982840337333674037),(436,1139511871331786804),(437,17181368372),(439,436899746289197073),(440,557140121105095484698547978397),(450,554652147525104493667524509749),(452,169328750534681),(458,1612358493171146819),(460,126037305763245688489779252),(464,138546049187893),(467,65969835572562788630125600061901938694),(475,17114734824),(479,3925102674868556391585732791224401286610026526),(482,8389402649),(483,15570755636),(485,886463600268635350713087148104),(486,10957829882434621448236),(487,4612194984565082947613),(491,9298239960630583631925),(493,228706002370592),(495,309517049787010571166397349932),(496,138548934877277),(497,42374030941390697243467870422810296372),(499,77380624540860125906468990),(500,16980386011),(501,563012082002559005),(502,108207051741363274258890775),(506,16912449632),(509,1878069771674378308),(511,38085074288842913716994078),(513,15053020595190753755202),(516,125732454681519731746709536),(519,29319919527920163138961440),(526,14094557334),(527,119688342092277903713206338),(532,1207024624592855044),(536,100066162368566),(540,905310946544746641),(545,101167352135719),(546,140204711977021),(549,196819494232119),(559,900805690938064921),(614,138549069340796),(634,1148541613527785617),(635,9371954909023969722518),(637,106389051208812818512216095),(638,68725986730009),(642,139654889177143),(662,693278461780956960356330364953),(665,1153045213558153376),(680,76473450434700800018735264),(704,7785431311701242953865),(710,67101729398243836627697809),(716,5192923331761277016428560355983380),(745,1616862093603905639),(750,1531292598890332233),(753,23891558405),(762,572025879736934470),(766,1531277205123473481),(773,14698143897),(776,314470321470415540720478142508),(778,13503584177088541343790),(781,1531277205727543364),(782,140204713058511),(792,819740897712709653),(799,68725382750237),(800,8302034753246343700625),(801,1144046255204180021),(829,12986944727638820331537),(843,13208400238163494838351),(846,4685981958110873935925),(853,17114833080),(865,548888),(884,306277763567190048),(885,3481969),(889,1823994134176776196),(892,15385147558008749203476),(893,16175079625),(894,3481897),(896,3547445),(904,10330613559580409667606),(915,3514649),(916,3547417),(920,16980385976),(922,3514653),(925,3318049),(934,3547433),(935,1769972931565568044),(937,1783483730447679532),(938,563012083076276249),(939,1819512527466643500),(952,9335178533710866424028),(955,37783433282890696573395004),(961,3547457),(964,3318087),(970,4899381273),(973,12987070831177568550941),(977,279808000370424893023302664236),(984,1144000075715223573),(990,900800198816596040),(1007,3449189),(1008,3481957),(1011,4353927053982870929446),(1020,684627416702812184),(1026,828750302635278469),(1029,17114833128),(1043,12544222867670365020189),(1044,15385737618081358192660),(1047,139648580960311),(1052,16980443361),(1061,999914579286220959),(1072,138548934582325),(1083,196820501061679),(1100,71334740861516989435453573),(1112,12987016787981637361696),(1115,1148541614802854045),(1117,180325276262425),(1124,139103321907353),(1129,195719982514229),(1133,222109872504876),(1138,108207052034124189080076391),(1157,1657386792662081553),(1160,7220780482351403536133221339480100),(1162,140754603188446),(1166,139651399532613),(1181,1787965339506745350),(1186,14899790003),(1188,17114833121),(1190,15436406927),(1200,3416421),(1201,508966138433634340),(1205,3383607),(1206,3416445),(1211,106390158035981836896297033),(1213,544759509646406076895413289100),(1216,140201826705561),(1217,3383679),(1219,123708951306390),(1220,1261023840260243464),(1223,140204713017564),(1227,4612194984565083176992),(1232,3416405),(1235,3514721),(1242,17114833118),(1244,140201222725767),(1245,126454441435238),(1247,175928370495505),(1249,139650191573023),(1253,16107307057),(1255,262470492037476332793191841836),(1257,905332937381265540),(1261,15385147558008279416877),(1262,3416373),(1265,140202431004822),(1275,3514709),(1276,1134990675491397656),(1280,1144046804959764569),(1281,3383655),(1287,828762946816860199),(1289,1878069770264739893),(1294,175925887229969),(1298,37783433282875301464145940),(1299,508939746798731284),(1302,109961364504585),(1303,1135017065582436441),(1309,101708449873944),(1310,900819987542515766),(1315,508939746798878758),(1317,1333127614524760081),(1318,195720318345289),(1319,13023838213585336967197),(1320,1657393389933035568),(1322,86871619936289),(1324,86871620182040),(1325,3449161),(1327,240188176162202194881391362056),(1328,1531274456747098185),(1334,3449129),(1340,100065759715352),(1341,139102919057565),(1343,17114734793),(1344,101717040627765),(1352,1080963974516547638),(1358,3514697),(1360,34155733468820477919412232),(1367,169328817643540),(1368,563000536862203924),(1369,563000536862203929),(1370,15348087403687419478024),(1371,1531274456746844180),(1375,905324692453376135),(1378,10067107923),(1379,169328347684884),(1382,1004412676522704926),(1384,109963377156150),(1385,1333105625097617433),(1387,169328347815956),(1391,10330793722806957973524),(1394,13577312604388260708369),(1397,262474420603587145679784525828),(1399,14610298737421724516418),(1403,15385147558010628374588),(1405,819740904289386517),(1408,217895582757038166813528195080),(1411,3481929),(1412,162735304646694),(1413,819740900598718518),(1416,1144052852273717341),(1417,101167351906355),(1419,900799097895395409),(1422,39881383643390443131807643919503704200),(1423,3579082729848782159889),(1426,15570755737),(1429,175930249289745),(1441,7220817622970876512676089870794788),(1445,1153045213624926367),(1450,8486484173537817460935),(1451,292188005484523999757662027814),(1453,122059079540889),(1457,4169459615997909925924),(1460,1153054010859184288),(1461,140754468741339),(1462,828749752879423623),(1475,208915598770235),(1476,29319845722925072617046036),(1478,3911083585281550499844),(1479,841831266642875643820152881158),(1481,841831266642875643816595996676),(1489,1612353545167495206),(1490,140202833756310),(1492,13577375657532561612848),(1493,1445724208050872380),(1494,2213848007116409045024),(1495,1711437685778513980),(1496,17114603704),(1498,824246703410585748),(1499,1135007172124975158),(1501,1135033560404377661),(1503,8302034745000006516893),(1504,9335047906772287815708),(1512,486445388296224804),(1513,119996218169786276178550809),(1516,27808540784355812424450056),(1518,828750302635262087),(1519,828750303037956244),(1524,396336560095789073),(1527,16845947030),(1529,12986944727089064181791),(1531,1711436585126076507),(1533,175929444237344),(1535,169328347856916),(1536,2393604140929036111538690053242918),(1537,1135007168165814326),(1542,12987079838376621965344),(1548,194067023839240),(1551,1612353544697462839),(1556,1612358493171146822),(1560,1657386792661884945),(1565,1022632168554671294810721402902),(1566,896302094599389212),(1574,69520983161160032230490260),(1575,139654083772471),(1584,14698143894),(1585,169328347856925),(1588,1153054010858791057),(1598,140754603163807),(1603,195720318345252),(1608,725163659088871452),(1612,154484605239304),(1615,100617260679327),(1622,487303957775049238012145730433519987081220),(1623,72845418376549429549342860),(1626,572019281995685941),(1629,1153045213423599775),(1630,196819964190775),(1631,59485346408087065186885385774189346820),(1633,463908148705787912),(1634,139653413060710),(1636,8389533749),(1641,279807093454717276362448961568),(1644,16980517048),(1647,1044947826981871749),(1652,222108462800940),(1654,8191300224714951295122),(1670,195719982555189),(1673,17181368473),(1682,23891304501),(1688,15975119085003149058056),(1689,227056533954615),(1690,175925887180817),(1692,59243416400319521383055493),(1698,725166961448943632),(1699,725163654659670032),(1700,48664909452135469047595036),(1706,1144000075715584093),(1724,309517049787010571166598676524),(1727,29319919527920164615618580),(1735,828748100188831772),(1737,12101501009900731924497),(1742,15101288598),(1749,1139540462795194525),(1750,59485346398182636960752523738284916740),(1752,62569327476838052316414088),(1753,11807303344999421444116),(1756,67705749572679284164395062),(1758,9445746396615687774361),(1766,16174883000),(1769,85772108308513),(1774,1035913683047718933),(1775,162732620152849),(1784,819740898182479925),(1787,1387190602873348132),(1788,6715340008692214317072),(1790,169330361204789),(1792,9371981886635228192821),(1796,140202833756358),(1799,99135717634039529469452356),(1808,1035942826683719814)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2751070 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6446de803d01d1 0x474074c6dd07d2 0x54280801902ce 0xba464f40198016) (w 0x6340e28251003a 0x7d400880a319be 0x504630849f0162 0xff2051c5cf0016)) (q (w 0x127c39380c315be 0x211c3b280a30b9e 0xbe447983a3123e 0x6c415e818917d2) (w 0x7c1fa834f0446 0x2194199800b125a 0x155c13382168187 0x47600781f5095e))) (q (q (w 0x16a061c0c31265 0x534061405b8abe 0xe12061c0150032 0x48c075891f0772) (w 0x90c479837d126e 0x2c496834f03e6 0x1dec4ee820c8247 0x211c005834f143a)) (q (w 0x227c0b6824303fe 0x641fa80c30246 0x12441b40c3802a 0xd3c111838310aa) (w 0xaf425b8be88247 0x2144438822301f2 0x4f408c81231282 0x940088495016e)))) (q (q (q (w 0x2c28081c30dc2 0x19044264119869e 0x21b40c48049124e 0x88c664893d06c2) (w 0x2c2a68049869e 0x1e603c80488247 0x1e209eccc91279 0x32fa03cc1230016)) (q (w 0x2b5c17987a30ca6 0x1dec50189dd0712 0xb241c780410ef2 0x254448d894b03ae) (w 0x59e43880f91156 0x2c0b3854b0091 0x1e409e8123069e 0x141c00585010232))) (q (q (w 0x5400c83f50a2a 0x2b440a440498186 0x16241b8846106fa 0x2c2a6826d0c16) (w 0x3c02b82010486 0x4661be843080f3 0x1404100824300f2 0x15c45b864280f3)) (q (w 0x26c4e188aa80af 0x804121807900ae 0x641fa85010092 0x29a00cc0c3002a) (w 0x277456340498016 0x56c4998bfb0ef6 0x219428c83f5069a 0x15e1a4888301b6))))) (q (q (q (q (w 0x9f414d8097029d 0x1dc413a809f0d26 0x442fb84950196 0x1b74039800b0386) (w 0x388203cc00f07d2 0x135c01e866d00c2 0x15340a0858709a6 0x1861f486dd0016)) (q (w 0x2a04030807903c5 0x21ca04bc5010e62 0x25c52c838301e2 0x14043988a8100c2) (w 0x14b42f58c86812f 0x1d8c39084b70fc2 0x88c5638829057a 0x250448d88ab069a))) (q (q (w 0x25c447887112a2 0x29403c80610166 0x1cc436e8a81061a 0x2c28083f500e6) (w 0x2aba04bc0570692 0x1b8422f85cf025a 0x3324445409b869e 0x214c44785190136)) (q (w 0x1241a480970a32 0x6400a850100ae 0x222c65a887a80af 0x66404a891e812f) (w 0x1d74563409b803e 0x23cc09a832b02a2 0x3ec04d8933196a 0x24b449b867107ea)))) (q (q (q (w 0x14641fa80730016 0x1642039c5011106 0xfd424a85190642 0x1b8401280790022) (w 0x9603985010386 0x1814031854d0861 0xfa4464837d11f6 0x6a031c00b0dba)) (q (w 0xcac1c180591922 0xfd428c8097026a 0x94039850100c6 0xdf409383f4804b) (w 0x2c01288850a32 0x23240d888fe804b 0x1ec44a0851907ea 0x1240058025111e))) (q (q (w 0x6402b850100e6 0x15440084015802a 0x1b7c2a681f70382 0x2dac04980108033) (w 0x20e2012c6df01fe 0x2fcc01f40578286 0xfe0f688b10aee 0x15dc20c829311b5)) (q (w 0x1f646d984c70ae2 0x1ca44ee89a10f02 0x3e40f687210e4e 0x24390871080e7) (w 0x260f080f90426 0x27744d08ab717fd 0x25e2f280268127 0x1f643948701036d)))))) (q (q (q (q (q (w 0x2534192403f807e 0x17602e884b0cda 0x26e4c38d9d0021 0xcb204fc00f064d) (w 0x3c2c640a7801e 0x32e007829c8187 0x57a07fc00f0b01 0x3c1184123801e)) (q (w 0x4b600781a8824f 0xf8a09ec00f13a5 0x3c0284143801e 0x526007822680a3) (w 0x152077c00f01dd 0xa4656400f801e 0x234c2ca86710c22 0x15602e81cc8053))) (q (q (w 0x15da02ec1510ff9 0x242a0a7c4db149e 0x19c430281510ffa 0x260433280e082b7) (w 0x17431b40e18abe 0x15202ec6050ce2 0x2e3202ac13503f6 0x196c02785af0776)) (q (w 0x131c41383ab074a 0x1dac3f4876513ee 0x19d416c8213037e 0xada027c4db01f6) (w 0x53c2b889770ef6 0x79c1a68a4f0426 0x383a0afc4db01f6 0x2c4c631416788c6)))) (q (q (q (w 0xd345d788250e02 0xf546d68c6282db 0x87411087011406 0x209440c863f0306) (w 0x19c43428baf144a 0xa20c1c0fb069a 0xa3c0ba817302e2 0x1cd46438193032e)) (q (w 0x1d941d78a030fc2 0xbe415e875d0ec6 0x48a014c22301f6 0x132091cc4d0962) (w 0x1f3c1de83bb1a62 0x7bc33d8a5f0fb2 0x13603d8477058e 0xd2c3a7873d02fd))) (q (q (w 0xdec5fd837506fe 0x15dc3ec87830e9a 0x5ce0ee82c908ea 0x2e22004c34d0011) (w 0xe34109417588ea 0x219c0ba82690ffe 0x72412241758016 0x25dc2b685350a6e)) (q (w 0x5044d08a5b134e 0x21743ff8801100e 0xe0c65a826910aa 0x5d4076886908ea) (w 0x7b416480aa82eb 0x1e5449540ab81f2 0x24ec4b6806482ff 0x97c1de83bb0e8a))))) (q (q (q (q (w 0x196164834f1542 0x6c20c4c9db0ed5 0xdf44a5418d81f2 0x5d44334191814a) (w 0x1e54095886d0016 0x69e2e8880a82eb 0x1e54005817510e2 0x6260c48ce882eb)) (q (w 0x16e0e8805b14a9 0x1e540ba825910dd 0x4ac0554175802a 0x218c00a86050ce2) (w 0x249c49089231202 0x24aa0d4c00b02ea 0x5d400581a9034e 0x24a40958ab28353))) (q (q (w 0x540ba88630352 0xe54380829682eb 0x28943f48825043a 0x6a634286f90d4a) (w 0xd340ef82131569 0x174441c41ab81f2 0x6be005817510ca 0x21c158854d02dd)) (q (w 0xd3c1c181a914b2 0x32d442e81af07ea 0x219c436886510e2 0x5d400a879510d2) (w 0x15c48f41a98016 0x239202bc1a902ea 0x1be444e87e90a9a 0x15c494834f0706)))) (q (q (q (w 0x19c407c8cb511e2 0x2484493892b0c0a 0x540d48863123e 0x69a02bc00b02ea) (w 0x2acc1fa41a78016 0x5400f8865034e 0x7620bac05702ea 0x2c0d4c54b0dae)) (q (w 0x250202bc05702ea 0x53a0bac00b06fa 0x1f320a7c1e7069a 0x15b46bf83b90492) (w 0x73404c85350056 0x20405681f9163a 0x48c08080e502f6 0x21440fc814f111e))) (q (q (w 0x22ac26d812f009a 0x32d41bd823d0cea 0x2c18681750322 0xa54450402b88ea) (w 0x2c47a8173110a 0xe9c20f4081814a 0xa342b689770bfa 0x260c52d89a70412)) (q (w 0x200440389a11406 0x11d413487ff0ffa 0x7fc121409989b6 0x23fc4478851015b) (w 0x53c040804d0132 0x11d401580a509b6 0x6a015c1470d86 0x5443bc8bfb03a2))))))) (q (q (q (q (q (q (w 0x23cc1a681350656 0x19c40be8cb51106 0x4a4015892d126e 0x32ec5aa401b8016) (w 0xae0fd826d1696 0x5ba040c52701d1 0x22ac097854d03f6 0x2c0ba8cb506f6)) (q (w 0x153402a409980ae 0x2c47a8cc500ab 0x1b74015843081d3 0x4061a8800b1192) (w 0x17bc0f8873b11b5 0x1bac5fd8ba91862 0x2ebc41288210f06 0x8bc1c1834f0306))) (q (q (w 0x51c36186050202 0x40605282c90aca 0x8ba02ac00b00a9 0x40447f88c91992) (w 0x15c00d809901d2 0x351c121401b802a 0x57c02683831116 0x24f40a386c309b6)) (q (w 0xdf447d89430016 0x78a04cc9511266 0x26462788fb00aa 0x15c00a801b12a2) (w 0x351c09781228037 0x221445080e51092 0x53c0b98ab1163e 0x24fc23a834f09b6)))) (q (q (q (w 0x2e3a04cc939125a 0xd3c177806f145e 0x181c108818b04be 0x1de43a187af0bae) (w 0xee433280b51802 0x4bc07589810abe 0x3a633a823d0592 0x45c37981890625)) (q (w 0x3f4032812300de 0x351c43980e501da 0x1340a78ab1106e 0x3a445188a909b6) (w 0x51c361847506f6 0x19633a823d05b2 0x47c2af80b500d1 0x24d413c863f06f6))) (q (q (w 0x8f40a38065003e 0x19600581a70132 0x2232034c0e50245 0x1be47e884f015a) (w 0x136c026814f1992 0x69c04c80a508ea 0x69c0a6800b00ca 0x222a032c00b0352)) (q (w 0x7544268d4700d2 0x1ebc26d804d009e 0x26042af80b50952 0x8f41bd88a7025e) (w 0x13e1a78943127a 0x253a034c00b0375 0x2c49981a7009e 0x6a4032806911f6))))) (q (q (q (q (w 0x15c00580150036 0x2db440287bc8037 0xe0c58b889d03f2 0x247c02a80c0809f) (w 0x4d4195805d009e 0x4a44958cb511e2 0x249c164800b1242 0x1b3c1a78928809f)) (q (w 0x19943bc8c7d0422 0x2b340978981016a 0x2c490837b113a 0x1a447886bb124e) (w 0x6e02b801b009e 0x157c4dc81450ff1 0x291c19883cc809f 0x380411e85eb1612))) (q (q (w 0xb644a0895100ab 0x2aa02bc00b06fa 0x181433884dd0d3a 0x3e426e809280bb) (w 0x2c43381ed0812 0x1a2c0794065814a 0x24ec14981370802 0x1d3c3a987570f0e)) (q (w 0x17a4034c239047e 0xddc5b181630fce 0x181402e86c30446 0xf4c16480650ce2) (w 0x2202ec057014a 0x303406a400989ba 0x6cc04984230f9e 0xd8426e8065804e)))) (q (q (q (w 0x21b449e891303da 0x294005801500ba 0xffa02ec01b00ae 0x1d141408b090472) (w 0x24c1a583430e42 0x7b407c84dd144e 0x21c44a0891b12a2 0x2c00a856500ba)) (q (w 0x221202ec057014a 0x26649681a301e2 0x1ffc1e586970309 0x165430286710fd2) (w 0x34942f180908157 0x2ac4ee89610192 0x1f9c11c874f0f0e 0x88c2ca837702c6))) (q (q (w 0x2c04c86710c0a 0xb2402b80a507a6 0x1741d0801b00ba 0x2ac27180928123) (w 0x1d4c3c387bb1276 0x1f9c11c823f0e9e 0x19c4302837702c6 0xb2404886c310ce)) (q (w 0x2941e9800b002a 0x24602e801b00ae 0x1840a0812d09ad 0xd3401440618a9a) (w 0x222c293810e8053 0x18445381d70052 0x244c005893d10da 0xd3c3428a248133)))))) (q (q (q (q (q (w 0xd84111809907ea 0x54048893311f6 0x17400d8057014a 0x17ac0b88aea8123) (w 0x1cd45848c870326 0x1d941ba86fd0fc2 0xd3456380410ec6 0x22ac0e88081111e)) (q (w 0xfd436e806107ce 0xb2407c82231992 0x246c4a8893711fe 0x17404888711282) (w 0x2c00a8057014a 0x63449f40418036 0x694088405791fa 0x10c02486d701c6))) (q (q (w 0xa8401f88a88093 0x3c4081888d109e 0x159448b80f909ba 0x332402b403f87ae) (w 0x2c54086ab07ae 0x289c222802680af 0x1760f680f909ba 0x15bc5c986510d2d)) (q (w 0x1fa403589f70b32 0x3d43b285e50f9e 0xbe401380931602 0x1654111836109ba) (w 0xec1a0805d127a 0x1b3c1ae89150a6a 0x2940f6800b0d1e 0xfa01dc057061a)))) (q (q (q (w 0x29401d83d71992 0xee0058057061a 0x1fc07c8097131d 0x25241ae801f02d2) (w 0xe8401d83d30d9e 0x124499403f8076 0x289a01dc03b007e 0xd0420786e90976)) (q (w 0x16c48a81150a6a 0x6b4540835d0022 0x332443786cf0d56 0xec43682c90016) (w 0xfc0248864807f 0x6c00a80410076 0x363c6ee8ac68077 0xcac1e9800b03e6))) (q (q (w 0x74420489dd1376 0x5d447a832b04a6 0x2c49c893d1282 0xb6465a8054807f) (w 0xddc03487e68083 0x23fc338860502c6 0xb240a386c307a6 0x105c0058041014a)) (q (w 0x15633881508093 0x1de402a87b1144d 0x351202ac2c9071e 0x7cc097888f02b6) (w 0x15c1a6805480af 0xcac12981d103e6 0x66c30580110092 0x23fa024c03f025e))))) (q (q (q (q (w 0x283c58440558862 0x1df44ee8a6d045a 0x15e164838f0ef6 0x4d41c1815b1a8d) (w 0x1adc0d2816a80b7 0xf0c20e8bef01fe 0xfbc44c813c80bb 0x17427b807f0022)) (q (w 0x11ec4b185e51b56 0x88c0ff8b2510a2 0xd3402d8953111e 0x74402b8341069e) (w 0x4d4195825300b2 0x1042b2804900aa 0x18a024c00b007e 0x1cc436e81650616))) (q (q (w 0x23fc4798cc9045e 0x124005803f0082 0x220a020c01b0076 0xfd4398893702fa) (w 0x74402b834f069a 0x10409a832b04a6 0x6c01d803f0092 0x222c5898276807f)) (q (w 0x4d404681f31396 0x23ec0f1832b04a6 0x5b4445404186fa 0x94c4648201045e) (w 0xdf447d81350656 0xfc4a880411266 0xfe00a801b0076 0x1b3c1958c7d0175)))) (q (q (q (w 0x332449f86ab0d1e 0x2c22020c00b127a 0x4bc2af80b50e86 0x22a2024c041047a) (w 0x33240118a47088a 0xb6411e837b0092 0xab45a140498082 0x25844d3822517e6)) (q (w 0x12ec32982db1406 0x2eb43bc877b0f02 0xb241c786e9144e 0x1560ee85950446) (w 0x37c4002835d0249 0x31f444b80550682 0x332447e868f0d9e 0x12402081470d86))) (q (q (w 0x41c55f8264800b 0x3940e88a2710c2 0x21412980590d56 0x1600281350656) (w 0x8c523844507e9 0x10411e82d91992 0x1aac4a481548093 0x140248cc907ea)) (q (w 0x1b3c0b08366800b 0x12616c85950d1e 0xb63f486890059 0xd3c50982a30be6) (w 0x8c024894f00ab 0x13ea024c22305b2 0x21dc3f089110d2e 0x193c3438689071e)))))))) (q (q (q (q (q (q (q (w 0x1dec3e787e90ec6 0xd3c50982f9144a 0x229c07281d1129e 0x38404282530d56) (w 0x2c02488fb0656 0x165411181470d86 0x5743328ba48093 0x1b5c5d880e30d92)) (q (w 0x1402489330a96 0x6c01d803f0082 0xb440614005802a 0x23f200dc557023a) (w 0x13f4494403b849a 0x1060a98004807f 0x248c49080f900c9 0x5400587951202))) (q (q (w 0x1260bf812b03da 0xa45b481fd1139 0x1e422f808b03be 0x240436d84a105ce) (w 0xa600589211246 0x27744148ac71781 0x211416382610e8a 0x88c07c8029145a)) (q (w 0xa636d8795123e 0x211444e86e118d1 0x34d41c18795123e 0xd3c5d788250f06) (w 0x1240bf802907ea 0x2bba014c015000a 0x21c058801b054a 0x186c1a4833b1276)))) (q (q (q (w 0x9cc095838302ce 0xea443388690d86 0x2b1c429401b90c6 0x80c0bc40498692) (w 0xd443708049016e 0x974419801b10ca 0x1c0454e89f71bbe 0x21743f287e30e9a)) (q (w 0x21c4111837d1a1a 0x54014886710c6 0x65a00dc0050016 0x1d9438587350852) (w 0x22740138ac717a6 0x1dc03e87211202 0xd340d580210426 0x17c028834908be))) (q (q (w 0x6c09581ed0082 0x4e2010c015000a 0x86010803f078a 0x84047854b03b1) (w 0x1400d86d50016 0x29841a78dfc8043 0x1f8c38089f70292 0x25468683490fca)) (q (w 0x218c00588670256 0x219403a83b6804f 0x5400d8021004e 0x664282401b800a) (w 0x13344a9402189fa 0x2aca014c4fd004f 0x1cc0f5403f803e 0x137444680a3109e))))) (q (q (q (q (w 0x245c4a980cd0012 0x664010803b014a 0xa427e81b50aca 0x1bec01f40098332) (w 0x66400a800907ea 0x122004c0050036 0x21744df88330146 0x1e0c1c1885506fa)) (q (w 0xd3c35288250e02 0x66443788710d0a 0x8437d88648043 0x1400d80150012) (w 0x26002801b14fe 0x18c441f8d470245 0x254026815f01ca 0x29447888f5147a))) (q (q (w 0x51c361800b06fa 0x1f943f480ce8037 0x280447f82b30576 0x6c4a0894b1256) (w 0x6e09781b50016 0x88c3bb865f0545 0x24fc26d834f0d0a 0x13403740219242)) (q (w 0x1b0c4948a2f02be 0x8b2014c0a5028e 0x2ebc41287011626 0x2c0108029069e) (w 0xa6195830d025e 0x2c7c0728d471769 0x28041a78ab10c7e 0x3364014892b12a6)))) (q (q (q (w 0x6e0da801b0656 0x6c36d8d1301cd 0x22743ef8d0c8053 0x2ebc1c18021103e) (w 0x6c0058027069e 0xcac16140218052 0x3943d88851026a 0xdec558804d11fe)) (q (w 0x24ac4a98a011156 0xa401089411296 0xaa00dc00b0036 0x86305800b0dc2) (w 0x1b6c689828311e5 0x36e2013c00b125a 0x60c1be80e51922 0x24bc01383f51562))) (q (q (w 0x24dc48f892d003e 0x1b0c00581b50042 0xb32010c01b028e 0x9e36d8d130016) (w 0xa9c102819f0115 0x1f943a68ddf107e 0x23cc47882231a1a 0x1b6c689802706fa)) (q (w 0xa600589ba804f 0xa41c18d0d1139 0xd3c5d7881f0fbe 0x6c010802707ea) (w 0x44c40282648043 0x81409a832b0172 0x377c067885111fe 0x1f6c111874d1406)))))) (q (q (q (q (q (w 0x24ac49b82b30fca 0x6c01089411296 0x2ea00dc1290016 0x7fc1218123025e) (w 0x25442480e51bba 0x2c49084db06de 0x180c1038cbc8043 0x9e36a868f03b6)) (q (w 0x652014c55f03b1 0x88c011802900aa 0x1b5400582d9004e 0x362011c0210036) (w 0x274008897b0c3a 0x4cc2018265082e 0x48c0b3861b025e 0x7fc3c889f70006))) (q (q (w 0x20fc15d87e3008e 0x343411180e50c62 0x23c404a836f15a2 0x4a40a386c3147a) (w 0x6c2b2800b0482 0xe01180a50042 0x4841fa80d31109 0x2c490892d030e)) (q (w 0x25407d88828043 0x44062891f0a52 0x90430e820f030e 0x165413740238016) (w 0x34c090887a804f 0xd3c01388f311e2 0xc010802307ea 0x2c00d86d51a26)))) (q (q (q (w 0x6e2e78b248007 0x88c509802d0545 0xdf44a08e010be6 0x2c16c8505069e) (w 0x37da010c0030332 0x26fc41f84390446 0x225c41287830e02 0x1a141c1834f0d4a)) (q (w 0x6c01088ff11fa 0x23ca011c0030332 0x8c00d80210df6 0x240018a7f0006) (w 0x2b92001c015000a 0x29ec00c40058ffe 0x5624a813a8013 0x660fb8a7b0261))) (q (q (w 0x6e0a08bbf0135 0x8600186db0431 0x19ea011c96b1875 0x9e03d82c71832) (w 0xa600181f50285 0x7fc5ee81cf0039 0x72015c0030212 0xa12016c0830112)) (q (w 0xc145403b8006 0x106001810a807f 0x8da023c003053d 0xc13540498006) (w 0x1460018a3a809b 0xb8202ac0030571 0xc17240578006 0x16e001830680b3))))) (q (q (q (q (w 0x27a02ec0030611 0xc125405f8006 0x18e001832880c3 0x29a032c0030431) (w 0xc1af40698006 0x1be001836880d7 0xdaa039c0030195 0xc05e40758006)) (q (w 0xc6001803080f3 0xbfa03dc003078d 0xc115407f8006 0x20e00183988103) (w 0xa1a042c0030209 0xc01740898006 0x236001825a805f 0x432047c0030211))) (q (q (w 0xc10540918006 0x25600180c68127 0xcba019c0030065 0xc05740978006) (w 0x3e001800e8133 0x1cc2001c00301dd 0x24400e409b811a 0x6629380188123)) (q (w 0x8e50183ed0045 0x85200fc4dd003d 0x16a04fc0771932 0x15400e405b8682) (w 0x214048405580de 0x280c583807080df 0x16e02d8af680e3 0x224046806114f1)))) (q (q (q (w 0x24604b88fa810b 0x173c030886d06fa 0x132051c0850cfe 0x25c47840a7826a) (w 0x28c030886306fa 0x23c0f98bde8147 0x2b605381190157 0x21741c180870091)) (q (w 0x214056806106fa 0x1c0978ac48093 0x2edc43d88970eee 0x25c26d814700fe) (w 0x51c03f86850706 0x2b604b88f4800f 0x1b6c1f0837d000d 0x2c02c85d100ca))) (q (q (w 0x21c026400787a6 0xdf4026c85d0706 0x214024800700c2 0x1bc01f40078146) (w 0x12626b8945027e 0x23cc1c18099113d 0x1e003808586fa 0x1c94284851700e1)) (q (w 0x10c2038cbd90e3e 0x152043c0ab014e 0x2174009807f00c6 0x294028808710ce) (w 0x1c00586c306fa 0x1040b5401380c2 0x2d6c0a2813d07e6 0x14d45ad4041825e))))))) (q (q (q (q (q (q (w 0x269c61481e50772 0x242c3fe88071406 0x181421881f9107e 0x20404b8b0b10f6) (w 0x18b400580590ba2 0x1c1be80510026 0x1e1be8051009a 0xdf400380ad10cd)) (q (w 0x1e04280610016 0x242004c5270011 0x4e003837d0126 0x149c02e81c30021) (w 0x29e2026c6fb06a2 0x4c43686e100ea 0x1b40384013800e 0x1f456884df02ae))) (q (q (w 0x23c443d8afb0ce2 0x2c03a88f50002 0xfd436f804d0166 0x1c0a386fb0aca) (w 0x1f45688270809b 0x23c457d81d10a02 0x2403a8017004a 0x51c37d804d0a9a)) (q (w 0x1c2b283f50dbe 0x26009837d014a 0x1b841be80750861 0x153400d4013800e) (w 0x1464352401b83ee 0x20fc595877b12da 0x7dc0fe8bb710f6 0x1534370801700ea)))) (q (q (q (w 0x1a6c003837d0026 0x78c004c0090d0a 0xdf404c88fa8027 0x462004c0090026) (w 0x24316808103f6 0x1642e88007011a 0x29e400580090c5a 0x174c2218ba28027)) (q (w 0x25c43386710c0a 0x11c0448731045e 0x24003800b0026 0x9608b89888027) (w 0x1314525859b1751 0x1c944d086fd0dd6 0x12a408b89890e42 0x20fc19c898700ee))) (q (q (w 0x2bec0fe85010116 0x645a5858710f6 0xdf447a88970a9a 0xb242e8803d0706) (w 0x1b741f4883900ea 0x51c004862d045e 0x12200cc0070016 0x21ec1dc83410436)) (q (w 0x17d411a854d16c6 0x23d444b860501ee 0xb241c185e706fa 0x1c00580090002) (w 0x35e2024c0130032 0xe5408d82ad0892 0x16542fa85d3031e 0x18b42e883d30ce2))))) (q (q (q (q (w 0x2401a837700f6 0xc3405286850066 0x4c00580190092 0x1d5461e84d6806b) (w 0x22842a681410036 0xf4c2f38383006a 0x64024807b0ba2 0x2431680070016)) (q (w 0x68415440078026 0x260fa80690052 0x23d2009c2ab07b5 0x273a00cc00101ee) (w 0x181c3048b8717ee 0x6045ab821f12da 0x8f433a89630ffe 0x219c2f38a510b2a))) (q (q (w 0x1b0c164886910ba 0x20e41fa401b88ea 0x5dc2c540298aca 0x1ffc52840358a66) (w 0x1365d58bfa8093 0x8a202ac519079d 0xdec11e83bf01a2 0x29c47f405d800e)) (q (w 0xd543cd853500ba 0x2144015888f03ce 0x1f3c3f48d9302ce 0x4a402d876b0f22) (w 0x2c446e6892b123a 0x21c4010808d12a6 0x246c4a580611402 0x86003800b1282)))) (q (q (q (w 0x140425481170089 0x161c26884d703a2 0xd4400a86e1002e 0x5603e84df0df6) (w 0x5400bc54d105d 0x19d411e82890772 0x21c403a84df11fe 0x24c370892b123a)) (q (w 0x250401089370df6 0x12a00ac0070016 0x97c2258c1f0f12 0x1e0c3a68a03068a) (w 0x14d40f287d90f9a 0x223c6aa88510082 0x8f445580ab03f2 0x25044a5837b0cea))) (q (q (w 0x7441e989510592 0x2c02c85d10102 0x1844388015011a 0x23fa010c007126e) (w 0x1844388021012e 0x223a010c007126e 0x2040e8820100aa 0x16411785d10bce)) (q (w 0x2544005809b011a 0x252015c007002a 0x5441781f7006a 0x9201ac00711fe) (w 0x4b43a584d70e4e 0x21442c380770596 0xfa41f381fd007a 0x3dc1bd83f51156)))))) (q (q (q (q (q (w 0x159400a89511236 0x250411e802b10e2 0xd444780070016 0x9600388ff0042) (w 0x9436e80a9045d 0x544a8891b1296 0x23fc010802b10e2 0x1c495800b1282)) (q (w 0x1c00b88fe804b 0x1d141fd8028802f 0xf4c1d48ad30ba2 0x23fc11e8017004a) (w 0x2544164800b1282 0x840158871002a 0xd040094017800e 0x11c02b803b0436))) (q (q (w 0x1ba009c0890066 0x223c009802580c6 0x224398822f01ee 0x840158871002e) (w 0x246c4a0801512a2 0x218a00ac0070016 0x1eba00bc91f00c2 0x1fdc2ee86151a66)) (q (w 0xdcc1bc874f139e 0x1c1d4803700a6 0x17ec0a58cc2800f 0x32bc004801100ce) (w 0x260fa80690142 0xc4f1813f00dd 0x7d4034819d0012 0x374c004c12700be)))) (q (q (q (w 0x2154093827f000e 0x8f4013883306f6 0x217409589f90752 0x2194434886700fe) (w 0x1e00b80010c5a 0x211c16381cb013d 0x220c10f83bd0012 0x2fc661828904f2)) (q (w 0xfd41d48675047a 0x1f4497892d11e6 0x2c0038061003e 0x1b5403280170002) (w 0x37c42e400794fe 0x18413c88f28013 0x194003855f0012 0x1b5400780750daa))) (q (q (w 0x20c0244007802a 0xdec41b88a708f6 0xc404781ff1396 0x10404080150d56) (w 0x23402c800b0ba2 0x229c1f588728013 0x2040e8800906f6 0x16400585d10082)) (q (w 0x23435580310a1a 0x17440208279002a 0x23402c800b000e 0x20c002883e8013) (w 0xf3c43d808f03fe 0x23ec5488c030592 0x1aac018800911e6 0x174404081d1002a))))) (q (q (q (q (w 0x1c046800b00b2 0x334c1e78d48800b 0x74445382c90bce 0x2613c837b0a1a) (w 0xf3c23d8df910f5 0x2a4460182c919a6 0x157c00488f311f6 0x2040e880050a6a)) (q (w 0x16435585d10062 0x1c00a800b011a 0x1b34333803e800b 0x42004c9970682) (w 0xc69c8db10766 0x74406e802d013a 0x5144dc806f0012 0x214c06d83ce8007))) (q (q (w 0x2d5c10d86030006 0x1fc4fc85e717a2 0xdec42a804f136a 0xb242ca8675047a) (w 0x2c030886d10ce 0x18241ef80028013 0x86c10f86030c0e 0x3dc5e88b571106)) (q (w 0x744da83f50bce 0xdec44f89b9028a 0xb242ca8675047a 0x24bc4998865125a) (w 0x2172001c00b0012 0x37a004c8f300c2 0xc2af827900c2 0x40038015002e)))) (q (q (q (w 0x1fa000c0050012 0x184436801b136a 0x18bc45d40038016 0x280c54e8a4d197a) (w 0x1d143a1874b12c2 0xb2403e823d04be 0x3e4998865125a 0x3c03081590005)) (q (w 0x14000800b0012 0x1aa000c007002a 0x179c03c83cf00c6 0x1fc436886713f2) (w 0xcc023800b00c2 0xe04b80730112 0x3dc00980251105 0x24cc432892d07ea))) (q (q (w 0x1cc0058003120a 0x540038001012e 0x2c53f81d88003 0x5400086d70a96) (w 0x21b403b884c8007 0xbf401187fd0072 0x132002c675047a 0x21ea003c93d1776)) (q (w 0x1402888fb0032 0x272c3658603000e 0x382467683b909ea 0x35c0e886650d06) (w 0x3402180e30d92 0xc4a485d1045e 0x152c36b802f0016 0x419e8bb10112))))))))) (w 0x2a 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h31 h32 h42 h50 h52 h64 h96 h106 h107 h108 h114 h122 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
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
  have u58 := (R u57 (R u50 (R u42 Z2954 42) 50) 57)
  have u123 := (R u124 (R u121 (R u107 Z3028 107) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751070 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3828,(R u1 Z3 1),(R u1 Z3 1)⟩,Z816,(R u37 Z1879 37),(R Z2804 u114 114)⟩,⟨⟨Z172,Z3949,Z172,Z172⟩,(R u21 Z1077 21),Z2035,(R u124 (R (R Z3104 u108 108) u122 122) 124)⟩,⟨⟨Z486,Z4079,Z486,Z486⟩,Z1326,Z2329,Z3339⟩,⟨Z650,(R u32 (R u31 Z1562 31) 32),Z2475,Z3618⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3877,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u20 Z897 20),(R u37 Z1910 37),Z2849⟩,⟨⟨Z287,Z3974,Z287,Z287⟩,(R u85 Z1112 85),Z2057,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z520,Z4107,Z520,Z520⟩,(R Z1391 u123 123),Z2365,Z3433⟩,⟨Z704,(R u101 (R u65 Z1704 65) 101),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3668⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3904,(R u65 Z71 65),(R u65 Z71 65)⟩,Z956,Z1958,Z2903⟩,⟨⟨Z389,Z4000,Z389,Z389⟩,(R u32 (R u20 Z1193 20) 32),(R (R u42 Z2140 42) u58 58),Z3240⟩,⟨⟨(R u107 Z557 107),Z4153,(R u107 Z557 107),(R u107 Z557 107)⟩,Z1500,(R Z2408 u43 43),Z3505⟩,⟨Z761,(R Z1791 u43 43),(R Z2642 u123 123),Z3735⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3927,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R (R u20 Z1015 20) u28 28) u52 52),Z2011,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u65 Z450 65),Z4043,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1265 121),Z2241,(R u124 Z3307 124)⟩,⟨Z602,Z1533,Z2428,Z3566⟩,⟨Z790,(R Z1841 u52 52),(R u101 (R u85 Z2745 85) 101),Z3780⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3832,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z830,(R u101 Z1891 101),Z2813⟩,⟨⟨Z180,Z3956,Z180,Z180⟩,(R u21 Z1083 21),Z2045,(R u57 Z3112 57)⟩,⟨⟨Z497,Z4089,Z497,Z497⟩,(R Z1339 u122 122),(R u42 Z2336 42),Z3372⟩,⟨(R Z666 u69 69),(R u31 Z1579 31),(R Z2483 u108 108),Z3645⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u50 Z903 50),(R u37 Z1915 37),Z2856⟩,⟨⟨Z309,Z3979,Z309,Z309⟩,(R u31 (R u21 Z1140 21) 31),Z2064,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u107 Z542 107),Z4112,(R u107 Z542 107),(R u107 Z542 107)⟩,(R u124 Z1424 124),Z2375,Z3439⟩,⟨Z718,(R u50 (R u42 Z1726 42) 50),(R Z2615 u52 52),Z3691⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3911,(R u1 Z91 1),(R u1 Z91 1)⟩,Z981,(R u37 Z1969 37),Z2909⟩,⟨⟨Z403,Z4008,Z403,Z403⟩,(R u32 (R u20 Z1200 20) 32),(R u107 Z2207 107),(R (R Z3260 u95 95) u123 123)⟩,⟨⟨Z566,Z4159,Z566,Z566⟩,Z1507,(R u107 Z2413 107),Z3512⟩,⟨(R Z773 u95 95),(R u107 Z1800 107),(R u124 Z2678 124),Z3756⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3934,(R u20 Z147 20),(R u20 Z147 20)⟩,(R u21 (R Z1059 u5 5) 21),Z2020,(R u121 Z2942 121)⟩,⟨⟨Z462,Z4048,Z462,Z462⟩,(R u121 Z1277 121),(R u37 Z2281 37),Z3319⟩,⟨(R Z614 u108 108),Z1545,Z2444,Z3572⟩,⟨(R u32 Z794 32),Z1845,(R u50 Z2765 50),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 (R u1 Z849 1) 21),(R u101 Z1898 101),Z2824⟩,⟨⟨(R Z190 u84 84),Z3961,(R Z190 u84 84),(R Z190 u84 84)⟩,Z1102,Z2049,(R u121 Z3137 121)⟩,⟨⟨(R Z508 u106 106),Z4094,(R Z508 u106 106),(R Z508 u106 106)⟩,(R u31 Z1358 31),Z2343,Z3384⟩,⟨Z671,Z1659,(R Z2487 u108 108),Z3653⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3886,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z932 u84 84) u114 114),(R u101 Z1935 101),Z2863⟩,⟨⟨Z335,Z3985,Z335,Z335⟩,(R u85 Z1158 85),(R u121 (R u107 Z2106 107) 121),(R Z3205 u122 122)⟩,⟨⟨Z546,Z4136,Z546,Z546⟩,(R u31 (R u21 Z1449 21) 31),(R Z2380 u106 106),Z3452⟩,⟨Z722,(R u50 (R u42 Z1732 42) 50),(R Z2619 u52 52),Z3708⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3917,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z985 u84 84),(R u101 Z1986 101),(R u57 Z2921 57)⟩,⟨⟨(R u1 Z411 1),Z4014,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1224,(R (R (R u107 Z2217 107) u108 108) u123 123),Z3292⟩,⟨⟨(R Z588 u28 28),Z4164,(R Z588 u28 28),(R Z588 u28 28)⟩,(R u32 Z1514 32),Z2417,Z3519⟩,⟨Z777,Z1814,(R (R Z2696 u84 84) u114 114),Z3760⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3939,(R u20 Z155 20),(R u20 Z155 20)⟩,(R u85 Z1064 85),Z2025,(R u57 Z3010 57)⟩,⟨⟨Z471,Z4053,Z471,Z471⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2307 101),Z3323⟩,⟨Z619,(R Z1550 u96 96),(R Z2458 u64 64),Z3602⟩,⟨Z799,Z1851,(R u50 Z2770 50),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 (R u65 Z875 65) 85),(R u37 Z1906 37),Z2837⟩,⟨⟨(R Z270 u5 5),Z3967,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1107 85),Z2053,Z3155⟩,⟨⟨Z513,Z4100,Z513,Z513⟩,Z1375,(R u42 Z2348 42),Z3412⟩,⟨Z698,(R u37 (R u1 Z1678 1) 37),(R u50 Z2551 50),Z3660⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3898,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u20 Z943 20),(R u101 Z1939 101),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z353,Z3992,Z353,Z353⟩,(R u85 Z1171 85),(R u42 Z2130 42),(R Z3210 u122 122)⟩,⟨⟨(R u107 Z551 107),Z4148,(R u107 Z551 107),(R u107 Z551 107)⟩,(R u85 Z1481 85),Z2386,Z3470⟩,⟨(R u31 Z743 31),Z1765,Z2630,Z3715⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3921,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R u20 Z1010 20) u28 28),(R u101 Z1997 101),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z437 65),Z4036,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1239 57),(R (R u107 Z2222 107) u123 123),Z3298⟩,⟨Z594,Z1519,Z2424,Z3525⟩,⟨Z784,Z1827,(R u37 (R u21 Z2719 21) 37),Z3764⟩⟩,⟨⟨⟨Z159,Z3944,Z159,Z159⟩,(R u85 Z1069 85),Z2030,(R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124)⟩,⟨⟨(R u42 Z475 42),Z4060,(R u42 Z475 42),(R u42 Z475 42)⟩,(R (R Z1314 u28 28) u58 58),(R u101 Z2316 101),Z3331⟩,⟨(R Z644 u5 5),(R u32 (R u31 Z1558 31) 32),Z2464,Z3614⟩,⟨Z808,(R Z1868 u108 108),Z2794,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3829,(R u1 Z6 1),(R u1 Z6 1)⟩,Z818,(R u37 (R Z1888 u5 5) 37),Z2806⟩,⟨⟨Z174,Z3952,Z174,Z174⟩,(R u21 Z1078 21),Z2042,Z3105⟩,⟨⟨Z488,Z4080,Z488,Z488⟩,(R Z1336 u122 122),(R u42 Z2330 42),Z3341⟩,⟨Z651,(R u32 (R u31 Z1563 31) 32),Z2476,Z3619⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3878,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u50 (R u20 Z898 20) 50),(R u37 Z1911 37),Z2850⟩,⟨⟨Z288,Z3975,Z288,Z288⟩,Z1128,Z2058,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z538 u43 43),Z4108,(R Z538 u43 43),(R Z538 u43 43)⟩,(R (R Z1392 u95 95) u123 123),Z2369,Z3434⟩,⟨Z709,Z1712,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3670⟩⟩,⟨⟨⟨Z87,Z3905,Z87,Z87⟩,Z962,(R u37 Z1959 37),Z2906⟩,⟨⟨Z400,Z4003,Z400,Z400⟩,(R u32 Z1196 32),(R (R u42 Z2141 42) u58 58),Z3245⟩,⟨⟨(R u107 Z558 107),Z4154,(R u107 Z558 107),(R u107 Z558 107)⟩,(R u32 Z1501 32),(R u107 Z2409 107),Z3508⟩,⟨Z763,(R u107 Z1796 107),(R Z2644 u123 123),Z3742⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3928,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1044 21),Z2016,(R u121 Z2939 121)⟩,⟨⟨Z455,Z4044,Z455,Z455⟩,(R u121 Z1268 121),(R (R Z2248 u43 43) u60 60),(R Z3314 u96 96)⟩,⟨Z603,Z1536,Z2432,Z3568⟩,⟨(R u32 Z791 32),(R Z1842 u52 52),(R u101 (R u85 Z2746 85) 101),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3833,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R u1 Z836 1) 21),(R u101 Z1894 101),Z2814⟩,⟨⟨Z182,Z3957,Z182,Z182⟩,(R u21 Z1084 21),Z2046,(R u57 Z3117 57)⟩,⟨⟨Z499,Z4090,Z499,Z499⟩,(R Z1340 u122 122),(R u42 Z2340 42),Z3375⟩,⟨(R Z668 u69 69),(R u32 (R u31 Z1608 31) 32),(R Z2484 u108 108),Z3649⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3882,(R u1 Z43 1),(R u1 Z43 1)⟩,Z926,(R u101 Z1932 101),Z2858⟩,⟨⟨(R Z326 u5 5),Z3980,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1142 21),(R u57 (R u42 Z2070 42) 57),Z3186⟩,⟨⟨Z543,Z4113,Z543,Z543⟩,(R u124 Z1430 124),(R Z2376 u106 106),Z3443⟩,⟨Z719,(R u42 Z1727 42),(R Z2616 u52 52),Z3694⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3913,(R u1 Z92 1),(R u1 Z92 1)⟩,Z982,(R u37 Z1970 37),Z2910⟩,⟨⟨Z404,Z4009,Z404,Z404⟩,(R u20 Z1201 20),(R u107 Z2209 107),(R (R Z3262 u95 95) u123 123)⟩,⟨⟨Z567,Z4160,Z567,Z567⟩,(R u32 Z1511 32),(R u107 Z2414 107),Z3514⟩,⟨(R Z774 u95 95),(R u107 Z1808 107),Z2679,Z3757⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3935,(R u20 Z149 20),(R u20 Z149 20)⟩,(R u85 Z1060 85),Z2021,(R u121 Z2943 121)⟩,⟨⟨(R u42 Z463 42),Z4049,(R u42 Z463 42),(R u42 Z463 42)⟩,Z1282,(R u37 Z2284 37),Z3320⟩,⟨(R Z615 u108 108),Z1546,Z2450,Z3574⟩,⟨Z795,Z1847,(R u50 Z2766 50),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 (R u65 Z862 65) 85),(R u101 Z1901 101),Z2829⟩,⟨⟨(R Z191 u84 84),Z3962,(R Z191 u84 84),(R Z191 u84 84)⟩,(R u85 Z1103 85),Z2050,(R u121 Z3138 121)⟩,⟨⟨(R Z510 u106 106),Z4095,(R Z510 u106 106),(R Z510 u106 106)⟩,(R Z1365 u28 28),Z2345,Z3394⟩,⟨Z694,(R u37 (R u1 Z1666 1) 37),Z2488,Z3654⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3895,(R u65 Z64 65),(R u65 Z64 65)⟩,Z936,(R u101 Z1936 101),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z336,Z3986,Z336,Z336⟩,(R u85 Z1159 85),(R u121 Z2109 121),(R Z3206 u122 122)⟩,⟨⟨(R u107 Z547 107),Z4137,(R u107 Z547 107),(R u107 Z547 107)⟩,(R u21 Z1456 21),(R Z2381 u106 106),Z3454⟩,⟨Z723,Z1751,Z2620,Z3710⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3918,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u20 Z990 20),(R u101 Z1987 101),(R u57 Z2922 57)⟩,⟨⟨(R u1 Z417 1),Z4015,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1229 u84 84) u96 96),(R (R (R u107 Z2219 107) u108 108) u123 123),Z3293⟩,⟨⟨(R Z589 u28 28),Z4167,(R Z589 u28 28),(R Z589 u28 28)⟩,(R u32 Z1515 32),Z2418,Z3521⟩,⟨(R u32 Z780 32),Z1818,Z2700,Z3761⟩⟩,⟨⟨⟨Z156,Z3940,Z156,Z156⟩,(R u85 Z1065 85),Z2026,(R u57 Z3012 57)⟩,⟨⟨(R u42 Z472 42),Z4056,(R u42 Z472 42),(R u42 Z472 42)⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2310 101),Z3325⟩,⟨Z621,(R u32 (R u31 Z1554 31) 32),(R Z2459 u64 64),Z3608⟩,⟨Z804,Z1854,(R u50 Z2771 50),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,Z883,(R u37 Z1907 37),Z2838⟩,⟨⟨(R Z272 u5 5),Z3968,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1108 85),Z2054,Z3158⟩,⟨⟨Z515,Z4101,Z515,Z515⟩,Z1381,Z2353,Z3415⟩,⟨Z699,(R u101 (R u65 Z1692 65) 101),(R u50 Z2560 50),Z3661⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3899,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u20 Z944 20),(R u101 Z1940 101),Z2886⟩,⟨⟨Z378,Z3993,Z378,Z378⟩,Z1182,(R u42 Z2132 42),Z3211⟩,⟨⟨(R u107 Z554 107),Z4149,(R u107 Z554 107),(R u107 Z554 107)⟩,(R u85 Z1490 85),Z2390,Z3473⟩,⟨Z751,Z1771,Z2636,Z3726⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3923,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R (R u20 Z1011 20) u28 28) u52 52),(R u101 Z1998 101),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z441 65),Z4037,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u57 Z1242 57),(R u42 Z2234 42),(R u124 Z3301 124)⟩,⟨Z596,Z1520,(R u107 Z2425 107),Z3534⟩,⟨(R u32 Z785 32),Z1831,(R u37 (R u21 Z2720 21) 37),Z3775⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3945,(R u20 Z160 20),(R u20 Z160 20)⟩,(R u85 Z1073 85),Z2031,(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩,⟨⟨(R u42 Z478 42),Z4061,(R u42 Z478 42),(R u42 Z478 42)⟩,Z1315,(R u101 Z2317 101),Z3333⟩,⟨Z645,(R u32 (R u31 Z1559 31) 32),Z2469,Z3615⟩,⟨Z810,(R Z1869 u108 108),Z2795,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3830,(R u1 Z7 1),(R u1 Z7 1)⟩,Z821,(R u101 Z1889 101),Z2811⟩,⟨⟨Z176,Z3954,Z176,Z176⟩,(R u21 Z1080 21),Z2043,(R u57 Z3106 57)⟩,⟨⟨Z491,Z4085,Z491,Z491⟩,(R Z1337 u122 122),Z2332,Z3351⟩,⟨Z656,(R u31 Z1566 31),Z2481,Z3620⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3879,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u50 (R u20 Z899 20) 50),(R u37 Z1912 37),Z2852⟩,⟨⟨Z289,Z3976,Z289,Z289⟩,Z1129,Z2060,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z539,Z4109,Z539,Z539⟩,(R (R Z1393 u95 95) u123 123),Z2370,Z3436⟩,⟨Z710,(R u42 Z1723 42),Z2594,Z3689⟩⟩,⟨⟨⟨Z88,Z3906,Z88,Z88⟩,Z979,(R u37 Z1960 37),Z2907⟩,⟨⟨Z401,Z4004,Z401,Z401⟩,(R u32 Z1197 32),(R (R u42 Z2142 42) u58 58),(R Z3258 u123 123)⟩,⟨⟨Z559,Z4155,Z559,Z559⟩,(R u32 Z1503 32),Z2411,Z3509⟩,⟨Z768,Z1797,(R Z2645 u123 123),Z3752⟩⟩,⟨⟨⟨Z139,Z3931,Z139,Z139⟩,(R u21 Z1045 21),Z2017,(R u121 Z2940 121)⟩,⟨⟨Z459,Z4045,Z459,Z459⟩,(R u121 Z1271 121),Z2276,Z3317⟩,⟨Z608,Z1543,Z2435,Z3569⟩,⟨Z792,(R Z1843 u52 52),Z2753,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3837,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 (R u1 Z842 1) 21),(R u101 Z1895 101),Z2815⟩,⟨⟨Z185,Z3959,Z185,Z185⟩,(R u21 Z1085 21),Z2047,(R u57 Z3124 57)⟩,⟨⟨Z502,Z4092,Z502,Z502⟩,Z1341,(R u42 Z2341 42),Z3378⟩,⟨(R Z669 u69 69),(R u32 (R u31 Z1609 31) 32),Z2485,Z3651⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3883,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z930 u84 84),(R u101 Z1933 101),Z2859⟩,⟨⟨Z331,Z3983,Z331,Z331⟩,(R u31 (R u21 Z1144 21) 31),(R u57 (R u42 Z2074 42) 57),Z3187⟩,⟨⟨Z544,Z4134,Z544,Z544⟩,(R u124 Z1436 124),(R Z2377 u106 106),Z3446⟩,⟨Z720,(R u50 Z1728 50),(R Z2617 u52 52),Z3696⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3914,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z983 u84 84),(R u37 Z1972 37),Z2911⟩,⟨⟨Z405,Z4010,Z405,Z405⟩,(R u32 Z1202 32),(R u107 Z2211 107),(R (R Z3263 u95 95) u123 123)⟩,⟨⟨Z580,Z4161,Z580,Z580⟩,(R u32 Z1512 32),(R u107 Z2415 107),Z3515⟩,⟨(R Z775 u95 95),(R u107 Z1809 107),(R u124 Z2681 124),Z3758⟩⟩,⟨⟨⟨Z150,Z3936,Z150,Z150⟩,(R u85 Z1061 85),Z2022,(R u121 Z2944 121)⟩,⟨⟨(R u42 Z469 42),Z4051,(R u42 Z469 42),(R u42 Z469 42)⟩,Z1288,Z2299,Z3321⟩,⟨(R Z616 u108 108),(R Z1547 u96 96),(R Z2456 u64 64),Z3577⟩,⟨(R u32 Z796 32),Z1848,Z2767,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 (R u65 Z868 65) 85),(R u101 (R Z1904 u69 69) 101),Z2830⟩,⟨⟨(R Z192 u84 84),Z3964,(R Z192 u84 84),(R Z192 u84 84)⟩,(R u85 Z1104 85),Z2051,(R u121 Z3143 121)⟩,⟨⟨(R Z511 u106 106),Z4096,(R Z511 u106 106),(R Z511 u106 106)⟩,Z1369,(R u42 Z2346 42),Z3397⟩,⟨Z695,(R u37 (R u1 Z1672 1) 37),(R u57 (R u50 Z2490 50) 57),Z3656⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3896,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u20 Z941 20),(R u101 Z1937 101),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z349 u69 69),Z3990,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1167 85),(R u42 Z2119 42),(R Z3207 u122 122)⟩,⟨⟨(R u107 Z548 107),Z4139,(R u107 Z548 107),(R u107 Z548 107)⟩,(R u31 (R u21 Z1461 21) 31),Z2382,Z3456⟩,⟨Z724,(R (R Z1762 u106 106) u114 114),Z2621,Z3712⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3919,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u20 Z992 20),(R u101 Z1995 101),(R u57 Z2923 57)⟩,⟨⟨(R u1 Z421 1),Z4016,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1230 u84 84) u96 96),(R (R (R u107 Z2220 107) u108 108) u123 123),(R u124 Z3295 124)⟩,⟨(R Z590 u28 28),(R u32 Z1516 32),(R u107 Z2420 107),Z3522⟩,⟨Z782,Z1820,(R u37 (R u21 Z2710 21) 37),Z3762⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3941,(R u20 Z157 20),(R u20 Z157 20)⟩,(R u85 Z1066 85),Z2028,(R u57 Z3014 57)⟩,⟨⟨Z473,Z4058,Z473,Z473⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2311 101),Z3327⟩,⟨Z622,(R u32 (R u31 Z1556 31) 32),(R Z2460 u64 64),Z3610⟩,⟨Z805,(R Z1865 u108 108),Z2777,Z3816⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3875,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u20 Z894 20),(R u37 Z1908 37),Z2840⟩,⟨⟨Z284,Z3969,Z284,Z284⟩,(R u85 Z1109 85),Z2055,Z3167⟩,⟨⟨Z517,Z4102,Z517,Z517⟩,(R (R Z1389 u95 95) u123 123),Z2358,Z3427⟩,⟨Z700,(R u101 (R u65 Z1698 65) 101),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3663⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3901,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u20 Z945 20),(R u101 Z1941 101),Z2891⟩,⟨⟨Z379,Z3994,Z379,Z379⟩,(R u32 (R u20 Z1187 20) 32),(R u42 Z2135 42),(R u31 Z3231 31)⟩,⟨⟨Z555,Z4150,Z555,Z555⟩,(R u85 Z1493 85),Z2391,Z3500⟩,⟨Z754,Z1775,Z2639,Z3730⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3924,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R (R u20 Z1013 20) u28 28) u52 52),(R u101 Z2000 101),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z443 65),Z4038,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1245 57),(R u42 Z2236 42),(R u124 Z3302 124)⟩,⟨Z597,Z1525,(R u107 Z2426 107),Z3563⟩,⟨(R u32 Z787 32),(R Z1839 u52 52),(R u101 (R u85 Z2736 85) 101),Z3776⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3947,(R u20 Z161 20),(R u20 Z161 20)⟩,(R u85 (R Z1075 u69 69) 85),Z2033,(R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124)⟩,⟨⟨(R u42 Z479 42),Z4063,(R u42 Z479 42),(R u42 Z479 42)⟩,Z1316,(R u101 Z2320 101),Z3335⟩,⟨Z647,(R u32 (R u31 Z1560 31) 32),Z2470,Z3616⟩,⟨Z812,(R Z1870 u108 108),Z2799,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3831,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z824 u96 96),(R u101 Z1890 101),Z2812⟩,⟨⟨Z178,Z3955,Z178,Z178⟩,(R u21 Z1081 21),Z2044,(R u57 Z3111 57)⟩,⟨⟨Z496,Z4086,Z496,Z496⟩,(R Z1338 u122 122),(R u42 Z2335 42),Z3359⟩,⟨(R Z665 u69 69),(R u31 Z1572 31),(R Z2482 u108 108),Z3644⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u50 Z901 50),(R u37 Z1913 37),Z2855⟩,⟨⟨Z291,Z3977,Z291,Z291⟩,(R u31 (R u21 Z1131 21) 31),Z2061,(R Z3183 u58 58)⟩,⟨⟨Z541,Z4110,Z541,Z541⟩,Z1423,Z2371,Z3437⟩,⟨Z711,(R u50 Z1724 50),Z2613,Z3690⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3909,(R u1 Z90 1),(R u1 Z90 1)⟩,Z980,(R u37 Z1961 37),Z2908⟩,⟨⟨Z402,Z4007,Z402,Z402⟩,(R u32 (R u20 Z1199 20) 32),(R (R u42 Z2143 42) u58 58),(R (R Z3259 u95 95) u123 123)⟩,⟨⟨Z565,Z4158,Z565,Z565⟩,(R u32 Z1504 32),Z2412,Z3510⟩,⟨(R Z771 u95 95),(R u107 Z1799 107),(R Z2646 u123 123),Z3755⟩⟩,⟨⟨⟨Z141,Z3933,Z141,Z141⟩,(R u21 Z1046 21),Z2019,(R u121 Z2941 121)⟩,⟨⟨Z460,Z4046,Z460,Z460⟩,(R u121 Z1274 121),(R u37 Z2278 37),Z3318⟩,⟨(R Z613 u108 108),Z1544,Z2437,Z3570⟩,⟨(R u32 Z793 32),(R Z1844 u52 52),(R u50 Z2764 50),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3841,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 (R u1 Z847 1) 21),(R u101 Z1896 101),Z2823⟩,⟨⟨(R Z188 u84 84),Z3960,(R Z188 u84 84),(R Z188 u84 84)⟩,(R u21 Z1086 21),Z2048,(R u121 Z3132 121)⟩,⟨⟨(R Z507 u106 106),Z4093,(R Z507 u106 106),(R Z507 u106 106)⟩,(R u31 Z1352 31),(R u42 Z2342 42),Z3380⟩,⟨(R Z670 u69 69),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R Z2486 u108 108),Z3652⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3885,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z931 u84 84) u114 114),(R u101 Z1934 101),Z2862⟩,⟨⟨Z334,Z3984,Z334,Z334⟩,(R u85 Z1156 85),(R u121 (R u107 Z2102 107) 121),Z3188⟩,⟨⟨(R u107 Z545 107),Z4135,(R u107 Z545 107),(R u107 Z545 107)⟩,(R (R Z1441 u84 84) u96 96),(R Z2378 u106 106),Z3447⟩,⟨Z721,(R u50 (R u42 Z1729 42) 50),(R Z2618 u52 52),Z3707⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3916,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z984 u84 84),(R u101 Z1985 101),(R u57 Z2919 57)⟩,⟨⟨(R u1 Z408 1),Z4013,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1218,(R u107 Z2214 107),(R u124 Z3291 124)⟩,⟨⟨(R Z586 u28 28),Z4163,(R Z586 u28 28),(R Z586 u28 28)⟩,(R u32 Z1513 32),Z2416,Z3517⟩,⟨(R Z776 u95 95),(R u107 Z1811 107),(R u124 Z2690 124),Z3759⟩⟩,⟨⟨⟨(R u20 Z151 20),Z3938,(R u20 Z151 20),(R u20 Z151 20)⟩,(R u85 Z1062 85),Z2023,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z470,Z4052,Z470,Z470⟩,Z1305,(R u101 Z2304 101),Z3322⟩,⟨(R Z617 u108 108),(R Z1548 u96 96),Z2457,Z3579⟩,⟨(R u32 Z797 32),Z1850,Z2768,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 (R u65 Z873 65) 85),Z1905,Z2832⟩,⟨⟨Z247,Z3965,Z247,Z247⟩,(R u85 Z1106 85),Z2052,(R u121 Z3144 121)⟩,⟨⟨Z512,Z4099,Z512,Z512⟩,Z1370,(R u42 Z2347 42),Z3399⟩,⟨Z697,(R u37 (R u1 Z1677 1) 37),(R Z2537 u114 114),Z3658⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3897,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u20 Z942 20),(R u101 Z1938 101),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z352 u69 69),Z3991,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1168 85),(R u42 Z2128 42),(R Z3209 u122 122)⟩,⟨⟨Z550,Z4140,Z550,Z550⟩,(R u31 (R u21 Z1462 21) 31),Z2385,Z3458⟩,⟨(R u31 Z740 31),(R (R Z1763 u106 106) u114 114),Z2626,Z3713⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3920,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u20 Z995 20),(R u101 Z1996 101),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z434 65),Z4034,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1235,(R (R (R u107 Z2221 107) u108 108) u123 123),(R u124 Z3296 124)⟩,⟨(R Z591 u28 28),Z1518,(R u107 Z2421 107),Z3524⟩,⟨(R u32 Z783 32),Z1822,(R u37 (R u21 Z2716 21) 37),Z3763⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3942,(R u20 Z158 20),(R u20 Z158 20)⟩,(R u85 Z1068 85),Z2029,(R u124 Z3096 124)⟩,⟨⟨(R u42 Z474 42),Z4059,(R u42 Z474 42),(R u42 Z474 42)⟩,(R Z1313 u58 58),(R u101 Z2313 101),Z3328⟩,⟨(R Z639 u5 5),(R u32 (R u31 Z1557 31) 32),(R Z2461 u64 64),Z3613⟩,⟨Z807,(R Z1866 u108 108),Z2793,Z3820⟩⟩⟩,⟨⟨⟨⟨Z35,Z3876,Z35,Z35⟩,(R u50 (R u20 Z896 20) 50),(R u37 Z1909 37),Z2841⟩,⟨⟨Z286,Z3972,Z286,Z286⟩,(R u85 Z1111 85),Z2056,Z3168⟩,⟨⟨Z518,Z4105,Z518,Z518⟩,(R (R Z1390 u95 95) u123 123),Z2359,Z3432⟩,⟨Z701,(R u101 (R u65 Z1703 65) 101),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3665⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3902,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u20 Z946 20),Z1957,Z2896⟩,⟨⟨Z388,Z3999,Z388,Z388⟩,(R u32 Z1191 32),(R (R u42 Z2138 42) u58 58),(R Z3232 u64 64)⟩,⟨⟨(R u107 Z556 107),Z4152,(R u107 Z556 107),(R u107 Z556 107)⟩,(R Z1496 u95 95),Z2392,Z3501⟩,⟨Z757,(R Z1787 u43 43),(R Z2641 u123 123),Z3733⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3926,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R (R u20 Z1014 20) u28 28) u52 52),Z2009,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z449 65),Z4041,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u57 Z1248 57),(R u42 Z2238 42),Z3304⟩,⟨Z599,Z1532,(R u107 Z2427 107),Z3564⟩,⟨(R u32 Z789 32),Z1840,(R u101 (R u85 Z2742 85) 101),Z3778⟩⟩,⟨⟨⟨Z163,Z3948,Z163,Z163⟩,Z1076,Z2034,(R u124 (R (R (R Z3102 u108 108) u122 122) u123 123) 124)⟩,⟨⟨Z480,Z4064,Z480,Z480⟩,Z1325,Z2325,Z3337⟩,⟨Z648,(R u32 (R u31 Z1561 31) 32),Z2471,Z3617⟩,⟨Z814,(R u37 Z1875 37),(R Z2802 u114 114),Z3827⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
