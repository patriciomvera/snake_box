import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s2691904 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117657408552976) (lf 57349) (lf 57349)) (lf 100617059377319) (lf 141300197728417) (lf 9076870068535266394278)) (node (node (lf 11342585993) (lf 11275165736) (lf 11342585993) (lf 11342585993)) (lf 11879686285) (lf 1925327) (lf 1076488969238724782)) (node (node (lf 30238650327059) (lf 125358553464916) (lf 30238650327059) (lf 30238650327059)) (lf 8855301943827497320592) (lf 5839151123) (lf 563017030879117372)) (node (lf 8191210140627843072142) (lf 68723570860085) (lf 139103322218709) (lf 3227943))) (node (node (node (lf 1089541) (lf 117658348077086) (lf 1089541) (lf 1089541)) (lf 22542605918217) (lf 1613893) (lf 1117020816129425576)) (node (node (lf 927828394321764486) (lf 131953475846196) (lf 927828394321764486) (lf 927828394321764486)) (lf 4228243471) (lf 15906480325) (lf 9445818464107210014896)) (node (node (lf 14429642887) (lf 15436873830) (lf 14429642887) (lf 14429642887)) (lf 33538661720085) (lf 14832804037) (lf 8188182622)) (node (lf 15101075617) (lf 139101174472885) (lf 122610245099679) (lf 3277119))) (node (node (node (lf 13221798021) (lf 12886237248) (lf 13221798021) (lf 13221798021)) (lf 128104447385737) (lf 1026937276495052932) (lf 68727060930637)) (node (node (lf 7674638256168252833928) (lf 12885450816) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416622097) (lf 14966989007) (lf 2056419)) (node (node (lf 1269787) (lf 138553901154406) (lf 1269787) (lf 1269787)) (lf 30239992635415) (lf 9076798001593970114710) (lf 1157563659344150720)) (node (lf 55528088969221) (lf 4228341815) (lf 15504023779) (lf 3293521))) (node (node (node (lf 11208417415) (lf 1925283) (lf 11208417415) (lf 11208417415)) (lf 1433763) (lf 5436399685) (lf 9298240007368015970476)) (node (node (lf 3556941843) (lf 1835075) (lf 3556941843) (lf 3556941843)) (lf 106114751783057) (lf 12396716465226540220432) (lf 1024123)) (node (lf 6241394709) (lf 4094124083) (lf 4501428942933745877018) (lf 3162391)) (node (lf 125906229436549) (lf 1581121) (lf 1044961022799544484) (lf 3285391)))) (node (node (node (node (lf 548871) (lf 131951059927056) (lf 548871) (lf 548871)) (lf 127005875314855) (lf 9445602264933595480224) (lf 9076870067985174806694)) (node (node (lf 112711552868493) (lf 138549740404776) (lf 112711552868493) (lf 112711552868493)) (lf 15906218149) (lf 1679437) (lf 62129856716849)) (node (node (lf 47830836371463) (lf 131955623329876) (lf 47830836371463) (lf 47830836371463)) (lf 3557187603) (lf 14698602707) (lf 141304224653533)) (node (lf 4362346527) (lf 68723839311925) (lf 1135030266232520908) (lf 3162411))) (node (node (node (lf 2483200005) (lf 10604077086) (lf 2483200005) (lf 2483200005)) (lf 216195324652584968) (lf 6778691653) (lf 893035)) (node (node (lf 1187857) (lf 12214362166) (lf 1187857) (lf 1187857)) (lf 12819243183) (lf 15906480269) (lf 9445818463007429755056)) (node (node (lf 100615985488007) (lf 16644833400) (lf 100615985488007) (lf 100615985488007)) (lf 32988905898004) (lf 1761367) (lf 67077592039486)) (node (lf 319523) (lf 1135012671898730668) (lf 123710025212113) (lf 3227973))) (node (node (node (lf 2617319431) (lf 14227767331) (lf 2617319431) (lf 2617319431)) (lf 1044928033423917192) (lf 5302181895) (lf 68726792429613)) (node (node (lf 1812127763) (lf 15033958464) (lf 1812127763) (lf 1812127763)) (lf 62125695672361) (lf 16040714439) (lf 1859763)) (node (node (lf 102815008776339) (lf 16644923512) (lf 102815008776339) (lf 102815008776339)) (lf 30239925518358) (lf 1843415) (lf 3187075)) (node (lf 88253503491431971867082756) (lf 4228243487) (lf 59930162520101) (lf 3318163))) (node (node (node (lf 1122313) (lf 16912449571) (lf 1122313) (lf 1122313)) (lf 1925307) (lf 5369282628) (lf 62129856897103)) (node (node (lf 5704425477) (lf 15435874371) (lf 5704425477) (lf 5704425477)) (lf 97318390276241) (lf 132506252353741) (lf 1007675)) (node (lf 6241624077) (lf 12685107379) (lf 16846119067) (lf 3293463)) (node (lf 1368103) (lf 35738289143856) (lf 61029808365639) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 10940039198) (lf 1335429) (lf 1335429)) (lf 127005338427527) (lf 565315) (lf 136905372803303)) (node (node (lf 87420906365063) (lf 13087703092) (lf 87420906365063) (lf 87420906365063)) (lf 8707709976289488437388) (lf 6241755205) (lf 62129789599792)) (node (node (lf 10256777031044682629126) (lf 125358687682646) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12282405043) (lf 51132995624981) (lf 1153060609606910172)) (node (lf 10805829777) (lf 4094074925) (lf 6376054863) (lf 3309867))) (node (node (node (lf 10000343173) (lf 138549069316126) (lf 10000343173) (lf 10000343173)) (lf 97318121824421) (lf 46734412128261) (lf 1941739)) (node (node (lf 2951695242168969035784) (lf 15033876534) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 16040452263) (lf 7449747535) (lf 811091)) (node (node (lf 1237141) (lf 15772450916) (lf 1237141) (lf 1237141)) (lf 103366241173668) (lf 52232641372183) (lf 141304224686305)) (node (lf 1368227) (lf 35738356244511) (lf 17248821469) (lf 3162443))) (node (node (node (lf 4764917767) (lf 1835043) (lf 4764917767) (lf 4764917767)) (lf 483373) (lf 56630687948871) (lf 139104396091621)) (node (node (lf 10134659219) (lf 15772155968) (lf 10134659219) (lf 10134659219)) (lf 62126769446953) (lf 16040714383) (lf 16712130743)) (node (node (lf 119859250946194) (lf 138554572243056) (lf 119859250946194) (lf 119859250946194)) (lf 855784546461073558) (lf 2040021) (lf 3260675)) (node (lf 95119098552453) (lf 106115691372719) (lf 59380406698020) (lf 3309923))) (node (node (node (lf 2751537157) (lf 105564391079976) (lf 2751537157) (lf 2751537157)) (lf 4094042157) (lf 876635) (lf 7449927759)) (node (node (lf 14295408787) (lf 16107044931) (lf 14295408787) (lf 14295408787)) (lf 132503030833297) (lf 1080987069898670284) (lf 1135045110511911098)) (node (lf 52229017165847) (lf 16845889723) (lf 6241869909) (lf 3211553)) (node (lf 56628540153895) (lf 35738154827808) (lf 60480052543558) (lf 10939924496)))) (node (node (node (node (lf 1597575) (lf 105563719991326) (lf 1597575) (lf 1597575)) (lf 8486285992611741450374) (lf 1614019) (lf 132506789388457)) (node (node (lf 113811198713999) (lf 125356405981236) (lf 113811198713999) (lf 113811198713999)) (lf 7449485359) (lf 14027432133) (lf 141303419363505)) (node (node (lf 10671546503) (lf 131955757547606) (lf 10671546503) (lf 10671546503)) (lf 12282388627) (lf 46734747664404) (lf 1153060608667254972)) (node (lf 123705863954577) (lf 106115557187765) (lf 12913148743045081579550) (lf 3244337))) (node (node (node (lf 11074117765) (lf 12080930868) (lf 11074117765) (lf 11074117765)) (lf 128104984289447) (lf 125907840311429) (lf 1941613)) (node (node (lf 7674566190327676371080) (lf 15772074038) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8781505959783715618958) (lf 7449862223) (lf 2056439)) (node (node (lf 1319061) (lf 15435915366) (lf 1319061) (lf 1319061)) (lf 103366241058964) (lf 51682885550102) (lf 141303956250817)) (node (lf 29140078370853) (lf 4362592311) (lf 9445746397716005126304) (lf 3293515))) (node (node (node (lf 13355786375) (lf 15435874339) (lf 13355786375) (lf 13355786375)) (lf 10994736881380318609442) (lf 127007486173319) (lf 139104396091565)) (node (node (lf 12013756563) (lf 14227767363) (lf 12013756563) (lf 12013756563)) (lf 91882494582086001678942224) (lf 7583965261) (lf 2039929)) (node (lf 4093861909) (lf 1107989974220062870) (lf 6241869907) (lf 3350935)) (node (lf 125905424130181) (lf 105015642808479) (lf 128108474179749) (lf 3309933))) (node (node (node (lf 92918464454791) (lf 117659019165736) (lf 92918464454791) (lf 92918464454791)) (lf 7315234853) (lf 1794253) (lf 132507192058031)) (node (node (lf 14295670933) (lf 16912449603) (lf 14295670933) (lf 14295670933)) (lf 132504104607889) (lf 5839167571) (lf 68727664902236)) (node (lf 7010483411371519295630) (lf 35738222026805) (lf 8389369941) (lf 3260709)) (node (lf 56628540137479) (lf 106115691323553) (lf 135805324288167) (lf 105562780467216))))) (node (node (node (node (node (lf 155653) (lf 15033565200) (lf 155653) (lf 155653)) (lf 96218610196615) (lf 869299194305052832) (lf 8781695141208057757862)) (node (node (lf 5167521805) (lf 15771959336) (lf 5167521805) (lf 5167521805)) (lf 15906250925) (lf 1794243) (lf 1974385)) (node (node (lf 47830836371475) (lf 126458065109076) (lf 47830836371475) (lf 47830836371475)) (lf 1466419) (lf 102157552558725185994768402) (lf 68726725247036)) (node (lf 8191210140077751713934) (lf 8389107771) (lf 139103322218701) (lf 3260711))) (node (node (node (lf 1409359877) (lf 15033679902) (lf 1409359877) (lf 1409359877)) (lf 26940786663433) (lf 5704884293) (lf 1117024664621465768)) (node (node (lf 927837190414786694) (lf 136351522422836) (lf 927837190414786694) (lf 927837190414786694)) (lf 7449600047) (lf 13758931085) (lf 8892402629997261095088)) (node (node (lf 14429905047) (lf 1835115) (lf 14429905047) (lf 14429905047)) (lf 32988906012708) (lf 14832803989) (lf 8188182590)) (node (lf 123708011454609) (lf 139101174472877) (lf 122609976598687) (lf 3309887))) (node (node (node (lf 7231862348606289805445) (lf 1597475) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 128104984289417) (lf 1630279) (lf 68727060930605)) (node (node (lf 1204243) (lf 13087801408) (lf 1204243) (lf 1204243)) (lf 62126769446959) (lf 16040730831) (lf 2056403)) (node (node (lf 2080595987) (lf 16107044971) (lf 2080595987) (lf 2080595987)) (lf 34638307581975) (lf 15101255893) (lf 1157563658807279808)) (node (lf 29140078338053) (lf 4228341791) (lf 8634112179769926238370) (lf 3277139))) (node (node (node (lf 13355901063) (lf 16107044899) (lf 13355901063) (lf 13355901063)) (lf 1532079) (lf 4765294601) (lf 9298226494919463764140)) (node (node (lf 5704425491) (lf 1835203) (lf 5704425491) (lf 5704425491)) (lf 132504104607919) (lf 132506252353743) (lf 8389615707)) (node (lf 6241624097) (lf 4228341811) (lf 14832853147) (lf 3211543)) (node (lf 6641602578041397330052) (lf 35738356260913) (lf 1062975421309026468) (lf 3309935)))) (node (node (node (node (lf 9518817198302440767492) (lf 136349106503696) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127004935774343) (lf 1153027620231053472) (lf 132506789404901)) (node (node (lf 112159850864772) (lf 100067638165556) (lf 112159850864772) (lf 112159850864772)) (lf 12684992653) (lf 5436448837) (lf 62129722499121)) (node (node (lf 47832447049751) (lf 136353669906516) (lf 47832447049751) (lf 47832447049751)) (lf 3959873587) (lf 14430134419) (lf 141304224653501)) (node (lf 35736342749201) (lf 4362575917) (lf 1826911) (lf 3195179))) (node (node (node (lf 4630683653) (lf 15771877406) (lf 4630683653) (lf 4630683653)) (lf 22542538801160) (lf 5704818693) (lf 909419)) (node (node (lf 44533509398537) (lf 13087719478) (lf 44533509398537) (lf 44533509398537)) (lf 16040468655) (lf 1695823) (lf 1007715)) (node (node (lf 118208171532423) (lf 16913268860) (lf 118208171532423) (lf 118208171532423)) (lf 103915996995749) (lf 52232641470535) (lf 141304224751857)) (node (lf 417827) (lf 1135011022429913260) (lf 15101321425) (lf 3342661))) (node (node (node (lf 4764803079) (lf 14228414548) (lf 4764803079) (lf 4764803079)) (lf 1044931881915957384) (lf 6912925767) (lf 110016382146554406048989228)) (node (node (lf 3422740499) (lf 125357211287616) (lf 3422740499) (lf 3422740499)) (lf 35737416605713) (lf 13893165199) (lf 1728691)) (node (node (lf 120407194820755) (lf 16912449643) (lf 120407194820755) (lf 120407194820755)) (lf 34088551759894) (lf 2040023) (lf 3195139)) (node (lf 88255274378863047984037892) (lf 96111964126363120197550110) (lf 55531981545509) (lf 3342687))) (node (node (node (lf 1140924423) (lf 16912769148) (lf 1140924423) (lf 1140924423)) (lf 1053944579064430754) (lf 4698177544) (lf 62129856897071)) (node (node (lf 5704687637) (lf 15436636262) (lf 5704687637) (lf 5704687637)) (lf 132503030833321) (lf 123709085556881) (lf 16980599003)) (node (lf 270233571573268492) (lf 12685107355) (lf 9224371956933029675162) (lf 3326231)) (node (lf 30239724216359) (lf 35738289143840) (lf 61029808365607) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 92369580261406) (lf 1597573) (lf 1597573)) (lf 127005875298439) (lf 581699) (lf 132506789404841)) (node (node (lf 113809185431687) (lf 116560312827956) (lf 113809185431687) (lf 113809185431687)) (lf 1433647) (lf 7315497029) (lf 62129655382064)) (node (node (lf 10671546515) (lf 126458199326806) (lf 10671546515) (lf 10671546515)) (lf 12550840499) (lf 51132995510293) (lf 1153060609606910140)) (node (lf 12953329823) (lf 68723570810925) (lf 52232641437727) (lf 3326251))) (node (node (node (lf 11074084997) (lf 11274616867) (lf 11074084997) (lf 11074084997)) (lf 92919941079177) (lf 55531042021381) (lf 1958123)) (node (node (lf 97316511015049) (lf 125356540198966) (lf 97316511015049) (lf 97316511015049)) (lf 12819226767) (lf 6375989319) (lf 811059)) (node (node (lf 10805764233) (lf 131956697071716) (lf 10805764233) (lf 10805764233)) (lf 103366241173652) (lf 51682885648454) (lf 141304224686273)) (node (lf 1466531) (lf 4362592315) (lf 15101304993) (lf 3195211))) (node (node (node (lf 4765048839) (lf 1835171) (lf 4765048839) (lf 4765048839)) (lf 483375) (lf 56630687883271) (lf 132507057823949)) (node (node (lf 10403094675) (lf 131954281152576) (lf 10403094675) (lf 10403094675)) (lf 62125695639569) (lf 1712209) (lf 16577781975)) (node (node (lf 2214813717) (lf 138555109113976) (lf 2214813717) (lf 2214813717)) (lf 1107989974220161190) (lf 2040033) (lf 3293443)) (node (lf 125905692598437) (lf 106115691372703) (lf 55531914428452) (lf 3342691))) (node (node (node (lf 2751602697) (lf 11274838056) (lf 2751602697) (lf 2751602697)) (lf 7315267629) (lf 12175328519692063703106) (lf 7449927727)) (node (node (lf 117110136283283) (lf 16107724912) (lf 117110136283283) (lf 117110136283283)) (lf 106114751733905) (lf 1008921229322190992) (lf 2072701)) (node (lf 34636696870935) (lf 12550824091) (lf 8389369947) (lf 3178789)) (node (lf 56627600613383) (lf 106115691421873) (lf 60480052543526) (lf 92368640737296)))) (node (node (node (node (lf 1335443) (lf 10603749406) (lf 1335443) (lf 1335443)) (lf 8486322024707295297670) (lf 1630403) (lf 136904835899561)) (node (node (lf 96217938911367) (lf 126455917625396) (lf 96217938911367) (lf 96217938911367)) (lf 4228243495) (lf 15906513101) (lf 141303419314385)) (node (node (lf 12282224791) (lf 136353804124246) (lf 12282224791) (lf 12282224791)) (lf 6863008549520194945170) (lf 414377900465750036) (lf 8255299679)) (node (lf 123708011454623) (lf 139101174472891) (lf 123710025195679) (lf 3277107))) (node (node (node (lf 13221601413) (lf 12214255651) (lf 13221601413) (lf 13221601413)) (lf 128104447402121) (lf 125908377182341) (lf 68727060930661)) (node (node (lf 7674638247921714299016) (lf 131953610063926) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1450033) (lf 7449731087) (lf 2023651)) (node (node (lf 1220745) (lf 15772467302) (lf 1220745) (lf 1220745)) (lf 1499191) (lf 14967038151) (lf 141303956119745)) (node (lf 55528357437477) (lf 35738356146207) (lf 1859683) (lf 3342667))) (node (node (node (lf 10134610055) (lf 15436374118) (lf 10134610055) (lf 10134610055)) (lf 1433773) (lf 127008023044231) (lf 139104127590605)) (node (node (lf 14161240211) (lf 14228676692) (lf 14161240211) (lf 14161240211)) (lf 106114751783081) (lf 5436448785) (lf 17249018089)) (node (lf 6241345557) (lf 9076653868811560468630) (lf 8255152219) (lf 3211529)) (node (lf 99517413499013) (lf 864796144299327662) (lf 130307497435301) (lf 3342701))) (node (node (node (lf 11342520455) (lf 15033761832) (lf 11342520455) (lf 11342520455)) (lf 7315365933) (lf 1925325) (lf 132507191861423)) (node (node (lf 117110136283269) (lf 16913031292) (lf 117110136283269) (lf 117110136283269)) (lf 7084346957107568115856) (lf 6107603027) (lf 68727664902204)) (node (lf 8191075032088930599054) (lf 4362575931) (lf 8389369933) (lf 3309861)) (node (lf 88858040197222780681601030) (lf 141300197744817) (lf 128108608413863) (lf 9664225296))))) (node (node (node (node (node (lf 548869) (lf 125353990062096) (lf 548869) (lf 548869)) (lf 127005338443943) (lf 1153027620231151792) (lf 9076843046387410583718)) (node (node (lf 9887797121270329483268) (lf 131952670539816) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12684992677) (lf 1925339) (lf 62129856946257)) (node (node (lf 47832446984211) (lf 14227955796) (lf 47832446984211) (lf 47832446984211)) (lf 3691421747) (lf 14698586323) (lf 141304224768189)) (node (lf 1318945) (lf 35738221977645) (lf 139103053717709) (lf 3309863))) (node (node (node (lf 2483101701) (lf 125354929586206) (lf 2483101701) (lf 2483101701)) (lf 26940786647049) (lf 6778626117) (lf 1117024664621449384)) (node (node (lf 927837191354318991) (lf 138550545711156) (lf 927837191354318991) (lf 927837191354318991)) (lf 4058562945784431820814) (lf 15906611405) (lf 9445818464107209818288)) (node (node (lf 100615985488019) (lf 1925344) (lf 100615985488019) (lf 100615985488019)) (lf 32988906012692) (lf 121510330671253) (lf 8188051518)) (node (lf 1335331) (lf 139100905971885) (lf 1008928926708973774) (lf 3350935))) (node (node (node (lf 1105927) (lf 1335363) (lf 1105927) (lf 1105927)) (lf 792726454291169416) (lf 5839118407) (lf 62129722466349)) (node (node (lf 1543675923) (lf 116561118134336) (lf 1543675923) (lf 1543675923)) (lf 35737416605737) (lf 14027448463) (lf 2056371)) (node (node (lf 3959676955) (lf 16108052592) (lf 3959676955) (lf 3959676955)) (lf 34088551858214) (lf 16711868629) (lf 1157561459784024256)) (node (lf 55528894341157) (lf 4228309039) (lf 1876069) (lf 3293523))) (node (node (node (lf 13356032135) (lf 16107462768) (lf 13356032135) (lf 13356032135)) (lf 1925295) (lf 5436399625) (lf 1957999)) (node (node (lf 46732801122323) (lf 15301640259) (lf 46732801122323) (lf 46732801122323)) (lf 132503030849681) (lf 123709085573265) (lf 8389615675)) (node (lf 4093812749) (lf 4501284810151336230938) (lf 14967070875) (lf 3227927)) (node (lf 8412490009117514285188) (lf 35738356162593) (lf 1062977070777794724) (lf 3342703)))) (node (node (node (node (lf 1106053) (lf 138548129792016) (lf 1106053) (lf 1106053)) (lf 100617059360903) (lf 1153027620096835744) (lf 136904835916005)) (node (node (lf 112161729937549) (lf 105565196386356) (lf 112161729937549) (lf 112161729937549)) (lf 15906349229) (lf 6241787981) (lf 62129789829200)) (node (node (lf 47832446984199) (lf 138552693194836) (lf 47832446984199) (lf 47832446984199)) (lf 3691405331) (lf 8043744303020015894674) (lf 141304224522429)) (node (lf 4362346513) (lf 68723839311917) (lf 6376087639) (lf 3244331))) (node (node (node (lf 4630814725) (lf 131951999451166) (lf 4630814725) (lf 4630814725)) (lf 26391030841352) (lf 6778560517) (lf 876643)) (node (node (lf 2951623176328392572936) (lf 116560447045686) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 12819226791) (lf 5436465223) (lf 1007699)) (node (node (lf 118209782210711) (lf 126459138850916) (lf 118209782210711) (lf 118209782210711)) (lf 99517816152213) (lf 52232641470487) (lf 141304224751841)) (node (lf 811043) (lf 1564735) (lf 17248821471) (lf 3211591))) (node (node (node (lf 4764852231) (lf 14362001443) (lf 4764852231) (lf 4764852231)) (lf 1044931881915941000) (lf 5839052807) (lf 110016824881924623630434348)) (node (node (lf 5570224147) (lf 126456722931776) (lf 5570224147) (lf 5570224147)) (lf 62126769446957) (lf 16040845519) (lf 1126035161941164210)) (node (node (lf 120409073901723) (lf 16913358972) (lf 120409073901723) (lf 120409073901723)) (lf 279253416822489110) (lf 16711950549) (lf 3227907)) (node (lf 88255274414894044026257412) (lf 106115691405495) (lf 59930162274341) (lf 3162467))) (node (node (node (lf 2751537159) (lf 98967321215016) (lf 2751537159) (lf 2751537159)) (lf 1417261) (lf 5369282568) (lf 7584211023)) (node (node (lf 46732801122309) (lf 1925187) (lf 46732801122309) (lf 46732801122309)) (lf 106114751766673) (lf 132505178579089) (lf 16980598971)) (node (lf 1302559) (lf 16845873339) (lf 1810525) (lf 3277083)) (node (lf 56628003282983) (lf 292768064666468384) (lf 56631493189671) (lf 86871082516496)))) (node (node (node (node (lf 1204359) (lf 98966650126366) (lf 1204359) (lf 1204359)) (lf 6715398561535624495238) (lf 680003) (lf 136904835915945)) (node (node (lf 96217938927759) (lf 117659824472116) (lf 96217938927759) (lf 96217938927759)) (lf 3288719399) (lf 7315628109) (lf 141303419363565)) (node (node (lf 12282159251) (lf 14362173526) (lf 12282159251) (lf 12282159251)) (lf 12148170899) (lf 50583239802948) (lf 1153060609606779068)) (node (lf 15100813471) (lf 8389107765) (lf 6376054815) (lf 3178801))) (node (node (node (lf 13221568645) (lf 11275624488) (lf 13221568645) (lf 13221568645)) (lf 128104447402149) (lf 97926681115943859833552900) (lf 1925347)) (node (node (lf 114910844559497) (lf 126456051843126) (lf 114910844559497) (lf 114910844559497)) (lf 16040583343) (lf 7449731143) (lf 679987)) (node (node (lf 1319063) (lf 136354743648356) (lf 1319063) (lf 1319063)) (lf 99517749035156) (lf 51682885648406) (lf 141304224555201)) (node (lf 1859747) (lf 35738356211759) (lf 17248821457) (lf 3244363))) (node (node (node (lf 10134560903) (lf 15301640227) (lf 10134560903) (lf 10134560903)) (lf 876591) (lf 98531217821735768159698950) (lf 132507057823917)) (node (node (lf 14161191059) (lf 136352327729216) (lf 14161191059) (lf 14161191059)) (lf 62126769446929) (lf 7583965263) (lf 16577781943)) (node (lf 4093911067) (lf 1107989974220161174) (lf 136354475983060) (lf 3318163)) (node (lf 99517145063557) (lf 106115691307167) (lf 59380406452260) (lf 3178861))) (node (node (node (lf 9740061023700435124228) (lf 13087604776) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 4094009381) (lf 1695949) (lf 110620845065368920025317422)) (node (node (lf 12147925125) (lf 16643981379) (lf 12147925125) (lf 12147925125)) (lf 132504104607913) (lf 1080978823360118928) (lf 68727732019293)) (node (lf 52228882882575) (lf 9224227824150620029082) (lf 68725718556749) (lf 3195173)) (node (lf 30239724199943) (lf 106115691421857) (lf 56631426072614) (lf 98965710602256)))) (node (node (node (node (lf 1597587) (lf 13087522846) (lf 1597587) (lf 1597587)) (lf 1384489) (lf 1728707) (lf 136905372803241)) (node (node (lf 113810124955783) (lf 12080472116) (lf 113810124955783) (lf 113810124955783)) (lf 3154436111) (lf 14027432077) (lf 141303419314353)) (node (node (lf 14429708439) (lf 138552827412566) (lf 14429708439) (lf 14429708439)) (lf 1482805) (lf 50583239688212) (lf 8255168575)) (node (lf 12953329809) (lf 139100906021045) (lf 123710025162911) (lf 3309875))) (node (node (node (lf 11074183301) (lf 12215148598) (lf 11074183301) (lf 11074183301)) (lf 97318121808009) (lf 954875284410613892) (lf 62129722662989)) (node (node (lf 7674638256168252850316) (lf 136351656640566) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416622121) (lf 4058707078566841466894) (lf 2023635)) (node (node (lf 1319049) (lf 131956831289446) (lf 1319049) (lf 1319049)) (lf 34638307680295) (lf 14430036119) (lf 141303419248833)) (node (lf 29139809902597) (lf 4362592303) (lf 6913040483) (lf 3178833))) (node (node (node (lf 11208351879) (lf 1925155) (lf 11208351879) (lf 11208351879)) (lf 1532077) (lf 1035945575865442498) (lf 139104127590573)) (node (node (lf 7748434236364146507923) (lf 14362001475) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318524493969) (lf 62127843418129) (lf 140754200477928)) (node (lf 6241624091) (lf 1531963) (lf 6376087635) (lf 3293449)) (node (lf 125906229502117) (lf 864796144299262110) (lf 1062977070778040516) (lf 3211631))) (node (node (node (lf 9731907717) (lf 125355600674856) (lf 9731907717) (lf 9731907717)) (lf 11879686309) (lf 1695939) (lf 131407143362735)) (node (node (lf 954862087049461892) (lf 117661971955796) (lf 954862087049461892) (lf 954862087049461892)) (lf 8855301943827497320616) (lf 5704933395) (lf 68727664771132)) (node (lf 8191210140627843104918) (lf 68723839311931) (lf 139103322218715) (lf 3326245)) (node (lf 88859811084653856798556166) (lf 106115557105825) (lf 131407143297191) (lf 13087408144))))) (node (node (node (node (node (lf 155655) (lf 15771762704) (lf 155655) (lf 155655)) (lf 100616656707719) (lf 1153027620231151776) (lf 9076870068535266164902)) (node (node (lf 95117487743109) (lf 136350717116456) (lf 95117487743109) (lf 95117487743109)) (lf 11611185293) (lf 1053962173398220994) (lf 62129856946225)) (node (node (lf 30238650327047) (lf 15772319828) (lf 30238650327047) (lf 30238650327047)) (lf 3959857203) (lf 14295916691) (lf 139105067180221)) (node (lf 2214846481) (lf 4362575925) (lf 1008927827197329612) (lf 3326247))) (node (node (node (lf 4630585349) (lf 126454441230366) (lf 4630585349) (lf 4630585349)) (lf 26391030841380) (lf 5167947781) (lf 1925227)) (node (node (lf 927837191354310790) (lf 105565330604086) (lf 927837191354310790) (lf 927837191354310790)) (lf 11879702695) (lf 14832738445) (lf 9445818464106941382832)) (node (node (lf 118209782145171) (lf 16107962480) (lf 118209782145171) (lf 118209782145171)) (lf 29140413874196) (lf 990909030104334484) (lf 7382745150)) (node (lf 303139) (lf 864795044787683500) (lf 15101321437) (lf 3178821))) (node (node (node (lf 1543577607) (lf 1597603) (lf 1543577607) (lf 1543577607)) (lf 1044931881915957412) (lf 6912860231) (lf 68726792429645)) (node (node (lf 3422724115) (lf 117660629778496) (lf 3422724115) (lf 3422724115)) (lf 26941055115281) (lf 14966972615) (lf 1859795)) (node (node (lf 10404369013426501148690) (lf 16643981419) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 34088551858198) (lf 1761493) (lf 3162371)) (node (lf 55528894275589) (lf 4228309023) (lf 59930162520133) (lf 3211615))) (node (node (node (lf 7305658333200028598407) (lf 16644333688) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1532067) (lf 5436383241) (lf 7584211047)) (node (node (lf 3556941829) (lf 15302418532) (lf 3556941829) (lf 3556941829)) (lf 106114751766697) (lf 132505178595473) (lf 1007707)) (node (lf 6241624085) (lf 12819341499) (lf 14698569883) (lf 3277079)) (node (lf 8412526040113556504708) (lf 35738221944865) (lf 1892455) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 10603487262) (lf 1204357) (lf 1204357)) (lf 127005875364007) (lf 1597507) (lf 128108608659625)) (node (node (lf 112161729912964) (lf 12080144436) (lf 112161729912964) (lf 112161729912964)) (lf 15906218125) (lf 7315529805) (lf 62129789829168)) (node (node (lf 10256632915856606773254) (lf 15034138710) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 92484965266054652776169490) (lf 1744981) (lf 139104127525053)) (node (lf 1297071879269629968) (lf 8389140541) (lf 6376087583) (lf 3260715))) (node (node (node (lf 9463472261) (lf 136350046027806) (lf 9463472261) (lf 9463472261)) (lf 26391030824968) (lf 55531042086981) (lf 1007723)) (node (node (lf 2951695242168969052172) (lf 117659958689846) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 11745419407) (lf 6376005711) (lf 1007667)) (node (node (lf 118209782145159) (lf 15301697636) (lf 118209782145159) (lf 118209782145159)) (lf 103915996881045) (lf 47834326425623) (lf 141304224751809)) (node (lf 1351843) (lf 35738356244535) (lf 15101305041) (lf 3342663))) (node (node (node (lf 2617434119) (lf 14362632278) (lf 2617434119) (lf 2617434119)) (lf 385069) (lf 6912794631) (lf 110016824868412175078228012)) (node (node (lf 3025491222364862709779) (lf 12885778496) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 35737416572945) (lf 14966972559) (lf 16712130791)) (node (node (lf 119859250970779) (lf 136355548954736) (lf 119859250970779) (lf 119859250970779)) (lf 100617327796375) (lf 1843413) (lf 3252619)) (node (lf 99517413531813) (lf 106115691405471) (lf 59380406698052) (lf 3228003))) (node (node (node (lf 1140924421) (lf 100066832859176) (lf 1140924421) (lf 1140924421)) (lf 3288703013) (lf 5369266184) (lf 7584210991)) (node (node (lf 12147925139) (lf 1925315) (lf 12147925139) (lf 12147925139)) (lf 132504104607917) (lf 132506252353681) (lf 16846119099)) (node (lf 34636831121431) (lf 12819325083) (lf 68725718605909) (lf 3178785)) (node (lf 30239321546759) (lf 35738289045536) (lf 61029808136231) (lf 9663963152)))) (node (node (node (node (lf 1335431) (lf 100066161770526) (lf 1335431) (lf 1335431)) (lf 8486322024707362447522) (lf 811075) (lf 136905372803301)) (node (node (lf 113810124972175) (lf 15033860148) (lf 113810124972175) (lf 113810124972175)) (lf 4228259887) (lf 7315496973) (lf 141303419363561)) (node (node (lf 14429642899) (lf 15772336214) (lf 14429642899) (lf 14429642899)) (lf 12550856883) (lf 50583239802900) (lf 1139548160517701820)) (node (lf 106113677910161) (lf 8389107757) (lf 6375989279) (lf 3211569))) (node (node (node (lf 10000375941) (lf 12080021539) (lf 10000375941) (lf 10000375941)) (lf 97318121824393) (lf 125908377247941) (lf 2056427)) (node (node (lf 6493974569610265067656) (lf 12214689846) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040452239) (lf 5302181903) (lf 67076786634802)) (node (node (lf 1237129) (lf 138553766936676) (lf 1237129) (lf 1237129)) (lf 846776247694688404) (lf 47834259308566) (lf 141303956250849)) (node (lf 1351717) (lf 35738356211743) (lf 17248821409) (lf 3260747))) (node (node (node (lf 11208302727) (lf 15302156388) (lf 11208302727) (lf 11208302727)) (lf 876603) (lf 127008023109831) (lf 139104396091597)) (node (node (lf 14161207443) (lf 138551351017536) (lf 14161207443) (lf 14161207443)) (lf 91880723694654925561987088) (lf 5436465169) (lf 16577650871)) (node (lf 6241394715) (lf 1107986125593821334) (lf 6376104027) (lf 3326211)) (node (lf 125906229469349) (lf 105015911309471) (lf 130307766132901) (lf 3244397))) (node (node (node (lf 9731907719) (lf 116559507521576) (lf 9731907719) (lf 9731907719)) (lf 3020201997) (lf 1679555) (lf 132507192058063)) (node (node (lf 14295408773) (lf 16644595832) (lf 14295408773) (lf 14295408773)) (lf 132503030800529) (lf 1728595) (lf 68726792364093)) (node (lf 122608365592719) (lf 1548349) (lf 6241820749) (lf 3227941)) (node (lf 56628540203047) (lf 141300197744829) (lf 60480052314150) (lf 100065222246416)))) (node (node (node (node (lf 873787397950718084) (lf 116558836432926) (lf 873787397950718084) (lf 873787397950718084)) (lf 26940786663461) (lf 1859779) (lf 1117024664621465828)) (node (node (lf 113811198828687) (lf 15772057652) (lf 113811198828687) (lf 113811198828687)) (lf 7449468967) (lf 14832738501) (lf 9445818464107210014928)) (node (node (lf 12282159239) (lf 15302656100) (lf 12282159239) (lf 12282159239)) (lf 29140480991253) (lf 14295916693) (lf 7449862207)) (node (lf 15100813457) (lf 106115557138605) (lf 123710025097375) (lf 3211583))) (node (node (node (lf 13221666949) (lf 12885426211) (lf 13221666949) (lf 13221666949)) (lf 128104984289445) (lf 1026932878448541828) (lf 62129722662957)) (node (node (lf 7674638256168252850312) (lf 138550679928886) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62125695688745) (lf 14027448519) (lf 2023603)) (node (node (lf 87970997764232) (lf 136354877866086) (lf 87970997764232) (lf 87970997764232)) (lf 34638307680279) (lf 122609976533143) (lf 1157563659344281824)) (node (lf 55528894308389) (lf 4362592287) (lf 106993846205060452603936802) (lf 3211601))) (node (node (node (lf 13355835527) (lf 1335403) (lf 13355835527) (lf 13355835527)) (lf 1925293) (lf 963883583311200390) (lf 8855504637150434525356)) (node (node (lf 1220629) (lf 14362894422) (lf 1220629) (lf 1220629)) (lf 132503030849705) (lf 7583965201) (lf 2056315)) (node (lf 4093911061) (lf 4228358203) (lf 8255168603) (lf 3178765)) (node (lf 125905692565637) (lf 860289795624386718) (lf 1062977070778040484) (lf 3244399))) (node (node (node (lf 11342520453) (lf 126455112319016) (lf 11342520453) (lf 11342520453)) (lf 12685025453) (lf 1794255) (lf 1080995317913600174)) (node (node (lf 1237015) (lf 15034122324) (lf 1237015) (lf 1237015)) (lf 8855234388183685070992) (lf 6107619411) (lf 563017030879117372)) (node (lf 8191210140627843104910) (lf 4094124085) (lf 139103053766869) (lf 3211559)) (node (lf 88859811120685952352403462) (lf 141300197728433) (lf 9076870068535266394310) (lf 116557896908816))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25560c483b707d5 0xd624abc44b0a65 0xd521a8c3510d7e 0x1b8439243598622) (w 0x14d24adc3c712b3 0x1ab428a495d89f2 0x10a42ea495f8df2 0x1ab439249618c76)) (q (w 0x17d4359834892c7 0x259e225853892cb 0x9641e281eb0689 0x1d3c3b9878d0396) (w 0x2c3a3874d0e92 0x25ae11b840292d3 0x25b635f86c90c01 0xd1a4b7c6670e45))) (q (q (w 0x1ad429a49718d5e 0x25d6182834692e7 0x13e428b49778216 0x25ee37086fc92f3) (w 0x25f60898119003d 0x25fe27c810b0a6d 0x13e408585950a69 0xc6418b81509303)) (q (w 0x1e0e3f087829307 0x228445286511131 0x24343288900930b 0x1cb446449879212) (w 0x1cec46b49898e5e 0x1c424c5c9891256 0x66c418498d8d72 0x9aa4c7c92b11ae)))) (q (q (q (w 0x17c24c8c3cf07aa 0x13e429949938b7a 0x265e3f587b2932b 0x26660d081931045) (w 0x21dc4cdc54f10f5 0x267e35885d2933b 0x1c824d0c6d706a9 0x1ab439049a38dc2)) (q (w 0x14624d3c533134b 0x1b8439149a989f2 0x75c498826a9357 0x1c924d6c1af039e) (w 0x26c637089af8772 0x43a4d9c6ed06e9 0x1afc19949b58ec6 0x26e63b18110936f))) (q (q (w 0xc9a4ddc2e704d5 0xa741a249bd860a 0xbd4206429d8542 0x26fe31c87168543) (w 0x3e448549c18ada 0x194438c49c39146 0x1d563aa8768938b 0x24223b4c6c50e25)) (q (w 0x1ee24e3c8a101f2 0x96423987910f92 0x272e10383569393 0x273607983150665) (w 0x12de25b84bb134d 0xd5225dc2f50809 0xe8438a49a7875a 0x9643ac8792939f))))) (q (q (q (q (w 0x274610383508f27 0xc641aa49d387a6 0x275e103806693ab 0x9aa4ecc6b30ba5) (w 0x1f9c3b249db8dda 0x277633387268ecb 0x9aa3b5c7590ed5 0x23dc00f49df84fa)) (q (w 0x195c38c48f790ce 0x82436a860693c3 0x2796100835093c7 0x279e44b81a11119) (w 0x27a647f81a11189 0x27ae48781a1118d 0x27b60d781b10491 0x1c924f7c6390e31))) (q (q (w 0x1b2c1ab49f18dce 0x1abc39249f38d7a 0x15ae375856a93eb 0x9624fbc6b50a31) (w 0x199c34847918f22 0xb9c0e7824c93f3 0x27f64b1853493f7 0x2076408881d003d)) (q (w 0x27fe08e8121022e 0x213c46f897d1041 0x25f440f49ff93fe 0xd5a4bec8db1096) (w 0x6cc41e8a018dae 0xee41a54a038362 0x281e1dc83ea940b 0x1bea504c3050649)))) (q (q (q (w 0xee41a24a0b8dc2 0xab41538402941b 0x28461828a0c941f 0x5e426385650b49) (w 0x1bbc36645658302 0x284e35a83248ddf 0x285623989970fb9 0x1abc4d74a178cea)) (q (w 0xfba50dca0d1433 0x1f9c3a64a1d877e 0x2886005878d143f 0x17742f082890cc1) (w 0xa0c144824c9447 0xe941354a258cc2 0x28a631c8692944f 0x1ed2513c39d144d))) (q (q (w 0x287e239800b143e 0xc8a515c43b1445 0xc4419a4a2d860a 0x28c62148514945f) (w 0xcca519c65b0bbd 0xc141a24a3586ee 0x28e60df85d2946f 0x6040bd836f07b5)) (q (w 0x1d5e3ac87569477 0x173a3acc31501b9 0x28fe28a8a3d8d62 0xf5c520c28504d5) (w 0xc441ac83350666 0x291618b86cc9487 0x9aa523c1bf044d 0x1b8437c4a49862e)))))) (q (q (q (q (q (w 0x293637586cc9497 0xc9a527c0eb0a2d 0x6fc2ea4a51836e 0x295635a851494a7) (w 0x102252bc4291195 0x190c37d4a5986ee 0x297634386fa94b7 0x2a52fc6390df1)) (q (w 0x145a3a6c74f0e9a 0x198a3a7c3270d6a 0x198e35086a70936 0x1bba530c42908d5) (w 0x10a444c46ef8a12 0x299621488b294c7 0xd52533c4930df1 0x29260d8820f1492))) (q (q (w 0xcc2534c0410881 0xdc43664a6b8622 0x29be102826a94db 0x100c538c3ad0e45) (w 0x2886510825894e7 0x178253ac1dd14d5 0x1e3412c4a778842 0x145c35686f88f1b)) (q (w 0x29ee35585ce94f3 0x9aa3dac7b508e5 0x1ab437e4a7d8732 0x10a42344a7f8a2a) (w 0x2a0e01e83329503 0xc6a542c2850665 0xc0c19b40d981b2 0x2a2632e85de950f)))) (q (q (q (w 0x1d1e3a487470015 0xe9a3a4c3b70695 0x34c0a84a8b851a 0x2a3e21d85e0951b) (w 0x149a548c6b50a6d 0xc6436645898b12 0x1b8437f4a938a0e 0x1f405c46ff8c72)) (q (w 0x2a5e07f813e952b 0x23a54cc081017d 0x2a6e05f80bd00fa 0x2a7603982d30459) (w 0xc9254fc0ff0691 0x2a8e1ca8aa181d6 0x1452552c0df0a2d 0x18ec37c4aa794ae))) (q (q (w 0x2aae2b686f89553 0x106c29f84c708bd 0x190c1c986fa8a7f 0x2abe034813e955b) (w 0x265c3e34ab181fe 0xabc05147c788e6 0x2ace07f8536932f 0x29f255ac28104d5)) (q (w 0xa141d44a7d873e 0x96c13183a8956f 0x2a6617b8a989573 0x1c8255dc0d70a19) (w 0x12842ef4abd8cde 0xefc3924abf8bc2 0x46c1aa4ac18b2a 0xe542bc86fc9587))))) (q (q (q (q (w 0x2b1e35985d0958b 0x15e44bc4ac9864e 0xd32566c0eb1597 0x1b321a6c3c70216) (w 0x121431a88ef1576 0x165429c4abb8c6e 0x14dc35885f0959f 0x101c1708a7c95a3)) (q (w 0x175c1984ad38816 0x9f41984ad58e26 0x2b5e14187130d8a 0x2fa56cc5790a2d) (w 0x199c3904adb812a 0x96c12e83dc95bb 0x18342e0860495bf 0xd9c1d44ae18d9e))) (q (q (w 0xc445418a6a95c7 0x10a44cf85189507 0x2b9e35586f895cb 0x2ba61d0894d14f9) (w 0x1462575c4210bc5 0x199c2fb4aed94ae 0x2bc62de85f295df 0x97418981e50661)) (q (w 0x18c032835695e7 0x2bde0db833895eb 0x272257cc4c90cfd 0x25ea57dc6710ce6) (w 0x1ac42fa4afd8af2 0x2c062e0860095ff 0x27cc1aa82ad0431 0x7c42fb4b038d96)))) (q (q (q (w 0x2bc2583c667160b 0x199c2f94b098cce 0x2c362ca895a9617 0x1a3a587c6670be1) (w 0x19942fb4b118cce 0x2c5635585f09627 0x264258bc6390e25 0x2c66203840d05de)) (q (w 0x2c6e27c8a630a31 0x862501c1231405 0xd540d882a7023e 0x18ec37d4b1d86a6) (w 0x2c862218608963f 0x20c2591c63b0ba9 0xd5a592c91d0b2a 0x2ada593c1e901fe))) (q (q (w 0x2ade19a833306ce 0x2644594c2a70815 0x2642595c39f14fa 0x2cb6203840d05da) (w 0x264417080950571 0x2cb41cf8a7d1656 0x2cbe36283329657 0x14642b680df0e2a)) (q (w 0x2c5c2ea4b318a2a 0xce419981b70d8a 0x197c141840c962f 0x1c4c38a84a50b66) (w 0xf44177826a8b67 0x2cce203840d079a 0x10a459ac5790a29 0x2ce61078352966f))))))) (q (q (q (q (q (q (w 0x9aa59dcaff0a6d 0xcc19c4b3d879a 0x37c57b4b3f8062 0x2d0e32887129683) (w 0x240a5a2c7131299 0x25625a3c9090cce 0x112c29b4b498b2a 0x277e15489de9697)) (q (w 0x18125a6c0df15b1 0xc4c4ef4b4f80b2 0x2d4620683330672 0xcc25a9c59512b9) (w 0x137c2374b558d92 0x2d66364833496af 0x2a5adc4a9011d 0x1b4c30247578eae))) (q (q (w 0x11ba5aec5c10c16 0xb8c53e4b5f80e6 0xf44594835296c3 0x20ac5a989169653) (w 0x2d8e07f811b0246 0x24725b2c21306ad 0x46c0918b2512ba 0xf4453e4b6781fe)) (q (w 0x207a5b4c40d0816 0x42c4164b6b8b2a 0x112c2fb4b6d9176 0x2dc61b383dc96df) (w 0xd4a5b9c1e10669 0xab41ab4b758562 0x9ac5bbc31106b2 0x27e25bcc6b90dda)))) (q (q (q (w 0x1b5459c49f989be 0x2dee36a83589673 0x2dc61ac8b7716e1 0xd42542ca850669) (w 0x2dfe0f48b7d875a 0x202257bc37715ed 0x1b325c0c2d1059e 0xe3c57e4b8386da)) (q (w 0x2e1e22588cc970b 0xf641a882af0301 0xd425c5c1951713 0x16f42fa4b8d854e) (w 0x1c5a5c8c44b171f 0x1b845604b938dbe 0x2ddc5218b70972b 0x1c625b8c3110666))) (q (q (w 0xddc57e4b978512 0x2e6e39e8b329733 0x2dba5cec44b08d5 0xb4c4a84b6f8cce) (w 0xb4c4844b9f901a 0x17405b4ba18ffe 0x26442054ba380ae 0x1841a94ba58336)) (q (w 0x280e19d8a02974f 0x2ea61d1839b04d5 0x17fa5d5c0eb15b1 0x2e342054bad8b82) (w 0xf4c1a84baf87a2 0x20c408588be9763 0x2da45b08b329767 0xe7c177840c96c3))))) (q (q (q (q (w 0x2ede36085e2976b 0x18c43894bb98e22 0x101c1998b510d8a 0x10a449b4b518742) (w 0x265e02e89969777 0xc6a10bc1b1042d 0x18dc378431b8366 0x1a0631986808de3)) (q (w 0x170a22ec41b08b9 0x106c22f45c3883e 0x143620e850c88bf 0x10fa21ec4190879) (w 0x1064220443f8832 0x8560d882148883 0x86210dc1b10435 0x18cc33f42198362))) (q (q (w 0x197e318865e8cff 0x792330c6310cc1 0x6bc0f141e5835e 0x79e0d781e683c7) (w 0x29a25dec6d106b1 0xdcc06c4a698832 0xdce36886dc81b3 0x2be24efc1af13bd)) (q (w 0x18a43274af98c66 0x1936314864c8c9f 0x7ea325c6290c95 0x6a40ff41fb8352) (w 0x7f60d481fc83ff 0x140a187c1ab061d 0x104421a4503882a 0x11562098454886b)))) (q (q (q (w 0x19d20e4c1a70391 0x18b42df46758c56 0x72e0d381ca8b7f 0x274a0e6c1a70399) (w 0x1b4456149d38252 0x1d2608587489587 0x292256bc3a515ad 0x18c45124a498daa)) (q (w 0x99e1338af2944b 0x2c0a579c1971659 0x164425b4b038d7a 0x2bee3158afa896f) (w 0x290a595c1971655 0x1cd42d94a4396ee 0x25a60d389688b67 0x2a3a9c7530015))) (q (q (w 0x1d44005474b8e96 0x1d463c482588017 0x9623c4c78b04b1 0x1e6c18742598f1e) (w 0xc3e3ce830e8f17 0x11ca3c7c7b108e5 0x1edc239479b8f66 0x1ec63dc84728f3b)) (q (w 0x140a239c7bb08e5 0x1f0c28147b38f8a 0x1ede3e785be8a07 0x16fa3dcc7d30b7d) (w 0x1f342df47bb8fa2 0x1d863f487608b7f 0x1e3a3a8c7e90ea1 0x1fa42df478f8fd2)))))) (q (q (q (q (q (w 0x1dd63f587748b7f 0x1e223a5c7eb0e95 0x1fac3cd47898fd6 0x1dde3f387768f37) (w 0x1ea23c0c7e70f01 0x1f9c3db47a98fce 0x1de63f087788f6f 0x962005c7e10015)) (q (w 0x1f843ce42598fc2 0x1d763e4875c8f3b 0x1d4a3e0c7c90f81 0x1f243d847538f92) (w 0x1ece3e487b28f63 0x1e1a3bec7a50ef9 0x23bc00f47878f4a 0x11f623e801e8f4b))) (q (q (w 0x7a20ec41d003d 0x210c00f44198832 0x103e207801e8f87 0x7a20dc41b003d) (w 0x11dc00f441f883e 0x120e241801e88ef 0x7a3e2c875003d 0x236c00f47c991ce)) (q (w 0x1f3e461801e8f9b 0x7a3e8c8fb003d 0x237c00f47d391e6 0x1f9e455801e8fc3) (w 0x7a3f4c8eb003d 0x224400f47eb91c6 0x7e3fe801e9087 0x121a00ec01d090d)))) (q (q (q (w 0x4c24347fd908e 0x6600c84868027 0x1e92243c8610ff9 0x6d42e147a590c2) (w 0x3660d980d88b87 0x103a3e1c1a50f85 0x6d420f440f908a 0x1ee60d687b8883f)) (q (w 0x16fa3ddc1ad0f75 0x6b43db45bf835a 0x1f1641a87c48f6f 0x1f323e4c8570f91) (w 0x21043e747cd9096 0x1f4643587d08f9f 0x1f823e9c8650fa5 0x20f43f347e1909e))) (q (q (w 0x1fa642d87e88fcf 0x210a3f5c8530fd5 0x1fc400f47fd9072 0x1fc65248350803f) (w 0x1f3a421c1bf1591 0x178a423c11f022a 0xc8a43ac7030c72 0x2882448c1bf13b2)) (q (w 0xc940de8309060e 0xcc0f248ab8652 0x23da019c335150a 0x25240098019003a) (w 0x47c08a84189187 0x47c08a88f691b7 0x238e039822e91bf 0xd1a473cac70645))))) (q (q (q (q (w 0x1812475c3b70216 0x23ce10488ef8daa 0x23ee32984e90d3d 0x276632f828d0e29) (w 0x25da524c2a90601 0xea41994ac7878e 0x75c18a83349593 0x2efe1df83ea965b)) (q (w 0x14625e0c38707e1 0xe1c5df4bc381d6 0x2f1e225889a978b 0x14e4280844d0e99) (w 0x75419a4bc98a6a 0x1c425e6c3111797 0xe3c4aa49d993b2 0x2f4626f8692979f))) (q (q (w 0xc8a5e9c2090c01 0xbb459e4bd5837e 0x2cf6206840705c2 0xb845ebc3d10815) (w 0x149a59ecb3d1752 0x2e8c1ab4bd98842 0x1c8a5edc6d7025e 0xacc05b4bdd8cca)) (q (w 0xf41984bdf8552 0x99e133831317c3 0x101c56b82a904d6 0x17425f1cb51081a) (w 0x13ec50f4ae795ce 0x6dc2e94a1f89fa 0x37c358833917cb 0x197a5f3c51d0a2a)))) (q (q (q (w 0x2fae2528be98512 0x1afc38987150662 0x162c2a04bed8d72 0x27de4fb832497df) (w 0x1c6438a828313b5 0x7b40f98a2093b7 0x2f8e1d08be29443 0xccc01e828903c9)) (q (w 0x1c6438a86c50662 0x2fce1f0874497e3 0x99e18982670665 0x2fd617682e104d5) (w 0x17ca5fbc3ad0805 0x2fe62de866703e2 0xfc25fdc6c50e2d 0x18ac3474bfd85a2))) (q (q (w 0x69c1134bff8c52 0x2fd44054c018352 0x193a601c8671292 0x1472602c7b10fb2) (w 0xc341a34c078926 0x302e2b689ee9813 0x1ada606c6b5068d 0x1bb438a45c78b8e)) (q (w 0x304604b80bc981f 0x23a609c27d03c9 0x10421f4c158946 0x7c42fa4c178942) (w 0x2c3e2de8b0e9833 0xd2260dc6af0689 0x15b428b4c1d83de 0x100a610c717183f)))))))) (q (q (q (q (q (q (q (w 0xf0c3924c2387a6 0x6b42e88854984b 0x18ec2e74c27834e 0x104420b88e511f2) (w 0x18bc37d894a9853 0x1b8458f4c2b8c52 0x30be4868901185b 0x1bf2618c62f0df1)) (q (w 0x30d61c18c338dca 0x1c8a61bc63b1495 0x145261cc2970532 0x1c9a61dc4150822) (w 0x1c8a61ec2970532 0x193261fc62f0c56 0x123c620c78f0faa 0x3102621c62904e6))) (q (q (w 0x31161398c418c52 0xa5c14a8c1b1871 0x311e3c787bc9837 0xcca624c21f0689) (w 0x6dc5434c4b8622 0x313631685d0950f 0x313e37486750e45 0xd2a628c6b30be9)) (q (w 0xd12629c297052a 0x18a46184c55852e 0x6a40d3822a9863 0x3166138870298af) (w 0x316e323842f147d 0x17d2619c37d1865 0xa545784c5d80a2 0x16f42e84c5f8532)))) (q (q (q (w 0x12cc25c85f098c3 0x31961d08c4a98c7 0x174a62ec04f18b9 0x16f42e74c678056) (w 0x31ae1d08a6a98d3 0x31b624884950ba9 0x31be19b86c50e29 0x1c82622c4951889)) (q (w 0x1c92638c62f0c56 0x31d61d98c738dd2 0x317263bc4950b9d 0xddc1f54c798b7a) (w 0x31f631c871098f7 0xfaa626c6291899 0x29ec37d4c7f8766 0x320e02084189903))) (q (q (w 0x32161be83b107d5 0x8aa643c65903c9 0x643e44c898052 0x3162645c013003a) (w 0x1b5c1ac4c5984e6 0xe844358ae8991b 0x323e1d6872495d3 0x1752641c1af1905)) (q (w 0xddc4bd4c91836e 0x122c2478a3e9927 0x325e3ef8674992b 0x230264cc3bb07dd) (w 0x18b42e74c9b87de 0x1ba43914c9d8c52 0x32863178722993f 0xd6a538c66514e1))))) (q (q (q (q (w 0x123c4af4ca383d2 0x1f64325495f8916 0x1f9433a4ca58f62 0x32a637186fc994f) (w 0x1e4263fc37d18fd 0x1802655c2bd058a 0x1f82656c679041e 0x245c00e80130032)) (q (w 0x32c627d8514995f 0xd1a659c3d704d5 0x10b42354a199432 0x32de0f8822a996b) (w 0x230a65cc7e30ce9 0x65c2044cbb8dd6 0x32fe1b68266997b 0x792660c6ed0e25))) (q (q (w 0x1c4a661ca6b1506 0x33161358a270cb2 0x29f2663c0190fcd 0x2bcc5958ad3056a) (w 0xb8c1354ad3832e 0x6bc1984af385de 0x110c2a04b2b8366 0xcfc35b4cc981fe)) (q (w 0x1b145f587129997 0x2f9c1bb8a7e97d7 0x207c56987fe999b 0x201a667c84b120e) (w 0x643e94cd185f2 0x2862669c945003a 0xac410a4a198772 0x170a66ac6050bfe)))) (q (q (q (w 0x2f8419945c38c6a 0x335e0f8822697c3 0x1a3a66cc667104d 0x336e2e88af1043e) (w 0x337617280950179 0xcc2292c525066d 0x1afc3898be1190e 0x199c66d4c878d72)) (q (w 0x130c33f4cdb8b7a 0xb061608c9899bf 0x173a62fcc5f07dd 0x236264cc4250c8e) (w 0x7dc1a24c3b9876 0xd22671c3b519c3 0x12b42f84ce583f2 0x110c2344ce78962))) (q (q (w 0x33ae0db833499d3 0x33b6209841108d1 0x722677c20106a5 0xe2437d4cf184f2) (w 0x14fe031853e99e7 0x43a67ac3710de1 0x7f267bc00b0ece 0x3fc1a84cf9821a)) (q (w 0x5ec15980a299f7 0x33f623f859b02fa 0x2d4267fc63b0d1d 0x1cc43884d018e6a) (w 0x1c42682c6511a07 0xa0c17f4d078ca2 0x2ebc5d484069a13 0x1c62685c11b07a6)))))) (q (q (q (q (q (w 0x2f5a684c40d1a12 0x2ccc1cd8ba915e6 0x33362148ccc9a1b 0x2d92687c44b10fd) (w 0x12fc22f4b658daa 0x2d3e02b8b4e9a23 0x173a689c0570c11 0x1ccc6864d158c72)) (q (w 0x345e085895c9a1b 0x792643cc8717d9 0x17822ecc0410bb2 0x2a140f24d1996b2) (w 0x86268ec3351a37 0x1c5a68fc2af0daa 0xa0c38b4d218cba 0x19bc37489c89a47))) (q (q (w 0x14cc3938725096a 0x349e05181809a4b 0x34a632a81dd0bbd 0x2b0a695c6cf0db9) (w 0x17042ef4d2d87b2 0x34c630b86dc9a5f 0x34ce30685c10bb9 0x2b825bac2b516e9)) (q (w 0x2e9c5de4d358426 0x34c25d3c3110da2 0x134c3524d378e56 0x34ee03082189a73) (w 0x1b7269ec1e906a1 0x1c8269fc6cf0c1a 0x9e46204d418cda 0x12de25b84bc9a87)))) (q (q (q (w 0x34da25ec66d088a 0x11b26a2c651131a 0x10a42e94d478896 0x100a6a5c5bd1a93) (w 0x60a6a6c19717ea 0xf344ef418382a2 0x160438c4d4f94d6 0xd4402e81809aa3)) (q (w 0x2cf60d18b3c9aa7 0x145a51eca3d0a31 0xd126aac5570aba 0xd1a6abc1a90356) (w 0x104c2354d598772 0x146446c4d5b8822 0x297652e87229abb 0x14626afc2b70301))) (q (q (w 0x35860758411082a 0x281a6b1c0eb1351 0x13bc2dc4d6586ee 0x27c0c04d678e62) (w 0x35ae0eb83389ad3 0x14da6b6c06908d5 0x35b26b7c4150826 0x223a6b8c4110826)) (q (w 0x134c2344d739786 0x59c0b08a069aeb 0x236420889a91876 0x30ee11886009353) (w 0x4fa6bbc25b011d 0x153c4704d799ada 0x35f62a488e09af7 0x14dc0d080ff1af1))))) (q (q (q (q (w 0x105420988dd0aaa 0x37c6be86d90822 0x104420a88d90a32 0x6844704d799af6) (w 0x176e2ed85269afb 0x4fa6b4c59f1ad1 0x1a8a6bfc1910102 0xb3c1f74d818cf2)) (q (w 0x844266867e9b07 0x15026c2c6050bfe 0x19442ef412b8256 0x362621e85e09b0f) (w 0x154c4704d8b9466 0x363e03d824a9b1b 0x5426c8c3870649 0x100a2b4c6ed0ad2))) (q (q (w 0xe541924d939322 0x365e0c683ee9b2b 0x6341f54d9985aa 0x36761c78a089b37) (w 0x1aa26cac3051b29 0x26a446e4d9f85ea 0x35e4460854f0a92 0x142c06e48a99152)) (q (w 0x45e08b80ef062a 0x230612382ad0815 0x19824d4c6511981 0x17042f04cc1851e) (w 0x368639a89ce9af3 0x296a6d1c3b907d1 0xc146ac4a5b871a 0x369e26f86909b4b)))) (q (q (q (w 0xa343304da985aa 0x2b163708ac49b57 0x22a64548d8d11e9 0x14ca6c6c2d10d21) (w 0x1a826d6c4150826 0x8743104daf8cf6 0x22a645488e09b63 0x103e03d807f081d)) (q (w 0x105406f80f91ab9 0x8241244d5d8822 0x48c29b88dc9b67 0x36d620a841301fe) (w 0x28a438b4db79152 0x36e626985b89453 0x37c09f4dbb8b16 0x206c28c81951b7b))) (q (q (w 0x356c4ac80690b2a 0x1fea6dfc411082a 0x137c09f881b0322 0x14cc67680df0b2a) (w 0x23c46ad80690a32 0x23646df88f90ca2 0x23842a4854f11ba 0x23b420987f1075a)) (q (w 0x22a46db8411082a 0x17042ee85e10512 0x14640cf8dbc9037 0x23843fdc0730ff6) (w 0x35c420884151ab6 0x21cc6b8cd7b11b2 0x206e6db881b0c1e 0x6146be83ad1935))))))) (q (q (q (q (q (q (w 0x326e454813f06a2 0xd6a6bec7311389 0x1d743c24dbd8dae 0x2ac0fd875d80ea) (w 0xcec00480050446 0x7a414f8c9b1152 0x17d42f88ced01be 0x104c6ad80690a32)) (q (w 0x2ae20b8411082a 0x236264dcc8f06a1 0x23a46db80ab1af6 0x1ada40dc81b0157) (w 0x1cac36e4dbf863e 0x153c6b088d89b83 0x8241ab4d6191c2 0x371607c83349b87))) (q (q (w 0x10446ae8ceb0ba5 0xc4440d88e5082e 0x206e4548d61111e 0x35761d682bb07d1) (w 0xc925cdc1a11735 0x371e1aa8d618606 0x31926e4c1891789 0x18446e04dcb81f2)) (q (w 0xc5c15a826a9b9b 0x8240e9835706a2 0x373e45488ed108a 0x10546ad80690ff5) (w 0x1fee6bd88d90822 0x206c42288a911b6 0x103c1244dd191c2 0x18041ab8dcf0632)))) (q (q (q (w 0x236c6e888730412 0x22a436a881b108a 0x1fec439440f8b82 0x103c01a80411b66) (w 0x36d447088a91036 0x3bc19a440f9152 0x103c05547fb83ae 0x7ec26f875c8157)) (q (w 0x17c42fa8ced0cd6 0x183c47888e91ab6 0x14209821d0c32 0x22a419d84170012) (w 0x36dc6b840058156 0x22a2002c00510e6 0x110401f8a69145e 0x35cc40d8d7b000a))) (q (q (w 0x35ec46c8411082a 0x263c081fe800b 0x28ba055c14906e9 0x25cc1a4440f83ae) (w 0x4c00e87cc8883 0x1f323aec9070032 0x19fa40dc0ef01ea 0xc4c19848458556)) (q (w 0xb6c4dd48db83ae 0x81416f824a91d3 0x29a636a83529377 0x117a676c4f90a6d) (w 0x356e30086030da6 0x35c624a855708e5 0x2722522c6d51489 0x78a6b9c3c1078a))))) (q (q (q (q (w 0xa7c0fd4d7b8082 0x23ca6d9c5f10bea 0x12442344db58b82 0x36de32084d90df2) (w 0x373e07280ed0ead 0x374628380f30eb1 0xf5c5138d2104d5 0xdbc0a84d2187b2)) (q (w 0xa341b3826a9ba7 0x334a6eac7150e22 0x35c2669c9450026 0xc9437d80290eae) (w 0x2826ebc3230dfa 0x265c1a8805b0236 0xe401782448143 0x374e6e9817a805f))) (q (q (w 0x33da6ecc0f51509 0xca41828309005a 0x36d267bc513064a 0x30740e54db58c1e) (w 0x1e343a98777021a 0x14c29b4ddb8f22 0x1f0a6eec10d0692 0x112c2fa4ddf862a)) (q (w 0x1fc59687c29bc3 0x6a41a44b2d80f6 0xefc4fe4de38356 0x13e45a54de58b2a) (w 0x37a608a87c29bcf 0x1f0c6f5c0f516e5 0x37b6188811f022a 0x309a6f7c3d119dd)))) (q (q (q (w 0x6a46f04c278c76 0x309c42a4de1835a 0x2c2e5858858984f 0x25ea6f8c54910a1) (w 0xddc2938df38ada 0x21226fac0f90666 0x3ec5e54df78852 0x272e09789ca9bf3)) (q (w 0xe3c6fdc18907d5 0x6b40d38d489bfb 0x38061688c009bff 0x2c2e0d681a91615) (w 0x2efa701c0f51799 0x47c6f44e058312 0x1b5c6f0884c9bd3 0x21226f0c6d510b2))) (q (q (w 0x21344078df916a6 0x3fc091811b1bd2 0x15e46664de98622 0x9ac1e68b709c0f) (w 0x21740d28a2f039e 0x37846f4835916ee 0x3bc07a87c29c13 0xd5c1038e091c17)) (q (w 0x37a61888de11bd2 0x922704c38f07d5 0x259a018c1d50062 0x153c4284e0d8b2a) (w 0xeb42ca89fc9c1f 0x21640d48b909c23 0x21547088353041e 0x203c091884d1bda)))))) (q (q (q (q (q (w 0xc445bb80ff0236 0x83c5804ded9bc2 0x384631c85d09603 0x214252fc56d14bd) (w 0x29f433388631736 0x17cc6f6885d034a 0x2fa5cdc1a9035a 0x1472709c4ef033e)) (q (w 0x384c4284e1588c6 0xb4416788630fde 0x17442c8b9b107e 0x300415d8e0b0426) (w 0x69c0d4822b00d2 0xc441ab8de91066 0x20fc51a83ea9737 0x1fba70bc185033a))) (q (q (w 0x2e6c09f8e1700e6 0x1a41888359075a 0x20cc0d381a90456 0x312a5cdcde11bd2) (w 0x21346f2883f14fa 0x47c091880f1c16 0x6945cd80ff0236 0x14d25cdcded10ba)) (q (w 0x6a450649a5934a 0x197c3894de18356 0x283441f4de98b06 0x384c4314ded8e6a) (w 0x382c41f80911c02 0xaec09f87ef0816 0x30041d6806900e6 0x203c0ca8d5718ae)))) (q (q (q (w 0x20ec6f180ff0216 0x236c2d94c019736 0x23a420382a106e2 0x20fc1d081a1081a) (w 0x69460088331bc2 0x21345cd883b10ba 0x6ac0d48ded0a92 0x26522d9cb9b1076)) (q (w 0x7745444c018896 0x38060c984069bdb 0x11a270bc3770e2d 0x378441d4e198926) (w 0x16cc4284de19736 0x2146250843c8b67 0x309a70dc1a10815 0x21542d988690b8a))) (q (q (w 0x1fc03d87c2984f 0x6743f747c3827e 0x3fc0348073027e 0x6ac0d4834918ae) (w 0x2e6c41d8de1107e 0x382e7058b2c8fdf 0x81453e88db04d5 0x69417a8655048e)) (q (w 0x177c6f0883f10ba 0x387630785c103ae 0x29f41988b3f1bbd 0x91c126820b040a) (w 0x378441f885d034a 0xcac2838df49bbf 0x100c07c8ddf0f86 0x64c1d688490842))))) (q (q (q (q (w 0x203c6ab8dff0ba6 0x21546f180ff0216 0x69c17a86131c3a 0x21a45cd883b035a) (w 0x21346f0883f0b66 0x2b2c424432b9be2 0x1fbc3e1c0df01f2 0x37c442685b310d2)) (q (w 0x16cc3e18868901f 0xcac40788328f87 0x2cb42508a248657 0x75c3e185df0bc2) (w 0x170440788330c1e 0x16cc1958863184e 0x364a195cdf1109a 0xe6446d47c38326))) (q (q (w 0x20ee1958b0a901f 0x1864126807b1c15 0x203c474883b10c6 0x20fc42e81a503ae) (w 0x15e470a41a59bc2 0x1fbc06f80f91092 0x6b40d48c570bea 0x69441985b310d2)) (q (w 0x37da0d2c32b10b2 0x6b40d385d30a8e 0x21320d2c1a510aa 0x21642fa81a50896) (w 0x6960d681a90656 0x6a630084c908bd 0x6b608f807b027d 0xcae17a86130495)))) (q (q (q (w 0x117a2d9c6830e7d 0xddc4f747ef8416 0x69c07583269067 0x6960d288370356) (w 0x3720d3c19d0815 0x2b6a0d5c5070292 0x383c424483785ba 0x1b5458041a5834a)) (q (w 0x20fe24686929077 0x282a424c3870651 0x1032426c63b0712 0xddc6054855833a) (w 0x1aa4261868090b3 0x9fc17d485d8d42 0x21a6020843c90c7 0x2c0632b84e90d51))) (q (q (w 0x2c2e33286390d3d 0x11ba252c4a50cc1 0x105c3dd4b2d80d2 0x1ede20b87b68f77) (w 0x16fa3dcc4170f71 0x12a46604417882e 0x206e07c881a8b7f 0x272a5cdc72b1a89)) (q (w 0x184c4dd49cb8dae 0x302e3148d709377 0x316a345c68b1885 0x62c1604c278aea) (w 0x30163148c048583 0x2cf2460c2db1181 0x164425e4b3d8e6a 0x180c35d8606897b))))))))) (q (q (q (q (q (q (q (q (w 0x181e18a87fa8c07 0x257a3fdc48d1929 0x135425e495f8aea 0x310e0df89bc897b) (w 0x28e262bc1cf18d5 0x1b0c2ed4c5b8b7a 0x325638a871918de 0x287c3738dbf0a31)) (q (w 0x9e401280491882 0x2e3c234846b091e 0x16f42e785d3161e 0x21645294cc1834a) (w 0x1ada42cc8911462 0xcfc3ab8d458f72 0x2564226844b020a 0xcec45485330a6a))) (q (q (w 0x10a42158d57834a 0x35c627c851509f2 0x28c26c9c1c7064d 0xbc43544dbf89f2) (w 0x7c41a44ddf8cb2 0x378e2a988c89bc3 0x1c626f8c61d1b81 0x127c4344df78942)) (q (w 0x2e6c2ee85df1bff 0x18741b94e0b8ca2 0x211e07a88469c1f 0x38561af83610689) (w 0x16f470ec44b0be1 0x11a427b8bd89c3f 0x24c46454e218a66 0x19641d287189917)))) (q (q (q (w 0x14dc02785f69c47 0x1d5c3dd844d0cce 0x1ac425e84730f62 0x81c1244e25834a) (w 0x3407e4e2780f6 0x18f42e740fd802a 0xd22714c6b1084a 0x1452715c105061a)) (q (w 0x732716c57514ce 0xb1c2704e2f84de 0x346c6e242c78592 0x2e444874d1b81f2) (w 0x7a410289210a8e 0x247c53e88e9048a 0xc4c03f8011124a 0x37e407c81d50672))) (q (q (w 0x10c253808c9c63 0x112c2344e338a42 0x10c30c85be9c6b 0x38c421d8a8f0bc6) (w 0x75419c8b590742 0x16222dfc0f900fe 0x16946af443f887e 0x18ec5e845898d46)) (q (w 0x16541e389fc8b4b 0x38c64118d5f8216 0x22c40e788e90f86 0xccc62583390626) (w 0x243c429892501f2 0x2c344874e378a8e 0x208c1d0892b0a8e 0x80c1224e399c6e))))) (q (q (q (q (w 0x80409a83509c77 0x22c45b48e3d87a2 0xe644748a7d1c72 0x2da642989251c6e) (w 0xd4471cc1150fd5 0x2c344584e3f835a 0x2e3c48f4e3f9c7e 0x24843038e418896)) (q (w 0x7a410182050fd6 0x2da41fb84011c7e 0x243c2df80f91046 0x214c4928a7d0a8e) (w 0xfde71b83a11256 0x44c6e28233027d 0x3e410187eb062a 0x18e42c489268803))) (q (q (w 0x11b42e884d309be 0x1626487844b0b7a 0x248430186790e7d 0x10fc23a845f0b12) (w 0x247c0a581b70482 0x141c3038dd11b8a 0x1ec40187eb062a 0x3e403481370102)) (q (w 0x102c2a883a10a8e 0xe64474839f1322 0x29f41fb81930802 0x16fc49288531c6e) (w 0x46408987ea8803 0xfdc0c98401027e 0x17721fbc5bf01f2 0x1932200c521094a)))) (q (q (q (w 0x1ac42e985cf04f2 0x4c00e801e887f 0x287a252c8070032 0x190428b851d0856) (w 0x1a422c4c1a50dee 0x35022dfc295053e 0x144c5294b698d5a 0x6fc31d8ae71086)) (q (w 0x1a441398c049ba3 0x15742814e378d1a 0x38fe1c686fc8a07 0xd1c1a2804f0221) (w 0x124c31f89c89c87 0x39160d285d30ba2 0x391e373858d0e41 0x1c8a724c19902f5))) (q (q (w 0x16444e4497192e2 0x149a725c1a50b1a 0x69457d4e4d8d8e 0x22ae0d288aa95f7) (w 0x1d1a510c1a51441 0x6940054747834a 0x1d2e0d2874a8017 0x1d5a50fc1a5143d)) (q (w 0x6943a64757834a 0x1d4e0d287528e9b 0x1e4a3c8c1a50f21 0x6943c64793834a) (w 0x1d460d287508f1b 0x9623c4c1a50f11 0x6945e44259834a 0x27260d289c89793)))))) (q (q (q (q (q (w 0x3492655c1a51955 0x6946b94d25834a 0x33de0d28cf69ae7 0x373a6ebc1a51bad) (w 0x6946ed4dcf834a 0x19b4338893c834b 0x393e3958e0e9bb7 0x39463a9878503f9)) (q (w 0xd5a729c1090a69 0x183c3004e5592da 0x91272bc5c10412 0x1a043514e5983d2) (w 0xd5c100826a8d03 0x396e35c86c50dda 0x39760e587530ef5 0x397e3c6878103f5))) (q (q (w 0x7400980190fd5 0x1d5c2394e61924a 0xfc41d78caa9cc7 0x127c6fb4e6587d6) (w 0x1c643758586893f 0x6fc1934df78e26 0x39a636287109ccf 0x180c537c1b114dd)) (q (w 0x36c2b381509cd7 0xc940148e5c9cdb 0x21c05b4e5d8646 0x1792737c07d17ea) (w 0x12bc3464e7183be 0x1752739c66d0e42 0x39d621485190642 0x39de2c884450a65)))) (q (q (q (w 0x112c2268dcf0f71 0x26d63a589b49cf3 0x39ee12d8263074d 0x181273ec1c50645) (w 0x39fe369820b08b6 0x2a82740c2990ce9 0x108c7314e83870e 0x370e36a8dc29d0b)) (q (w 0x162c2ce895d122d 0x3a1e0bc817f01fe 0x1be2744c6e112dd 0x154c4924e8b8af2) (w 0xbe46e889449d1b 0xaec1178073100e 0x8243044e8f837e 0x3a4e10a86089d23))) (q (q (w 0x3a5631886370e25 0x11ec2ee88690bbd 0x182274bc6350c62 0x12047304e9983d2) (w 0x395a74dc48508f6 0x16422f4e9d8daa 0x180c2108ce89d3f 0x24c41a281e90bba)) (q (w 0x18cc1828bd10c76 0x33a626f86350c62 0x33a445c86d517a5 0x322a5e9c6350c66) (w 0xaec5e9860f0b4a 0x120417984a5075a 0xbd44a2847b090a 0xfcc3188637168a))))) (q (q (q (q (w 0xfec74a4b4587f6 0x182c74b4bd387e6 0x1a1455585b899d3 0x1b844ac89ab0b16) (w 0x1824221846d09a6 0x1a161d686350c66 0xfc1828a97068d 0x178c45c843d006a)) (q (w 0x6dc0f486850daa 0x18c423d822f045a 0x1a1628783ad0c6a 0x88409f80df1379) (w 0xc141a38a3701fe 0x2d244154a9780d2 0x2a5c45c8aab87a6 0x25143428549122e))) (q (q (w 0x3a6c747893119d2 0xfe41d682bb0a1e 0x25345a2888307f6 0x153c730468597a6) (w 0x1214240847b168b 0x33a60df822e97a7 0x1a14747cbd3120d 0x1b5428f86cc8d0b)) (q (w 0x18d431b83111896 0x8bc55883469d2f 0xccc44181b70606 0xaec07c83f70672) (w 0x22e41d6854f07f2 0xfcc342889f1d2e 0x18cc11f8c3a9d2f 0x1942ff4c3b8c6a)))) (q (q (q (w 0x3a8631a86330c02 0x18cc1098af50c11 0x6dc1984ea38c6a 0x7a411c8883044e) (w 0x1b32752c89f0576 0x3a94304845b0a1a 0x18cc31b80151d42 0x1e92752c635090a)) (q (w 0x2f8419986cd01aa 0x2b2a753c6350c6e 0x15246574ea981be 0x3aae4ac8595124a) (w 0x227c1f98ea51d4d 0x2532752ce970d0a 0x1c4c19989171d52 0x18c431b8ea50da6))) (q (q (w 0x1a1444f83f307f6 0x792752ce97120e 0xce2756c25f1876 0x1edc2e28ead1d52) (w 0x163435b8e2d0f6a 0x179c476862709f2 0x1b8439184b9001a 0x116c0954ead92b2)) (q (w 0xf7c2c58ead195e 0x11ec134826512b2 0x241c1d684850902 0xc4436583031d2e) (w 0x1c4c4a68685113e 0x18c41fd863707e6 0x3a4a095cea50d7e 0xce409f8c3b0a7a))))))) (q (q (q (q (q (q (w 0x18d4132863301ea 0xfcc18886bf167e 0x3a9418a812b0f4a 0xfe61fc8685113e) (w 0x854749c45f0c11 0xfe407a83391876 0xc54188812b0f4a 0x1a1444f8ea50d7e)) (q (w 0x18d424082650c66 0x7c45c8412b87e6 0x1a1635f8be087f3 0x398274bc12306ad) (w 0x120423d8ea58a92 0x3aa44834ead890a 0x17ac1a24eaf81f2 0x1b8435b87230bd7))) (q (q (w 0xccc18184f9075a 0x24ec7578c4b1172 0x253475689170256 0x3ac61f983fb1d2a) (w 0xfdc44181f10689 0x22e475889070a9e 0x3abc1998c4b0606 0x25347568917075a)) (q (w 0x4ac49d83f31d2a 0x3a544a64eb187f6 0x3ad627c8a4e9d67 0x3ade08a811f0f49) (w 0x6fc75cc5df1261 0x3af60f88a369d77 0x398a75fc5531cc1 0x3a946574ec1821a)))) (q (q (q (w 0x3a54755894c9d87 0x3af445c83d31056 0xeb4242848108f6 0xbd4755c8831276) (w 0x4ac1f983fb128a 0x1292762ceb1113e 0x3b1475582f313f2 0x11ec15d8eb1113e)) (q (w 0xfcc1fd84850902 0x33fa095c12b1276 0x48c65743f38cce 0x10841a8846b0896) (w 0x7a40f885e31172 0x11ec117822d036e 0x18d431884850902 0x220c09582bb00e6))) (q (q (w 0x121424082f9094a 0x335c45c4eab88f6 0x7c41a988b899af 0x1b643114eb183d2) (w 0x1b6c4a44ec58bce 0x89c0db85df1d8a 0x252644186350c62 0x3ada36dc6db0c45)) (q (w 0x18c436d85df0082 0x22e41a885e70c6a 0x3b160f4888303e2 0x18c476286db0bb9) (w 0xaec4a485e70c6a 0x1b6e4988eab0256 0xc0c3598eb10be5 0x32bc45c86d7064a))))) (q (q (q (q (w 0x3ac33389791412 0xe84388889f0ada 0x1214240847b0c6e 0x37ca4a4c3770c62) (w 0x37ce4a6840706ee 0x1b843488dbb0e41 0x25244a68df30cce 0x241c49281a3080e)) (q (w 0x97c17f812b0576 0x24c4755894504ca 0x39824a4c6db1106 0x11ec31b87110b02) (w 0x36ee31884850902 0x134c2dc86230801 0x68c39086910b16 0x1b844a2863504be))) (q (q (w 0x199c6dd8e61129a 0x120423d82bb1292 0x97c17f85e7090a 0x24c4755894504ca) (w 0x190c4e444018db6 0x25262a58cae8db7 0xd2a200ce8d0801 0x22e40f88dbb878e)) (q (w 0x3fc08e81231056 0x3aae0f8822c9be7 0x3aac4a2807319a1 0x227c64688b917f2) (w 0x151c48384291472 0x16f409582bb1be6 0x121465784011106 0xca2668c47b0902)))) (q (q (q (w 0x34ec1aa4df3837e 0x12144a44d3b86a6 0x25324a4c47b0902 0xc4463583351d5e) (w 0x2bf46fa89069d63 0x104342837715d2 0x2c7435e8eb103ca 0x97c1fc88b90622)) (q (w 0x17142f3812b04ca 0x2c7666888830802 0x3fc08d8e0d1055 0xaec11381e906a2) (w 0x10040df8cd10256 0x335c58e889f1106 0xaec58e889f037e 0x241a200c8830802))) (q (q (w 0xaec6d34b1d8b02 0x121424082f3094a 0xbd44a2866708f6 0xfc21e44018802) (w 0x18c423d83390bc6 0x6fc44f4cd18c6a 0x18d431885dc99af 0x11ec39d8e609d63)) (q (w 0x1c42762c4850902 0x2532763c6310c6e 0x14542b68ec7185a 0x241c1bb842909f2) (w 0x4ac7628551080e 0x9945748e949d8b 0x1cc6744ec9929a 0x120423d860b1916)))))) (q (q (q (q (q (w 0x6dc75d4ce9890a 0xaec0398ebb845e 0x220c17c84a50c62 0x1204242863505ea) (w 0x18c475d4ecb88f6 0x35ec2ee4ebb8c6a 0x18c412f8d7b8bbe 0x8c42ef4ecd8c6a)) (q (w 0x11a422186031d9f 0x18cc758842109be 0x100449d86350c62 0x121424082f3094a) (w 0x37c6c94eb188f6 0x1e440c98753027e 0x43408583c11056 0x189c36989171c56))) (q (q (w 0xd2407f834511da 0x151c4834ed1860a 0x17fc221845f1502 0xc141a282a31da2) (w 0x82411b820b1172 0x18d4200893b03d2 0x1a4c31f86910c66 0xaec17984a509be)) (q (w 0x3b2c4a28eb11916 0x3b4e240847b090a 0x16400681e70491 0x97c76986031ab6) (w 0x24ec31a84810c66 0x251418e8eb10802 0x6dc75c4eb19d96 0x18c40f48227148e)))) (q (q (q (w 0x356a75cc6351106 0x1a4240813f00c6 0x37c31986350c06 0x3b3445c8c8b1886) (w 0x3aec75c86010daa 0x3ac444182ff033a 0x18cc12f82bb1d96 0x1214240847b04ca)) (q (w 0xc74200893b0c6a 0x1d4c28086b69d63 0xe043c987910f72 0x88403883230726) (w 0xd1c1e08e4a9d73 0x189c28080c51aae 0x25626abc6e111da 0x355c0d28dd70782))) (q (q (w 0xc844bd86fb092a 0x1b8418288ed0c4e 0xbe467484a49aaf 0x1214240847b0576) (w 0x355a75dc4011276 0x6fc7568917097a 0x7bc0f581bd0372 0x3ac58e89249aaf)) (q (w 0x18dc6ab894d0e22 0x282475d89450c62 0x3ac418283770646 0x8b455883489aaf) (w 0xddc50480df1aae 0xc1409582bb080e 0x25a47158ec29563 0x6e40de80470782))))) (q (q (q (q (w 0x8b45238349068a 0x1214240847b044e 0x355e18288ed0c4e 0x1cd44a686e11d71) (w 0x189c31285c51d36 0x7ac558830511da 0x4fc08e891703de 0x355c11089bd01be)) (q (w 0x20ac03482bb0802 0xbfc0ce8a97078e 0x97c75888831d76 0x3947474a9784ca) (w 0x3a3e38e86b69563 0x47448b85010a6a 0xf1c3c6882b0f6e 0x189c07f83470782))) (q (q (w 0x162c0a0817c9d37 0x140429a882b019e 0x2ac47618d5f020a 0x4ac242848108f6) (w 0x8bc0df81b91d36 0xc1415d8d5703d6 0x108c2354ab18802 0x157428184550f6a)) (q (w 0x1c9433686b70a5a 0xf0464f86e9068e 0x2c4b487bb0f5e 0x2ac43a687530eae) (w 0x8bc0df81b9037a 0xaec6ab81ef152e 0xc1420088ed0c4e 0x3aec17f819d128a)))) (q (q (q (w 0x99412f8eb11106 0x25247628c8a8a07 0x1214240847b0c1a 0x140c2aec4011276) (w 0x3aec4a282ff033a 0x220c758826504be 0x245c567882a8a07 0x3fc091811b0886)) (q (w 0x22e436a83510c12 0x4ac31a86330a06 0x2752281c4011276 0x241a4a4c7a51d6e) (w 0xfc21d813f16c6 0x1a40ce89310bc6 0x8b417f81b7037e 0x99412f8ebb044e))) (q (q (w 0x7a444186350c62 0x17e410989490576 0x3ac4200893b0a06 0x6742ae45f98256) (w 0x97c308894505fe 0x1576200893b04ca 0x7a42fc8d571171 0x140e15d88830a06)) (q (w 0x11a406f85cd064d 0x182407f8443027e 0x18d43198ed10692 0x1cd473045f9860a) (w 0xc141918377080e 0x275608285349293 0x1e6c48b85010b1a 0x18243bf86d30e96)))))))) (q (q (q (q (q (q (q (w 0x11a4035844303fa 0x25240e385cd08de 0x18cc337866d0bf2 0x189c242848108f6) (w 0x137c49d88ed0c6a 0x18ec4a6863f0c7a 0x17e40d08e608bf3 0x1a441218239043a)) (q (w 0xbcc25284df0d26 0x322c17a89450576 0x121475885030c1e 0x100449d848108f6) (w 0x47c22f45f98256 0xd4430481231293 0x8e42fc88b90daa 0x12043198eb10a06))) (q (q (w 0x100449d812b0c6a 0x1294039822c8a07 0x11ec15d862505f2 0x37ac0f484850902) (w 0x220c36a83591d6e 0xc4453482090aba 0x24ec0958503113e 0x110c56744a58802)) (q (w 0x245c41584a50bfe 0xd6407f81230236 0x4ac31a86330daa 0x140c44f84011276) (w 0x3bc07a87a4894b 0x18c02f81828abb 0x3bc0a84183802a 0x28c059813f0bf3)))) (q (q (q (w 0x9a4132817d0302 0x64c09584850902 0x120422f811d0a76 0x2cc281889e8167) (w 0x12946af88b88167 0x1524059882b122e 0x60c41540b3924a 0x22e44ca897f0b16)) (q (w 0x4ac2428269094a 0x2cc22d89170886 0x20aa095c4011276 0x3e409f8d5f0326) (w 0x140c252889f1172 0x116c48b806300b2 0x241c200893b0166 0x2bf457440b38256))) (q (q (w 0x1c5c4a6412b86ee 0x37c28b8acb0ada 0x245c27c812b0666 0x99431b86bf0da6) (w 0x161c38b4a978c62 0x18dc4a68ec90e6a 0x2ac6318848508f6 0x147466884291261)) (q (w 0x89c0db8ab10af2 0x17fc11c88830576 0x241c54b860903d2 0x18cc200893b17a6) (w 0x227c06f80b30c6a 0x227c132812b0a06 0x2ac65e989070a06 0x2ac409f83fd0671))))) (q (q (q (q (w 0x15c4418227036e 0x7a411c821500c2 0x227c54b86090bfe 0x9943198503094a) (w 0x100449d82bb0c6a 0x2ce5e989070166 0x1b32200c1891439 0x129631a863709ee)) (q (w 0x20ac2c581851475 0x26c4030805d07de 0x85448b83b91abe 0x180c36a86d31172) (w 0x253415d86350bfe 0x13bc34f88d10e62 0xbec17e86330c62 0x186132825f0166))) (q (q (w 0x17e031805f1475 0x245c6af882b08be 0x99436a86d31172 0x14a422f45038902) (w 0x152448b4ab18902 0x140c7508ab1159f 0x1a7c03085ad0b6e 0xbf4318863309de)) (q (w 0x2cc132825f05f6 0x12140c14061924a 0x60e132826907b6 0x346a281c38f1299) (w 0x227c48385b78622 0x8bc23581bf0852 0x3aca558c9311106 0x26d25e9c3770712)))) (q (q (q (w 0xc2429985370b2a 0x227c5e983230d6a 0x334619d88ed0b6e 0x12342ab84af1cc5) (w 0x14cc29b8469018a 0x13e421485190a2a 0x334268dc8ed0c4e 0x346c48385b719ae)) (q (w 0x340228ab100e2 0xaec240844308be 0x24c444180b311a2 0x37c19a4ab1922e) (w 0x371448384290a32 0x6fc44f8311094a 0x18240f48227036e 0x18cc36a8ead1562))) (q (q (w 0x1a7444182bb0c6a 0xbf4030860b1262 0x129613280b304be 0x1d342b885770f69) (w 0x234415d8da29563 0x129605984a51172 0x140a668c547122d 0x1294281c3771d2a)) (q (w 0x97c17e80610d3a 0x18605988d104ca 0x5f2252c9f50689 0x5c419c882b151a) (w 0xd2c1bb818501fe 0xee42528da307de 0x9940f4823107b6 0x18415d848504d2)))))) (q (q (q (q (q (w 0x2a3605988d10676 0x20ac0c2805f1ab5 0x245c1dc8d5f07de 0x2a3430086030da6) (w 0x18d424082650c66 0x2cc468833b0576 0x335e1c383e8951b 0x227c05988d10576)) (q (w 0x2cc46883b9151a 0x3bc0c1841a951b 0xce40c4882b01ea 0x30ec3048387113e) (w 0xcec31a88610c66 0xfa41bb83ef0472 0xee415d8061151a 0x227a0c1c0b311a2))) (q (q (w 0x8fc35f8331070e 0x2a341f483770306 0x23441dc80610576 0x335c44f41838166) (w 0x3a8c1a88311075a 0x1824756845f00c6 0x60c45c86d50412 0xaec31a84810c66)) (q (w 0x60e03080b311a2 0x21860c1858b1935 0x1ab443089af1171 0x162c05988d10a66) (w 0x1940c1853f0886 0x1e2229fc45b122e 0x7f4722877f04ea 0x19b433786ab0dce)))) (q (q (q (w 0x31d439389af009e 0xee42528a191b46 0x179c15d88ed0c4e 0x24c40c1858b043a) (w 0x234430989450c1e 0x117a430c0610166 0x60c240853f0a76 0x18cc36a8e908a77)) (q (w 0x2184301453f8c6a 0x18429f88b90c66 0x21840f48a1a90c3 0x2cc468853f1172) (w 0x14ec0c1858b00c2 0x339c67189c880c3 0x1aac373848f04f6 0x2c443488c9f0d5e))) (q (q (w 0x23b4313866712de 0xee4030893b0576 0x201a0c1c0b311a2 0x60c4a282f7031a) (w 0xaec1dc8da307de 0x38720c1c0b311a2 0x199c29dc96f0d56 0x201c17b894510c3)) (q (w 0x365a50dc0611276 0x286c05988d10576 0x60c45c86d7122e 0x30ee08d8350951b) (w 0x24ec333844b15a1 0x30ec4154c9b80c2 0x2a341d683bf19af 0x2cc46881831172))))) (q (q (q (q (w 0x253427c8c20951b 0x37c07c838f120e 0xddc31886370666 0x2cc1c388d09843) (w 0x355e190851c9a37 0x368c1df8cd71171 0xaec68d83e9075a 0x1e9268dc0b311a2)) (q (w 0x35744684d5b83aa 0xc441a94d5d8166 0x35746d188b91b2f 0x2a3405988d10576) (w 0xd2a6aecd1b113e 0x147c55d4e918a62 0xc4462583570d9a 0x234228fc6350c6e))) (q (q (w 0x72255dc0b31842 0xcb412441c98052 0xd1c0c280ff027e 0x2cc46882bb07de) (w 0x147c45c8abb0606 0x227c48b8d5d06ee 0x3a6e1dc8a8d1a36 0x3a6c59f807b0f49)) (q (w 0x147c45c8abb062a 0x234448b8d5d06ee 0x346c44f8a8d0166 0x9d413d85d08a3f) (w 0x272c6ad82489577 0xc441ab81270622 0x227c54681831172 0x3a5a0c1c51f1a36)))) (q (q (q (w 0x20440349cb8622 0x22e41dc83ef031a 0x227c28f81831396 0x234415d8a8d1a36) (w 0x258c4ab41838166 0x272e1c48da28a3f 0x9a412f83a90661 0x10a42ee8930951b)) (q (w 0x1efc27084690842 0x14cc716858d0f36 0x153c48384f91cee 0x18d431886270896) (w 0x24ec370892511da 0x356e4928acf00c2 0x24c26aec3bf1055 0x6dc11085e5171e))) (q (q (w 0x356c4a64e9b8c62 0x18c4277869f0e62 0xbf434189250c66 0x97c05982fb0152) (w 0x28320c1c18304ca 0x316a17dc1f118a2 0x1d2c4dc4c518852 0x6f411749b9861a)) (q (w 0x114c0868b3a9ab7 0x3ac63bb878c9677 0x3ace371856f0df1 0x234415d850307d1) (w 0x42c4b345038166 0x3aee09183509d73 0x25e2761c6bf0661 0x37c07c890702c6))))))) (q (q (q (q (q (q (w 0xfbc1f483770666 0x245c05988d10576 0xd441d68ec59d5a 0x3b1408d8d5c9d97) (w 0x357676580b311a2 0xe1c765c3bf07d1 0x234415d811b1056 0x2df41f44ecd8166)) (q (w 0xaec34e8ecd17a6 0x23440c18d5d113e 0xeb467d4d5d8166 0x2a450d8c9b1d9b) (w 0x35744a2830105fa 0x245c059826504be 0x286c48b4d5d9d5a 0xc0405482fd1d5a))) (q (q (w 0xc06059825f04ca 0xee468d8ec5113d 0x2cc4688d5d1172 0xbec74884a49437) (w 0x259a68dc1f10772 0x17dc3a6871f018a 0x112c235822100da 0x24c43c685e30842)) (q (w 0x6fc0dc83b3077a 0xc941f481b7037a 0xc4444f8bd30646 0xbf434e8d1b1172) (w 0x189c132825f1106 0xaec47686350c62 0x2344030893b0306 0xc0c75689170166)))) (q (q (q (w 0xeb466b4d5d9436 0xfc41f488b90316 0x2cc46882bb1b46 0x335e6ae82f7100e) (w 0x326445c8e4b1361 0x227c4a6831106fa 0xddc5e98abb0e26 0x16f470f867319ae)) (q (w 0x18dc34e86191262 0x24ec47686310c4e 0x286c756891700c2 0x2cc46881831aba) (w 0x326c67d88b88307 0x251418083ad0772 0x245c05988d10306 0x8dc10c41839d5a))) (q (q (w 0x8e4767423780ae 0xc060c186350c62 0xe1c0db8a6b113d 0x85c1f4822706ee) (w 0x14cc180871f1106 0x17d42fb89310d62 0xaec132844b1722 0x2cc468818303d2)) (q (w 0x286e66880611276 0x8c611c82310bc9 0x245a11cc3011261 0x2e3c180c5490896) (w 0x24ec0c181e90472 0x1c7c281423980c2 0x13e474d85330d3a 0xc0448b843d0bee))))) (q (q (q (q (w 0x8b4113800d0a92 0x8e444182fd0432 0xaec23d826504be 0x24ec0c181e90166) (w 0x249450d890700c2 0x2ce33589c880c3 0x2b220c1c1bf18c1 0x8e6134825f01f2)) (q (w 0xca2281c3b91d11 0x112c587466b836e 0x286e1d68c3a922f 0x2b2631f863d1391) (w 0x1a4a583c44b160d 0xddc1f44bd389b2 0x334616883e89937 0xc9266bc4290a31))) (q (q (w 0x33c42e74cfb86ee 0xc1c1914cf18ba6 0x1d5c3d584349abb 0x10a42b78cb08f57) (w 0x13fc2c685329963 0x1d443ea4e918896 0x3ab63a98caa9d37 0x3b160dd82c5045d)) (q (w 0x174a623cc4709c1 0x2e3a767c1c10866 0x327a768c1f308a6 0x19b43484ed38766) (w 0xa6c1164ed5895e 0x1e340f7874c9daf 0x1b8c2ab86f89db3 0x1b941c086fa8dc7)))) (q (q (q (w 0x3b1e2c08ec69db7 0x1c6276ec66f0f19 0x145c192856d06ee 0x3b8613889c89dbf) (w 0xfa2771c6e115b9 0x122c4e44ee5859a 0x18d431885e29dcf 0x3bae3c4877e9dd3)) (q (w 0x100a776c3ad07d5 0x123434643ab8756 0x11a2777c6410df2 0x7f2778c4af0966) (w 0xecc3c84eeb9dd6 0xf4c2054ef3877a 0x16a44cb81809deb 0x1cc468186a509de))) (q (q (w 0x24ec1808aef128a 0xd641a886d503d2 0xefc415811b032a 0x12043198637075a) (w 0x326a2d4c0610c62 0x3a8c4418ea705a2 0x2bba64dc3110412 0x326c577c93b0602)) (q (w 0x46c188835703d2 0x199c58a896e9937 0x1b5449d8301162b 0x30845df4c9b9936) (w 0xc4464d882b0312 0x366c4034ea38b52 0x1a9474a84ef06ee 0x3a8c6cdc9450e62)))))) (q (q (q (q (q (w 0x16a403086310c66 0x3b222d4c8d1159e 0x2c7274ac94d0e6a 0x57c0b1871712f2) (w 0x18dc1f783e906ee 0x24474346378c62 0x3bc2ae890702a2 0x12141348d7f0a9e)) (q (w 0xc0c5e54b1d832a 0x4641a3855d0f4a 0x201c58e80ff0226 0x18dc16882d51106) (w 0x157674a88d1129a 0x18de2ca810b1431 0x9a41ed855d1056 0x16a445c83b904ca))) (q (q (w 0x366c74a88d1129a 0xee403086310c66 0x23444a685a91172 0x2bba2aecacf1d2a) (w 0xd641a886d503d2 0x16a41d68c9a8b53 0x15745ca882b0236 0x1ac438f853295df)) (q (w 0x24ec18085f50bee 0xd641a886d503d2 0x5440bd4b1d875a 0x1bec162864a9937) (w 0xddc3ea822f0b8a 0xccc3c780690066 0x13e47548e2d027e 0x220c18888ed0c4e)))) (q (q (q (w 0x366c11c89069b37 0x23443798a8d036e 0x8e60ca811b0622 0x241c6d98c7919d9) (w 0x16f4605854f0f0e 0x30844d6897b0df6 0x370c49d8301151a 0x9a41328239043a)) (q (w 0x2bbc188833b11da 0x25642c685910dc2 0x2e54415811b163a 0x2b3c2ae86f311a2) (w 0x190441f86f88473 0x189c1f4837d1c96 0x1c8c3378a5b11da 0x153c483483f8dc2))) (q (q (w 0xdf47258575135b 0x20fc34386fb0df2 0x23b43138a5b0cde 0x20fe370872311a2) (w 0x8b408680250e99 0xa7c1a58e2b044e 0x1e6c3ee86751d02 0x2a3647686270f6a)) (q (w 0x26b4577c4f91c59 0x1c8c25c8d1b151a 0x26c441f858d0dc2 0x234411c88b90772) (w 0x1ec051483f8aba 0x12041328d7f027e 0x121451d817d0bf2 0x28e132826907b6))))) (q (q (q (q (w 0x7a403f81d50489 0x44c08c834b0f4a 0x20fc44180a301fe 0x184586882b032a) (w 0x22e44d8858b0772 0x2b3c2ae88d10472 0x16a439e89448147 0x8e60d080610816)) (q (w 0x24c21edc3ad1555 0x3adc4a28b1f1bd6 0x100c11c873d06ee 0x1b8403083db0816) (w 0x8e656783110342 0x190c6b98e4b1a81 0x1bf437d85730c82 0x100c39e8377128a))) (q (q (w 0xeb41e083c50816 0x1b8403088ed0c4e 0x2a5c30444858342 0x8542a7845f120e) (w 0x18d424082650c66 0x4fc02c8d1284cb 0x153c4838ea9152e 0x16a60d086350c66)) (q (w 0x117c304823b0bfd 0x18cc2d48a9704ca 0x4fc29486350902 0x684757854f120e) (w 0x16a6215875684cb 0x11ac08685f9820a 0x99449d844b1696 0x241c27c8aef08e6)))) (q (q (w 0x189c09f854f00d2 0x3abc45c81a111da 0x391457b8b1e84cb 0x272241fc8ed0c4e) (w 0xddc37d8c990c92 0x20fc4a2873d081a 0xc2c14f8b731262 0xd2c3d283030d66)) (q (w 0x3fc0898119068e 0x12e42c68eaf04ca 0x20ac24289590e46 0x1844768627161a) (w 0x8e445c81a10dc2 0x28e567855d0146 0x3ba41c38df31261 0x8e606f803d007e)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(4,14647174191377277050886),(5,1805979735667294212),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,657604719426961424),(23,792726454290980997),(24,8560104494653659848837),(25,8412530547011919970441),(47,549705528586604144961552375943),(48,1925297),(80,927845989125062799),(81,15772426421),(85,75564874335441879278280851),(89,18777597050402363529304283675741339692),(108,100067639189659),(126,116560313360519),(139,118209647952019),(149,869298644079460437),(193,486445391383273513),(210,1182075622925584638699248678375628351238979588),(211,1153027620231053457),(212,609136625549358436973200851078),(213,64382199778490725839306899),(214,824251651279978631),(228,10773132750418941878293),(229,10773348923201055662084),(230,10773348927599370608644),(241,810742502202318980),(242,1026915284316102788),(243,1026919682631049348),(253,10846928735012546469894),(254,10847144907794660253702),(255,10847144912193109417990),(266,819750800968704134),(267,1035927981531660455),(268,1035923583082487942),(269,1035927981531652230),(280,8707894634869595381927),(283,1035925232752582793),(284,8670640824109853220905),(300,1806001728584532012),(307,1026924081684324520),(334,30239925592079),(336,9445818439364976648352),(352,35737282273297),(355,101552757571491347288137769),(381,463909248888660009),(384,129207716601927),(391,14905230450026009223186),(397,837769598330101906),(405,8892371081156141301896),(422,391843407506751519),(424,104465886920854),(428,1107989974220185750),(441,140754200363191),(469,623980117481228580915017777312),(493,8670839014387214164055),(505,563012082741321776),(507,1008923427472842921),(508,463926292795285545),(512,4362469407),(519,1031424932129874068),(523,213861857525859),(524,887298196832829572),(525,896305396087570564),(526,950348591616016516),(527,124804368744580),(538,11953940565911115702276),(542,116561924366468),(543,110016824881920224040419396),(544,423386197419933718),(554,12027736550504854511622),(558,126458200178887),(559,117661570228358),(569,15053020595190753755202),(571,923326993851793540),(574,932334193106534532),(577,986377388634980484),(579,119860593524899),(591,1153060606586691772),(594,51681207705638),(603,4058707082415199346758),(605,9445818439365111021737),(606,7584014415),(641,563012082741026871),(646,981902380739747986),(655,56631157776446),(658,66801010733996155004666020),(669,508967237945319486),(671,1058472919314129065),(690,554661822473859659052858130574),(692,139105066508434),(693,9335052421375286984858),(708,20771479616327491387610388546950692870),(722,563012082606669841),(724,15089819496200320204806),(729,1157563659344150641),(731,8412674664949647474820),(735,62127776063527),(737,15436906723),(739,4501496501875354673202),(748,1049447026616762533),(749,71637304411861567680061588),(757,4095641109555126394930),(764,1012661249408274960244520706054),(769,1071984270166769830),(771,125906229469331),(795,47833118335007),(805,13429734148748914294828),(806,13429788193594314162220),(807,13429788191944442740780),(815,1080994217999302828),(816,1135039063399170220),(817,5192920853161189796119410466226348),(821,90713736257556),(826,13503521126143398363182),(831,131957436039342),(832,596758434119235748101247860910),(834,135802303979653),(837,37480722203630075017445425),(877,20771479616327491572077834781940203566),(881,68726725271643),(887,9076816018191838306482),(888,138555311210682),(895,130300517253180),(931,1751936540138848260),(932,391848905400434719),(933,1769950938648330244),(934,1787965337157812228),(935,414377898519330836),(936,1751958533056086060),(937,1823994134176776196),(938,3318039),(939,1842008532686258180),(940,7748447747163028619411),(942,981901280825409620),(944,3186967),(946,3252503),(948,1153060608666992819),(949,3350807),(954,3219749),(955,3252517),(956,3285285),(958,3350821),(960,3252519),(961,3285287),(963,3350823),(964,1769972931565568044),(965,14757656497436332810258),(966,1783483730447679532),(967,14352044320389790793794),(968,1819512527466643500),(969,1842030525603495980),(973,14499618272979467206722),(974,14794766178158820032578),(980,3252549),(981,247613398103503846055725809668),(984,14942340130748496445506),(985,14942268070955837972498),(986,14610298737421724516418),(987,218259904036963),(988,224307217989731),(989,222108194734179),(992,3318097),(993,70729281737441757120184479),(994,756685010740740136),(995,12950091770787864870978),(996,1026900988382969956),(998,954843394345042004),(999,864771401797632064),(1000,1134987379439861884),(1001,1080944183911415920),(1008,963850593599782998),(1011,819735405523927094),(1012,1035908187637710950),(1013,123155101302916),(1015,8523359645637123842215),(1016,8634116662475879710870),(1021,55531042119757),(1022,810728206269186100),(1031,1031430430090764457),(1037,99515802632276),(1038,711649014467035166),(1049,1153060607592603709),(1051,62870599741582824055120008),(1053,8781695141208258961583),(1057,486444288650321940),(1058,131957436039345),(1059,7084373982552213594176),(1060,35737684967444),(1062,563012082606809141),(1064,130306356584580),(1066,1153027620096835729),(1068,633901768398830479985848262697),(1070,77380144848956866029813934),(1072,62129319895102),(1073,7084401001952498221200),(1076,116561924366501),(1082,69219341984054532276715580),(1096,454900949786730537),(1108,1491011),(1109,2150098844208105591415721020260358),(1120,77379812613877415105822880),(1121,1117012568181407864),(1133,1031427681311695017),(1135,1116993323036344440),(1137,26391030824977),(1139,486444289120182308),(1140,8633945523490613698722),(1141,391848905400533023),(1143,8560329705973257527462),(1145,8560329705973257527465),(1147,1116972980930379896),(1149,77380144857964065217847501),(1163,62129320009815),(1188,963883583311110295),(1194,35738154885151),(1195,56631157776466),(1196,8389378110),(1197,68725785419807),(1198,51682885672982),(1199,68725181653069),(1200,563012082606972964),(1201,6308913214),(1202,463909248217432086),(1203,56631157776406),(1204,144296340263207871467024375518977994047492),(1205,58337681405923517195878537),(1206,1071984270166614182),(1207,67077793439806),(1208,60477300727830),(1209,51682885394454),(1210,34088551882774),(1211,391847256133115935),(1212,50583374045204),(1213,8389361724),(1214,954846142989500446),(1215,391859901523484703),(1216,47834460512287),(1217,119859049816219),(1218,8744567407048492089396),(1219,8744711522236567945300),(1220,141304224751680),(1221,141303955292224),(1222,1153060609405583580),(1223,1134995625105424414),(1224,8633945526239057166495),(1225,60480052568134),(1226,51682885673030),(1227,113260906021007),(1228,12953329694),(1229,14295564328),(1230,11274977320),(1231,55530907795492),(1232,968378385771675798),(1233,8389509214),(1234,60479448473622),(1235,1107986125593690175),(1236,9445872508951535780027),(1237,8389509182),(1238,15772426324),(1239,67076518060087),(1240,68725785501751),(1241,9334908288592877338778),(1242,19949268407121976427069444),(1243,135802303979668),(1244,212945636062480596847296561156),(1245,1085494515534733448),(1246,30240126828564),(1247,1139548159443697773),(1248,1139548157295566941),(1249,1116974629257904180),(1250,9445872508951536042172),(1251,1080945831702069300),(1252,262470492037476332793191841836),(1253,562985691240636464),(1254,117110606307475),(1255,9445872513898734166197),(1256,855784545856962695),(1257,869295344739147911),(1258,423386199232012307),(1259,59848580340445931772117127),(1260,77380587633869427754893516),(1261,633901773306272447823716139170),(1262,62129319952446),(1263,1053947328648847525),(1264,9445872508950931939516),(1265,8781695141206178586793),(1266,855784546259771542),(1267,98966851551284),(1268,116559037759552),(1269,117658549403712),(1270,127554691555464),(1271,1153060607593250925),(1272,6308978750),(1273,116010759012502),(1274,6308741171),(1275,382843355748802580),(1276,62129319575569),(1277,8560158544446727987336),(1278,51682885484566),(1279,83021986971678),(1280,968374537145335958),(1281,14429905059),(1282,35737819201558),(1283,35738154885152),(1284,32989040254996),(1285,8389492796),(1286,35737819299878),(1287,869298093920936096),(1288,35737819324454),(1289,45633759518740),(1290,13540387581146570522690),(1291,2271904730338006202848682145497134),(1292,51681409032214),(1293,100616455315519),(1294,35737349390367),(1295,262468981064678267941168398340),(1296,2150190453584585897409895756611588),(1297,623994323983129723818510745796),(1298,76171182140357687318487176),(1299,9335106447525834768546),(1300,76473782453557429774450736),(1301,5111761502069798697521240633606277),(1302,32989040255012),(1303,100617461989524),(1304,55531511914578),(1305,9335097462319832735908),(1306,99517748903997),(1307,34088551882790),(1308,454917442998018089),(1309,549703412597448901392638066830),(1310,486444290798026772),(1311,486444291267928132),(1312,8633927509091902857378),(1313,609137228241178122638452768916),(1314,9224412492627606724791),(1315,454892702644117542),(1316,8855301951524280041616),(1317,8389492828),(1318,9335160511064878760114),(1319,50583239802933),(1320,90713266470932),(1321,486444289657053225),(1322,50583239688243),(1323,1026926273861558336),(1324,9445602264932790042685),(1325,563017031214440493),(1326,4612235519708495314993),(1327,130306959974522),(1328,55531042029576),(1329,1026919676791791668),(1330,1026920776303419446),(1331,563017029805252677),(1332,1040435979809603750),(1333,103366375415972),(1334,9076816013242425368754),(1335,8634116660276118233255),(1336,16040583290),(1337,7121289985949594239086),(1338,1031427681043259565),(1339,1044961022799282245),(1340,563009333223923732),(1341,67627213692996),(1342,8633945525140149616802),(1343,563000536661000252),(1344,55531042111558),(1345,103366375415941),(1346,99517749108884),(1347,846776245680496677),(1348,9335097462319832473764),(1349,1067458677488173236),(1351,8560320698775009263749),(1352,47833453846550),(1353,9224480046622218576019),(1354,7674566190327676371077),(1356,8892267485169968095374),(1357,62871669684270893737582734),(1358,62125158744081),(1359,83016819294246),(1360,46733271146546),(1361,68725181423666),(1362,81919790981202),(1363,8412580039323250475072),(1364,563017031214735452),(1366,563017031214342189),(1367,87970997764105),(1368,262471398990104467993576652804),(1369,83018967040070),(1370,8633913993345218396301),(1371,9298023809293577765012),(1372,138551351550127),(1373,55531914371117),(1374,67077793366063),(1375,1044961022799618212),(1376,67076048298015),(1377,1121500773102272671),(1378,8389304373),(1379,47832447229983),(1380,2292182188181463838263381710028846),(1381,68725315903508),(1382,68725315903541),(1383,15772426326),(1384,495452589698629654),(1385,77379886400857008009109649),(1386,633901773896626827518304231602),(1387,1153060604975915181),(1388,68725181661204),(1389,62870636662092569238446216),(1390,67077793439838),(1391,105565935476894),(1392,1121523316177813670),(1393,1135012672032972972),(1394,55531041751060),(1395,563009333827960868),(1396,869298644079460476),(1397,1062975421308764229),(1398,8412580035474758303764),(1399,563017029469773901),(1400,60480052568102),(1401,8892384591956164354210),(1402,1107994922022486151),(1403,99515734925349),(1404,131957435981998),(1405,33551491928950896100589612),(1406,8389304380),(1407,56630419439654),(1408,77380587593332632860598448),(1409,69521019978091384634785926),(1410,495452588557656105),(1411,508963388580618281),(1412,62129320009766),(1413,9445818460806795092077),(1414,68725315657759),(1415,62129320009798),(1416,62129655570480),(1417,131398552305702),(1418,62129319755838),(1419,77380587354613809895219268),(1420,633898146528692006745246269599),(1421,8412525993378942713876),(1423,563017031214735420),(1424,9076870067985174544455),(1425,563012082606833700),(1426,1135024764445753439),(1427,1107986125592780823),(1428,77380329122715877623849120),(1429,12617949347),(1430,9194569796),(1431,138001327235220),(1432,77380587354613805667205188),(1433,633898146528692006746655572128),(1434,68725181661252),(1435,68726255427666),(1436,1040435979809603759),(1437,463918594066268167),(1438,76473192180267822683013265),(1439,103366240837765),(1440,103366240018453),(1441,9445872513900143747260),(1442,119861063303372),(1443,1080990368634101844),(1444,68725315715103),(1445,56630687973398),(1446,81922005573714),(1447,9076843046387410083975),(1448,77380587377131808972079252),(1449,47834460315670),(1450,124807187701924),(1451,62126970511368),(1452,124806717800596),(1453,130303671771268),(1454,8892371100950437871782),(1455,43985028849681),(1456,633898146528692003997742284960),(1457,129204898422869),(1458,1040432131183132807),(1459,1135007721545760853),(1460,62128715882575),(1461,954849988797194324),(1462,8855256897381701705751),(1463,62129319895078),(1464,609137228573228533610041229460),(1466,1108016912255041711),(1467,1107986125795221654),(1468,626473528607483721824894992534),(1469,1040435979809628310),(1470,100616455241791),(1471,100615380787239),(1472,1080943079768596521),(1473,9076816013242291151026),(1474,8389304385),(1475,1035933473250533440),(1476,8191178623676855869590),(1477,8302034732903633772694),(1478,855784546394038422),(1479,56631627399206),(1480,56631627538470),(1481,1139540462862303355),(1482,68725315739679),(1483,9445872497403912102053),(1484,12684599381),(1485,1139547611097506012),(1486,56630687858696),(1487,9298239956233342033961),(1488,8855391997672062066729),(1489,6494006103054195196039),(1490,633896030576466281221019943071),(1491,1121500773102297223),(1492,9335106449725394895010),(1493,68725181661237),(1494,9076870068535266418886),(1495,9445602261084432236694),(1496,869295344537821334),(1497,9297978755151536250903),(1498,9445818439364506919072),(1499,1130533264211607716),(1500,77380587570812985120686244),(1501,1135032458745126981),(1502,1121500773102297238),(1503,35738154696735),(1504,35737685065760),(1505,46734747664437),(1506,35737684934687),(1507,1035926876180766772),(1508,14647138180723541983236),(1509,815249400431542405),(1510,824258248953725061),(1511,68723839262751),(1512,62129655119889),(1513,62129655357488),(1514,454896551270432809),(1515,9445602261084499468448),(1516,990909030103941189),(1517,532369531816794499237045960839),(1518,16040017982),(1519,7047444454062500708488),(1520,103366241173637),(1521,5192923326925279062997258722361504),(1522,90716488089668),(1523,6936790978778857381956),(1524,1080994217999302821),(1525,633901773527669423647929819301),(1526,77380587620358628872519861),(1527,9076766473646993752159),(1528,77380587534779238151790760),(1529,1157561459784024129),(1530,8633945523490613641361),(1531,869298093987987519),(1532,508963389520142377),(1533,1139540462862303411),(1534,508942496047636512),(1535,7584178224),(1536,56631157776469),(1537,9150454357554480742416),(1538,307042076661112988414421516332),(1539,490942942623146004),(1540,34088551628819),(1541,15053034108739421585474),(1542,45633893752854),(1543,1153060607593251003),(1544,62871780364728738858016908),(1545,1026918033095172228),(1546,108313439215748),(1547,130307430326437),(1548,463924642386993193),(1549,3691388975),(1550,247725470047715335),(1551,121501739794452),(1553,7121289989798958989471),(1554,67076518010911),(1555,68726255427661),(1556,138553766846531),(1557,16912310332),(1558,68727060865084),(1559,9298185950420471021628),(1560,8389484636),(1561,68725651284027),(1562,8389361723),(1563,68727060865116),(1564,8187682863),(1565,104465886920863),(1566,6308634671),(1567,876606),(1568,307042983687519092713074475052),(1569,454893802491289620),(1570,307042983687532610109160570929),(1571,277330608654923736974124138512),(1572,2287643990610569142309),(1573,103366375415956),(1574,7181475876),(1575,110620845024821127531683886),(1576,463926292661051433),(1577,30239858483222),(1578,247725470584791078),(1579,9334921796642577686697),(1580,68725651152941),(1581,463926291520200745),(1582,56631425687559),(1583,3800484178484821090336),(1584,59380540940324),(1585,56631426277455),(1586,1139516820879220884),(1587,454917440850272261),(1588,59380540940356),(1589,1139516820879220900),(1590,55531578957860),(1591,77380587498732848476881044),(1592,876638),(1593,6308741179),(1594,6308765755),(1595,454917444675936324),(1597,103908211408928),(1598,1153060609606778989),(1599,68723839295520),(1600,563009333827764284),(1601,108312969494662),(1602,562985691508899871),(1603,77380587620352029118341288),(1604,184668476852469765),(1605,1026940575633997924),(1606,968378385771700374),(1607,12818792542),(1608,90716957876292),(1609,12684599388),(1610,633901773121805020831254225044),(1611,14610325770565971460142),(1613,549711270762787298126807056526),(1614,7181475908),(1615,7382483003),(1616,7382851646),(1617,9076653868811560337447),(1618,2271899778577775274351287710793772),(1619,15053047628335000698926),(1620,68725651497020),(1621,14905446628855839596585),(1622,74357830281905344559374511),(1623,981902380337037398),(1624,68726255476821),(1625,70729207927946364633497759),(1626,55530034888709),(1627,463901000940683272),(1628,14905473675745324285998),(1629,9335183041156771053688),(1630,77378373754336014173986961),(1631,1130528863346401448),(1632,20605184125130359713105365647892168757),(1633,8412562074958963245224),(1634,5192923331761462141452026243301538),(1635,579421832443704358700487573558),(1636,9076798001593969074199),(1637,4501446951832817950743),(1638,815220258809544789),(1639,77379074744117759553290256),(1640,508942496182009897),(1641,1080983771162443888),(1642,609136625549358428175966994566),(1643,55531042127892),(1644,1035914783298019358),(1645,508966138433806377),(1646,72845455265533977341075596),(1647,131957436063918),(1648,463904850171019311),(1649,463906499438460975),(1650,463901001544548359),(1651,56631426162767),(1652,596758131924678750968245198865),(1653,99517748903973),(1655,9076653868811560542377),(1656,88255311515560969450618884),(1657,563017030878896181),(1658,138555311210687),(1659,1886474563802689492889026859032582),(1660,727939573918184966781059522583),(1661,103907406004244),(1662,557139212270719285252192338054),(1663,563012083211083824),(1664,76472859994752709356159124),(1665,9335178533710866424028),(1666,9335178533710396661980),(1667,9445872513900143747292),(1668,42540427909024748703890405990354649232),(1669,633901773306150847883991318687),(1670,76473450475217251263070368),(1671,1035920279111000104),(1672,117661771554950),(1674,130298906689604),(1675,423386199433338911),(1676,8560320682280187363476),(1677,463918594737496105),(1678,8412530547011919970436),(1679,9113515823514512384134),(1680,42041906548524034904347471845721915551),(1681,9335178522162772713645),(1682,18777495608639855208526839753340338220),(1683,4503205020737253030085446568378502),(1684,8892375604550803300525),(1685,140754200363239),(1686,1121496924476006559),(1687,1062977070912282788),(1688,1153058410315260133),(1689,1121526065091354820),(1690,9187519006128649724039),(1691,1139547611433148645),(1692,9445818464107209556049),(1693,74357424264358147099312296),(1694,104465886789671),(1695,140754200355045),(1697,307042983687519092713074475045),(1698,15053092659383337893938),(1699,56630687957000),(1700,55531914567716),(1701,56631627522084),(1702,579414276066963901515499298961),(1703,70729281750959153810415793),(1704,9445872506202488479932),(1705,67102393575606632236368007),(1706,52232909922324),(1707,3394583752918373408805),(1708,35737819299862),(1709,238717171281231877),(1710,32989308690468),(1711,5838921759),(1712,98410317651988),(1713,47834460618805),(1714,103908211351584),(1715,76473450434700800018350225),(1716,68009715161149554038136982),(1717,1031427680908943508),(1718,9194487876),(1719,5839020054),(1720,37783433291900095187034167),(1721,262470492037476332793527459884),(1722,14026326084),(1723,112161931239556),(1724,1044962122512498852),(1725,71335183677961894102401192),(1726,9335137994716412084412),(1727,761195758267564177),(1728,72846488539946319787458735),(1729,292768063391268881),(1730,609139043437913678975786860679),(1731,9335137996365948010660),(1732,70126147164364328817426564),(1733,76473118411324070242320516),(1734,508967236401635369),(1735,1044931881915957383),(1736,35737685082132),(1737,454892702778163205),(1738,68723168157716),(1739,1107989974220185766),(1740,62126769553425),(1742,562985691240636436),(1743,77380144848956864553558185),(1744,9335178524913699397813),(1745,35738154885168),(1746,35737819324438),(1747,62129789337617),(1748,62129789476881),(1749,1135039063399170237),(1750,6308945987),(1751,77380144848956864486310063),(1752,1117020816129425449),(1753,88859848212345678522023942),(1754,1040457421293019305),(1755,563017031214538822),(1756,9445746397716004733009),(1757,30239120154646),(1758,7932955736241568268438),(1759,55531511930965),(1760,1139547611433148648),(1761,1040432131183288470),(1762,117110136520868),(1763,74355948493288903081893908),(1764,4362510367),(1765,1139527816666603701),(1766,1139547611433148647),(1767,15089819494550180372486),(1768,4612194980716322660393),(1769,549711270947254738863902572686),(1770,633901773896631326170330546338),(1771,170161456337575601869779096912309474443270),(1772,99517749108869),(1773,131956831281231),(1774,391858251249369095),(1775,77380587593332631719485585),(1776,463901001544704022),(1777,16711680064),(1778,47833118138390),(1779,56630687997974),(1780,5192923331761425220963724221186220),(1781,125906229543045),(1782,9335097462319832539309),(1783,9076667379610442653865),(1784,1139547611433148585),(1786,7859258839086304477309),(1787,77380587570810235804811452),(1788,959366238378991749),(1789,35738289143839),(1790,68723839320095),(1791,121510263562405),(1792,1153027620231151775),(1793,100617462030469),(1794,4362567711),(1795,99514191749205),(1796,68723839320096),(1797,76473745654669071571763412),(1798,56630687555606),(1799,1153058409979240617),(1800,130298906689572),(1801,8892344050210917433480),(1802,33539064520742),(1803,1139548160517701693),(1804,59928753053766),(1805,1153045212618539184),(1806,60480052543575),(1807,60480052568151),(1808,66498779058364432614293574),(1809,9445872508950931742893),(1810,18777495623497855873748518408166719492),(1811,1044935730206638215),(1812,62129185644621),(1813,47832447107091),(1814,563017029335531597),(1815,10773348927599706152964),(1816,123155906224183),(1817,547233879010451193577465774213),(1818,56630687957060),(1819,2515298598550835422096582739853378),(1820,1008906931979468932),(1821,6494042136800291520647),(1822,869295345141883041),(1823,563017029805154349),(1824,1026943867255709734),(1825,84023517582450822507380754),(1826,18777495625973433720823837405930176548),(1827,7382720599),(1828,68010268423848631332905102),(1829,262472003526792244406432153644),(1830,1022438075987951764),(1831,1139547611097129129),(1832,252559716987521837668862312452),(1833,423386199231815687),(1834,74357719601440899416244374),(1835,9076870067985376010409),(1836,792726454156722215),(1837,626473528607483716876891340950),(1838,2028404386586195586886435954900998),(1839,262460819745340580137078677510),(1840,123159933731020),(1841,262470492037476332790507159556),(1842,122105418783588137889505312),(1843,454892702778335252),(1844,1153060608667254963),(1845,589330189420618157237992784041),(1846,14161494171),(1847,4746561748331088951190638287765637),(1848,8707908163811694452869),(1849,67077793480783),(1850,3984951630218375176245),(1851,5839142991),(1852,247617931981227830882779701269),(1853,105565801316527),(1854,454896551270432813),(1855,8560329705974398263431),(1856,13503521126143398363185),(1857,46733606690866),(1858,2150158272886700103058918511525892),(1860,68727060881470),(1861,68727664902229),(1862,2040043),(1863,441404995788070962),(1864,6912958551),(1865,609138438938087858917432672390),(1867,1108003718115508390),(1868,9076870067985174806567),(1869,1643872141999194156),(1870,1071983720276615337),(1871,117661570228361),(1872,1108014716520554631),(1874,119861197521100),(1876,81922005590101),(1877,463901001410486280),(1878,2150098845719447346883892655210500),(1880,1319612968828518444),(1881,68726725238869),(1882,50583374045237),(1884,463922444504588319),(1885,118210252169382),(1886,463904850171043881),(1887,136903829078220),(1888,17614096576439607659654618920056406020),(1889,135802303979684),(1890,454899299512557576),(1891,1153060608600187093),(1893,35738154827807),(1894,100616454529047),(1895,454917444138770437),(1896,463926292795170823),(1897,7382507579),(1898,62128782958640),(1899,283753167957860360),(1900,17613609726801645310645872814238875652),(1901,68726724976693),(1902,14610330274165867102252),(1903,633901773379451379886420541460),(1904,2150158270771006118243477641109550),(1905,68727060881502),(1906,508942496182009901),(1907,2150158271677774283444292021501996),(1908,129207985799332),(1909,262474118076930293647676858374),(1910,105007723020320),(1911,563017031214809165),(1912,6375989316),(1913,1819512527936544812),(1914,9445602261084499345567)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2691904,get4 s2691904 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2691904 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33a4236844b1275 0x13bc40382cf00e6 0x1cc435086a509a6 0x99603086310c66) (w 0x7a449d86d50c01 0x24c43128a4718a2 0x153c21e89071dd2 0x3a3431a847b0c66)) (q (w 0x87416881e31106 0x11ee341889f04be 0x1aac0f48b7d12dd 0x199c1808e1d0bee) (w 0x8b411c8aae8603 0x7a444182d108f6 0x24ec36a86090a7e 0x1204319845f0602))) (q (q (w 0x14a4051889f0c6a 0x17bc660423991a2 0x39dc2148e1d1722 0x24c427c893b0b7a) (w 0x220c30c89070c26 0x1cc413286a11d8e 0x23b431886270c66 0x2534051889f00c2)) (q (w 0x1ec0f3824484cb 0x1b541098ea10c1e 0xc0423d893b1106 0x34051806104be) (w 0x26b211cc8d10472 0x9944a2823916c6 0x287211cc92511a2 0x67c415880705aa)))) (q (q (q (w 0x241a180c185032a 0x227c182854f1d06 0x8e445c89250146 0x234413289450602) (w 0x8e64928acf124a 0x9962a78acd120d 0xc0619481b91155 0x28c44f82650471)) (q (w 0x8e64928acf124a 0x11ca132c16107d5 0x1ca43ab847b896a 0x1abc01684910ae2) (w 0xc9419485170a66 0x25744fb81090206 0x23b4313859509f2 0xddc4158acf01d6))) (q (q (w 0x102c20683ad07a6 0x684051889f00c2 0x120639a8ec7120e 0xc1431884f91dbd) (w 0x120445c80eb159e 0x227c39a8ec7120e 0xf6c1d544818146 0x684030826904be)) (q (w 0x2b3c0518481129a 0x39dc6ee8e6280c3 0x241c27c856f01ca 0xc1447686270a9e) (w 0x1bec19184950052 0xc1437086fd1412 0x28c44f8481129a 0x25341ca80611172))))) (q (q (q (q (w 0x2b3c051889f0902 0x17da030c9250472 0x1a92051c35103d2 0xcc09f423989de) (w 0x9a61678bc084bf 0x2b741d5c6ab0be5 0x4343a643db8cce 0xfa410f8a368903)) (q (w 0x14fe0fc8b3a890b 0x157614d82a30be5 0xc8a313c3031945 0xfa451b8631843e) (w 0x390c00587668c67 0x1e961dc8ebc8c6b 0x1472403c30314a1 0x10a45f3482b8856))) (q (q (w 0x220e214899e907f 0x1d3244fc1930805 0x58c1f448ab81da 0x15c43cd48b987de) (w 0xfc41c58ef291a3 0x1fec31f8e4a91db 0xef438f86910d1e 0xfa2483cbff0766)) (q (w 0x14da492c3ef02be 0xb4449249318966 0x41408687569277 0x1741578218928b) (w 0x10bc63b8514929b 0x95c3c586b6933f 0x12d44d149ad8c5e 0x2a362c8853314a3)))) (q (q (q (w 0x2942476c8ed07dd 0x3a0464f4a518966 0x1e3454bcef30b22 0x26b631689ac9557) (w 0x2a5a557c56f1951 0x11ca54bccab05a2 0x1bea567c7571962 0x10bc28a4b1d8c92)) (q (w 0x2dce37386b696c7 0xd625bec363061d 0x235c41886d507a6 0x7fa610c941117e) (w 0x31de115822f052a 0x2fc263cc0530455 0xc3a64cc3a10e6a 0x1bea651c1cd04a2))) (q (q (w 0x93c0ff4cc18dca 0x31dc71781cd045a 0x103439a8822849f 0x20c2674c3a11846) (w 0x1e3a676c8bf1762 0x1c8a689c8cf0b22 0x350611586e90bde 0x93a6cdc3b90e45)) (q (w 0x1d2c3a9877f0ef6 0x3a1e21184729be7 0x16341dc89710c56 0x13e429b84b31ade) (w 0x8ac717822c9adf 0x22cc63289369d1b 0x31d465588ec9d2b 0x3a8e0df88489d43)))))) (q (q (q (q (q (w 0x2722753c5ef0e4d 0x104c4d18c71096a 0x2a5e1628a969d5f 0x11ca75bc753061d) (w 0x16342c886e115de 0x1c9c2ad847a9d8f 0x11ee3a98ef30e4a 0x268c4ac82a31d5d)) (q (w 0x3abe2b783930ab7 0x1faa58ec38d1639 0x3b7e1098ec981de 0x93a774c4f919ad) (w 0x1df43c38757020a 0x118c225857108e6 0x3bde0288491088a 0x1ee43b98787049d))) (q (q (w 0x1477b4ef9882e 0x10ac27c853312ba 0x3bee0e682269def 0x398a77ec37d1981) (w 0x146277fc42b088a 0x3ba427c85171dee 0xe8439a840c9def 0x3c0e1688bfe9e03)) (q (w 0xcc420386ed13bd 0x3bde6388ef69e0b 0x272223dc75708f5 0x1e32783c45103da) (w 0x2dfc4ee40098012 0x1845bc4f0987b6 0x3c2e109860496f3 0x1ae436f8c8f06a9)))) (q (q (q (w 0xf440d8826a991f 0x1841aa8357079a 0x31bc31c8c909e1b 0x3a45584c6f8e32) (w 0x324600284451563 0x14cc0288ef7018a 0x3c3e638895d09f2 0x8ba644c0231911)) (q (w 0x2ac2788c0230052 0x141dc8727096a 0x13e42998051018a 0x3a9a789cc7112ba) (w 0x1e040878c77077e 0xb14655878d0eaa 0xa4788822b057a 0x1d5602880c50046))) (q (q (w 0x3a9e317862d0d6d 0x3c560ca819f0fd9 0x2e1a787c31d1e1d 0x21044538b710daa) (w 0x6247504f1780c2 0x26b44da8f171d43 0x2c3a980ff063a 0x3c5e002853300a2)) (q (w 0x13e429984630a29 0x1adc3738efe9e33 0x7c41a087b90846 0x14545188e2f0456) (w 0x1443a9877b0eae 0x233c4ae84f90a66 0x31477f4e2f9e32 0x1440028f0f0a2a))))) (q (q (q (q (w 0x3bdc4ae84f90a66 0x27c421188cf063a 0x3c64717822d0686 0x145401580051e2e) (w 0x37c4ae80c51e1e 0x38be27c831d1dee 0x31d41dc8cab1249 0x37c78b8e2f18e2)) (q (w 0x145401580c50ea6 0x14cc02880051e1e 0xc7477b895d09f2 0x3c5e151878c9c5f) (w 0x268c4ac8c35072e 0x2cac5a84f1995fa 0xe8445881a10e6a 0x6847804f1b98ca))) (q (q (w 0x248278fc5551e3b 0x7c4304813f0342 0x89c15582a700d2 0x9f45fa82ff045e) (w 0xc4c78f82bb15e6 0xccc0db86bf0d92 0xe8478d8b2b0672 0x37c294850f0db2)) (q (w 0x257407f831d1dee 0x38bc27c85330886 0x112c63b4f1f80c2 0x2eea791c21f1e43) (w 0x3a342e285cd1496 0x4fc0348f230456 0x14428a80ff0342 0x3c8e4ae84f90a66)))) (q (q (q (w 0x256461a8c591e2d 0x30d6791892b1346 0xddc57e8a2f1765 0x1a411781b70672) (w 0x316607f81a1027e 0x316478bcf191255 0x26b44da816d186a 0x1d2c3bf800b063a)) (q (w 0x1443a687530ef6 0x144ae84f90a66 0x3bfc1a189f08017 0x1dec21484231d1a) (w 0x13e429980510ea6 0x292c4a549ad92ba 0x1a44d64c358c52 0x3fc0d08c59827e))) (q (q (w 0x30d427c851512ba 0x3c7c0058c351e2e 0xac028874d1c5e 0x257406285150a66) (w 0x3bdc06f800509f2 0xca2005cf0f063a 0x27d2717c1b9070a 0xc9c194822f07c6)) (q (w 0x1e321f1c027005a 0xc841c28227053e 0x32ac1df83e90e4e 0x3943a68753136a) (w 0x11ea787c00501da 0x1464717849107c6 0x26d43a98ea087c7 0x31402880050eaa))))))) (q (q (q (q (q (q (w 0xac62c447b98ea 0x3c4c40a8515032a 0x37c062847b1a2e 0x3bdc44e8897111a) (w 0x14cc07f800b000a 0xca223dc95d09f2 0x30923aac1b904e2 0x30f43c64c258dd2)) (q (w 0x1b9c2394c3d8eaa 0x31663938725096a 0x1e340dc8463045d 0x309461e8c590792) (w 0x3a86139822e987b 0x145c28c84911879 0x14cc02887570e9a 0x144da895d09f2))) (q (q (w 0x257427c853300a2 0x32ca789cc71187b 0x178c32e87f107b2 0x232c22588cd0b82) (w 0x108442088a71032 0x6dc0df8e8300c2 0x3c4c1848103064e 0x14644ae853301fe)) (q (w 0xf044f84cb389f2 0x6fc0dc89691dfe 0x1441828105137a 0x1464248895d0a66) (w 0x32cc4f8c4f90a2e 0x31da659cc71000a 0x1e34469878115ba 0xddc13882951afa)))) (q (q (q (w 0x232446586af060e 0xc9c194822f0456 0x10cc01383e3137a 0x15b46598003037a) (w 0x14400285170a32 0x31c44ae84f90a66 0x39e45b94cb381d6 0x13e421484231dfe)) (q (w 0x32cc23d4f1381ca 0xac2148df29967 0x3c5c55885149e2f 0x4fc03484450896) (w 0x14cc02880ff000a 0x31406f889d09f2 0x118c4d64f1992ba 0x1401584f90a66))) (q (q (w 0x3c644ae80c5113a 0x32cc77b83e113ce 0x14464849ad8016 0x31444e84f90a66) (w 0x3bdc4d6851512ba 0x19324d6c00b09f2 0x6fc421832904f6 0x27c60de89f08c9b)) (q (w 0x215c5994c91937a 0x3c6603088b31266 0x22ec35c86c51e19 0x3c646be865d0e2a) (w 0x3c6639a87190342 0x1e3278fc3d3080d 0x2af439287b706be 0x112c38a86df0d6e))))) (q (q (q (q (w 0x6fc0dc83771e32 0x30f41848327064a 0x1cd4299895d01fe 0x31c427c85170ada) (w 0x1dfc56e81fe957b 0x9c414a87891e32 0x8ac357830706ee 0x9c1938329045e)) (q (w 0x31c455e81bd0866 0x2574299805101fe 0x13e428b856d0a32 0x26f475389f083ff) (w 0x1427c81ff060a 0x215c686893283ff 0x1c9a4f8c0611166 0x118c7904abd8cde))) (q (q (w 0x216621488589e33 0x25a2639c3c118e5 0x7fa4b4c3050372 0x7fe4d68cb301d6) (w 0x10cc19383091879 0x3c8e27c8519037e 0x17043f8865d0bc5 0x208c1e9844b1242)) (q (w 0x6dc0de8c3d0206 0x1084299895d01fe 0x247c45884f90a32 0x3c8e03089231e46) (w 0x118c1158b7f13e9 0x3fc4588f23064e 0x13e428c895d0a66 0x3c8e49180051922)))) (q (q (q (w 0x3c8a4b4c1bf12d1 0x32cc4d681ff01d6 0xa45678df283ff 0x1a40f4822b0896) (w 0x2274445813f06a2 0x1ee24d6c1a101be 0x17a46448757159e 0x26b41a1833f0d6e)) (q (w 0x268c71683ad096a 0x31423d86e112b2 0x3bdc44e8897114a 0x14407f800b000a) (w 0x7fc4ae84f90a66 0xcfe74188d68017 0x11ee2b783810ab5 0x30f41848325067e))) (q (q (w 0x124429981bd0372 0x31c427c85170a32 0xf8c75788d6867f 0xc9c1948309060e) (w 0x1440028c71067e 0x1464248895d0a66 0x8b219fc4f90a2e 0xd4415d81e908c6)) (q (w 0x20c44c783d30806 0xddc23d83e1117e 0x3fc1848103064a 0x1464248853312ba) (w 0xcfe19f84f90a2e 0xf8e31589a31295 0x1e0463b85711e0d 0xc1c14a87550f1a)))))) (q (q (q (q (q (w 0x9c193822b045e 0x25742998051037a 0x13e428b85190922 0xc9c0dc833e88f7) (w 0x1423d8c3d0612 0x15bc2b0433f87c6 0x38b40b984b50f6a 0x11ee37089591346)) (q (w 0xf8c6128f0f11ae 0x3b407289b50e9a 0x1ed24d6c00500a2 0x11bc35b848d0dce) (w 0x11147898e790a2a 0x24ac0d0813f00d2 0x3943a680df09f2 0x156a567c00501da))) (q (q (w 0x1b845578c251c5a 0x6e418f8321159e 0x26d41f180ff037e 0x1402880ed01ca) (w 0x2574299833f135a 0x1a4790431f89f2 0x11ec49581a1027e 0x26d43bf89ad063e)) (q (w 0x3b4072874d0e96 0x3fc002833f01be 0x257427c853300a2 0x244033431f87c6) (w 0xc7c0758c90867f 0x140ff800b07c6 0x1ba41af87248017 0xc7e3d887ba83ff)))) (q (q (q (w 0x1ada1f1c4450896 0xafc3c6447b8f76 0x1254327455b8592 0x15d42b787b4935b) (w 0x30f61c08d5c959f 0xec61d883bb0f19 0xeee22584631e2d 0x324607681bd1379)) (q (w 0x232a659ce870a29 0xc1c65549f193e2 0xddc3358bb89abb 0x19446be87311be7) (w 0x19446f989c49cf3 0x108c2268efe9be7 0x31e60258c789d5f 0x14dc02780470455))) (q (q (w 0x35741f44c7998f2 0x1ec477983871d06 0x250c73c894a9abb 0x12446ae8923125e) (w 0x1464717856d0842 0x1427c80eb0a2e 0x39e600585910b1a 0x2d8e2398c6d16c5)) (q (w 0x31e407680e50eae 0x39e40df8ea3189a 0x1427c858d0b22 0x6844654e798016) (w 0x3bde6f989f1123e 0x3bfe39887331191 0x1cd46854ef79dee 0x234c45d882d1332))))) (q (q (q (q (w 0x18477b8865124e 0x138c05081809a17 0x16e41e9811b09de 0x24ac4c788310e7a) (w 0x342c46b88bf12a2 0x145c28c856d0842 0x162c27c859501d6 0x19343a687d68143)) (q (w 0xc9c63684330612 0x19360df85170a32 0x373c2c6859116c5 0x6fc6268c790c9a) (w 0x1427c8e790142 0x12446ae40a18016 0x145c28c8d551c5e 0x3ac1688ed51e06))) (q (q (w 0x284005800509f2 0x1f5e0dc8c048c9b 0x3abc5b1c06d08d9 0x1edc35b83090eae) (w 0x10ac71b871b0cce 0x654636c5b909a6 0x233c40c84730f6a 0x162c00284f91192)) (q (w 0x342e2c8858d0b2a 0x162c27c8c6d1045 0x16442c687b508e6 0x2ea26aec5951332) (w 0x101c5d783510362 0x26646ae83d30236 0x357600280610b2a 0x248c34689991b71)))) (q (q (q (w 0x31b26dcc6290c56 0x1ed46ae88b11332 0x13e46858db908e6 0x16342ca858b000a) (w 0x385c1924c6d8b22 0x9ac35786df0cba 0xeb41eb83d90e46 0x1f5c1174d0b80c2)) (q (w 0xdfc0b547d78d1e 0x1d5415f80851c96 0x342c0be81410fae 0x10ac23384df031e) (w 0x16342c580051c6e 0x1464248856d0b22 0x233c42084f90a2e 0x46c46481951196))) (q (q (w 0xca20a0c5951032 0x1ada3aac1b90722 0x199c72587b7060e 0x1dbc0a0866f0e36) (w 0x233c68987b50ebe 0x14642488755114e 0x16342c884f90a2e 0x19745fd4141800a)) (q (w 0x2ea436a87f106aa 0x60402e82af0432 0x26641e9811b06a2 0x22c448f88531046) (w 0x124463681410e6a 0x13e428b85190ada 0x2c2ca864d0b16 0x50607580610142)))))))) (q (q (q (q (q (q (q (w 0xddc2f182830805 0x1dbe28c83250842 0x1a403e8b9f0459 0x77c3b780df027e) (w 0xd5418183190fa2 0x8642e086d50fe2 0x6040f4805d055e 0x2d9c4c783d306a2)) (q (w 0x235c49b88bf164a 0x14a432685950282 0x1a0c005858b09f2 0x1d5a050c0610142) (w 0x10cc60581418612 0x145c28c8843064e 0x26d429b464d837e 0x10cc18484b30b26))) (q (q (w 0x13e428c83270c9a 0x31e407581bf000a 0x2c27c80a1037e 0x25a408280ce8143) (w 0x3a9c648837f02ba 0x145c18283251bba 0x14da0aec9bd09f2 0x1c7c2fb464d820a)) (q (w 0x35123b7c1f11d7a 0xd241a381f10e3a 0x284075815c8faf 0x14da050cacd000a) (w 0x1b4235415d821e 0x118c1274b9f889a 0x32c636c5371696 0x350463b4d0b8eae)))) (q (q (q (w 0x57400287b10f0a 0x143cd87630b2a 0xb4013830f16fa 0x1dec3c28d0b0006) (w 0x355400287b108e6 0x13e428b85190922 0x9c3c18c7682bb 0x43c4da8767005a)) (q (w 0x164c29b85f10196 0x140ae84b30972 0x57627c85190d66 0x2d8a187c77b1945) (w 0xc3c3d884b3095e 0x574003800118f2 0x145c28c8d550922 0x225a0aec00509f2))) (q (q (w 0x24ac45888c918d6 0x2840ae800a861f 0x2de408d882882bb 0x1cc41d287110b2a) (w 0x1d9e42f8d7d0ca2 0x233c39a85951b71 0x248c3b389431e06 0x162c27c85170ada)) (q (w 0x2274497894b116e 0x5760ae80a10016 0x33e0a18103019d 0x39ec37681af1481) (w 0x261438c87111772 0xfc20a1c0611132 0x29061678783831a 0x2fc46b38377100a))))) (q (q (q (q (w 0x24cc48f8825032a 0x2de478c8ab296c7 0x341c5dc81af036e 0x2ace21086511c46) (w 0x334c0c086eb1a41 0x2194275809109ca 0x5a41f84b7d80c2 0x20240c680730162)) (q (w 0x16e42698b7d1702 0x37ac0ca811b0fa6 0x15b41888ab3105a 0x13a42718cc682d3) (w 0x2ee437585b903c2 0x205c3288d07032a 0x10842b681691176 0x2acc493416980c2))) (q (q (w 0x50c5b181691162 0x50e1f084210ada 0x5a644b87311141 0x60472485691a41) (w 0x23b25b1c0610122 0x2e0440488ed831a 0x46c6f587d316c6 0x24cc4168311032a)) (q (w 0x202639888651176 0x50a476c2cf11d9 0x1e1423987570186 0x50e00284910f62) (w 0x32ac2f78ef3193d 0x8bc1158537058a 0xb4013810f18ee 0x1552001c7850006)))) (q (q (q (w 0x1b640a181691012 0x2842c585290a1e 0xc3ab80c30ada 0x16543d8879b0ec6) (w 0x2c2c8847309f2 0x11ea0a1c491000a 0x8ba23dc71b0cce 0x1a3c2338c0504f2)) (q (w 0x1ec4168847b1b1a 0xf6455a48099d4e 0x2e40c080bf07ae 0x1f4400b80770122) (w 0xc445b384ef1bd6 0x20344a888311e2a 0x229449b88bf1256 0x1d5c06188090286))) (q (q (w 0x11cc3b188ed0006 0x16542c887b10f36 0x3a9c050858b000a 0x12440058d5502ba) (w 0x18427c85170a32 0x50e023846c8007 0x202625984af0a6e 0x1b4746804f0a6d)) (q (w 0x20243d8877b089a 0x1ae41aa49338002 0x340c1e9811b1cd2 0x205444688a102d2) (w 0x2ad644b888b130a 0x2ace4658ab311a5 0x26642038d4f0819 0x2ace0308ab30742)))))) (q (q (q (q (q (w 0x22ec45383a11af9 0x234a5bec8b31162 0x2acc77f89270e6a 0x5aa559cab516fa) (w 0xf2c128835f010a 0x7b406486ab0e46 0x3a3429b85f1031e 0x119c23084df049e)) (q (w 0x1d5c559847b1c6e 0x1ec43d187850ef6 0x16543c7875f0ee2 0x124449984730f36) (w 0x145c2b680051d4e 0x10ac27c85191aaa 0x347a042c4f90a32 0x33b41ac80c980ba))) (q (q (w 0x263c1e9811b0302 0x229445f883111ae 0xc2c58595010a 0x355428b84911266) (w 0x2840ae8ea70a32 0x164427c80050016 0x1d9c4a140038016 0xfc20aec923010b)) (q (w 0x31b20c7c16702c2 0x93e062877b0f0a 0x13e44da83bb0a6d 0x93c1ddc02b000a) (w 0xac21189330f62 0x1fd2127c00509f2 0x16e46b384d316be 0x5a412785150ada)))) (q (q (q (w 0x22742c584f91142 0x1d7e44b8815032a 0xb44127818f0a29 0x13e444e875f031f) (w 0x1d7e2c8858d0b2a 0x3adc51781b718f1 0x1412b8ea7018e 0x1b042ee425781be)) (q (w 0xac12b824e8ecf 0x16542c6859109f2 0x1dc445b824e8ee3 0x1dc62c8858d0b2a) (w 0x2ace45887311175 0x31e4558c0e31561 0x13e455ac335036e 0x141888b7d81be))) (q (q (w 0x31b627c85151703 0x341c711811b16f1 0x247c42989271046 0x31b4042892e9947) (w 0x13e428a856d1946 0x31b65cf8ab0810b 0x14540028085116e 0xc4455a408589f2)) (q (w 0x2e040ae892e956b 0x14542b680851566 0x16442ca84f90ee2 0x3c0c0c740858ebe) (w 0x16342ca84f9010a 0x227412740858b22 0x3c6c467824e82bb 0x265a0aec0df02ba))))) (q (q (q (q (w 0x60420580b5098a 0x1cd409f85b906a2 0x22344f383d30236 0x2d644b888b102a) (w 0x3c6c45388cf1569 0x57428a856d016a 0x162c00284f9010a 0x16442c6859501be)) (q (w 0x93c5ce8940810b 0x6bc0348a430daa 0x46c0ca8a2f027e 0x229445f892b1062) (w 0x16342c880851296 0x2c03080df0b2a 0x3a3a001c0030142 0xc3429b834707c6))) (q (q (w 0x16442398757020a 0x2274042c9330856 0x14642488d55000a 0x177205ac4f90a2e) (w 0x1704328815d8c16 0x1d7e0828c08831f 0xb40138a97045d 0x1ec423987e30eae)) (q (w 0x1d7c61f85911266 0x1d7a3b8c3b91a36 0x16a44cbc30d1d1e 0x8aa2d4c4f90f76) (w 0x38ac3ab802d004e 0x2a5c0f885a8952f 0x13e449987b108e6 0x3c722d4c591000a)))) (q (q (q (w 0x1cd41d08da11e0a 0x20a44678303032a 0x1dc42d48ea71246 0x12442b68d55016a) (w 0x165427c85170a32 0x21205ac061000a 0x355424880b51296 0x1427c85170a32)) (q (w 0x2d6011846e810b 0x7bc29b804b1d19 0x12e3ba874b021a 0x35bc1a581ef0ead) (w 0x2aaa2d4c3b90ebe 0xaf41628e811942 0x24ec3a68753124a 0x12c3ee85a9021a))) (q (q (w 0x164400284f90056 0x12e68d83b90ebe 0x1454132c16704c9 0x21427c83b90096) (w 0x12e00580a10006 0x22840aec5c102b9 0x1dc644c889b130a 0x2642135c06104d5)) (q (w 0x184515493b80c2 0x1fc603087f09323 0x198a515c0611485 0x184511466380c2) (w 0x290e0308a7c9447 0x2d8253ec0611631 0x1844ef4aab80c2 0x2ace0308b3293bf))))))) (q (q (q (q (q (q (w 0x2ea255ac0611749 0x1845134b1980c2 0x2cce0308b70944f 0x2f8a009c0610025) (w 0x1844ed4b6180c2 0x2dc60308bf493b7 0x7200cc0610031 0x184662401d80c2)) (q (w 0x2b4e0308ad29703 0x3432579c06115e5 0x1846a64b9d80c2 0x2cf60308b3c974b) (w 0x34825d4c0611a9d 0x1846ea4be380c2 0x23a603088e897eb 0x39aa3e1c0610f85))) (q (q (w 0x1847374c0980c2 0x29be0308a6e987f 0x3402030c0611cb5 0x248c41488cf032a) (w 0x108c3d84ca190be 0x328475789970f76 0x37c00284f90ee2 0x328e2c8858d0842)) (q (w 0x163444e80e31d5d 0x1ec4322868e998b 0x1eec3db878d0ab6 0x265c0f5871f0782) (w 0x32847578e2b0ebe 0x1427c8ca3198a 0x16542c8858d01be 0xc2c35b4ca3810a)))) (q (q (q (w 0x31b60028c6c998b 0x328427c85150b22 0x21406f85950096 0x2c05086f30006) (w 0x22746364cc7843a 0x21427c8515198e 0x164437980a10006 0x156a663c21d0016)) (q (w 0x1a34349847b0616 0x342e6508e8699a7 0xac062875701be 0x124c6694d0d800a) (w 0x22743b884730916 0x1d5c3a687531a1a 0x328c29b80c5021a 0x13e466384210056))) (q (q (w 0xc2ca8085000a 0x1634379804b0142 0x1dc610e800b0b22 0x37c02585951a15) (w 0x2cec54b85910b1a 0x2143b881f1000a 0x1bcc001800b0142 0x22747434ca3843a)) (q (w 0x2840028a971946 0x2cec00585910b1a 0x1bcc001877103e2 0x328444e4a97843a) (w 0x2cec54b85151562 0x37c2c8877103e2 0x13e404285950096 0xc00280a10016))))) (q (q (q (q (w 0x7323b8c21d0de6 0xd843c541cd84f2 0x1dcc3bc84170d6e 0x157c3718aaf039a) (w 0x144c0018c31049e 0x202463c80070056 0x13e410e800b0142 0x1adc2318ef8839b)) (q (w 0xeec06280c70a6e 0xac10e80a109f2 0x284005824f0abe 0x26d2063c1cd043a) (w 0x22da1ddc005018a 0x24c212bc89d04ae 0x2c0e680c70776 0x874050802b04ae))) (q (q (w 0x874005859509f2 0x87427c8003166a 0x4342268536818f 0x4fa12bc4f9039b) (w 0x1d5c76344179332 0x1400582570abf 0xac06380e3043a 0x95e2898771186a)) (q (w 0x1ed43ab87b7132d 0x16342c8893308e6 0x28427c82571296 0x1dc410e800b000a) (w 0x31e211802b018e 0x3a9c38083031469 0x95e314862f113a 0x31c27c8c6d0a29)))) (q (q (q (w 0x1c0610e800b0b22 0x252a372c6e51989 0x31c28a87010af2 0x93a063c77109f2) (w 0x14542ca858d0b22 0x28400584f90af2 0x1cf4555424f843a 0x1de607f8b4a8e03)) (q (w 0x32242af478b827e 0x93c0f88e2b1676 0x31c10e80050016 0x93c2bc8256849f) (w 0x37c10e80a109f2 0x3a34034878a849f 0x322459d87470ee6 0x16544c781f11c56))) (q (q (w 0x37c063824f0006 0x14050800b09f2 0x8aa063c771043a 0x31c56542579a7a) (w 0x1dc615d84028abf 0xd441aa80c90301 0x326188811b07a6 0xa404c12906a1)) (q (w 0x2c063855f010a 0x2722001c21d0142 0x2166198e3f15de 0x1a4a063cc4b1161) (w 0xed43c8455f85a2 0x12c1278aca9263 0x1c0a001c21d0006 0x171a025cae715ee)))))) (q (q (q (q (q (w 0x13e459b424f8dea 0x225a37ac0030b8f 0x2d82381c92b1e36 0x263e1d089339656) (w 0xd2c0dd83c51c95 0x37740f78c790616 0x36fc0014997821a 0x33a401e8c12946b)) (q (w 0x3c6c64c88b1061e 0x6042f3894c952f 0x46c1e98c2119da 0x266454b88bf1062) (w 0xd440d88b18929b 0x46c1e98baf080e 0x229444588150e6a 0x25364cc894d112e))) (q (q (w 0x65428c80df04bd 0x232440c83110236 0x10a44a6888d114e 0x162c05084f90b2a) (w 0xc2e2821d0016 0x253651a856d0dea 0x2ac254bcab10a31 0x10a40014997932e)) (q (w 0x28d4002899695cf 0x146410e800b0b22 0xc4a684f915ce 0x200a4a6ca350aee) (w 0xcc476813f0322 0x22c441183110236 0x4543e84997843a 0x2bde0028b7c95cf)))) (q (q (q (w 0x13e45dd8b9f152d 0x1bd400185c5000a 0x8740058591146a 0xb4448388b88deb) (w 0x1c5c32c8744920f 0x15a4513826b0e2a 0x6040bd83d907ae 0x200c3f581910122)) (q (w 0x265c47680ef01ea 0x208c08d85770f62 0xf8436c88b110a6 0x241c00549978ada) (w 0x241e10e8003000a 0x2cee3fb8d671175 0x2cec1888af719ad 0x1ec44768f15120e))) (q (q (w 0x1427c89970aee 0x15b400185c50b16 0x16442ca8a350aae 0x1bd44a6821d0016) (w 0x23b46b387f4932f 0x15dc48387b11142 0x265c44b8815032a 0x155c2ca85910dea)) (q (w 0x140508a350ada 0x8744a6800b0b16 0x10bc76085a88143 0x163400180050866) (w 0xee43af800b0b22 0x2e050821d129a 0x2c28a82650a31 0x13e44a680a10772))))) (q (q (q (q (w 0x2c2148c9c8017 0x18ec02540038006 0x12e1828ddc8017 0x1cf417a8bb51569) (w 0x75c30c8d188143 0x10ce1008a42885f 0x18640e986550bbd 0x1ae035846c8b53)) (q (w 0x1bd60d981af0669 0x18640e986550bc9 0x75c4608a4291db 0x2d641bb88749183) (w 0x23a243ac1d70672 0x23a420549078736 0x203c3768de8929b 0xb6c56b88e913b6))) (q (q (w 0xb6e1d08f010542 0x103420383cd11d1 0x2c644748bd6932f 0x60251ac9970736) (w 0x27608c809d1ba6 0x22ca57bcc5d1b65 0x299243ac8bf10ea 0xc43788750b8a)) (q (w 0x1454210897901be 0x183c6bc487589f2 0x397413783e89677 0x17b40fe4b7d8646) (w 0xde41c287908bdb 0x186432885e497af 0x30c630c85dc9843 0x295c61ac1d71675)))) (q (q (q (w 0x36d45e34c6d8842 0x11345584c998886 0x327627c851908d2 0x9aa4e8c11f13a1) (w 0x1f42650c2df05d6 0x222441888d713a6 0x33160cd88169947 0x29aa2f6c5ed0d6d)) (q (w 0xf5c1354cc783ae 0x16f46d94cd387b2 0x241e4838ef49a17 0xeea686c3d9144d) (w 0x143c2aa4d1381da 0x347e36c8d198a52 0x3486101809b00cd 0x350644b840f123d))) (q (q (w 0x25e406f840f154d 0x3fc4ae4aa789f2 0x14cc6368b869a8b 0x353627c8515170f) (w 0x1fc4028607003d 0x2992402c07b0102 0x10be21088bb085e 0x20926a7c60f0bc1)) (q (w 0x353c4a04d5d9462 0x2eec0eb844b16b2 0x3abc54b4d4f8842 0x2a5e2b884f9088a) (w 0x35be4908db5123d 0x25026bcc3851cf9 0x370a6d0cbbb1b6a 0x19740464db98632))))))))) (q (q (q (q (q (q (q (q (w 0xec2021c0430cb6 0x62c1f883eb0596 0x22fa046c2c117ae 0xf3413542c19b42) (w 0x265c5d78b188763 0x374e1888dc29b43 0x37561da82c307dd 0x37a66e186c911e5)) (q (w 0x1d7c70bc29b03f9 0x3a43ab4e499c56 0x21bc0e68b4b1c92 0x162c2ca88130192) (w 0x3b1c3c384f90342 0x11aa72dc00310e6 0x4fc3ab80690856 0x396c07f8531018a))) (q (q (w 0x73406f88731d8e 0x165440980c910de 0x13e400181a10b16 0x21bc5588d709cb7) (w 0x144225887f16f6 0x257429983ad01fe 0x22243708e5b0e4a 0x37c43d81a11a02)) (q (w 0x13e473b883510e6 0x2d2c7244d718006 0x21bc0e68757020a 0x1ec423980c90f0a) (w 0x16542c688131332 0x2a5a72dc8730b16 0xf4c4fa8813019e 0x145c4398b7b075a)))) (q (q (q (w 0x3976225887f09f2 0x39744378105152d 0x257429980ff00a2 0x145c248842b1cb6) (w 0x21b473b8d710a32 0xc27c887310e2 0x38460db8e109ae3 0x22c272dc20914d1)) (q (w 0x1cd416d4cc5998a 0x22c4632892a85b7 0x3c340928ca29cbb 0x340441888bf0622) (w 0x26dc0d781cf03aa 0x2f2c6514e6b8672 0x8041888ced024a 0xe845748831117e))) (q (q (w 0x26ca5e5ce5d1cd6 0x7543f588e901a6 0xf4c1888ce90742 0x22c4495830f13a6) (w 0x22fa187c8531046 0x21aa4d9c83d05b6 0x1f3a4e9c1af18d6 0xf641a88129024a)) (q (w 0x2f346258a270402 0x81c4044ce99082 0x344069817c99db 0x73c6698ced0f9e) (w 0xc444208a6b17c2 0x241e48389969cd7 0xd2438e83c50bd9 0x17a43dd45ed868e))))) (q (q (q (q (w 0x33041b1824f0d6e 0x93e370872103fe 0xf2c1b1c1031d5d 0x10443d887a30546) (w 0x13e42998721096a 0x17a40828eae8bd3 0x104425a87b1049e 0x15bc28c85330e42)) (q (w 0x25644bc895d0aea 0x273a127c4f90dc2 0x27922f4c3a1165e 0x241a3d1ca2719a6) (w 0x7a3ddc7350336 0x4643e487d30b4a 0xbcc11e84170226 0x35ac05087c30576))) (q (q (w 0x266419c81d5039e 0x7c2bc8d5c803f 0x14a42878d6b0aaa 0x16545cc86d909f2) (w 0x9840958338803f 0x2f9a00fc01f035e 0xbcc40684df193a 0x24dc05087c312a2)) (q (w 0x155416d8b251776 0xce46b581af039e 0x1436c85290a1e 0x7c2ca89990b22) (w 0x2ac43ab8cb28257 0x3a407181cd0b4b 0x13e406f801f1796 0x16442c680050006)))) (q (q (q (w 0x1ada00fc5951332 0x7c565490787c6 0x353c3268756993b 0x11cc28c81cd0856) (w 0x2f2c1d089790aee 0x1400184f90256 0x16544cc85910b1a 0x328a095cc9d003e)) (q (w 0xc3c4d989d305b6 0x11ec2308e36861f 0x1d5c082830d0a6e 0x11cc28c842b0852) (w 0x25444bc85770f62 0x2c943e880a1008a 0x1427c852905b6 0x16544cc85910b1a))) (q (q (w 0x3d40778c9d003e 0x2caa00fcd1f0256 0xc3c00f826115d2 0x327409580ef01ea) (w 0x16540018d711332 0x35ac59b88ca803f 0x1ec08c813e8257 0x13e45cc812a84c3)) (q (w 0x38c2d2412b9d52 0x1fc3c5430f81d2 0x31b430388cd0f9e 0x734187851915da) (w 0x1186453800509f2 0x16442c6826119d2 0x23242ca8819032a 0x27422d2c12b11ae)))))) (q (q (q (q (q (w 0x1f3c4208e6b1a1a 0x2d2a3c5c0ef01ea 0x31b43ab88cd020a 0x15dc23985190856) (w 0x16442c684f912f2 0x1f3c022878b114e 0x169406f80ef01ea 0x20640ca812b11ae)) (q (w 0x146b8801f1192 0x8da00fc5950b16 0x100c09f82010412 0x4ae1e9811b1876) (w 0xc3435b8b3707c5 0x14dc3fe80210eae 0x98400280ff0226 0x13e4095888b039a))) (q (q (w 0x10ac0748518846f 0x1fc3fe80c30e9a 0x222c0e68237027e 0x98400284f90256) (w 0x3b1c57787b51732 0x16442c680050dc2 0x35c42ca8815111a 0x24ea095c01f13ce)) (q (w 0x8de700840d05ce 0xe6c1f1c8e91569 0x169639a82370746 0x16944528ea90255) (w 0x225c4f3888d102a 0x35c42ca801f1072 0x3fc4db8358803f 0x2d4c1d6887506ee)))) (q (q (q (w 0x25642bc8afd161a 0x260472e412b8de6 0x4ae0d089990256 0x27441d8c3d10761) (w 0x345c458478b98ae 0x214c3f5892b0f16 0x3bc07a824f1332 0x35c40d0812b01be)) (q (w 0x8f4201412b803e 0x2d5c65c423d8672 0x2e6411e478b8f62 0x25741d680ff027e) (w 0x35c400f812b12b2 0x6b45738f0c9083 0x397478d89b30622 0xce40ea81cf136e))) (q (q (w 0x4fc49d823c90eb 0x73c0d780ff1766 0x347c16d895d0672 0xce40d788750676) (w 0xf445b389e4847b 0x20346a78b5690eb 0x35fc299806912a2 0x3fc5d9813f0142)) (q (w 0x21d443584f912ba 0x8f41d08ae91256 0x35c400f812b1082 0x112c08282c0847b) (w 0x110c00285711d5e 0x210659582da901b 0x25e428c880d0a65 0x347c42084f912ba))))) (q (q (q (q (w 0x80c03d8244901b 0x21ac3e888e910eb 0xe841cc8ae9065e 0x3bc07a824f101a) (w 0x35c4095823d01be 0x2a5c553412b803e 0x40c08488a70a66 0x1427c895d0216)) (q (w 0x23240ca8819047b 0x2036095801f1ae2 0x11bc3fc84df0ce9 0x20422582a30fc6) (w 0x39dc4d187b100d2 0x15bc289813f0a66 0x25746a680ff15de 0x13e43708959049e))) (q (q (w 0x20346b8801f000a 0x39dc23047f98256 0x20642b8826119d2 0x235c27c823d1a9a) (w 0x7c095880d0ff2 0x2e1c28c423d9ae2 0x4ac11e80df09f2 0x180a095c01f1ae2)) (q (w 0x1994201896b0486 0x8f64ac89a3075a 0x265c121c10b1115 0x22942d28735102a) (w 0x1e2a11ec839047a 0x2bbc151856f0a26 0x256412789a312f6 0x112c73b80050dc2)))) (q (q (q (w 0x118600f84f90a66 0x2054121cda10485 0x118445285a50e6a 0x2f1c3fa823d06ee) (w 0x14cc03480810886 0x13e44ae80ff027e 0x279c68f888d1072 0x8f60958d71003e)) (q (w 0x90a230c12b112d 0x20545a9883901fe 0x229423085a50e6a 0x279c11e80df049e) (w 0x7c0958839111a 0x843ab401f9ae2 0x44c43787c51c92 0x1e1c43981190236))) (q (q (w 0x20d41f08b328257 0x14dc226812b136e 0x21cc76384f91696 0x8f600185951026) (w 0xd2c121c29f03f9 0x8f443783b912e2 0x13e429b8b4b089a 0xc4398ec70f0e)) (q (w 0x3774082874c847b 0xccc599830310de 0x1a4235842b049f 0x8f407f8531027e) (w 0x20d41f084f9136e 0x21ec2ca8813032a 0x16443708aef0f6a 0x8f600188730b1a))))))) (q (q (q (q (q (q (w 0x21ba230c6d516ed 0x7f40958461140a 0x14dc5a5844d10fe 0x8f2095c2930f0e) (w 0x3564437423d9732 0x25e23c5c3030622 0x4ac239830f0aee 0x11343c58333144e)) (q (w 0x20d443984f90a6e 0x165440985910b1a 0x4ae001823d1112 0x20d443989b7049d) (w 0x2514437424f81fe 0x1ed41278a271712 0x11ac211842b08e6 0x3fc298813f00d2))) (q (q (w 0x13e411e88890256 0x162c41a887307c2 0x204c0ca85910b1a 0x4ae001887b0b2a) (w 0x21fc0ee8cd316f5 0x13e42148b4b10fa 0x90a11ec119106a 0xee44b8834b0bde)) (q (w 0x8f45138a6a8487 0x14dc121886f1712 0x6542c5883509f2 0x204c08c804510f6) (w 0x11ec6d4423d8b2a 0x35f45b188850fe6 0x32c513842910fa 0x20d4437810f1712)))) (q (q (q (w 0x46402281950b16 0x1d8c11e85f91026 0x1e6c23988890f0a 0x15dc2bc80450f62) (w 0x25e428c87c50ada 0x4ac06f80ef01ea 0x16442c6887309f2 0x43e001887b0b2a)) (q (w 0x1d2c2188a970a29 0x14c0fe877f0f36 0x25c41a585ef053e 0x11aa095c4f90a6e) (w 0x8e21585190046 0x146211ec42b1d09 0x7a121c23d061e 0x1b54687410f821e))) (q (q (w 0x20d41f0886f1666 0x146426c80b4849f 0x1d2c3f284310cea 0x7f43bf87870f36) (w 0x1b9c25a85ef053e 0x26bc0828727094a 0x14cc02880030772 0x2dea05ac95d09f2)) (q (w 0x10a443f887d17c6 0x204a218c8350896 0x15e4444843106c6 0x25e428c856d0ae2) (w 0x93c18880df191e 0x14cc07f80b510de 0x13e4439810f12ba 0x1faa087c01f0006))))) (q (q (q (q (w 0x1e8c127c1250252 0x214c5e68c4b150a 0xc09543638622 0x1d7c00285910b1a) (w 0x19bc391412b8772 0x10a4779864b0863 0x144c71f80851496 0x1b8457787b10fb2)) (q (w 0x163427c8b35010b 0x2b2c00f80050b22 0x14dc023846a8bf3 0x144c558878b889a) (w 0x1e8e002859109f2 0x6545c48a271895 0x103c6a08bbb104a 0x137c3fb47f38dea))) (q (q (w 0x1fcc40b842f1afe 0x14dc07f804708da 0x162c214830f1d5e 0x43c2c8858d0b2a) (w 0x1e8c28a85f9000a 0x2092217c0e309f2 0x10a420787f30236 0x4fc3bc88b48f47)) (q (w 0x1f9c2f0807f0c1e 0x9840eb860716b2 0x22c440b8a65032a 0x1e8e21084f90f46) (w 0x14623f9ccd31875 0x13e42fc842f0f46 0x10be08785950b16 0x216c4a08a27198d)))) (q (q (q (w 0x9fc66945f9925a 0x1ec4e88207048a 0x24dc3e881d7198e 0x73c66947a390d6) (w 0x289c4e887f994d6 0x3bc42b87c9101b 0xeb429d486b81ea 0x6c44328c3b0cce)) (q (w 0x75c6638c21144e 0x46c6e985f910d6 0x17e607780f50f46 0x46c2fc83d913c9) (w 0x289c15482448bf3 0x1ec4e882070f47 0x209440e81d7198e 0x3bc2fc88311022))) (q (q (w 0x183c12445f981ea 0xef40fd486b8416 0x199c35585f712de 0x21ac45a844b1b66) (w 0x11403d8c211176 0x299445f87e703ae 0x3bc00184290bf2 0x37c28c842101ea)) (q (w 0x289c3fc45f989f2 0x203600b880c8ff3 0x1ec43c28acb0bf1 0x37c4bc85190922) (w 0x165400f84f9085e 0x1408785910b1a 0x1d7c27c8242885f 0x4ac086801f0772)))))) (q (q (q (q (q (w 0x1644002842f0257 0x26d2121c01f0b1a 0x14cc028841301d2 0x90c27c895d018a) (w 0x21fe246846e885f 0x10bc56086e7061d 0x257429980510826 0x7c12184f91cee)) (q (w 0x1b842b78906885f 0x1f22442c41309f2 0x98403f87e7081e 0x3504458488d827e) (w 0x22360ca888c920f 0x223440b840f1049 0x223607f89b50186 0x22344a2c103152d))) (q (q (w 0x10a40288413120e 0x10bc4bc85190856 0x90c4ae84f90a66 0x23443bf442f821e) (w 0x124473b8acb0bf2 0x13e406f851912f2 0x14cc0288413128a 0x37c4bc84f912ba)) (q (w 0x43c00f8243085e 0x10be2de899e821f 0x14cc20980b5021d 0x43e00f84f90486) (w 0x1634447878b061d 0x13e428c810f0b22 0x26142dd8c308487 0x226c26f8c5d1142)))) (q (q (q (w 0x3abc6e1853708da 0x1ff40618319047a 0x6b43fa806900fe 0x37c0428d7f027e) (w 0x1634447801f09f2 0x10a453184210b22 0x222c08d8897032a 0xc4368595102a)) (q (w 0x16e2042c243021e 0x11b426984df02d2 0x1fc3fe80c31d5e 0x4fc0d687f500d2) (w 0x225c0ca888f1afe 0x2be472b44138236 0x226c2fcc6d51b6a 0x5a43988e2518ba))) (q (q (w 0x11c23684d30b72 0xc436888f047a 0x108c215810f112e 0x5a627c85370852) (w 0x1a3c3f986390461 0x1fd406082bb05d2 0x11ec71b8da909a6 0xdc01e8c211142)) (q (w 0x30c06587fd00fe 0x3f464c853702d2 0x15b42bc88a50826 0x10a43d8808512f2) (w 0x6545c48a630846 0x7c27c850f0236 0x20e4001886d111e 0x16442c6858b1116))))) (q (q (q (q (w 0x43c2ca8815112e 0x2a5a01bc2430842 0x14cc028810f111e 0x13e428c80c50a2a) (w 0x298a01ec03712ba 0x222c27c85331932 0xf4087800310da 0x16440954037806e)) (q (w 0x223c01b80b50b1a 0x358c00fc01f021e 0xf64cc8b9c806f 0x1eea042c9f1126d) (w 0x2d6466894110b6 0x214c495803d124d 0x1694453403d9192 0x234c30988f2821f))) (q (q (w 0x8246e18bb10d92 0x4ae221844b016a 0xfa20b4c1950b49 0x16e2118c7231d02) (w 0x1382121c73109c6 0x63438f846d0d1e 0x14dc0b583e9008e 0x51c13c826f04ee)) (q (w 0xc1c0e5823d1d5e 0xe1c74183290612 0x165400f800309f2 0x1db43cd87bf0a26) (w 0x1244239877d0f3a 0x10ac20885910b1a 0x1cc446b41478852 0x334c693416b8e7a)))) (q (q (q (w 0x1a409f89ed01fa 0x134c27184ef08da 0x1864476816b0b72 0x5ae0ca811b1712) (w 0x254443287bb11a5 0x654095808502d6 0x36d405a40858236 0x1c8a095c4430896)) (q (w 0x1aac02781fb0536 0x2d43338e1d0bee 0x1a0c09585370bf2 0x2eec42b87ba816b) (w 0x162c042416b94ae 0x15e40a3816b016a 0xc27c850f0852 0x15b4210801f063a))) (q (q (w 0x1634248879b0efe 0x2e2401b84110b22 0x2162c581950236 0x2d2c2218db5104d) (w 0xeb405140b58a6e 0x368407f80b48147 0x209440c89990e6a 0x204427c8429028e)) (q (w 0x2d62ca85791062 0x2d20b5cc3907d1 0x7a042c037010a 0x7a042c0851d6a) (w 0x21468f40b5959a 0x3abc1848884810b 0xda0fdc4290822 0x20f40874277828e)))))))) (q (q (q (q (q (w 0x9dc75a410f832a 0x22c405a88bf021e 0x165400f8085102e 0x9de337868e810b) (w 0x1cd4209cb19080d 0x20d44388b8907a6 0x1db6437811b032a 0x22243b68147149d)) (q (w 0x21443d8813016a 0x13e42c58595006e 0x2b3a042c01f0006 0x145407280ed0e9a) (w 0x370c42d41478a32 0x184c6f4476d8366 0x1e760d08da08f17 0x1eee62c807510fd))) (q (q (w 0x10446e4838719ed 0x1fd627c853300a2 0x13e4576812b1031 0x4ac39a879c8257) (w 0xb043b68a970206 0x3fc28984110896 0x14cc3fa80510886 0x21400f84f912ba)) (q (w 0x1d9a095c037016a 0xb0668386190ca2 0x7c04287f512b9 0x10a42258d6e8ecf) (w 0x14cc221812b006e 0x2a5a095c08509f2 0x205c29981030212 0x13e44ae8767021e)))) (q (q (q (w 0x22fc01b8411010a 0x4ac45880b50256 0x1eea01bc01f1d6a 0x1d2c1df808d0eb6) (w 0x373c689874d0ea6 0x1d9c28c80e501da 0x14cc0288873003e 0xc01b895d09f2)) (q (w 0x15bc0fd408d810a 0x39dc3708aef028e 0x2c6468440b589f2 0x1cd45ce8baf021f) (w 0x68405a8889167a 0x21cc00f808d10e2 0x14407f886f106a 0xdc4ae84f90a66))) (q (q (w 0x293c2b680850006 0xdc43d84f9003e 0x39d473e40378006 0x1e2460586b70f72) (w 0x1e1c14d871d0782 0x17b41a483470efe 0xc1427c85310896 0x2162c8833b1152)) (q (w 0x11cc046c48d08d1 0x8c0828757047a 0x12c00180850a6e 0xdc19d88a909f2) (w 0x8e2c8858d003e 0x3162042c3051d05 0x1d5c3a6878d078a 0xc9c0ff802d04ea))))) (q (q (q (q (w 0x2f0c289849119ee 0x8c4ca895d020a 0x22a427c804b060a 0xdc00f8ac70676) (w 0x7e00f84f9149e 0x1c8c49c83ad1cb5 0x18b4315862f1c3a 0x7c44083110047)) (q (w 0x1dc45ff40378006 0x284615894306ee 0x248c467819b05b6 0x1c8c41483ad0772) (w 0x18ac317885f1abe 0x12e001801f1102 0x22740258037116d 0xc0c0114037803e))) (q (q (w 0x18bc35b8305116e 0x220401b862d09f2 0x20e2001c01f0006 0x28aa00fc1af145e) (w 0x49447b40238236 0x6a430240378252 0x11aa05ac6150097 0x2be4300412b94ee)) (q (w 0x6a61b1892a828f 0x254c01b8b8b144d 0x2b0c18880df0666 0x2a1419a8cd303aa) (w 0x228a01bc0df0622 0x154c41741fb8aa6 0x37c00f81fb006e 0x225c0d48822806f)))) (q (q (q (w 0xc2ca8b85006e 0x237a01bc58b01be 0x255c49f41a99c06 0x13e40d48dd306c7) (w 0x2cca246c0370006 0x7c24686d11a8a 0xde01b83e101be 0xdc246c1fb112d)) (q (w 0x10cc3e740378006 0x4a4669812506a6 0x28c449a41258622 0x31944a98579081e) (w 0x10ce06f84f911aa 0x2cca289c11f1c71 0x17b61888a851e1a 0x28bc0ea85530a25))) (w 0x10cc36885ed0a27 0x225a219c0df003e 0x62f8aa6 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8120885333),(2,67),(4,262474118076966323544475885574),(5,6678387956154769383516),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,100616253898804),(17,9076622342513583448212),(23,792726454290980997),(24,8560104494653659848837),(25,8412530547011919970441),(27,55314591638726099759169557),(30,8264965571930925563934),(33,5132036482520728922795083570413701),(37,74357498236005668575559814),(47,549705528586604144961552375943),(48,76473819180403598646591638),(53,43985162870791),(66,46733606707253),(70,51132458647620),(78,67103426701361151028117639),(80,596755108134165072296501575839),(81,6752183931401853780031),(85,75564874335441879278280851),(89,18777597050402363529304283675741339692),(90,616568497025439369822693802118),(99,1008909682771918902),(100,67102504256082619969831071),(103,3210102791484777594899),(108,100067639189659),(126,116560313360519),(135,42540427909024748703827352296633925776),(139,118209647952019),(146,334869255773733010437980933993048795283520),(149,8560320698771720159240),(160,15089733919010300411908),(161,43985162919943),(163,609139043437913678974176051366),(174,1085497268072390852),(180,9335065917327406284959),(181,549474892828344367),(193,486445391383273513),(199,1139543212379906244),(210,1182075622925584638699248678375628351238979588),(211,1153027620231053457),(212,9150409318808891351160),(213,64382199778490725839306899),(214,824251651279978631),(228,10773132750418941878293),(229,10773348923201055662084),(230,47834259185671),(241,810742502202318980),(242,1026915284316102788),(243,1026919682631049348),(253,123707138703412),(254,10847144907794660253702),(255,6308732987),(266,819750800968704134),(267,1035927981531660455),(268,1035923583082487942),(269,1035927981531652230),(280,906208985126926689974234890300),(283,77378373745318368619266207),(284,77380144857966263972266129),(286,262470492295739758674184388614),(289,76473450434700800018735264),(295,1008906932516479108),(299,7010586989207562256392),(300,1806001728584532012),(303,68915450241121649203265684),(304,761196308627357831),(306,51131653275669),(307,1026924081684324520),(308,292763115588943889),(309,102266259734690),(315,62129655119919),(334,30239925592079),(336,9445818439364976648352),(352,77380587593330983257538729),(355,101552757571491347288137769),(365,76472859994752709825937568),(381,463909248888660009),(384,262463237818372264576912883718),(391,262470492295757778020496220166),(397,837769598330101906),(399,262474119626695511910847709250),(405,8892371081156141301896),(415,59847953106111429574983815),(422,391843407506751519),(424,104465886920854),(428,1107989974220185750),(433,9150620954451239428178),(441,140754200363191),(469,67627347927078),(472,869299743725289634),(477,1992383480595245744132),(493,62129319952422),(497,633893309312749000191349375135),(505,563012082741321776),(507,1008923427472842921),(508,463926292795285545),(512,4362469407),(519,1031424932129874068),(521,77380587377136757579727008),(523,869277201387814942),(524,887298196832829572),(525,896305396087570564),(526,950348591616016516),(527,124804368744580),(535,463926292661289037),(536,67077793103919),(537,3712129142844020484397534512840725),(538,11953940565911115702276),(542,116561924366468),(543,110016824881920224040419396),(544,423386197419933718),(554,12027736550504854511622),(558,126458200178887),(559,117661570228358),(560,1040432131384664214),(569,15053020595190753755202),(571,923326993851793540),(573,122105677245192745599516722),(574,932334193106534532),(576,119989097627488584571437060),(577,986377388634980484),(578,19647332235249081842475045),(579,119860593524899),(582,12080578612),(591,1153060606586691772),(594,51681207705638),(603,4058707082415199346758),(605,9445818439365111021737),(606,7584014415),(641,563012082741026871),(646,981902380739747986),(649,9187302806956310454420),(655,56631157776446),(658,66801010733996155004666020),(669,508967237945319486),(671,56630687752199),(685,14610330271413866733609),(686,56631426015279),(687,508966136890007593),(690,554661822473859659052858130574),(692,139105066508434),(693,9335052421375286984858),(708,20771479616327491387610388546950692870),(722,76472859994746112286392479),(724,1085493419445690537),(729,1157563659344150641),(731,8412674664949647474820),(735,62127776063527),(737,15436906723),(739,68726255444053),(748,1049447026616762533),(749,71637304411861567680061588),(756,9445872497404247711892),(757,4095641109555126394930),(758,9076622342513583374484),(764,8855477612800871088297),(769,1071984270166769830),(771,125906229469331),(787,9076653868809680478247),(791,16711581748),(792,2213848007116476194855),(793,19647332235249081842548777),(794,1744450652739608897727085804568580),(795,47833118335007),(805,13429734148748914294828),(806,391858252256043027),(807,13429788191944442740780),(815,1080994217999302828),(816,1135039063399170220),(817,633901471333153050184327233708),(821,90713736257556),(826,13503521126143398363182),(831,131957436039342),(832,596758434119235748101247860910),(834,135802303979653),(837,37480722203630075017445425),(877,20771479616327491572077834781940203566),(881,68726725271643),(882,563003834994483255),(887,9076816018191838306482),(888,138555311210682),(890,12148039828),(895,130300517253180),(896,72846082535909922618753184),(897,8265010621122144026676),(931,1751936540138848260),(932,391848905400434719),(933,1769950938648330244),(934,1787965337157812228),(935,414377898519330836),(936,1751958533056086060),(937,1823994134176776196),(938,29140078370836),(939,1842008532686258180),(940,7748447747163028619411),(942,981901280825409620),(943,47832917008403),(944,3186967),(946,3252503),(948,1153060608666992819),(949,3350807),(950,824251651481321574),(951,3800457159635366223913),(952,869299194304921649),(954,3219749),(955,3252517),(956,83020040822866),(958,3350821),(960,3252519),(961,35738154827793),(963,3350823),(964,1769972931565568044),(965,8892371083905859920022),(966,1783483730447679532),(967,14352044320389790793794),(968,1819512527466643500),(969,1842030525603495980),(973,14499618272979467206722),(977,5131922579947303091869184901267592),(978,463906499438485545),(980,3252549),(981,247613398103503846055725809668),(984,14942340130748496445506),(985,14942268070955837972498),(986,14610298737421724516418),(987,218259904036963),(988,224307217989731),(992,3318097),(993,7121289985950399873183),(994,756685010740740136),(995,12950091770787864870978),(996,1026900988382969956),(998,954843394345042004),(999,864771401797632064),(1000,1134987379439861884),(1001,1080944183911415920),(1003,1010189298707611369461237751830),(1008,963850593599782998),(1011,819735405523927094),(1012,1035908187637710950),(1013,123155101302916),(1015,8523359645637123842215),(1016,1040435979809554582),(1017,824253300950188191),(1020,626455392838612595821153370271),(1021,55531042119757),(1022,810728206269186100),(1026,815244450481340432),(1027,98417364082708),(1028,855784545655709831),(1030,76471310414203474404434055),(1031,1031430430090764457),(1037,99515802632276),(1038,711649014467035166),(1045,50583239294981),(1049,1153060607592603709),(1051,62870599741582824055120008),(1053,8781695141208258961583),(1055,846776242526715989),(1056,76472859994756558921998496),(1057,486444288650321940),(1058,131957436039345),(1059,7084373982552213594176),(1060,35737684967444),(1062,563012082606809141),(1064,130306356584580),(1066,1153027620096835729),(1068,77380586962747861326274601),(1070,77380144848956866029813934),(1072,62129319895102),(1073,7084401001952498221200),(1076,116561924366501),(1077,8523427179288220205191),(1082,792729753027379335),(1089,55531042136100),(1096,454900949786730537),(1103,869299194305052831),(1108,1491011),(1109,119989023840511190087385094),(1116,51131653275696),(1120,5192871331931180512407868379775136),(1121,1117012568181407864),(1133,1031427681311695017),(1135,1116993323036344440),(1137,26391030824977),(1139,486444289120182308),(1140,869296994543542434),(1141,391848905400533023),(1142,1085493417432424617),(1143,8560329705973257527462),(1145,8560329705973257527465),(1147,1116972980930379896),(1149,77380144857964065217847501),(1155,8264902534729476522036),(1163,62129320009815),(1170,35738289045525),(1176,122105418783589787358388268),(1177,633901773084789921749530902688),(1181,869299742987010207),(1188,963883583311110295),(1190,77378373754334914192621728),(1194,35738154885151),(1195,56631157776466),(1196,8389378110),(1197,68725785419807),(1198,51682885672982),(1199,68725181653069),(1200,563012082606972964),(1201,6308913214),(1202,463909248217432086),(1203,56631157776406),(1204,17613609726801645568886776846857846788),(1206,1071984270166614182),(1207,67077793439806),(1209,51682885394454),(1210,34088551882774),(1211,391847256133115935),(1212,50583374045204),(1213,8389361724),(1214,954846142989500446),(1215,391859901523484703),(1216,47834460512287),(1217,119859049816219),(1218,8744567407048492089396),(1219,8744711522236567945300),(1220,141304224751680),(1221,141303955292224),(1222,1153060609405583580),(1223,77380587534764394274947232),(1224,623994323909329235074650570885),(1225,60480052568134),(1226,51682885673030),(1228,12953329694),(1229,14295564328),(1230,11274977320),(1232,968378385771675798),(1233,8389509214),(1234,60479448473622),(1235,1107986125593690175),(1236,9445872508951535780027),(1237,8389509182),(1238,13429788191944442880044),(1239,67076518060087),(1240,68725785501751),(1242,19949268407121976427069444),(1243,135802303979668),(1244,212945636062480596847296561156),(1245,1085494515534733448),(1246,30240126828564),(1247,1139548159443697773),(1248,1139548157295566941),(1249,1116974629257904180),(1250,9445872508951536042172),(1251,1080945831702069300),(1252,262470492037476332793191841836),(1253,562985691240636464),(1254,117110606307475),(1255,9445872513898734166197),(1256,104465886945415),(1258,423386199232012307),(1259,59848580340445931772117127),(1260,77380587633869427754893516),(1261,77380587498732848208527522),(1262,62129319952446),(1263,105015844151461),(1264,9445872508950931939516),(1265,8781695141206178586793),(1266,855784546259771542),(1268,116559037759552),(1269,117658549403712),(1270,127554691555464),(1271,1153060607593250925),(1273,116010759012502),(1274,6308741171),(1275,382843355748802580),(1276,62129319575569),(1277,8560158544446727987336),(1278,51682885484566),(1279,83021986971678),(1280,968374537145335958),(1281,14429905059),(1283,35738154885152),(1284,32989040254996),(1285,8389492796),(1286,35737819299878),(1287,869298093920936096),(1288,35737819324454),(1289,45633759518740),(1290,13540387581146570522690),(1291,2271904730338006202848682145497134),(1292,51681409032214),(1293,100616455315519),(1294,35737349390367),(1295,262468981064678267941168398340),(1296,2150190453584585897409895756611588),(1297,76171182117838041390874820),(1298,76171182140357687318487176),(1299,1139514621721690274),(1300,76473782453557429774450736),(1302,32989040255012),(1303,100617461989524),(1304,55531511914578),(1305,9335097462319832735908),(1306,77380587377132908953485472),(1307,34088551882790),(1308,454917442998018089),(1309,549703412597448901392638066830),(1310,486444290798026772),(1311,486444291267928132),(1312,35738154770449),(1313,869298644079460514),(1314,9224412492627606724791),(1315,454892702644117542),(1316,8855301951524280041616),(1317,8389492828),(1318,9335160511064878760114),(1319,50583239802933),(1320,8389255239),(1321,486444289657053225),(1322,50583239688243),(1324,9445602264932790042685),(1325,563017031214440493),(1326,4612235519708495314993),(1327,130306959974522),(1328,55531042029576),(1331,563017029805252677),(1332,1040435979809603750),(1333,103366375415972),(1334,9076816013242425368754),(1335,1040433780048076967),(1336,16040583290),(1337,7121289985949594239086),(1338,1031427681043259565),(1340,563009333223923732),(1341,67627213692996),(1342,77380144655277888233537695),(1343,563000536661000252),(1344,55531042111558),(1345,103366375415941),(1346,99517749108884),(1347,846776245680496677),(1348,9335097462319832473764),(1349,1067458677488173236),(1350,68725315878991),(1351,8560320698775009263749),(1352,47833453846550),(1353,9224480046622218576019),(1354,7674566190327676371077),(1356,8892267485169968095374),(1357,62871669684270893737582734),(1358,62125158744081),(1359,83016819294246),(1360,46733271146546),(1361,68725181423666),(1362,81919790981202),(1364,563017031214735452),(1365,77380144655275140729553056),(1366,563017031214342189),(1367,68725584339004),(1368,32039965697034236815646726),(1369,77380144655277889642840224),(1370,77379554359460933129224351),(1371,9298023809293577765012),(1372,138551351550127),(1373,55531914371117),(1374,62128715710511),(1375,1044961022799618212),(1376,67076048298015),(1377,1121500773102272671),(1378,8389304373),(1379,47832447229983),(1380,2292182188181463838263381710028846),(1381,68725315903508),(1382,68725315903541),(1384,495452589698629654),(1385,9445602259984048185489),(1386,633901773896626827518304231602),(1387,1153060604975915181),(1388,68725181661204),(1389,62870636662092569238446216),(1390,67077793439838),(1391,105565935476894),(1392,1121523316177813670),(1393,1135012672032972972),(1394,55531041751060),(1397,1062975421308764229),(1400,60480052568102),(1401,1085473625552068770),(1402,1107994922022486151),(1403,88859848212345678522023959),(1404,131957435981998),(1405,33551491928950896100589612),(1406,8389304380),(1407,56630419439654),(1408,77380587593332632860598448),(1409,69521019978091384634785926),(1410,495452588557656105),(1411,508963388580618281),(1412,62129320009766),(1413,9445818460806795092077),(1414,68725315657759),(1415,62129320009798),(1416,62129655570480),(1417,131398552305702),(1418,62129319755838),(1419,77380587354613809895219268),(1420,1139516821281816738),(1421,8412525993378942713876),(1422,563017030409134125),(1423,563017031214735420),(1424,9076870067985174544455),(1425,563012082606833700),(1427,1107986125592780823),(1428,77380329122715877623849120),(1429,12617949347),(1430,9194569796),(1431,138001327235220),(1432,77380587354613805667205188),(1433,74356022280282247196229780),(1434,68725181661252),(1436,1040435979809603759),(1437,1040457421158686884),(1438,9335065917328345809041),(1439,103366240837765),(1440,103366240018453),(1441,9445872513900143747260),(1442,119861063303372),(1443,1080990368634101844),(1444,68725315715103),(1445,56630687973398),(1446,81922005573714),(1447,9076843046387410083975),(1448,77380587377131808972079252),(1449,47834460315670),(1450,124807187701924),(1451,62126970511368),(1452,124806717800596),(1453,130303671771268),(1454,8892371100950437871782),(1455,43985028849681),(1456,633901773084789917900367741088),(1458,1040432131183132807),(1460,62128715882575),(1461,954849988797194324),(1462,8855256897381701705751),(1463,62129319895078),(1464,869296994543485073),(1465,53882177339442),(1466,1108016912255041711),(1467,1107986125795221654),(1468,76473819180408546650243222),(1469,1040435979809628310),(1470,16616688747296235092697038377055305734),(1471,100615380787239),(1472,633901773896662832675353378978),(1473,9076816013242291151026),(1474,8389304385),(1476,8191178623676855869590),(1478,855784546394038422),(1479,56631627399206),(1480,56631627538470),(1481,1139540462862303355),(1482,68725315739679),(1483,9445872497403912102053),(1484,12684599381),(1485,1139547611097506012),(1486,9335137974922383736992),(1487,47833319546887),(1488,8855391997672062066729),(1489,6494006103054195196039),(1490,58337681405932862709162129),(1491,1121500773102297223),(1492,7121303503347090104497),(1493,68725181661237),(1494,9076870068535266418886),(1495,9445602261084432236694),(1496,869295344537821334),(1498,9445818439364506919072),(1499,1130533264211607716),(1500,77380587570812985120686244),(1502,1121500773102297238),(1503,35738154696735),(1504,35737685065760),(1506,35737684934687),(1508,14647138180723541983236),(1511,68723839262751),(1512,62129655119889),(1513,62129655357488),(1514,454896551270432809),(1515,14905446628856040955950),(1516,990909030103941189),(1517,532369531816794499237045960839),(1518,16040017982),(1519,7047444454062500708488),(1520,103366241173637),(1522,90716488089668),(1523,6936790978778857381956),(1524,1080994217999302821),(1525,633901773527669423647929819301),(1526,77380587620358628872519861),(1527,9076766473646993752159),(1528,77380587534779238151790760),(1529,1157561459784024129),(1530,77380587633858430155210914),(1531,869298093987987519),(1532,508963389520142377),(1533,1139540462862303411),(1534,508942496047636512),(1536,56631157776469),(1537,9150454357554480742416),(1538,307042076661112988414421516332),(1539,490942942623146004),(1540,71939646596761015184359593),(1542,45633893752854),(1543,1153060607593251003),(1544,62871780364728738858016908),(1545,1026918033095172228),(1546,108313439215748),(1547,130307430326437),(1548,463924642386993193),(1549,3691388975),(1550,247725470047715335),(1551,121501739794452),(1553,7121289989798958989471),(1554,6308716575),(1555,68726255427661),(1556,138553766846531),(1557,16912310332),(1558,68727060865084),(1559,9298185950420471021628),(1561,68725651284027),(1562,1040457421158785193),(1563,68727060865116),(1564,8187682863),(1565,104465886920863),(1566,68723436593188),(1567,477901076598071986981486837893),(1568,307042983687519092713074475052),(1569,454893802491289620),(1570,307042983687532610109160570929),(1571,277330608654923736974124138512),(1572,2287643990610569142309),(1573,103366375415956),(1574,7181475876),(1575,110620845024821127531683886),(1576,463926292661051433),(1577,30239858483222),(1578,247725470584791078),(1581,463926291520200745),(1582,56631425687559),(1583,3800484178484821090336),(1584,59380540940324),(1585,56631426277455),(1586,1139516820879220884),(1587,454917440850272261),(1588,59380540940356),(1589,1139516820879220900),(1591,633901772789619494721535385668),(1592,876638),(1593,6308716599),(1594,6308765755),(1595,88859811120683203371794438),(1596,391858250309730311),(1597,103908211408928),(1598,1153060609606778989),(1599,68723839295520),(1600,563009333827764284),(1601,108312969494662),(1602,562985691508899871),(1603,77380587620352029118341288),(1604,22542538678277),(1605,1026940575633997924),(1606,968378385771700374),(1607,1130504123730542686),(1608,382836208453361669),(1609,12684599388),(1610,633901773121805020831254225044),(1611,14610325770565971460142),(1613,549711270762787298126807056526),(1615,7382483003),(1616,1085469776657326242),(1618,2271899778577775274351287710793772),(1619,15053047628335000698926),(1620,68725651497020),(1621,14905446628855839596585),(1622,74357830281905344559374511),(1623,981902380337037398),(1624,68726255476821),(1626,55530034888709),(1627,463901000940683272),(1629,9335183041156771053688),(1630,77378373754336014173986961),(1631,1130528863346401448),(1633,8412562074958963245224),(1634,869294794445602846),(1635,1031427681043259561),(1636,9076798001593969074199),(1637,4501446951832817950743),(1638,815220258809544789),(1639,77379074744117759553290256),(1640,508942496182009897),(1641,860288145685758111),(1642,609136625549358428175966994566),(1643,55531042127892),(1644,1035914783298019358),(1645,508966138433806377),(1646,72845455265533977341075596),(1647,131957436063918),(1648,463904850171019311),(1649,463906499438460975),(1650,463901001544548359),(1651,56631426162767),(1653,99517748903973),(1654,855784545857036423),(1655,9076653868811560542377),(1656,88255311515560969450618884),(1657,563017030878896181),(1658,138555311210687),(1660,727939573918184966781059522583),(1661,103907406004244),(1662,557139212270719285252192338054),(1663,563012083211083824),(1664,76472859994752709356159124),(1665,9335178533710866424028),(1666,9335178533710396661980),(1667,9445872513900143747292),(1669,88859848225856477404135430),(1672,117661771554950),(1674,130298906689604),(1675,423386199433338911),(1676,136354474942549),(1677,463918594737496105),(1678,8412530547011919970436),(1680,59848285192545700758487175),(1681,9335178522162772713645),(1682,18777495608639855208526839753340338220),(1684,8892375604550803300525),(1685,140754200363239),(1686,1121496924476006559),(1687,1062977070912282788),(1688,1153058410315260133),(1689,1121526065091354820),(1690,9187519006128649724039),(1691,1139547611433148645),(1692,9445818464107209556049),(1693,74357424264358147099312296),(1694,104465886789671),(1695,140754200355045),(1697,307042983687519092713074475045),(1698,83019436843093),(1699,56630687957000),(1700,55531914567716),(1701,56631627522084),(1704,9445872506202488479932),(1705,67102393575606632236368007),(1706,52232909922324),(1707,3394583752918373408805),(1708,35737819299862),(1709,238717171281231877),(1711,5838921759),(1712,98410317651988),(1713,47834460618805),(1714,103908211351584),(1715,76473450434700800018350225),(1716,68009715161149554038136982),(1717,1031427680908943508),(1718,9194487876),(1721,262470492037476332793527459884),(1722,14026326084),(1723,112161931239556),(1724,454899300049502253),(1725,71335183677961894102401192),(1726,9335137994716412084412),(1727,761195758267564177),(1728,72846488539946319787458735),(1729,292768063391268881),(1730,609139043437913678975786860679),(1731,9335137996365948010660),(1732,70126147164364328817426564),(1733,76473118411324070242320516),(1734,508967236401635369),(1735,1044931881915957383),(1736,35737685082132),(1737,454892702778163205),(1738,68723168157716),(1739,1107989974220185766),(1740,62126769553425),(1741,67077591801911),(1742,562985691240636436),(1743,77380144848956864553558185),(1745,35738154885168),(1746,35737819324438),(1747,62129789337617),(1748,62129789476881),(1749,1135039063399170237),(1750,6308945987),(1751,77380144848956864486310063),(1752,1117020816129425449),(1754,1040457421293019305),(1755,563017031214538822),(1756,1040432130579153043),(1757,30239120154646),(1758,7932955736241568268438),(1759,55531511930965),(1760,1139547611433148648),(1761,1040432131183288470),(1762,117110136520868),(1763,74355948493288903081893908),(1764,4362510367),(1765,1139527816666603701),(1766,1139547611433148647),(1768,4612194980716322660393),(1769,1040432131384615062),(1770,508942495712141344),(1771,170161456337575601869779096912309474443270),(1772,99517749108869),(1773,131956831281231),(1775,77380587593332631719485585),(1776,463901001544704022),(1777,16711680064),(1778,47833118138390),(1779,56630687997974),(1781,125906229543045),(1782,9335097462319832539309),(1783,9076667379610442653865),(1784,1139547611433148585),(1785,633901773564567414845756317716),(1786,7859258839086304477309),(1787,77380587570810235804811452),(1788,959366238378991749),(1789,35738289143839),(1790,68723839320095),(1791,121510263562405),(1794,4362567711),(1795,99514191749205),(1796,68723839320096),(1797,76473745654669071571763412),(1798,56630687555606),(1799,1153058409979240617),(1800,130303201681506),(1801,8892344050210917433480),(1802,33539064520742),(1803,10847144917140509089798),(1804,59928753053766),(1805,1153045212618539184),(1806,60480052543575),(1807,60480052568151),(1808,66498779058364432614293574),(1809,9445872508950931742893),(1811,1044935730206638215),(1812,62129185644621),(1813,47832447107091),(1814,563017029335531597),(1815,292763115857453076),(1816,123155906224183),(1817,547233879010451193577465774213),(1818,56630687957060),(1819,2515298598550835422096582739853378),(1821,6494042136800291520647),(1822,869295345141883041),(1824,1026943867255709734),(1825,84023517582450822507380754),(1826,18777495625973433720823837405930176548),(1827,7382720599),(1828,88859811269309687924940806),(1829,262472003526792244406432153644),(1830,1022438075987951764),(1831,1139547611097129129),(1832,252559716987521837668862312452),(1833,423386199231815687),(1834,74357719601440899416244374),(1836,792726454156722215),(1838,8265010639265697071158),(1839,262460819745340580137078677510),(1840,123159933731020),(1841,262470492037476332790507159556),(1842,122105418783588137889505312),(1843,454892702778335252),(1844,1153060608667254963),(1846,14161494171),(1848,8707908163811694452869),(1849,67077793480783),(1851,5839142991),(1853,105565801316527),(1855,8560329705974398263431),(1857,46733606690866),(1860,68727060881470),(1861,68727664902229),(1864,6912958551),(1865,609138438938087858917432672390),(1866,68915892976479219582009398),(1867,1108003718115508390),(1868,9076870067985174806567),(1869,1643872141999194156),(1870,1071983720276615337),(1871,117661570228361),(1872,490917101146767368),(1873,454899300049428500),(1874,119861197521100),(1875,7181320242),(1876,81922005590101),(1877,463901001410486280),(1878,2150098845719447346883892655210500),(1880,1319612968828518444),(1881,68726725238869),(1884,463922444504588319),(1885,118210252169382),(1886,463904850171043881),(1887,136903829078220),(1889,135802303979684),(1890,454899299512557576),(1892,1008905832333623428),(1893,35738154827807),(1894,100616454529047),(1895,454917444138770437),(1896,463926292795170823),(1897,7382507579),(1898,62128782958640),(1899,283753167957860360),(1900,17613609726801645310645872814238875652),(1901,68726724976693),(1902,14610330274165867102252),(1903,69823731048348105537921156),(1904,2150158270771006118243477641109550),(1905,68727060881502),(1906,508942496182009901),(1907,2150158271677774283444292021501996),(1908,55531176370196),(1909,262474118076930293647676858374),(1910,105007723020320),(1911,563017031214809165),(1912,6375989316),(1913,1819512527936544812),(1917,722987208006830026910370938884),(1918,68726725025851),(1919,141304224686144),(1920,9335065917328211706016),(1924,824241202765029470),(1925,74357498236005667501957255),(1926,9076667379610442629270),(1928,26391030702085),(1934,1139534413736353968),(1935,9445602263833748177055)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2691904 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x290a219c4330919 0xdc219448d9bde 0x33ac6a540378006 0x24fc20789350622) (w 0x10ce00181a91ba6 0x352a38ec32f0f45 0x29ac49a8767836e 0x2e144a9871d198e)) (q (w 0x24fc03d89d1040e 0x3d40778dd311ee 0x10cc00188670352 0x10ce09885130353) (w 0x120c23b847d1d7d 0x81c2f680f501de 0xc4421983570362 0x2ada0d4c1a90da2))) (q (q (w 0x254a219c333144e 0x23da289cc6515b2 0x144c068811f01ea 0x1e7627c800311aa) (w 0xe7c52183b113c9 0xdd406988f68f47 0x27941a8826b040e 0x73c78683b10d72)) (q (w 0x1e743d18be114d6 0x13e443388d50a26 0x2062069c3110006 0x2a140ea812516a6) (w 0x1b441888a2f0666 0x496069884701fe 0x2a1452183b119dd 0x144e36883110666)))) (q (q (q (w 0x144a246c3110919 0x49606981250262 0x49609281310de9 0x13e45138ad911ad) (w 0x354536826a8263 0x331c3e781cf0b86 0x10cc0988a8314d6 0x6c45bb8bbd1ba6)) (q (w 0x34c3688357040e 0x73c53541318622 0x6c4098848d1e1a 0x34c368812506ae) (w 0x34e01b83110352 0xbac092ce9f0495 0xad457c84c904d6 0xd4430a896d11e6))) (q (q (w 0x1b441ab83170d92 0x6a601087528263 0x1cb41b9861b1635 0x13e456c8897114a) (w 0xc06988a3006e 0x34e30a8d2a806f 0x23da246c1d31511 0x1802289c1130232)) (q (w 0x2aa44a745c38cf2 0x15e4433819b0142 0x20bc5c288d50aaa 0x22f428786e1161a) (w 0x28601b85290006 0x27823cec2df0499 0x166c04a88c3144e 0x1cc42778a990b3e))))) (q (q (q (q (w 0x23a3d1c8671ace 0x2fc05b802f09d6 0xe9404a82dd040a 0x584774402f944e) (w 0x1f3e2cf88c28f77 0x26ec3facde7127d 0x302468886a69023 0x9046f3893f0cf2)) (q (w 0x23dc18a80ef066a 0xb7c408807f00f6 0x219c2948a27073a 0x20462cf82428d4f) (w 0x1c6437586571186 0x1cc471186a70e2a 0xbc3fa46a7832a 0xb54405808110ce))) (q (q (w 0xfb23fac94f032a 0xddc3fa88138772 0x20560b385188feb 0x20d627c82d51026) (w 0x35fc19c81d50a25 0x215e06f8ee8908f 0x1fd441a880b108e 0x15b4353894f0852)) (q (w 0x254c3dd80031252 0x187c12646a78006 0x289c017832f05ba 0x276c2d68a3a8f77) (w 0x35dc51d47f585ba 0x2fc05b85ab09d6 0x23dc04887bb0fea 0x1e8c6bf80ef01ea)))) (q (q (q (w 0x1e8e0ca88670102 0x3d41978e3b11ed 0x33f23ddc13f01de 0x904580414b8296) (w 0x3bc0a583351186 0x1fc03d88f7062a 0x219c51382df0f76 0x52e4a98731032a)) (q (w 0x1c6437586571185 0x1cc4408814b0e2a 0x253a0a5c19512a6 0x202c0c6814b106a) (w 0x1a9c07f84290f46 0x254c2e288bd0ada 0x52e001892907c2 0x23da353c67b0d49))) (q (q (w 0x1e8e07780f5013a 0x20ba0a5c14b1b7d 0xc3ddc8bd1302 0xb6a0a5c14b0feb) (w 0x235443389290342 0xc05089530296 0xb7412240a1806e 0x24d40eb880b100a)) (q (w 0xb6e2c6830e8297 0x13e46498b4d1ad5 0xc3e0018579126a 0x98409f807f11ed) (w 0x216e2478468908f 0x24fa187c0a1061d 0x52c01781e916de 0x6544338a271016)))))) (q (q (q (q (q (w 0x108402185e2805f 0xbc054818d106a 0x654423851300fe 0x253c5ac83390c0e) (w 0x75c19a86c51a0a 0x10e00189350ada 0x10c0a5cb53105d 0x2d2c49f40438006)) (q (w 0x3d447b807b10d6 0x254c0eb84f90086 0x10e00189350c0e 0x20d632886190bbd) (w 0xbc0c682d507d9 0x654423851300fe 0xce41bb83b90c0e 0x75c5ac8835129e))) (q (q (w 0x10c552814b126a 0x22f4001895309f2 0x23a478e402f8006 0x219c01788d5101e) (w 0xbe0018953126a 0x24a2021c65d04d5 0x602017c003005e 0x348438e845d098e)) (q (w 0x52e51382030136 0x9141f6c2a90301 0x16b413582030136 0x144e38b87150cba) (w 0x160c2d387a31185 0xcc436285130afa 0x1ec435814b11b6 0x65442380f511ee)))) (q (q (q (w 0x52e0eb860710ce 0x24a2289ca8904d5 0xc29480ff0296 0x254c017810b105e) (w 0x22f40508935061e 0x144a017c0370006 0xa9c51388db16aa 0x1f9a050c249049a)) (q (w 0x154c017414b8226 0x144e30e879c861f 0xc3e18785c71255 0x1b741d487390cc1) (w 0x1afc189828d0942 0x2d6419a85e10bbe 0x1c760eb861b1ad6 0x1c743cec553123d))) (q (q (w 0x217e42885de8e3b 0xbc1878ea90e39 0x1c762a9892a861f 0x249a187c02f061e) (w 0x21c6490886f922e 0x21ce2a9861d0c2a 0x814124807b0169 0x154c4398dc110e2)) (q (w 0x2d6419a8a270d7e 0x21ce29486f50672 0x11f420f88450bfd 0x934124820b0836) (w 0x21c430a813b13da 0x21fe07a80ef1be2 0x4ec4f68513144d 0x1b3c76188710c3a))))) (q (q (q (q (w 0x1e74439855310fe 0xaae1558d8e8a27 0x2482438c5531161 0x21ce2a981b71a96) (w 0x21fe017830f0a26 0x14a405a85bb0ba5 0x63440148818852 0xaec16e8813110b)) (q (w 0x1854440807b0496 0x1c8c33286009027 0x289c53788129103 0x6dc0d78377073a) (w 0x1b7439788c9039e 0x25b2409c5530c2a 0x9ac53787eb0556 0x204c1998313062a))) (q (q (w 0x154c0ea81cf035e 0x144c438887f0c2a 0xde01b802f061e 0x21ca155c5531241) (w 0x144c01b802f0d9e 0x1e7442b802f061e 0x27b40504037805e 0x107c6c540a183ae)) (q (w 0x181c050807f00f6 0x143c01b861b03ae 0x9da017c30f005e 0xfc42840379872) (w 0x14da187c5e10bbe 0x73c135445388a6 0x144e19983390626 0x103236dc6410db5)))) (q (q (q (w 0x204e0cd8ab5050a 0x225c001802f03f5 0xa7c391402f805e 0x214621e8a2283f7) (w 0x215e22885910a65 0x383c439c553124d 0x1fbe3f7860090ff 0x20d403f807b083d)) (q (w 0x75c30386190142 0x35ac5aa830e9113 0x9ac53785c2911b 0x24ea447c6c10dda) (w 0x227638984070cba 0x25b42648ca10249 0x8246e1878b062e 0x1e2e2c889b0824b))) (q (q (w 0x5aa450cacd005d 0x22844a9416b877a 0xb0c13b48a58006 0x180e3328602914f) (w 0x398a45bc2090261 0x82405a48d1889a 0x52e08c814a816b 0x106a46dcb951045)) (q (w 0xa9c10d493995ea 0x25ae0f48348928b 0x15be2ba856f1391 0xd6a4b8ce9b0c95) (w 0x1b4405a499787b2 0x267e30d8372816b 0x1b724d9c11506ad 0x6c412349bb8c36))))))) (q (q (q (q (q (q (w 0x1c7445249d3835e 0x3ac01748a19142 0x10a427c8519114b 0x279e2148d6293c3) (w 0x180a4f8c5951a89 0x286c4b746038886 0x38742fb86ab03d2 0x912502c6670896)) (q (w 0x2043f981d305d2 0x17e4502893e9457 0x253c2d68b8914af 0x65408d80030e62) (w 0x17e415a835094c7 0x255c49f82091d3a 0x20bc2ca8d450bf3 0xc27c873114c6))) (q (q (w 0x2b72531c0031252 0x8f4532c58d0dce 0x2d2c08681050a32 0x211a536c4f910ae) (w 0x28cc187843d001e 0x183c4de81b70bc2 0x3ac536893f0b82 0x253c49a88f50a1e)) (q (w 0x260441781950e62 0x3e001802f1142 0xee400780ff068d 0xc450873511aa) (w 0x143c2aa802f060a 0x24d453188bd0a52 0x3e00188a113c2 0xc9419383850395)))) (q (q (q (w 0xba416e826a908f 0x29de75881ca94c7 0x2d2c2218db5127d 0x8f428c4a898a6e) (w 0x2a6608d882e952f 0x230a552c595105d 0x2a92553c57d0b06 0x219c46a81a10b4a)) (q (w 0x24c61d789309553 0xe8c1cd893b1299 0x2a2211bc193046e 0xc45e800309f2) (w 0x2a260ca8aa4929b 0xc4f0894d1269 0x32ea4a6c02f1b4a 0x2b3e4088d0509d2))) (q (q (w 0x16e45678a57129d 0x2e2460f8003126a 0x162c27c8595105e 0x22f40758a890006) (w 0x211a52bc0ff0006 0x146421587530ef6 0xc140868105114a 0x87427c894d14ae)) (q (w 0x278400788f5005e 0x211e00189291142 0x253668286c11069 0x340c4a681d300c1) (w 0x15b452740618ca2 0x13e42fc8061129b 0x257407f800310ce 0x2140018929117a))))) (q (q (q (q (w 0x278449a802f108e 0x22f2030c0031142 0x20bc0078a351a2e 0x235443381a10b4a) (w 0x228449480611552 0x534135400f8006 0xc5c2e1826a80c3 0x1b54669835b0d92)) (q (w 0x19641d88404829b 0x281449045a585ea 0x214c294811b116e 0x208c39589270bf3) (w 0x3c450872d0b2a 0x4340828a96908f 0x238427c88a51b4a 0x22c4017858d0b22))) (q (q (w 0x1cb4379898b108e 0x22da423c00f1142 0x208c4ab892113e2 0x214c27c85290bf2) (w 0x2284396872b124e 0x22c22fcc847001e 0xbc4c585f9010a 0x2284007872d0de6)) (q (w 0x211e06982aa8bf3 0x41445bc005152d 0x16346d289e1821a 0x229401784f90b22) (w 0x3c43f887113e3 0x393c4784a4f8bf2 0x1d5c3dc48f19152 0x146435b842b0852)))) (q (q (q (w 0x11144ca4a578dce 0x229427c8a57152e 0xc144ae8105021a 0x21fc4388c01005e) (w 0x228400788f10bf2 0x28144114445949e 0x165442388710aa6 0x111622285f9001e)) (q (w 0x111443fc957108d 0x11162fc800f09f2 0x3c27c89f110fd 0x1e72222c4450bf2) (w 0x1b44438487f9376 0x13e40758cd710fe 0x219243fc02f0bf2 0x101a432c1af106a))) (q (q (w 0x25fc41148a19276 0x17e42a98853046e 0x211c43f8de30896 0x6f44b445f98bf2) (w 0x114e0868452908f 0x14ca43fc55310f5 0x154c429476f8ede 0x23c615489da914b)) (q (w 0x13e4225876f10fd 0x34fc48f49698bf2 0x154c4ddc92112ff 0x25a407584f919ae) (w 0x27c615d822e92d3 0x19f426684d11475 0x14d407f8f08940b 0x34ac36888b4949f)))))) (q (q (q (q (q (w 0x108428a48b58dba 0x2a260398b5694af 0x24b630886171259 0x154c54bccd7123d) (w 0x22d407582ab0c1a 0x104a45ac96909f2 0x266408d83d31712 0x26542c585951046)) (q (w 0x112c438855310a6 0x104e6f18969116a 0x17a419c8beb0665 0x10a458b45e9912e) (w 0x1844496889b116b 0xd340f8887c925b 0x64c45a8e95104a 0x1bd41998b610606))) (q (q (w 0x1bcc2f4892d112e 0x1da21a6c5530dba 0x225c19c83330bae 0xd362a986dd069a) (w 0x225a2f4cdbf1131 0x154c1a687698742 0xd344db862e869b 0x20961d0862e869b)) (q (w 0x2b5c49d434d869a 0x276a43ecf01080e 0x24cc41c85e90ada 0x20e620684070552) (w 0x9ac376831315a9 0x20e444b8b2b15ae 0x1b74203840d0552 0x1da62a981390ed2)))) (q (q (q (w 0x26122f4cc870bd1 0x21b444d888b160e 0x20e62e287130de6 0x21ea436cb6d0a6d) (w 0x112c43688b1160e 0x154c09c889d1376 0x17145a188391656 0x13e438a856d0bd2)) (q (w 0x1da436886cf0d72 0x104c2fc834d104a 0x1f5a1a6c9891bc6 0xddc19444138f26) (w 0x8f6208823c8bd3 0x104619488331085 0xd342fcc5531245 0x1da60cd88a0869b))) (q (q (w 0x3c7a412c0eb19ad 0x84c47b48338326 0x2d8441288a29073 0x13e42e289290342) (w 0xd34001800f10ce 0x178c2b68a56904b 0x210e32e827d13b6 0x101c20687690552)) (q (w 0xddc550486d90ce 0x2604182882f10da 0x21b6001893509f2 0x103415488430761) (w 0x3ac6b04843880e 0x210c1bb8b191652 0x13e443688bd0daa 0xc49a85c110ce))))) (q (q (q (q (w 0x1da43dd48438342 0x3c742038ad71752 0x68442188a30742 0x24fc43388251252) (w 0x34623b4c34d0006 0x1da61a687690e6a 0x82412581330249 0xc5c534413393a6)) (q (w 0x27b4474824a904b 0xec408a87f09087 0x1da4001894690db 0x46c5d74769869a) (w 0x29f43dd488b8326 0x24a244cc8671566 0x25dc45e489b8342 0x219c49d83b1105e))) (q (q (w 0x179449a489d875a 0x15b428a8dbf0842 0x227413e82830e32 0x101c20688990c46) (w 0x8742f384f91136 0x228600788869133 0xd344a387691132 0x20bc0858b4a9133)) (q (w 0x2b5c5d4893b117a 0x24a40d08f1d080e 0x2264451886709f2 0x11b244cc34d0ed2) (w 0x300c4a7807309be 0x112c44e840b05c6 0x2c6445088a31136 0x22641d1839b0742)))) (q (q (q (w 0xd3443389470ed2 0x1da439a89288ed3 0x18123b4c003069a 0x166c4c14147828e) (w 0x208a44cc18102f2 0x15b46f9489b87a6 0x1a8433c8b18913b 0x28c42b68c6e916b)) (q (w 0x26a4579492d8852 0x22360eb888c9267 0xd343b4800311a9 0x1da632c826a869b) (w 0x39524b4c2e515b5 0xa142ef49778daa 0x1ae435d8b431af6 0x261630b872b0ca2))) (q (q (w 0x180a4c4c11b06b5 0x279c3ce460383d2 0x127c43449958c5e 0x2d0c36085dd0bbe) (w 0x1cae30b86510e56 0x265430b89851b81 0x27124cac929130b 0x279c49a84f9129a)) (q (w 0x182c697494d8e62 0x276e27c8c1e9377 0xa145dc842113ed 0x276c68386ed074e) (w 0x24d4328834d07c2 0x25341bb873113ce 0x26144ca88a301d6 0x261666987f0929b)))))))) (q (q (q (q (q (q (q (w 0x265638886c11af5 0x30124edc3870699 0x1441dd49e7891e 0x126e24d89d88777) (w 0x1c424f6c367074d 0x10ac3a9449b8936 0x279e4f38d8c94af 0xe9c66983691585)) (q (w 0xda638887150cba 0x1b7c56183ad12dd 0x25e42b683690d8a 0x29b42ca88b11046) (w 0x247c4bf892112ae 0x249c47088531246 0x13e41a68cd707c2 0x25fe107899686d3))) (q (q (w 0x178a1b4c55306d1 0x3ac1b44997850a 0xda4396892686d3 0x108433585e09543) (w 0x13e428c85c10c1a 0xd3466b891f070e 0x2b0a335c72d09f2 0x2aa6669826b062e)) (q (w 0x2aa41368c050d1d 0x137c40181911712 0x25e408d85771b1a 0x16442c688b11046) (w 0x255c536858b0b2a 0x248c33589210cce 0x13e466b88e110a6 0xd34168872d0de6)))) (q (q (q (w 0x21ec1b48aa101d6 0x253431783690e5a 0x2ce33480b286d3 0x228a317c1b90645) (w 0x25fa335c36913b6 0x159c286497f8daa 0x167c0be80db81b6 0x160c18188c30d9a)) (q (w 0x14a42878e830afa 0x36c1ba4567869a 0x3a0a1bac317148a 0x9ac4bf89db8606) (w 0x143c38b865d06ea 0xdd62e0834d0a52 0x230c32d85ad0e21 0x36c0be859f0b36))) (q (q (w 0x1b542e0850f0d9a 0x265a06dc1950236 0x14641d384210cba 0x159c1ba80db062e) (w 0x170443383e10a52 0x1b5427c8cd7126a 0x20bc0ca811b075a 0x253c16883e9077e)) (q (w 0x221c1a6866b1252 0x36e1b4894d1146 0x1ec21bac06d0459 0x3bcc4bc85710aee) (w 0x1bb44bf826b04da 0x20bc08d80db0d8a 0x23d44a383e9077e 0x19ac16884bd10ce))))) (q (q (q (q (w 0xd34443894d129e 0x38bc77940db86d2 0x146421187b119a2 0x36c49f89570b1a) (w 0x12f43358a09117a 0x228c47a894709f2 0xda44a78887069a 0x228c07580db929a)) (q (w 0xadc749456786d2 0x3052335c09f0136 0xc446fc49798076 0x29161888dea932f) (w 0x21920a5c11b0295 0x1b546564865836a 0x287e20a8a1e94db 0x33a4dac0051369))) (q (q (w 0x6bc40940cf8a02 0x21b600d886c9027 0x30fa289cb2b0a25 0x5404e4aa18022) (w 0x1b6e31486da813b 0x1692559c6291591 0x185c70545a58e66 0x2ce31580b28c2f)) (q (w 0x2cca157c2af0cd5 0x148c719466b8dea 0x2b263628c8e8a47 0x3922219c6f50865) (w 0xf0464f4acf800e 0x496309812495ab 0x39123d1c47f0f45 0xe844204adb989a)))) (q (q (q (w 0x2a860ce8aa09083 0x32204ec47f0139 0x18a42c440c98326 0x2b9e3678dcc8b13) (w 0x185e69b86bb0c2d 0x185c54bc4f9152d 0x376476f4ae98a1e 0x46c4c2866b06ae)) (q (w 0x208a576c8530622 0x249c1688aed0802 0x2bb6368834d07c2 0x34b46698a2714e9) (w 0x255c2ca88231586 0x2a5c57682ab10a6 0x22c457484f90622 0xa2438942ab8aa6))) (q (q (w 0x13640388e6295db 0x8f437389ae95df 0x157c233822e9603 0x17742f08639036e) (w 0x147258bc2d10842 0x2c5c1f483ef02c6 0x18342e0892705a2 0xaac57483b9152e)) (q (w 0x2c1c4904a97869a 0xaac5748a97124e 0xaae1b4887f0aa6 0x1c5438c86ed0ed1) (w 0x21fe21e85e48ed3 0xaac1a685f90889 0x1ae4362835a8557 0x1f3e2cd87ce8bf3)))))) (q (q (q (q (q (w 0xaac4a3800f01b5 0x36e1558928801f 0xd5c5f080ef1071 0x118436a8a270cd6) (w 0x14d44ab80ff127e 0x2de241cc31110ce 0xc445a1833103ba 0x1a944ef8b8c952f)) (q (w 0x230c2f184e30cf6 0x341c2c1857d087a 0xe945bb8b790d76 0x237c54b8a27073a) (w 0x3ba449a8651148a 0x3c433850f0e62 0x230e06d82ab117a 0x20e254bc27b0d1d))) (q (q (w 0x22f41a683e109f2 0x25da574c2ab001e 0x352c312893f0426 0x334c6a94b178b8a) (w 0x203458b893503ba 0x3bc3d188f70cfe 0xcc41998be1036e 0x46c0ca8b89144e)) (q (w 0x2ba42c58595105e 0x22f418880db1186 0x1e8e155800f10ce 0x127c34f8679144d) (w 0x17740f0843d09d2 0x1cc430585c11376 0x2d7c405449f8ca2 0x8f234fc4d309de)))) (q (q (q (w 0x41428c85170ae2 0x112c22988570a6e 0x3ba449a849f127e 0x219c4a384f90a1e) (w 0x253c06d87a3001e 0x414580400f8556 0x13e428c895d021a 0x1e8c00784bd128e)) (q (w 0x278206dc2ab069a 0x7bc45b480d89f2 0x1634406875f0696 0xee44a384f901b6) (w 0x3c1a684bd0f46 0x2bbc235400f8556 0x3c45040db88d2 0x3962007c2ab128e))) (q (q (w 0x2d4c41142ab8576 0xf8433580ff0236 0x3c06f834d06d2 0x215c55843698da2) (w 0x247c6df84530f47 0x143c57386171242 0x185e491800509f2 0x249c16889250699)) (q (w 0x21ec45883b90c2e 0x24a4007834d06d2 0x185e1ce826686d3 0x5ea406c23d01b5) (w 0x154c1b448a1855e 0xc4408d825e9187 0x24d427c892c84bf 0x230c00780df0ace))))) (q (q (q (q (w 0x1a9407f83ec925b 0x16bc387809f12ba 0xda40ca8aa70b4e 0x159c4968a270cf2) (w 0x16e21f6c8c310ce 0x1cc23545af8d3e 0xa9c304880b0886 0x1a9435c86c105ca)) (q (w 0x1f3c2d586570e22 0x19e4461888706d2 0x10a444383ed0b5e 0x289c1b48195126a) (w 0x230c4338567125a 0xfb42c882da87db 0x97c45e81cd128e 0xda406f8567032a))) (q (q (w 0x230c47a800f09f2 0x24fc3d18dbe87db 0x97c45e81cd07da 0x251c06f84f9032a) (w 0x3c1b4856711ea 0x22f21f6c8c3126a 0x16544ae810b1072 0x159c27c83ed105e)) (q (w 0xfb6461834d07c2 0x97a2d7c3b91249 0x165441c469f832a 0x16bc45e869f105e) (w 0x159c1b480df09f2 0x221c16883e1001e 0x1a7e4a7834d1186 0x263a1f6c8c307da)))) (q (q (q (w 0x1cc434f47a38342 0xfb6461836907da 0x289c68285a71711 0x237c542833316f2) (w 0x6544338311148a 0x114c16d89568b4f 0x24fc2d388bd10ae 0x13e4287894d093e)) (q (w 0x23d44a3800f01be 0x230c1b483ed10ce 0x17dc02789b485b7 0x162c4ab45a795a2) (w 0x2614513893f1712 0xc4408d8a850666 0x16bc45e469f90ce 0x253c16885670d3e))) (q (q (w 0x13e40ca834d05b6 0x221c1b4800f01be 0x127c1b142db9186 0xda427c850f0b2a) (w 0xb6c41783ed10ce 0x3b2a1b1c5671186 0x22f4188833306ee 0xd8c4a782d11302)) (q (w 0x221c00780df069a 0x159c46182db105e 0xd361d5896e85b7 0x3a1b1c26d0f19) (w 0x3e16d802f01d6 0x10f216dca270a25 0xc00743698932 0x1aec3648354801f))))))) (q (q (q (q (q (q (w 0x26ec1428d7a87db 0x46c1f642858b82 0x289c607826a893f 0x159e36087148a27) (w 0x2762208c1bf0821 0xa146be45af8dd6 0xd5a34fc60b0ca2 0x9aa35dc1b30362)) (q (w 0xef421847cf841e 0x230e0de8c769073 0x23d636a86bb1309 0x167c496c0970301) (w 0x15f42c1875c929b 0x101c478840c92bb 0x179c3b6813091e3 0x18c47941318412))) (q (q (w 0x9aa05ac615016a 0x1364346476d8552 0x34e39780d29303 0x1b7c2fc8a710c01) (w 0x53432c87170d82 0x764547414d8daa 0x106c47949858b82 0x19fc749498f883e)) (q (w 0x2786184832493b3 0x29c61bd838b0f21 0x163427f86e70ac1 0x11cc31e89808ac3) (w 0xe443c849819c8e 0x19bc4c04aa786fe 0x1e603c833e9303 0x28a61bb83e71451)))) (q (q (q (w 0x29a2558c3070649 0x19941d686090d92 0x14e44d289630886 0x14ca574c6d50a6a) (w 0x1c9c4b186651642 0x180e30189a495df 0x2202580c4e50eb9 0x220635c86c10dbe)) (q (w 0x359a58bc4d90d21 0x6fc47341998332 0x2c6e167822e91cf 0x83c590c0ff15d1) (w 0x6400e8418964b 0x121e21d8437090e 0x11bc236842511a1 0x2f2425a8c9691a3))) (q (q (w 0xd42595c539134a 0x122c2354b3380c6 0x14d41518962966f 0x39424d2cb2b134a) (w 0x284408682d10586 0x1aa595cda51b46 0x13fc29a406b89be 0xeec2994b538b1a)) (q (w 0x142c684ff134a 0x306c10f81fc8777 0x1dfc1c389250646 0xee418280050e96) (w 0x191476e4a119422 0x156c26c86930d22 0x4245e4455b8f6a 0x14044ea46458e9a))))) (q (q (q (q (w 0xf140f58a3693ab 0x2d8e048889896b3 0x47c08d8de51039 0xc941818dc301fe) (w 0xc043578838903b 0x11440e887b064a 0x248c49387eb070e 0x3c407b854f000a)) (q (w 0x4546dc481d81be 0x46c6f288229073 0xeb46cc4b6781fe 0x8246bf8c3b1006) (w 0x6f4036875296db 0x9b4113822d1de6 0xd6c0a4826b03d2 0x141c18c80dd12fe))) (q (q (w 0x3761d686d50186 0x1dc0488565067d 0xc5c54541498426 0x17e41ad87150e22) (w 0x2a2e070875292ff 0x6e40368ef30602 0xef41c38227045a 0x398404b817896df)) (q (w 0x25fc2bf85851306 0x845b781e906b6 0x200c06e81490fd6 0xfa40c2818d075a) (w 0x2db443d82d11782 0x2d9c1c38dc91046 0x248c42989270e8a 0x1b5400285290a9e)))) (q (q (q (w 0x19a06ec81d07c2 0x52622c860909a2 0xf4c411859515dd 0xd5c1a886c9075a) (w 0x3dc3f5481d8daa 0x109451c40f181e2 0x1b9c2e08d25123e 0x258c39286cd0d56)) (q (w 0xf4c41185951592 0xc641368355075a 0x1b54002886d0a0e 0x2074104887b1246) (w 0x8b4169880281ef 0x200a436c06900fa 0x21b409f819d153a 0x21ec0f480f70fd6))) (q (q (w 0x207410980f10412 0x2f242ad40f7924e 0x21ec40ec53509fe 0x2ba429a820916d2) (w 0x1fac2ca8c250042 0x47c08d81151046 0x249c46480f701fe 0x1406e854f1246)) (q (w 0x21b62a7889681ef 0x2b7c52440f781ee 0x260e3a98aa692ff 0xe1c50480e71655) (w 0x142f38da5020a 0x26047284a39924e 0x21ac48f8d930eae 0x28dc3af8847133a)))))) (q (q (q (q (q (w 0xc1449180050bce 0x35ca4c0c1b7008a 0x29262c6871f162e 0x26746c9886b123d) (w 0x29244ea88470ea6 0xf142018aa70576 0x4ec25e8981075a 0x26641828923000a)) (q (w 0x9d41bb8045158e 0x26f40db8a0906fe 0xa6c3c9486b81be 0x38ac3af89d50fae) (w 0x310c4238501020a 0x26f45048275060a 0x21ae43580f08faf 0x1f5c4c0c10d1839))) (q (q (w 0x141c29347d7860a 0x137c23787eb0842 0x4fc401806900fe 0x1d4c23d45079afe) (w 0x1d7c0f7852d153b 0x385464f81ff068e 0x310c0de87d70782 0x156a58bc305137a)) (q (w 0x5640b3874d0ac2 0x5661bf80e701c2 0x2cae4918005162e 0x2db61828981097a) (w 0xd1c392852d08f5 0x1d4c1e086e9193e 0x11ee1828981108e 0x275410fc21f1491)))) (q (q (q (w 0x6e423d8e2b0ebe 0x2f5450483230052 0x141c43d8b6d170f 0x208c1828923000a) (w 0x141e25e8ac71332 0x1a4c15d82910f85 0x137c5ab85cd0116 0x200c48f806900fe)) (q (w 0x35fc59d813f0e12 0x2c5c0db899d046e 0x1450489bd06ee 0x266441188531246) (w 0x260a045c00f158e 0x2b4236804d053a 0x4fc401806909be 0xc1449180051afe))) (q (q (w 0x21ec4c08158809b 0x140af8165009a 0x38407383051246 0x234427f8b72809b) (w 0x1a426f8b570b96 0x2cec09f8803123e 0x6dc49180051afe 0x21ec5ea847a82b3)) (q (w 0x384026832302b2 0x1614290808b01ce 0xc1449180050a0e 0x21ac56389991046) (w 0x2f42026c00f097a 0x23a440186ed137e 0x22e15d885305e6 0x566524871f152d))))) (q (q (q (q (w 0x207429c844d1ca1 0x1dc40ac416593aa 0x22a0acc3ad06ee 0x214c11b824507fe) (w 0x87e0dc821e8117 0xb9c04582f30a45 0x6dc10f899d048a 0x840b281590646)) (q (w 0x1fac1e283c103d2 0x44c09b83470692 0x3c25e804d01fe 0xc1449180050bce) (w 0x232456389991046 0x114595404d924e 0x1425e8b87097a 0x98443d83051246))) (q (q (w 0x23244cc886b009a 0x22c456388231472 0x3c2a78897124e 0x18e4473404d81ee) (w 0x22e6838711123e 0x224407bc0df17b1 0x31e473141598822 0xac21283bb1cee)) (q (w 0x224419486b50612 0x59600281bf17aa 0x89c6448a8b1955 0x214c491814d03d2) (w 0xc8c5cf8307050a 0x17740db84210652 0x170432889bb0c16 0x5b41c38165123e)))) (q (q (q (w 0x248c34180050bce 0x2d9c092887b0676 0x208a0a6c52910a6 0x247a0a6c14d1b92) (w 0xe1c6e48165031e 0x1a0c2f3814d0a42 0x49443d833b1246 0x536294885316ce)) (q (w 0x4ca0c7c793194d 0x1fc2099c61305ea 0x1c4c32c821f8762 0x2c943f843bb9592) (w 0xffe1fa83a31632 0x4543f580211349 0xffc1dd80ff023e 0x23245ce89990b2a))) (q (q (w 0x142f3814d1dfe 0x28420a6c8530d06 0xc1450483230052 0x36943af810d070e) (w 0x22c42f383bb8772 0x39c3a943ff829a 0x2a9c3eb850781c2 0xc144c0892306fe)) (q (w 0x19444dd452396b2 0x2f540db891f0b97 0x8dc43d85230646 0x208c1ff8eff1192) (w 0x5344588305158e 0x1342a78853000a 0x207a0a6c55110da 0xffe07f811b1bca))))))))) (q (q (q (q (q (q (q (q (w 0x1f32291c5ad0301 0x37c0d6813f00fe 0x20e46e18303064a 0x2f543138a46835b) (w 0x1c5c15780428b9b 0xd6c2fc83171132 0x2dba021c5c10daa 0x27622fcc227037a)) (q (w 0xd6c0218b631cf6 0x1ffc4a685f903d2 0x24140028529031a 0xffc36a83e11096) (w 0x24241d682d11126 0x23fc2e083bf103e 0x1ffa021c00f029a 0x25744a685f9831a))) (q (q (w 0x1dc601a85e28c4f 0x207c48086270085 0xeb41df85cd07e2 0x6b443b82d107d2) (w 0x1b5447f8909070e 0x3c0a6889307fe 0x1abc56081648087 0x160c434416597aa)) (q (w 0x182c34f89bb0bba 0x5944c389010b82 0x1a0c0928877070e 0x14a419d83ff0086) (w 0x212c48285e70de6 0x3c0a6889311fe 0x10c1dd88ac8087 0x3c0a688930bce)))) (q (q (q (w 0x137403880b08087 0x27240c387530106 0x394c08186e70f22 0x1c940ff866d0cde) (w 0x9b4393896313fa 0x207c1d683b10b2a 0x21dc20387ff1742 0x1451a8b3d1066)) (q (w 0x242439a884b120a 0x2a9a041c377001e 0x2d644c080b18a0e 0x207c11b8877162e) (w 0x20c4568305158e 0x224c4258905000a 0x20e00789090e6a 0x28d440f8ac71159))) (q (q (w 0x1cd4007884b02d2 0x2a2431c8aea824b 0x6fc48085c117a2 0x1ffc5d088e3036e) (w 0x242447f884b167a 0x27541e0841282cb 0x11ec28081050ebe 0x2f5419180290372)) (q (w 0x22b41828b591412 0x14484808302ca 0x23fc0928877120a 0x2c2041c00f1126) (w 0x26ec4804165920a 0x310c0c3c1b7130e 0x6b634186f3137a 0x5945ea81870645))))) (q (q (q (q (w 0xc145ac8981035a 0x20c3418b9d115a 0x10c462812510ee 0x23fc42580050de6) (w 0x10e007814d1126 0x27a40ca8dc9103d 0x53447f88930086 0xff43534043801e)) (q (w 0x364a041cb190e1e 0x182c142412581ce 0x1b2c1a941658ca2 0x3dc52941878d7a) (w 0x6b6039846c81ef 0xcc20ffce3d1469 0x14942f14285839e 0xff60c98b608777))) (q (q (w 0xf7e12d825d07bd 0xffe0c980f916a1 0x121a209c5210bb9 0xb0668382c10dd6) (w 0x1c4a26ec96b0c09 0x141e19c86c517d2 0x21ec48f81831241 0x1b0c0454183912e)) (q (w 0x1084529408b82b2 0x1c6436186390a4e 0x37c04583770e2a 0x112c0d6408b8822) (w 0x1a9426984e71006 0x15fc2c28e610cf6 0x22c407f8f0c835b 0x112c2ca8eb90a72)))) (q (q (q (w 0x24ec4cc840a8a43 0x39a435c85211046 0x2bcc1d186511a0e 0x214c0b289210736) (w 0x2c645798921035a 0x21ec429839b02ca 0x351c49041ad8ca2 0x200c269860b00e6)) (q (w 0x19940ce86a50d42 0xeb44cc85950e52 0x24cc36f8405081a 0x214c43d81ad1686) (w 0x37c6f941ad8ca2 0x1334352439b8a4e 0x1c0a121c4e30486 0x1bcc07c83fd1c62))) (q (q (w 0xcca1fec853063a 0x2d0c362852181f2 0x139c40145258742 0xaec16786a50c4f) (w 0x70421685d28d3f 0x7fc56388b08ba7 0x225c42982371046 0x7fc58c876883ff)) (q (w 0x357c45841ff90a6 0x7fe1fb81fe8d4f 0x12ec15c84c50105 0xbd451a82010762) (w 0x3984353867b04b6 0x8dc41185850afe 0x2c9c5c8408390a6 0x1b142ca844b0a72)))))) (q (q (q (q (q (w 0x4cc38989210d72 0x14a46af88b10b4a 0x103442982371046 0x214c0418b1905ea) (w 0x16147304083923e 0x36bc13541338afe 0x1b04376848d1942 0x182215cc6190ca2)) (q (w 0x12ee33e821108b2 0x200a2d2cb3d09e9 0x2aec620470f80e6 0x316c5ea8c61084a) (w 0x2e72394c5bd037e 0x196435247698342 0x23ac35a8b4a903b 0x388c28948338216))) (q (q (w 0x112c57f876e90d3 0x195c3ae476f83e2 0xb8c58c486b8e32 0x22661e0879090db) (w 0x2e72468cc790ea5 0x19c4394496b833a 0x255c70f86b509fe 0x11cc0a087289307)) (q (w 0x124c21681418b1a 0x60c62d8ed11306 0x4cc02184ab1242 0x2384491887b0116) (w 0x247c18e86830de6 0x60e1728a9a8117 0x32c067472984b6 0x33e3228bc9018a)))) (q (q (q (w 0x22c44b83fd1191 0x19165388e6487fb 0xed44d2c2bd07dd 0x64412f46458c8a) (w 0x1c4762425f81f2 0x19d43ee874b0f12 0x1c9c2528e77053e 0xee44ea810d12c6)) (q (w 0x1f7663a83f91432 0xc445df83770a41 0x27660398b1a937f 0x97c6e28803036e) (w 0x208c4fec31110f6 0x284250cc9bf1423 0x1f744588a190312 0x1f7643d892311c2))) (q (q (w 0x7ac5068a87044d 0x32ac6d1837714e2 0x11bc345822e9423 0x1d4c0e080710baa) (w 0x1a2e3d88425173e 0x1f8c5088253189d 0xee43af80f90d16 0x164449188e107f2)) (q (w 0x27f4458468b8b1a 0x1f742ca88230d16 0x1bcc1fe887b112e 0x22e48f808b0d06) (w 0x2a6a1fec3bd1349 0x5e205ec0bd0516 0x5e61d389ed06d6 0x139c3f6814b0301))))) (q (q (q (q (w 0x149a0a5c4c50982 0x6b2197cbb9065e 0x9aa0d6c08b0a4a 0x2fc13f82e585ca) (w 0x1cc40180970322 0x11a423584d300d2 0x108424388230896 0x594490839b1582)) (q (w 0x232443d8853063a 0x1bb436f86c3035a 0xe6e0458d070dd6 0xeb40a58cdd1005) (w 0x368c1f48185031a 0x2b04411869f07e2 0x25e421d84870cf6 0x225c7118a27065e))) (q (q (w 0x1b0c36f86eb0736 0x214c04586511a0e 0xddc0d688c910f6 0x13440c880bc8297) (w 0x1a7c41188030986 0x2f045df82bb059e 0x9fc0bc432f86ee 0x139c04b811b017a)) (q (w 0x6340c488031046 0x346c458832f030a 0x194444b81651242 0x1ca20bcc8c910f6) (w 0x6140c6880309ce 0x1004411809f07e2 0x5e4513867b0d3e 0xddc0a585850266)))) (q (q (q (w 0x21ec429808b0ca2 0x18c20a5c1ad1192 0x112c70e85f70d66 0x1a7c33286771242) (w 0xef4773417987e2 0x391c236846b0766 0x1994034844b0e46 0x182c35280bf1242)) (q (w 0x9ac1368ddf05e2 0x208c27380970e52 0x6140c681891006 0x2384328838702f2) (w 0x5e625588531246 0xee4458824f06b5 0x139c0c1432f875a 0xfbc0c2818d1006))) (q (q (w 0x208c0f4809f065e 0x19ec34f8ac1044e 0x6dc0f081dd04d6 0x4cc0bc88970776) (w 0x1b0436286df0b0a 0x2d0c4d489c50d72 0x21ec0d688c90296 0x22e045865110a6)) (q (w 0xbf207bc0f70821 0xb840d3414b84fe 0x60e36f8c7c82f3 0x69e56e86ad149d) (w 0x2b740d6c6ad12ad 0xbf61098a6885c3 0xec456e8b391241 0xc1c31f88b11c96))))))) (q (q (q (q (q (q (w 0x124c18186af060a 0x23844488bd511ce 0xcbe14988531246 0x60e56e81831621) (w 0x2c4431c86231329 0x5e21cdc6d90bce 0x5e62ca89dd075a 0x208c49d81970815)) (q (w 0xaec169880302f2 0x534490839b02f3 0xe8444b832f123e 0xddc1d188531632) (w 0x65e43d808b124e 0x38407381f30ead 0x30140dc8755044e 0x391c348848f08e6))) (q (q (w 0x5e41d3c6671622 0x4cc255814d1242 0x2c6444b832f032e 0x238437983a30742) (w 0x249c43d88531246 0x17320bcc3770116 0x97c44b81590d7a 0xfa445883ad0236)) (q (w 0x62440188231b46 0xb4448f83f1031a 0x16441d3415990f6 0x24820c1c6f30306) (w 0x368c458818301ba 0x248c47086d9112e 0x5642e2887b05a2 0x249c1bb81791192)))) (q (q (q (w 0xb8449040dd8116 0x604230858b02b3 0x200c04a81838236 0xefc0c2818d1046) (w 0xfa41f888b1075a 0x214c06e8a271b46 0x5e446482d106ee 0x37643d808b124e)) (q (w 0x39ec260814b0179 0xeb408d825f0302 0x25c6d183e91162 0x6340c488031046) (w 0xb441bb83f1030a 0x2f643d89271192 0xe9c0a5c14d1241 0x23843798897032f))) (q (q (w 0x249c46482d11246 0x2f42e284ab10f6 0x5e406e85850266 0x25c0c140bd8116) (w 0x6140c688231006 0xfc445883ad077e 0x2f45138da307d2 0x232416880dd0266)) (q (w 0x21ec429837702f2 0x208a05ec08b124e 0x6340c488031822 0x148444b40dd830a) (w 0x18e436186c501ee 0x2f443d87190e2a 0x28840a540f7923e 0x18fc18383090056))))) (q (q (q (q (w 0x239c5ea88910652 0x291c18e892311c2 0x391c56d4179837e 0x52c33385bd03da) (w 0x2384523817906fe 0x60e0df831d0956 0xaec16988551005 0x60e464818304bf)) (q (w 0xcbe07c85070a41 0x1b0435c86250c01 0x60c19788968823 0x247c07b85850266) (w 0x2f4045892710f6 0x200c65e88228307 0xaec1698595075a 0x199c1cd8add0e46))) (q (q (w 0x197436f814d1242 0x249c43d87190e2a 0xe9a197c0bd0116 0x12ac0a6892104be) (w 0x1bcc18e832f0266 0x249c43d892311c2 0x5362e280bd0116 0x1fac25d8b111241)) (q (w 0x3cc07d85131cc2 0x197432d86b90dd6 0x1c542b38c950c72 0x397207dc8530e32) (w 0x1bcc07c83ff1c62 0x534464889710a6 0x5e20a6c8c90306 0x249c0a682d1070e)))) (q (q (q (w 0x3720bcc08b10f6 0x157c141828f09a6 0x37649386390cbe 0x199411381e90821) (w 0x1b7c19b8723036e 0x3e406e87130d8a 0xee45fc83ef1242 0x247c43d892705a2)) (q (w 0x197c1448a6a81bb 0x8e07c80228307 0x1ae436f8ac11046 0x37445881830e26) (w 0x225c07b85850266 0x214c36c891f02f2 0x376045814d017a 0xb4431c8b110295))) (q (q (w 0xc7443d8927029a 0x12ac0cb40f78116 0xc7407b87190266 0x2f449188e10de6) (w 0x22c493814d05a2 0x3de06e85c510f6 0x15840a5c4d91391 0xfbc1c5837b02aa)) (q (w 0x12ac49188e107d2 0xee416888a70abe 0x3e406341798c72 0x6020bcc179018f) (w 0x200c5ef809f0226 0x1a4411858b08fa 0x26bc25d8185031a 0x24841f7822f1582)))))) (q (q (q (q (q (w 0x31c1dc88531a36 0x7740f0826b011e 0x1b7c37683bb036e 0x1c4c35c86c10d8a) (w 0x15b42c2813302f2 0x214c07b889701f6 0x249c0a682d1017a 0x27e06e887b0116)) (q (w 0x149a05ecb2f0e2d 0x1b143658717182e 0x3761d085210672 0x4fa07bc25d1749) (w 0x11444c940fb80ee 0x254394414d8cd2 0xe2c16283f082f3 0x1c8415186748307))) (q (q (w 0xf4c07b87f0832f 0x17942e0862281ef 0x108431c81b70bc6 0x1cc5af8693045e) (w 0x2bdc29c425f85a6 0xcbe4ab844b0d62 0x2821cdc7331b3d 0x12021d3c0810c1e)) (q (w 0x9c21a43bb820a 0x1e221ffc46d08d2 0x14043264411875e 0x1d603a875b0e96) (w 0x1186221853109b9 0x11a4236802700e9 0x9e002844b0a7e 0x17da03ac38707d5)))) (q (q (q (w 0x161427944818886 0x25ac35084c30582 0x194417a87330736 0x17a2160c68310ca) (w 0x1b04726871701be 0xe6e2ee85e5036e 0xf3642183cd1049 0x22e77f854f0115)) (q (w 0x248443d8d1b1161 0x502045c08b0a9e 0x23844c1842d0b22 0x31842498ed11246) (w 0x1a0c3798c5b037e 0x2b042ca81ac8283 0x259c28089b4835b 0x30c3f5449392ae))) (q (q (w 0x1c7c0c085a70122 0x30e2c58823075a 0xaec1118b130d45 0x200c24980c307d2) (w 0x11ac269807100e6 0x108421d8b9f08d2 0x19441cd81ad0896 0x5f2061c141123e)) (q (w 0x254669826b06d6 0xa2e06080bf0516 0x1cc24988030b16 0x2e7c235806900e2) (w 0x208c22588530676 0xc8c0de89b48737 0x1ad4358850118ba 0x356a249c95712ce))))) (q (q (q (q (w 0x1ea42708435059e 0x122c3cd87b50f7e 0xa2c40144c388da 0xe6c261806900e6) (w 0x3c061869d0d36 0x214c49188e10d06 0x2d9c411844b0282 0x124c2c685910b16)) (q (w 0xcec77f81ad06ee 0xfc416788028517 0xddc14581850322 0xa2e77f81ad1046) (w 0x25c13580891cc1 0x200c06080bf012a 0xe6e429806900e6 0xe6a261c4c308d5))) (q (q (w 0x644061869d0d36 0x163426180731006 0x1a0c00784930b22 0x112c0a0892311c2) (w 0xe1c77f81ad1046 0xa2c38b86ed0dd6 0x50448f86510676 0x3bfc44b8b6710f6)) (q (w 0xbc466940c3813e 0x25c05f828b8302 0x1cc401819109ce 0x162c2c684c300d2) (w 0x4cc25583870926 0x1a0c0078b670186 0x214c49188e10676 0x208c225887b0282)))) (q (q (q (w 0x27c77f8897035a 0x17646ba86a28187 0x149c15382b10842 0x334c3868a2706a2) (w 0x2a1419986510d7a 0x37145b389fd0046 0x3bfc188885301f2 0x112c0d68823013e)) (q (w 0x30e061809f1dfe 0x24820a0c75314e1 0x22e2a7808b0186 0x2b442fb80ff1a79) (w 0x225c3b788b107a6 0x199c464844b10f6 0x30e17085951046 0x31a1cdc917123d))) (q (q (w 0x199c06183a1160a 0x2fcc225887b1192 0x22c490809f124e 0x7fa045c54f0db2) (w 0x20e4648eff0106 0x20c061c39b124d 0x1ada0ffc54f0116 0x387c28f871b0a5a)) (q (w 0x61403a439b8b7a 0x124e6068b4a80eb 0x2e4424983410735 0x123c62043418772) (w 0xd921cdcc6908d2 0xc1c19283eb02a6 0x10943d88afb17ae 0x147c2c6871b0736)))))))) (q (q (q (q (q (q (w 0x30ec3f983ad04da 0x208c14f867103d2 0x112c0d68e1f1722 0x1bcc45888531246) (w 0xe6e48f83410d06 0x27940d683d91045 0xe6c44b80f905b6 0x214c1a088b116ce)) (q (w 0x7fc002886f123e 0x33920ffc91f0116 0x24c43c687530776 0x153c0ff4341875e) (w 0x279407982da83ff 0x265c676824f0fd6 0xf643fc40f390a6 0x17da079c85301e6))) (q (q (w 0x199c127cad10686 0x208c11b8733124e 0xb021cdc853078e 0x2ec441142c18c32) (w 0x17dc2ca80ff03d2 0x249c33382e115a2 0x249a160c44b0582 0x8dc399842590c2)) (q (w 0x22c46af839b1046 0x214c464844b0582 0xb062a781ff0116 0x9ac64183170355) (w 0x3c441a848d0bba 0x6ae4e8849f13ca 0xeb41dc88b116ce 0xe6e328861910a6)))) (q (q (q (w 0x14fc3af838716f9 0xe6c2e2821d060a 0x6aa1cdc1ad1046 0x6ae328861910a6) (w 0x74c2108d6d0499 0xf5c6698ca111da 0xe6c4588b670356 0x208c22588530c32)) (q (w 0xee445841ab835a 0x1aac0f4896f1456 0x36a470e85f71006 0x208c0d589270cce) (w 0x22c429844b035a 0x153c160800503fe 0xb061dc853a8357 0x2324483839b8cce))) (q (q (w 0x22241fb80f9124e 0x7fc0d585c5112e 0x2482045c54f0116 0x132045c08b0a9e) (w 0x1ccc04586d9063a 0x3e406e41ab813e 0x5fa06ec1ab112e 0x335449d84c70996)) (q (w 0x2720bfc00d03b6 0x5fc3f584591b0a 0x18946af88231332 0xc540a888530db2) (w 0x185c19c89b70d92 0x3e46e585211cba 0x4cc38681ab112e 0x22c37980dd0afe))))) (q (q (q (q (w 0x376464809f0e66 0x1b6404183f70099 0x13606e88c90116 0x1f72041c0430115) (w 0x1bcc43d891f0d16 0x1b6404f87450d06 0x376026808307c2 0x5464118189137d)) (q (w 0x22c436a80830046 0x134429808b01ba 0xecc1bd83ea81bb 0x1c2c6c08a2682ff) (w 0x283467c83468357 0xccc3c683030f02 0xfac1f7837704e2 0x1faa0bfc3b902fe))) (q (q (w 0xb74122811303aa 0x98440180811afe 0x8140bf8185031a 0x179c07c82db0526) (w 0x87442989230116 0x542089c6371046 0x13408988b101e6 0xfa2026c08301ba)) (q (w 0x153c02640dd877a 0x289c5cb8512809b 0x82436a8d9681e7 0x1b2c2ed87168227) (w 0xe8429083390d8a 0x9ac25d87ea82a3 0xc5418981dd03c2 0x170429089b70672)))) (q (q (q (w 0x22c0a8813310a6 0x20c46483a1009a 0x2da0a8c08301f2 0x6ac04a84d3165a) (w 0x200c0c880bd144e 0x21ec42982bb059e 0x7ac0388140817b 0x89c11783e90283)) (q (w 0x10844bc8b9f017a 0x1774411875f036e 0x357c1dc8ded0bbe 0x1342e0860b0ca2) (w 0x27c49188e10116 0x1b643a2887b0106 0x2f60a883e1013e 0x2a4c5bb811f0839))) (q (q (w 0xc443828a270d9a 0x22c40638a450daa 0x2f4063c8530b82 0x22c026809f0106) (w 0x89c0a0822e817b 0x189c35141419b46 0x2e7c0a082bb059e 0x17740db875f0842)) (q (w 0x182c33b89bb0772 0x1d1449188e10b82 0x31c05e81330e12 0x27c045804d0db2) (w 0x21ec0a883e10106 0x1faa04fc08301f2 0x20c30380a100f6 0x13404f860f130a)))))) (q (q (q (q (w 0x2f52026c54f0116 0x1e52041ce670162 0x2352045c2d90ea2 0x134494409f8a9a) (w 0xc8a050c54f0aa2 0x1dfc0e3878906f2 0x4346bc81fd1ca2 0xc1451b875f068e)) (q (w 0x31e0df8d48817b 0x17ca099c5491245 0x2eb20a0c62d0c56 0x4cc48a41518cee) (w 0x5fe27b85408267 0x3b620d5ca130a2d 0x15cc3da41fd83d6 0xd920ffc0050e9a))) (q (q (w 0x1cdc4a84145828a 0xbc413542db9256 0x25c0bd8e1306de 0x67c2718969129a) (w 0x14f457a845e85bb 0x180430283570cee 0x17fc032821487af 0xe6457942158c02)) (q (w 0x2ed453e8ab508b3 0x231402688c6893f 0x130e5df88208977 0x11e423f87690b49) (w 0x153c56388fc898f 0x11ec4c344dd8a92 0x207c11b899d17aa 0xc8c07380e109ba)))) (q (w 0x1c5438883771412 0x224c26388ad060a 0x27a446285b9139e 0x212c48280050de6) (w 0x153c47e86eb0afa 0x2378a92 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,8120885333),(2,67),(4,262474118076966323544475885574),(5,6678387956154769383516),(7,16979255381),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,100616253898804),(17,9076757451603191283871),(19,3800421136335905292304),(23,92914571714612),(24,8560104494653659848837),(25,8412530547011919970441),(27,67077793480751),(30,8264965571930925563934),(33,139103724535895),(37,74357498236005668575559814),(38,139102516093015),(47,549705528586604144961552375943),(48,8080457625188819001499),(53,62127104729095),(58,88515048620085),(60,59848063818106017361830023),(65,262473816140654823666065154054),(66,46733606707253),(69,277330607474187983474303238160),(70,51132458647620),(78,999912927468445831),(79,1013427027032604736),(80,16980287575),(81,6752183931401853780031),(85,75564874335441879278280851),(88,32038969464754120205443078),(89,279808000370424893023302664236),(90,75264155684703895750516887),(94,144296673280162957671179105701973771796520),(97,1080989269927714903),(99,454917444138868777),(100,8191223664072585445535),(103,14647138180723542056964),(105,1139547610426122409),(108,100067639189659),(109,18777495598732707489532599266479063046),(110,35738154827823),(120,123159597719686),(121,77380587498728999716429986),(123,571986635757442112378788561041),(125,720658413684662407),(126,116560313360519),(135,42540427909024748703827352296633925776),(137,1040435979809628329),(139,118209647952019),(146,55528894382085),(149,8560320698771720159240),(152,9187518997881305768086),(153,876630),(160,7181492262),(161,43985162919943),(162,4501284810151336230943),(163,74357793388417197140197542),(164,609136323133350497794323972231),(165,2292174755704786923710474099212332),(166,508963389520404559),(168,74357830281905344760897734),(172,1035951067181596759),(174,1085497268072390852),(178,76473450461726243993059496),(180,9335065917327406284959),(181,67074571862063),(188,72845455396146612939251857),(191,9076798001593164415059),(193,35737148137504),(195,116011228913830),(199,277332120402588641210264829996),(203,110621214004751794283593791),(204,76473450434700800018342033),(210,1182075622925584638699248678375628351238979588),(211,824220861128753239),(212,1824030971037630470),(213,414377898989232148),(214,56630687834143),(228,10773132750418941878293),(229,10773348923201055662084),(230,47834259185671),(241,810742502202318980),(242,1026915284316102788),(243,1026919682631049348),(253,67074370428967),(254,2150098843603716459575852614696964),(255,309517049787010576661472133124),(266,609138438975003871658447847592),(267,1035927981531660455),(268,1035923583082487942),(269,1035927981531652230),(271,8523265057398753345686),(280,906208985126926689974234890300),(283,77380587521269540860887104),(284,77380144857966263972266129),(286,32039855016569794759639046),(289,5192923329041194539364670300881056),(295,4058747614811174461495),(299,7010586989207562256392),(300,1806001728584532012),(303,614090803484090946724596883473),(304,761196308627357831),(306,51131653275669),(307,1026924081684324520),(308,292763115588943889),(309,102266259734690),(315,62129655119919),(322,846776247694762153),(325,40047496521092156665494175178307018894),(334,30239925592079),(336,9445818439364976648352),(341,761198506106298407),(343,74357461319992923332534415),(348,633901773933556344464017268898),(352,4169459613248057253943),(355,101552757571491347288137769),(365,1157563659410440304),(366,4888617854600751663623987992338568),(368,62129319952471),(370,8892168410377017901201),(381,463909248888660009),(382,1040435979809603719),(384,262463237818372264576912883718),(391,8560320698774942154901),(397,837769598330101906),(399,262474119626695511910847709250),(405,8892371081156141301896),(407,10847149437785720930344),(415,59847953106111429574983815),(416,1182079706313987707294388824990926874981056516),(422,508967237945114662),(424,104465886920854),(428,1107989974220185750),(433,1783520567308533806),(436,116562259910788),(441,140754200363191),(442,26391030841351),(461,508963388580700215),(467,9335092958717185171601),(469,67627347927078),(472,869299743725289634),(477,14647106643980540108804),(486,70126220802705890685010056),(491,609139345669368582630396018854),(493,62129319952422),(495,105015575683230),(497,633893309312749000191349375135),(502,124807321936022),(505,563012082741321776),(507,1008923427472842921),(508,463926292795285545),(510,35737282355232),(511,11953940565911384195142),(512,4362469407),(519,1031424932129874068),(520,118780872779649556926545964),(521,8707908163813708112085),(523,869277201387814942),(524,887298196832829572),(525,896305396087570564),(526,950348591616016516),(527,124804368744580),(530,1080987062784155710),(535,463926292661289037),(536,67077793103919),(537,7084410011351044702356),(538,11953940565911115702276),(542,116561924366468),(543,110016824881920224040419396),(544,423386197419933718),(546,761166616981053505),(553,463918595878346759),(554,12027736550504854511622),(556,8892199942172083364002),(558,126458200178887),(559,117661570228358),(560,4990047236500343779694526687797298),(569,15053020595190753755202),(571,923326993851793540),(573,153825244147664717502069400768077677871108),(574,932334193106534532),(576,109408789782566),(577,986377388634980484),(578,19647332235249081842475045),(579,1031444175731146949),(582,9335097462319832473769),(585,463918594536169494),(589,77380587633869427754893521),(591,633898146196650609570183643295),(594,51681207705638),(603,4058707082415199346758),(605,9335016377178527531072),(606,7584014415),(609,7895918079572175192096),(641,563012082741026871),(646,981902380739747986),(656,117110606307506),(657,77681785800844994575253646),(671,56630687752199),(685,980482667179540401472563265577),(686,56631426015279),(687,508966136890007593),(688,50583642497050),(690,554661822473859659052858130574),(691,1153060608063275196),(692,139105066508434),(693,9335052421375286984858),(695,2535563671855448907461402672087084),(708,2535581007851702181243768159764486),(724,1085493419445690537),(727,77380587588826833874542796),(729,1157563659344150641),(731,8412674664949647474820),(735,62127776063527),(737,74357830281905344559308966),(739,68726255444053),(741,1139543212379906212),(745,55531914207237),(757,4095641109555126394930),(758,9076622342513583374484),(764,954842291477422113),(769,70126220356796744439488534),(771,125906229469331),(779,1139536062601142440),(791,270245118056177705),(793,19647332235249081842548777),(794,1744450652739608897727085804568580),(795,47833118335007),(802,14905446628855638204448),(805,13429734148748914294828),(807,13429788191944442740780),(816,1135039063399170220),(817,633901471333153050184327233708),(821,9076662876011016405140),(826,13503521126143398363182),(831,131957436039342),(832,596758434119235748101247860910),(834,135802303979653),(851,123157516836895),(861,135252212474006),(877,309519165997544756919495245870),(881,68726725271643),(882,563003834994483255),(887,9076816018191838306482),(888,138555311210682),(890,12148039828),(895,130300517253180),(896,72846082535909922618753184),(897,8265010621122144026676),(903,123154966323209),(910,16913473660),(917,9335174030110769184956),(931,1751936540138848260),(932,391848905400434719),(933,1769950938648330244),(934,1787965337157812228),(935,414377898519330836),(936,1751958533056086060),(937,1823994134176776196),(938,29140078370836),(939,1842008532686258180),(940,7748447747163028619411),(942,981901280825409620),(943,47832917008403),(944,3186967),(946,3252503),(947,90716622331989),(948,9335137992515241042082),(949,3350807),(950,860289795288826018),(952,8707894651361397121157),(954,3219749),(955,3252517),(956,83020040822866),(958,3350821),(960,3252519),(961,35738154827793),(963,3350823),(964,1769972931565568044),(965,562997787479253047),(966,1783483730447679532),(967,14352044320389790793794),(968,1819512527466643500),(969,1842030525603495980),(973,14499618272979467206722),(974,16711975012),(977,77380587534781987266404520),(978,463906499438485545),(980,3252549),(981,247613398103503846055725809668),(984,14942340130748496445506),(985,14942268070955837972498),(986,14610298737421724516418),(987,218259904036963),(988,224307217989731),(989,9150404802561591402581),(992,3318097),(993,7121289985950399873183),(994,756685010740740136),(995,12950091770787864870978),(996,1026900988382969956),(998,954843394345042004),(999,8523233532201361793186),(1000,1134987379439861884),(1001,1080944183911415920),(1003,262469584900308693211339366420),(1008,963850593599782998),(1011,819735405523927094),(1012,1035908187637710950),(1013,123155101302916),(1015,4990062092083231716643599101255849),(1016,1040435979809554582),(1018,1116992773749923925),(1021,55531042119757),(1022,810728206269186100),(1026,815244450481340432),(1027,98417364082708),(1028,855784545655709831),(1030,18777495598734823404873837246142365702),(1031,1031430430090764457),(1032,76473450434699699634307231),(1033,9445746381770133381279),(1034,418881500093120573),(1037,99515802632276),(1038,77380587593335930254393517),(1045,50583239294981),(1049,463918594737496095),(1051,62870599741582824055120008),(1052,127005875314835),(1053,8781695141208258961583),(1055,846776242526715989),(1056,9335065917328211648672),(1058,131957436039345),(1059,2150098843603716500108249126813702),(1060,35737684967444),(1062,563012082606809141),(1064,623994323909329235074583462020),(1067,56630687973455),(1068,77380586962747861326274601),(1069,59928551669828),(1070,77380144848956866029813934),(1071,70126147164364328347664516),(1072,62129319895102),(1073,7084401001952498221200),(1076,77380587593326032837787810),(1077,5192923329040604212024716090114132),(1078,9335137974922786513058),(1080,16711598134),(1081,16712073328),(1082,792729753027379335),(1086,5192923324203904674261184871137439),(1087,71335183677954199131553924),(1088,1130531065322324030),(1089,55531042136100),(1090,123154966519841),(1092,1139543212245295273),(1093,1153027619761283231),(1094,8560320691076750287017),(1095,5132071149981424160061994871103650),(1096,454900949786730537),(1100,14905446627756126617644),(1101,1008912432222363678),(1102,633901773564567401644704571412),(1103,869299194305052831),(1104,40878446666620607663635176546347729046),(1106,2039971),(1108,1491011),(1109,119989023840511190087385094),(1114,42540427911505465924779328036943560866),(1115,262470492295757778017409187846),(1116,51131653275696),(1120,5192871331931180512407868379775136),(1121,727939572700690847966047551493),(1128,1002757728983297929059017834500),(1133,1008893186338906177),(1135,1116993323036344440),(1137,26391030824977),(1140,869296994543542434),(1141,391848905400533023),(1143,8560329705973257527462),(1144,77380587498735597725696160),(1145,8560329705973257527465),(1146,1040432130780553366),(1147,1116972980930379896),(1149,77380144857964065217847501),(1163,62129320009815),(1170,35738289045525),(1174,67103020796430335752716433),(1176,14905446628856175190060),(1177,633901773564567400001813487778),(1180,74356280534697629862477956),(1181,869299742987010207),(1186,1035927981732978822),(1188,963883583311110295),(1194,35738154885151),(1195,56631157776466),(1196,8389378110),(1197,68725785419807),(1198,9335065932723455115348),(1199,68725181653069),(1200,563012082606972964),(1201,6308913214),(1202,463909248217432086),(1203,56631157776406),(1205,9335137974922383736977),(1206,1071984270166614182),(1207,67077793439806),(1208,277331515939669825596911108140),(1209,51682885394454),(1210,34088551882774),(1211,8781695141205171814550),(1213,8389361724),(1214,954846142989500446),(1215,8855301951524279926928),(1216,391843407506776071),(1219,8744711522236567945300),(1220,9076653868811560468639),(1221,141303955292224),(1222,1153060609405583580),(1223,574474000446768720772995268740),(1224,623994323909329235074650570885),(1225,60480052568134),(1228,12953329694),(1229,14295564328),(1230,11274977320),(1231,1153058409173934249),(1232,968378385771675798),(1233,8389509214),(1235,1107986125593690175),(1236,9445872508951535780027),(1237,8389509182),(1238,13429788191944442880044),(1239,67076518060087),(1240,68725785501751),(1241,1107986125593821331),(1242,1992383480595044417540),(1243,135802303979668),(1244,212945636062480596847296561156),(1245,1085497268072390820),(1246,30240126828564),(1248,1139548157295566941),(1249,1116974629257904180),(1250,9445872508951536042172),(1251,1080945831702069300),(1252,262470492037476332793191841836),(1253,562985691240636464),(1254,117110606307475),(1256,104465886945415),(1257,127555161366691),(1258,51682885427219),(1259,59848580340445931772117127),(1260,35736879661073),(1261,98411995471925),(1262,62129319952446),(1263,105015844151461),(1264,32988905766931),(1265,8781695141206178586793),(1266,855784546259771542),(1267,168798831569560897371252786711065411289129),(1268,116559037759552),(1269,117658549403712),(1271,1153060607593250925),(1272,97309530816520),(1273,116010759012502),(1274,6308741171),(1275,382843355748802580),(1276,62129319575569),(1277,8560158544446727987336),(1279,83021986971678),(1280,968374537145335958),(1281,14429905059),(1282,591805161882311353947127013526),(1283,35738154885152),(1284,32989040254996),(1285,8389492796),(1286,35737819299878),(1287,869298093920936096),(1290,13540387581146570522690),(1291,2271904730338006202848682145497134),(1293,100616455315519),(1294,35737349390367),(1295,32039670540121858879045636),(1296,2150190453584585897409895756611588),(1297,76171182117838041390874820),(1298,76171182140357687318487176),(1299,1139514621721690274),(1300,626473225859204676597299257377),(1302,32989040255012),(1303,100617461989524),(1304,55531511914578),(1305,9335097462319832735908),(1306,77380587377132908953485472),(1307,34088551882790),(1309,549703412597448901392638066830),(1310,486444290798026772),(1311,486444291267928132),(1312,35738154770449),(1313,869298644079460514),(1314,125906363785349),(1317,8389492828),(1318,9335160511064878760114),(1320,8389255239),(1322,50583239688243),(1323,14942245543610643791878),(1324,9445602264932790042685),(1325,563017031214440493),(1326,4612235519708495314993),(1327,130306959974522),(1328,55531042029576),(1329,837766848812695697),(1330,62129319927895),(1331,563017029805252677),(1332,1040435979809603750),(1333,103366375415972),(1334,8892375605650314944687),(1335,1040433780048076967),(1336,1819512527936528430),(1337,7121289985949594239086),(1338,1031427681043259565),(1339,262473513614020486333089488900),(1340,563009333223923732),(1341,67627213692996),(1342,77380144655277888233537695),(1343,563000536661000252),(1344,55531042111558),(1345,103366375415941),(1346,99517749108884),(1350,68725315878991),(1351,8560320698775009263749),(1352,47833453846550),(1353,9224480046622218576019),(1354,7674566190327676371077),(1355,508967235126427693),(1356,1116993323036246046),(1357,62871669684270893737582734),(1358,18777597035544664911038528446848352260),(1359,83016819294246),(1360,7121280977100065587333),(1361,68725181423666),(1362,1116979577060319319),(1363,1819512527668027438),(1364,9187302803108221173919),(1365,77380144655275140729553056),(1366,563017031214342189),(1367,68725584339004),(1368,32989308690452),(1369,279807395833728110513388732462),(1370,77379554359460933129224351),(1371,9298023809293577765012),(1372,138551351550127),(1373,55531914371117),(1374,62128715710511),(1375,1044961022799618212),(1376,67076048298015),(1377,1121500773102272671),(1378,8389304373),(1379,47832447229983),(1380,138000991436894),(1381,68725315903508),(1382,68725315903541),(1383,10847144930335655264275),(1384,495452589698629654),(1385,9445602259984048185489),(1386,7382458423),(1387,1153060604975915181),(1388,68725181661204),(1390,67077793439838),(1391,105565935476894),(1392,1121523316177813670),(1393,1135012672032972972),(1394,55531041751060),(1395,139104932995303),(1396,8523220012051395698710),(1398,9445872513896586518693),(1399,74357461319966529617059902),(1400,60480052568102),(1401,1085473625552068770),(1402,1107994922022486151),(1404,131957435981998),(1405,33551491928950896100589612),(1406,8389304380),(1408,68010121088617062100770900),(1409,69521019978091384634785926),(1410,495452588557656105),(1411,508963388580618281),(1412,62129320009766),(1413,9445818460806795092077),(1414,68725315657759),(1415,62129320009798),(1416,62129655570480),(1418,62129319755838),(1420,1139516821281816738),(1422,563017030409134125),(1423,563017031214735420),(1424,8523220012055220961367),(1425,563012082606833700),(1428,77380329122715877623849120),(1432,77380587354613805667205188),(1433,896320791733649543),(1434,68725181661252),(1435,44535388880904),(1436,1040435979809603759),(1438,9335065917328345809041),(1439,103366240837765),(1440,103366240018453),(1441,9445872513900143747260),(1442,119861063303372),(1443,1080990368634101844),(1444,68725315715103),(1445,56630687973398),(1446,81922005573714),(1447,9076843046387410083975),(1448,77380587377131808972079252),(1449,6107619350),(1450,124807187701924),(1451,62126970511368),(1452,30240126918697),(1453,130303671771268),(1454,8892371100950437871782),(1455,43985028849681),(1458,1040432131183132807),(1460,62128715882575),(1461,954849988797194324),(1464,869296994543485073),(1466,1108016912255041711),(1467,1107986125795221654),(1468,76473819180408546650243222),(1469,1040435979809628310),(1470,16616688747296235092697038377055305734),(1471,100615380787239),(1472,633901773896662832675353378978),(1473,9076816013242291151026),(1474,8389304385),(1476,8191178623676855869590),(1479,56631627399206),(1480,56631627538470),(1481,1139540462862303355),(1482,68725315739679),(1484,12684599381),(1485,1139547611097506012),(1486,9335137974922383736992),(1488,8855391997672062066729),(1489,6494006103054195196039),(1490,58337681405932862709162129),(1491,1121500773102297223),(1493,68725181661237),(1495,9445602261084432236694),(1499,1130533264211607716),(1502,1121500773102297238),(1503,35738154696735),(1506,35737684934687),(1511,68723839262751),(1512,62129655119889),(1513,62129655357488),(1514,454896551270432809),(1515,14905446628856040955950),(1517,532369531816794499237045960839),(1518,16040017982),(1520,103366241173637),(1522,90716488089668),(1523,6936790978778857381956),(1526,77380587620358628872519861),(1527,9076766473646993752159),(1528,77380587534779238151790760),(1530,77380587633858430155210914),(1531,869298093987987519),(1533,1139540462862303411),(1534,508942496047636512),(1538,307042076661112988414421516332),(1539,490942942623146004),(1545,1026918033095172228),(1548,463924642386993193),(1549,3691388975),(1553,7121289989798958989471),(1554,6308716575),(1555,68726255427661),(1556,138553766846531),(1557,16912310332),(1558,68727060865084),(1559,9298185950420471021628),(1561,68725651284027),(1562,1040457421158785193),(1563,68727060865116),(1564,8187682863),(1566,68723436593188),(1570,307042983687532610109160570929),(1571,277330608654923736974124138512),(1572,2287643990610569142309),(1573,103366375415956),(1574,7181475876),(1576,463926292661051433),(1577,30239858483222),(1578,247725470584791078),(1582,56631425687559),(1583,3800484178484821090336),(1584,59380540940324),(1585,56631426277455),(1587,454917440850272261),(1588,59380540940356),(1589,1139516820879220900),(1592,876638),(1593,6308716599),(1597,103908211408928),(1599,68723839295520),(1600,563009333827764284),(1601,108312969494662),(1602,562985691508899871),(1604,22542538678277),(1605,1026940575633997924),(1606,968378385771700374),(1608,382836208453361669),(1609,12684599388),(1613,549711270762787298126807056526),(1618,2271899778577775274351287710793772),(1620,68725651497020),(1621,14905446628855839596585),(1623,981902380337037398),(1624,68726255476821),(1626,55530034888709),(1627,463901000940683272),(1631,1130528863346401448),(1633,8412562074958963245224),(1634,869294794445602846),(1635,1031427681043259561),(1636,9076798001593969074199),(1637,4501446951832817950743),(1638,815220258809544789),(1639,77379074744117759553290256),(1640,508942496182009897),(1641,860288145685758111),(1642,609136625549358428175966994566),(1643,55531042127892),(1644,1035914783298019358),(1645,508966138433806377),(1646,72845455265533977341075596),(1647,131957436063918),(1648,463904850171019311),(1649,463906499438460975),(1651,56631426162767),(1656,88255311515560969450618884),(1657,563017030878896181),(1658,138555311210687),(1661,103907406004244),(1663,563012083211083824),(1664,76472859994752709356159124),(1666,9335178533710396661980),(1667,9445872513900143747292),(1669,88859848225856477404135430),(1674,130298906689604),(1676,136354474942549),(1677,463918594737496105),(1678,8412530547011919970436),(1681,9335178522162772713645),(1684,8892375604550803300525),(1687,1062977070912282788),(1688,1153058410315260133),(1689,1121526065091354820),(1690,9187519006128649724039),(1692,9445818464107209556049),(1693,74357424264358147099312296),(1695,140754200355045),(1697,307042983687519092713074475045),(1700,55531914567716),(1701,56631627522084),(1704,9445872506202488479932),(1706,52232909922324),(1707,3394583752918373408805),(1708,35737819299862),(1711,5838921759),(1714,103908211351584),(1716,68009715161149554038136982),(1717,1031427680908943508),(1721,262470492037476332793527459884),(1724,454899300049502253),(1725,71335183677961894102401192),(1726,9335137994716412084412),(1727,761195758267564177),(1729,292768063391268881),(1731,9335137996365948010660),(1732,70126147164364328817426564),(1734,508967236401635369),(1736,35737685082132),(1737,454892702778163205),(1738,68723168157716),(1740,62126769553425),(1741,67077591801911),(1742,562985691240636436),(1745,35738154885168),(1747,62129789337617),(1748,62129789476881),(1749,1135039063399170237),(1750,6308945987),(1752,1117020816129425449),(1754,1040457421293019305),(1755,563017031214538822),(1757,30239120154646),(1758,7932955736241568268438),(1759,55531511930965),(1761,1040432131183288470),(1762,117110136520868),(1763,74355948493288903081893908),(1764,4362510367),(1768,4612194980716322660393),(1769,1040432131384615062),(1770,508942495712141344),(1771,170161456337575601869779096912309474443270),(1773,131956831281231),(1776,463901001544704022),(1778,47833118138390),(1779,56630687997974),(1786,7859258839086304477309),(1787,77380587570810235804811452),(1789,35738289143839),(1790,68723839320095),(1791,121510263562405),(1794,4362567711),(1795,99514191749205),(1796,68723839320096),(1798,56630687555606),(1800,130303201681506),(1801,8892344050210917433480),(1802,33539064520742),(1803,10847144917140509089798),(1804,59928753053766),(1805,1153045212618539184),(1806,60480052543575),(1807,60480052568151),(1808,66498779058364432614293574),(1811,1044935730206638215),(1812,62129185644621),(1813,47832447107091),(1814,563017029335531597),(1815,292763115857453076),(1818,56630687957060),(1819,2515298598550835422096582739853378),(1824,1026943867255709734),(1825,84023517582450822507380754),(1827,7382720599),(1829,262472003526792244406432153644),(1831,1139547611097129129),(1832,252559716987521837668862312452),(1839,262460819745340580137078677510),(1840,123159933731020),(1844,1153060608667254963),(1846,14161494171),(1848,8707908163811694452869),(1849,67077793480783),(1851,5839142991),(1855,8560329705974398263431),(1857,46733606690866),(1860,68727060881470),(1861,68727664902229),(1864,6912958551),(1867,1108003718115508390),(1868,9076870067985174806567),(1870,1071983720276615337),(1872,490917101146767368),(1873,454899300049428500),(1874,119861197521100),(1875,7181320242),(1876,81922005590101),(1877,463901001410486280),(1878,2150098845719447346883892655210500),(1881,68726725238869),(1885,118210252169382),(1886,463904850171043881),(1889,135802303979684),(1892,1008905832333623428),(1894,100616454529047),(1895,454917444138770437),(1897,7382507579),(1898,62128782958640),(1899,283753167957860360),(1901,68726724976693),(1904,2150158270771006118243477641109550),(1905,68727060881502),(1906,508942496182009901),(1909,262474118076930293647676858374),(1910,105007723020320),(1911,563017031214809165),(1912,6375989316),(1913,1819512527936544812),(1917,722987208006830026910370938884),(1918,68726725025851),(1919,141304224686144),(1924,824241202765029470),(1925,74357498236005667501957255),(1926,9076667379610442629270),(1928,26391030702085),(1934,1139534413736353968)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2691904 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18e42af83a71339 0x240c02187110936 0x11fc341886109ea 0x23f42be86eb08f2) (w 0xe9e2a784d30a92 0x1ffc38a818d18f5 0xee41d389090332 0x153c11b81950b72)) (q (w 0x207a1d3c6eb0afa 0x153c47e83a70c6e 0x37ea1d3c2370a92 0x126e1df871506ee) (w 0x2fd4146806102f9 0x46c42586eb0e22 0x46c5c486eb0e2a 0x22b424d881f032a))) (q (q (w 0x1bac2a78237074e 0x63413440618afa 0x19641d18718846f 0x13400787cc84d3) (w 0x126e2a7890a874f 0x13402181a71205 0x3c42541a7801e 0xec420344c7909e)) (q (w 0x134e63583a103ba 0x1f3a26ec42918d1 0x13ce2e086090362 0x13d6657800f0eb9) (w 0x3c48c8bd11001 0x24242ca81a68a0f 0x154c48588fd103e 0x1c4435c8b28834f)))) (q (q (q (w 0x69c28386391cd2 0x101c20583a10576 0x1524087888b07a2 0x1cd43b48a35167a) (w 0x280c263410f8342 0x43e2a7810f034f 0x2d5c214825f1221 0x246440084df00e6)) (q (w 0x1da42a9800f10f2 0x16040d38a35167a 0x131e0d08735021e 0x69c51a84d30f45) (w 0x68439a810f0b02 0x10c4fc890289a7 0x242443b8ba10ffe 0x131c47e4507801e))) (q (q (w 0x28d459e84d30a0e 0x16040d387690e6a 0x43e2a481a1021e 0xddc0d3c0eb1411) (w 0x5dc26780a4898f 0x133e2d08ade82ef 0x24ea0d1c1a3017d 0xf4c4d044d38746)) (q (w 0x144e1c9862e8a0f 0x14d228fc613111d 0x1e342ac87b71996 0x31cc33682a30db6) (w 0x1b844d1895915ba 0x14b41a345258c86 0x1edc3c8830b0dca 0x1ed43d884311d12))))) (q (q (q (q (w 0x14942c885571ae6 0x149632184950dc2 0x22b229dcc5307dd 0x231a2acc8af001e) (w 0x161625d857f8006 0x1822d2c4df04bd 0x1f6c32740618b36 0x46c5bd459b8f26)) (q (w 0x17362a988fe8b4f 0x25da2ecc60d0bc1 0x96c10787f1056a 0x17a6177840a8bb7) (w 0x2892313c38907d1 0x137c401462d806a 0x11d424c86808c5f 0x389c03f898e8c63))) (q (q (w 0x193641c82090492 0x193e007804d11fd 0xbd4474880f0c3d 0x181232fc2450492) (w 0x272a340c1b1036a 0x15443e6468b8576 0x1a7e45288668d37 0x6d40d880170095)) (q (w 0x1f342a788528097 0x5c008801b0006 0x236248808c8d43 0x27fa350c6a1109d) (w 0x152442946bd92aa 0x1c263e385988d83 0x1a7e34f86c10d41 0x6ce0d781b31b89)))) (q (q (q (w 0x1a86673844708d1 0x27da360c6710e11 0x18d2386c38701d6 0x1c4618280e501da) (w 0x22aa38cc4b31391 0x113c2fb471b81ca 0x13f428b472983f2 0x3af23aec0e50eb7)) (q (w 0x3b345684769878e 0x2afa3b7c6671d12 0x27220dac1b5035e 0xc47b47959de2) (w 0x128c24c80c08f47 0x1f2c2cc47bf887a 0x29746d145998f26 0x173a3e3c6e10772))) (q (q (w 0x1f2e358856d13de 0x11dc23e84831d49 0x19fa3eec69f0f9f 0xac630285ff0562) (w 0x1f8e20389df0819 0x32bc18e802f0d35 0x120c23b847d0fba 0x98c69d402f8d3e)) (q (w 0x13d40178cf50de2 0x11dc24187dd0aa2 0x1b4418886cd08fa 0x98e20f869f083a) (w 0x18e431d8d331915 0x1bc43068cbe8fdb 0xc4436682630562 0x106c20f86830da2)))))) (q (q (q (q (q (w 0x154427a802f083a 0x11f423b84830fba 0x1fb474542638d3e 0x1f3420c84f50fa2) (w 0x11dc23e87dd0aa2 0x10a453d869f0906 0x1fb466a860d0f92 0x106c20c841f0d9e)) (q (w 0x1f7427a87d1005e 0x1a7c23e84770906 0x1f2613185510f9a 0x1f9c3e48b070fd1) (w 0x32bc01787c504c6 0x120c23b847d0fba 0x2b343fe402f8d3e 0x32bc00787d1005e))) (q (q (w 0x120c23b847d0fba 0x3872017c69b0d3e 0xdc4e442638cce 0x15ec2b98383072e) (w 0x8243124037963e 0x1f321c1c6090bfe 0x1f746578003168a 0x1a7c241847708fa)) (q (w 0xbe01788f708ef 0x120e2cf81950139 0x268a34dc2070489 0x1bea3e2ced50cda) (w 0xe5e3c986db072e 0xda3e4c6ad1461 0x18ec3708a4b1ce6 0x1be63e486f8806f)))) (q (q (q (w 0x1f2607780f50fc1 0x1f9e08a811f0fc1 0x1fa62a7842911f9 0x1fb603e80770fc1) (w 0x1fc603d807f0fc1 0x1fce2de855d18bd 0x1fe6167818b07e1 0x1c1636287050665)) (q (w 0x5423fec8830a29 0xa2442e415188ae 0x34c213ec25b04fa 0x20d636888258e72) (w 0x189a421c6530bb9 0xc5c135462785a2 0x9cc1f848559e1a 0x1704477485d84f6))) (q (q (w 0x21be1c081fc90cb 0x10d2441caf30e7d 0xe3c3c144358916 0x145c210889c8917) (w 0x17042ec488b8a32 0x9c413783288bb3 0x22761c78a06911f 0x1bea452c18b1b05)) (q (w 0xfcc15d840d06ee 0x25da1f9c6e10c76 0x229e29e85db15f2 0x224a21fc43f19ad) (w 0x154c45180030a9e 0x17dc0f4876e9127 0x224c2a488948edf 0x228e0b887089127))))) (q (q (q (q (w 0x18fc588826f18c1 0x1784250862c84df 0x7f2316c1d90bbe 0xb2434948ab8616) (w 0xb8c58c89328593 0x546369815091cf 0x1ad427e81fd0691 0x241e3d483fe91db)) (q (w 0x1502473c73311cd 0x2e3a1a7c6cb069e 0x10bc6a1493383d2 0x542217cd4909ba) (w 0x65c39241518c16 0x253609a8540832f 0x1b5c18c812706ad 0xbe439e823892a3))) (q (q (w 0xbe615a867e8473 0x12362e0860f0919 0xee01d84a30879 0x128e214863b1479) (w 0x25a608f81150f99 0x1db61b3827f0ed9 0x82430a8031145d 0x140406d403183aa)) (q (w 0x1abc289497989fe 0xc48e498394b6 0x13446c4985921a 0xad41ad48f991f2) (w 0x265636a820f1076 0x2dea1b3c3671895 0x35606a836701ae 0xdc462580d116f5)))) (q (q (q (w 0x1b5406a86cd06da 0x231206ac3110b82 0x3bc19b40d7871e 0x9ac0ee85df051a) (w 0x6c18885c1041e 0x3441ab436781aa 0xdb636a83670622 0x7742ef828d066d)) (q (w 0x2654093845e851b 0x13241b6828d04d6 0x3541b388ef0c02 0x170436a80150036) (w 0x14345c1401b8622 0x195423f833704d6 0x7842ef845f061e 0xc41740d5801a))) (q (q (w 0xe741354367903e 0x10e414683370cc2 0x3542f085df061e 0x6c4109841b03c2) (w 0x1b5430085ff1076 0x35600d83110b82 0x17040ee830f0519 0x2bd447741b18622)) (q (w 0xc442e086d50426 0x1a541b987a2851b 0x1f8420c82b10bba 0xa3420d847d0f9a) (w 0x35400d85c10daa 0x6206ac69f148a 0x1b3428284871086 0x117c031835b06e2))))))) (q (q (q (q (q (q (w 0x34a413583110bfa 0x35402585c114da 0x1062146c6770daa 0x1f421adc5e1151e) (w 0x107464186511bea 0x1814109835b03c2 0x1704188801b051a 0x177436a80d50096)) (q (w 0x1814109835b1906 0x12c00d85c1051a 0xd6a146c6d501aa 0x17fc109841b03c2) (w 0x12c00d85c10c02 0x1f4a1b6c6d501aa 0xd6c0f0841d805e 0x18c4ca8af886b7))) (q (q (w 0x17041ad821311de 0x354025801b0622 0xdb4146836d0daa 0x3c2a06ac5470097) (w 0x1982146c6d508b6 0x177c009839d0cee 0xfc6418439066e 0x1f3a1adc5c10832)) (q (w 0x1bbc1ad85e103c2 0x1a0410781b104d6 0xc4436a86050bfe 0x12c14680d50036) (w 0x1c1c330435b8b82 0x9ac366820f0b86 0xcdc00986ef0a12 0x17842ef830f0872)))) (q (q (q (w 0x1b540d8841b03c2 0xa3406a801b0622 0x12c1ad84570b82 0x6bc0da8d888037) (w 0x170406a801b0022 0x6e2848a4c8023 0xc4452289b31271 0x1b54008869f0bf6)) (q (w 0x3565ba84f28097 0x312c54283991486 0x12c34f83110daa 0x1bc423f867e8363) (w 0xcde17c8608836b 0xd6e1d88a4314e9 0xc441b6c11f16c9 0x1064522841c8833))) (q (q (w 0xd6a20cc0110c16 0x1a7c18882fd16ea 0x170436a82130c12 0x2ddc1ad42fd8096) (w 0x106e34f86d516f6 0xe64521839f01a9 0x106c068841d17c2 0xc4436a81b105fa)) (q (w 0x12c008860b0d3e 0x1b5408a866a8023 0x1062008c4190022 0x1c5a008c01101de) (w 0x2ea025c7130b62 0x247206ac09709ca 0x6c647e88951546 0xbf6485800f1235))))) (q (q (q (q (w 0x1a1c25c8557142d 0xfa439287230532 0x33cc24a86f31856 0x10661c4897b0dc2) (w 0x122a20dc31713bd 0x357c40f4439859e 0xe8439a887c890f 0x37fc2e544f38336)) (q (w 0x2832282c65102ba 0x125450a450d8d5e 0x1b844bd86fb0462 0x12e437086fd0aae) (w 0x3ea118c9ab12b2 0xc5401740fb8232 0x16c619c81e10666 0xd220e6c6b50399))) (q (q (w 0x8c22e1c3471c2e 0x109c42d45fb871e 0x1e4404687531496 0x1bea213c67315f6) (w 0x17f61c683e904e6 0x14b418585eb0dc9 0x1d7c249858d084e 0xcec454862b12b2)) (q (w 0x109a2f5c53f0896 0x1c7c4ea895709fe 0x112c29f85eb0782 0x109e19d88a90c56) (w 0x12c4325842d08d1 0x11a631587b1097a 0x234525848f1c31 0x12c40a1874c811b)))) (q (q (q (w 0x13fc28089c908d2 0x1f6c4d185390a66 0x1e443c9878d1c96 0x256415189a28287) (w 0xee41c783e888d3 0x5de15981768bd7 0x1f9a340c58112b9 0x97455046958246)) (q (w 0xa161cf82848dcb 0x3ca130c19304c1 0x4b428340f3835e 0x1c1e2a487e88a0f) (w 0xae21adc3d106b5 0x18a42cd42b98d3e 0x147e35c851e8b37 0x17b20c7c62b031d))) (q (q (w 0x1cc412145ed8dea 0x3de08d80f68487 0x18c224fc73d093d 0x10a43fe46318942) (w 0x33e6d680ce8deb 0x14ea16ec59f05b9 0x1b541c1453b876a 0xf5e36a83d68707)) (q (w 0x23b2388c0050e21 0x8742d247a3882a 0x22bc6d188c68b4b 0x180415382148f9b) (w 0x4c20e46a38d46 0x3a9c18f86b68f9f 0x30d40eb885e863f 0x9e451647d18b82)))))) (q (q (q (q (q (w 0xe5a3e9c3931416 0x24021cbc4730dc2 0x23123f3c911001e 0x1fa646a857f8afe) (w 0x24aa3fecc55044d 0x26640d0800f161a 0xd841af83469077 0x216e07a83389087)) (q (w 0x1ccc3288bb71685 0x21f63988d5090bf 0x7840eb83690d45 0x5744dd85c10da6) (w 0x6346c1415d8c16 0x3c026890286d3 0x57c0b0897a8d47 0x12c425789a2912b))) (q (q (w 0x12c62d4826a895f 0x12c22d4c38907e1 0x17da258c6c9062e 0x11aa476c29b0546) (w 0x261221ac46d086a 0x3642477c54f0a92 0x164411e495d81be 0x117c15849858b1a)) (q (w 0x203c4748246932b 0xc64561499783ae 0xf5e10483d6933b 0x26862a9800312a5) (w 0xad422f80630ac9 0xabe57c84c9055e 0x335423a800d10a1 0xd022b2c5c10562)))) (q (q (q (w 0x1ce453e434199c6 0x26ce0fe8a0c934b 0xfda4d0c9a11255 0x23bc49549bf8a9e) (w 0x23bc2a8895291df 0x26f24e5c90d11df 0x24e24e7ca2d0162 0x275618880f501de)) (q (w 0x24aa07dc19101f5 0x268448e89df8a92 0x23be477890d13db 0x145c27d84fd0479) (w 0xc4450049ef8a3a 0x22961db88a493fb 0x147466b8495143d 0x15e44f74a018852))) (q (q (w 0x35cc3b58e429407 0x1ad427d84fd08e6 0xf3610483cc8ed7 0x2c8a508cb3708d9) (w 0x3a641154a138842 0x28562e981c10b76 0xb9250cca91068d 0x1acc60c42e585e2)) (q (w 0x11cc3258eb2944b 0x1c465a4a2b8fb6 0x1c42218a14946b 0x1e4c5154a15946a) (w 0x178c0ec8622946b 0x33242fa41d98bba 0x1ad427b86b10692 0xf0418583648bbb))))) (q (q (q (q (w 0x190c16443658dd2 0x335c221817e8593 0xa3c5ad417f9502 0x188e4498896851f) (w 0x1552321c38f0f8d 0x272449c50f0db2 0x2dc24e84f10982 0x13060488077017e)) (q (w 0x1ce420384590815 0x24543368a0288b3 0x280a278c04511fa 0x245427887211daa) (w 0x3d43f0804501be 0x23f415d86e101de 0x165c501489781f2 0x1c0441088af12b6))) (q (q (w 0x37c48a884f093e 0x1f8402280f911fa 0x256e0d080ef01ea 0x225e4ad88971231) (w 0x1bf4278837714e5 0x1b8447e85790342 0x3d43f080df112e 0x2e2278c0f901de)) (q (w 0xbfc27280930fda 0x15f41548caf011e 0x21042038ad70b06 0xe8439a8f1d11e2) (w 0x213c34184f111de 0x68407780f50fc2 0x239c1338af285ff 0x6841d08f1d1082)))) (q (q (q (w 0x13c44ad88ee89e3 0xbfe42782ff1232 0x13c642784f1121d 0xa84420c3e113d5) (w 0xbd446086628543 0x26fc47e4663873e 0x198c30c89111c0e 0x290c420840b056a)) (q (w 0x13c4477884f0542 0x1cf448742a185ea 0x7ac3fe42a18542 0x198e521862289e3) (w 0x188a3fec54f11f9 0x160c657480f901e 0xe8431148418afa 0x225e2488a668743))) (q (q (w 0xee40f8850d0e45 0x290c0ee83389183 0x34a21eac3d51276 0x26024adc5c10c16) (w 0xc48041cd839a 0x10c465249bf809a 0x256439184b91392 0x258c5b48d7293d7)) (q (w 0x22ae18688aa9407 0x17b251cc3111b89 0x1ce455581350272 0x2eac4d045ed8da2) (w 0x107251ec4f9001e 0x2432523cd1d01de 0x3382524c91d1342 0x306c1524a4d878a)))))))) (q (q (q (q (q (q (q (w 0x1340078908854b 0x294e1ca8a0a949f 0xd4252ecac511f9 0x240a533c05700aa) (w 0x3292539c9130006 0x145c28e889709f6 0x1bf43a7827b037e 0x188a53ac6e114f2)) (q (w 0x9e41944a799702 0x216a53dc3931416 0x2f7435241db83b6 0x1a8e35189129503) (w 0x2442543c64f121d 0x1e7c1e549bf937e 0x19fa3cfc9590f12 0x10dc330467f8e72))) (q (q (w 0x18342e085d90bbe 0x14146834a8983c6 0x35ea246c48d0a3e 0x198421e85df03c2) (w 0x84422f84751446 0x85430085ff04b6 0x152c45742118b82 0x274c25883d6842b)) (q (w 0x1834536899f0d32 0x2ccc69a44b18b82 0x1d0c69f451f8426 0x2d605a8130933f) (w 0x170436781b51525 0x44544825d04b6 0x6d63308d7a8263 0x8246da88a70169)))) (q (q (q (w 0x1caa330c60d0b82 0x5960088e4f02ca 0x34d44c8813108f9 0x170433f8af908ea) (w 0x34fc397869f0c1a 0x2b8428f845e8263 0x4c4107867d056a 0x344ca41318a8a)) (q (w 0x288c14481e308ea 0x17043678d330bb2 0x2b1447f41e38c1a 0x188c1f0898b041f) (w 0x147e69f873b0022 0x11fc12e86f11525 0x84c22f81b5083a 0x18042ff84370876))) (q (q (w 0x1b3c28f813103c6 0x20d4008860d0b82 0x83a098cd3f0e5e 0xf844c581310a8a) (w 0x34fc39d80110c46 0x6d63578cf28263 0x21c40988553133d 0x78e007890e8263)) (q (w 0x154c21bc5510b9a 0x592098c54b0262 0x17043288b9b0826 0x154c10741658c1a) (w 0x1c7400886230aa2 0x4c6438813102ca 0x4c474e84b10cc1 0x14f405a413190e2))))) (q (q (q (q (w 0xd4c1a886c911e6 0x2d630a82090d9e 0x263c4bf80391529 0x4dc08f83cd0496) (w 0x193441c811b026a 0x134447986c91b86 0xad417c8af919be 0x2d430a82090d3e)) (q (w 0xe405c897e823f 0x4dc49c83cd0496 0x193441c811b026a 0x2d436782090d3e) (w 0x14f422f84cb097e 0x25dc4b680630c2a 0x1854104811f13c6 0x268201cc5531162))) (q (q (w 0x4c4459800f0b8e 0x15444564063842a 0x2d94017406380c6 0xc4407a80ef0d2a) (w 0x2d61c68792805f 0x258208fc1b50649 0x330a09aca2f036e 0x2d940948adf15c6)) (q (w 0x2ce2094c311174e 0x2a0c521813787a2 0x1ac428c41658622 0x3d409a40c7818e) (w 0xdb42a88a470b9a 0x291a09ac311123e 0x23fa0dac31106da 0x4d4495800f0142)))) (q (q (q (w 0xbc3354135921e 0x14a40da81650246 0xbe34f86cf026a 0x188c48f8dd110f5) (w 0x152c487402f805e 0xbc495800f026b 0x5962a888fe805f 0xe40318873005e)) (q (w 0x23fa017c5530262 0x15442a5890f147a 0x18e08d88da8073 0x278c62580d11271) (w 0x44c18886990eda 0x34455b41b59ba6 0x6d41258055083e 0x44c0188dd307ae))) (q (q (w 0x2b9c18888530412 0x18441b987390d9e 0x34409487ea8063 0x2b9c18881311a3a) (w 0xc430883730e72 0xbc45880390c46 0x154457e85cc8063 0x1a0c308837305b6)) (q (w 0xc4541837715ce 0xbc45880390c46 0x2d9407a8ec88063 0xc418886cf0cd6) (w 0xe431183730e72 0x154c01786111162 0xc621480c6805f 0x24c408680290ea5)))))) (q (q (q (q (q (w 0x38ac19183251af2 0xcec4548a370692 0x15442e64039860a 0x44e2a9890e818f) (w 0x2094094c5c70f39 0x31c3678553124e 0x4a609480c68263 0x208c15882af0fdd)) (q (w 0x2144586883b08ea 0x154c09485c10c5a 0xbc36781310d06 0x31c28780d31492) (w 0x31a069c6150226 0x243c4648923088a 0x1c42069c55301a6 0xc141a38345009e))) (q (q (w 0x34e2a580d28253 0x4c62a585c7121d 0x20ec58682af1045 0x183441282110aca) (w 0x1b3c098891f0b82 0x1bcc069802f0676 0x154c2a5890f0a1e 0x78c47f402f818e)) (q (w 0x15442a9854b01a7 0xbe017871d0263 0x22a41a388ab0695 0x28440f41b58676) (w 0x10a464040a1801e 0x2bf447f41e38c76 0x18ca10ac5510423 0xe3c10a42af860a)))) (q (q (q (w 0x592017c02f1192 0x2f4a158c135001e 0x19b455d89c91566 0x1c9c35586e70cde) (w 0xcec4548c730e4a 0xbc158871c85b7 0x743ee84f4805f 0x160c2c080130032)) (q (w 0xdce16885ea8563 0xba1e6c579186d 0x2604041402f8aa6 0xc1419d88a909e2) (w 0xe4c4374083837e 0x394076833b1152 0x3b6199862281cb 0x231a199c29507d1))) (q (q (w 0xa0404743d1871e 0x1f3a140c0bf0172 0x1c221ebc01d0032 0x3c46344138dce) (w 0x16ec5f2441f918a 0x11161058e7f0492 0x128c59183771681 0x21a20f1c42903c6)) (q (w 0x117e33b86790d02 0xd1c0da86b30ba5 0x25ec0b083248947 0x12c61c78305113a) (w 0x3c25fcacb1341 0xa0e1418e708997 0x188a23cc4790b5d 0x21b420344d197c2))))) (q (q (q (q (w 0x18ec529451f8816 0x16441e283968a7b 0x268c4d58ad51dde 0x282a2a2c6e11c8e) (w 0x152443c4565871e 0x16be5de86228b03 0x1a4218ac3150c45 0x24122ecc66f1872)) (q (w 0x10a2f5c94b009a 0x212c2948a8709e6 0x134279cd5f103e 0x18365ac89ce8bff) (w 0x9a22ffc0030bfd 0x9e458842698e66 0x18562758b008c23 0x11ba316c60f1119))) (q (q (w 0x14da319c89709b2 0x23b44bc831f0196 0x33fc23284670e9a 0x10c42ec855b1dde) (w 0x1b8412a866f1872 0x14038806d097a 0x24142a7892284ab 0x19342bd83968c9b)) (q (w 0x12f412a86db1496 0x18ec3db4255800a 0x32c1e586b70abe 0x1d4c06783bb0f42) (w 0xb243c8878d04b2 0xb84234853508ca 0x13fc2c6853312b2 0x1b4370825508e2)))) (q (q (q (w 0x188a12ac00500e2 0xc7418d41cf839e 0xb26198862284b3 0x188a18dc3350c45) (w 0xe64311433186b2 0xd661cf8622866b 0x188a07cc0f90c45 0x3bc31143398672)) (q (w 0x3d607a862281df 0x188a0eac1d50c45 0xcb431143118622 0xc4e1898622865b) (w 0x188a1ccc39d0c45 0x77431141d783ae 0x7860f0862283bb 0x188a0f3c31d03cd))) (q (q (w 0x27ec311439d874a 0xe965358622873f 0x3621e5ca2f0c45 0x2cfc31140d9863a) (w 0x11c6598862288cb 0x188a27fcad70c45 0x289c3114535950a 0x193633586228abf)) (q (w 0x188a330cb770c45 0x99c311466b96aa 0x19de5a8862284cf 0x188a33fcbed0c45) (w 0xcc311469997ce 0x1b3e64686228067 0x188a378cc4b0c45 0x2b4c3114711999e))))))) (q (q (q (q (q (q (w 0x1cae5d386228e3b 0x188a397cbf10c45 0x45c31147399ad6 0x1e7640d8622822f) (w 0x188a3d0cdf50c45 0x103c31147598eb2 0x181e3038622881f 0x188a3e7c9b70c45)) (q (w 0x333431143f787ee 0x3f618e80fc8fbb 0x188a3f7cec30c45 0x1a1431145b78b6e) (w 0x206e52286228d0b 0x188a412cb790c45 0x324311400b8016 0x20d661a86228193))) (q (q (w 0x188a219c4330c45 0x34043114839998e 0x1c06380862290db 0x188a402c8050c45) (w 0x185c311486f9112 0x148629086228c2f 0x10a142c2850c45 0x3cc3114043863a)) (q (w 0x21a6434862281e7 0x188a32fc65f0c45 0x169c311449f893e 0x6ce0d986228b4f) (w 0x188a382c7050c45 0xd6c3114889939a 0x8e011862286b7 0x6c23e8c7d10c45)))) (q (q (q (w 0x16c431141b1863a 0x460088622863b 0x188a0aec15d0c45 0x265c31145b193fa) (w 0x216e42d8622911b 0x188a44ec9d50c45 0x28e431148a79c0e 0xbfe17f86229157)) (q (w 0x188a22cc4590c45 0xa8431147c98f92 0xf561ea86228543 0x188a0edc1db0c45) (w 0x256c31145ed8bda 0x20fe41f862291e7 0x188a0f1c1e30c45 0x18b4311445f88be))) (q (q (w 0x242c01789028c47 0x1eee3dd891a8c5b 0x24e606f80eb0ced 0x27bc33b80450f91) (w 0x1cd442789151272 0x2104255856d11fa 0x72c15f83748cef 0x217c3bd81f51232)) (q (w 0x108c48887b11392 0x237448a89ef0852 0x1474210802d036e 0xddc1bf851709f6) (w 0x3ac3a781a704ea 0x15b442084ab0cee 0x7d608788fd0ab2 0x19de39a83a111e1))))) (q (q (q (q (w 0x7d439a884f11e1 0x213c0fa8677098e 0x684087855911fa 0x24445cc873883eb) (w 0xa8448c82ff03c6 0x78e47e81f51492 0x6c2150cd5513d5 0x22bc0fa81e3060a)) (q (w 0x7d45628a488363 0x12e438441e391fa 0x1b843918959098f 0x7d42bc8a488cef) (w 0x1f74652485f91fa 0x1bf413d88dd122a 0x292c37087230972 0x29244ac858f10be))) (q (q (w 0x2b23eec8fd03ea 0x5d40b880af0446 0x125c35a8347068a 0x22bc3ee895f1c5a) (w 0x20044ac81b110f2 0x1b8439186650472 0x217c52586391232 0x2b60fa8a4911fa)) (q (w 0x213c0568a7d1041 0x217c37e83770342 0x292437089190e7a 0x39453a40ad83ea) (w 0x256425c80ad146e 0x22bc46e89150e46 0x217c37e81b110f2 0x23f40fa8a490dc2)))) (q (q (q (w 0x2b41d68406815b 0xddc0d089190e7a 0x2924370885f0dfa 0x1a420b40ad83ea) (w 0xaec0db8119045e 0xbfc44f8339063a 0x24440d8887906ee 0x20841d680ad186e)) (q (w 0x1b8442f86fd078e 0x2be45781f51492 0x39438d80470691 0x1b44234175860a) (w 0x5d428b89bd09fa 0x11b20bac6e10dfa 0x145c3b584af14a2 0x39411542238642))) (q (q (w 0x2bc0ba8223137a 0xf1c1e283c10f1a 0x9ec45788dd122a 0x6c443c86e10dfa) (w 0x217c52580ad0c82 0x2be0fa8a4911fa 0x28dc1c080e50541 0x3964ac827b0dc2)) (q (w 0x1adc06f830301d9 0x27ac3dc84fb1aaa 0x1b8446e89150f26 0x5d64ac827b06ee) (w 0x3c440628a1f1539 0x38540f785890cda 0x3940ba884306c2 0x10c474486870cda)))))) (q (q (q (q (q (w 0x1904057872312b2 0x1bf452580ad186e 0x237448a86e110be 0x23f445781f51492) (w 0x1c22056c1b110f2 0x1b642d240af9aaa 0xbfc07640e58d06 0x292447e8afd06ee)) (q (w 0x78c056831103ea 0x211a0bac54f015b 0x12642f241b18782 0x294a0f1c6530d52) (w 0x5d448742238db6 0xd7c61c8ee082eb 0x282c739868f0dc6 0x1b8477789a31356))) (q (q (w 0x9ee2a9891a8473 0xa86026800f103d 0xbfe01c89310665 0xc7640f800f1041) (w 0xcce316800f1225 0x237a0a7c563029d 0x2d21afc9351036 0xdd43a940b586fa)) (q (w 0x15cc360436183fa 0xdd64bd89ab12b2 0xe3c1ba857b12f5 0x1104301853886eb) (w 0xdc48044178e3e 0x125e2a9890a8883 0x112c24cca250689 0x13cc462456383e2)))) (q (q (q (w 0x13cc47e45898772 0x26aa279c62d1206 0x9cc50546039ae6 0x1a1e0dc8393044e) (w 0x193c25d81690541 0x43c25d41698a52 0x14a4327804d0ab2 0x150c48e46c19396)) (q (w 0x12ea371c90d1256 0x1c2608788c50a86 0x1c244568543115d 0x243c2a388fe8a87) (w 0x1b0437185430e13 0x1b0600789a08a87 0x7d6287854903e9 0x200c5d2825d10a9))) (q (q (w 0x4b4429822d00e6 0x22c443d8b190dae 0x7d4429890f1046 0x266420141f58d82) (w 0x1b5c096885505ce 0x243c41188b11632 0x369c3fb46e390a6 0x102417a82f31176)) (q (w 0x1cd441e8cc51632 0x1b040fa86e3021e 0x23220fac54313da 0x27b420f84098a92) (w 0xa8c2a181f50a1e 0xf241e282970536 0x7d61d68293077a 0x126214bc6bf0635))))) (q (q (q (q (w 0x1654170429b83e2 0x150e2a489288933 0xd22371c1bf0de9 0x3a821a4c1ef020e) (w 0x169448c41b98372 0x125432545a58db2 0x1cd616988e28c97 0x29f23b5c54f121d)) (q (w 0x134e399851f09a6 0x352228fc63b0df1 0x9ec48746f9836e 0x1ee640d869484f7) (w 0x28da3eec1b70635 0x2002151c29f0546 0x1fde3f080fb13b2 0x1dc09f819f0aa9))) (q (q (w 0x22941a3880101fe 0xc5445787e1076e 0x21e40f083030622 0x1dac39c833901da) (w 0x21023f0c27b0db2 0x1cc44e28e130126 0x200415d82d11232 0x20f61db88a507de)) (q (w 0xedc1a282ab07dd 0x1ec16488af0606 0x6243e481d71072 0x20f444942ab8fc2) (w 0x9ec452880100ee 0x1cc45a1483d8312 0x287448782d11232 0x1a541d281dd104a)))) (q (q (q (w 0xaac43c883d115e 0x1f241e88189123a 0x23f442787e101ea 0xaae1bb83e10ed6) (w 0x6dc0f083150fed 0x20841bb833901da 0x58c28b47e18556 0x6d40fe83ef019a)) (q (w 0x11745b288af0772 0x200419f85550906 0x1a4039807103d2 0x6dc196822f044e) (w 0x23f436c88dd122a 0xdec3e480df04f6 0x16d414040cd8716 0x210402587150cb6))) (q (q (w 0x1fb404885550906 0x12e13d86d90322 0x169475585cb1225 0x1b14025880100e6) (w 0x3341d282c9115e 0x9ec3b5882106ee 0x3d44ff80ef0f92 0x1f841e8891d0556)) (q (w 0x384c2aa40cd87c2 0x246440087ed0122 0x33415d82d1059e 0x1b643f087c901de) (w 0xaac410876b04f6 0x1f6c4d689ee819b 0xb543c986930cd2 0x200467184df1b52))))))))) (q (q (q (q (q (q (q (q (w 0xdec1c5891d0096 0xf4402289131232 0xc0c362860f0c32 0xc3c06f87c9115e) (w 0x20e433582c910b6 0x21e40eb87390c0e 0xddc1558821019a 0x1dac47e85c5122a)) (q (w 0x186448c404b87c2 0x33615d82d5049a 0xfa41d689d10f99 0x16ac51d41b587c2) (w 0x18640c880bf0982 0x1a6c126880100ba 0xaec0668875048a 0x3d43e489ff036a))) (q (q (w 0x1fc40eb804b07c2 0x35fa0dac16d0c0e 0x91440081e9153e 0x181c3f882bb019a) (w 0xc6c18183cb115e 0x1f32066c1d7036a 0x6d41e5804b07c2 0x3812066c0cd03ae)) (q (w 0x33606688210096 0xaec48c8e13121d 0x1fe41f48cd11002 0x16c02a89ff076e) (w 0x3fc6ac4055801a 0x1543e4831b0606 0x12c0668879115e 0x1540f086bc80ab)))) (q (q (q (w 0x1563dc88af0096 0x1fb411583150fb9 0x281a02dc13f00d2 0x16ac05f41b58096) (w 0x85c15682a70302 0x7f6048845d00ce 0xa3c04781dd0bc5 0x2dc05f87bf093a)) (q (w 0x23c15d87cc811f 0x243c24181fd0b82 0x1dac006809100ee 0x154066804b07c2) (w 0x141468240b7830a 0x182c1188881123a 0x244c16883e51232 0x6dc0f481f1045e))) (q (q (w 0x1fb418a831b00b6 0x245409f855500d2 0x12c066887911ba 0x1b643b58055030a) (w 0x62441041fd84f6 0x7f43e480b7042f 0x1f3205bc1b50676 0xf8405b8801059e)) (q (w 0xcec06688790096 0x24640a78d04816f 0xd441d482d119a6 0x1ae40f4836b045e) (w 0x14d402d8759036e 0xf2c2aa864d01da 0x1dc3f687c91606 0xc441f0884f00d2))))) (q (q (q (q (w 0x22bc0088a411002 0x33443c8055016e 0x9ec36c876b0096 0xd440c48eec80b7) (w 0x53e048805d1042 0x6d623a84e50501 0xeb40c481811041 0x16ac48c8cd117fa)) (q (w 0xfb42f141fd89de 0xfa411383ad036e 0x2e415d803b051e 0x19c0f481fd017e) (w 0x53c48781b508ba 0x206c02d813f0f92 0x22bc0088a411002 0x33443c8055016e))) (q (q (w 0x243a02ac76b0096 0x29044008055033e 0x12e02580cd10f2 0x12c02ac175118d) (w 0x14418681108097 0x7c414d8a0d0696 0xee43c6818f0eca 0x3b6c0df864a80b7)) (q (w 0x127a05bc251187a 0x1bfc2f240b98336 0x53e36d8238819b 0x1a3a0cdce731391) (w 0xe14166832304f2 0x7f60298e5e836b 0x160211cc3791561 0x15bc65442818006)))) (q (q (q (w 0xef455e42ab9392 0xdae39885b8855b 0xea603b8121027d 0x199c2ec85bf0755) (w 0x127e07581aa893b 0x3ac74186b51115 0x25c425c8ed28983 0x165c2394581994a)) (q (w 0xa541d545a58b1e 0xa0444342959872 0xa064cd88770aa6 0x1e442d5c6731355) (w 0x49c2a045b99de6 0x25d2093c6d70a16 0x27ba285ca37009e 0xa0443d45d98e36))) (q (q (w 0x1aac68a87168503 0x355c37a46078dbe 0x9422a8a608c97 0x1df43d68cf10002) (w 0x352427d84730f36 0x12b453046698d62 0x15f4158468f88de 0x143c00780ac8563)) (q (w 0xf846af81688d27 0x1524349884b015a 0x1ac438f895682d3 0x158c5828c190d37) (w 0x13cc22581690502 0x153c2a48693015a 0x152409882fc82d3 0xbf2098c54f02d2)))))) (q (q (q (q (q (w 0xce20b4c5530a9e 0x26413544f383aa 0x1e4204cc4751536 0x1a4e19d88a906c2) (w 0xa8235ec1bb0de9 0x23f4359848311d6 0x13d437a85d108fa 0x195c2b6857d0c72)) (q (w 0x1c5438980ef036e 0x1f3c34287ef0cfe 0x1f9c098841f0d72 0xc540ea83a688fb) (w 0x3c3ce80ed0672 0x120c340886a874f 0xdec775457d80c2 0x20cc3a4853b0716))) (q (q (w 0x207c08589550312 0xe9c022857d0a77 0x874379800f0bd6 0x1a643e584708afb) (w 0x65445044718852 0x25f4351858b01e6 0x245c39282c9063a 0x1b7c2b483b90c6e)) (q (w 0x107c2b387150d8a 0x14ea2b3c8fd0262 0x24242b382b10906 0x15f400a800d008a) (w 0x11c447e8905074e 0x107c3f382fd08fa 0x4c434f8553043a 0x20dc02f447d8a9e)))) (q (q (q (w 0x36643ff405f80f2 0x82c2d685b500be 0xe9c0ca807b0232 0x1cc4527800f083e) (w 0xc74351872d05fa 0x1cc45278d5f122e 0xcec098841f0772 0x19a202fc72d05fa)) (q (w 0x335c391896f0cda 0x15b42bb82650c0e 0x245448c8429107e 0x1f9c1dc805f11fa) (w 0x87409888a9083e 0x153c19d847d0e62 0x4c41dc88c680bf 0xe9e2da847880f3))) (q (q (w 0x139427582b107ae 0x20404a88371c26 0xfa40c682bb1002 0x20840ca807907d6) (w 0x157c1bb88c712aa 0x1e602f81310d3e 0x139430a82b1074d 0x298c04a88371c26)) (q (w 0x13415087ff0102 0x5a4007855f0732 0x35940c28189031a 0x17e02f80790d3e) (w 0x17c46284bb013d 0x17e0988079001e 0x14e024805314c1 0x1e609880850b09))))) (q (q (q (q (w 0x104204ac50b1ca1 0x170c4ba877f076a 0x1e1828007018a 0x5a402f80790ff9) (w 0xd0c2808b4a80f3 0x27e19d88a90682 0x63416c8689004d 0xfac1f483bb0f32)) (q (w 0x112c70f809f1432 0x9e19d88a919c6 0x142c05e875305fd 0x9c35180070b12) (w 0x28245168039038e 0xc146bc833b1152 0x17ac02681310b0a 0x1e41c3800f0de6))) (q (q (w 0x17c0b489bf0b0a 0x2852003c21d0262 0x3fc1dd87cf140a 0x274251855b0f3a) (w 0x22a4340838b06f6 0xddc00781310676 0x8bc23380da804f 0x6dc2308a291302)) (q (w 0x1f3c38283030d92 0xcec45480ed0672 0x36a01cc37705a2 0x156c29883bb085a) (w 0xe2c1bd80450946 0x9c39780390f3a 0xb6c050858b0b1a 0xddc0c28637097a)))) (q (q (q (w 0x24241688cd107de 0x1b6419d88a90c4a 0x16243af86f30bd6 0x5e2013c281001e) (w 0x13bc66e86a50952 0xb3c4aa87ff0142 0xfac1f481850576 0xa04397886906ee)) (q (w 0x1cc400781310b0a 0xb9440e80988073 0xda427187ff033e 0x1cc422f80390d02) (w 0x1a7c2c28617004e 0xfe435185890262 0x5a40038281137e 0xfe43518043001e))) (q (q (w 0x5a400389bf0502 0x1e8c0288a60804f 0x28c41b08753044a 0xdec0b386450dea) (w 0xcec454838b02be 0x138201cc0e901c6 0x1b4237868f0ff6 0x14621487c10ea6)) (q (w 0x5841858c490de9 0x1443228cab1262 0xcec45482c5059e 0xcec3e680e901c6) (w 0x16144df89150072 0x5a409880070502 0xebc35e869280a3 0xb446688161076a))))))) (q (q (q (q (q (q (w 0x3a401c805117fa 0xa04098858501c6 0x5a448a8007137e 0xed41d786928073) (w 0x89434740519172 0x6ec02882d1188a 0x13ec7678d490b9e 0x335c28e86b109fa)) (q (w 0x245447e84290072 0x1bcc19d88a9004e 0x1c1408585137e 0x1e2a7813102d2) (w 0x13bc352845f0d45 0x293c4c385630e62 0x1bcc15d82d107ca 0x3c25d804d1096))) (q (q (w 0xc0c16440278262 0xfa41a383770073 0x3aac0db86a30b12 0x12ec0268027045e) (w 0x1a8a028c131001e 0xc144ba8de10b12 0x1ffa02fc00f009a 0x171402f818d00a2)) (q (w 0x4c400784bb000e 0x52c2374051809a 0x1d4c01684bd0ac2 0x58c0aa838b06f6) (w 0x172c1f4890914e2 0x6dc35181eb0686 0x22a41178eab045a 0x17ac02680070676)))) (q (q (q (w 0x4c400784bb0de6 0x17e028810d020a 0xf940138485139d 0x22a402f82bd07ce) (w 0x17ac00385c50676 0x4c400784bb0de6 0x1342fc8051021a 0x9e098800f0976)) (q (w 0x182c351844b1609 0x13bc35286a90cca 0x293c4c387ff0e62 0x1bcc15d82d1059e) (w 0x12ec02680070b8a 0x12ea028c131001e 0x17e098800f0772 0x29c41c581eb1df5))) (q (q (w 0x1b43a980430ef6 0x158c01386a300e2 0x17c3af83ef07d2 0x171419d88a900a2) (w 0x12ec37985eb000e 0x1f42013c131001e 0xddc02181d710b6 0x183c2c483e900a3)) (q (w 0x4c400784bb009a 0x2d0c15c868080f3 0x242204ec7311afa 0xfa41bb809d162a) (w 0xa0403c86a30896 0x3c25d8007004e 0x12ec1dc804d0262 0x13d203cc131001e))))) (q (q (q (q (w 0xec01a806101aa 0x20d43e8831d1466 0x1ffc021863703ae 0x183c246890905aa) (w 0x12ec026884b0b82 0xee15d8131001e 0xcec454830516f9 0x2fc048879c813f)) (q (w 0x1ffc4028d7f0c2a 0x27c437890905aa 0x124c18e80ff00c2 0xec35188330a7e) (w 0xf9c15d804d0b8a 0x61403c83e50ebe 0x12ec00380270502 0x93201dc131001e))) (q (q (w 0x1f440eb8835006a 0x2184351860f0086 0xf9401d87311212 0xa0402680790576) (w 0x3c25d8007004e 0x1441f540358262 0x12ec026860f0b12 0x242201dc131001e)) (q (w 0xfac1bb809d10c2 0xd401d86a300be 0x13425d80270502 0x9e00780070262) (w 0xd61e281fb146d 0xee10e86d904bd 0x3bbc76983bd1c95 0x296c3338e891dc6)))) (q (q (q (w 0x311c48340518dc2 0x164425b405f8f6a 0x36f2030c4af0ce2 0x1e6097820d07b2) (w 0xa0204ec6670699 0xd940d2409f9072 0x282451680e702b6 0x1b844bd87d3006a)) (q (w 0x2232050c395060a 0x2f6307880f14de 0x226205fc3b90831 0x2f2062c3c50fa6) (w 0x22ba05ec60f073e 0x200206ac8ad0006 0x161a06dc7ff001e 0x22ba071c47508fe))) (q (q (w 0x26220a5c131021e 0x18641728863054e 0x32bc27488fb0d4a 0xefc33288211022) (w 0x1bb43928721075a 0x263473486df0dd6 0x1cc4328884f1a0e 0x85a0aac14b118e)) (q (w 0x231c0aa88410b3e 0x157a0afc58b0296 0xaec35284c10cf6 0x213c42084e307e2) (w 0x1cc4328814b118e 0x2874410416786ee 0x231c12188110576 0x22ba0b4c6510296)))))) (q (q (q (q (q (w 0x162c0aa819f935e 0x5a465784e906d6 0x59c68386df0dd6 0x1cc40a588c711fa) (w 0x57c0cf41558a9e 0x231c274836b0b16 0x341c36f81550296 0x62c400415f8e62)) (q (w 0x90c40882e51042 0x1bac376815f195e 0x231c398884f1a0e 0x57e0aa86510296) (w 0x20040bc849f0abd 0x138c0c4818d1042 0x57c2b685831082 0x213c0aa854f11fa))) (q (q (w 0x5561bb814b118e 0x52c46381950985 0x5560aa818506ee 0x52c46384c10095) (w 0x55443e88fd0e62 0x237421741558ca2 0x1c8c35686e70b7a 0x2bc40298e5f077a)) (q (w 0x1884332821d1da6 0x18e413c86a90d4a 0x245400384dd1a92 0x12ac39886f30d06) (w 0x244435185bd09c6 0x246c0a588c702aa 0x1ad466b415f8226 0x23f407589111d06)))) (q (q (q (w 0x11c20b3c1550a9e 0x20845e28bbf06ee 0x26320b4c185032a 0x198463488410c72) (w 0x2ce408d86a302be 0x2efc15d83ad1042 0xc4421483f107d6 0x22bc238855f06ee)) (q (w 0x153c47e8731000e 0x213c13d81551222 0x210432b898c82bf 0xb9404c81790cc2) (w 0x2084400811b09de 0xe740af8189031a 0x213c23883990abe 0x22bc2a788fd02d2))) (q (q (w 0x1cc40aa8911000e 0x644496409982ce 0x59e2a3817482bf 0x247a0b4c24d0501) (w 0x27042ea417981ca 0x78448f84290d32 0x3b419c86c5036e 0x247a0cfc0f50742)) (q (w 0xce40f081a5914e 0x67c4778b9901ea 0x5d42a4816711fe 0x6ee1d080ec833f) (w 0x23fc2bc8c9301d9 0x3bc18a81bb11de 0x59c0cf85490fd6 0x38b451a419f82ea))))) (q (q (q (q (w 0x7ee6a5891e8377 0xce40db88ff0e72 0x1cc65b421787ea 0x200c10b82258502) (w 0xfd419c81b7033a 0x2943638148842f 0x19c0bb82b3129a 0x8aa0bbc45b0242)) (q (w 0x7a4105828100e6 0x85c49081770487 0x1f3c0ce88030326 0x5de1fa8339036e) (w 0x22c4381835b0349 0x59c47f801702ee 0x4f409c8175033e 0x85e3b3833882ef))) (q (q (w 0x85c48f81d70449 0x23ba10bc339036e 0x8961bb83a115fa 0x6744018921042e) (w 0x85e09086cf1162 0x292126c6c901d9 0x19c0a48609056e 0xce40db824d0486)) (q (w 0x6744018193044a 0x5dc10b86d308b6 0x23fc0908139027a 0x2960ba819f02ce) (w 0xce420181b713e1 0x1a403d8281044a 0x1a744224177827e 0x1b4c30281490c12)))) (q (q (q (w 0x23ba10bc66b08b6 0x2dc438741a5834a 0xb240f48313045a 0xa0415d8017042e) (w 0x18245ae8844842f 0x89c2e081e90292 0xa0410b81b71826 0xaec22d86d3001a)) (q (w 0xb2411f8444842f 0x23a448f83130852 0x100c09d82170c46 0x23fc0bb8017080e) (w 0x5de47f82250242 0x2dc410bc3130591 0x89c03981b71006 0x8fe15d81f11d56))) (q (q (w 0x18fc31e85710165 0x137c5e8883f0d22 0xd744078803123e 0xbd447482f3124e) (w 0x100c15d823f0502 0x22c40bb8921044a 0x48400b80050d9e 0x1d9c16440b391fe)) (q (w 0x5de4078313123e 0xf6c47784d3124d 0x15042c583df12b2 0x197c36581e900ca) (w 0x9ac0e782850fde 0x48400b807b02ee 0x179c2a5833b075a 0x1464231822a80cb)))))))) (q (q (q (q (q (q (w 0x3b416480df036e 0xa6c1a283030d6a 0xeb4032828103e2 0x103434b892680cb) (w 0x8bc30482bb05a6 0x200c0348057169e 0x4841d4813f049a 0x6920bbc45b0da6)) (q (w 0xcda0d2c73316ba 0x200c03b80670126 0x10340d2892705a6 0x8bc11582bb03d2) (w 0x170422d86d30242 0x5dc06f8ae5123e 0x2e8c3024093836e 0x3cc14785d707f6))) (q (q (w 0x2b642b688ef0e2e 0x1b3440184f70a2e 0x9ac049837100e6 0x2b9448f85c103ba) (w 0x6dc0bb80df065a 0x116c369800d002e 0x18240a482f88127 0xc0c1a281e90276)) (q (w 0x48418782c90c16 0x19ac22d86d3075a 0x287c110868e81e7 0x1ad40e08577068a) (w 0x10a466b8ae50d32 0xce406f80f3123e 0xeb449180450126 0x23fc05980651242)))) (q (q (q (w 0x18240a488448127 0x82c195866b048a 0x5260db8ae481e7 0x4fc48f80df01e6) (w 0x24c140807b0c46 0x19449086d308b6 0x19647f80b30242 0x1824033813b0499)) (q (w 0x24e09086d308b6 0x1a403d8cb70501 0x5de0eb828081e7 0x110c572829b123e) (w 0x3cc09f806701be 0xe41a24067836e 0x19c43a828103e2 0xacc15480931242))) (q (q (w 0x4840328a0f056a 0xe647f80b3075a 0x4fc06f81490749 0x16c41ad8057123e) (w 0x48400b80391162 0x67c05280b311fe 0x23fc112817502ce 0x5e0ba854902ce)) (q (w 0xe607783150635 0x602032c35903b5 0x78442d406787f6 0x29609186608127) (w 0x2482059c5290aa9 0x19940f480590c12 0x26ac1a2813f07f2 0x22c448f87eb0232))))) (q (q (q (q (w 0x9343e78303062a 0x7740328c23002e 0xa040c98403075a 0xce40d787c3039e) (w 0x2cc290804d11de 0x16619c80171826 0x5c29483f70aa9 0x1cfc026855481e7)) (q (w 0x1f0c203831315e6 0x1640ee83d501da 0x6bc00b85290326 0x220a02cc0f30672) (w 0x101c2aa804d04ce 0x194049893b0f86 0x5c294819300b2 0x24a419c81af01e6))) (q (q (w 0x19636280ec80b3 0x149a079c00311fd 0x2e005856d1426 0x48640181b70e69) (w 0x24a20a4c64f002d 0x1b040a488ff0aa2 0x5620a4c8ef002e 0x24a4411802f0b2a)) (q (w 0x247a0acc927002e 0x3cc29086cb0016 0x249c0ac8339036e 0x482005c0170292) (w 0xa0418987e3033a 0x249c005873901da 0x1bcc0ac86d90e7e 0x22b2005c3390292)))) (q (q (q (w 0x2c3440f40f3890e 0x14a400180d50243 0x5243dd890a8293 0x1bc400b81498a52) (w 0x21b4477854f0aa6 0x2c0d08339035e 0x23a418a80aa8017 0x98449d87c3083a)) (q (w 0x6bc03281cf09e6 0x1102032c00b0672 0x2ae0018909120a 0x56648583cd1269) (w 0x5c48585c71269 0x21b447780050156 0x1f8c39d8017035e 0x64c19c80ed0626))) (q (q (w 0x26c29141678016 0xf5420e826b0232 0xc540d7809303ba 0xce407683130fc6) (w 0x153c0b3800b0326 0x3fc6f389208127 0x23fc0178465027e 0x2c02c81930aa2)) (q (w 0x27e204dc0170126 0x249c490880305a6 0xbc04d841d01f6 0x3b418a809300b2) (w 0x2e00580650502 0xce40d789a500b1 0x1a9c41140598016 0x5c02c86f100cb)))))) (q (q (q (q (q (w 0x1640c9806480b3 0x1eea049c311002e 0x14842aa409b8006 0x24e00b85290126) (w 0x15444f4883b1161 0xf8402c80930bda 0x2c19c81af002e 0x196032801680b3)) (q (w 0x1cf43f1831301d9 0xce400580590342 0x26c07980168017 0x1c44001886680b3) (w 0x24e054816d0e3a 0x24c07987f5002d 0x24e2a980170a9e 0x5c294855300b1))) (q (q (w 0xec05540598a9e 0x242c05c890909be 0x1645cc884b0ffe 0x23bc00280930a9e) (w 0x154c140800b0742 0xdc292403b802e 0x242402cca0b12f6 0x153c57e8905115a)) (q (w 0x23bc1bb8017000a 0x24e39e800b0742 0x219c1f1403b8076 0xc19a83590fea) (w 0x2ad40a4409b802e 0x26c2a7884b11d2 0x23bc19a8359002e 0x24c2a9800b0742)))) (q (q (q (w 0x6cc425403b8076 0x26e2c988228127 0x1449180591161 0xe844778377002e) (w 0x23ba02cc00b0076 0x116449340a992b2 0x5c68c869f1276 0x16401d800b06b2)) (q (w 0xb8c49340ab8326 0x24c331893b0816 0x2c1ac81930156 0xec03280590076) (w 0x23bc1bb821480b3 0x19601d800b0742 0x2c1414d869b0be9 0x5c49081f10896))) (q (q (w 0xec45883f70502 0x16442578e208157 0x9e4471805e81e7 0x26ac6b9864904e6) (w 0x3ee28780f3142e 0x9e418f833d044d 0x14ac6b9864904e6 0x294450b89a31356)) (q (w 0x15b42b9857b01f6 0x248c370897b1416 0xa0405585e70b66 0x23bc1bb800507ee) (w 0x5c45880590742 0x2c42986630526 0xec108803b00ca 0x2c1d088ef06ee))))) (q (q (q (q (w 0x206c6df891e8077 0x16bc39581150fd6 0xec42bc80031252 0xd6400b885311fe) (w 0xec00583a111de 0x1e3c064809a80b3 0xffc71087a70b16 0xfdc00b850f000a)) (q (w 0x1dba032c03b00b2 0x5c04dc44b0cce 0x6cc33181371242 0x249c01d831100b2) (w 0x2ae00583a111de 0xe8447781870f41 0x1640d983590762 0x3ee01d83110016))) (q (q (w 0x16dc48f80411266 0x248422583f71156 0x1640d98663026e 0x5c01d83110016) (w 0x8a40f480fa8083 0x329423582730842 0x1946238a0b00e6 0x2342b6857301e6)) (q (w 0x112c02085c512f6 0xddc00289231242 0x23bc45581b70502 0x198c09b83f70742) (w 0xc4400580590366 0x5c01d80ab0d06 0xfcc1af8bae8083 0x1c044a783a111de)))) (q (w 0x2c3318137127e 0x154c0d0801f0622 0x2a9202cc03b0082 0x103c2d682e10192) (w 0x1c044a7893f002e 0xc440058663026e 0x1042a981a1003e 0x2cc0590076)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,8120885333),(2,67),(3,1139536065151549495),(4,262474118076966323544475885574),(5,106115489759284),(7,16979255381),(8,127008962437172),(9,119860593524869),(11,12952715316),(12,119860593524871),(13,9335160511064878801074),(14,119860593524883),(15,100616253898804),(17,9076757451601916190772),(19,9335065928869056536631),(23,2040039),(24,454910295165706260),(25,8412517030714137452596),(26,67073900716079),(27,563012082942648386),(28,11007057972),(29,106115087106100),(30,8264965571930925563934),(32,123158255534132),(33,139103723774005),(37,125908443381812),(38,139102516093015),(40,37783101304556011257348161),(41,55531041775623),(42,14362001472),(44,1031430427473018932),(45,1248992834102643217118120634384007391632236574),(47,18611342124022021085139948329096462352),(48,563006584109260870),(49,8264965586775205142593),(51,636368282696914510774879305870),(53,62127104729095),(58,88515048620085),(60,7932924208295196221575),(65,3911164655021236592681),(66,46733606707253),(69,277330607474187983474303238160),(70,8389238854),(71,38053735728853417436062773027709943860),(73,10939433012),(74,16948995738812707946740435164724346884),(76,9335137992516649533505),(77,824227458869682263),(78,62129319690278),(79,1031427681042202664),(80,309517050045305520594977464338),(81,6752183931401853780031),(82,1108003718115483700),(84,16912203838),(86,1013427578131193942),(87,2150170652589582706720254156062740),(88,32038969464754120205443078),(89,136354475966551),(90,15089999660526313381934),(91,110016861775403971802210345),(92,8892344059557907259444),(94,69823915560818241501724724),(95,4612145421877625937973),(97,1080989269927714903),(98,14905532219789083598901),(99,2039892),(100,8191223664071712956468),(102,70126147029229946415054908),(103,1787980734951317508),(105,139103255052500),(106,963886880704634934),(107,954868682508107837),(108,100067571884085),(109,1139528367697166352),(110,35738154827823),(113,123160135106767),(114,1031390842704961553),(118,103366039601204),(119,10000425012),(120,123159597719686),(122,10000310324),(123,69822587372734632858738833),(124,14295408692),(126,116558232870965),(135,139103321989303),(137,16711860310),(139,118207835955252),(143,4612172442925298786324),(144,7822131124719290318903),(146,55528894382085),(147,999917328065290387),(148,25995041347460474903707669),(149,8560320698771720159240),(152,139103321989175),(153,876630),(154,16711942230),(155,1040437629077045423),(160,7181492262),(161,20771398479255693815495819495978942508),(162,4501284810151336230943),(163,74357793388417197140197542),(164,9150539923747102498903),(165,1139534415145738326),(166,508963389520404559),(167,2535581008154708453448314188677166),(168,1085494519158989007),(170,9335137994716412035158),(172,9150611997831600210033),(174,4888650045273899197649841059971124),(175,8191286718314182787217),(178,16711942228),(180,1044931881580167208),(181,67074571862063),(187,125905154768936),(188,8264686342705909145617),(191,609133602644171254339820191764),(193,35737148137504),(199,33854018585804027250196524),(203,13503566162689428013134),(204,76473450434700800018342033),(205,20273019115432268041159133887186976812),(209,68009752068149049088393352),(211,46733271162933),(212,1824030971037630470),(213,414377898989232148),(214,56630687834143),(216,2150098845114873774626535595196422),(218,4169459592355054501933),(220,490921499461754888),(221,1393962651314563488336662372927397546437230636),(228,10773132750418941878293),(229,10773348923201055662084),(230,47832447131655),(231,95119098552372),(234,92919806599220),(236,614090803742624650714901151877),(238,125905692565556),(241,77380144830940816575168676),(242,1026915284316102788),(243,1026915284114505781),(250,68177841610799),(253,1026943867255693348),(254,262464748901864310168371920935),(255,309517049787010576661472133124),(263,123159530414133),(267,103366643712052),(268,1035923583082487942),(269,1035927981531652230),(271,8523265057398753345686),(273,309519165296514432325397159982),(280,309518863655463425418335862844),(283,35737685008401),(284,35738087759892),(286,32039855016569794759639046),(295,4058747614811174461495),(298,37783101218977171030482953),(299,7010586989207562256392),(300,837769598262722613),(303,614090803484090946724596883473),(305,62129319985239),(306,51131653275669),(308,1139543211641413805),(309,102266259734690),(311,62129320009773),(315,62129655119919),(317,14362280022),(318,9445818460808271995045),(320,1376296),(321,8560320682279919001733),(325,40047496521092156665494175178307018894),(326,8560329705974398378119),(330,60480052142127),(331,135800693096500),(333,463909248687333417),(334,30239925592079),(336,1139497575264215070),(337,61026586763311),(338,4058562949632722518030),(341,20771337580030681127386425495774412844),(342,62128715735087),(343,2398355985748178935849),(352,4169459613248057253943),(355,101552757571491347288137769),(356,103366039732276),(366,596755108650588332469085413512),(368,62129319952471),(380,131957436039359),(381,463909248888660009),(382,1139547059529613432),(384,262463237818372264576912883718),(391,8560320698774942154901),(392,12282388532),(393,12550823988),(394,12013690932),(397,97867541938228),(398,1139528367697281054),(399,2474706541639984282934696663859250),(407,10847149437785720930344),(408,1107989974219931700),(409,9335088446873300566118),(412,103365100077108),(415,59847953106111429574983815),(420,247725470047789063),(423,74357129229051205103542439),(424,104465886920854),(428,106115557072948),(433,1783520567308533806),(434,32989308706842),(435,1117009266424340510),(436,35738288988177),(438,127005875388551),(441,563012080190808105),(442,309517050155981481438278565918),(449,614090803816416130059610931383),(459,2535581006945192283979031268245550),(460,139100906020916),(461,508963388580700215),(462,139100905906228),(464,139101174472756),(466,103366375276596),(469,67627347927078),(472,869299743725289634),(477,14647106643980540108804),(485,100616321007668),(486,68727060865109),(488,963875881762865213),(493,62129319952422),(495,105015575683230),(502,124807321936022),(510,35737282355232),(512,4362469407),(516,14429978688),(519,1031424931324395572),(521,304565289703692061757137240094),(523,70126220433357937568047126),(524,4612145421877625995317),(525,860288146155643045),(527,1139528367697559616),(530,1080987062784155710),(531,4612185974616713781292),(536,67077793103919),(537,7084410009701508612148),(538,11953940565910712549380),(539,139104932856022),(540,68723839148049),(542,116561924366468),(543,901257829432690476438627319828),(553,463918595878346759),(554,12027736550504854511622),(558,126458200178887),(564,8389378095),(569,15053020595190753755202),(571,80273342496889),(573,153825244147664717502069400768077677871108),(576,109408789782566),(577,123708950962311),(581,68723839205393),(587,123709286187092),(588,62129319895071),(589,136354542321748),(590,62129319837743),(594,51681207705638),(600,68723839262773),(606,7584014415),(607,138544304267284),(611,274854728760860953956114251806),(613,5839167508),(615,8228234263403240612013),(616,103366039478324),(617,9335137974920974434463),(632,247725470450524196),(639,1153060604707446836),(641,563012082741026871),(642,9335137995816192155860),(643,968380035039117471),(645,34088551882759),(646,67624327634982),(649,562979093835259945),(655,563012082607030357),(656,117110606282804),(666,97868145918004),(670,68727060865077),(671,56630687752199),(673,16644759672),(674,37783101322572059034271799),(684,1139528367697477686),(685,980482667179540401472563265577),(686,56631426015279),(687,1139514621251829812),(688,50583642497050),(690,8389492801),(693,9335052421375286984858),(695,2535563671855448907461402672087084),(703,963886881375723584),(704,152464613262206035820603251584587484479532),(706,1139528366354800704),(716,2150170653798545419813133803159582),(717,37480722248663321169739820),(722,15053020597939398524959),(723,1040435979809447988),(724,562985691106377760),(725,68726389456943),(728,968374536339898420),(732,122106119944534163745882156),(735,62127776063527),(737,88859811125191751070040070),(741,1139543212379906212),(742,16711843924),(745,55531914207237),(748,982956431121395484359301439494),(749,1044962119425319062),(750,74357129228998971589320742),(756,9445818439365110898848),(757,558512881428783188),(765,37783064411067312673136702),(766,563017027993190445),(767,9335092938921948667959),(769,2535573579304956571697381873475628),(771,9335043396577402855492),(774,32038969437732522105798662),(776,508963385963290661),(787,4612194960923569856553),(790,116556286443604),(791,123154966913105),(792,72846340956972236466946222),(793,563017031214538760),(794,1744450652739608897727085804568580),(795,47833118335007),(801,68727060570167),(805,3726656680788855595061),(806,9076662876008936013876),(817,869298643609600052),(821,124807187562548),(826,13503521126143398363182),(827,309517049676366141019455471646),(832,1139534415615606868),(835,562979093499682854),(837,797205857883840565),(841,2150079035656135283372299070357508),(842,100615448461398),(844,6936430685860395515956),(847,163),(848,56631426146372),(849,1139537163924217958),(861,135252212474006),(864,8322211925),(877,309519165997544756919495245870),(881,454914145603985449),(882,869289845570257029),(887,9076816018191838306482),(890,55531511914532),(892,90716488089685),(896,72846082535909921343668276),(899,123701836824645),(900,15033090132),(902,46733808115765),(908,2150170653798176453410861072367660),(910,9445602249538486280244),(916,60480052191239),(931,1751936540138848260),(933,1769950938648330244),(934,1787965337157812228),(935,414377898519330836),(936,1751958533056086060),(937,1823994134176776196),(938,29140078370836),(939,1842008532686258180),(941,50583239294995),(942,50583239565331),(943,47832917008403),(944,3186967),(948,463901001746030623),(950,105016045478050),(952,8707894651361397121157),(954,3219749),(955,3252517),(956,83020040822866),(960,3252519),(961,35738154827793),(963,3350823),(964,1769972931565568044),(965,562997787479253047),(966,1783483730447679532),(967,14352044320389790793794),(968,1819512527466643500),(969,1842030525603495980),(970,2150170653798176439900062190256172),(974,81922609545268),(975,2535563672156905509035373742096414),(978,463906499438485545),(980,3252549),(981,247613398103503846055725809668),(984,14942340130748496445506),(985,14942268070955837972498),(986,14610298737421724516418),(987,218259904036963),(994,68727060684848),(995,563012080190849079),(996,963852242866847796),(1001,68723168157741),(1003,262469584900308693211339366420),(1011,1139536064413335652),(1012,1117010369560707136),(1013,123155101302916),(1017,463926291318824992),(1022,123709420126292),(1027,98417364082708),(1028,855784545655709831),(1030,18777495598734823404873837246142365702),(1033,9445746381770133381279),(1034,418881500093120573),(1037,125906363392052),(1042,76473819180403598176731188),(1045,50583239294981),(1055,846732261457567796),(1057,33539064520726),(1059,2150098843603716500108249126813702),(1060,35737684967444),(1062,563012082606809141),(1064,623994323909329235074583462020),(1066,74356059173766546995822742),(1067,56630687973455),(1068,77380586962747861326274601),(1070,59927746158624),(1074,8560329707622524969126),(1080,16711598134),(1081,16712073328),(1087,71335183677954199131553924),(1090,123154966519841),(1092,117110606028852),(1095,29140346839060),(1096,454900949786730537),(1097,123159664599125),(1098,8388878357),(1099,68727664648261),(1101,1008912432222363678),(1102,9076694401207132921908),(1105,2150170653798545419823030749896727),(1107,68726255427636),(1108,1491011),(1109,117110270623796),(1114,42540427911505465924779328036943560866),(1115,262470492295757778017409187846),(1120,495452588222111785),(1121,727939572700690847966047551493),(1128,1002757728983297929059017834500),(1133,1008893186338906177),(1135,1116993323036344440),(1139,9335137994714264248482),(1142,56629546967087),(1143,2064508),(1145,1085494519158644788),(1146,1040432130780553366),(1147,1116972980930379896),(1148,558512880086581315),(1163,62129320009815),(1170,35738289045525),(1186,1035927981732978822),(1188,963883583311110295),(1192,118209782268051),(1194,35738154885151),(1195,56631157776466),(1196,8389378110),(1198,81917978779698),(1201,6308913214),(1202,463909248217432086),(1203,56631157776406),(1204,954863736451006548),(1205,9335137974922383736977),(1208,277331515939669825596911108140),(1209,51682885394454),(1210,34088551882774),(1213,8389361724),(1216,391843407506776071),(1217,4612194960922965811241),(1218,32040039493021579400593414),(1225,60480052568134),(1228,12953329694),(1230,1121500773102117011),(1233,8389509214),(1235,1107986125593690175),(1236,9445872508951535780027),(1237,8389509182),(1238,13429788191944442880044),(1239,67076518060087),(1240,68725785501751),(1241,17613609744133712887074324208645455876),(1242,1992383480595044417540),(1244,212945636062480596847296561156),(1245,1085497268072390820),(1246,30240126828564),(1247,1139536064412590180),(1249,1116974629257904180),(1250,9445872508951536042172),(1251,1080945831702069300),(1252,262470492037476332793191841836),(1255,32038969437732522441342982),(1259,59848580340445931772117127),(1260,35736879661073),(1261,98411995471925),(1262,62129319952446),(1263,16913195132),(1264,32988905766931),(1266,855784546259771542),(1267,168798831569560897371252786711065411289129),(1268,116559037759552),(1271,3911124121526621863942),(1273,116010759012502),(1274,6308741171),(1275,382843355748802580),(1280,269902968825057839341090422788),(1281,2292174756914044807241926277783596),(1284,32989040254996),(1285,8389492796),(1286,35737819299878),(1288,5167955976),(1291,2271904730338006202848682145497134),(1293,100616455315519),(1294,35737349390367),(1296,2150190453584585897409895756611588),(1301,67793163363561775000773786327532978220),(1305,9335097462319832735908),(1307,34088551882790),(1310,5839167541),(1311,486444291267928132),(1316,138552828133500),(1318,56628540227631),(1320,8389255239),(1321,8389492789),(1322,50583239688243),(1323,14942245543610643791878),(1324,9445602264932790042685),(1326,963886876879142965),(1327,130306959974522),(1330,62129319927895),(1331,104465886683271),(1332,1040435979809603750),(1336,1819512527936528430),(1337,1035945576267456614),(1338,20771459326486016259859031747656491028),(1339,262473513614020486333089488900),(1340,633901773896662832674883518516),(1341,68723033874452),(1343,563000536661000252),(1344,77380144848943668265959486),(1347,139103255052409),(1350,68725315878991),(1355,508967235126427693),(1356,1116993323036246046),(1363,1819512527668027438),(1364,9187302803108221173919),(1366,563017031214342189),(1367,68725584339004),(1368,32989308690452),(1369,279807395833728110513388732462),(1370,77379554359460933129224351),(1372,138551351550127),(1376,67076048298015),(1378,8389304373),(1379,47832447229983),(1380,138000991436894),(1381,68725315903508),(1383,10847144930335655264275),(1384,495452589698629654),(1386,7382458423),(1390,67077793439838),(1391,105565935476894),(1396,8523220012051395698710),(1398,9445872513896586518693),(1399,74357461319966529617059902),(1400,60480052568102),(1405,33551491928950896100589612),(1410,495452588557656105),(1411,508963388580618281),(1412,62129320009766),(1413,9445818460806795092077),(1414,68725315657759),(1415,62129320009798),(1416,62129655570480),(1418,62129319755838),(1420,1139516821281816738),(1422,563017030409134125),(1424,8523220012055220961367),(1434,68725181661252),(1441,9445872513900143747260),(1443,1080990368634101844),(1444,68725315715103),(1445,56630687973398),(1446,81922005573714),(1449,6107619350),(1451,62126970511368),(1452,30240126918697),(1455,43985028849681),(1458,1040432131183132807),(1461,954849988797194324),(1471,100615380787239),(1474,8389304385),(1479,56631627399206),(1480,56631627538470),(1481,1139540462862303355),(1482,68725315739679),(1486,9335137974922383736992),(1503,35738154696735),(1511,68723839262751),(1514,454896551270432809),(1515,14905446628856040955950),(1517,532369531816794499237045960839),(1527,9076766473646993752159),(1531,869298093987987519),(1533,1139540462862303411),(1534,508942496047636512),(1538,307042076661112988414421516332),(1539,490942942623146004),(1549,3691388975),(1554,6308716575),(1555,68726255427661),(1556,138553766846531),(1558,68727060865084),(1559,9298185950420471021628),(1561,68725651284027),(1564,8187682863),(1566,68723436593188),(1572,2287643990610569142309),(1574,7181475876),(1576,463926292661051433),(1582,56631425687559),(1584,59380540940324),(1585,56631426277455),(1587,454917440850272261),(1588,59380540940356),(1592,876638),(1593,6308716599),(1599,68723839295520),(1602,562985691508899871),(1604,22542538678277),(1608,382836208453361669),(1613,549711270762787298126807056526),(1618,2271899778577775274351287710793772),(1621,14905446628855839596585),(1624,68726255476821),(1640,508942496182009897),(1641,860288145685758111),(1643,55531042127892),(1644,1035914783298019358),(1645,508966138433806377),(1651,56631426162767),(1657,563017030878896181),(1661,103907406004244),(1666,9335178533710396661980),(1669,88859848225856477404135430),(1677,463918594737496105),(1681,9335178522162772713645),(1687,1062977070912282788),(1688,1153058410315260133),(1692,9445818464107209556049),(1706,52232909922324),(1708,35737819299862),(1711,5838921759),(1716,68009715161149554038136982),(1727,761195758267564177),(1731,9335137996365948010660),(1734,508967236401635369),(1736,35737685082132),(1737,454892702778163205),(1738,68723168157716),(1741,67077591801911),(1742,562985691240636436),(1745,35738154885168),(1749,1135039063399170237),(1752,1117020816129425449),(1755,563017031214538822),(1757,30239120154646),(1763,74355948493288903081893908),(1764,4362510367),(1770,508942495712141344),(1771,170161456337575601869779096912309474443270),(1773,131956831281231),(1778,47833118138390),(1779,56630687997974),(1787,77380587570810235804811452),(1790,68723839320095),(1796,68723839320096),(1798,56630687555606),(1800,130303201681506),(1802,33539064520742),(1805,1153045212618539184),(1806,60480052543575),(1807,60480052568151),(1812,62129185644621),(1813,47832447107091),(1814,563017029335531597),(1815,292763115857453076),(1818,56630687957060),(1819,2515298598550835422096582739853378),(1824,1026943867255709734),(1825,84023517582450822507380754),(1827,7382720599),(1829,262472003526792244406432153644),(1839,262460819745340580137078677510),(1840,123159933731020),(1846,14161494171),(1849,67077793480783),(1851,5839142991),(1857,46733606690866),(1860,68727060881470),(1864,6912958551),(1867,1108003718115508390),(1873,454899300049428500),(1876,81922005590101),(1878,2150098845719447346883892655210500),(1885,118210252169382),(1886,463904850171043881),(1897,7382507579),(1898,62128782958640),(1899,283753167957860360),(1901,68726724976693),(1905,68727060881502),(1906,508942496182009901),(1909,262474118076930293647676858374),(1910,105007723020320),(1913,1819512527936544812),(1918,68726725025851),(1919,141304224686144),(1924,824241202765029470),(1928,26391030702085)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2691904 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7a42ca8a9906a1 0x16449a8b091dc6 0x1c0409b894f127e 0x5c00f86630762) (w 0x2c1d088ef06b2 0x1042a981a10622 0x153c020401f8076 0x207c2ca8ee280b3)) (q (w 0xe84477811b00b2 0x7c001803b0016 0xcc09f4065802e 0x684188806513ca) (w 0xc04983b10cc6 0xd6400b8041003e 0x207a019c03b0016 0x165406480658a9e))) (q (q (w 0xcc2078add0b16 0x10401d80170006 0xe8447786e1003e 0x16448189090016) (w 0x24c3318701026e 0x1040d0801f0006 0x5c005803b0622 0x23bc04d89088017)) (q (w 0x1a7c07c810f0e02 0x2c00b80030342 0x16441e2814e803f 0x2b745328e8915aa) (w 0x3e40018905000a 0x4c447786670dc2 0x5c001801f115a 0x3832019c00b01f2)))) (q (q (q (w 0x271c05c881f0216 0x7c456869f0066 0x2c07c80170006 0x23bc75489c2803f) (w 0x2c07c801f05fa 0x7e2a980170a52 0x7c00580f911fd 0xce06f84ca803f)) (q (w 0x5c00f803b8016 0x10603d8280803f 0xdb201dc03b002d 0x19c0d140598622) (w 0x1c7404885b50b5a 0x1dc0d080930232 0x2cc0a4800b0f3a 0x16445685ff11de))) (q (q (w 0x1e7400f862d1206 0x5c00580f90076 0x1a0c12f828080cf 0x1ec05e40ab89be) (w 0x1ffc01b89010156 0x142ff88ef00ce 0x5c31689050126 0x7c4818059115a)) (q (w 0x2c07c803b0f3a 0x24c05c812080cf 0x17fc4778067138e 0x5c3ce8059115a) (w 0x3e401d89030c5a 0x14a42aa801f0016 0xee00580f9002e 0x2c07c80331205))))) (q (q (q (q (w 0xec017801f002e 0x30426280a68017 0x67412d82ed0dca 0x2b14005401780fa) (w 0x1b042a5827a803f 0x7e06386d9003e 0xa02019cd951255 0x7a451b403b8492)) (q (w 0x3b6c19087d680cf 0x24844dd86391416 0x248c19d88a90896 0x1ee0df891f036e) (w 0x10d411081b1146d 0x4143a380938f4e 0x6f40df807b0a6e 0x2604491833b1152))) (q (q (w 0x13c44e740a7860a 0x2604491833b1152 0x1ec04940ab860a 0x6fc05385010e8e) (w 0xc4c080ab037a 0xc14491833b1152 0x1444325889080f7 0x24e42c84290062)) (q (w 0x29e2d185a11cc1 0x63a055c2ef0521 0x2e66cd80b38972 0x10c205ec6af13ea) (w 0x123c2cd40c183ea 0x6241b38820818f 0x3262a785530a92 0x200440580030ffd)))) (q (q (q (w 0x10cc07c818d01e7 0x15c1ec83570da2 0x46c188807714ce 0x1de06483e10a92) (w 0x173c2e986a11401 0x12c48885bd0e0e 0xa040018a730266 0x246c565895281f7)) (q (w 0xa2a07dc0fb05fa 0x2d1c4ab808f0b16 0x17dc48086b10b76 0x240c2258b8f0bea) (w 0x275c0f480fb11fa 0x6340798091067e 0x4fc2a980df01f2 0x2d942a4845d00ee))) (q (q (w 0xc4400680450906 0x32408d869f030a 0x23dc00187c880ef 0x3d4077879d0a92) (w 0x23e08d813f0aa6 0x14d40db8cd304ad 0xa04048c3110796 0x15240c680f31afe)) (q (w 0x1a409d854f0aa6 0x32408d8077011e 0x173203bc69f030a 0xbc2a888271bce) (w 0x46c07f8189105e 0x2a2047c12304f6 0x243c5438595077e 0x208c03b808f0246)))))) (q (q (q (q (q (w 0x2212047c0770236 0x61407a813f00fa 0x24203ec08f00ee 0x35fc140869f00d2) (w 0x23c0c68803027e 0x243a048c077030a 0x2a647f80d3097e 0xe94178828717b5)) (q (w 0x23bc04e855f124e 0x7a41d68cd306ea 0x1b5c2d880790662 0x2d9449080a90a52) (w 0x37c07c80ef0fd6 0x208c0c688030122 0x140c283111246 0x1f404780770d3e))) (q (q (w 0x1342ac40778312 0x1b0447c4079915e 0x23e36085ea80fb 0x29a048c6a30665) (w 0x3ac00540a78b3a 0x3e635f834e8193 0x25c207dc6bb10a9 0x3400b410b8c52)) (q (w 0x4660178382802f 0x285a090cb490d81 0x18a465241378c56 0x53e3c586c08293) (w 0x47a0b3c2990529 0x1b840b5411f8712 0x186228806082d7 0xa020bac4151405)))) (q (q (q (w 0xb9c14041818c3a 0x61e1748280830b 0xa020c4c2eb0501 0x73c140419f83a2) (w 0x68e17a82808343 0xa020d2c61b0501 0x183c14041af8c32 0x70630982808367)) (q (w 0xa020e7c2f70501 0x20414041d185be 0x1fe03f82808103 0xa020eac1d50501) (w 0x80414041d78476 0x786101828083b7 0xa02100c2050501 0x74c14042038412))) (q (q (w 0x816120828083a7 0xa02104c2330501 0x81c140420b846a 0x8461238280840f) (w 0xa0210ac2450501 0x87410c42218496 0x79610e81e48433 0xd14080830b1d59)) (q (w 0x282a10ec3b70696 0x17820dcc3930372 0x68c110422582ee 0x8ce18885208453) (w 0x11dc47b85530fd5 0x1acc37b85d0846b 0x22a11dc3270652 0xa7c05e408b9872))))) (q (q (q (q (w 0x2c741a3834b0616 0x2f637083b91b36 0x8fe2948027150d 0x90603f89510469) (w 0x9da121c6d71d2d 0x1d6c3a94245857e 0xbc00f88cc848f 0x6240e8826a8493)) (q (w 0x76c15483508497 0x640098234849b 0x282c48e4013803a 0x282407080a08033) (w 0x20a44168395006e 0x1b6a00ecd5f1062 0x294c4bd82578ae6 0x412a88c284bf))) (q (q (w 0x26ac66c882c84c3 0x1b2457742679692 0x3fc1a88357075a 0x9de36a820315d2) (w 0xa0640f854f1045 0x22142c2770b2a 0x50c12a822d089a 0x260c1d982d10c82)) (q (w 0xe2420c8cf302d6 0x20c441488190dc2 0x1c411641438542 0xe1400487530517) (w 0x3344081810917ae 0xefc6f282ad05a2 0x98406740098b2a 0x11a4556878d0f02)))) (q (q (q (w 0x242c288d70dc2 0x50c2ca8c2518e2 0x1c446140098a52 0x50e3c080cf0002) (w 0x3fc10f866f06c5 0x50c2ad8e4716a6 0x1a7c2ca8c2518e2 0xa1400482810676)) (q (w 0x2625e80050676 0x1a0c150801d102d 0x15cc2b0401d800a 0x1e445f8b5302e6) (w 0x2d2423482230a52 0x2b1c6128079117e 0x12f4004801d0b2a 0x2600180050a52))) (q (q (w 0x140b9c39504bd 0x25641e183c9097a 0x14a435189410b2a 0x2dfa004c009104e) (w 0x2b442fb826701fe 0x165415088310896 0x199c2f3868305c2 0x2424c801d0012)) (q (w 0xc9401481ca8013 0x1e241c08307187a 0xefc20c401d8eea 0x88e1c28ee48053) (w 0x92a12fc1d51155 0x9861218221062e 0x75607a81d50671 0x2a2120c2030481))))))) (q (q (q (q (q (q (w 0x251401d40a981be 0x1de4490426782d2 0x154447f84f9005e 0xd5c20d82208503) (w 0x6240b4428586a2 0x236c464428f8302 0x154447f86c1003e 0x8942508850852b)) (q (w 0x147c48f81a50bbe 0x23fc36482590af2 0xa3c493801504ba 0x3ac6ce40158082) (w 0x6940b4827f0592 0x86c02080151c82 0x2324017892103d2 0x1b0429480d3003e))) (q (q (w 0x22c412d855111fe 0x6040c48210802b 0x541dc84250437 0x232401789211162) (w 0x69448f4015803e 0x249c3a186dd161e 0x1b4401789210436 0x4ec51e83ca8437)) (q (w 0xeb47448927051e 0x86c10387eb133a 0x2484225801f002a 0x1b0429480d3005e) (w 0x5614a855111fe 0xc5413581e10469 0x214c054831b0626 0x4ee0ed8aa881a7)))) (q (q (q (w 0x23fc2948a3d01a5 0x247a069c0150aa2 0x6040d28927161e 0xe411a80410076) (w 0x34c01789210896 0xbc28189208437 0x23fc360801f1192 0x1a2c10842258aa2)) (q (w 0x232411289270302 0x154447f86c1003e 0xd4210dc21b01a6 0x34c10d88b119a6) (w 0xa541408853002a 0x28f40bb81fa802b 0x154447f802f1242 0x5600a80d3836e))) (q (q (w 0x200c21084df1c69 0x6940b481870506 0xbc490828f124e 0x7ee5ca86c0830f) (w 0xa3c09dc13b0075 0x61c09d421b8302 0x249c48b891f034a 0x214c0fd88230436)) (q (w 0x7c464802f1242 0x5403f855111fe 0x694061413b81a6 0x34c09d82670302) (w 0x248400a800d00fe 0x18c326400d805e 0x154447f80a90d82 0x7c46485290da2))))) (q (q (q (q (w 0x41411e8b34802b 0x13e40a78b4b08a6 0x22c40b28e910d82 0x7c4648923002a) (w 0x24aa00ac02f1242 0x3ac47f4063886e 0x17d2054c0150aa2 0xc2418381bd1442)) (q (w 0x38bc19283290d66 0x2484225892311c2 0xe24054800d005e 0x3600a801f1192) (w 0x5633380a31629 0x36294800d00c5 0x31fc61980b700ed 0x2c74245805e803f))) (q (q (w 0x1f6400f85b91956 0x112c748808d0f62 0x14403080030dc2 0x346c458892311c2) (w 0x24a42948a871256 0x5dc455401f801a 0x247c0a482730b52 0x92c69c406391c2)) (q (w 0x2bec024835d08da 0x387c58e8d0b0cca 0x12622586e11722 0x12402f818d00c5) (w 0x214c1c78a0b0c72 0xcec1f0874111fe 0x18474884730f0e 0x249c00f844b011a)))) (q (q (q (w 0xc49188e100a2 0x344948a871256 0x17f4213401f8a52 0x7c45883b91b36) (w 0x14a4543892b0dc2 0x26aa00fc00d1252 0x1f4c2258427049e 0x14a4543892b1162)) (q (w 0x2324005800d1252 0x8240954049803e 0x247c09f806903ae 0x7a41038b8f01e2) (w 0xf4c08d83ed06a2 0xcbc2ca88231332 0x3a4404684730f0e 0x23fc49188e10896))) (q (q (w 0x2a1c49580610006 0x232400689290a52 0x126024833b003e 0x10d2031c595019d) (w 0xd4403481e9171e 0x26641e9811b027e 0x232400180631046 0x3a443da87a9003e)) (q (w 0x24ac030844b011a 0x14a40068929150e 0x2722031c92311c2 0x11b411781ed058e) (w 0x6f40388c3d0456 0x2384491878f0f7a 0x1d5c1ca89e08147 0x18c06f80f1008a)))))) (q (q (q (q (q (w 0x3a4404684730146 0x23fc49188e10896 0x2a1c49580610006 0x3449480490a52) (w 0x18e00f88c90016 0x6c43a980710455 0x14fc75e8e2b018a 0x12403188b103e2)) (q (w 0x238400f88c90016 0x24a4543892b1246 0xf2a00fc529001a 0x165413b404982ee) (w 0x248408d80639046 0x286c41140a3803e 0x80c47080290832 0x97c47f40299242))) (q (q (w 0xeb43f588230242 0xd5c1a981150236 0x80c36a831100b2 0x18a054c01f1242) (w 0x80c051835107a6 0x2a401488c91242 0x14a4543892b003e 0x226a014c00d1252)) (q (w 0xc4420c88c91692 0x23841a88357075a 0x1b542948a871256 0x8c47f40639242) (w 0x23245ca88230006 0x248436a88530016 0x14a4543892b003e 0x200a011c00d1252)))) (q (q (q (w 0x64c0c888c90872 0x8ac0788069027e 0x46c03181e90426 0x24ac00f89211046) (w 0x8c0df8529150e 0x24a4014800311fe 0x50c3c640a3801a 0xcec49181e90d0e)) (q (w 0x11a401181bf187a 0x7c01480a30b2a 0x344948a871256 0x2c8403140a98a52) (w 0x28c2ca80a9016f 0x34494801f1242 0x2a605b89208147 0x144c25a8009031d))) (q (q (w 0x5b401189730a72 0x165461284691346 0x2a1c495801f0052 0xa600689290a52) (w 0xc643c881a90fd5 0x40c10f835504da 0x84c01480ff0212 0x309446483ad0152)) (q (w 0x16545608b4908d2 0x1b84491885311c2 0x24ac00f89210daa 0x344948529150e) (w 0x178c52f85268053 0xc47f80f10876 0x1b2c18c87eb03be 0x14a4543892b0dc2))))) (q (q (q (q (w 0x23d4051891f0b82 0x208c08d80630426 0x248400689290052 0x10644644063803e) (w 0x18c1aa83ad07a6 0x238401488230236 0x24ac00f89210daa 0x344948529150e)) (q (w 0x1d7c6eb40238046 0x1b8463983c10702 0x249c25e8173060a 0x248c470807b039a) (w 0x1b8401188b1006a 0x344948a871256 0x2b3c05040298a52 0xd4014801d0efe))) (q (q (w 0x1b8449188e10fa6 0x2a1c49580231162 0x171400689290a52 0x1f1c1184029803e) (w 0x1ee1c780638772 0x2384014800b1192 0x8c458801f1246 0x24a42948a871256)) (q (w 0x392c0cb4029801a 0x1f9437086470c76 0x247c4918a530f26 0x1b8401a87d30052) (w 0x2a1c495801f11c2 0x22c4294800d1252 0x71c63340a18046 0x1ac429c83bb1b26)))) (q (q (q (w 0x284546859114a2 0xa448f89230f1a 0x1b8401a83050fa6 0x24ac01188b111c2) (w 0x14a40068929150e 0x1d7c2858dd68143 0x31cc1e083810b22 0x248c47083050142)) (q (w 0x24ac01188b10dc2 0x344948529150e 0x1f1c32381368143 0x366c129837d1dfa) (w 0x5ac0c740a38dc2 0x1b842fe8d9b0f8e 0x1644051838f0772 0x2c46489af0b1a))) (q (q (w 0x22c4014891f0142 0x2384370801f0046 0x24a42948a871256 0x20409f400d801a) (w 0x80c0e08220803f 0x5e04380168047 0xa6016802b1379 0x8d2016c3811561)) (q (w 0x10403f82050072 0x28624a810a810f 0x28e10181b310c9 0x16aa054c2850075) (w 0x157438c40b7877a 0x2bec39189931346 0x1742061c6e10b7a 0x9f2067c649038a)))))))) (q (q (q (q (q (q (q (w 0x151c6fb40d38416 0x9a432c80ab094e 0x2ae0d184050762 0x1034202819307bd) (w 0x1fc0f340f18746 0x40e0f482210422 0x194445a85051389 0x3ec06980aa8213)) (q (w 0x1b5c09181db1632 0xec41fa8aec8157 0xd5c75d82150d8a 0x48c36b813d0156) (w 0x422055c1a3173a 0x22b2069c8e70c16 0x4264628131021e 0x43e328801102b9))) (q (q (w 0x177a033c3ad00cd 0x8d2090c65d03a6 0xc64095c04100fe 0x4de0d083a48263) (w 0x4ee08a80ef0c99 0x4be103812f0b61 0x243a09bc39d026d 0x554003413d801a)) (q (w 0x41c0fc8964829f 0x1bc5ab4165889e 0x5ce32a887e80df 0x47e016810b023d) (w 0x33653f84210199 0x29da0c0c1d102d1 0x28244de802d0726 0x48c12080a8830f)))) (q (q (q (w 0x6cc2e0828d0406 0x12846d583388323 0x5dc2ef85e1061e 0x1aa0cbc5c10366) (w 0x1124236406b889a 0xc3a0d4c4d500da 0xc4c37741b18cd6 0x716788882a837b)) (q (w 0x42a0e3c1230661 0x73637e86fb0aea 0x232a0e8c3050a25 0x52476d41d78016) (w 0x110c093414984a2 0x49e034812b08da 0x1b242a084cd0c11 0x48c101824313e6))) (q (q (w 0x4aa0efc4570da6 0x704101826112a2 0x7ee091813e83cf 0x81634f819309a5) (w 0x82e1e282a30e4d 0x1d8c28e80290e95 0x142858e430252 0x371a094c75d060a)) (q (w 0x1a7c136838519a6 0x1a7c39980aa8437 0x100c3628d228157 0x1b40f9822a8443) (w 0x79e34f81e6844b 0x334c135831706a9 0x4840ed822f8d3e 0x150a090c3ed06a2))))) (q (q (q (q (w 0x165c4e442418a96 0xa742df82a4849f 0xe4c3c64251878a 0x1a7c13542538702) (w 0x96e34f8ab484b3 0x157a130c69f1631 0x1a7c53c42698d3e 0x9ce34f882484d7)) (q (w 0x334a13bc69f0761 0x1a7c4b5427d8d3e 0x87e34f821e84ff 0xb7207bc69f01ed) (w 0x1a7c47342818d3e 0xa1634f876c8507 0x92a146c69f1139 0x1a7c069424b8d3e))) (q (q (w 0xe441bf8a7681a7 0x3ac0d38327006a 0x269c4fa428f860a 0x39c31a42958606) (w 0x10f214cc30501c2 0x5a42f2807f0c62 0xf6413e818903a6 0x48632881af0242)) (q (w 0x41e08381010e99 0x59e0f681670459 0x170410181b30c01 0x74e1ec8d688313) (w 0xd520f6c209027d 0x1b540c983d30442 0x82608d821f0746 0x80c1ab81310151)))) (q (q (q (w 0x126a098c6d50382 0x24a4120891b147a 0x45608a812a8443 0x8f20b9c1e302e5) (w 0x78e27c85151d22 0x2c619180b1064d 0x2c42122cc050489 0xb443338a6513ce)) (q (w 0xa7e0228234853b 0x4f2152c4ed0025 0x90411082a78aa6 0xc1415182508443) (w 0x9461388a968483 0x3e20c4c6d50311 0xd442c581e90902 0xf4c283812d1e12))) (q (q (w 0x3b5c21840f98cce 0x1a8c4a0412d857e 0x52e0a588c68547 0x2772122c2451391) (w 0x30426a84d90826 0xca20fac49d03ea 0x2432154c88f0c22 0x7f42f941098212)) (q (w 0x52c48e41fd8be2 0xaa612882a88297 0x7ce22781f30bed 0x302154c6670551) (w 0x88419283010d5e 0x5bc0b88958855b 0x84e109880882df 0x2bec4e488ed1355)))))) (q (q (q (q (q (w 0x184748808d14f6 0x11aa158c02d0896 0x9435b85c30a5e 0x61c3db80010052) (w 0x94c3c089bd060a 0x136445140019412 0x37541058ed50dce 0x88460d80c10482)) (q (w 0x28240a983ea830f 0x61c775837906ca 0xee46ac82230a16 0x7f20a9c305141a) (w 0x199c35786b30182 0x4b4725879e830f 0x1b8455682550c66 0xe4c3248a0a825b))) (q (q (w 0x1e603c88be8417 0x88e50482751379 0x33a0adc15b06c9 0x109c30140cf8b7a) (w 0x3a44225808d00c2 0x1ec477982648483 0x234748897b0562 0x94e1c4844b00c2)) (q (w 0x282158c8950561 0x59c4e440a18766 0x23402f814900e6 0x6fc61e80c28293) (w 0x3a44030808d0292 0x52622582210006 0x33c0dc807300bd 0x3a44030808d0292)))) (q (q (q (w 0x33e22582210006 0x1ada04ac095146d 0xdfc19241498b92 0x52419141b9860e) (w 0xace0a5890e8293 0x34ba15ac10911fd 0x28c45642b78366 0x23c48a42b99202)) (q (w 0xc0268108857f 0x31a2163ca870566 0x231a169c8970c8e 0x29ec08f40ad815a) (w 0x15b41d68128823f 0xb664a481308253 0x4f448e80990565 0xb7600280be85b7))) (q (q (w 0x208205fc0bf115d 0x4c408d8231077e 0x24644898915000a 0x2fe00280bf0712) (w 0x2fc16fc54f0159 0x2fe09e891905b6 0x146e482991b21 0xa661dc850b060a)) (q (w 0x22c2170c549017d 0xb8e49081e70532 0x2542b987b30189 0x294c070897b0292) (w 0xcc1ca8ac5024a 0x1bcc1828923000a 0x79c45886e1006a 0x28da019c9271242))))) (q (q (q (q (w 0x3c441183c70206 0xcc4958eff040a 0x22c417188c90346 0x249c48f81e70382) (w 0xce05f82e11242 0x46c47e89db06ad 0x80c6e488210a9e 0x244429e82b30daa)) (q (w 0xa644574095827a 0x14f41598095017f 0x25601989131222 0x1d40fd40c58a92) (w 0xc0c09583ad12ba 0x48c121895106a2 0x54c45840758406 0xcc002884d00ea))) (q (q (w 0x247c4908923012a 0x1401b4075818a 0x8d2081c92301e3 0x46410a845b033e) (w 0x1b2417c812b030a 0x90c75d8951043e 0x466101812303be 0x13ec0ba80c10f29)) (q (w 0x6e466b86ad1c52 0x88400280eb0446 0x151c47f81258852 0x232408181191162) (w 0x248c490891f00ea 0xcc3418095018a 0x19f44a485da8067 0x80c0c480a3028e)))) (q (q (q (w 0x1d62e081b30daa 0xb843418913017e 0x2562a482df0066 0x146401086ad051d) (w 0x28cc2f08421087a 0x171407589bd036e 0x151c47f8ac51256 0x1b4c2e081911162)) (q (w 0x4f449189210366 0x32010c033012a 0x25601080338a9e 0x73c079818b07dd) (w 0x207c01183bf0576 0x4c44b4811b00fe 0x1b6404a890901aa 0x88401080030a52))) (q (q (w 0x4c408a82288047 0x3543f481c10406 0x1b6401180331212 0x88401080030a52) (w 0xce0218a488047 0x8429480a385ba 0x386c0338210817f 0x68c39e881f1026)) (q (w 0x2fc15a87e9161a 0x8c04a89090382 0x3400185290db2 0xca011c2210042) (w 0xce0108529109a 0x2404019853d0569 0x840018023012a 0x132416c40238442))))))) (q (q (q (q (q (q (w 0x35415c80750312 0x28c019c2210b8a 0x8840018023012a 0x5a2033c0210a52) (w 0x204c12d817300fe 0x1eaa03ac1a30e7a 0x3cc5ab806b0052 0x1b6403480810c66)) (q (w 0xc3708529000a 0x105c4ba406b8442 0x37c035813f01fe 0x1d448480010a8a) (w 0xd400e877f159e 0x1b84586881f0fa6 0x19c15a89e90fd2 0x6cc04a89050066))) (q (q (w 0x1436c80230b8a 0x8400680030a52 0x153c53940018442 0x84294800d0002) (w 0x1ccc06940018442 0x8e2f38000803b 0x282c12982b110b9 0xd62a7813c8067)) (q (w 0x884524823f00f1 0x1f4c482824080cf 0x19c00080d50006 0x19e1108035000a) (w 0xe2448280050065 0x1b6400080030fd2 0x3bca019c0350442 0x6341f883eb0596)))) (q (q (q (w 0x136c26b87b1070e 0x1a4040846d01b6 0x112c74882bf000a 0x88420f80230546) (w 0x1ae01a80331492 0x13c4da81c31cbd 0x38742fa8b4b0ce6 0x364435986b50612)) (q (w 0x8e40d6844b1092 0x654035813f01be 0xcec0d6831d0236 0xafc01182a300ce) (w 0xcc5248a87083e 0x2daa019c221006a 0x1e1470d832f07a6 0x24243d8873d0346))) (q (q (w 0x234030809b1d22 0x19c19d80050896 0xc48280010066 0x601a8221027a) (w 0xf8400086c10569 0x2972000c0350066 0x13e0008033806a 0xd4000808511f9)) (q (w 0x3554154859880c3 0x5478480eb0966 0x1418e81f50236 0x3b4c524891511fa) (w 0x88416d89190cce 0x13c03080791b92 0x8c01a80011226 0x13c15940158442))))) (q (q (q (q (w 0x22c2000c001002a 0x14a414c40158a92 0x102400080150002 0x12b43d8404f8002) (w 0x11bc23585710aee 0x1d4c01480250a3a 0x2c40d380eb154e 0xf1c0b283470202)) (q (w 0x841828a4d000a 0x151c2a488ff1246 0x2c42030c0010a52 0x147403789ad05ae) (w 0x1f6c3cb81cb0052 0x1e343c987890eee 0x69c075812504ea 0x199c3948ad50162))) (q (q (w 0x1844118205124e 0x151c495892311fe 0x29341f080050a92 0x42948021060a) (w 0x15242a3820e8053 0x13c000802900c3 0x2322014c001002a 0x13e00085491b92)) (q (w 0x247c0c38121124d 0x24ac2148239064a 0x3ac56289f70436 0x232441188ff070e) (w 0x8402785490a8e 0x48c36b82210046 0x14a4014833b0266 0x8c05540218002)))) (q (q (q (w 0x13e01080290002 0x23fc0278ac51255 0x13e00085470a92 0x8d432e803f03b1) (w 0x254436482770c3e 0x1b641218ebb0152 0xa409186d70046 0x2b14495804f0042)) (q (w 0x3f4110854911fe 0x2fda01fc0010a8e 0x3ec1308723030a 0xfc0f481db0756) (w 0xa409186d703f6 0x13c49386670042 0x2b1449580231242 0x42a3854911fe))) (q (q (w 0x38dc2bb8c06807f 0x200c26f817f0d1a 0x3ac562803f033a 0x199c47f86d7000a) (w 0x3c242c785970b16 0x249c07c88230246 0xa40118921009e 0x42a485470042)) (q (w 0x20431781268043 0x249c784858b0042 0x8c2a48921009e 0x600080290246) (w 0x8600082bd01b9 0x11b42e58ce71241 0x1b47398449124e 0x15c448f859b1392)))))) (q (q (q (q (q (w 0x24ac2118301036e 0x1acc1838e2f1d46 0x8419481ab0d5e 0x3a0c0758ac50e1a) (w 0x860008005070e 0xd54376820d07b9 0x8e5fd871706ae 0x151c464802111fd)) (q (w 0x2010c5290266 0xdfc0a24029846e 0x183408088470dd2 0xc141e38349068e) (w 0x8201fc001000a 0x1da441140218a92 0x152400089211162 0xa0c52c81a6809f))) (q (q (w 0x314475e891f075a 0x277c399892111fe 0x13c0c985490a8e 0x2c12033c0010042) (w 0x1ae0008a510ce2 0x29d42ec83210449 0x1e340e6806b0ade 0x24846288ebd0782)) (q (w 0x15242a388ff1246 0x1a0c0028b590dc2 0x19e000806703a2 0x3ac28b8577015d) (w 0x2c142f984470d62 0xad449383db0cce 0x14a400281f10282 0x151c2a4800107c2)))) (q (q (q (w 0x2482036c02102da 0x7cc2ec406f8a92 0x23fc493856f0cce 0xf040e8806b0f1a) (w 0x7c475e806d0282 0x15242a3804f00de 0x4033800516b2 0xfc418404f802a)) (q (w 0x249c00e891e807f 0x1ccc049401d8a92 0x842a4801d124e 0x19e2a3804f0002) (w 0xad4033894b007d 0xfe01083e10a8e 0x1c9c373866d0ab5 0x40028c730e4a))) (q (q (w 0x163c22a880c80d7 0x1d5c3d7806b0b2e 0xd244ba8101020e 0x142a48823078e) (w 0x14a4182804f0bce 0xf842a382b51922 0x4cc01f80010042 0x19c4ef403f8a52)) (q (w 0x841f08547056a 0x5f4094856a80cf 0x14242d0801b01b2 0x64c08e816d0a52) (w 0x13ec0cd406b8042 0x178c21085190d5a 0x14244865b0b36 0xf3c736817a80db))))) (q (q (q (q (w 0x115c0af80970a82 0x1ac03680a70026 0x170407281b71006 0x247c1c8837f137a) (w 0x152409281a701d6 0x4740c9806713be 0xad45ac8133007e 0x401083e10a52)) (q (w 0x151c02786d30442 0x2d0a01fc01500c2 0x13e564829519f6 0x169426d842316bd) (w 0x24840b38793009e 0x6e400e891f00e6 0x32404988030eaa 0x14493873304fe))) (q (q (w 0x4cc09186d70042 0x760008529007e 0x6e44f785770489 0x163c0f980eb0552) (w 0x3c243338c510b2e 0x4cc09180051242 0xad400e8001007e 0x14a401083e11256)) (q (w 0x178c403801a809f 0x93a00dc43d0026 0x1abc14a85710182 0xa440db83270e9e) (w 0x9b400284890112 0x18611080eb0372 0x1c5c3618bef1591 0x18400d845701c6)))) (q (q (q (w 0x197440182ed002e 0xc448f85c101ca 0x13c10f83a301d6 0x208c2a382b5003a) (w 0x4cc09186d71256 0x14a401083e1007e 0x5e2a482210002 0x3dc37181791005)) (q (w 0x87c10483a30ada 0xf415a80f91242 0x5b42a4854713be 0xf841108001002e) (w 0x2b1401f81230042 0x5e2a4854711fe 0x6e1dc8387055d 0x11ea00ec0170069))) (q (q (w 0x365430680e101ce 0x41828981000a 0x144c35a8e768043 0x50c3ef878d0cea) (w 0x268c2348005019e 0xc600089590786 0x246201ec0170279 0x13e00b803f85b6)) (q (w 0xb1c3d280910086 0x7406a80011492 0x2b2030c0170442 0x7401e80d50962) (w 0x19e03080170442 0x3844bd815b108d 0x146ca83950c1a 0xc48283051302))))))))) (q (q (q (q (q (q (q (q (w 0x18400080d500ce 0x186110801d002e 0x35401e82990159 0x19e1108017003a) (w 0x6e000801b0569 0x6c48280830041 0x35403080670006 0x8840008017003a)) (q (w 0x5c3fe803c8037 0x12442b882448043 0xab438681ab0352 0xe1c1838ea31c5e) (w 0x2b40278e8301d6 0x14010850f007a 0xcc00b89150002 0x31fc0854021802e))) (q (q (w 0x15ec08f81610306 0x4529897b02d6 0xecc12b4033872a 0x294c4bd816b0f8a) (w 0xb443138395000a 0x1654018404f8002 0xc6010801b0676 0x364462e80e71369)) (q (w 0x259c35a86b10a02 0x6b400d833b12ae 0x1a450840618042 0x66402f86810502) (w 0x36c030858b0b22 0x6b418e811b0052 0x10c539844b1d22 0x6c00b80050b8a)))) (q (q (q (w 0x74484890d120a 0xf411080210006 0x31842778b0a8053 0x29cc6d880db1c3e) (w 0x24040df804313b2 0x242401e87310052 0x243400080170db2 0x8840108003003a)) (q (w 0xa7435981b48053 0x12f45398b4704c6 0x5c00285c50086 0xc00e890d0002) (w 0xa434182210042 0x10c48b8a72807b 0x2434014803d1202 0x84001801d002e))) (q (q (w 0x171401940298442 0xc2446840338052 0x30f43c8802b0d6a 0x82c4488bd50476) (w 0x5ac4828005037e 0x7437083890dfa 0x88400080210006 0x13c019402b8052)) (q (w 0x74014802b1202 0xa611080210006 0x84001801d056a 0x17a410f402b8442) (w 0x4f408d83d30e7a 0x33c40f89991206 0x241400080050062 0x6c00b80290afe))))) (q (q (q (q (w 0xc00e89090056 0x30ba018c2210042 0x8d409f83ed0ee2 0xc640db80df0c72) (w 0x30f40168edb0702 0x84c36a812d06aa 0x240c0b6811b07a6 0xc44f4809b0012)) (q (w 0xa42bf802b0de6 0x84001801d120a 0x4002801b0676 0x1d2a000c0170442) (w 0x16c3b182c50516 0x113c18580cb0222 0xbec3398a0d0696 0x14460867103e2))) (q (q (w 0x151c01a40098772 0x6e00081bc802f 0x7600083991351 0x1512010c0010095) (w 0xa619d88a90cce 0xc2c1a3852d063d 0x1b8419d88a9072e 0x210c12a402b8b1a)) (q (w 0x36dc3198a0b0a62 0x1b844ac802b0c82 0x151433784bd0052 0x26c2015c33b1152) (w 0x1b841fe8c7f0172 0xec1428a66805b 0x99a018c2070422 0x962019c23500fe)))) (q (q (q (w 0x13fc0f08269042e 0x402081690076 0xec1008268806b 0x8d4019807f03aa) (w 0xd60008039006a 0x3d4077829f13dd 0x9a201dc00101be 0xcc33580410302)) (q (w 0xe40d785cb1b0e 0xce201ec00102ee 0x10e00080170362 0x12e1dc81f10139) (w 0xaec0e787830ffd 0x23bc02080d702d2 0x6bc01e80390066 0x2c46285e702ee))) (q (q (w 0xdd2027c001002e 0x16e1dc8dfd1a36 0x23bc11f8549029d 0x2414454804f00b6) (w 0x5c00588c511fe 0x9c04c404f8002 0x7412c8679021e 0x23cc00b88ef0e62)) (q (w 0x35c11840278002 0x13c1dc8903004e 0x2c46285531216 0x5c482890911fe) (w 0xb22013c0011152 0x4198404f8002 0x17e00080ec80b7 0x3ba030c0010671)))))) (q (q (q (q (q (w 0x407a40678002 0x1ae000831080d3 0x772036c0010625 0x41ce406f8002) (w 0x1d600083a480e7 0x9a203fc0010a69 0x434c40818002 0x216000826a8107)) (q (w 0x45a044c00109a1 0x440d40938002 0x25e0008272812b 0x222204cc0010b4d) (w 0x4326409b8002 0x4600080108147 0x16c2053c00102b9 0x414640a98002))) (q (q (w 0x2be00088a68157 0x23ca058c0010f91 0x441f40b98002 0x306000879c817f) (w 0x5da062c001052d 0x400540c98002 0x16600080588017 0x68203bc00100ed)) (q (w 0x405240cb8002 0xe60008038814b 0x43a043c001010d 0x404f40cf8002) (w 0x1260008048813f 0x752069c0010465 0x409d40d98002 0x386000813681bb)))) (q (q (q (w 0x4ba071c0010391 0x412f40e58002 0x3ae000819681cf 0x71a076c00103ad) (w 0x58c1f740018002 0x22da077c3b91b46 0x1ad41868c6318ba 0xd2c1a284a50d66)) (q (w 0x3bc15d821503d2 0x3ce1dc857104ca 0x29c43ad8a570a39 0x85415d8da3124a) (w 0xee40f481f703f2 0xf42a4892681eb 0x9c36088ef0042 0x1ad42bb851a807b))) (q (q (w 0xd144e4842b01d2 0x19cc162821d06f6 0x111c20089550b1e 0x2422788c1094a) (w 0xee40f889230536 0x1b0416d88a90a92 0xb6c204803d004e 0xf601386c10016)) (q (w 0x249c074c5491231 0xf601386c1007a 0x33606485790199 0x33207bcacb0041) (w 0x92c036804f06ee 0xe4019804102d2 0x9c0d780c90bce 0x15bc52a4033807a))))) (q (q (q (q (w 0x17f46428a0d047a 0x36ec2c7816f0202 0x2564339867102ca 0x230437083b90012) (w 0x232449181f10013 0xf401388a9001a 0x1fa2036c00b0066 0x1b640a080030012)) (q (w 0x32240ff400983e2 0x26140f185190aea 0x112c08681050a66 0x154c42b8b4b128e) (w 0x2413d84f903e2 0x152400b88a90016 0x9c01e803300da 0x1ad418581ba8067))) (q (q (w 0x283405b8a510bfa 0x1b840f882fb0772 0x282c557858080db 0x177205aca2b016a) (w 0x38b401d85ef018a 0x17f405a8575011a 0x26ac2c586731bb6 0x171437083b912b2)) (q (w 0x234c4a185e71152 0xc01080c90016 0xf40138553129e 0x1b201dc033124e) (w 0x2c46989430b8a 0x22a401e80330076 0x2045c94033804e 0x141433286790e46)))) (q (q (q (w 0xee00b8651019e 0x63c00d829304b1 0x18e43298efd0026 0x17f433284b9014e) (w 0x23bc37089ab1362 0x1b4c46483b90076 0x170405c800b02a2 0x5c4908927027a)) (q (w 0x15240aa40138066 0x2ca00dc8ef0d82 0x25644d5837d071a 0x1524009403b8462) (w 0xee41e88230807b 0xc01e87e9122a 0x6c45480170db2 0x2c01380330026))) (q (q (w 0x9c5c2801a807b 0xf42a988d50026 0x10a00dc0130016 0xadc0d980350e16) (w 0x5c075403d8192 0x253c00180e88087 0x4c00d893d005e 0x1c92009c0270066)) (q (w 0x1fa200dc6e70aae 0x52013c8cd005e 0x154c45e40338026 0x22c400b803301aa) (w 0x3d404e40138026 0xd4490808701e6 0x3242a58745007a 0x5c47f86831152))))))) (q (q (q (q (q (q (w 0x23241dc80131246 0x1ad44d940338016 0xdec0e285170eb6 0x334407789250716) (w 0x22a4477803305a2 0x4c491801711fe 0x190c00588c90772 0x4f4009800b1192)) (q (w 0x363201ac5490067 0x10c201ec4d50cda 0x1b61dc81eb0a1a 0x5c043c00b0fd1) (w 0xa40218a72811b 0x8fc0018a49120a 0x840098683002e 0xe6c49f409d806a))) (q (q (w 0xbf4005804311aa 0x1a0c00b8021013a 0xcc2a980350026 0x249407789ee8087) (w 0xc3413a8692813b 0x28341138e1500e2 0xee404e40a7845a 0x334405381ef013b)) (q (w 0xb4401e806d0772 0xcc05680430026 0x5c01a88fd122a 0x9c38f89ae815b) (w 0x2c37085450056 0x8fc4828a490052 0x22a400b85c50006 0x9e0098043006a)))) (q (q (q (w 0x2924005837311a9 0x5c056802705fa 0x9e0098043006a 0x1b04084804b0121) (w 0x9c089802f1492 0x4c01980350086 0xdcc0214029802e 0x922014c0290026)) (q (w 0x9c0898029160e 0x4e00980350086 0x21c445e4015802a 0x4c00b801501aa) (w 0x3040d780308027 0x27c06480171212 0x8200ac0130092 0x76c00a86c10486))) (q (q (w 0x27c03588ef0102 0xe411a40278026 0xa600980c9012a 0x3dc015c01301ca) (w 0x4c02480df002a 0xc40144015804e 0x1041268214804f 0x5c04a802912d2)) (q (w 0x20400981db0192 0x142014c013013e 0xac47e88d9120a 0x243400980111206) (w 0x5600b80150052 0x5401586c10041 0x12406f80f68053 0x4c01480150056))))) (q (q (q (q (w 0x9a00ac02b011a 0x32404f8015034a 0x5c47f40158026 0x94406340278a92) (w 0xff476986911622 0xb4403b85c517fa 0xa633380150026 0x1dc000838f1dd9)) (q (w 0x1c4123402b8dae 0x114011822b0ada 0x37c0db81e914e2 0x17c03a80a9046a) (w 0x25434a80dd0ca2 0x5b45df892706ee 0x4cc36b83e100d6 0x1dc01383fd0a52))) (q (q (w 0x8e00280150026 0x1d4037822f1045 0x4c36b80a50102 0x23bc00980230246) (w 0xbe36f8a808047 0x2011c5490045 0x1b5c03b83ef075a 0x8c00a82d10026)) (q (w 0x8c5c280268047 0x2ec27382a48047 0x8c5ca8020804f 0x29240d680908063) (w 0x8c0108011002e 0x82018c0310026 0x74c34040338046 0x740098d05010a)))) (q (q (q (w 0x1cc03a401d8e62 0x65400e809700de 0x207c08d890911fe 0x7600980170062) (w 0x25ec15e82c50141 0xe3c1f88a0b07d6 0x5c2e2801d1492 0x4c0118077002a)) (q (w 0xd4455c8218803b 0x1fc09f827d14ce 0x237c0ca8b4d00be 0x1ac09e8003105e) (w 0x8c1f080150022 0x13e400786c10062 0x74007c013012a 0x1cdc09e40158066))) (q (q (w 0x5436880231a62 0x5600a88730026 0x240c00a80510051 0x4400b890511b2) (w 0xcc00780330026 0x3c01182a6801f 0x3c00588c8801f 0x21a008c0210a92)) (q (w 0x3c009c0170a52 0x3c46440118022 0x3e00580110aa6 0x20404d80890469) (w 0x9f41a881db040e 0x208434a806b01c2 0x30b45df80e711de 0x1dc069837717fa)))))) (q (q (q (q (q (w 0x10fa008c00f1222 0x20c3ea857704ca 0x9c41bb837b0ea2 0x2f3c20089551836) (w 0xee4491891f0852 0x56458800f1046 0x1ab44b184c71b35 0x15dc00d826519ae)) (q (w 0x1d843b9401b8772 0x13f413c80e31c86 0x147451f86f50d6a 0x19da00ec4290a2a) (w 0x6c00e4021984e 0xee4491891f003b 0x82011c00f02da 0x312449240219962))) (q (q (w 0x145428e86f50d6a 0x5b401184290036 0x22c449183b9002a 0x3c38488a9123e) (w 0x181c2d289ae802b 0x2fc3c9856d0aee 0xb34161837706f6 0x10a4477840112aa)) (q (w 0x3c48f8823079a 0x6c0b6801c8037 0x3c1dc891f0266 0x29c029809c8037) (w 0xb440368cd1007a 0x247c45883b90036 0x5438488a90266 0x96200ac8c9001e)))) (q (q (q (w 0x24c030836f0196 0x6e06c823500ce 0x2b7c09c85091935 0x7942a0805d04ba) (w 0x1a40558075046a 0x2a406e80a30102 0x3c36b8001014a 0x20405788ee803b)) (q (w 0x448f80e50036 0x6e00786d7014a 0x17414384cf004d 0x1d411a81e500ae) (w 0x23bc00e80dd0112 0xddc49388031c12 0xfac15d82d1059e 0x2a41d6801b07de))) (q (q (w 0x1b5c03581230002 0x1c2400a800f00ee 0x224c48d40019192 0x4d400587090002) (w 0x76c1ec83508003 0x6e1038808802b 0x3c49a89bf126d 0x60068000803b)) (q (w 0x3c488800d8a92 0x742a687e68047 0x449b80230a52 0x2f3c1ba4027801e) (w 0x9c1dc892f11ca 0xee42fd800f01da 0x9c49788e501da 0xac0764029801e))))) (q (q (q (q (w 0x244401488b3004e 0x153c4804027801e 0x9c014c0010006 0x154c0004027801e) (w 0x3c01389350057 0xc6006803e804f 0x4398802f0e25 0x9c5e78020805f)) (q (w 0x861dc88fd122a 0x163c01d82d31391 0x26ac4ac8c390972 0x2c7463f83bf143a) (w 0xfaa019c0270dc2 0x1dc01ac3e107a2 0x2c40f680c48073 0xeb400d805b06a2))) (q (q (w 0x20840ca811b0072 0x1dc48a80010066 0x14006802101aa 0x26e2010c031002e) (w 0x89c5068025008e 0xf9c0f58171045a 0x18c01d802d017a 0x141dc80091362)) (q (w 0xc43708b1d07c2 0x23f401380210266 0xaaa004c017001a 0x7a45788671071e) (w 0xeb404c83511226 0x208408d8c27006a 0x1dc1fe803318fe 0x3447e800901aa)))) (q (q (q (w 0x140108b1d0266 0xc43708017004e 0x242a4827a8013 0x152402a40098002) (w 0x192004c0090002 0x2400080030c6e 0x205c5ca80788043 0x384403a40258a52)) (q (w 0x1aac1bb87310e26 0x2b045df8a490dbe 0x1dc00b881f172a 0xc2948021004a) (w 0x8600480270002 0x6340ab83650115 0x17f4704897b07d2 0x8fc47786e101ae))) (q (q (w 0xc48283e10772 0x9600080090a9e 0x9f402f801b0181 0x1ac52480e10102) (w 0x29ca00ac11b002a 0x15ec2b980990186 0x2c74016c97b075a 0x1b8406b8e0918fe)) (q (w 0x9406a8077002a 0x14a4010854f120a 0x9c0008003000a 0x2400983e10012) (w 0x2c5c288d4802b 0x2400b890b0d82 0x23ba00ac015004b 0xce2948031858e)))))))) (q (q (q (q (q (w 0x44778529000d 0xa240174035801e 0x22402784ef03ca 0xda41bb82bb01b6) (w 0x14a400083eb07de 0xa8a017c00f009a 0xd440f480991722 0x8408d802f075a)) (q (w 0xd403c806b00ee 0x24013852911de 0x2468d807a8043 0x35c0168e08805f) (w 0xbc06a807718fe 0x1400b8905103e 0x2c741f080030a52 0x540108b950dc2))) (q (q (w 0x233a002c009004e 0x4c004400b8016 0x160158025000a 0x253c001854f1211) (w 0x154c00280090002 0x3c00340038002 0x1452002c001001a 0x344574007902a)) (q (w 0x62002c8ef000a 0x34488863b07a2 0xf8400180050de6 0x1ac437c4005801e) (w 0x10a41bb800700ea 0x2004058801e800f 0xb5400d81950236 0x2ff41f883ad1042)))) (q (q (q (w 0x23f400383eb177e 0x1dc00180010022 0x3c002800d1222 0x9bc76981fc800b) (w 0xc33385bd0fe6 0x4006814a800f 0x2c01b4005800a 0x1407880228013)) (q (w 0xb04002c1330006 0x14a401880030cce 0x2acc66d400b800a 0x1c0a68a651da6) (w 0x23c03e80770fe6 0xc33386d9003a 0x14294800b00f2 0x12003c0050066))) (q (q (w 0x16411a400b806a 0xddc02f808901a2 0xd5c03b83ad07d6 0x1ac101803314d2) (w 0xa8c00580790daa 0x360028529000e 0xeb447780990541 0x1dc16883ef143a)) (q (w 0x2c03c80070546 0x3400285290006 0x1c0198004800f 0x3c0148004800f) (w 0x2c31d85648017 0x1a006c0070006 0x2c00188a90012 0x30a401b4009801a))))) (q (q (w 0xc003800b0de6 0x6dc03a400d801e 0x30b41bb800d189a 0x1c00180090016) (w 0x43608496800f 0xa000c007000a 0x5c000800702b2 0x2b001e)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h28 h36 h44 h48 h52 h58 h59 h63 h64 h76 h92 h108 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2691904 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3908,(R u1 Z3 1),(R u1 Z3 1)⟩,Z967,Z1648,Z2642⟩,⟨⟨(R u76 Z184 76),Z4028,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1105 85),(R u101 Z1896 101),(R Z2858 u127 127)⟩,⟨⟨Z524,Z4116,Z524,Z524⟩,Z1232,(R u57 Z2080 57),(R (R Z3183 u58 58) u190 190)⟩,⟨Z775,Z1507,Z2367,Z3501⟩⟩,⟨⟨⟨Z35,Z3971,Z35,Z35⟩,Z992,Z1712,(R Z2697 u100 100)⟩,⟨⟨(R Z348 u69 69),Z4046,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u21 Z1143 21),(R u101 Z1937 101),Z2907⟩,⟨⟨(R u76 Z547 76),(R Z4134 u48 48),(R u76 Z547 76),(R u76 Z547 76)⟩,Z1305,(R u108 Z2154 108),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R u76 Z822 76),Z1539,Z2421,Z3610⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3988,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1031,(R Z1762 u100 100),Z2767⟩,⟨⟨Z405,Z4065,Z405,Z405⟩,Z1190,(R u101 Z1986 101),(R u121 Z2939 121)⟩,⟨⟨Z618,Z4152,Z618,Z618⟩,Z1355,Z2222,(R Z3313 u127 127)⟩,⟨Z899,(R u63 Z1566 63),(R u121 Z2516 121),Z3694⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4008,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1065 85),(R u36 Z1819 36),Z2803⟩,⟨⟨(R u14 Z465 14),(R Z4085 u48 48),(R u14 Z465 14),(R u14 Z465 14)⟩,Z1216,(R Z2035 u48 48),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u14 Z684 14),(R u21 Z1452 21),(R Z2299 u173 173),Z3422⟩,⟨Z929,Z1606,(R Z2591 u122 122),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3914,(R u1 Z11 1),(R u1 Z11 1)⟩,Z971,Z1656,Z2646⟩,⟨⟨Z289,Z4032,Z289,Z289⟩,(R u85 Z1109 85),Z1905,Z2869⟩,⟨⟨Z530,Z4120,Z530,Z530⟩,(R u57 Z1245 57),(R u121 Z2102 121),Z3198⟩,⟨(R u14 Z780 14),Z1513,(R Z2379 u78 78),Z3517⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3975,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1012 u52 52) u148 148),(R u36 Z1726 36),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z353,Z4051,Z353,Z353⟩,(R u85 Z1157 85),(R u101 Z1941 101),Z2911⟩,⟨⟨Z555,(R Z4138 u48 48),Z555,Z555⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2170,(R (R u63 (R Z3237 u59 59) 63) u191 191)⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1550 u78 78),Z2463,Z3635⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3995,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1039 u92 92),(R u36 Z1772 36),Z2771⟩,⟨⟨(R u1 Z417 1),(R Z4070 u48 48),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1195,(R u101 Z1996 101),(R u121 Z2943 121)⟩,⟨⟨Z656,Z4157,Z656,Z656⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u108 (R u76 Z2256 76) 108),Z3318⟩,⟨Z904,(R u63 Z1573 63),Z2548,Z3756⟩⟩,⟨⟨⟨Z141,Z4013,Z141,Z141⟩,(R u85 Z1073 85),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2812⟩,⟨⟨(R u14 Z477 14),Z4089,(R u14 Z477 14),(R u14 Z477 14)⟩,Z1220,Z2051,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u14 Z691 14),(R u85 Z1478 85),(R u101 Z2322 101),Z3428⟩,⟨Z936,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2606,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3962,(R u65 Z22 65),(R u65 Z22 65)⟩,Z981,(R u37 (R u1 Z1666 1) 37),Z2678⟩,⟨⟨Z331,Z4037,Z331,Z331⟩,Z1128,(R u37 Z1910 37),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z534 u12 12),Z4125,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u121 Z1265 121),Z2124,(R Z3205 u122 122)⟩,⟨(R u76 Z808 76),(R u14 Z1517 14),(R u63 Z2399 63),Z3524⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3979,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1016,Z1730,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z379 u136 136),(R Z4056 u48 48),(R Z379 u136 136),(R Z379 u136 136)⟩,(R u85 Z1168 85),(R u37 Z1961 37),(R u57 Z2926 57)⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4143,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,(R (R Z1336 u92 92) u122 122),Z2188,Z3304⟩,⟨(R u85 (R u65 Z868 65) 85),Z1556,(R u108 Z2473 108),Z3661⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3999 u48 48),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1046 21),Z1782,Z2790⟩,⟨⟨(R u65 Z434 65),Z4074,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1200,(R u101 Z2000 101),(R u121 Z3029 121)⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z4163,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,(R Z1388 u92 92),(R u108 (R u76 Z2265 76) 108),Z3323⟩,⟨Z921,Z1584,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3773⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4019,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u21 Z1078 21),(R u37 Z1885 37),(R u63 Z2823 63)⟩,⟨⟨(R u76 Z489 76),Z4095,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1224,(R Z2058 u100 100),(R Z3155 u127 127)⟩,⟨Z731,(R u85 Z1488 85),(R u14 Z2336 14),Z3470⟩,⟨Z945,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3966,(R u65 Z27 65),(R u65 Z27 65)⟩,Z985,(R u101 (R u65 Z1692 65) 101),Z2686⟩,⟨⟨Z336,Z4042,Z336,Z336⟩,(R u21 Z1133 21),(R u101 Z1932 101),Z2894⟩,⟨⟨(R u76 Z543 76),Z4129,(R u76 Z543 76),(R u76 Z543 76)⟩,(R u121 Z1277 121),(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3210 u122 122)⟩,⟨Z812,Z1527,(R Z2404 u48 48),Z3547⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3984,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1022,Z1757,Z2753⟩,⟨⟨Z401,Z4060,Z401,Z401⟩,Z1180,(R u37 Z1972 37),(R u121 Z2935 121)⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z4148,(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,(R (R Z1340 u92 92) u122 122),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3308⟩,⟨Z894,(R u63 Z1560 63),Z2485,Z3668⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4003,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1810,Z2794⟩,⟨⟨(R u65 Z449 65),Z4081,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1205,(R u36 Z2023 36),Z3052⟩,⟨(R u14 Z677 14),(R Z1392 u92 92),(R u37 Z2281 37),Z3328⟩,⟨Z925,Z1596,Z2583,Z3816⟩⟩,⟨⟨⟨Z173,Z4024,Z173,Z173⟩,(R u21 Z1083 21),(R u101 Z1891 101),Z2839⟩,⟨⟨(R u76 Z501 76),Z4099,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1228,(R u57 Z2067 57),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z771,Z1501,(R u14 Z2348 14),Z3493⟩,⟨Z956,Z1640,Z2629,Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3909 u48 48),(R u1 Z5 1),(R u1 Z5 1)⟩,Z968,(R Z1653 u92 92),Z2643⟩,⟨⟨(R u14 Z262 14),Z4029,(R u14 Z262 14),(R u14 Z262 14)⟩,(R u85 Z1106 85),(R u101 Z1898 101),Z2859⟩,⟨⟨Z525,Z4117,Z525,Z525⟩,Z1235,Z2086,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z776,(R u14 Z1510 14),Z2369,Z3503⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3972 u48 48),(R u1 Z37 1),(R u1 Z37 1)⟩,Z995,(R u36 Z1723 36),(R Z2698 u100 100)⟩,⟨⟨(R Z349 u69 69),Z4047,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1144 21),(R u101 Z1938 101),Z2908⟩,⟨⟨(R u76 Z548 76),(R Z4135 u48 48),(R u76 Z548 76),(R u76 Z548 76)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u108 Z2156 108),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z823,Z1541,Z2426,Z3611⟩⟩,⟨⟨⟨Z87,Z3990,Z87,Z87⟩,Z1034,Z1765,Z2768⟩,⟨⟨Z406,Z4066,Z406,Z406⟩,Z1191,(R u101 Z1987 101),(R u121 Z2940 121)⟩,⟨⟨(R u14 Z619 14),Z4154,(R u14 Z619 14),(R u14 Z619 14)⟩,Z1358,(R u108 Z2250 108),(R Z3314 u127 127)⟩,⟨Z900,(R u63 Z1569 63),Z2537,Z3703⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4009,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1066 85),(R u36 Z1822 36),Z2804⟩,⟨⟨(R u14 Z466 14),(R Z4086 u48 48),(R u14 Z466 14),(R u14 Z466 14)⟩,Z1217,Z2045,(R u57 Z3111 57)⟩,⟨(R u14 Z687 14),(R u21 Z1458 21),(R u101 Z2311 101),Z3424⟩,⟨Z930,Z1608,(R Z2592 u122 122),Z3824⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3915,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z972,(R Z1657 u92 92),Z2674⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z4034,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,(R u85 Z1110 85),(R u37 Z1906 37),Z2875⟩,⟨⟨Z531,Z4121,Z531,Z531⟩,(R u57 Z1248 57),(R u121 Z2106 121),Z3199⟩,⟨Z785,(R u14 Z1514 14),Z2382,Z3519⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3976,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u36 Z1727 36),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z372,Z4052,Z372,Z372⟩,(R u85 Z1159 85),Z1958,(R u57 Z2923 57)⟩,⟨⟨Z556,(R Z4139 u48 48),Z556,Z556⟩,Z1319,Z2181,Z3301⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1551 u78 78),(R u108 Z2466 108),Z3641⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3996,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1040 u92 92),(R u36 Z1773 36),Z2776⟩,⟨⟨(R u1 Z420 1),Z4071,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1196,(R u101 Z1997 101),(R u121 Z2944 121)⟩,⟨⟨Z657,Z4158,Z657,Z657⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u108 (R u76 Z2259 76) 108),Z3319⟩,⟨Z906,Z1574,Z2551,Z3757⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4014,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u85 (R Z1075 u69 69) 85),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2813⟩,⟨⟨(R u14 Z478 14),Z4090,(R u14 Z478 14),(R u14 Z478 14)⟩,Z1221,Z2052,(R u121 Z3137 121)⟩,⟨(R (R u14 Z692 14) u142 142),(R u85 Z1481 85),Z2325,Z3430⟩,⟨Z941,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2607,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3963,(R u65 Z23 65),(R u65 Z23 65)⟩,Z982,(R u37 (R u1 Z1672 1) 37),Z2680⟩,⟨⟨Z333,Z4039,Z333,Z333⟩,Z1129,(R u37 Z1911 37),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u76 Z539 76),Z4126,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u121 Z1268 121),Z2135,(R Z3206 u122 122)⟩,⟨(R u76 Z809 76),Z1518,Z2400,Z3525⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3981,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1018,Z1732,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z385,Z4057,Z385,Z385⟩,(R u85 Z1169 85),(R u37 Z1969 37),(R u57 Z2927 57)⟩,⟨⟨(R u76 Z596 76),Z4144,(R u76 Z596 76),(R u76 Z596 76)⟩,(R (R Z1337 u92 92) u122 122),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3305⟩,⟨(R u85 (R u65 Z873 65) 85),(R u63 Z1557 63),(R u108 Z2474 108),Z3663⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4000 u48 48),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1050 21),Z1785,Z2791⟩,⟨⟨(R u65 Z437 65),Z4075,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1201,Z2011,(R u121 Z3039 121)⟩,⟨⟨(R u14 Z672 14),Z4165,(R u14 Z672 14),(R u14 Z672 14)⟩,(R Z1389 u92 92),(R u108 (R u76 Z2268 76) 108),Z3325⟩,⟨Z922,Z1585,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3774⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4020,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u21 Z1080 21),(R u37 (R Z1888 u5 5) 37),(R u63 Z2824 63)⟩,⟨⟨Z495,Z4096,Z495,Z495⟩,Z1225,(R Z2059 u100 100),Z3158⟩,⟨Z736,(R u85 Z1490 85),(R u14 Z2339 14),Z3488⟩,⟨Z946,Z1634,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3967,(R u65 Z31 65),(R u65 Z31 65)⟩,Z988,(R u101 (R u65 Z1698 65) 101),Z2688⟩,⟨⟨Z343,Z4043,Z343,Z343⟩,(R u21 Z1140 21),(R u101 Z1934 101),Z2902⟩,⟨⟨(R u76 Z544 76),Z4130,(R u76 Z544 76),(R u76 Z544 76)⟩,Z1282,(R (R Z2142 u58 58) u170 170),(R u63 Z3225 63)⟩,⟨Z813,Z1530,Z2412,Z3559⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3985,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1025,Z1758,Z2764⟩,⟨⟨Z402,Z4061,Z402,Z402⟩,Z1182,(R u37 Z1974 37),(R u121 Z2936 121)⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4149,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,Z1341,(R u108 Z2201 108),Z3309⟩,⟨Z896,Z1561,Z2488,Z3670⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4004,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1060 85),Z1811,Z2796⟩,⟨⟨(R u65 Z450 65),Z4082,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1213,(R u36 Z2024 36),(R u108 Z3095 108)⟩,⟨(R u14 Z678 14),Z1393,(R u37 Z2284 37),Z3352⟩,⟨Z926,(R Z1601 u127 127),Z2586,Z3817⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4025 u48 48),(R u76 Z175 76),(R u76 Z175 76)⟩,(R u21 Z1085 21),(R u101 Z1892 101),Z2842⟩,⟨⟨Z505,Z4100,Z505,Z505⟩,Z1229,(R u57 Z2070 57),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z772,(R u14 Z1503 14),(R u14 Z2349 14),Z3495⟩,⟨Z957,Z1641,Z2630,Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3910,(R u1 Z7 1),(R u1 Z7 1)⟩,Z969,(R Z1654 u92 92),Z2644⟩,⟨⟨(R Z270 u5 5),Z4030,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1107 85),(R u101 Z1901 101),Z2862⟩,⟨⟨Z528,Z4118,Z528,Z528⟩,(R u57 Z1239 57),(R u121 Z2096 121),Z3188⟩,⟨Z777,Z1511,Z2372,Z3505⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3973,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1001,(R u36 Z1724 36),(R Z2699 u100 100)⟩,⟨⟨(R Z350 u69 69),Z4048,(R Z350 u69 69),(R Z350 u69 69)⟩,(R Z1154 u151 151),(R u101 Z1939 101),Z2909⟩,⟨⟨Z550,(R Z4136 u48 48),Z550,Z550⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2161,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨Z830,Z1544,(R Z2429 u127 127),Z3613⟩⟩,⟨⟨⟨Z88,Z3991,Z88,Z88⟩,(R Z1036 u92 92),(R u36 Z1770 36),Z2769⟩,⟨⟨(R u1 Z408 1),Z4068,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1193,(R u101 Z1988 101),(R u121 Z2941 121)⟩,⟨⟨(R u14 Z621 14),Z4155,(R u14 Z621 14),(R u14 Z621 14)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u108 Z2252 108),(R Z3315 u127 127)⟩,⟨Z901,(R u63 Z1571 63),Z2541,Z3704⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4010,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1068 85),(R u36 Z1825 36),Z2806⟩,⟨⟨Z469,Z4087,Z469,Z469⟩,Z1218,Z2046,(R u57 Z3112 57)⟩,⟨(R u14 Z688 14),(R Z1470 u157 157),(R u101 Z2317 101),Z3425⟩,⟨Z932,Z1614,(R Z2593 u122 122),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3916,(R u65 Z19 65),(R u65 Z19 65)⟩,Z979,(R Z1658 u92 92),Z2675⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4035,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,(R u85 Z1111 85),(R u37 Z1907 37),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z532,Z4122,Z532,Z532⟩,(R u57 Z1251 57),Z2112,Z3200⟩,⟨(R u14 Z791 14),Z1515,(R u63 Z2394 63),Z3521⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3977,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u36 Z1728 36),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z375 u136 136),Z4054,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u85 Z1166 85),(R u37 Z1959 37),(R u57 Z2924 57)⟩,⟨⟨Z557,Z4141,Z557,Z557⟩,Z1322,Z2183,Z3302⟩,⟨(R u21 (R u1 Z849 1) 21),Z1553,(R u108 Z2467 108),Z3644⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3997,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1041 u92 92),(R u36 Z1774 36),Z2777⟩,⟨⟨(R u1 Z421 1),Z4072,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1197,(R u101 Z1998 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z660,Z4159,Z660,Z660⟩,(R (R Z1367 u59 59) u155 155),(R u108 Z2261 108),Z3321⟩,⟨Z908,Z1580,Z2560,Z3765⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4017,(R u36 Z151 36),(R u36 Z151 36)⟩,Z1076,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u63 Z2814 63)⟩,⟨⟨Z479,Z4092,Z479,Z479⟩,Z1222,Z2053,(R u121 Z3138 121)⟩,⟨Z724,(R u85 Z1482 85),Z2329,Z3446⟩,⟨Z943,(R (R Z1630 u64 64) u160 160),Z2610,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3964,(R u65 Z25 65),(R u65 Z25 65)⟩,Z983,(R u37 (R u1 Z1677 1) 37),Z2682⟩,⟨⟨Z334,Z4040,Z334,Z334⟩,(R u21 Z1130 21),(R u37 Z1913 37),Z2887⟩,⟨⟨(R u76 Z541 76),Z4127,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u121 Z1271 121),(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3207 u122 122)⟩,⟨(R u76 Z810 76),(R u14 Z1519 14),(R u63 Z2401 63),Z3545⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3982,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1019,Z1737,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z398,Z4058,Z398,Z398⟩,(R u85 Z1170 85),(R u37 Z1970 37),(R u57 Z2928 57)⟩,⟨⟨(R u108 (R u76 Z598 76) 108),Z4145,(R u108 (R u76 Z598 76) 108),(R u108 (R u76 Z598 76) 108)⟩,(R (R Z1338 u92 92) u122 122),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3306⟩,⟨(R u85 (R u65 Z875 65) 85),Z1558,(R u108 Z2478 108),Z3665⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4001,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1052 21),Z1791,Z2792⟩,⟨⟨(R u65 Z441 65),Z4076,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1202,(R u36 Z2017 36),(R u121 Z3040 121)⟩,⟨(R u14 Z674 14),(R Z1390 u92 92),(R u108 (R Z2270 u100 100) 108),Z3326⟩,⟨Z923,Z1587,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3810⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4021,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u21 Z1081 21),(R u101 Z1889 101),Z2829⟩,⟨⟨(R u76 Z499 76),Z4097,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1226,(R Z2060 u100 100),Z3166⟩,⟨Z742,Z1496,Z2346,Z3489⟩,⟨Z953,Z1635,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3968,(R u65 Z32 65),(R u65 Z32 65)⟩,Z989,(R u101 (R u65 Z1703 65) 101),Z2691⟩,⟨⟨Z344,Z4044,Z344,Z344⟩,(R u21 Z1141 21),(R u101 Z1935 101),Z2903⟩,⟨⟨(R u76 Z545 76),Z4131,(R u76 Z545 76),(R u76 Z545 76)⟩,Z1288,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u63 Z3227 63)⟩,⟨(R u76 Z820 76),Z1533,Z2415,Z3560⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3986,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1027,(R Z1760 u100 100),Z2765⟩,⟨⟨Z403,Z4062,Z403,Z403⟩,Z1187,(R Z1983 u167 167),(R u121 Z2937 121)⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z4150,(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,Z1352,(R u108 Z2205 108),Z3310⟩,⟨Z897,(R u63 Z1562 63),(R u57 Z2490 57),Z3689⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4006,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1062 85),(R Z1812 u100 100),Z2797⟩,⟨⟨Z455,Z4083,Z455,Z455⟩,Z1214,Z2027,(R (R Z3100 u92 92) u122 122)⟩,⟨(R u14 Z681 14),Z1447,(R u37 Z2287 37),Z3357⟩,⟨Z927,(R Z1603 u127 127),(R Z2588 u122 122),Z3820⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4026,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1103 85),(R u101 Z1894 101),Z2851⟩,⟨⟨(R Z510 u78 78),Z4114,(R Z510 u78 78),(R Z510 u78 78)⟩,Z1230,(R u57 Z2074 57),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z773,Z1504,Z2358,Z3496⟩,⟨Z959,Z1646,Z2639,Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3913,(R u1 Z9 1),(R u1 Z9 1)⟩,Z970,(R Z1655 u92 92),Z2645⟩,⟨⟨Z285,Z4031,Z285,Z285⟩,(R u85 Z1108 85),(R u101 (R Z1904 u69 69) 101),Z2863⟩,⟨⟨Z529,Z4119,Z529,Z529⟩,(R u57 Z1242 57),(R u121 Z2100 121),Z3193⟩,⟨(R u14 Z779 14),(R u14 Z1512 14),(R Z2377 u78 78),Z3506⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3974,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u36 Z1725 36),Z2700⟩,⟨⟨(R Z352 u69 69),Z4050,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1156 85),(R u101 Z1940 101),Z2910⟩,⟨⟨Z554,(R Z4137 u48 48),Z554,Z554⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2168 u122 122),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1547 u78 78),(R u108 Z2462 108),Z3632⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3992,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1037 u92 92),(R u36 Z1771 36),Z2770⟩,⟨⟨(R u1 Z414 1),Z4069,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1194,(R u101 Z1995 101),(R u121 Z2942 121)⟩,⟨⟨(R Z644 u5 5),Z4156,(R Z644 u5 5),(R Z644 u5 5)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u108 (R u76 Z2253 76) 108),Z3317⟩,⟨Z903,(R u63 Z1572 63),Z2547,Z3752⟩⟩,⟨⟨⟨Z139,Z4012,Z139,Z139⟩,(R u85 Z1069 85),(R u36 Z1831 36),(R u63 Z2811 63)⟩,⟨⟨(R u14 Z476 14),Z4088,(R u14 Z476 14),(R u14 Z476 14)⟩,Z1219,Z2047,(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u14 Z690 14),(R u85 Z1475 85),(R u101 Z2320 101),Z3427⟩,⟨Z934,Z1620,Z2594,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3961,(R u65 Z21 65),(R u65 Z21 65)⟩,Z980,Z1659,Z2677⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4036,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u85 Z1112 85),(R u37 Z1908 37),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z533 u12 12),(R Z4124 u48 48),(R Z533 u12 12),(R Z533 u12 12)⟩,Z1256,Z2117,Z3204⟩,⟨(R (R Z802 u12 12) u48 48),(R u14 Z1516 14),(R u63 Z2398 63),Z3522⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3978,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),Z1729,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z377 u136 136),Z4055,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u85 Z1167 85),(R u37 Z1960 37),(R u57 Z2925 57)⟩,⟨⟨Z558,Z4142,Z558,Z558⟩,Z1331,Z2185,Z3303⟩,⟨(R u85 (R u65 Z862 65) 85),Z1554,(R u108 Z2472 108),Z3651⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3998,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1044 21),(R u36 Z1775 36),Z2778⟩,⟨⟨(R Z429 u137 137),Z4073,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1199,(R u101 Z1999 101),(R u121 Z3027 121)⟩,⟨⟨(R (R Z668 u69 69) u78 78),Z4162,(R (R Z668 u69 69) u78 78),(R (R Z668 u69 69) u78 78)⟩,Z1381,(R u108 (R u76 Z2262 76) 108),Z3322⟩,⟨Z920,Z1582,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3769⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4018,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u21 Z1077 21),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u63 Z2815 63)⟩,⟨⟨(R u76 Z488 76),Z4094,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1223,Z2057,(R u121 Z3150 121)⟩,⟨Z730,(R u85 Z1487 85),Z2335,Z3469⟩,⟨Z944,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2613,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3965,(R u65 Z26 65),(R u65 Z26 65)⟩,Z984,(R u37 (R u1 Z1678 1) 37),Z2684⟩,⟨⟨Z335,(R Z4041 u48 48),Z335,Z335⟩,(R u21 Z1131 21),(R u37 Z1915 37),Z2890⟩,⟨⟨(R u76 Z542 76),Z4128,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u121 Z1274 121),(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z3209 u122 122)⟩,⟨Z811,(R u14 Z1520 14),(R u63 Z2402 63),Z3546⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3983,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1021,Z1755,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z400,Z4059,Z400,Z400⟩,(R u85 Z1171 85),(R u37 Z1971 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4146,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,(R Z1339 u122 122),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3307⟩,⟨Z883,Z1559,(R u108 Z2480 108),Z3666⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4002,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1057 21),Z1808,Z2793⟩,⟨⟨(R u65 Z447 65),Z4077,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1203,(R u36 Z2018 36),(R u121 Z3041 121)⟩,⟨(R u14 Z675 14),(R Z1391 u92 92),(R u37 Z2278 37),Z3327⟩,⟨Z924,Z1591,Z2580,Z3813⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4023,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1082 21),(R u101 Z1890 101),Z2838⟩,⟨⟨(R u76 Z500 76),Z4098,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1227,Z2064,Z3178⟩,⟨Z770,Z1500,(R u14 Z2347 14),Z3491⟩,⟨Z954,Z1636,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3902⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3970,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z990,(R u101 (R u65 Z1704 65) 101),(R Z2694 u100 100)⟩,⟨⟨Z346,Z4045,Z346,Z346⟩,(R u21 Z1142 21),(R u101 Z1936 101),Z2906⟩,⟨⟨(R u76 Z546 76),(R Z4133 u48 48),(R u76 Z546 76),(R u76 Z546 76)⟩,Z1296,(R u108 Z2147 108),(R u63 Z3231 63)⟩,⟨(R u76 Z821 76),Z1537,Z2417,Z3608⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3987,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1028,(R Z1761 u100 100),Z2766⟩,⟨⟨Z404,Z4063,Z404,Z404⟩,Z1189,(R u101 Z1985 101),(R u121 Z2938 121)⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z4151,(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,Z1353,Z2214,(R Z3311 u127 127)⟩,⟨Z898,(R u63 Z1563 63),Z2511,Z3690⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4007,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1064 85),(R Z1813 u100 100),Z2802⟩,⟨⟨Z459,Z4084,Z459,Z459⟩,Z1215,(R u36 Z2030 36),Z3105⟩,⟨(R u14 Z683 14),(R u21 Z1449 21),(R u37 Z2290 37),Z3372⟩,⟨Z928,(R Z1605 u127 127),(R Z2589 u122 122),Z3821⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4027,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1104 85),(R u101 Z1895 101),(R Z2856 u127 127)⟩,⟨⟨Z512,(R Z4115 u48 48),Z512,Z512⟩,Z1231,(R u57 Z2076 57),(R (R Z3182 u64 64) u190 190)⟩,⟨Z774,(R u14 Z1506 14),Z2361,Z3500⟩,⟨Z962,Z1647,Z2641,Z3907⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
