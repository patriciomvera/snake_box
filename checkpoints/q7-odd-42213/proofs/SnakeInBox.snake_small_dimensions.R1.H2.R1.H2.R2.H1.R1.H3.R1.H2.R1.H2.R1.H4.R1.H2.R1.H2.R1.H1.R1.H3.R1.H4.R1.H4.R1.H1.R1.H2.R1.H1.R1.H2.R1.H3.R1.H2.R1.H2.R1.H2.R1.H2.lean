import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2710599 : Store4 := (node (node (node (node (node (lf 57349) (lf 8523341883) (lf 2056419) (lf 57349)) (node (lf 46732801122323) (lf 1695939) (lf 17249059068) (lf 46732801122323)) (node (lf 125906229469349) (lf 1761367) (lf 14227767331) (lf 125906229469349)) (node (lf 401455) (lf 140202699579599) (lf 15033983072) (lf 401455))) (node (node (lf 11074084997) (lf 565315) (lf 16443547861) (lf 11074084997)) (node (lf 10805764233) (lf 15906611405) (lf 3244331) (lf 10805764233)) (node (lf 127005338427527) (lf 16846135515) (lf 17046683683) (lf 127005338427527)) (node (lf 6863008549520194945170) (lf 1062975421309026468) (lf 1884360) (lf 6863008549520194945170))) (node (node (lf 7305658333200028598407) (lf 125907840311429) (lf 16980599003) (lf 7305658333200028598407)) (node (lf 120958896832666) (lf 6510223377) (lf 3252619) (lf 120958896832666)) (node (lf 1925295) (lf 139103053766869) (lf 100067638165556) (lf 1925295)) (node (lf 34088551759894) (lf 2056427) (lf 14362173526) (lf 34088551759894))) (node (node (lf 13758472325) (lf 7896134315035445444742) (lf 9445872513900345000124) (lf 13758472325)) (node (lf 15100813457) (lf 14295916691) (lf 9664552976) (lf 15100813457)) (node (lf 3288719399) (lf 69825498701915) (lf 116560447045686) (lf 3288719399)) (node (lf 4094124085) (lf 892977) (lf 1925350) (lf 4094124085)))) (node (node (node (lf 1106053) (lf 516143) (lf 1859763) (lf 1106053)) (node (lf 1237015) (lf 1053962173398220994) (lf 3187075) (lf 1237015)) (node (lf 6641602578041397330052) (lf 51682885550102) (lf 15033172003) (lf 6641602578041397330052)) (node (lf 97318390276241) (lf 53332622934048) (lf 1884355) (lf 97318390276241))) (node (node (lf 13221798021) (lf 1614019) (lf 17114783959) (lf 13221798021)) (node (lf 1228936) (lf 7449747535) (lf 3178821) (lf 1228936)) (node (lf 8486322024707295297670) (lf 9224371956933029675162) (lf 1376323) (lf 8486322024707295297670)) (node (lf 522450545680990228) (lf 1108016365720846534) (lf 17047289982) (lf 522450545680990228))) (node (node (lf 92918464454789) (lf 1630279) (lf 16846119099) (lf 92918464454789)) (node (lf 6375612439) (lf 123709085556937) (lf 9663963152) (lf 6375612439)) (node (lf 3288703013) (lf 139103322218709) (lf 116560312827956) (lf 3288703013)) (node (lf 1107989974220161190) (lf 139104127590605) (lf 15302656096) (lf 1107989974220161190))) (node (node (lf 44533509398543) (lf 114912455598217) (lf 2089087) (lf 44533509398543)) (node (lf 417827) (lf 8043744303020015894674) (lf 1376291) (lf 417827)) (node (lf 7449468967) (lf 6510338135) (lf 15436529718) (lf 7449468967)) (node (lf 8389107765) (lf 1007667) (lf 16913358972) (lf 8389107765)))) (node (node (node (lf 1204359) (lf 140200551833775) (lf 1024117) (lf 1204359)) (node (lf 12282159251) (lf 7315497029) (lf 3178773) (lf 12282159251)) (node (lf 1324083581831888902) (lf 999917328870719638) (lf 1884195) (lf 1324083581831888902)) (node (lf 3959873587) (lf 1013431976714698912) (lf 16912449603) (lf 3959873587))) (node (node (lf 4765048839) (lf 1613893) (lf 16577650871) (lf 4765048839)) (node (lf 1270064576834265106) (lf 16040730831) (lf 3342663) (lf 1270064576834265106)) (node (lf 92919873962120) (lf 68725718605909) (lf 14362673238) (lf 92919873962120)) (node (lf 134153036538034) (lf 1108016365720617126) (lf 15436775508) (lf 134153036538034))) (node (node (lf 110512261111941) (lf 113812943986823) (lf 563017031415988284) (lf 110512261111941)) (node (lf 1318945) (lf 1008921229322191048) (lf 100065222246416) (lf 1318945)) (node (lf 11879686309) (lf 16980386013) (lf 15436513332) (lf 11879686309)) (node (lf 9076653868811560468630) (lf 1135037413930401964) (lf 138553498501216) (lf 9076653868811560468630))) (node (node (lf 7674638256168252833928) (lf 114362699792520) (lf 69826371108926) (lf 7674638256168252833928)) (node (lf 1466531) (lf 522468140014780436) (lf 12214255651) (lf 1466531)) (node (lf 12819226791) (lf 6376054863) (lf 139650191573046) (lf 12819226791)) (node (lf 16980091067) (lf 2056437) (lf 16980091067) (lf 16980091067)))) (node (node (node (lf 873787397950718084) (lf 4161241120) (lf 8389566517) (lf 873787397950718084)) (node (lf 14429905047) (lf 14027432077) (lf 3227941) (lf 14429905047)) (node (lf 100616656707719) (lf 9076798001593970114710) (lf 1335403) (lf 100616656707719)) (node (lf 12148170899) (lf 15504023779) (lf 14228717652) (lf 12148170899))) (node (node (lf 10134610055) (lf 125908377215173) (lf 8523833435) (lf 10134610055)) (node (lf 10805797005) (lf 16040714383) (lf 3342667) (lf 10805797005)) (node (lf 10994736881380318609442) (lf 12839492372788973043788) (lf 1376363) (lf 10994736881380318609442)) (node (lf 1499191) (lf 1007723) (lf 139652204838996) (lf 1499191))) (node (node (lf 13490266249) (lf 127008023109831) (lf 141304224522429) (lf 13490266249)) (node (lf 6509830161) (lf 5839167571) (lf 116557896908816) (lf 6509830161)) (node (lf 15906218149) (lf 16980353229) (lf 139650057355316) (lf 15906218149)) (node (lf 12550824091) (lf 131407143362735) (lf 1925348) (lf 12550824091))) (node (node (lf 14161207443) (lf 1695949) (lf 9445881521099197104318) (lf 14161207443)) (node (lf 99517413531813) (lf 134155184283858) (lf 1335363) (lf 99517413531813)) (node (lf 16040583343) (lf 123710025162959) (lf 14228676692) (lf 16040583343)) (node (lf 16980091053) (lf 2056439) (lf 16980091053) (lf 16980091053))))) (node (node (node (node (lf 155655) (lf 4228309039) (lf 2056403) (lf 155655)) (node (lf 46732801122309) (lf 1794255) (lf 17249059040) (lf 46732801122309)) (node (lf 125905424130181) (lf 51682885648454) (lf 14228414548) (lf 125905424130181)) (node (lf 401453) (lf 1144037465621479630) (lf 1867843) (lf 401453))) (node (node (lf 13221568645) (lf 581699) (lf 16443547829) (lf 13221568645)) (node (lf 10738647176) (lf 15906480269) (lf 3260715) (lf 10738647176)) (node (lf 127005875298439) (lf 14832853147) (lf 17046986878) (lf 127005875298439)) (node (lf 1482805) (lf 1099004218327990436) (lf 1638507) (lf 1482805))) (node (node (lf 11342520455) (lf 125908377182341) (lf 16980598971) (lf 11342520455)) (node (lf 120958896783500) (lf 123709085573321) (lf 3219847) (lf 120958896783500)) (node (lf 1925307) (lf 14832853205) (lf 12080144436) (lf 1925307)) (node (lf 100617327796375) (lf 1941613) (lf 15772336214) (lf 100617327796375))) (node (node (lf 1171471) (lf 8486430125394151096454) (lf 9445872513899808129212) (lf 1171471)) (node (lf 1335331) (lf 14698602707) (lf 15771762704) (lf 1335331)) (node (lf 4228259887) (lf 6510338139) (lf 117659958689846) (lf 4228259887)) (node (lf 8389107771) (lf 1007733) (lf 16913318012) (lf 8389107771)))) (node (node (node (lf 1204357) (lf 1040447) (lf 1728691) (lf 1204357)) (node (lf 47832446984211) (lf 5436448837) (lf 3293443) (lf 47832446984211)) (node (lf 8412490009117514285188) (lf 118211661586583) (lf 15033720928) (lf 8412490009117514285188)) (node (lf 1466419) (lf 53332622835744) (lf 876611) (lf 1466419))) (node (node (lf 882795696314450053) (lf 1630403) (lf 17114783927) (lf 882795696314450053)) (node (lf 10738647176) (lf 6375989319) (lf 3227973) (lf 10738647176)) (node (lf 792726454291169416) (lf 1810525) (lf 1597608) (lf 792726454291169416)) (node (lf 522450545680875540) (lf 1108016365720846502) (lf 117661971955796) (lf 522450545680875540))) (node (node (lf 110510650499205) (lf 1468216364241534982) (lf 2072701) (lf 110510650499205)) (node (lf 279240770828025870) (lf 114912724066449) (lf 10939924496) (lf 279240770828025870)) (node (lf 4094042157) (lf 15101305045) (lf 117659824472116) (lf 4094042157)) (node (lf 1107989974220161174) (lf 139104127590573) (lf 15436873824) (lf 1107989974220161174))) (node (node (lf 6493974569610265067656) (lf 114362699792580) (lf 69827176546398) (lf 6493974569610265067656)) (node (lf 811043) (lf 1744981) (lf 1376419) (lf 811043)) (node (lf 11879702695) (lf 6510338127) (lf 12214689846) (lf 11879702695)) (node (lf 8389107757) (lf 679987) (lf 17046683755) (lf 8389107757)))) (node (node (node (lf 1597575) (lf 105015844192430) (lf 958549) (lf 1597575)) (node (lf 14429642899) (lf 14027432133) (lf 3227925) (lf 14429642899)) (node (lf 100617059377319) (lf 1108007568553951382) (lf 1884323) (lf 100617059377319)) (node (lf 3691405331) (lf 1153045214564941984) (lf 16913031292) (lf 3691405331))) (node (node (lf 10134560903) (lf 1459208065340948484) (lf 2056315) (lf 10134560903)) (node (lf 14698111123) (lf 14966972615) (lf 3244363) (lf 14698111123)) (node (lf 96768366002312) (lf 53332555767885) (lf 15033761888) (lf 96768366002312)) (node (lf 134152566751396) (lf 9076870067985174806694) (lf 14227955796) (lf 134152566751396))) (node (node (lf 11342585993) (lf 127008023060679) (lf 563017030879117372) (lf 11342585993)) (node (lf 270353) (lf 941365585509941392) (lf 9664225296) (lf 270353)) (node (lf 12685025453) (lf 139103053717709) (lf 12080472116) (lf 12685025453)) (node (lf 12819341499) (lf 1957999) (lf 139653010145376) (lf 12819341499))) (node (node (lf 1543675923) (lf 114362699776136) (lf 9445881521099734106334) (lf 1543675923)) (node (lf 1859747) (lf 522464291522641940) (lf 12215148598) (lf 1859747)) (node (lf 11745419407) (lf 8523604055) (lf 1638467) (lf 11745419407)) (node (lf 12685058221) (lf 2007267) (lf 12685058221) (lf 12685058221)))) (node (node (node (lf 1089541) (lf 4161142816) (lf 16980549861) (lf 1089541)) (node (lf 118209782145171) (lf 14832738501) (lf 3211559) (lf 118209782145171)) (node (lf 127005875314855) (lf 6376087579) (lf 1925283) (lf 127005875314855)) (node (lf 12550856883) (lf 130307497435301) (lf 14362935382) (lf 12550856883))) (node (node (lf 11208417415) (lf 117111478853765) (lf 8523833403) (lf 11208417415)) (node (lf 14832607393) (lf 1712209) (lf 3277149) (lf 14832607393)) (node (lf 1433773) (lf 123709890978005) (lf 1925288) (lf 1433773)) (node (lf 34088551858214) (lf 1941739) (lf 123159664394326) (lf 34088551858214))) (node (node (lf 9731940485) (lf 118211393151111) (lf 139104127525053) (lf 9731940485)) (node (lf 1319057) (lf 6107619411) (lf 117657408552976) (lf 1319057)) (node (lf 15906349229) (lf 9298167940976811344076) (lf 12214362166) (lf 15906349229)) (node (lf 16845856923) (lf 1076488969238724782) (lf 16913301628) (lf 16845856923))) (node (node (lf 12013756563) (lf 1679555) (lf 9445881518900173848766) (lf 12013756563)) (node (lf 95119098552453) (lf 134154714497220) (lf 1597603) (lf 95119098552453)) (node (lf 16040452239) (lf 140202833862871) (lf 14362001475) (lf 16040452239)) (node (lf 1135011022429913260) (lf 2023651) (lf 1135011022429913260) (lf 1135011022429913260))))) (node (node (node (node (lf 286739) (lf 516151) (lf 2056371) (lf 286739)) (node (lf 1243022085866012676) (lf 1925327) (lf 17249042656) (lf 1243022085866012676)) (node (lf 125906229502117) (lf 51682885648406) (lf 14362001443) (lf 125906229502117)) (node (lf 401425) (lf 1843297) (lf 1867971) (lf 401425))) (node (node (lf 11074117765) (lf 680003) (lf 16443416757) (lf 11074117765)) (node (lf 10738647176) (lf 8707854109071898083468) (lf 3309867) (lf 10738647176)) (node (lf 6715398561535624495238) (lf 14967070875) (lf 12080971828) (lf 6715398561535624495238)) (node (lf 270245118056103956) (lf 9003074083391570215076) (lf 1925320) (lf 270245118056103956))) (node (node (lf 13490004103) (lf 7822338331541218279556) (lf 17114816731) (lf 13490004103)) (node (lf 120958896832652) (lf 114912858284177) (lf 3277179) (lf 120958896832652)) (node (lf 1053944579064430754) (lf 16980353243) (lf 13087703092) (lf 1053944579064430754)) (node (lf 105015642742935) (lf 8389501005) (lf 138552827412566) (lf 105015642742935))) (node (node (lf 1140973575) (lf 8486466157489704943750) (lf 9335178535360133824700) (lf 1140973575)) (node (lf 303139) (lf 14430134419) (lf 138548129792016) (lf 303139)) (node (lf 7449485359) (lf 53332690001999) (lf 123157516910646) (lf 7449485359)) (node (lf 68723570860085) (lf 958515) (lf 17047535742) (lf 68723570860085)))) (node (node (node (lf 1335429) (lf 8523341879) (lf 9224480056518695862450) (lf 1335429)) (node (lf 5838921751) (lf 6241787981) (lf 3326211) (lf 5838921751)) (node (lf 8412526040113556504708) (lf 122609976533143) (lf 1867811) (lf 8412526040113556504708)) (node (lf 3691421747) (lf 53332488618016) (lf 1925187) (lf 3691421747))) (node (node (lf 2617434119) (lf 1728707) (lf 16577781975) (lf 2617434119)) (node (lf 1310856) (lf 14027448519) (lf 3227975) (lf 1310856)) (node (lf 96768366002340) (lf 53332555817045) (lf 1638568) (lf 96768366002340)) (node (lf 103366241173668) (lf 1071983720075411622) (lf 123159530176596) (lf 103366241173668))) (node (node (lf 11342520453) (lf 118211393167559) (lf 563017031416119388) (lf 11342520453)) (node (lf 423372451980984334) (lf 123709085556881) (lf 11275468816) (lf 423372451980984334)) (node (lf 7315267629) (lf 139103322218701) (lf 123157382692916) (lf 7315267629)) (node (lf 1107986125593821334) (lf 130307497500845) (lf 15033262176) (lf 1107986125593821334))) (node (node (lf 7674638247921714299016) (lf 936859236700815496) (lf 69827176546366) (lf 7674638247921714299016)) (node (lf 1351843) (lf 51132995510293) (lf 12080021539) (lf 1351843)) (node (lf 12819243183) (lf 8523620447) (lf 15772074038) (lf 12819243183)) (node (lf 12685107381) (lf 549502932790951986) (lf 17047576702) (lf 12685107381)))) (node (node (node (lf 1335443) (lf 139650796044462) (lf 958517) (lf 1335443)) (node (lf 12282159239) (lf 14832771277) (lf 3277083) (lf 12282159239)) (node (lf 96218610196615) (lf 1108003719927611542) (lf 876579) (lf 96218610196615)) (node (lf 12282405043) (lf 1153045214564843680) (lf 17046683715) (lf 12282405043))) (node (node (lf 11208302727) (lf 117111747322053) (lf 8523849851) (lf 11208302727)) (node (lf 14698373275) (lf 16040714439) (lf 3260747) (lf 14698373275)) (node (lf 96768365985928) (lf 68725987057749) (lf 1867944) (lf 96768365985928)) (node (lf 1098981675319574692) (lf 893035) (lf 15772319828) (lf 1098981675319574692))) (node (node (lf 13490069641) (lf 118210990497927) (lf 563013732344234044) (lf 13490069641)) (node (lf 6509830161) (lf 1008921229322190992) (lf 13087408144) (lf 6509830161)) (node (lf 12684992677) (lf 14832804045) (lf 15772057652) (lf 12684992677)) (node (lf 12685107355) (lf 140203773452495) (lf 1884388) (lf 12685107355))) (node (node (lf 10403111059) (lf 745539) (lf 9445881521099734106302) (lf 10403111059)) (node (lf 1351717) (lf 1098999269653364932) (lf 548899) (lf 1351717)) (node (lf 16040452263) (lf 123710025195735) (lf 1638595) (lf 16040452263)) (node (lf 139100905971885) (lf 2007251) (lf 139100905971885) (lf 139100905971885)))) (node (node (node (lf 2483200005) (lf 4026925088) (lf 16980549845) (lf 2483200005)) (node (lf 118209782145159) (lf 15906480325) (lf 3309863) (lf 118209782145159)) (node (lf 127004935774343) (lf 14967087323) (lf 16912449571) (lf 127004935774343)) (node (lf 12282388627) (lf 1099008066820260036) (lf 15034024032) (lf 12282388627))) (node (node (lf 13355901063) (lf 125907571875973) (lf 114248139091603012690067514) (lf 13355901063)) (node (lf 103364831690892) (lf 6510223439) (lf 3318163) (lf 103364831690892)) (node (lf 1532077) (lf 139103322218715) (lf 16912810108) (lf 1532077)) (node (lf 34088551858198) (lf 1958123) (lf 15302574166) (lf 34088551858198))) (node (node (lf 11611021453) (lf 127007486173319) (lf 9445872513900345131228) (lf 11611021453)) (node (lf 1843361) (lf 14430150867) (lf 123154966773776) (lf 1843361)) (node (lf 15906218125) (lf 1826911) (lf 13087719478) (lf 15906218125)) (node (lf 9224227824150620029082) (lf 1144045712696787118) (lf 17047519358) (lf 9224227824150620029082))) (node (node (lf 14161240211) (lf 1794253) (lf 9408965512754617893054) (lf 14161240211)) (node (lf 125905692598437) (lf 1098999269653364932) (lf 1638435) (lf 125905692598437)) (node (lf 1450033) (lf 140202833862863) (lf 14362894422) (lf 1450033)) (node (lf 1564735) (lf 2023635) (lf 1564735) (lf 1564735))))) (node (node (node (node (lf 9518817198302440767492) (lf 8523341879) (lf 1859795) (lf 9518817198302440767492)) (node (lf 1243039678052057092) (lf 1794243) (lf 3162371) (lf 1243039678052057092)) (node (lf 125906229436549) (lf 47834259308566) (lf 14362632278) (lf 125906229436549)) (node (lf 97318524493969) (lf 53332622934096) (lf 1884227) (lf 97318524493969))) (node (node (lf 13221601413) (lf 811075) (lf 17114783975) (lf 13221601413)) (node (lf 1310870) (lf 5436465223) (lf 3326251) (lf 1310870)) (node (lf 8486285992611741450374) (lf 14698569883) (lf 12215189558) (lf 8486285992611741450374)) (node (lf 522450545680990244) (lf 1099008066820014244) (lf 16913072252) (lf 522450545680990244))) (node (node (lf 9731907717) (lf 8412634141899923931268) (lf 17114816699) (lf 9731907717)) (node (lf 4228128791) (lf 123709085573265) (lf 3309947) (lf 4228128791)) (node (lf 1417261) (lf 123709890928845) (lf 13423247412) (lf 1417261)) (node (lf 855784546461073558) (lf 8389500973) (lf 139652339056726) (lf 855784546461073558))) (node (node (lf 113261375774854) (lf 114912455614661) (lf 9445872510601273245884) (lf 113261375774854)) (node (lf 319523) (lf 14698569875) (lf 139647641436176) (lf 319523)) (node (lf 4228243495) (lf 69825498701911) (lf 15302311990) (lf 4228243495)) (node (lf 4094074925) (lf 1007699) (lf 16912449643) (lf 4094074925)))) (node (node (node (lf 1597573) (lf 140200551866551) (lf 2007157) (lf 1597573)) (node (lf 47832446984199) (lf 7315529805) (lf 3350935) (lf 47832446984199)) (node (lf 1368103) (lf 1108007568553951430) (lf 1867939) (lf 1368103)) (node (lf 3959857203) (lf 1153045214564942032) (lf 1925315) (lf 3959857203))) (node (node (lf 4764917767) (lf 1859779) (lf 16577781943) (lf 4764917767)) (node (lf 1269787) (lf 14966989007) (lf 3293511) (lf 1269787)) (node (lf 792726454291169416) (lf 68725987057755) (lf 14228455508) (lf 792726454291169416)) (node (lf 1098981675319574692) (lf 1108012517094375590) (lf 15302557780) (lf 1098981675319574692))) (node (node (lf 13490004101) (lf 127007486189767) (lf 563017031416119356) (lf 13490004101)) (node (lf 423372451980951566) (lf 123709085524113) (lf 98965710602256) (lf 423372451980951566)) (node (lf 7315365933) (lf 15101305037) (lf 15302295604) (lf 7315365933)) (node (lf 1107989974220062870) (lf 1067481769849749676) (lf 15772418144) (lf 1107989974220062870))) (node (node (lf 7674638256168252850312) (lf 110514207752328) (lf 69827176415294) (lf 7674638256168252850312)) (node (lf 1368227) (lf 522468140014780484) (lf 12080930868) (lf 1368227)) (node (lf 16040468655) (lf 6376087639) (lf 138550679928886) (lf 16040468655)) (node (lf 139100906021045) (lf 2023669) (lf 139654889193596) (lf 139100906021045)))) (node (node (node (lf 1597587) (lf 4161241136) (lf 8389566549) (lf 1597587)) (node (lf 14429642887) (lf 15906513101) (lf 3293467) (lf 14429642887)) (node (lf 127005338443943) (lf 1108007568553853078) (lf 1925155) (lf 127005338443943)) (node (lf 12550840499) (lf 1153045214430625952) (lf 17047249022) (lf 12550840499))) (node (node (lf 13355786375) (lf 125907840344261) (lf 8389615675) (lf 13355786375)) (node (lf 119859250946194) (lf 16040845519) (lf 3293515) (lf 119859250946194)) (node (lf 483363) (lf 68725718556749) (lf 1884328) (lf 483363)) (node (lf 134153036538020) (lf 909419) (lf 138552693194836) (lf 134153036538020))) (node (node (lf 110512261177481) (lf 127007083520135) (lf 141304224653533) (lf 110512261177481)) (node (lf 794657) (lf 1728595) (lf 13422952464) (lf 794657)) (node (lf 11611185293) (lf 16980353237) (lf 138550545711156) (lf 11611185293)) (node (lf 12819325083) (lf 140203773452463) (lf 1867883) (lf 12819325083))) (node (node (lf 12013723795) (lf 12175328519692063703106) (lf 9445881521099733975230) (lf 12013723795)) (node (lf 1315075282931302404) (lf 120960574963908) (lf 1597475) (lf 1315075282931302404)) (node (lf 12819226767) (lf 140202833862875) (lf 14227767363) (lf 12819226767)) (node (lf 16980091061) (lf 2007219) (lf 16980091061) (lf 16980091061)))) (node (node (node (lf 4630683653) (lf 1597507) (lf 16980549813) (lf 4630683653)) (node (lf 963870385950048390) (lf 13758931085) (lf 3195179) (lf 963870385950048390)) (node (lf 127005875364007) (lf 14832853203) (lf 16912769148) (lf 127005875364007)) (node (lf 12550824083) (lf 1099008066820260004) (lf 1867976) (lf 12550824083))) (node (node (lf 13356032135) (lf 125908377247941) (lf 17114833147) (lf 13356032135)) (node (lf 120957017735308) (lf 6510223437) (lf 3285391) (lf 120957017735308)) (node (lf 1532079) (lf 15101305051) (lf 17047027838) (lf 1532079)) (node (lf 30239925518358) (lf 1925347) (lf 15436791894) (lf 30239925518358))) (node (node (lf 13758505101) (lf 127008023044231) (lf 9445872513900345131196) (lf 13758505101)) (node (lf 15100813457) (lf 14698586323) (lf 15436218384) (lf 15100813457)) (node (lf 1433647) (lf 53332690034775) (lf 13423263798) (lf 1433647)) (node (lf 1548349) (lf 7449976881) (lf 1884267) (lf 1548349))) (node (node (lf 945853788618670227) (lf 1925325) (lf 141304359002337) (lf 945853788618670227)) (node (lf 99517145063557) (lf 134155184283844) (lf 1638563) (lf 99517145063557)) (node (lf 3288719377) (lf 140202699612375) (lf 15033172035) (lf 3288719377)) (node (lf 516155) (lf 2023603) (lf 516155) (lf 516155))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x86221ec3b90879 0xffc0e745f1840a 0xfdc0db41c7838e 0x6540e541ad835a) (w 0x73e07f81ac836f 0x8342f9c43508dd 0x17de16c83048beb 0x17e622683e705dd)) (q (w 0x118a2fdc3e708dd 0xc3a231c46707e2 0x17d2233c4290702 0xfcc1d345fd86da) (w 0x10241d543a18742 0x100c23943a787fe 0x75405b43ff87fa 0x6f22ffc0bf018a))) (q (q (w 0xc12300c46f07d2 0xfd417b460387d6 0x100c17c42f785fe 0x6f217fc41d08ba) (w 0x1816046845d831a 0xc4a303c2d905e1 0x10d422846098852 0x183604683068c17)) (q (w 0xff418b460f85b2 0xde412683118622 0x184611d82fa862f 0x102309c43f08c1) (w 0x46c1d7404184aa 0xeba30ac253085a 0x94c18a461784a6 0x186e21a846a8c33)))) (q (q (q (w 0xbd230ec3e708d5 0x10d4236461f846a 0x188e21282f88c43 0x3e408085d90289) (w 0x189e12a83108c4b 0xbda309c47f0c25 0x7f410d4629846a 0x6ac1f281a48c57)) (q (w 0x129425e84b6834b 0x6c20d5c13904ee 0x95400c43e58332 0x4e424784a68c5b) (w 0x18be16e82f8894f 0xbca318c42b0395 0x107c23042f385b2 0x107417c463383ee))) (q (q (w 0x9bc14982708c6b 0x18e60a881448c6f 0x18ee11a835505ed 0x18b2107c20f0289) (w 0x3bc098462d8456 0x104c179463d81da 0x189e1ba862685e7 0x11ba31fc0dd0149)) (q (w 0x102c0e644398872 0x1104194464187fa 0x191621581cc8c87 0xc12252c4a50271) (w 0x10c40e646478bf6 0x3bc07884f30c93 0x193610282168c97 0xe8a327c2070375))))) (q (q (q (q (w 0x112420646518472 0x194e105821a8893 0xf4232ac43f08e5 0x195e1ce83a302b2) (w 0x7be0f781f50289 0x12ca0fac18d034d 0xd9c18146598982 0x19761e4839c8cb7)) (q (w 0x103232fc3c9073d 0x6ea330c19f0886 0x7e40a24663831a 0x123c24641f183e2) (w 0x12360cd840c83f3 0xc0a247c19b0289 0x10d4226466585b2 0x19a610386628ccf))) (q (q (w 0x872335c4410819 0xf1c227466d83d2 0x7a420b84508cdf 0x19ce148844c8ce3) (w 0x3bc08f848f0395 0x19de0ca81ae8ceb 0x19da33cc1170289 0xfa40d4467b820a)) (q (w 0x19c620b867103d2 0x4e233ec19f0819 0x12cc13b44a18942 0x7cc0f681448967) (w 0xbbc1f3845083db 0x1a061e6839e8cff 0x6c2330c2e50cc1 0x1ec0d0468382aa)))) (q (q (q (w 0x68616084d680f7 0x11ba342c3cb073d 0x121c003468787d2 0xb9c20644878912) (w 0x1a2610281c08913 0xc1a345c2430745 0x90c17b43eb87d6 0x1a3e1ab82f88d1b)) (q (w 0xc4a348c2050cc5 0x764206469385ba 0x5cc035469583b6 0x7560ea81fa82e7) (w 0xc1a0fdc0590159 0xa741cf46978112 0xab41c846998746 0x1a7616e82fa8d37))) (q (q (w 0x1a7e1b9820b08dd 0xc3a350c3d70289 0xdd418746a386f2 0xb9418a46a585c6) (w 0x732353c4310136 0xf72354c03d007e 0xe641d546ab856a 0x1abe0b881268d5b)) (q (w 0x1aba358c0350155 0xc540e681cb0d52 0x840d946a98132 0xdcc2fa46af815a) (w 0x1aa404c864a8d67 0x5ac04a81268c97 0x1aa60e481cb01de 0xea235ac11f0391)))))) (q (q (q (q (q (w 0xec09246b787a6 0x18e235cc171038a 0xdc1d7463982da 0x1af61b985f68d77) (w 0x1afe1f98409035d 0x1a72360c427075d 0xa5c1cb46c3884a 0x7e60fc80068d8b)) (q (w 0x170a363c37b0621 0x1b2604480990d7a 0x852365c1230399 0x84410746cd83a6) (w 0x108c08381b2841f 0x6dc0b881cc8d9f 0x10bc35a4171832a 0x1b4612483028d6b))) (q (q (w 0x1b360db81710d99 0x6ca369c25704e1 0xdec30446838d06 0x1b5e10781b68dab) (w 0x1a7a36cc0250189 0x1b340d8469f886a 0x10ac36b46cd832a 0xbec11c810a8daf)) (q (w 0xd2417c410b8366 0x1ade12486b68db7 0x12aa36ec02305f5 0x12ae11982770cb2) (w 0x11e623c83f908f5 0x99223dc0ef0d71 0xef41ed42658456 0x98e115826287b7)))) (q (q (q (w 0xba2130c22b04c1 0x8a412242e9845a 0x91e1148246848b 0x4a2092c0ef0249) (w 0x3bc093412981de 0xf761de83dc824f 0xf421e7c3bb079d 0x3b408443d18776)) (q (w 0x436076810c8213 0x18e203dc1d900f5 0xef435541d981da 0x44607381108c73) (w 0x92a119c2210465 0x39407b424b8446 0x196620d865e81ef 0x1a12328c4210ca1))) (q (q (w 0x1084345465f8836 0x1a2e21282fa8d0b 0x19d2344c08d0d11 0x6e43254675885e) (w 0x1e24580068c97 0x4e2245c49f0271 0x12d413b41398946 0x128e25b8276893f)) (q (w 0x10f213bc4b904ed 0x131c21e44b5898a 0x122e261848a887b 0x1262249c4c10925) (w 0x130425644998982 0x4e625f8138895b 0x125a24fc4bf093d 0x12f42574497897a))))) (q (q (q (q (w 0x1e25e8006895f 0x62251c4bd0945 0xa0400c44b78b1e 0x8b611680188503) (w 0x62114c2290031 0x87c00c44b989ee 0x8ae1158018843f 0x62117c22f0031)) (q (w 0xa1c00c427b84f6 0x12f62958018850f 0x6225fc5850031 0x15e400c44c18aea) (w 0x13162c980188987 0x62263c5970031 0x157400c44f78afa 0x15762c480188a57))) (q (q (w 0x622bac5810031 0x135400c45458a8a 0x5e00b82888033 0xa2226ac4fb0511) (w 0x4c144400f801e 0xa2628d84d48027 0x1ea25bc51b096d 0x38c25c407b81e2)) (q (w 0x87e27c821e8973 0x12f2117c0f3045d 0x143c25f44bd89d6 0x130627f84c0897f) (w 0x1312261c5030985 0x148c26344c58a3e 0x135628384f6898f 0x157227bc4f30a55)))) (q (q (q (w 0x142c2ba44fb8a26 0x141e27785448a07 0x71a00cc4cb0031 0x10c432544cb8cea) (w 0x151610286048a57 0xbdc170823b0459 0x157620e834905f2 0x15d604a80910451)) (q (w 0x15e6102808d0379 0x46c2bec42f075d 0xddc1be80128b03 0xf3c0ad846086fb) (w 0xbe417b829d0806 0x181217fc2ff083a 0x83c3184585841a 0x163e10582188b13))) (q (q (w 0xdbe1b8836f0945 0xdc610582050ae1 0x9ba2c9c1850435 0x24404a85750456) (w 0x65407f81b28b2f 0xb841144605883e 0x19d6102855e8c97 0x1aae04a80910979)) (q (w 0x1ae604a80910a0d 0xe3236fc11b0755 0x10fc23b46e1857e 0x1b9610681bc8dc7) (w 0x9da1b0c3610871 0xe2215fc2bd057e 0x64c0de436386c6 0x1b9e19683628873))))))) (q (q (q (q (q (q (w 0x1b82150c2a1079d 0xdb423846e18666 0x93423346e9841a 0x187e1a9861e8dd7) (w 0x1c2376c0890625 0xe2a025c05b0096 0x1bc615f86ef86d6 0x86a379c3b90899)) (q (w 0x10dc22846f58412 0x1bde214847c886f 0xbba37cc4250c21 0x11c237dc2250442) (w 0xc3a0b2c16302ca 0x1bca37ec42d04a6 0x52c22a46f3876a 0x10de0f184368dff))) (q (q (w 0x1c060da840508c1 0x11ae1dc83b708d5 0x806100843b08dd 0xea221dc41f0e01) (w 0xb7417e446f84a6 0x1c0e0ef82188e03 0x862382c0290451 0x12fa0f1c1e303fe)) (q (w 0x1c1e00780170026 0x11da37fc14d0dfd 0xb7430c4709890a 0x1c1607687048e17) (w 0x17e2386c0170455 0xe22145c28b051e 0x4c26a45f9866a 0x1c3e2e18017001e)))) (q (q (q (w 0x10940cc86830215 0x27418a410b8df2 0x1bf2388c43104aa 0x94c13846fd85ba) (w 0xbec14d82468e27 0x1c56005824785f2 0x11c238bc0130e09 0x3b40d7471987a6)) (q (w 0x10140d9471b81e2 0xc6420383ae8e3b 0x1c8619a856e8e3f 0x1c3612682550e19) (w 0x492300c2070c01 0x4961d783a902ea 0x9aa391c2af04e1 0xf6a392c2710046))) (q (q (w 0xb94116472782f2 0x5fe0bf86f48e53 0xc3a37ac6fb0aed 0x7a4227472b86fe) (w 0x1cb615a8262889f 0xf4159830d04c1 0x1cbe03a80b6861b 0x1b2a398c34905ed)) (q (w 0x26405346cb885e 0x1aee01a86ba8e67 0x2b239ac0990625 0x190418a4737808e) (w 0x11411647398132 0x1cf615982628e77 0x17da39fc5f30a79 0xcc056474186d2))))) (q (q (q (q (w 0x2242fb4743814e 0x121c25482328e8b 0x12a61b4838a8467 0xadc1ed474781ae) (w 0x1d2601d812687b7 0x19ea3a5c23905e9 0xd7c1c4467b83e6 0x1bfc10e474d865e)) (q (w 0x3a40dd46ff83d6 0xe64206474f81ce 0x1d4e02680ac8ea3 0x1d5619a84170df5) (w 0x6b40d881990e09 0x8940c683ec8eaf 0x8ec17b4759844e 0x16c06d80c48eb7))) (q (q (w 0x6140ef84d30ebb 0x81406b821b0432 0x1d7e19180b3043e 0x17c23b0c1390969) (w 0x88c306476383be 0xb3c2b9460d844a 0x1d9e06f83908ecb 0x86c0c284d30eca)) (q (w 0x1d8c3098595040e 0x1d7c2bf8323064a 0x1d941c847638b22 0xc9406880d309a6) (w 0xc9c17c47698646 0x1da43b1476b8646 0x15ea3afc75f0afe 0x8142bc81bd0dda)))) (q (q (q (w 0xc940c683270ddb 0x107c2a187638ab6 0x156c2c8875f07de 0x1d8e1f787628ebf) (w 0x1d8c2a184230b05 0x63435785428ec7 0x374376821f0316 0x156c19283270166)) (q (w 0x10a424046ed8ec6 0x3741c9860d0af6 0x1bb42258323064a 0x1172376c75f0ab6) (w 0xc4c3b1c089040a 0x1dac31183ef0a86 0x1da61918325064e 0x1da43b5c60d0af5))) (q (q (w 0x1bb42bf87550aee 0x1a5a376c55b0ebe 0xea234bc2250446 0x1d7e21383d5049e) (w 0xb84116868d0b05 0x1da61ab84f90c6a 0x156a3b6c1010359 0x2e4037476f8c1a)) (q (w 0x1a4269805300da 0x18c0be838b0576 0x81410d80af019a 0x15da031c52901ae) (w 0x104420985910ed2 0x76c0eb870880db 0xb743b486090e5e 0x1db42c1406f8852)))))) (q (q (q (q (q (w 0x5843b040af8a52 0x63433181e107da 0x15dc3aa80af0a86 0x8640ef814b00de) (w 0xdb42ca806d0436 0x81406b806306ba 0x89c2c584f5044a 0x1dbc2bd857f04ea)) (q (w 0x1a6a036c6ed0ab6 0x1842ff406f86f2 0x1862c6821f001e 0x1841bc82c30721) (w 0x2be216846e80c3 0x14a205cc0d30ca5 0x18403a80a500b2 0x8142c940618ae6))) (q (q (w 0x384113c4d303b7 0x1dac03085ff81a2 0x1862ad86ed00da 0x1a6e00b800f043d) (w 0x9b2376c32b0df5 0xd2c2bb46fb847a 0x1b403086ed8dda 0x16441a485768e5f)) (q (w 0x18439784110826 0x164054406180da 0x1866216861880db 0xbea397c39b05f9) (w 0x126407b47618472 0x126620e86da81ef 0x1b6e18982b30629 0xbea3b4c0530145)))) (q (q (q (w 0x119a3b8c2f90536 0x35c1c4477384b2 0xdec2a2857a8eeb 0xc3c01e83128eef) (w 0xf3e14e83ce8ef3 0x86a12dc25b0621 0xe4a3bdc20501ae 0x1c9c23b477d81ba)) (q (w 0xd9c2fa472788e6 0x63420c81a88eff 0x1d8621087608f03 0xb7430fc41d0c3d) (w 0x1a3e20e868e8f07 0xdc054478585ba 0x18a3c3c2dd062a 0x15cc12a831106ba))) (q (q (w 0x1843b7857b012e 0x47436040638ab6 0x118a360c2570732 0xdc05246c58d8a) (w 0x1e2e06981da8f13 0x1dac02280970149 0x184031857f01ba 0xe42030c5730ab6)) (q (w 0x8dc13640638592 0x4040d9478d8592 0x1e4611c82f68f1f 0x24c0cc82e500fd) (w 0xc5c31380128f27 0x1634009869a8c4f 0x96e04b825a8d37 0x25c12a878d0c4d))))) (q (q (q (q (w 0x16343b58627808a 0x1e560ae83d08f1b 0x8b4083802b074a 0xd24345840705c2) (w 0x108c3c883470472 0x1e5e3ca83a0874b 0xca23ccc2c304e5 0xe8c3cb8401067a)) (q (w 0xdd410f81070056 0x108c030879305c6 0x156c3c687990d36 0x22435e85948803) (w 0xb9c206807f084e 0x41c220821f0332 0x9941cc83a30cae 0x1a6c13784010af6))) (q (q (w 0x1e6421180610b1a 0x13e43c683a50aee 0xb2413941078ab6 0x1e4c3b54107820e) (w 0x41c11e83a5843e 0x41e2ad878d00c2 0xe92200c2e10ec1 0x1843c68107009e)) (q (w 0xe641d141078ab6 0x1dae1ba8642874b 0x41e2b981070b05 0x1e3626981850c99) (w 0x15ec1ba83790d35 0x1d941c8835d0606 0x1d9611282230f1a 0x16543cbc207042d)))) (q (q (q (w 0xe442698777030a 0x77c3b2829900be 0xcac06e80bf0182 0x150c20a80610dea) (w 0x1d92083c55b020e 0x30405f81df053e 0x41c1a5806105ee 0x41e2ad85ff0ab6)) (q (w 0xa661bb84450651 0x1b922ffc1eb0cdd 0x56c1e8466f831a 0x1bd617187788dcb) (w 0x18623b2c1e9034d 0x1d842c1477785ca 0xe823ccc2dd0ae6 0x1dbc2bd479b81ea))) (q (q (w 0x11414047998f32 0x25c049821e8f3b 0x1fc12a821e8f3f 0x1e86030879f062a) (w 0x2b23d1c045043d 0x13410f47a58046 0x104c17747a78086 0x89419587990aee)) (q (w 0xcd417747998442 0xbdc11c85828f53 0x16443aa85770f32 0x1d562b981070afe) (w 0x17c23d5c0d70431 0x18406085f181a2 0x156a3d6c55b0f32 0x18bc2bb45f18be2)))))))) (q (q (q (q (q (q (q (w 0x1dbc2bd87990826 0x1ebe3aa85830836 0x10243c6805b0f41 0x3d405f83a307f6) (w 0x1840ef81a70be2 0x106c2ad8573031a 0x1dbc2bd85830eaa 0x4e22f8c7af0f32)) (q (w 0x134c23484b502fe 0x36c24181e103ce 0x30423087ad01a2 0x9d42c584f50be2) (w 0x1d64219844b00c2 0x1d5420d81070ab6 0x41e3d787990b06 0x30406880db044d))) (q (q (w 0x184083854303ee 0x1863cc87550ab6 0x8f43cf86190b0d 0x15ec2c1857300c2) (w 0x1c8c18840618ede 0x87c386869b008a 0x13e411e82370f3e 0xb942b985830b1a)) (q (w 0x1dbc2bd806105c6 0x9bc02787a28183 0xe741e4869b049a 0x101c17282e30182) (w 0x160c20d857300c2 0x1863aa876f0af6 0x1a6c353879d04dd 0x1842c684f90e1a)))) (q (q (q (w 0x87c0ce807e8183 0xb8c1898711064a 0x18404c84310182 0x3f42c483828183) (w 0x9e42c684f90a56 0x264218831304fa 0x87c0ce82e500c2 0xa5c12a82530742)) (q (w 0x184139826f0592 0x186429540c18182 0x11410f819d05ca 0x18404c80c100b2) (w 0x41e17183128183 0x2a209cc0d90b25 0x2640608227809e 0x101c1ce40c180c2))) (q (q (w 0xe8c010821e84ab 0xfdc204819d006a 0x87e03081cb038e 0xc0a060c0c10ae5) (w 0x15ec112822306d2 0x18fa13ac57f0182 0x9d4060857b0d2e 0x106c376861284f3)) (q (w 0x8640ef81e90b22 0x10ac10f81fd0192 0xdcc2ca40c980c2 0xc0c18382750192) (w 0x894060857b0446 0x40429440c184f2 0x150c0ca84230366 0x14a2060c0610182))))) (q (q (q (q (w 0x9e406080910f4e 0x46c09840c180c2 0xbdc22d82548193 0x150c0ca81b10d16) (w 0x104c20a85910aee 0x184060840f0822 0x87e06e80a68183 0x160a0e8c43103a1)) (q (w 0x37403740c18182 0x89608d81cc80df 0x1a4a12ac4250365 0x5e40a242758862) (w 0x3f40e681c70336 0x1842c684f90236 0x6743d3813084f3 0x46c1d581cd04f2))) (q (q (w 0x30427c85750a52 0x9e61cc8061085e 0x8c01480c90a51 0x30603080c104f2) (w 0x65413cc4230365 0xe0e211878e84fb 0x2aa060c0c10b0d 0x344055440f80b2)) (q (w 0x306060858288b7 0x4c20abc1570211 0x5c26144b580a2 0x134e2da8013001e) (w 0xc44189825f0e51 0x5bc1ee44f9885a 0x4040cb81ae8ab7 0x15ce21781c8835f)))) (q (q (q (w 0xea22bdc2d9060d 0x10b43854583884e 0x1236217848c8b0f 0x7e22c5c3990b01) (w 0x19fa2c6c0810106 0xb8c3b54591866a 0xb240094595867a 0x74c0a245f18586)) (q (w 0x10a4171872a8cff 0x3ec0c4812e8d2f 0x26418841898092 0x6fc01883068d37) (w 0xa9c12546ed811e 0x39407487648e17 0x13a2388c4ed0832 0x1c8e0c284c900a6))) (q (q (w 0x82c05880690199 0x10f424a84c90ca6 0xa34251849f01b6 0x1d1c1c486e7054e) (w 0xb6420983ed0606 0x4dc075800501d2 0x161b4851509ea 0x11425c82e10d1d)) (q (w 0x1428080a9009e 0x194a034c51d09fa 0x11fc29080a90e46 0x1a628e80690a12) (w 0x3361b9820b0c8d 0x1a6a075c0990629 0x24425c413786f6 0x10bc28843ed812a)))))) (q (q (q (q (q (w 0x4c408981ec887b 0xfb407f804d035a 0x19fa24ac51701c6 0x1340d6813502a6) (w 0x132628b80e301fe 0x145c07181ed0359 0x13d621e849502e2 0x75c36683f500fd)) (q (w 0x13d407c86d7028a 0x145c07184c90972 0x73408c81b702e2 0x38e21e8195092a) (w 0xc1221ec35d0609 0x47c356449586e6 0x13d620986068993 0xc12071c0e309d1))) (q (q (w 0x2340df45158c3a 0x39e07480e70a43 0x1d82082c1050cbd 0x8143a7460785ba) (w 0x11ba071c0e309e2 0xadc009446f8732 0x42e170810a856f 0x98230ec0e30e21)) (q (w 0x28a33fc3ab056a 0x160234dc0950086 0x95c1d7467f8cfe 0x22405346ad823a) (w 0x1c8e14b839c8e23 0x11c2394c0890e81 0x7ec27e472b8416 0x1d5606e84e90e9f)))) (q (q (q (w 0x13f402c87290145 0x1ca63aa84e90a12 0x142439480d10009 0x1182002c61d0eaa) (w 0xbf2284c1df06ae 0x107428447298806 0x1424201868e8a13 0x14280861d0a3a)) (q (w 0x105407280e9034e 0xe5a071c0e309da 0x1d6c1f640e5855e 0x13c4068806909fa) (w 0x1404071835701ce 0x1d3c30e851d000a 0x10bc264400589d2 0xd7415d838a80d3))) (q (q (w 0x39e1cc861481c7 0x3a611e804f04dd 0xada1f6c0930eed 0x1864188863705c6) (w 0xfb425c80970d76 0xe6412983a901d2 0x142828517085a 0x1627e850d0a22)) (q (w 0x1da2074c34d0d89 0x13405442b781b6 0xa8e15187948973 0x19ea264c4250c5d) (w 0x10843a544e98846 0x6be21181ae89db 0x42a278c4250e29 0x10c439c4015802a))))) (q (q (q (q (w 0x5fe069817e8217 0x1c22145c4170515 0xfec1d844fd884e 0x6641c143ad875a) (w 0xec617084f08707 0x1cba145c3370515 0x1184231843b0806 0x1c5a278c1f706ae)) (q (w 0xf3c17e4501802e 0x10ec231840302b2 0x10741ab81f70c66 0x8ce002823282b3) (w 0x1c1a17ec47f0ca9 0x46409843cf8bb2 0x24c263443b8086 0xb8c18c4463812e))) (q (q (w 0x64c0df43198852 0x19cc17745058116 0x12440424509866e 0x29a286c005090e) (w 0xa8c01545118126 0xdb41b485c68057 0x191a28ec3890a2f 0x18560468373041a)) (q (w 0xe4a30ec3bd0d41 0x23c28640e581ca 0xd44232408f8116 0xec01f83108c5f) (w 0xcc01b83108c67 0x10b412986a48c8f 0x19ee258824a8ce7 0xa361c5828d0711)))) (q (q (q (w 0x7e2243c005090d 0x1400341f9800a 0x129600284a4800f 0x1282253c005094d) (w 0x1424544a1800a 0x6ae00281aa8917 0x4ca002c0050b19 0x12ea2c6c0430232)) (q (w 0x82c3d5449f893e 0x1a861cc86de8977 0x5c00780130a05 0x56c06246c58b9e) (w 0x3bc33c415b82ba 0x29233cc3ad02bb 0x102383c0970c8e 0x10604b86330c8e))) (q (q (w 0xeba13ac09904e9 0x18ce216811d04be 0x123a286c0730a19 0x123e0e385890226) (w 0x1dd2112c42f0449 0x43c1d54647866a 0x1c5621786a08e13 0x98238bc33505e1)) (q (w 0x10bc36f472f806e 0x1d5c205868a8dbf 0x1a2e21287430362 0xfe1d5803f0751) (w 0x92a39cc3bf077a 0x12da256c4b3095a 0xe323a5c091012a 0x10841ce474f81aa))))))) (q (q (q (q (q (q (w 0x1d561df83bb0472 0x72a0e0c20d0381 0x19ea3a4c1c90e92 0x63429041f983f2) (w 0x1d661ae85f48cf7 0x2923b4c0930151 0xef436f476b81b6 0x1a1c0dd46df877e)) (q (w 0x1a1e0c585788377 0x1dbe0f081e7094d 0xd743bbc20b0be5 0x1e3e06880ac8f1b) (w 0xe1a3cac0d30439 0x63c0d3479986ce 0x107c0fb862e831f 0xe421ddc3bb0782))) (q (q (w 0x8c417943c1859e 0x444245849a8c5f 0x26410a81b68917 0x17a210ac5c30862) (w 0x126e34f83bb8776 0x11a40a18141042a 0x104416c85088283 0xb4c023876a8287)) (q (w 0x17841ca84f904a6 0xa1413f851b0902 0xd74188844b08d2 0x15b424d85c30bea) (w 0x14ea0a0c3bb0282 0x25c04984b70ea6 0x37424d85c30282 0x8563d282f68283)))) (q (q (q (w 0x1b243a585b50692 0x9fe2e785e9014e 0x38427181850ca5 0x16142aa42d381a2) (w 0x9fc2b685cf0282 0x29a13fc5cf05a6 0xe5604c82d385a6 0x81c0de808905a5)) (q (w 0x15541ca856d031a 0x173c13f85c30282 0x1e34240839284ff 0xcac225846901ba) (w 0x155420a81e90c16 0x50613f85cf0282 0xbe213fc0dd0159 0xd2c17b42d38696))) (q (q (w 0xeee04c821e872b 0x17643aa860f0b69 0x15b4142830104c2 0x92439c853b0dbe) (w 0x5042f684270b06 0x5061de85e1077e 0x5042e180af0b49 0x5061df83bd0bc2)) (q (w 0x28a142c2a90355 0x180c2bc42a9809a 0x12de1b4849b811a 0x1782271c08d0e81) (w 0x170a284c53b0dbe 0x504284856d096e 0xef405785e08283 0x2be2d28141077e))))) (q (q (q (q (w 0xc0a0a0c47f0dc5 0xda429943bd8e16 0x10bc21585e4877f 0x3bc36b4509839a) (w 0x146e05781950a12 0xeb229dc0450989 0xa9c3a345558e32 0x48e09183ae854f)) (q (w 0x14322b6c1950c89 0x85a286c02f0182 0x37407245798412 0xcdc19884b281cb) (w 0x16961a8859c8967 0x12820c7c1e5031d 0x55a0f2c1ff0412 0x3bc0e44025804a))) (q (q (w 0x254262415781e2 0x10e604584388943 0x5122dac3cb0211 0x2bc2654145815e) (w 0x7c605781f08997 0x195a0f6c0af03d9 0x2bc0ec45c3815e 0x83e057820e83b3)) (q (w 0x1b5a0f7c0af03dd 0x2bc2c445cf815e 0x3e057800e8b13 0x5a009c0af0025) (w 0x2bc1be4017815e 0x1766057870c86fb 0x17c22f0c0af0c4d 0x2bc28045e9815e)))) (q (q (q (w 0x17b605786788a03 0x123a0aec0af02b9 0xcd427a40af815e 0x13d60078506891f) (w 0x17c6007801709ed 0x13ea305c0ed0365 0x189e00780170026 0x13d232bc18d0dd9)) (q (w 0x143a27ac0170026 0x9e607880ed04f2 0x19e600780170979 0x1152364c1030261) (w 0xfa40d346d783d2 0x7840f384a48dbf 0x1bb606e81fa8dc7 0x182a385c6df08a1))) (q (q (w 0x164c26e460b81e2 0x164e06880db040a 0x1c3621181010749 0x15ea1c9c47f0725) (w 0x46432247198112 0x108c08086768c8b 0x1ce606880a68cef 0x1912057c20f015d)) (q (w 0x5f43154645832a 0x1286250856e8c57 0x7c23a0c19d0449 0x4c33c474b822e) (w 0x17c600985f08cf3 0x86a3aac1950449 0x4423b5c2030302 0x160427d411182ce)))))) (q (q (q (q (q (w 0x1af604686bc82cf 0x6d20b3c22f02cd 0x4042478d83da 0x162c31c86a08003) (w 0x8942894085885e 0x37420746a181e2 0x18e631c83aa881f 0x83a3cec02b0741)) (q (w 0x10ac0e4812b02a6 0x1e8607e865e8f3f 0x6b23bac3690ee9 0x197c0a247a383ee) (w 0x5ac0f781af0d7e 0x1640d7c131026a 0x7b40d646bf8202 0x40431e81ae8f4b))) (q (q (w 0x7e601881f8835f 0x6c40d681970c49 0xcfc1a780168c4b 0x1eb620b82ee8f4f) (w 0xeb23d7c2510025 0xf5413047b187a6 0x40c11e83a084c3 0x1ece081823d0056)) (q (w 0x1ed61f783fb0745 0x17dc0df82ab03f1 0x4a20fcc2d9060e 0x43c0df412982d6) (w 0x3de07b81e482d7 0x1ec20dfc3bd070d 0x5e40e341e58492 0xc1e08d8715010a)))) (q (q (q (w 0x15cc0cd861d074d 0xd440f88612870f 0x184e12783ae877b 0x106c1ce85b50745) (w 0x187601d83ae8b6b 0xbc40df80050961 0x18f2002c41305b2 0xeaa0dfc4ff00b2)) (q (w 0x40c1d244b187ae 0x5bc03444ff847a 0x18e631c83ae8c7b 0x13023d8c24f0759) (w 0x1ede00b800f0026 0x109c0a2815d0961 0x197611b865c8963 0xd16220834508c9))) (q (q (w 0x1b8a220c10f03c9 0xf5c03446e38302 0xb2c02f82a48f73 0x17e1e4823706b2) (w 0x1f603e832705d1 0x7760cd848d03ba 0x11ba152c37f0631 0x65436742e9885a)) (q (w 0xd6621184f08633 0xf02237c4110ccd 0x88411943c181c2 0x13c6216871e8467) (w 0x113a28dc4690a35 0x106436b444f8832 0x1b3e02887b28ccf 0x1642312c71b0c49))))) (q (q (q (q (w 0x8842554417882e 0x88e11184ac8443 0xf920fcc60d03f1 0x5621f2c41f03ee) (w 0xab41d4415986b2 0x12ae022827086b3 0x12b616482c3001d 0x5122c8c6b708e1)) (q (w 0x83c1cc81dd0f72 0x60c0c084a683bb 0x18360f786248307 0x13ac3dc81ef03b9) (w 0x41420f853f087e 0x41629a85370732 0xa9e16c82a70cb5 0x14199832d0445))) (q (q (w 0xa9c16c8305005e 0x1616c83670cb6 0x196c0dd844108e1 0xd14280402f86ce) (w 0x7741e5865f073a 0x10fc1cc841b03e2 0xbac180875f0f72 0x14b41cc865d09d6)) (q (w 0x77629b85350836 0x161b3846b0009 0x9241d7810f0d11 0x109c0f8c08d0af6) (w 0x14dc1cc853f054f 0xba196c5270a6a 0x10240e54333840e 0x151429341cb87f6)))) (q (q (q (w 0x120eec52503ba 0x1c6426543458182 0x1a41d781790492 0x1a61cc842f023e) (w 0x82c1b985910605 0x14fc08fc2d9085e 0x14d429b839903ba 0x110635e85268797)) (q (w 0x7760ee853f0796 0xcb21e5c2570455 0xc0417581dd020a 0x14dc1cc811e820b) (w 0x41422081050a6a 0x224124857a820b 0x1504199854c823f 0xcb620f860c83bb))) (q (q (w 0xa4036811f04dd 0x3240998151021a 0x175408d859f00b2 0x8ac0b340c9820a) (w 0x1d543028091012a 0x1754082850f0192 0x159c2a2854e8193 0x66c25840c98192)) (q (w 0x46c10785730812 0x15cc3078566821b 0x5bc2f683a70492 0x45c098813303b2) (w 0x324196813b027e 0x167c2ea80590a1e 0x5e404240c9820a 0x1600285e4823f))))))))) (q (q (q (q (q (q (q (q (w 0x21404486a10219 0x162c12480690af6 0x41406483990f42 0x72c315813480d3) (w 0x29c3d080fd01a2 0x1641b48745015e 0x30406480050b42 0x1a42a88105037e)) (q (w 0x1502002c0690b96 0xb9c33e4085896e 0x12c436085f109ee 0x15c421f84270ebe) (w 0x157c1a284ff0cba 0xe643d0841b09e6 0x1425b80c9020a 0x67c24480168397))) (q (q (w 0x19743af86c10a0e 0x10fc21384b109fe 0x13bc0ee85590a8e 0x1e84002841b05b2) (w 0x77606481050732 0x7740e585450ac9 0x15142b441cb800a 0x140e581dd8aa2)) (q (w 0x1a437685a0800b 0x1252034c005020a 0x157c2b8840f0112 0x41400282d90a8a) (w 0x4fc1de41cb80d2 0x109c0f884f30962 0x1a4002841b0396 0x32408283990f42)))) (q (q (q (w 0x1af41538558800b 0x3241cc80050a82 0x1603481dd00d2 0x9e402680430451) (w 0x4143868383035e 0x1682034c0050192 0x41403481bf0d7e 0x1cc2002c0050192)) (q (w 0xd4c33c40698472 0x1b642da40c98682 0xe641ab82390ca2 0x864371821a820b) (w 0x72e1cc8650827f 0x19fa0b6c16d0289 0x1a120eec11b085e 0x16020f8c3990206))) (q (q (w 0x1c5213cc22f0456 0x10242b9411f823e 0x9241e981fd0766 0xc1418485150bf6) (w 0xba153c373085e 0xbfa017c3670bf6 0x5c11442ff86ae 0x90c11f82890026)) (q (w 0xcb6103802e8613 0x21a199c2db0609 0x21e06084870922 0xa9a1a2c0890199) (w 0x1a6c0e684c70112 0x374217811b0ea6 0xe9e0c284cc854f 0xa9a1dec0910e81))))) (q (q (q (q (w 0xa9e24c82e10816 0x8a2207c42f0d75 0x374052840f09d6 0x126417084070e62) (w 0x103c011863e881f 0x334263440f8e62 0x1d6c06685a88883 0x103c04480950882)) (q (w 0x12641708349054e 0xd5c3c882fe819b 0x33606684830b3a 0x12641708301013d) (w 0xa4c1588012854f 0xd7406e839085ff 0xec1d982ff060a 0x101c16f82a7007a))) (q (q (w 0x126439883fd05ae 0x87c0448349019a 0xa9e16f868e843f 0x15342e985850ac9) (w 0x130a066c0cd043e 0x14bc1de82a90d36 0x1406685b9068a 0x87c30a8560843f)) (q (w 0x37400280cd0b72 0x87e00280cd0b5a 0x10741a082df05e9 0xc1416b82f88553) (w 0xa2416f840c868b 0x84a078c0f101e6 0xeca1abc13b027a 0x4861ec812104ba)))) (q (q (q (w 0x8b212ec2b10751 0x10f423b42898512 0x294170873a87b3 0x180a207c75b05f2) (w 0x1b4413640c7818e 0xb5e30f805505ae 0xe24195872908c1 0xd9c2968239083a)) (q (w 0x9b41288678887b 0x15416b82a9097a 0xaec11c84010eb6 0xe241c5852d0656) (w 0x14d410e83a706d2 0x41216bc0d703be 0x1d7c064410582b2 0x10fc29b84610732))) (q (q (w 0x14d420e853f0a5a 0x34408240c985ae 0x3242968537087a 0x326299853505ae) (w 0x41620780890689 0x4120acc49f0671 0x1ebc136410581b6 0xe7422b879085af)) (q (w 0x14b429b82390732 0xb1433c4339883a 0xce406442cb8596 0x2a219cc535070a) (w 0x13821a2c2f70aea 0x41628c85a3020a 0x22403682b709ad 0x4140ac82db060a)))))) (q (q (q (q (q (w 0xaf4160832b0182 0x112c1c4828d0716 0x35c19c841d000a 0x8e402c8272820b) (w 0x5ae044816a82b3 0x1972082c3690209 0x12bc24e42b7880e 0x8e41e5826e85b7)) (q (w 0xc160f880590802 0xe7219cc2e105f1 0xc121d3c2970526 0x187a182c1cb01da) (w 0xab41328013056e 0x1640ac82a904de 0x17542d08239083a 0x996107811e82b3))) (q (q (w 0xaa6139803704d5 0x17a425582510c4d 0x1cc42ae82df046a 0x172c29685130932) (w 0xc243984251820a 0xd2423f80e5054e 0x9441808158854f 0x94608285c882b3)) (q (w 0xade20383fd0d59 0x1574077861301e1 0x100c20382b7046a 0x107424c873107fa) (w 0x9442cf81590a6a 0x1ce039808681df 0x21e232839b0369 0x332078c1050b39)))) (q (q (q (w 0x3bc0ac8105054e 0x8a409081ee819b 0x90c18480870c16 0x100c20582e105be) (w 0x1074311873107fa 0x56406683490732 0x4ba043c0f101de 0x115c06440cd82de)) (q (w 0x8e41ce80690f22 0x5641828399083a 0x4aa034c08701de 0x3fc3d2818702e6) (w 0x14c06d800d00b6 0x326191835a810f 0xc3a077c0990c31 0x39c2eb40f186f6))) (q (q (w 0x17042ef85390b46 0xb7418740e78ad6 0x4862278552820b 0x113a0acc3f5061d) (w 0xfec2e1416f8786 0xcf43be418787de 0x152a0f7c375036b 0x130a128c549000a)) (q (w 0xc3a153c069000a 0x134a15bc379049a 0xeca182c70f000a 0xe6e216830f080e) (w 0x56217ec42905f9 0x10a4078415987de 0x104c20a854881e3 0x114c1f184548767))))) (q (q (q (q (w 0xf5412c85828797 0x186c0f2830287c7 0x10a41bd814083cb 0x133c02a85468283) (w 0xc241a382f487f7 0x8ac116830e87fb 0x103e10287aa8807 0x10f629682370a69)) (q (w 0x11062b180050ac1 0xe82229c1e90975 0x6a407a83e902de 0x9e20b7c1e9034a) (w 0x46c098843b009a 0x1a42d641a5877a 0x10443b24457800a 0xe041bf84f488cb))) (q (q (w 0x152c034825088d7 0x121e0f4821684a3 0xbf2244c20509ed 0x6fc27542fd86f6) (w 0x9d439e8314837f 0x124616e84310132 0x6224ac17d0c99 0xd3c031449d81a6)) (q (w 0x127e156826280c7 0x3b607980ed0d31 0x3ce1a883c10981 0x22404c860109ed) (w 0x10b427d43c186ba 0x3cc1e083150957 0x8b411580d30032 0xdec20140f3837e)))) (q (q (q (w 0x3cc26384290783 0x12ac18740f3837e 0x6fc201c22d0456 0xdec2f984c6895f) (w 0x3cc26284af06ba 0x3cc06b86c481e7 0x6fc13d8281050e 0x13dc10384c681e7)) (q (w 0x131a257c4310852 0x1b1225dc0f30416 0x12bc25d80d70782 0x9ec140828701e6) (w 0x6fc1e040f3837e 0x38c13643c18852 0x8a43db8057061e 0x64214822d0456))) (q (q (w 0x1b1407984bd0272 0xa1c13d82810782 0x8ac0754019837e 0x13ea02bc1bf045a) (w 0x6fc115822f075e 0x10a402b848881c7 0x180426340198032 0x22404c84f70032)) (q (w 0x6fc116822b062a 0x6fc20184ab06ba 0xea40ba83dc8033 0x170c1e74057875e) (w 0x3ac21183ce81d7 0x3ce21084be81d7 0x3cc116822905f5 0x19ec27b40f3837e))))))) (q (q (q (q (q (q (w 0x61c0718167021e 0x12f41158229079e 0x6407983050e1e 0x6fc140827b050e) (w 0x8bc15380ea81c7 0xa1c00c870f0452 0x141c0df827b0502 0xde43bc40e381c6)) (q (w 0x3ce1ba877881d7 0x170a0b3c47f0369 0x19120bac26b0e46 0x25426a4187812a) (w 0x13426a41b58122 0xcd42f7422f8086 0xa417b426d800a 0xa060c6846484f7))) (q (q (w 0xc5418e82b30611 0x179421682a789f2 0xbec17c802908c6 0x16e421082dd0a46) (w 0x10b416e82a68567 0xea630e8124854f 0xf061aa8343001d 0xf3e21682590d45)) (q (w 0x9ec1a3833b001d 0xace15985dc87bb 0x5360a7814d0439 0x15f20a7c51d0ba5) (w 0x1d405e44038732 0x31419180b688c7 0xcac1a5814e816f 0x16a43c885dc829f)))) (q (q (q (w 0x53e2dc82b3029e 0x2fe05f81d50189 0x1e3c02980d309cd 0x41a0a7c14f0a7e) (w 0xd0c17c41d586ea 0xc8e21283388567 0x2b417c80230c95 0x3741a583950e86)) (q (w 0xcd4145838c8673 0xd0e04983148517 0x9362ec824d001d 0x185c283866102b9) (w 0x13fc319842d0f42 0x14942a8841b0732 0xa5427a44898a9e 0x13d2157c31d055e))) (q (q (w 0x19a18ec2cd058e 0x24c283417b82f6 0x1f434a44ab812e 0x10841fe84f480fb) (w 0xa9c03b840c87fb 0xb7417c82fb0642 0xa9e1cc842d0842 0xa9a17dc75b0955)) (q (w 0x11ac304400b8016 0x1a5c37a8262854f 0x5ee15c817a8643 0xcac15d80d70719) (w 0x1cd2235c3510a9a 0x162c29244af8862 0x9e40c482d48977 0x149408d83bd021a))))) (q (q (q (q (w 0x153c27784bb04ae 0x6262a8829505a2 0xc0c2fb801f0a19 0x1e64257854a84f3) (w 0xcac15d81890ab2 0x155a0c4c54d055e 0x6242a0854d0bfa 0xa541ad8283063e)) (q (w 0x94c2a8418988d6 0xd6c14182d10d2e 0x6242ac846b052a 0x6243ba854a8313) (w 0x13d20c4c32b0a9a 0xa542a382c3067e 0x19cc27a41898312 0xe642e142af8586))) (q (q (w 0xa542a782390842 0x15440c4854708d6 0xa5610686208313 0xac415683ff08cd) (w 0xc0e103846c85a3 0x186205cc1850171 0xdb4395431f8956 0xffe244825086b7)) (q (w 0x1cea110c01f0441 0x26c0e6446b809e 0x1b22244c431033a 0xc94126405180a2) (w 0xbec1a1869300fe 0xfbc17b823509de 0x1fe16e82f907ee 0xb74004831f0aa1)))) (q (q (q (w 0xfbc16942358a8e 0xe52169c2dd0626 0xb4c17dc4ab0046 0x12643bb855685a7) (w 0xb4e16e82d306ba 0xb4c2ac82fb0da9 0x13c2a342d385ba 0xd5415342fb8956)) (q (w 0xa9e16e85fd0ab2 0xa9c18fc7850aad 0x14aa153c54105f6 0x141c03f82a7033a) (w 0x8d402c804f0c32 0x153203fc2dd0a8e 0x1fe17d807f05a6 0x36c03881890189))) (q (q (w 0x86c0ef817d00b6 0x153a038c0d70f56 0x1c42a6834b0d1a 0x2c2038c541040a) (w 0x19406780cb0636 0x7ac2528497000e 0x133c069817f0432 0x6f40c8819300e2)) (q (w 0x6c2a98543040a 0x22425580990a82 0x2a2003c31f00fe 0xc4a003c00700fe) (w 0x52c10d4065885a 0x1fe222872680e3 0x146a033c17700cd 0xe643d040b189d2)))))) (q (q (q (q (q (w 0x9c14f82448197 0x25404884c2819f 0x74c0a9816c82ef 0x10bc12b812282a7) (w 0x5fe173844882db 0x48e217825f0245 0x1b2a0c8c2e30cd5 0x6760ca8193812a)) (q (w 0x6760ce831901c5 0x10bc04880b10d99 0x1b32058c19d0846 0x6760ca86830b12) (w 0xe720f5c0d309b9 0x3f421d42358612 0x108411a4245815e 0x85c1ef846c846b))) (q (q (w 0x85e0f48435089e 0xa7e19d83470cf1 0x4cc0ecc19b03b1 0x69402c8225038e) (w 0xa3c0d542258236 0x87410c845502c6 0x442147c6ff086e 0x1d42088c24b05b6)) (q (w 0x1a7c2a5424b8842 0x6d2128c2510aae 0xddc0b341b58132 0xa9e20d865c82cf) (w 0xb42079c2e301e5 0x6fc13242d18702 0xabe16482ae84cb 0x1c2a018c0310221)))) (q (q (q (w 0x182c0ce41118832 0xa3e379828e833b 0x15ca169c23704e5 0x47c0b6822b00ee) (w 0xe642c583070236 0x18bc0b74077837e 0x124c0018000823f 0xcdc19884b30446)) (q (w 0xaac0ba823105de 0x142bd85f70492 0x6060841305b2 0x2001c2910465) (w 0x1429e8539011a 0x2c429383990846 0x629b85350a4a 0x18c124835d0cc9))) (q (q (w 0x8c42e1817501ba 0x1494211800105e6 0x14d429b8399000a 0x18e209811e8003) (w 0x199c08883c30f35 0x2c60f4823105da 0x9405f81550189 0xa8c0ad80be804b)) (q (w 0x2942cb83a8817f 0x38a088c26904ce 0x1d7c1be8377002e 0x4441cb83910902) (w 0xe7c21e823d07de 0xcac01280bf0742 0x37403180b105de 0x14f41cc80010346))))) (q (q (q (q (w 0x6fc16c85350a6e 0x3740fd8413000a 0xbc437982208003 0xed4090402585de) (w 0x4460df820e80c7 0x162c0ee803d0489 0x924307411f8732 0x167c2d0811f0abe)) (q (w 0x418081bf0a5a 0x55600780e28243 0x151c21181010f19 0x167c296818b031a) (w 0xebc08781170a42 0x109c08f855f0242 0x14b42cf85a10732 0x45e0008301037e))) (q (q (w 0xc040ee86b30abd 0x16842cf83990a5a 0x79208fc0050b4e 0x16a408f811d06e6) (w 0x1429685a10b4e 0x6000811705b2 0x45e21683990c2d 0x1de208fc37b0725)) (q (w 0x189a090c42906f6 0x1a42d8415b859a 0x1e142d8416d800a 0x127a0b7c16d0b7e) (w 0x1d720bac3110f12 0x1174143855103ee 0x15a40ba8089012e 0xe44167820b095e)))) (q (q (q (w 0xdd42ca83270166 0xd4408f85e50a26 0x2ce06f80050b7e 0x175208fc2c702b5) (w 0xde431385a100be 0xd44059811f0722 0x5bc00285bf01be 0x2ce0b685be80bf)) (q (w 0x163a06fc0dd01d1 0x179406f81df01a6 0x2cc02f84df06f6 0x189a06fc3510efa) (w 0xd440f780df01ca 0x2e426f40df8166 0x37c23f85e500be 0xb0406a84a880bf))) (q (q (w 0x14f4034852e81ab 0xb7c19d84ec81bf 0x2640ed856e81cb 0x139406880010b8a) (w 0x1da074c0ad01c2 0xcb42b7811b00a2 0x176c2f185a70a7a 0x1462f780010ba2)) (q (w 0x10ec2c68151015d 0x6e428f84c50942 0x10e4018857a80ef 0x178a018c08b0a0a) (w 0x178a045c51f034a 0x22c07d8077077a 0x1dc08685e280ef 0x138c2e840778a3e)))))))) (q (q (q (q (q (q (q (w 0x14403b856f0002 0x13c29d40518a7a 0x1de04884a0809f 0x22e36e840b0d5d) (w 0x131203bc0770add 0xce2057c0970126 0x47e2e884250a3e 0x22c0ef840f00ed)) (q (w 0x109405380ad0d16 0x54027415b823e 0x562d380a900da 0x6c412a80bb04f5) (w 0x10942b78077032a 0x1d5a027c15b002a 0x864361809703be 0x47c21284b70b8a))) (q (q (w 0x56c00a80d1040a 0x2bc0364015809e 0x16dc02885c5039e 0x169c20781df002a) (w 0x264074856f0ba2 0x16dc02885c500da 0x562d38059002a 0x1922027c3f10e39)) (q (w 0xb9436a406d832a 0x5429e40778126 0x2be160874e802b 0x13d205dc3fb0159) (w 0x1a92074c0f304b6 0x6f208fc4f504c6 0x3cc08f415b87d6 0x47e18e82cd058e)))) (q (q (q (w 0x6aa0b6c2970741 0x3ec25a416f86d6 0x97c25c850681f7 0x46c1de80990216) (w 0x42e2ac82510a4a 0x5d627782250a8d 0x151c08680fb0d71 0x46c08584ef02ea)) (q (w 0x5bc32340fb8a4a 0x35c37381e30516 0x436147838c8217 0x2ea07dc0fb0aa1) (w 0x21205dc0d101b2 0x1532042c54d01f6 0x1bfc08540bb8176 0x151c1ff8557066a))) (q (q (w 0x1dac2a485430aa6 0x1c1d980fb0a82 0x2ec2a680850a96 0xbe4210854e800f) (w 0x42a4818905be 0x151a042c0070a96 0xa4c04284f50586 0x152c000854905ee)) (q (w 0x1d9a042c189000e 0x152c00085490696 0x126a042c085000e 0x3ec2a0808506ba) (w 0x1e2c2a040858a96 0x21405dc4cf01f6 0x1c1578546810b 0xb3c08f40d9810a))))) (q (q (q (q (w 0x15640428429000e 0x42c3c584ce8217 0x36607d854101b2 0x141a03fc28300fd) (w 0xe441a780e90e6e 0x1c1bd807701c2 0x3642ac80850852 0xffc2a340bb8176)) (q (w 0x2240e040d98aae 0x15041cd8311021e 0x1d641e980bb01f6 0x36405d80fb0a82) (w 0xa5405d4085810a 0x3ec2a0808501b2 0xb8428340858aa2 0x15240f880e507fa))) (q (q (w 0x93c12b854b0002 0x14942a3854f04a6 0x1e2a88085000e 0xa341c5814b0509) (w 0xd6c0b283610402 0x82c06b821b0b1e 0x3cc0758012810b 0x109c22284768177)) (q (w 0x1754112853481b3 0x1094050808a81d3 0x2860ca82548117 0x3ae2e280510b6d) (w 0x18a203fc37f00fd 0x1d5c34e40f3868e 0x6fc07440fb884a 0x27404d80e281d3)))) (q (q (q (w 0x47e04880e28217 0x52e2e380010b71 0x596387800109a5 0xd601a8033038d) (w 0x26c35381d50499 0x2dc05e409b8862 0x5be22b85ba816f 0x7420bac17f002d)) (q (w 0xfa4227417f8616 0x62e10886b48313 0x706002848f00a1 0xcca05ec0c90179) (w 0xbfc13840c986be 0xeaa0e7c26f075a 0x3360ae8145019a 0x19a4044810f09e1))) (q (q (w 0x25c07141d18cde 0x5c00c830483b7 0xd341a4800f0026 0x76e0ed84f88033) (w 0x13e207dc0fb000d 0xaca0edc1db0126 0x1aec36941e585be 0x7ee256872483df)) (q (w 0x80612b86bb04dd 0x73a007c00f0511 0x552019c0330076 0x1e9c19f81558026) (w 0x5c0aa41cf869e 0x3e009800e82ab 0x552009c1e10915 0x5d2108c34106a6)))))) (q (q (q (q (q (w 0xb240aa4175833e 0x8860f48780833f 0x18d2111c2d90f51 0xad432a42258682) (w 0x8ae214838108ce 0x920bdc17b00d5 0x7e2012c2d90286 0xc400f802507d2)) (q (w 0x104419a82230382 0xb0c0728678804b 0xc629685350592 0xd1c25e83230211) (w 0xe742e18021079a 0x8e40e5839904e6 0x14d429b80310842 0x50e3c285308213))) (q (q (w 0x14b2042c36d0109 0x126439f41098212 0x6f4044831306ba 0x188c1068007031a) (w 0xb7421683cf053e 0xbe40378158837b 0x1be1a5837905ba 0xd741bd85f50a7d)) (q (w 0x98c14f82f902b2 0xb7424c853d00de 0xa0c1bf832080df 0x6660cc80068397) (w 0x16ca0fcc32f0711 0x1b7a119c5e700d2 0x53410e844f0292 0x161a0a6c1e7082a)))) (q (q (q (w 0x7cc0034245812e 0x3e607c800683e7 0x1a0d9c1b3000d 0x6c400341b7836e) (w 0x6b60d680068363 0x1a127c41f000d 0x108c0034251884a 0x3fe07f800684b7)) (q (w 0x1a0cac195000d 0x4040034197832e 0x7de0fb80068203 0x1ea0f6c1ed000d) (w 0x1b0c003407b8346 0x98e341800684bf 0x1a133c5cf000d 0x1be400342698762))) (q (q (w 0x9ee3b6800684e3 0x1a141c793000d 0x9f4003425584aa 0xa16264800684fb) (w 0x1a143c383000d 0xc64003417182e2 0xa2e2b680068513 0x1a147c70d000d)) (q (w 0x1e9400342918cee 0xa563d180068527 0x1a0d7c1af000d 0x68c10f42a387ca) (w 0x21e0438006843f 0x18a0c3c187000d 0x67400340638346 0x2fe0d180be833b))))) (q (q (q (q (w 0x1a036c06d000d 0x13c0034015802a 0x2860508006809f 0x67a003c08b000d) (w 0x101c3af408b8586 0x67e129842d061e 0x68e1cc84270751 0x8a2155c2dd0dd5)) (q (w 0x2ec17b823b037e 0x3cc16e82f907de 0x41c03a83288177 0xadc05d801706ea) (w 0x3cc17c83ef07e2 0x181c2ea401785ba 0xcec16e8155079e 0x93200bc017068e))) (q (q (w 0xe7a05dc33d069a 0x142079c39904b6 0xa40d64005800a 0x94416e825f048e) (w 0x7a405884168053 0x6c2028c3350ce2 0x9ec29840b183ee 0x654318410783be)) (q (w 0x171c0fe82050ac6 0x41c22d858f0432 0x27a114c287045e 0x12542b1409f84fa) (w 0x27c01d80950256 0x404143822f0452 0x9ca01dc531020e 0x6fc200846b0472)))) (q (q (q (w 0x139406a85d0813f 0xab400741078b8a 0x10841ce826f052e 0x11ac16f84070472) (w 0x3e04f8401037e 0x3941a385e905ad 0x38c02284ed0472 0x108400786110802)) (q (w 0x3e0078760808b 0x37a04fc4110899 0x1c1c03740df800a 0xa7c10a406f802e) (w 0x13ac03783cf03b6 0x6f429b406f85ba 0x1be037837b0a7e 0x37403787330a4d))) (q (q (w 0xc411c82a880df 0x1a4084852d0a6a 0x14fa018c06f0a62 0x14a429c8589010a) (w 0xc4299825104c6 0x1be293819509d6 0x1bc35582890a69 0xc429984b70a4e)) (q (w 0x58c15e81aa80df 0x86414681f903c6 0x35c3a3814d0cda 0x14a429c836903d2) (w 0x1bc018853301be 0x19e431d852c80df 0x149c257838106fe 0x14cc06b8219040a))))))) (q (q (q (q (q (q (w 0x1bc29882dd0062 0x14d206fc53f03d2 0xb7419582f90842 0x1142072c06f0a62) (w 0x10d420880e503d2 0x2640ce40df81be 0x14fa072c2510862 0xa2084c4290bfa)) (q (w 0x9c406b82050e06 0x25c04984bd0486 0x97c16e80310a66 0x1b6a014c06f0a62) (w 0x39429380290212 0xc429981e50cf2 0x1bc29882dd0ee2 0x50a014c0df04a2))) (q (q (w 0xa6014853d00de 0x1172018c08b071d 0x7a43ca406f83fa 0x3960a481f481bf) (w 0x14411182790e2d 0x1416c80010a66 0xa429784130a62 0x49411b809a8213)) (q (w 0x7ec0f7826b097a 0xe6427586730116 0x49204dc253085a 0x4621680110d4e) (w 0xac4010816d05a9 0x8f4392826f0596 0x80417f81ee824b 0xe640088125097a)))) (q (q (q (w 0x26c12982e9085a 0x14dc29681090023 0x103420d84fc824b 0xa940d181c308f6) (w 0x21429f837f088a 0x26c299812505c6 0x424216811704a6 0x14e429b83990a5a)) (q (w 0xb8c187409b8a52 0x44129842d06ba 0x862008c52d0136 0x4429b407180e2) (w 0x26c00083be8023 0xa429780110a62 0x198c016845c8023 0x33c14d80bc8053))) (q (q (w 0x460088534805b 0x23c2fb83650049 0xc2012c0050382 0xc61bd847f02ce) (w 0x64200cc33d0031 0xd6204dc59500f6 0xa424540bd8562 0x117c1508460819f)) (q (w 0x49614880108213 0xe941cf824107a1 0x85a0a1c1030732 0x36c0d04149840e) (w 0x1eb20b1c0d1071a 0x11bc2dc85c705b2 0x5b6216842701d6 0xaa0c8c7210ac1))))) (q (q (q (q (w 0xe8c20d83a1009a 0x1662015c1030732 0x6860f883350d9e 0xac0d0823d0b4d) (w 0xe9401181ae8057 0x4c20d0c1030836 0xe94011800d0e96 0x68e01581030836)) (q (w 0x2d403e83e302a9 0x19641c284830186 0x110c230802703e2 0xe6400687a1019a) (w 0x106c08183a50046 0x1f601581a30656 0x9940ee819b02fd 0xe642c0811b091a))) (q (q (w 0x109c2418460816b 0x106c0d1807d07f2 0xae1c2832b0056 0x574097817d0ef5) (w 0x7c41cc87a10882 0x1ed4011842f085a 0x7c40b6407d8206 0xf0c3da82310056)) (q (w 0x40c1cc83ef073e 0x5ac054407d80fa 0x11040c680c38262 0x1f409e81430342) (w 0x10b421787b50046 0x1f608181f107de 0x4be1d58261075d 0x40c1d280230185)))) (q (q (q (w 0x2d42af818d0836 0xe9401180cd0886 0xe6420d87a109fe 0x1f40818009001a) (w 0x40c00681a48047 0x7c40288560801b 0x36011800d0ade 0x9c0b1802d0189)) (q (w 0x103c367879d03be 0xe1408181f1009a 0x3600680230056 0x16dc1e581df0359) (w 0xf0c0f881a10056 0x8e006810301e6 0x9e3d683e7013d 0x8c40d0802b002a))) (q (q (w 0xa3c08180f30786 0x158a006c023001a 0x8e2b285610002 0x84a015c25301e1) (w 0x5f4329402d87ae 0x27e09a801080fb 0x2d61f984090361 0x6c2061c1010021)) (q (w 0x6ca062c3f50816 0x2640b840cd8332 0x3ce396847c81e3 0x2a401b80c50629) (w 0x88c0024037812e 0x159405784d0818b 0x2b401080e2815f 0x10c00840218e86)))))) (q (q (q (q (q (w 0x4060ca81928087 0x4d62b3800f0abd 0x38a098c1310021 0x45c2ce414387da) (w 0x9320aec5c90b96 0x58e16e8783044a 0xa400ec01d00e5 0x44c0f6407388ba)) (q (w 0x55e0ca81570392 0x7cc02e8463016d 0x3e4149405d827a 0x21c07140b78276) (w 0x6fc05b82670122 0x7140ab4087830e 0x1340d680a30f3e 0x10ac068819501fe))) (q (q (w 0x127404880a6816f 0x21c0c380d1016e 0xe540bb4087837e 0x1c26c40b78aea) (w 0x4f605680b70e6e 0x426d873709a9 0x24404a8099027a 0x4f606880d3037e)) (q (w 0x1aa40e481730e91 0x16c02e8047041e 0x24409e84dd0a06 0x6fc2158195012a) (w 0x34406b808701a6 0xa2c358812680bb 0x344043805d02e2 0x84149405d8856)))) (q (q (q (w 0x3440ca81bf0316 0x7aa02ec09100ba 0x174053408781ae 0x426c405d81a2) (w 0x2da069c0d309b6 0x34a05bc1b50002 0x26405b8047000e 0x34405681bf0e72)) (q (w 0x82c2f98014800f 0x174c2dd816f06e6 0x1c04c805d01ae 0x28c02a859c808f) (w 0x1c02380d7010e 0x5d427b400781a2 0x1b04153875f0962 0x109c20d83990196))) (q (q (w 0x13cc2b485670a4e 0x159c293855f001a 0x1a4220400d8ad2 0xe040aa40478ac6) (w 0x1bc40d5405586fe 0x17606b81e70ede 0x11c0a0800d0ac9 0x361b8820503fa)) (q (w 0x8ca01cc03900cd 0xee40314067800a 0x1fe214807e80c7 0x72a043c419031d) (w 0xe040cf40a38852 0x2c612780b0816f 0x76a065c0e90b3d 0x109c09740d3837e))))) (q (q (q (q (w 0x3e607c801081d3 0x42029c0530021 0x134008405980b2 0x1260248010809b) (w 0x4207fc0ff0021 0x45400841138226 0x47608e8010822b 0x4208dc11b0021)) (q (w 0x40c00840fd81fa 0x46608c80108207 0x42093c12d0021 0x4cc008412b8256) (w 0x4b619783628023 0x53a097c05904dd 0x62423241338856 0x13424480e2827b))) (q (q (w 0x5ae02c801082af 0x199a0b6c0590261 0x8f43ce4171866a 0xaa42cd41738206) (w 0xb8434683a7045a 0x3b411f82f5080e 0x8fc21087010842 0xdbc25240ed868e)) (q (w 0x5de19d815482eb 0x2aa0bfc20b042d 0x9741c8418780a6 0x62e00785c88313) (w 0x2a208fc095023d 0x2820c7c09900b2 0x40c342419381fe 0x46c32041038732)))) (q (q (q (w 0x6b2077c09901de 0x46c0ab419f81fe 0x66406181b282af 0x4c20ccc25104d2) (w 0x42094c09f0252 0x6860e381cd03b2 0x66c0e381130289 0x17420cdc589041e)) (q (w 0x68e180816f0d3e 0x172c21380b5075d 0x1a240ad810f0492 0x68c2e98203011a) (w 0x6c412d85c8811b 0x2342b2415b832a 0x57c28581ed02b6 0x7a40c08578811b))) (q (q (w 0xc040b785d1011a 0x19b40ba80c6811b 0xf140438465090e 0x100a043c13d078e) (w 0xf8404340c78236 0x2342e6857f027a 0x21e180816f0ba2 0x1374029817d013d)) (q (w 0x23604380f5030a 0x10cc1f3808907b1 0x10ac0a385ff0336 0x140c00d80f6813f) (w 0x6e2e680950122 0x46c23b83db08e9 0x18c40e3813b080a 0x10ac04f801b0336)))))))))) (q (q (q (q (q (w 0x121c0fe85450aca 0x10442858087011a 0x12142e881a30ba6 0x159200dc30102de) (w 0x30c13e81b30d0e 0x6e2e4801b04b6 0x49a043c1a10261 0x422046c1c902a6)) (q (w 0x256109835703a6 0x10423586fb01c5 0x1240bd404185ca 0x10404a40098012) (w 0xb440bc843f026e 0xbf400c82b90456 0xc405d837b02b2 0x1a0200cc141037e))) (q (q (w 0x5541eb814501fa 0x36423c83f1088e 0xc61cc81bf08ee 0x10617c877102ed) (w 0x10c024c04d01c5 0x2560538091015a 0x6ca048c0910339 0x274036409f81fe)) (q (w 0x6c2dd409d8232 0x3660c182768177 0x179a027c04f08e5 0x12dc2b040f780c6) (w 0x1c1c02480ac81fb 0x4261bd807701ba 0x2bc09c800d0321 0x2be2b280db09a2)))) (q (q (q (w 0x1bda09bc00d0271 0x241c5803906ba 0x16c15d82c500d6 0x25c04980e30096) (w 0x2606b8059014e 0x240be800d0435 0x10fc06b813709a2 0x15bc02885668013)) (q (w 0x16842b280af0012 0x240c785a08013 0x1643b180a88013 0x1bba004c0090b42) (w 0x36410e400d857a 0x4fc10481ff00ba 0x304370800d0946 0x11fc00c400d8dce))) (q (q (w 0x17840b980e28033 0x1dc02c80190baa 0x1362004c5a10012 0x158405580db0f16) (w 0x1640c785610ec6 0x32004c0090b42 0x662e0800d81ae 0x172c05980510bc5)) (q (w 0x2b201cc0090baa 0x16e06e804b80b2 0xe601c805d8b42 0x35426c80db0095) (w 0x242d585a10b5a 0x7b2004c05d0072 0x30c092808d0226 0x4540944039832a))))) (q (q (q (w 0x6fc02c82930262 0xe2025c5d50186 0x17540df804b0856 0x4aa004c0090b42) (w 0x159201cc1c502a6 0x4a025c56b001a 0x103c0b0802900e2 0x1a4406b82050ef6)) (q (w 0x1762d1800c8027 0x117426e8089030d 0x1742c982050f16 0x1400c404b8096) (w 0x55c043401980a2 0xe64091811b0132 0xc04073800c80bb 0x2408d815d0372))) (q (w 0xf4043400d8096 0xe6420180e90d76 0x167c01ec11b084e 0x36004804b001a) (w 0x34000859b0212 0x1b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15100207189),(1,490930293742551044),(2,8322211925),(3,12281348129),(4,17114644692),(5,69823915677937124003561619),(6,1148534466634489909),(7,15369674953),(8,11812520072),(9,58280626282549),(10,16912449588),(11,123709488275657),(12,1031441968922271797),(13,15033172055),(14,378322711207911430),(16,11074273426),(17,963886880704430134),(18,240187571662421413568224591876),(19,563009333223923780),(20,34088551882759),(21,9408879932815282159817),(22,9408915964909225197750),(23,8522967772538641825847),(24,633902378211953675046242336958),(25,8523377657286786998407),(26,104465886683271),(27,1108003718450700340),(28,57733181580107307937882248),(29,125908443381812),(30,9408879935014238224567),(31,1108016365720846471),(32,1099002018432434382),(33,1122439),(34,125909182619849),(35,139102583701558),(36,9799016582),(38,1122437),(39,77380661402830224168878132),(40,1031393040654835765),(41,1187977),(42,140202699579596),(43,9372054001961546662086),(44,1646729),(45,1843401),(46,1108012517295841463),(47,16980426977),(48,1491011),(49,8389484597),(50,1040453574143393942),(51,8322375767),(52,16980287575),(54,968374536339898420),(55,105007051874326),(57,3099332257800228478997),(61,100067571884085),(62,11879309344),(63,1153061707776221399),(66,69826102698050),(67,1107986124788383880),(69,123709689569481),(71,26296571794562482562048004),(72,1108019661033857076),(74,1499296),(77,5132058769976014962597928430387253),(78,118209782014004),(79,134152365056052),(80,117110270623796),(81,1148544363515273416),(88,16980000820),(89,16980426966),(90,15235252276),(91,1148544913002586313),(92,1040401),(93,15034138720),(94,1108012517094465743),(95,1135037412990517301),(96,67),(97,15369281588),(98,522470888928092228),(99,127008962560183),(100,53332421566486),(101,15302320278),(102,134151425646644),(103,262462028818774684700781150247),(105,127008492937348),(106,6510272529),(111,68723033899025),(113,9798992004),(114,4279914871318385139757),(115,7181353014),(117,138552828133500),(118,1031448024021835862),(119,127008023060663),(120,1108003718115483700),(121,5172633493308243056726681073467526),(123,16912310325),(124,11611185204),(125,968391030490578996),(126,954863183070945364),(127,11074052148),(128,127005875036212),(129,127008962683013),(130,1108007568553976006),(131,1135030265762152572),(132,17114603735),(133,118209782145156),(134,2535588431865418743148354898198560),(136,140200551833772),(138,11745419399),(139,1040457422434017446),(140,12282290311),(141,15503646887),(142,15503515783),(143,12282159236),(144,1148541614467727495),(146,125906699345972),(147,11812520100),(148,1035927980860309638),(150,68725987041312),(151,13490503876),(152,11141415048),(153,1112489724348448852),(154,14295679030),(161,1040449724912550020),(162,102266259734690),(164,69827377422389),(165,1144038014773264510),(166,68723033874464),(167,139649050722388),(169,105016045478050),(170,14631420108),(177,9335020892328396644514),(178,8302016735550037934284),(179,140204712927451),(181,13490323622),(182,13490241700),(184,563009333559468085),(185,1135033013668741253),(191,8523849781),(196,4990044759109071612957822329340064),(197,123159598145632),(201,117110270369844),(202,12282388532),(203,12550823988),(204,117111411335220),(206,1108019661033881652),(207,12617556020),(209,123153825923159),(214,12617809972),(217,134152365310004),(218,100615448461398),(219,1107989974219931700),(221,572008833883758630),(223,163),(224,53332153114644),(231,15101305038),(232,69823657405496341939281973),(234,1108009218089869462),(241,8389091360),(246,103915527094324),(251,16980090932),(253,1013429776416292997),(264,139103053717710),(271,9372085527150213128245),(272,68723168157716),(275,13490110597),(278,950348591616016516),(282,8707894651365021622478),(290,1040449725718405255),(293,75566940564456010818404530),(296,16443416628),(298,117109935079476),(301,16443547700),(303,118211795779636),(310,9371513496330056687701),(314,122060220833975),(319,1843336),(320,68723168157732),(321,118207835955252),(322,120960709206068),(324,125906363392052),(329,95668518797364),(330,16979886132),(332,9408852908469007302810),(337,16979746868),(339,1139536614974398665),(341,1148536116775346377),(351,15053020599039849799746),(361,1031438677636096136),(385,69827176546359),(390,122608969900183),(395,1013428127551529110),(412,134155519828130),(418,8117526759769019318404),(451,77077544251979209758785698),(464,129757741613220),(467,1099004218328096973),(477,15101255863),(480,121510330744965),(487,1040455223410835663),(494,1013427027972497541),(497,1148544913740849359),(553,69827377766453),(558,34088551882774),(584,8486470664937690030214),(595,1842030525603495980),(603,6510272567),(638,77078319285472674971369662),(644,824256599484973182),(648,14429716627),(651,139652338819167),(674,5838921781),(682,8523287566048020906046),(685,139654017433777),(697,1040435979809603750),(706,69824827285557),(715,7416415365433624952964),(722,139103053611104),(761,69827377741886),(764,563003286044188704),(772,1148539965200285846),(790,7933005284632488460420),(795,112713432350856),(796,9372054001961546399910),(797,14295867593),(798,1040457420286337199),(801,9335052421375286984858),(807,69822679760934),(811,391858251249393671),(820,69822679785510),(823,69822679785494),(825,1040455223679312073),(826,13423263807),(843,140202431144134),(847,8523849815),(857,69827377684535),(867,1148541614467629206),(882,138554371571901),(884,69826371133495),(894,1040453574143418569),(898,108312969494662),(899,122060220399751),(900,1108016365720846375),(904,1310743),(905,1040449725382860936),(919,963883583378350217),(931,6510272592),(934,563003285842878496),(941,120960574890117),(943,1148544913740783817),(948,14429610120),(952,134154714497229),(953,1148544913002610895),(954,6510313559),(956,1108007568553951367),(959,572025878663061559),(961,1139528917520589001),(963,1108003720128544903),(965,450577),(971,69823015346224),(984,1071983718800367782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2710599,get4 s2710599 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2710599 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x94c097823d0285 0x552025c117023a 0x16434b80b70c6e 0x24006806b84a6) (w 0x1c400c80ba80e3 0x20404180028033 0x70406281710cae 0x104c2de800505b2)) (q (w 0x1c405d80190ace 0x54408883868007 0x46c02c816d0022 0x2400680030033) (w 0xcc1164003837e 0xac36381fb05ca 0x592015c67304a6 0x592019c167054e))) (q (q (w 0x1e403a82370532 0x2fc05280e30742 0x3d40e780dd02e6 0x63402c8413034e) (w 0x7a41c280190046 0xe643af803301d6 0x2400680030056 0xebc12b8033837e)) (q (w 0x340048399084e 0x1c408e803280e3 0x3401585bd0012 0xc00081bf0012) (w 0x5141eb803e8007 0x2d40cb80f901c6 0x2c41518295033e 0x54006c42703ee)))) (q (q (q (w 0xae0018009037e 0xe8c14e86e50359 0xe64061825b073e 0xf0c11880268067) (w 0x30c12d839f0746 0x1ac2cf40278732 0xcd40018009004e 0x24035859d0056)) (q (w 0x6fc00680ea8057 0x3601580030012 0xfe19a80270b3d 0x92038c0270acd) (w 0x70400f808f0192 0x9c20985bd018a 0x640308071066a 0x6fc0068335007e))) (q (q (w 0x2ec01580030012 0x7e084800d8056 0x3400080030075 0x34000801f0b7a) (w 0x2403585988007 0x642cc400d8006 0x3f40018009037e 0xc00685ad0b56)) (q (w 0x16c0018598801b 0xb42394003801a 0x36202819709fa 0x3ea00cc099036d) (w 0x7e1428459006e 0x10a4082877901e5 0x10743b8402585ba 0x94044806e804f))))) (q (q (q (q (w 0x10a401380550626 0x9621f800305ba 0x10a4242855f003e 0x1cc140401f8006) (w 0xbac2d386750442 0x962af80250006 0x1de415a8705009d 0x66402a8155020a)) (q (w 0x9412f82850536 0xb7421480a3003e 0x58c082401f8006 0x6fc214878300aa) (w 0xae3b4862c804b 0x121403f863b02a9 0xc00f82ab004a 0x124404c8786803f))) (q (q (w 0x9600f84290006 0x164113802b0629 0x7c01282dd0132 0x7e2148003037e) (w 0x960858195013d 0x16840018017003d 0x1dcc10882f8802f 0x8d2015c41d05ba)) (q (w 0x1ec32181550792 0xe6421f82110496 0x11740448608805b 0xc40fe800305ba) (w 0xe641f1802d090a 0xb74214855f0b3e 0xb600180170dfa 0x40c0aa800b01c5)))) (q (q (q (w 0x4841e7859f01da 0x1bf416e8301005a 0x9d40df8003002e 0x3fc12a400b8006) (w 0x121421480d3001a 0xc00580170056 0x46c012806c801b 0xf3c020402584a2)) (q (w 0x94006825105ba 0x2e00180170016 0x3612882dd0ee1 0xb7403580270b4d) (w 0x82425382be802f 0x7a40f1814d0432 0x5c0318025825a 0xd74001801f0716))) (q (q (w 0xe041bf815506f6 0x3406b80c10016 0xe041bf81550006 0x62c2ce400d8016) (w 0x34005837b0006 0x362d980848017 0xee41db830301cd 0x168402e859e802f)) (q (w 0x16a200fc55f0862 0x5c04240278016 0xf4c38481ba8057 0xe641b686e9041a) (w 0x9c2d0859f085a 0x184015401f803e 0x362bb800c805b 0x39c018c0c10109)))))) (q (q (q (q (q (w 0xee02f85ca806f 0xfe18b81d502a9 0x7b2020c1bf0289 0x6fc2cb404f837e) (w 0x17e0df829280ab 0x54a030c1bf0689 0x6fc19c4063837e 0xe60df803880d7)) (q (w 0x10b412c83790311 0xe6408d83aa80db 0x1c61ea87b080df 0x14e07080530159) (w 0x178a037c42f00dd 0x2f40aa40738166 0x106c1cc809b074e 0x158c005857080eb))) (q (q (w 0x179400585be80ef 0x16ec00585d280f3 0x170400585ea80f7 0x11e023856e80ff) (w 0x79c20a80e50f2d 0xee01d85e28103 0x20e10380cf0cd1 0x236339808b0e25)) (q (w 0x23e2ee800b0b79 0x24e2d780c70ac1 0x744087835d0aa9 0x39a04bc2070cd2) (w 0x19c2e0409b80ce 0x9e013859a80cf 0x16f204fc0030b71 0x28e2cf85d501de)))) (q (q (q (w 0x164001855b0021 0xad405d859b008a 0x46c03780c700ba 0x22c1694045885e) (w 0x10c402c81d5007e 0x172c2df85a10132 0x23201fc0a3008a 0x167c2e485bd00b2)) (q (w 0x374388866e808b 0x158c00780030296 0x11401f80bb0b36 0x15c18680a68117) (w 0x1d42d2839100da 0xe6406e81490b4e 0x157c00585a9085a 0x114045804b0b3a))) (q (q (w 0x52401d4045807e 0x11401f856900f2 0x52410f80ea8077 0xfe234803b0602) (w 0x5fc02980b909c9 0x16bc01d801b00d2 0x11601d801b0002 0x1c40b683dd00a9)) (q (w 0x46c2cf80cb00b2 0x12e000809f0bba 0x11402585450acd 0x42022c03b0036) (w 0x18e415a872f0c7a 0x10bc08d806f018e 0x37a01ec03d0732 0xf409a404b830a))))) (q (q (q (q (w 0xec1808045001e 0x5aa02bc03b0a8a 0x1bc15a803d0ab6 0xc01180930236) (w 0x15c00185b9007e 0x6c0008301008a 0x12c26f40018076 0x6c180807300a6)) (q (w 0x23a000c03b0002 0x34403e402388a6 0x158c08d80ad0022 0x8ec0a1401180b2) (w 0xfe1298245025e 0x1c40da82110eb5 0x10bc08d85c7010e 0xfc2b185c50022))) (q (q (w 0x9a008c0590046 0xf2008c011006e 0xdc03b842f00ba 0x460008011001e) (w 0x169c06b80c10049 0x1a400080f70e8e 0x3c2b340238022 0x1c41e040258046)) (q (w 0x5b402a814f0eb6 0x9408d842f010e 0x214011805905d6 0x304008806901ee) (w 0x8e2a280118002 0x1fc009c0130001 0x6a2011c0110046 0x7620a81a7003a)))) (q (q (q (w 0xd7428b82dd00c9 0x784041816908e2 0x193c0148017003a 0x422e80890102) (w 0x81c234818d05d6 0x81c01780230022 0x4600880010046 0xc2dc80510bb9)) (q (w 0x19c00940178292 0x5e0088001002e 0x4400185eb0025 0x4c12980968027) (w 0x4e0008017003e 0x1dd200bc09b0109 0xc2dc85c704da 0x3aa00ec0110002))) (q (q (w 0x4600e801102fe 0x74008844b002d 0x4600080130182 0x39c077803100ed) (w 0x4c0088301003e 0x151403c40018002 0x42d040118002 0x2ec06e80948027)) (q (w 0x3c0088566802f 0x1d6c030400f8026 0x30420a810d0656 0xaf41c5401d83d2) (w 0x1643a6801d06ca 0x4c00b809501a2 0x36c083400f801e 0x2ea00bc069070a))))))) (q (q (q (q (q (w 0x25400b801d80b6 0x44009800f008e 0x3c0008078801f 0x11a008c69f001f) (w 0x3e00780110b0a 0x3c00880170129 0x1a400885a7003a 0x462e08030801f)) (q (w 0x3c009c0010b7d 0x3c00485e4801f 0x1ca004c69f0002 0x2600980090002) (w 0x2418080c10055 0x179400483010076 0x6004800b0002 0x52004c0110175))) (q (q (w 0x18c01a400f8002 0x4608c81270262 0x4e071804d0251 0x406182950029) (w 0x4c408a805e802b 0x96c06680130086 0x422580330186 0x40d64013802a)) (q (w 0x40108294802b 0x7600081b2802f 0x96a00fc00104a1 0x40ca40218002) (w 0x96000804e8047 0xa22014c0010505 0x4151402b8002 0xc6000819c805f)))) (q (q (q (w 0x30a019c0010141 0x408040358002 0xee00080fe806f 0x3e2003c001000d) (w 0x4078403d8002 0x10e00080cc807f 0x67a022c0010249 0x404840478002)) (q (w 0x13e000809c8097 0x62028c0010325 0x6c03d40018002 0xac02180e28033) (w 0x4400980350042 0x460098045006a 0x4e00f803b0039 0x6e01680110b91))) (q (q (w 0x540eb803d0081 0x9402380e30052 0x10c401f8001009e 0x1acc000c0090036) (w 0x14402580e28013 0x17542b38037085e 0x3a00ac011003e 0x14006800100d2)) (q (w 0x5400480058002 0x159c00385f88013 0x443bf83670b5e 0x1600080050012) (w 0x600281a30001 0x5a002c01f00d5 0x1444024400781ba 0x2606e827f0e0e))))) (q (q (q (w 0x3c01780070001 0x360088566800f 0x17cc1ae80090001 0x4400385bd040e) (w 0xeec0004009801a 0x400885bc8003 0xec01c40018012 0x434f80068013)) (q (w 0x12dc02d80188003 0x47c0998030800f 0xbac00f80130066 0x1772006c0010046) (w 0x136a007c0110002 0x16405680db0f16 0x3c0058563004e 0x4003400b8002))) (q (q (w 0x6406a84d0800f 0x164056805b01b6 0x1e00580070002 0x62005c4b70015) (w 0x3c001800b000a 0x16003855f0002 0x42f2800d0005 0x13400480468007)) (w 0x46c2848573023e 0x1400080230006 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h15 h28 h32 h44 h52 h56 h59 h60 h64 h74 h76 h78 h92 h108 h120 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u56 (R u52 Z2652 52) 56) 60)
  have u50 := (R u60 (R u56 (R u52 Z2658 52) 56) 60)
  have u36 := (R u60 (R u56 (R u52 Z2664 52) 56) 60)
  have u20 := (R u60 (R u56 (R u52 Z2665 52) 56) 60)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u143 := (R Z3460 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2710599 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u32 Z1557 32),(R u121 Z2939 121),(R u1 Z3 1)⟩,⟨Z469,(R u101 Z1894 101),(R (R (R Z3312 u96 96) u120 120) u124 124),Z469⟩,⟨Z924,Z2170,Z3995,Z924⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2425,Z4086,(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨(R u65 Z64 65),(R u37 (R u1 Z1666 1) 37),(R u121 Z2980 121),(R u65 Z64 65)⟩,⟨(R u76 Z596 76),(R u101 Z1939 101),Z3521,(R u76 Z596 76)⟩,⟨Z981,(R u101 Z2310 101),Z4015,Z981⟩,⟨Z1282,(R Z2590 u116 116),(R (R Z4107 u36 36) u51 51),Z1282⟩⟩,⟨⟨Z139,Z1757,(R u121 Z3137 121),Z139⟩,⟨(R u78 (R Z720 u74 74) 78),(R u56 Z2031 56),Z3854,(R u78 (R Z720 u74 74) 78)⟩,⟨(R u85 Z1068 85),Z2361,Z4034,(R u85 Z1068 85)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R u101 (R u85 Z2746 85) 101),Z4127,(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u78 Z291 78),Z1813,Z3207,(R u78 Z291 78)⟩,⟨(R u76 Z821 76),(R u121 Z2100 121),Z3912,(R u76 Z821 76)⟩,⟨(R u21 Z1130 21),Z2385,Z4054,(R u21 Z1130 21)⟩,⟨(R u32 Z1501 32),(R u56 (R u52 Z2872 52) 56),(R Z4149 u51 51),(R u32 Z1501 32)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u32 (R u15 Z1561 15) 32),(R u121 Z2943 121),(R u65 Z19 65)⟩,⟨Z512,(R u101 (R Z1904 u69 69) 101),Z3318,Z512⟩,⟨Z930,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3999,Z930⟩,⟨Z1220,(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z4090 u51 51),Z1220⟩⟩,⟨⟨(R u65 Z71 65),(R u101 (R u65 Z1692 65) 101),(R u121 Z3037 121),(R u65 Z71 65)⟩,⟨(R (R (R u76 (R Z615 u74 74) 76) u92 92) u108 108),(R u37 Z1961 37),Z3632,(R (R (R u76 (R Z615 u74 74) 76) u92 92) u108 108)⟩,⟨Z988,Z2325,(R Z4020 u20 20),Z988⟩,⟨(R (R Z1311 u28 28) u154 154),(R Z2641 u116 116),(R Z4113 u36 36),(R (R Z1311 u28 28) u154 154)⟩⟩,⟨⟨Z179,Z1765,(R u121 Z3150 121),Z179⟩,⟨(R u15 Z731 15),Z2048,Z3898,(R u15 Z731 15)⟩,⟨(R u21 Z1077 21),Z2367,Z4039,(R u21 Z1077 21)⟩,⟨(R Z1389 u92 92),Z2796,(R Z4133 u50 50),(R Z1389 u92 92)⟩⟩,⟨⟨Z363,Z1857,Z3211,Z363⟩,⟨(R u21 (R u1 Z847 1) 21),Z2112,(R Z3981 u20 20),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1142 21),(R u15 Z2389 15),(R Z4058 u51 51),(R u21 Z1142 21)⟩,⟨(R u32 Z1513 32),(R u57 Z2925 57),Z4159,(R u32 Z1513 32)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1597,(R u60 (R u57 Z2947 57) 60),(R u65 Z25 65)⟩,⟨(R u76 Z541 76),(R u37 Z1911 37),Z3412,(R u76 Z541 76)⟩,⟨(R (R Z959 u20 20) u51 51),(R Z2218 u108 108),(R Z4003 u51 51),(R (R Z959 u20 20) u51 51)⟩,⟨(R u57 Z1248 57),(R Z2483 u108 108),Z4099,(R u57 Z1248 57)⟩⟩,⟨⟨(R u1 Z104 1),Z1712,(R u121 Z3041 121),(R u1 Z104 1)⟩,⟨(R (R Z643 u5 5) u14 14),(R u101 Z1987 101),Z3651,(R (R Z643 u5 5) u14 14)⟩,⟨(R (R Z1039 u92 92) u116 116),Z2335,(R Z4024 u20 20),(R (R Z1039 u92 92) u116 116)⟩,⟨(R (R Z1337 u74 74) u92 92),(R Z2645 u116 116),(R Z4117 u51 51),(R (R Z1337 u74 74) u92 92)⟩⟩,⟨⟨Z183,Z1798,(R (R Z3181 u64 64) u190 190),Z183⟩,⟨Z777,(R Z2058 u120 120),Z3902,Z777⟩,⟨(R u85 Z1103 85),(R u78 Z2371 78),(R Z4043 u51 51),(R u85 Z1103 85)⟩,⟨Z1393,(R Z2803 u120 120),Z4139,Z1393⟩⟩,⟨⟨Z405,(R (R Z1869 u108 108) u116 116),(R (R (R Z3236 u59 59) u64 64) u191 191),Z405⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R Z2140 u44 44) u170 170),Z3985,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1166 85),(R u15 Z2400 15),Z4064,(R u85 Z1166 85)⟩,⟨(R u78 Z1536 78),(R u121 Z2931 121),(R u78 Z1536 78),(R u78 Z1536 78)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R u57 Z2953 57),(R (R u65 Z34 65) u69 69)⟩,⟨(R u76 Z548 76),(R u101 Z1935 101),Z3491,(R u76 Z548 76)⟩,⟨Z970,Z2222,Z4007,Z970⟩,⟨(R u121 Z1271 121),(R u121 Z2516 121),(R Z4103 u36 36),(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z125 65),Z1752,(R u57 Z3117 57),(R u65 Z125 65)⟩,⟨(R u78 Z699 78),(R u101 Z2000 101),Z3670,(R u78 Z699 78)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2354 u14 14),(R Z4028 u20 20),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1341,(R u37 (R u21 Z2720 21) 37),Z4123,Z1341⟩⟩,⟨⟨(R u76 Z187 76),Z1808,Z3200,(R u76 Z187 76)⟩,⟨(R u32 Z797 32),(R u57 Z2067 57),Z3907,(R u32 Z797 32)⟩,⟨(R u85 Z1109 85),(R u78 Z2375 78),Z4049,(R u85 Z1109 85)⟩,⟨(R u85 Z1490 85),Z2851,(R Z4143 u50 50),(R u85 Z1490 85)⟩⟩,⟨⟨(R u65 Z447 65),(R u101 Z1889 101),Z3261,(R u65 Z447 65)⟩,⟨Z920,(R (R Z2166 u74 74) u108 108),Z3991,Z920⟩,⟨(R u85 Z1170 85),Z2413,Z4082,(R u85 Z1170 85)⟩,⟨(R u78 Z1546 78),(R u121 Z2935 121),(R u78 Z1546 78),(R u78 Z1546 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u32 Z1558 32),(R u121 Z2940 121),(R u1 Z9 1)⟩,⟨Z479,(R u101 Z1895 101),(R (R (R Z3315 u96 96) u120 120) u124 124),Z479⟩,⟨Z925,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3996,Z925⟩,⟨(R u56 (R u32 Z1197 32) 56),(R Z2432 u79 79),(R Z4087 u50 50),(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨(R u65 Z65 65),(R u37 (R u1 Z1672 1) 37),(R u121 Z2981 121),(R u65 Z65 65)⟩,⟨(R (R u76 (R Z612 u74 74) 76) u92 92),(R u101 Z1941 101),Z3522,(R (R u76 (R Z612 u74 74) 76) u92 92)⟩,⟨Z982,(R u101 Z2311 101),Z4016,Z982⟩,⟨Z1288,(R Z2591 u116 116),(R Z4108 u36 36),Z1288⟩⟩,⟨⟨(R u76 Z175 76),Z1758,(R u121 Z3138 121),(R u76 Z175 76)⟩,⟨(R u78 (R Z722 u74 74) 78),Z2042,Z3868,(R u78 (R Z722 u74 74) 78)⟩,⟨(R u85 Z1073 85),(R u78 Z2362 78),Z4036,(R u85 Z1073 85)⟩,⟨Z1381,Z2753,Z4128,Z1381⟩⟩,⟨⟨Z300,Z1814,Z3208,Z300⟩,⟨Z830,(R u121 Z2102 121),Z3913,Z830⟩,⟨(R u21 Z1131 21),(R u15 Z2386 15),Z4055,(R u21 Z1131 21)⟩,⟨(R u32 Z1504 32),(R u57 Z2915 57),(R Z4152 u51 51),(R u32 Z1504 32)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u32 (R u15 Z1563 15) 32),(R u121 Z2944 121),(R u65 Z21 65)⟩,⟨Z528,(R u37 Z1906 37),Z3325,Z528⟩,⟨Z932,Z2211,Z4000,Z932⟩,⟨Z1235,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4091,Z1235⟩⟩,⟨⟨(R Z87 u74 74),(R u101 (R u65 Z1698 65) 101),(R u121 Z3038 121),(R Z87 u74 74)⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),(R u37 Z1969 37),Z3635,(R (R (R u76 Z616 76) u92 92) u108 108)⟩,⟨(R Z1036 u92 92),Z2329,(R Z4021 u20 20),(R Z1036 u92 92)⟩,⟨(R (R Z1314 u28 28) u154 154),(R Z2642 u116 116),Z4114,(R (R Z1314 u28 28) u154 154)⟩⟩,⟨⟨Z180,(R (R Z1788 u36 36) u51 51),Z3158,Z180⟩,⟨(R (R u15 Z745 15) u143 143),Z2050,Z3899,(R (R u15 Z745 15) u143 143)⟩,⟨(R u21 Z1078 21),(R u78 Z2368 78),Z4040,(R u21 Z1078 21)⟩,⟨(R Z1390 u92 92),Z2797,(R Z4134 u51 51),(R Z1390 u92 92)⟩⟩,⟨⟨Z400,(R (R Z1865 u108 108) u116 116),(R (R (R Z3232 u59 59) u64 64) u191 191),Z400⟩,⟨(R u21 (R u1 Z849 1) 21),Z2117,(R Z3982 u20 20),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1156 85),(R u15 Z2391 15),Z4059,(R u85 Z1156 85)⟩,⟨(R u32 Z1515 32),(R u57 Z2928 57),Z4160,(R u32 Z1515 32)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1600 u79 79) u96 96),(R u60 (R u57 Z2949 57) 60),(R u65 Z27 65)⟩,⟨(R u76 Z542 76),(R u101 Z1932 101),Z3415,(R u76 Z542 76)⟩,⟨Z967,(R Z2219 u108 108),(R Z4004 u51 51),Z967⟩,⟨(R u57 Z1251 57),(R Z2484 u108 108),Z4100,(R u57 Z1251 57)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1735 u36 36) u50 50),Z3105,(R u65 Z116 65)⟩,⟨(R u78 Z651 78),(R u101 Z1995 101),Z3665,(R u78 Z651 78)⟩,⟨(R (R Z1040 u92 92) u116 116),Z2340,(R Z4025 u20 20),(R (R Z1040 u92 92) u116 116)⟩,⟨(R (R Z1338 u74 74) u92 92),Z2646,Z4118,(R (R Z1338 u74 74) u92 92)⟩⟩,⟨⟨(R u76 Z184 76),Z1799,(R (R Z3182 u64 64) u190 190),(R u76 Z184 76)⟩,⟨(R u32 (R u15 Z785 15) 32),(R Z2060 u120 120),Z3904,(R u32 (R u15 Z785 15) 32)⟩,⟨(R u85 Z1104 85),Z2372,Z4044,(R u85 Z1104 85)⟩,⟨(R u85 Z1475 85),Z2806,Z4140,(R u85 Z1475 85)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z1870 u108 108) u116 116),Z3258,(R u1 Z408 1)⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z2141 u44 44) u170 170),Z3986,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1167 85),(R u15 Z2401 15),(R Z4079 u36 36),(R u85 Z1167 85)⟩,⟨(R u78 Z1543 78),(R u121 Z2932 121),(R u78 Z1543 78),(R u78 Z1543 78)⟩⟩⟩,⟨⟨⟨Z35,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u121 Z2977 121),Z35⟩,⟨Z554,(R u101 Z1936 101),Z3500,Z554⟩,⟨Z971,(R u37 Z2291 37),Z4008,Z971⟩,⟨(R u121 Z1274 121),Z2586,(R Z4104 u36 36),(R u121 Z1274 121)⟩⟩,⟨⟨(R u65 Z128 65),Z1753,(R u57 Z3118 57),(R u65 Z128 65)⟩,⟨(R u78 Z713 78),Z2011,Z3746,(R u78 Z713 78)⟩,⟨(R u85 Z1060 85),Z2356,(R Z4029 u20 20),(R u85 Z1060 85)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R u101 (R u85 Z2736 85) 101),Z4124,(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u78 Z284 78),Z1809,Z3204,(R u78 Z284 78)⟩,⟨(R u78 (R u76 Z814 76) 78),(R u57 Z2076 57),Z3908,(R u78 (R u76 Z814 76) 78)⟩,⟨(R u85 Z1111 85),Z2376,Z4051,(R u85 Z1111 85)⟩,⟨(R u85 Z1493 85),(R Z2855 u120 120),(R Z4146 u50 50),(R u85 Z1493 85)⟩⟩,⟨⟨(R u65 Z449 65),(R u101 Z1890 101),Z3262,(R u65 Z449 65)⟩,⟨Z921,(R (R Z2167 u74 74) u108 108),Z3992,Z921⟩,⟨(R u85 Z1171 85),Z2414,Z4083,(R u85 Z1171 85)⟩,⟨(R Z1548 u96 96),(R u121 Z2936 121),(R Z1548 u96 96),(R Z1548 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u32 (R u15 Z1559 15) 32),(R u121 Z2941 121),(R u1 Z15 1)⟩,⟨(R (R Z480 u12 12) u14 14),(R u101 Z1896 101),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R Z480 u12 12) u14 14)⟩,⟨Z927,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3997,Z927⟩,⟨(R u56 (R u32 Z1202 32) 56),Z2435,(R Z4088 u50 50),(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨(R u65 Z67 65),(R u37 (R u1 Z1677 1) 37),(R u121 Z2982 121),(R u65 Z67 65)⟩,⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z1957,Z3524,(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨Z983,(R u101 Z2317 101),(R Z4017 u20 20),Z983⟩,⟨(R (R Z1309 u28 28) u154 154),Z2592,(R Z4109 u36 36),(R (R Z1309 u28 28) u154 154)⟩⟩,⟨⟨(R u76 Z176 76),Z1760,(R u121 Z3143 121),(R u76 Z176 76)⟩,⟨(R u78 (R Z723 u74 74) 78),Z2044,Z3870,(R u78 (R Z723 u74 74) 78)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u78 Z2365 78),Z4037,(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1384,(R u56 Z2767 56),Z4131,Z1384⟩⟩,⟨⟨(R u15 Z305 15),Z1817,Z3209,(R u15 Z305 15)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u121 Z2106 121),Z3916,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1133 21),Z2387,Z4056,(R u21 Z1133 21)⟩,⟨Z1507,(R u57 Z2918 57),(R Z4153 u51 51),Z1507⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u15 Z1572 15),(R u121 Z2945 121),(R u65 Z22 65)⟩,⟨(R u15 Z531 15),(R u37 Z1907 37),Z3327,(R u15 Z531 15)⟩,⟨Z934,Z2214,(R Z4001 u50 50),Z934⟩,⟨(R u57 Z1239 57),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4092,(R u57 Z1239 57)⟩⟩,⟨⟨(R u1 Z102 1),(R u101 (R u65 Z1703 65) 101),(R u121 Z3039 121),(R u1 Z102 1)⟩,⟨(R (R (R u76 (R Z617 u74 74) 76) u92 92) u108 108),(R u101 Z1985 101),Z3645,(R (R (R u76 (R Z617 u74 74) 76) u92 92) u108 108)⟩,⟨(R (R Z1037 u92 92) u116 116),Z2330,(R (R Z4022 u20 20) u36 36),(R (R Z1037 u92 92) u116 116)⟩,⟨(R (R Z1335 u74 74) u92 92),(R Z2643 u116 116),Z4115,(R (R Z1335 u74 74) u92 92)⟩⟩,⟨⟨(R u76 Z181 76),Z1796,(R (R Z3179 u64 64) u190 190),(R u76 Z181 76)⟩,⟨(R (R u15 Z748 15) u143 143),Z2052,(R Z3900 u20 20),(R (R u15 Z748 15) u143 143)⟩,⟨(R u21 Z1080 21),Z2369,Z4041,(R u21 Z1080 21)⟩,⟨(R Z1391 u92 92),Z2798,Z4135,(R Z1391 u92 92)⟩⟩,⟨⟨Z402,(R Z1866 u108 108),(R (R (R Z3233 u59 59) u64 64) u191 191),Z402⟩,⟨(R u85 (R u65 Z862 65) 85),Z2135,Z3983,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1157 85),(R u15 Z2392 15),Z4060,(R u85 Z1157 85)⟩,⟨(R u78 Z1532 78),(R (R (R u57 Z2929 57) u59 59) u185 185),Z4161,(R u78 Z1532 78)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1603 u79 79) u96 96),(R u60 (R u57 Z2950 57) 60),(R u65 Z31 65)⟩,⟨(R u76 Z546 76),(R u101 Z1933 101),Z3446,(R u76 Z546 76)⟩,⟨Z968,(R Z2220 u108 108),Z4005,Z968⟩,⟨(R u121 Z1265 121),(R Z2486 u108 108),Z4101,(R u121 Z1265 121)⟩⟩,⟨⟨(R u65 Z117 65),Z1749,(R u57 Z3106 57),(R u65 Z117 65)⟩,⟨(R u78 Z654 78),(R u101 Z1996 101),Z3666,(R u78 Z654 78)⟩,⟨(R (R Z1041 u92 92) u116 116),Z2341,(R (R Z4026 u20 20) u50 50),(R (R Z1041 u92 92) u116 116)⟩,⟨(R Z1339 u74 74),(R u37 (R u21 Z2710 21) 37),Z4119,(R Z1339 u74 74)⟩⟩,⟨⟨(R u76 Z185 76),Z1800,(R (R Z3184 u64 64) u190 190),(R u76 Z185 76)⟩,⟨(R u15 Z786 15),(R Z2061 u120 120),Z3905,(R u15 Z786 15)⟩,⟨(R u85 Z1107 85),(R u78 Z2373 78),Z4045,(R u85 Z1107 85)⟩,⟨(R u85 Z1481 85),Z2849,(R (R Z4141 u50 50) u51 51),(R u85 Z1481 85)⟩⟩,⟨⟨(R u65 Z443 65),(R u37 Z1882 37),Z3259,(R u65 Z443 65)⟩,⟨Z883,(R Z2164 u108 108),Z3989,Z883⟩,⟨(R u85 Z1168 85),Z2409,(R Z4080 u36 36),(R u85 Z1168 85)⟩,⟨Z1544,(R u121 Z2933 121),Z1544,Z1544⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u121 Z2978 121),(R u1 Z43 1)⟩,⟨Z558,(R u101 Z1937 101),Z3505,Z558⟩,⟨Z972,(R u101 Z2304 101),Z4013,Z972⟩,⟨(R u121 Z1277 121),(R Z2588 u116 116),(R Z4105 u36 36),(R u121 Z1277 121)⟩⟩,⟨⟨(R u65 Z129 65),Z1754,Z3129,(R u65 Z129 65)⟩,⟨(R u78 (R Z718 u74 74) 78),(R u56 Z2019 56),Z3756,(R u78 (R Z718 u74 74) 78)⟩,⟨(R u85 Z1062 85),Z2358,(R Z4032 u20 20),(R u85 Z1062 85)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R u101 (R u85 Z2742 85) 101),(R Z4125 u50 50),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u78 Z287 78),Z1810,Z3205,(R u78 Z287 78)⟩,⟨(R u78 (R u76 Z816 76) 78),(R u121 Z2093 121),Z3909,(R u78 (R u76 Z816 76) 78)⟩,⟨(R u85 Z1112 85),Z2382,Z4052,(R u85 Z1112 85)⟩,⟨Z1496,(R Z2856 u120 120),(R Z4147 u50 50),Z1496⟩⟩,⟨⟨(R u65 Z450 65),(R u101 Z1891 101),Z3263,(R u65 Z450 65)⟩,⟨Z922,(R Z2168 u74 74),(R Z3993 u36 36),Z922⟩,⟨Z1182,Z2416,Z4084,Z1182⟩,⟨Z1553,(R u121 Z2937 121),Z1553,Z1553⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u32 Z1560 32),(R u121 Z2942 121),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z481 u12 12) u14 14),(R u101 Z1898 101),Z3317,(R (R Z481 u12 12) u14 14)⟩,⟨Z929,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3998,Z929⟩,⟨Z1214,(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z4089 u51 51),Z1214⟩⟩,⟨⟨(R u65 Z68 65),(R u37 (R u1 Z1678 1) 37),(R u121 Z3036 121),(R u65 Z68 65)⟩,⟨(R (R (R u76 (R Z614 u74 74) 76) u92 92) u108 108),(R u37 Z1959 37),Z3525,(R (R (R u76 (R Z614 u74 74) 76) u92 92) u108 108)⟩,⟨Z985,(R u101 Z2320 101),(R Z4018 u20 20),Z985⟩,⟨(R (R Z1310 u28 28) u154 154),(R Z2593 u116 116),(R Z4112 u36 36),(R (R Z1310 u28 28) u154 154)⟩⟩,⟨⟨(R u76 Z178 76),Z1761,(R u121 Z3144 121),(R u76 Z178 76)⟩,⟨(R u15 Z730 15),Z2046,Z3871,(R u15 Z730 15)⟩,⟨Z1076,Z2366,(R Z4038 u36 36),Z1076⟩,⟨(R Z1388 u92 92),(R u56 Z2768 56),Z4132,(R Z1388 u92 92)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1845,Z3210,(R (R Z352 u69 69) u79 79)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u121 Z2109 121),Z3917,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1140 21),Z2388,(R Z4057 u50 50),(R u21 Z1140 21)⟩,⟨(R u32 Z1511 32),(R u57 Z2924 57),Z4158,(R u32 Z1511 32)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1592,Z2946,(R u65 Z23 65)⟩,⟨Z532,(R u37 Z1908 37),Z3328,Z532⟩,⟨Z936,(R Z2217 u108 108),(R Z4002 u50 50),Z936⟩,⟨(R u57 Z1242 57),(R Z2482 u108 108),Z4094,(R u57 Z1242 57)⟩⟩,⟨⟨(R u1 Z103 1),(R u101 (R u65 Z1704 65) 101),(R u121 Z3040 121),(R u1 Z103 1)⟩,⟨Z618,(R u101 Z1986 101),Z3649,Z618⟩,⟨(R Z1038 u116 116),Z2332,(R Z4023 u20 20),(R Z1038 u116 116)⟩,⟨(R Z1336 u92 92),(R Z2644 u116 116),(R Z4116 u50 50),(R Z1336 u92 92)⟩⟩,⟨⟨(R u76 Z182 76),Z1797,(R (R Z3180 u64 64) u190 190),(R u76 Z182 76)⟩,⟨(R (R u15 Z749 15) u143 143),Z2055,Z3901,(R (R u15 Z749 15) u143 143)⟩,⟨(R u21 Z1085 21),(R u78 Z2370 78),(R Z4042 u50 50),(R u21 Z1085 21)⟩,⟨(R Z1392 u92 92),(R Z2802 u120 120),Z4136,(R Z1392 u92 92)⟩⟩,⟨⟨Z404,(R (R Z1868 u108 108) u116 116),(R (R (R Z3234 u59 59) u64 64) u191 191),Z404⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z2138 u44 44) u170 170),Z3984,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1159 85),(R u15 Z2395 15),Z4063,(R u85 Z1159 85)⟩,⟨Z1533,(R u121 Z2930 121),Z4167,Z1533⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u57 Z2952 57),(R u65 Z32 65)⟩,⟨(R u76 Z547 76),(R u101 Z1934 101),Z3447,(R u76 Z547 76)⟩,⟨Z969,(R Z2221 u108 108),Z4006,Z969⟩,⟨(R u121 Z1268 121),(R Z2487 u108 108),Z4102,(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z118 65),Z1750,(R u57 Z3112 57),(R u65 Z118 65)⟩,⟨(R (R Z670 u69 69) u79 79),(R u101 Z1998 101),Z3668,(R (R Z670 u69 69) u79 79)⟩,⟨(R u21 Z1053 21),Z2346,(R (R Z4027 u20 20) u51 51),(R u21 Z1053 21)⟩,⟨(R (R Z1340 u74 74) u92 92),(R u37 (R u21 Z2716 21) 37),Z4122,(R (R Z1340 u74 74) u92 92)⟩⟩,⟨⟨Z186,Z1801,Z3198,Z186⟩,⟨(R u32 (R u15 Z787 15) 32),Z2064,(R Z3906 u36 36),(R u32 (R u15 Z787 15) 32)⟩,⟨(R u85 Z1108 85),(R u78 Z2374 78),Z4048,(R u85 Z1108 85)⟩,⟨(R u85 Z1487 85),Z2850,(R Z4142 u50 50),(R u85 Z1487 85)⟩⟩,⟨⟨(R u65 Z446 65),(R u37 (R Z1888 u5 5) 37),Z3260,(R u65 Z446 65)⟩,⟨(R (R Z906 u20 20) u50 50),(R (R Z2165 u74 74) u108 108),Z3990,(R (R Z906 u20 20) u50 50)⟩,⟨(R u85 Z1169 85),Z2411,Z4081,(R u85 Z1169 85)⟩,⟨(R u78 Z1545 78),(R u121 Z2934 121),(R u78 Z1545 78),(R u78 Z1545 78)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1659,(R u121 Z2979 121),(R u1 Z44 1)⟩,⟨(R Z564 u79 79),(R u101 Z1938 101),Z3519,(R Z564 u79 79)⟩,⟨Z980,(R u101 Z2307 101),Z4014,Z980⟩,⟨(R u121 Z1280 121),(R Z2589 u116 116),(R (R Z4106 u36 36) u50 50),(R u121 Z1280 121)⟩⟩,⟨⟨(R u65 Z130 65),Z1755,(R u121 Z3132 121),(R u65 Z130 65)⟩,⟨(R u78 (R Z719 u74 74) 78),(R u56 Z2025 56),Z3823,(R u78 (R Z719 u74 74) 78)⟩,⟨(R u85 Z1066 85),(R u78 Z2359 78),(R Z4033 u20 20),(R u85 Z1066 85)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R u101 (R u85 Z2745 85) 101),(R Z4126 u51 51),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u78 Z288 78),Z1811,Z3206,(R u78 Z288 78)⟩,⟨(R u78 Z818 78),(R u121 Z2096 121),(R Z3911 u51 51),(R u78 Z818 78)⟩,⟨Z1129,Z2383,(R Z4053 u36 36),Z1129⟩,⟨Z1500,(R u56 Z2863 56),(R Z4148 u51 51),Z1500⟩⟩,⟨⟨(R Z455 u74 74),(R u101 Z1892 101),Z3293,(R Z455 u74 74)⟩,⟨Z923,(R (R Z2169 u74 74) u108 108),(R Z3994 u36 36),Z923⟩,⟨(R u32 Z1190 32),Z2420,Z4085,(R u32 Z1190 32)⟩,⟨(R u32 (R u15 Z1556 15) 32),(R u121 Z2938 121),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
