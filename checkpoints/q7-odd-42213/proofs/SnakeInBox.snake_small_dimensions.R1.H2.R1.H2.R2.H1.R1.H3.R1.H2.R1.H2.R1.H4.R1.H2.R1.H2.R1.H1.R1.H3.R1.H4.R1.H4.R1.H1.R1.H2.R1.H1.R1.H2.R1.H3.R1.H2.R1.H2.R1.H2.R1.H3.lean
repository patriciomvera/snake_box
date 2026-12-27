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
private def s2509049 : Store4 := (node (node (node (node (node (lf 57349) (lf 8389107771) (lf 53332622934096) (lf 3195211)) (node (lf 14429905047) (lf 43435608825863) (lf 7047028777) (lf 117659019165736)) (node (lf 127005875314855) (lf 15906611405) (lf 811059) (lf 123159664394326)) (node (lf 12819226791) (lf 1108007568553951430) (lf 2089087) (lf 12819226791))) (node (node (lf 9597689991) (lf 516143) (lf 59930162520133) (lf 3342691)) (node (lf 6375858209) (lf 127007486173319) (lf 1958123) (lf 15435874356)) (node (lf 97318121824393) (lf 14027448463) (lf 1859763) (lf 138553766936676)) (node (lf 401449) (lf 9224371956933029675162) (lf 141304359002337) (lf 401449))) (node (node (lf 9740205138888510980100) (lf 4228259873) (lf 61029808136231) (lf 100065222246416)) (node (lf 1351843) (lf 1044945627757707400) (lf 1135037413930401964) (lf 13423370312)) (node (lf 1925295) (lf 101553310987325458780586000) (lf 17114783959) (lf 1925295)) (node (lf 33538661834789) (lf 16980386013) (lf 3293455) (lf 33538661834789))) (node (node (lf 7674566190327676371080) (lf 1613893) (lf 7047274597) (lf 13423108168)) (node (lf 1368103) (lf 1925339) (lf 1144045712696787118) (lf 117661166649416)) (node (lf 15906349229) (lf 119861130453186) (lf 2072701) (lf 15906349229)) (node (lf 1107989974220161190) (lf 6376054863) (lf 3326251) (lf 1107989974220161190)))) (node (node (node (lf 1597575) (lf 8389107757) (lf 141302345474257) (lf 3342667)) (node (lf 1270064576834265106) (lf 56630687948871) (lf 128108608430249) (lf 11275165736)) (node (lf 6715398561535624495238) (lf 5436465223) (lf 2056437) (lf 15772336214)) (node (lf 16040583343) (lf 1108007568553853078) (lf 69827176415294) (lf 16040583343))) (node (node (lf 11208351879) (lf 69823216705591) (lf 4280131071041755430948) (lf 3211631)) (node (lf 270353) (lf 1646665) (lf 8389501029) (lf 17046683700)) (node (lf 1044928033423917192) (lf 14966972559) (lf 958565) (lf 138553901154406)) (node (lf 97318457409704) (lf 68725718605909) (lf 3162371) (lf 97318457409704))) (node (node (lf 11342585993) (lf 34088887386144) (lf 495453140528185382) (lf 117657408552976)) (node (lf 1351717) (lf 745551) (lf 7449927727) (lf 14362894422)) (node (lf 1417261) (lf 123709085556937) (lf 16577650871) (lf 1417261)) (node (lf 63775231590436) (lf 53332690034775) (lf 3227941) (lf 63775231590436))) (node (node (lf 7674638256168252833928) (lf 46734143692805) (lf 7047274569) (lf 15302156388)) (node (lf 30239321546759) (lf 6241787981) (lf 7449747505) (lf 13422649416)) (node (lf 3288719399) (lf 63777379336260) (lf 563017031416119388) (lf 3288719399)) (node (lf 9076653868811560468630) (lf 123710025195735) (lf 3277117) (lf 9076653868811560468630)))) (node (node (node (lf 4630814725) (lf 16980091053) (lf 9445746397716005126304) (lf 3277149)) (node (lf 1810573) (lf 98531217821735768159698950) (lf 128108541313192) (lf 12214255668)) (node (lf 1384489) (lf 7449731143) (lf 2056439) (lf 126458870415456)) (node (lf 3288719401) (lf 6241869907) (lf 141304358756543) (lf 3288719401))) (node (node (lf 13356032135) (lf 8523341879) (lf 9003074085041039229124) (lf 3252619)) (node (lf 1319057) (lf 468418346611163204) (lf 8389500973) (lf 117659958689846)) (node (lf 483375) (lf 5436465225) (lf 8389566549) (lf 17046683755)) (node (lf 3959857203) (lf 68725718556749) (lf 3252619) (lf 3959857203))) (node (node (lf 11611021453) (lf 565315) (lf 9076870068535266394310) (lf 138548129792016)) (node (lf 55528894308389) (lf 1695949) (lf 69826438291503) (lf 15435874371)) (node (lf 4094009381) (lf 1008921229322191048) (lf 8389615675) (lf 4094009381)) (node (lf 34088551858214) (lf 6510338135) (lf 3227943) (lf 34088551858214))) (node (node (lf 5838659603) (lf 97926090784102505085681668) (lf 57731273269289) (lf 16912769148)) (node (lf 56628003266567) (lf 7315628109) (lf 60480119504944) (lf 14362001492)) (node (lf 3154436111) (lf 51682885648454) (lf 141304224768237) (lf 3154436111)) (node (lf 8254890043) (lf 140202833862863) (lf 3227973) (lf 8254890043)))) (node (node (node (lf 4764803079) (lf 8523341883) (lf 6913040483) (lf 3318163)) (node (lf 4228128795) (lf 118210990497927) (lf 909419) (lf 688180)) (node (lf 468396903785332744) (lf 4058707078566841466894) (lf 2056419) (lf 139653010145376)) (node (lf 3288703017) (lf 14967087323) (lf 9445881521099733975230) (lf 3288703017))) (node (node (lf 40134925950983) (lf 105015844192430) (lf 9003074083391570215076) (lf 3342715)) (node (lf 303139) (lf 114912455614661) (lf 139104127590605) (lf 12214689846)) (node (lf 1417379) (lf 6510223437) (lf 7852433461) (lf 1417379)) (node (lf 3959840787) (lf 15101305051) (lf 3350935) (lf 3959840787))) (node (node (lf 113261375783055) (lf 1614019) (lf 9076870068535266164902) (lf 1335348)) (node (lf 88255274414894044026257412) (lf 1695939) (lf 131407143362735) (lf 1925315)) (node (lf 12685025453) (lf 6107603027) (lf 17114833147) (lf 12685025453)) (node (lf 105015642841239) (lf 69825364451415) (lf 3195179) (lf 105015642841239))) (node (node (lf 5838921751) (lf 125358017388738) (lf 7047258185) (lf 11274838056)) (node (lf 88859811120685952352403462) (lf 14027432077) (lf 1007715) (lf 876628)) (node (lf 4058562945784431820814) (lf 122609976631495) (lf 9445872513900345000124) (lf 4058562945784431820814)) (node (lf 12550824091) (lf 1144037465621479630) (lf 3227975) (lf 12550824091))))) (node (node (node (node (lf 155655) (lf 68723570860085) (lf 53332622934048) (lf 3244363)) (node (lf 118209782145159) (lf 56630687899719) (lf 7047028777) (lf 123156577386536)) (node (lf 127004935774343) (lf 14832738445) (lf 679987) (lf 125358687682646)) (node (lf 11745419407) (lf 999917328870719638) (lf 69826438225983) (lf 11745419407))) (node (node (lf 10134560903) (lf 8523341871) (lf 55531981545509) (lf 3178861)) (node (lf 6375858199) (lf 127008023044231) (lf 1925347) (lf 876596)) (node (lf 128104984289447) (lf 14966972615) (lf 1728691) (lf 139653278580836)) (node (lf 3288670225) (lf 1810525) (lf 17249059068) (lf 3288670225))) (node (node (lf 9731907719) (lf 4094042145) (lf 495453140528414790) (lf 13087408144)) (node (lf 1368227) (lf 1044949476249747592) (lf 1957999) (lf 688195)) (node (lf 1532067) (lf 123709085573321) (lf 17114783927) (lf 1532067)) (node (lf 32988906012708) (lf 16980353229) (lf 3326235) (lf 32988906012708))) (node (node (lf 7674638247921714299016) (lf 46734412161093) (lf 57731273498697) (lf 1335380)) (node (lf 30239724216359) (lf 1053962173398220994) (lf 9372022478413690945710) (lf 123158724870216)) (node (lf 15906218125) (lf 51132995625029) (lf 68727732019293) (lf 15906218125)) (node (lf 1107989974220161174) (lf 8523604055) (lf 3277107) (lf 1107989974220161174)))) (node (node (node (lf 13020446854) (lf 68723570810925) (lf 1153045214564942032) (lf 3178833)) (node (lf 14631256219) (lf 56630687883271) (lf 128108474212521) (lf 15771959336)) (node (lf 8486322024707362447522) (lf 6376005711) (lf 2007267) (lf 138552827412566)) (node (lf 16040452239) (lf 9076798001593970114710) (lf 69826371108926) (lf 16040452239))) (node (node (lf 13355835527) (lf 8523341883) (lf 4280113054993776934948) (lf 3285391)) (node (lf 6509830161) (lf 44535120453701) (lf 7315693645) (lf 13087719478)) (node (lf 1044931881915957384) (lf 16040714383) (lf 958549) (lf 139653412798566)) (node (lf 97318457409680) (lf 53332555767885) (lf 3187075) (lf 97318457409680))) (node (node (lf 13490069641) (lf 4161142816) (lf 135805726957799) (lf 123154966773776)) (node (lf 29140078370853) (lf 876623) (lf 8523735119) (lf 15033172035)) (node (lf 3288703013) (lf 114912724066449) (lf 2056315) (lf 3288703013)) (node (lf 63775701377060) (lf 69825498701915) (lf 3309861) (lf 63775701377060))) (node (node (lf 3422740499) (lf 55530236715013) (lf 7047274537) (lf 15436374118)) (node (lf 56628540153895) (lf 7315529805) (lf 7315726385) (lf 15772221512)) (node (lf 4228259887) (lf 63777849122884) (lf 563017031416119356) (lf 4228259887)) (node (lf 1531963) (lf 140202833862875) (lf 3309885) (lf 1531963)))) (node (node (node (lf 1105927) (lf 1564735) (lf 1153045214564843680) (lf 3293533)) (node (lf 1810621) (lf 118211393167559) (lf 128108407095464) (lf 548916)) (node (lf 26940786663461) (lf 5302181903) (lf 2023651) (lf 15033262176)) (node (lf 3288719377) (lf 8255152219) (lf 140203773386943) (lf 3288719377))) (node (node (lf 7305658333200028598407) (lf 8523341871) (lf 9003074085041039229092) (lf 3187075)) (node (lf 1843361) (lf 468414498119122952) (lf 68726792429645) (lf 123157516910646)) (node (lf 876603) (lf 6510223439) (lf 8389566517) (lf 17047576702)) (node (lf 3557187603) (lf 12839492374438441861196) (lf 3260675) (lf 3557187603))) (node (node (lf 13758505101) (lf 581699) (lf 9076870068535266394278) (lf 139647641436176)) (node (lf 55528894341157) (lf 1679555) (lf 110621361574202983892762670) (lf 15436636262)) (node (lf 7315234853) (lf 941365585509941392) (lf 8523833435) (lf 7315234853)) (node (lf 34088551858198) (lf 69825498701903) (lf 3309863) (lf 34088551858198))) (node (node (lf 47832446984211) (lf 97926681079912863791333380) (lf 860261) (lf 17046986878)) (node (lf 56628540137479) (lf 14027432133) (lf 59380607877168) (lf 15033172052)) (node (lf 7449468967) (lf 51682885648406) (lf 141304224719085) (lf 7449468967)) (node (lf 4228341811) (lf 140202699612375) (lf 3260741) (lf 4228341811)))) (node (node (node (lf 2617434119) (lf 4228309039) (lf 106993846205060452603936802) (lf 3162467)) (node (lf 6375612443) (lf 127007083520135) (lf 876643) (lf 14362001460)) (node (lf 468400752277372936) (lf 14027448519) (lf 2056403) (lf 126459138850916)) (node (lf 401453) (lf 14832853203) (lf 9445881521099197104318) (lf 401453))) (node (node (lf 40134925950981) (lf 139650796044462) (lf 9003074085041038983332) (lf 10939924496)) (node (lf 319523) (lf 1044949476249747652) (lf 139104127590573) (lf 15772074038)) (node (lf 1532077) (lf 6510223433) (lf 16980549861) (lf 1532077)) (node (lf 92484965266054652776169490) (lf 16980353243) (lf 3178761) (lf 92484965266054652776169490))) (node (node (lf 113261375774854) (lf 1630403) (lf 9076870067985174806694) (lf 12215148598)) (node (lf 125905692598437) (lf 1794255) (lf 140203773255855) (lf 17046683715)) (node (lf 15906250925) (lf 5704933395) (lf 16980599003) (lf 15906250925)) (node (lf 100617327796375) (lf 6376087639) (lf 3244331) (lf 100617327796375))) (node (node (lf 47832446984199) (lf 1630279) (lf 57731139051561) (lf 13087604776)) (node (lf 100617059377319) (lf 14832738501) (lf 1007699) (lf 1925204)) (node (lf 12819243183) (lf 122609976631447) (lf 9445872513899808129212) (lf 12819243183)) (node (lf 9224227824150620029082) (lf 1843297) (lf 3293511) (lf 9224227824150620029082))))) (node (node (node (node (lf 9518817198302440767492) (lf 4094074925) (lf 53332622835744) (lf 3260747)) (node (lf 1319063) (lf 47833655336967) (lf 128108608659657) (lf 125355600674856)) (node (lf 127005875364007) (lf 8707854109071898083468) (lf 549502932790951986) (lf 126458199326806)) (node (lf 16040452263) (lf 1108007568553951382) (lf 69827176546398) (lf 16040452263))) (node (node (lf 11208302727) (lf 1040447) (lf 59930162274341) (lf 3309933)) (node (lf 423372451980984334) (lf 7896134315035445444742) (lf 2056427) (lf 1925172)) (node (lf 128104984289417) (lf 16040714439) (lf 9224480056518695862450) (lf 15435915366)) (node (lf 401425) (lf 53332555817045) (lf 17249059040) (lf 401425))) (node (node (lf 11342520455) (lf 4161241136) (lf 495453140528414758) (lf 109960827043856)) (node (lf 1466531) (lf 1044949476249731208) (lf 8523735143) (lf 1597524)) (node (lf 1925307) (lf 114912858284177) (lf 16577781975) (lf 1925307)) (node (lf 522450545680990244) (lf 1135030266232520908) (lf 3178789) (lf 522450545680990244))) (node (node (lf 7674638256168252850316) (lf 55530505183301) (lf 57731273498665) (lf 14362632278)) (node (lf 25841275035655) (lf 1679437) (lf 7449976913) (lf 125357748158536)) (node (lf 8707709976289488437388) (lf 522468140014780484) (lf 68727731888189) (lf 8707709976289488437388)) (node (lf 1107986125593821334) (lf 8523604047) (lf 3309875) (lf 1107986125593821334)))) (node (node (node (lf 2483101701) (lf 11658900734477227950124) (lf 1013431976714698912) (lf 3211601)) (node (lf 1548449) (lf 98530627489893313900199942) (lf 128108541542600) (lf 138549740404776)) (node (lf 8486285992611741450374) (lf 7449747535) (lf 2007251) (lf 139652339056726)) (node (lf 8781505959783715618958) (lf 1794139) (lf 141304358887647) (lf 8781505959783715618958))) (node (node (lf 11208417415) (lf 4228309039) (lf 4280131071041755185188) (lf 3309935)) (node (lf 794657) (lf 40136939708425) (lf 7315693613) (lf 109963377180726)) (node (lf 1044931881915941000) (lf 1712209) (lf 958517) (lf 16912449643)) (node (lf 1466419) (lf 68725987057749) (lf 3195139) (lf 1466419))) (node (node (lf 110512261177481) (lf 4026925088) (lf 131407277777095) (lf 126453501706256)) (node (lf 55528357437477) (lf 876635) (lf 8523735087) (lf 15033983072)) (node (lf 4094042157) (lf 123709085556881) (lf 8523849851) (lf 4094042157)) (node (lf 1499191) (lf 6510338139) (lf 3326245) (lf 1499191))) (node (node (lf 1237015) (lf 55531042086981) (lf 7047274569) (lf 1335403)) (node (lf 56627600613383) (lf 6241755205) (lf 60480388137040) (lf 138551887888456)) (node (lf 7449485359) (lf 1761367) (lf 563017031415988284) (lf 7449485359)) (node (lf 4228358203) (lf 123710025162959) (lf 3350935) (lf 4228358203)))) (node (node (node (lf 1543577607) (lf 4228341815) (lf 1153045214430625952) (lf 3342685)) (node (lf 990895282853200012) (lf 127007486189767) (lf 1925227) (lf 1597492)) (node (lf 22542605918217) (lf 7449862223) (lf 2023635) (lf 15772418144)) (node (lf 401455) (lf 6241869851) (lf 9445881521099734106334) (lf 401455))) (node (node (lf 1122313) (lf 140200551866551) (lf 8707908163813707907236) (lf 3219847)) (node (lf 15100813457) (lf 468418346611163144) (lf 68726792429613) (lf 125356540198966)) (node (lf 10994736881380318609442) (lf 53331750395977) (lf 7852564565) (lf 139654889193596)) (node (lf 3959873587) (lf 12839492372788973043788) (lf 3293443) (lf 3959873587))) (node (node (lf 9961593105863934074886) (lf 680003) (lf 8781695141208057757862) (lf 11275624488)) (node (lf 55528894275589) (lf 1794253) (lf 140203773452495) (lf 1925187)) (node (lf 7315365933) (lf 1728595) (lf 8523833403) (lf 7315365933)) (node (lf 30239925518358) (lf 6510338127) (lf 3326247) (lf 30239925518358))) (node (node (lf 3691175943) (lf 125907840344261) (lf 7047258185) (lf 11274715176)) (node (lf 88858040197222780681601030) (lf 14832771277) (lf 958563) (lf 15301640276)) (node (lf 4228243471) (lf 47834259308566) (lf 9445872513900345131228) (lf 4228243471)) (node (lf 4501284810151336230938) (lf 140202699579599) (lf 3293509) (lf 4501284810151336230938)))) (node (node (node (lf 4764917767) (lf 516151) (lf 15504023779) (lf 3228003)) (node (lf 4228128791) (lf 127008023109831) (lf 1007723) (lf 15033172020)) (node (lf 468400752277356552) (lf 14966989007) (lf 2056371) (lf 15301697636)) (node (lf 3288702993) (lf 14967070931) (lf 9445881518900173848766) (lf 3288702993))) (node (node (lf 40134926016521) (lf 4228358193) (lf 1892455) (lf 92368640737296)) (node (lf 417827) (lf 936859236700815496) (lf 139104127393965) (lf 138550679928886)) (node (lf 1925293) (lf 5436416017) (lf 16913440996) (lf 1925293)) (node (lf 12550856883) (lf 139103322218701) (lf 3227913) (lf 12550856883))) (node (node (lf 1187857) (lf 1728707) (lf 1908841) (lf 1335363)) (node (lf 94569275629730) (lf 1925327) (lf 1144045712696983758) (lf 17047249022)) (node (lf 11611185293) (lf 6107619411) (lf 17114816731) (lf 11611185293)) (node (lf 105015642742935) (lf 8523604059) (lf 3260715) (lf 105015642742935))) (node (node (lf 12282159239) (lf 47834058006599) (lf 860233) (lf 109962437656616)) (node (lf 127005338443943) (lf 15906480325) (lf 1007667) (lf 16912449620)) (node (lf 11879702671) (lf 118211661586583) (lf 9335178535360133824700) (lf 11879702671)) (node (lf 1548349) (lf 53332690051153) (lf 3342663) (lf 1548349))))) (node (node (node (node (lf 1335431) (lf 8389107765) (lf 53332488618016) (lf 3293515)) (node (lf 10738647176) (lf 56629748359175) (lf 128108608659625) (lf 126455112319016)) (node (lf 127005875298439) (lf 1695823) (lf 2023669) (lf 14362173526)) (node (lf 12819226767) (lf 1108003719927611542) (lf 69827176546366) (lf 12819226767))) (node (node (lf 13355786375) (lf 4228341815) (lf 4280131071041755430980) (lf 3342701)) (node (lf 1318945) (lf 8486430125394151096454) (lf 1941613) (lf 16912449588)) (node (lf 792726454291169416) (lf 16040845519) (lf 1024117) (lf 15772467302)) (node (lf 97318390276241) (lf 68725987057755) (lf 17249042656) (lf 97318390276241))) (node (node (lf 13490004103) (lf 4161241120) (lf 468430992672604198) (lf 9664364560)) (node (lf 1859747) (lf 647245) (lf 7449927759) (lf 14362001475)) (node (lf 1053944579064430754) (lf 123709085573265) (lf 16577781943) (lf 1053944579064430754)) (node (lf 63775701377074) (lf 1826911) (lf 3195173) (lf 63775701377074))) (node (node (lf 7674638256168252850312) (lf 55531042054213) (lf 860263) (lf 15033720928)) (node (lf 56628003282983) (lf 5436448837) (lf 7449976881) (lf 126457259802696)) (node (lf 1433647) (lf 63777849122898) (lf 68726792364093) (lf 1433647)) (node (lf 1107989974220062870) (lf 105785658228184424664186958) (lf 3195197) (lf 1107989974220062870)))) (node (node (node (lf 4630585349) (lf 16980091067) (lf 1153045214564941984) (lf 3178845)) (node (lf 1810593) (lf 98531217785703672605851654) (lf 128108541542568) (lf 139649252048936)) (node (lf 8486322024707295297670) (lf 6375989319) (lf 2007219) (lf 125359358771296)) (node (lf 1450033) (lf 6376104027) (lf 141304358887615) (lf 1450033))) (node (node (lf 13355901063) (lf 69823216672815) (lf 130307766132933) (lf 3342703)) (node (lf 6509830161) (lf 44535120453641) (lf 8389501005) (lf 12214501430)) (node (lf 385069) (lf 53331750412361) (lf 8389566565) (lf 16913358972)) (node (lf 3691421747) (lf 68725987057741) (lf 3227907) (lf 3691421747))) (node (node (lf 13490266249) (lf 1597507) (lf 131407143297191) (lf 15771762704)) (node (lf 29139809902597) (lf 12175328519692063703106) (lf 69826438291535) (lf 15302418532)) (node (lf 7315267629) (lf 123709085524113) (lf 8389615707) (lf 7315267629)) (node (lf 34638307680279) (lf 69825498701911) (lf 3211559) (lf 34638307680279))) (node (node (lf 3691175955) (lf 55531042021381) (lf 7047274537) (lf 1925283)) (node (lf 56628540203047) (lf 7315497029) (lf 60480388137008) (lf 139651399532616)) (node (lf 4228243495) (lf 52232641372183) (lf 563013732344234044) (lf 4228243495)) (node (lf 4094124083) (lf 140202833862871) (lf 3178821) (lf 4094124083)))) (node (node (node (lf 2617319431) (lf 516155) (lf 1859683) (lf 3211615)) (node (lf 2214813719) (lf 127008023060679) (lf 893035) (lf 13422362676)) (node (lf 468400752277372964) (lf 7449731087) (lf 2023603) (lf 138553498501216)) (node (lf 3288719377) (lf 6376087635) (lf 9445881521099734106302) (lf 3288719377))) (node (node (lf 40133315338247) (lf 140200551833775) (lf 9003056068993060733092) (lf 3309947)) (node (lf 15100813457) (lf 468418346611146760) (lf 110016824868412175078228012) (lf 126456051843126)) (node (lf 1433773) (lf 5436448841) (lf 7852564533) (lf 1433773)) (node (lf 3691405331) (lf 139103322218715) (lf 3326211) (lf 3691405331))) (node (node (lf 113809185431687) (lf 811075) (lf 9076843046387410583718) (lf 426019)) (node (lf 88255274378863047984037892) (lf 1925325) (lf 140203773452463) (lf 1597547)) (node (lf 11879686309) (lf 5839167571) (lf 114248139091603012690067514) (lf 11879686309)) (node (lf 34088551759894) (lf 8523620447) (lf 3162411) (lf 34088551759894))) (node (node (lf 5838659591) (lf 112163609419970) (lf 7047258153) (lf 100066832859176)) (node (lf 88859811084653856798556166) (lf 15906513101) (lf 958515) (lf 15435874388)) (node (lf 7449600047) (lf 51682885550102) (lf 9445872513900345131196) (lf 7449600047)) (node (lf 12819341499) (lf 1008928926708973774) (lf 3211591) (lf 12819341499)))) (node (node (node (lf 4765048839) (lf 8523341879) (lf 1876069) (lf 3309923)) (node (lf 6375612439) (lf 118211393151111) (lf 1941739) (lf 15301640244)) (node (lf 97318121824421) (lf 16040730831) (lf 1859795) (lf 15772450916)) (node (lf 3288670225) (lf 14698569883) (lf 9408965512754617893054) (lf 3288670225))) (node (node (lf 9740061023700435124228) (lf 4228358177) (lf 61029808365639) (lf 9664102416)) (node (lf 811043) (lf 8560226109437932765320) (lf 1067481769849749676) (lf 139650191573046)) (node (lf 1433763) (lf 6510223377) (lf 17114783975) (lf 1433763)) (node (lf 102266796662946) (lf 15101305037) (lf 3326217) (lf 102266796662946))) (node (node (lf 6493974569610265067656) (lf 1859779) (lf 7047274597) (lf 1597603)) (node (lf 125355869642914) (lf 1794243) (lf 1076488969238724782) (lf 13422461000)) (node (lf 15906218149) (lf 14698602707) (lf 17114816699) (lf 15906218149)) (node (lf 855784546461073558) (lf 69825364418639) (lf 3309867) (lf 855784546461073558))) (node (node (lf 14429642887) (lf 56630151028807) (lf 860201) (lf 11274977320)) (node (lf 100616656707719) (lf 13758931085) (lf 811091) (lf 17046683732)) (node (lf 16040468655) (lf 122609976533143) (lf 9445872510601273245884) (lf 16040468655)) (node (lf 4094124085) (lf 53332690051105) (lf 3162443) (lf 4094124085))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xdc22abc49d0aad 0x119c35b47378506 0x77c28b81e68e73 0x7a41bd83f683bf) (w 0x16220f3c523073a 0x1cee118837b8a9a 0xd9239ec35706e5 0x162239fc56909f6)) (q (w 0x14242bd474189f6 0xfd41c0457b8afe 0xf5c39d457f8a82 0x165c0c281e88e87) (w 0x83c1088147046e 0x142c21d47458af6 0x14842294435886a 0x13142c3443b8a2e))) (q (q (w 0x145428d85948e8f 0x1d2e27e81d28e93 0x140c1b9474d8b12 0x1d460d781d28e9f) (w 0xd5c1b3475380f2 0x1d5e2a083848eab 0xdd23acc54d0ad9 0xe223adc35700f2)) (q (w 0xa4c1c1c3830a2a 0x14442ba438987da 0x1d7e2ac85788ebb 0xca3b0c46709e1) (w 0x40422b47638532 0x115a3b2c2970a8a 0xa5c1c34767852e 0x1dae2a685848ed3)))) (q (q (q (w 0x16123b6c1af0391 0x1dc61b8876f89f6 0x161a1b5c52b06d5 0xa641c147738a9a) (w 0x1dde10f85888eeb 0x1d7a3bcc3ef0ee9 0x14b43b6475f8b42 0x5d40b881d08edb)) (q (w 0x1dee109824a82eb 0x1df61d184a70af9 0x70e0e584f70385 0xb3c2ef86190c0d) (w 0x3fc0f241cb826a 0xc4c18b877089ef 0xc5e14c800a8627 0x17823b8c21303c5))) (q (q (w 0xe1a2f0c1350b72 0x150c0f1477f8a1a 0x1e0e1ab83688f03 0xb0a3c2c5010855) (w 0x51a3c3c2c105e6 0x87c125478982ae 0x4042a384588f17 0x1e3e11a81468f1b)) (q (w 0x10aa18bc25b062d 0x30c09447918832 0x129c2bd47938182 0x1e0e29587828f2b) (w 0x16223bac3e90ee9 0x148c0f247978aa6 0x156c1d047998a2a 0x1e6e2a181e48743))))) (q (q (q (q (w 0x4d23cec50306d1 0x13142c545df8bbe 0x1e8628785748f3f 0x131422147458e8a) (w 0xdca3d2c4190f47 0x15240f247a78e82 0x1ea606180c50cb6 0x1b7435f807d0015)) (q (w 0xa7414a86e08f57 0x1ebe10f81d08f5b 0x92a3d8c0c9022d 0x1ed605687b3844a) (w 0x16ba3dbc5590b29 0x142ed87b98c62 0x10dc0af84c08f77 0x1ee430147bd8862))) (q (q (w 0x7123dcc2cf000a 0x18c430147bf835e 0x1f0e27c84288f83 0x10c23e2c3cf06e1) (w 0x7f412447c78972 0x1f260d781d08493 0x83e1078211028d 0x109a2dbc5b90b6d)) (q (w 0x1f2e1b285b989fe 0x45a3e6c1bd0a49 0x1f4623b87cf81a2 0x15a23e9c1bd028d) (w 0x87c3e447d58a9a 0x1f662ad85248faf 0x10aa3edc0c90391 0x71a3eec0d108f6)))) (q (q (q (w 0xcec20347df840e 0x1f8e0d0824a8fc3 0x9322afc55f028d 0x12c42b547e5840e) (w 0x1fa619f84048fcf 0x123f5c26706c9 0x15b22d7c5b10b5e 0x140c1b345b18a62)) (q (w 0x99c34f47ed8392 0x81c2d847ef8d2e 0x1ad413386ac8b63 0x1fce17785688fe3) (w 0x78a3fac18f0495 0x1fde06181050fa6 0x161a3fcc0fd028d 0x1eec09a47fb8426))) (q (q (w 0x81c27e81c68f77 0xac22d8c5310b62 0x176c09a47fd8676 0x1ffe109859e8bb7) (w 0xb3a400c4f9084d 0x11d415846038c06 0x1f42402c2671007 0xcfc32247d18342)) (q (w 0x12ec21946458676 0x202627e8588900f 0x16a62d585a90009 0x100a2afc4a50abd) (w 0x9841b245ab878e 0x203610e81d69017 0x15a2407c5590b2d 0xe12408c52f0952)))))) (q (q (q (q (q (w 0x6b40f14813878e 0x19c0298350902b 0x1f2240bc0b100be 0x82c2b54819843a) (w 0xc6c206481b8962 0x207e0538246903b 0x20861f182250b11 0x208e0e485010851)) (q (w 0x110a0c1c18300b5 0x1612412c37509fe 0x4ec11d4827898a 0x135c0a34829826e) (w 0x20b626284f09057 0x20be1af83e90701 0xda2418c2610871 0x106422248338a6a))) (q (q (w 0xbc01881e4906b 0x20e619284e0906f 0x20ee26784d10395 0x114a41ec3a30815) (w 0x94043483f883a 0x210e1f1873a9083 0x1052422c4f90885 0xd92423c3bd0692)) (q (w 0x2043d448498556 0x212e254856a8f53 0x111a426c33d056d 0x1d62427c4190506) (w 0x9ec22348518a4e 0x21561f1837a90a7 0x1b9a42bc4c308a1 0x42242cc48308de)))) (q (q (q (w 0x6060c081dd005a 0x1bda0eec5770e5d 0xa0c1ba485b898a 0x1e260bd878890bb) (w 0x1daa42fc02708ad 0x107422d4861898a 0x219622d849090c7 0x115a433c3e30e79)) (q (w 0x151422d48698a7e 0x21b617b841490d7 0xe0a2dbc5b70009 0xfbc1c1486f87d2) (w 0x21ce01e82b690e3 0x79243ac33d09e5 0x8dc3c74877820e 0x165c0c281e08f1f))) (q (q (w 0x21e62a18559046e 0xb0a416c33d1059 0xfbc3ab487b8536 0x21fe10981de90fb) (w 0x220e2c5888181c2 0x167a442c4c509dd 0x111a443c2130986 0x152c2be48898832)) (q (w 0x22362a688209117 0x215a3d4c1cd0f51 0x1f042f8485784f6 0x16723e0c273059e) (w 0x1c822cdc59b0a22 0x60a2cec6ed04ce 0x30c0c040298052 0x42e061810a8303))))) (q (q (q (q (w 0x13720c1c4a109c5 0x128426f44dd8942 0xa9e12d82a689bf 0xd82152c25b0549) (w 0x96413c436184ba 0x9de12c827684f3 0x43a084c0c30211 0x30c086410f8186)) (q (w 0x138625084e0821b 0x130225fc49f097d 0x30406e44c1893e 0x37e06080de81bb) (w 0x1e220dfc1f9037d 0x128441c41f98182 0x12de24b84b689c7 0x3e207ac0bb01e9))) (q (q (w 0x2ec07b40f98176 0x3de05e81ba8177 0xa320ddc25104e5 0x94c148427384a6) (w 0xa3e129828e851b 0x134a138c25104e1 0x126c20d42918932 0x35e05c80d68837)) (q (w 0x1eaa06cc0b901b1 0x14ec40344d38ce6 0x1eae231884e8f13 0x20323eec5370fb9) (w 0x14540f3480780f2 0x14562a387f683cf 0x20ea189c3df0625 0x11a441647f78932)))) (q (q (q (w 0x1d162ac8744901b 0x122dac5b50009 0x16cc00245ad8b5a 0x16ce2eb8134800b) (w 0x4d22ebc5d90269 0x178c07b41358bba 0x3de2f280f68bb3 0xb3a2eec5ff059d)) (q (w 0x181416745e38c02 0x17fe30382ce8bcb 0x106a167c609059d 0x188420d46018c3a) (w 0x181e30f841a8c0b 0x155a20dc61b0835 0x18dc2ab46098c72 0x16ce31985b28aaf))) (q (q (w 0x106a2eec6330bb9 0x18d42e3441b8c66 0x179e31a85e68b8f 0x175a2d6c6350b59) (w 0x18d42f145d78c6a 0x16f631885bc8bc7 0x17422e4c6310b91 0x18c42f845d18c62)) (q (w 0x17e631885f88be3 0x17ca300c6310c01 0x18ac00245f38c56 0x4d63158134800b) (w 0x17022f2c62b0bc9 0x18642fa45c18c32 0x17ee30c85fa8beb 0x16d2309c6190c25))))))) (q (q (q (q (q (q (w 0x18642ff45b58c32 0x17362f685cc8bff 0x17522e1c5ed0b85 0x17b42df45d58bda) (w 0x17b636c800a8b7f 0x2a16cc2d90015 0x964005425d84ba 0x186636b800a84b3)) (q (w 0x2a127c24f0015 0x97c005425b84b6 0xb4e169800a84bf 0x2a16fc2df0015) (w 0x1b3c005461b8cf6 0x187e360800a8c3b 0x2a310c6c50015 0x1b24005462b8dba))) (q (q (w 0x18ce355800a8c63 0x2a31ac6d30015 0x1a5400546378d9a 0x2e321800a8c73) (w 0xb8a321c65f05c5 0x19bc32140098012 0x17b633785ec85c7 0x18620dfc0c5037d)) (q (w 0x197412746198cda 0x97e063825e849f 0x181a302c0bf0c09 0x2fc20d4607817e) (w 0x2fe05f86008837 0x1872300c6550c35 0x198430f461b8cd2 0x187e33186208c3b)))) (q (q (q (w 0x18c2310c6730c55 0x196c319462b8cca 0x18ce33586348c63 0x18e231ac6670c6d) (w 0x18ec00546378cb2 0x145628a81de8017 0x72231cc5430e89 0x344411463b8a02)) (q (w 0x197e10e87528c87 0x1eea33dc7850389 0x33c34ac1b30362 0x212a355c1c3038e) (w 0x1e40e946c18a66 0x14bc42546c5843a 0x1b362a384568d93 0x220c41a46cf8202))) (q (q (w 0x5ec0d546d3898a 0x1b5e118875282f7 0x1e0236cc1af038d 0x89412346dd8f1e) (w 0x14ac29486f48e8b 0x53c17781ca8f0b 0x208e214842b092e 0x20b634b82830d41)) (q (w 0x20e61f083db0bfd 0x1bba41dc4c50d41 0x1afa425c72304ce 0x92a427c225043a) (w 0x11cc34f4883834a 0x224623986b4911f 0x224e239847d0dc9 0x1ab244ac4730de9))))) (q (q (q (q (w 0x1e439e4897843a 0x226e03e86369133 0x114a43ac47d10e9 0x14dc0e2489d8202) (w 0x1b0427e889f81a2 0x22860fe824c8d83 0x1ee61ad83590f71 0x101a451c33b056d)) (q (w 0x1e740e348a58672 0x39c07687ba914f 0x22a62ac85988f77 0x74a455c3d70805) (w 0x3ac22248ad8462 0x1e5a457c419098a 0xce416748b18796 0x12ac27648b38666))) (q (q (w 0x22de28d8386916b 0x13ca45cc0eb1069 0x100a3bec4070efa 0xf1c2ca48bb879a) (w 0x68412648bd8986 0x125c24c84ee917f 0x17fc31284b69183 0x22ee1d288ba8c4b)) (q (w 0x12fa461c5411151 0x4d42f443018602 0xeac4524135841a 0x17a60758446897f) (w 0x229611883d70b15 0xe1c1e3806d0e99 0xa4c2bf48c58702 0x232627e81d0918f)))) (q (q (q (w 0x132c2aa83ab0395 0x22c42c585890802 0x23361d183669197 0x126427648cf8afa) (w 0x22c04a48d1892e 0x2356254842691a7 0x125c24e856b0e59 0x23661ea840491af)) (q (w 0x12742b448db9166 0x237e0da850491bb 0x15b2470c2210495 0x15042cf48e38aa2) (w 0x1324073844491cb 0x5ac0b6858691cf 0x954128836491d3 0x5ac0b6858a91d7))) (q (q (w 0x5a446488e891db 0x177430548c982d6 0x23be24d84288c17 0x23c60b5816903ad) (w 0x15ba46ec49711b9 0x9b43e548f3829a 0x80447148f58966 0xb9c400856891c7)) (q (w 0x5a441a48f78966 0x106421448f982da 0x1ee247ec52911f7 0x23ac1b3836b04da) (w 0x23fe18a844291d7 0x84c0e84901861e 0x241620c84269207 0x241e24e84990b09)))))) (q (q (q (q (q (w 0x864484c5550b11 0x243617884269217 0x91a487c29708a1 0x23ba488c21303fa) (w 0x5342b548ef892e 0x85c1234913896a 0x1f0c48949158402 0x2430d47c3896a)) (q (w 0x23ce0a788f29227 0x46a48bc5a70b31 0x30412c491981c2 0x125c24d84269237) (w 0x247e2aa8586923b 0x1cfa490c0e103d1 0xe2a173c2e705d6 0x15b2491c59f0302))) (q (q (w 0x6642ef49258a9e 0x2431541998322 0x20c1c349278e12 0xd92494c5490532) (w 0x6d40e9492b86b2 0x24be13d8382925b 0x46a498c2970585 0x2448d40e581ca)) (q (w 0x214e429838a9237 0x13ba499c4c30b15 0x147c22b49358522 0xeb435e49378716) (w 0xeb425487ca9273 0x824126493b8a6a 0x1e1c13c82c0927b 0x1d3610f874c927f)))) (q (q (q (w 0x115c22881850211 0x250e0c484de9283 0x10124a2c8c30f6e 0x251e19782b1061e) (w 0x92a0c9c19311c1 0x23fa470c21d11e2 0x12cc21348ff84fe 0x2362259c52f04ca)) (q (w 0x24042024949865e 0x9ce00f82729203 0x252e10d80ef03a1 0x253618683090885) (w 0x9ec15849019202 0x25461f98380929f 0xa9a4a9c2070ad5 0xa92226c44d064a))) (q (q (w 0xc8e017832306fe 0x77a4aac4fb0e6d 0xd0c209495780da 0x256e2a1880e92b3) (w 0xaca43bc54710ed 0x129c21a42b384ce 0x217e012885e92bb 0x1a124afc0810709)) (q (w 0xcec202496188e6 0x2043cc838692c7 0x259e19f84f292cb 0x110a4b4c04704b9) (w 0x1a1a13fc4c704fe 0xafa4b5c67d08da 0x17bc0dd42bf865a 0x119c442496d8b52))))) (q (q (q (q (w 0x13342aa81ca92df 0xdc42c585890622 0x25ce19d840092e3 0x2b44bac3d10809) (w 0x1fae29a87ea92ef 0x16124bcc32709bd 0xc4c18c497b8996 0x2352189c4cb04fa)) (q (w 0x16e41b443198a5e 0x25f6133836a91ab 0x25fe20c845f0851 0x23ce10488f30499) (w 0xe5e1c7839706cd 0x1fa2360c2070d81 0x14ac1b447e98156 0x94412a86c31303))) (q (q (w 0x261605a840c9307 0x1b44c3c21d0ea1 0x135414a84509313 0xfb440e42958a7e) (w 0xfb41a1840c903b 0x26362a2890e9317 0x220a4c7c0a90f65 0x135422d4991843a)) (q (w 0x1da62a287689327 0x100a4cac3470825 0x67c1254997815a 0xe0401783849333) (w 0x267614f83829337 0x8744cfc0ad0495 0x268e059840e9343 0x26962ca89430b31)))) (q (q (q (w 0x71a4d3c3cf0e75 0x26ae0d789a98a66 0xa6c20e810310d1 0x21b6436857a90d3) (w 0x10324d6c0a91321 0x9d415e49af8692 0x1dca4d9c3491363 0x1dd400449b5898a)) (q (w 0x1fc4ce47758712 0xa644d98774933b 0x10da3bac04700fe 0xfa41d049b3883a) (w 0x26de10f82448743 0x22b23f3c2090fcd 0xcf427849b9835e 0xd7c4cd49bb834a))) (q (q (w 0x26fe0d084f0937b 0xaf24e0c2070389 0x1fc1c18047063a 0x271605682469387) (w 0x220a4e3c35f0709 0x2b420249c9815e 0x27361e883709397 0x4a24e7c0b3010d)) (q (w 0x11c04349d18202 0x13ca4eac07d13a7 0x167a4ebc57d094e 0x94c3d1477b8ef6) (w 0x4040f247a384ae 0x273e04089ce93b3 0x1524012802712c9 0x277616a83f893b7)))))))) (q (q (q (q (q (q (q (w 0x21a4efc3a30af9 0x29c04349e1809e 0xfbc2ca49e38496 0x279e056824c93cb) (w 0x187a4f4c207048d 0x9724f5c6fb0012 0x15141c183850546 0x27be0bf84e093db)) (q (w 0xdd24f8c54703c1 0x14fc22849f386ae 0xbc41c782ce93eb 0x1f362a387cc93ef) (w 0x9fa4fcc41d0d9d 0x81c25b427f88d2 0xd7c1d049fb81a2 0xd2400443a1876e))) (q (q (w 0x1e3c4ad49fd8686 0x5840fb814692b7 0x71a0b0c5790aea 0xd7c4a846958d2a) (w 0x2041c149518a82 0x27e624389f893ff 0x28060c5832b09bd 0x258a501c5ff0aad)) (q (w 0x8943d34a0587a2 0x2041c34a0787c6 0x13de04184f69413 0xdca505c3ef13fd) (w 0x20fa506c59f078e 0x14ac3aa483f820a 0x1dbe3b783728eab 0x15f2507c07903a9)))) (q (q (q (w 0x9341d184a703fa 0xcfc057840709e6 0x10744874a11834a 0x284e17782b0921f) (w 0xa924b9c3ad12e5 0x1b3c50ac453064a 0x202e1d1880a942f 0x162a50cc1fd0f29)) (q (w 0x2f40e44a1b844a 0x105205cc6570172 0x14b405c40bd863a 0x2b450240b98cae) (w 0x20fe2a3883e8caf 0x28161e3832d0809 0x222250ec27b0581 0x10743b2488988c2))) (q (q (w 0x21b61de886c8ecb 0x2fa303c2570c0d 0x95c30240bf84ae 0x95e12b841a8c0b) (w 0x13da20dc4611069 0x125c4fb44f78a92 0x1d96243876493ef 0x1e92457c46b115d)) (q (w 0x118447e445f88be 0x23f62a489648f4b 0x229a0c9c0a90325 0x125c31248a78a72) (w 0x1f2e29a87ca8c4b 0x251247ac53111e9 0x11cc18c49458a82 0x25960a889fa8633))))) (q (q (q (q (w 0x23da321c5370c85 0x14c417348f78a5e 0x1f0e0a587c285cf 0x24f2491c5411245) (w 0xf7c189493d8336 0x245e29f89168627 0x115622a851308b1 0x1b6222cc4651171)) (q (w 0xec447a46d98a5a 0x23d617488f69173 0x1f0a173c3b105cd 0xcc418947c38a5e) (w 0x23de068876c8627 0x27ee1d283ab059d 0x106406885370855 0x25ae42c896a943f))) (q (q (w 0x45a510c52d038d 0x3540e448f991f2 0x25b605c896c9447 0x752512c5a10f6d) (w 0x14e41b44a2781d6 0x7b40f781d09453 0x28b614184429457 0x1c7c4894a2f8832)) (q (w 0x2043d486dc9227 0x13d627a863a9463 0x18ee02280ff0251 0xe2a519c3a3080d) (w 0x75251ac54106be 0xd9251bc073036e 0xa423f9c3b10fe6 0x52c06c4a3982e6)))) (q (q (q (w 0xf5c1e8870c9477 0xf8c11887a6947b 0x128441547a780f2 0x28fe29f845b1057) (w 0x2906287850713b1 0x15f205ec0bd081d 0x5cc2784a438782 0x13ec4bd4a4582d2)) (q (w 0x13c40a7862492f7 0xc41c14a4789da 0x9c1c14a49805a 0x12b40e54a4b8046) (w 0x2e4215842905de 0x151414b882e949b 0x154c1ec8584905f 0x1d2e3a58586949f))) (q (q (w 0x100a528c5fd051d 0x1fda529c40505d2 0x2e446547f78172 0x1aae05c86aa9197) (w 0x208a3ddc0b90f75 0x2e42d448238172 0x1605c80048b53 0x1ee22d6c0b90b59)) (q (w 0x2e42db47b98172 0x16be05c85ae8b6f 0x177a2dac0b90b69 0x2e42f045df8172) (w 0x176e05c85da8bc3 0x175a2d9c0b90b65 0x2e447545d78172 0x72e05c81ca91d7)))))) (q (q (q (q (q (w 0x4d20ccc0b90331 0x2e44b841358172 0x2e605c869492e3 0x1a562da85d30175) (w 0x271252ac5e50c21 0x12144874a57844a 0xa1e1438446921f 0xdca02ac0550149)) (q (w 0x10ec0f2444780ee 0x404243845294b3 0x3443404a5b883a 0x1240934a5d8e06) (w 0x29862d485ba94bf 0x298e06b85b50b95 0x29960588049010d 0x3d62ed85d101e9))) (q (q (w 0x13c2533c3df0b15 0xe4c5014a698676 0x21a475c50511d6 0x2431a4a03808a) (w 0x16dc1674a6b8e2a 0x29be06881c894db 0x114a3d0c51d0f41 0x145e29085170912)) (q (w 0x1d8a3fcc0c30ff1 0x29c603f8a491496 0x132c2c2830b09d9 0xf7c13e837094e7) (w 0x14b406981c494eb 0x40c151845694ef 0x3ec3e94a798a8a 0x167a3e9c1df0dba)))) (q (q (q (w 0x98c5364a7b8f1e 0x27662a389d894fb 0x15ea53fc3ad132d 0x40422d4a818782) (w 0x129429d85769507 0x3842294a85893e 0x2a262a38a5a950f 0xa92545c3cf06f5)) (q (w 0x11f43754a8d804e 0x22762a3889c951f 0x4563e481150ed9 0x1284083883708b5) (w 0x17e41474a918946 0x2040f24a938c06 0x2a5e07581d0952b 0x2a5a54cc0eb0235))) (q (q (w 0x1f42f64a97835e 0x2a7605584069537 0xd0254fc3d70801 0xf3c1ef82eb0c16) (w 0x22143b784f1149e 0xf7e36a8495098a 0x72a305c92f0891 0x8c40eb476f8962)) (q (w 0x2a861fb859e925f 0x10ca528c5b714a1 0x344229871f0a0e 0x46c08e80e10192) (w 0x2a8e251849f0942 0x127c09e80dd0865 0x6bc5074aa58946 0x2aa61e3873a954f))))) (q (q (q (q (w 0xa92555c06d1159 0xb40844aad80fa 0x210601688408213 0x50409e84890351) (w 0x2ac61128244955f 0x6a2559c081010d 0x1dea55ac141027a 0x1e2c35d477b8a7e)) (q (w 0x1c242a284530202 0x128455a818f079e 0x1dec399478b8946 0x12840c784a50f16) (w 0x9ec402477b815a 0xf3c384854508b6 0x1e2e19d84a30942 0x1e2c399894f147d))) (q (q (w 0x1bac38f82670676 0x117455784870246 0x19bc09e86fb0ef6 0x1c5455a84a3028a) (w 0x200c13386fa8ef7 0x19bc09e8a3f04f6 0x1c7c09184a3028a 0x1bac55a833b090e)) (q (w 0x1bea3c5c715155e 0x133425685e113f6 0x100453484f30996 0xcec3c587331216) (w 0x2abc24386eb0e3e 0x63c36a849508ba 0x10063bd8715156a 0x1dee25184a11139)))) (q (q (q (w 0x1dec35d821f133d 0x1c540c784010e66 0x20240e8478b956a 0x3843e486a483a3) (w 0x14fc2cf84530426 0x10043bd86bb0f16 0x2ad425184a1094a 0x114c2838a428803)) (q (w 0x7f410380e10e5e 0x128425282450f92 0x1e2e0c784a3093e 0x87c399853f0b3d) (w 0x200e25084a50426 0x200c200878b0d49 0x2014196840c8f17 0x81c39783c10df6))) (q (q (w 0x116c13d86a5014e 0x48c20084a30942 0x1c7c1258aaf0dd6 0x2ad43c58245090e) (w 0x1cba3c5c803031e 0x1a9444ec2071486 0x7f43c58507129f 0x63c24f84a5048a)) (q (w 0xe123c5c8030802 0x20435d48038f32 0x7f444e4ab78f16 0x40455b8802913b) (w 0x2ad43c586bb0a8e 0x1a9444e8244956f 0x2a440ef850f0426 0x2abc55b82a5005e))))))) (q (q (q (q (q (q (w 0x151c080877b08b6 0x1294200878b0d76 0x128c24f82dd0942 0x1bea200cab5031e) (w 0x9ec1e3837106ae 0xa8c38484010f17 0x173c0a885d6913b 0x13e42a980bb149a)) (q (w 0x1ddc00d84cb099a 0x1d344db890b0b16 0x1b5424a821f03a2 0xf1c088843d031e) (w 0x1c7c294845d0802 0x258a548cab5090e 0xfbc38a8aaf815a 0x10041e38a910e66))) (q (q (w 0xfbc4d08714956f 0x74255cc401031e 0x2ae455dc733043e 0x114c0708401078e) (w 0x2adc2a284a10946 0x77c10989e2956f 0x1aec080877b024a 0xc8c44e82a5156e)) (q (w 0x100455a818f05ba 0x151c54141258dd6 0x1cca44ec4a30942 0x4f422a8a3f1522) (w 0x128c0a2866f0942 0x19be55a889d0d76 0x38409189f51575 0x128444e86bb0cde)))) (q (q (q (w 0x10041e38ab50946 0xa5c3c587088cdf 0x49633781250802 0x772200c20514ed) (w 0x127c25285a5136a 0x19be2c081250e4e 0x5544a6894b0395 0x13f427c855305d6)) (q (w 0x1d1c44284f1123e 0x1b5424a8467098a 0x87c0928727031e 0x253610386a48f17) (w 0x1e2e0c7878b136d 0x28b4221836f07bd 0x13143a3858b09f2 0x494393818f08ce))) (q (q (w 0x209414183de93c7 0x1c9c2628467031e 0x87435d43df824a 0x197c3524a3f8a86) (w 0x202c2be4a778d76 0x1bec29d83570862 0x12940fe82070e5e 0x1bea405c4a3093e)) (q (w 0x168a541c2610f06 0xcb42794a9187de 0x2b44804ab5831e 0x20d2480c1250e4e) (w 0x72c3dc84c901e2 0x3c61ac86d5092a 0x1ccc2d982230e8d 0x1c541d985a10c1e))))) (q (q (q (q (w 0xbc42bd80f11202 0xdac27d83590746 0x10ac21380d506d2 0x1184296849f092a) (w 0x7f409287270832 0x81c39781ff040a 0x13416240f18df6 0x50409e81ab069e)) (q (w 0x29341d287ec9203 0x1d8421284c70992 0x134162832d156a 0x12540a0813d0356) (w 0x1184296818f0daa 0x98409287270832 0x240438a82670dd6 0x3c413082670dd6))) (q (q (w 0x3c638f81ff0df6 0x128425283ef0b3d 0x13ec04e83728fdb 0x1cbc10386c9049a) (w 0x165c2cf85a1078e 0x129410982250e66 0x278a480c18f0942 0x168439981ab00ba)) (q (w 0x81c39783c10af6 0x4f4480824503fa 0x24060c7849f0282 0x2ad616780710b6d) (w 0x1284252854113c9 0x7fc10285e093cb 0x2ae628781e0956f 0xdea55dc04b0585)))) (q (q (q (w 0x2afe1e38abd844a 0xfda50fc267143d 0xfde17082dd0102 0x167a530ca610081) (w 0x1aec2a181df07ee 0xfec25084a5043a 0xfde05687f50426 0x2b062a783a90ad1)) (q (w 0x1aec0d6854303c1 0x91410986d9038e 0x1cbc29386a5040e 0xfdc38a818f0b42) (w 0x1aec2a185969587 0x81c12286d90426 0x2b160c784a1094a 0x2a1429d80930ae9))) (q (q (w 0x12943528ac50e5e 0x165a049cac3093e 0x12842528213147e 0x63c4a68244947f) (w 0x1a924a6cac3147e 0x7f42bb85071202 0x63c24f84a5048a 0x2b0c4f28709147e)) (q (w 0x24c38f83f70e2a 0x1cca049c94d0e5e 0x7721fbc0930f16 0x127c25281fd040e) (w 0x143c4a7866e83bb 0x24c399849f094a 0x8ec0f0466f83fa 0x50411282450cde)))))) (q (q (q (q (q (w 0x24c399818f028a 0x7861fb86bb0a92 0x255a1fbc52d0d49 0x1744f183df0426) (w 0x1ccc0a0813d0356 0xf7e0f087090126 0x1740f089e30e11 0x1ccc09e81410356)) (q (w 0xf7c35d821f0126 0x932049c0930e66 0x48408641e18152 0x47c2194025804a) (w 0x24c251849f0246 0xf7e2a185948243 0x10d2337c031054d 0xd9208fc123023e))) (q (q (w 0x9841e385a3107a 0x48408f88270a76 0x1c7c27c84ff065a 0x131441a844509e2) (w 0x127c0a0813d0352 0x1c9c04980e1031e 0x160437d852b024a 0x1e2e092872708ce)) (q (w 0x50409e81110351 0x1a2c541811e906b 0x47e24f8093106a 0x1c2412282130fd9) (w 0x14ec397811f040e 0x1a2c09086a50a0e 0x1e2c399818f106a 0x48c161411f8e3e)))) (q (q (q (w 0x4f40d581a9069e 0x222413d8141004a 0x24c07081250e4e 0x29244ff810e804b) (w 0x1bac141870907de 0x47c444827b004a 0x1c9c04980e10282 0x963c58733024a)) (q (w 0x50409e81230351 0x9438a410f8126 0x47e1d685b0804b 0x2a920d4c0250df6) (w 0x6a4397853b0242 0x72a087c10f0d4a 0x43c07841218992 0x48c012818f13ce))) (q (q (w 0x3840c787cf0d16 0x43c38f84610126 0x9635281250e4e 0x72a049c54d0ad5) (w 0x912078c4ad0956 0x6c40e2410f83fa 0x3b41458888824b 0x6ae10c891e8353)) (q (w 0x1032145c3970395 0x3a42d744ab869e 0x684122478b8bb6 0x1fb62a087ec906b) (w 0x20f62a7838f0ad1 0x24062a882030ad5 0x28fa4a6c2050d49 0xbac25b494f8b42))))) (q (q (q (q (w 0x278e087857c92af 0xc624f2c14d0395 0x91218cc41904ce 0x9843c14a3f8336) (w 0x12942d083de9493 0x99415843df8942 0x2a0e1d5840684cb 0x7fc542c1950395)) (q (w 0x14ec21c4aa5840a 0x173a561c4a3093e 0xba42794ac58bae 0x15a417484ec958f) (w 0xc3c1584569895e 0x2b1405d4ac98616 0x177a565c4cd158b 0x43a10cc2230432))) (q (q (w 0x21143a3410f8342 0xd5c3f94845898a 0x21c52585ec8fe7 0x1c9c2a3845a959b) (w 0x193c345819f101a 0x1bac0138043008a 0x17b44ea80871082 0x203654d84a30942)) (q (w 0x2dc32781a50f65 0x15543a349d5814e 0x1aec36b86a4959f 0x203638a89d5101a) (w 0x275404389db0bd9 0x2b2c2c549d58102 0x1c7c13d83c708be 0x143429d88c5070a)))) (q (q (q (w 0x25340ff8a430a0e 0x129408886d903fa 0x6c036849f092a 0x1f5c0d7821f03a6) (w 0x2b0c24948c58d4a 0x151422d829704ee 0x45439380dd1546 0x23143458a970342)) (q (w 0x128c16b84a1027a 0x1aec10f87d701c2 0x203438486a513aa 0x103a08ac7150e5e) (w 0x2cc55f880d8b46 0x1d641d185610b02 0x1c54352852d040e 0x21042f64115822a))) (q (q (w 0x27c123475983be 0x197c35d48c58146 0x127c0fe8a80929b 0x13c40f808693ab) (w 0x227439382830dd6 0x9ec4ea88350d16 0x1cf41ab806d06e2 0x253c1ef83c70df6)) (q (w 0x27450643df8b42 0x1294122824d0426 0x68437d83570942 0x2a4123481f840e) (w 0x1d6453282130c9e 0x1a2c10380b31536 0x150c1ef872f103e 0x1ccc38a894d0d4a))))))))) (q (q (q (q (q (q (q (q (w 0x2b321efc6a5022a 0x8e41f780810166 0x193e3f681450282 0x1c223acc2071069) (w 0x45439983df0c9e 0xf7e23f81158e2a 0x71a327c4670229 0x14b4239871f1016)) (q (w 0x1dec35d86a5035e 0xf7c345864f0e4e 0x2a3a1efc11508ba 0x1c9c1ef8709131a) (w 0x128408a845d0c9e 0x13e422241158946 0x193e262882707bf 0x294c38ac30d0395))) (q (q (w 0x162c458820511da 0x295c3da80ad12ee 0x1b5424a890b044a 0x1a9408a8733079e) (w 0x1fb6283845a8f6b 0x128425282131541 0xdb42a182e105ba 0xb7608a83fb0f6a)) (q (w 0x1bea170c0ad0fc5 0x6540ff81cb1176 0x91c5298333029a 0x125405689770496) (w 0x1a9416e83d10daa 0x1d3c36242dd822a 0x29da3dac3d100f2 0x271408a42dd85ba)))) (q (q (q (w 0x45c0d689208fc7 0x6844f3480b838a 0x22760d681c6903f 0x152404083f703c6) (w 0x84c35282dd0e12 0x8743f143f78fc6 0x7121fbc3f70d76 0x6bc12287c90226)) (q (w 0x1c9c1bf845a8fc7 0x1ccc07585410b3e 0x1b40848aab03aa 0x128c0a084a1094a) (w 0x233a084c6bb0d16 0x127c252850d06aa 0x128610e8a96893f 0x24a43b486bb0e4e))) (q (q (w 0x99c27a87dc8947 0x2b0c38f84a581a2 0x127c25186eb04ee 0xb5c09e80dd0bda) (w 0x1c2434586fb0a5a 0x81c39781fd05ba 0x42209ec6a507ee 0x20411c86bb035e)) (q (w 0x1c240a28141027a 0x772084c6a505ba 0xe1c28385410b4a 0x4f608a83fb0532) (w 0x13dc09381ad0fb5 0x114296802501fe 0xcbc52285da8283 0xeac1ad87b90b5e))))) (q (q (q (q (w 0x99c4be8a2306d2 0x1db40648ac30e3e 0x1aec10e81af0f92 0x4f437582770282) (w 0xb5c24f85ed0026 0xb7438486d5092a 0x7fc102852d03fa 0x45437d82070e5e)) (q (w 0x45608486a507ee 0x1b404089870d75 0xb7438486a5022a 0x49c02285ec822b) (w 0x96012876d0192 0x1c9a057c0af1331 0x45422e877b08ce 0x38401241158212))) (q (q (w 0x1aec352821d0f92 0x177a012c109022a 0x46a084c5ff019a 0x4561478019003e) (w 0x4f618a830b09e1 0x299a0a0c5a11151 0x7bc12241458432 0xd920eec0f703e6)) (q (w 0x141216bc26d121a 0x4ce24e81330bb2 0xeca16ec3930a09 0xeca197c5e50c22) (w 0xea449243f78592 0xe9430144958a56 0xdc452984030612 0x29b224fc357080a)))) (q (q (q (w 0x3ac22c8a370932 0x3de0f980f68947 0x46408e816901f1 0x13de00f811883e7) (w 0x17662be854b0b09 0x3e22f2c5510ad5 0x28ec06c811b025e 0x155c28245ed83e6)) (q (w 0x173c2e585ec8aaf 0x46a345c5ad0b6a 0x13ca352c1191476 0x150c39546bb834a) (w 0x70a36ac1e50a8e 0xcba375c20501a6 0x6840ee46fb9306 0x1064282806b0b6a))) (q (q (w 0x836106824483bb 0x3e4098812f02de 0x7cc020819f022e 0x179c2ea85bf0846) (w 0x1ac2fb85fd0a0a 0x260c0ee8a51051e 0x832098c371003a 0x6d40cc8117019a)) (q (w 0x10640758505039e 0x1cc2da8a510bd6 0xdc400e89830262 0x14ac16483930752) (w 0x99c137873d06ae 0xbb44c18ab48263 0xda4137801d06ce 0x26fa0e7c52b06ae)))))) (q (q (q (q (q (w 0x4c40e783110612 0x1cf4295836706d2 0x2942098c35706e2 0x1ac00281330946) (w 0xb2c166849b0a0a 0x9bc1338131093a 0xd9c1b482ed1306 0xd5c1b8801d0a56)) (q (w 0x17442f640058e7a 0x4c62ee86030b8a 0x25b2099c1a10239 0x17542f641cf80e2) (w 0x77612b86050b8a 0x4c2106c93308a9 0x1ac0ee85050726 0xbb40e741318d16))) (q (q (w 0x8042f241cf803a 0x3c008813283bb 0xab414181308267 0x14ac09981cf04fa) (w 0x4c600e82ed06ae 0x73e134827d14d9 0xda44c188990261 0xd5c1b8852b06ce)) (q (w 0x2302002c0050e7a 0x1600281318342 0x39e14480e70395 0x1412165c30912ed) (w 0x22043cf42cd83e2 0x41c22b44a38c9e 0x127424d85048bab 0xc2418884ec8bcf)))) (q (q (q (w 0x32c10281c28bd7 0x1a2e0a7811c8c9f 0x162c2a98311065d 0x13342c547098b12) (w 0xab414181f28e3f 0x1cbe11489088e4f 0x161407b83110bfd 0x3de48384fd1012)) (q (w 0x176c07385d103e5 0x88412241f38232 0x7042ed81990e67 0x181c1c985050362) (w 0x16d44b68283039e 0xd5c06780d10b5e 0x70600e82ed1306 0x64c3938a610239))) (q (q (w 0x16d42ed85cf0332 0x744c185af0b5a 0xb241ca80548e4f 0x8f412181f30b82) (w 0x4740b48199033e 0x6c4393800f0232 0x193c0e081c90386 0xda400e82ed1306)) (q (w 0xd5c1b8852b06ce 0x9f40dd40558e7a 0x183c30885dd0be6 0x181a08cc2ed0766) (w 0x9f414181c18bfe 0x17bc144825683e7 0x14140f981bb0f82 0x46617681190aca))))) (q (q (q (q (w 0x9f40f985ff0aad 0x1cf4038805484af 0x2f2002c0050262 0x150c0f440558166) (w 0xec41d48602872b 0x15961e086e28aaf 0x176a092c2030249 0xfda2e0c2170442)) (q (w 0x5c405242c7858e 0xbb44b640a582de 0x18220b8c36706d2 0x1db20f8c39303e2) (w 0x226400243f7819e 0x95c16681c6800b 0xd5c0f981cf0366 0xd5c1d283ab06d2))) (q (q (w 0x98c14281ce83e7 0xdd400c84f684af 0xff419742cd80ee 0x193c176862509e6) (w 0x14ac1b38369072e 0xff60d0813d0262 0x2b1a27bc2ef09e5 0x4f41c7832f05e2)) (q (w 0x22cc27b82ce8bbb 0x260c1ab83fc89ef 0x1dc1ba43fd800a 0x18261e0840e8be7) (w 0x27dc307c1b30b6d 0xda432181c904de 0xd5c1f080d106ce 0x184606882cd1306)))) (q (q (q (w 0x141ab852b07fa 0x10de29d843687fb 0x16dc0c8813d059d 0x70c067864f0d56) (w 0x3920c8c1c70366 0x17fc0e580390332 0xc544df40e58f82 0x6c40c880e50616)) (q (w 0x70c0e388d7019e 0xec42b082070c9e 0x14ac1b38369072e 0x932072c3571306) (w 0x6460d082450142 0x18441fe80e50009 0x39600283570a56 0x17b21fec0eb0891))) (q (q (w 0x1ac1ba885d055a 0x1bea156c1bb0b6e 0xda4176839707a2 0xf841ab852b06ce) (w 0x39435145ed800a 0xbb419745ed8bda 0x17ce14285f28c23 0x172a355c0010f82)) (q (w 0xad435281bb0bea 0xc2c1ba80150036 0xdd20ddc001061e 0xa1401c86a50036) (w 0x6ec2ff87c10b96 0x18441b340018002 0xf840008a6c8377 0x73c549428587b6))))))) (q (q (q (q (q (q (w 0x1b141ba80eb036e 0xd5c03c83e1100e 0xe5c40380e90262 0x14ac1b3836905da) (w 0x68427941b786ae 0x17d63d88438839f 0x18e20a3c025028d 0x9428a4639804a)) (q (w 0x83e012820e8a2b 0x7e2352c0250f79 0x943c741f9804a 0x1b7601286dc8df7) (w 0x1dd2004c0250011 0x940b04727804a 0x1dd6012895a82c3 0x28c23bdc02513f9))) (q (q (w 0x9448d478f804a 0x1ef60128a7a8f63 0x1f4a3e0c0250ff1 0x5b41484025804a) (w 0x3660a980d88523 0x45a3e9c3d10009 0x154446f40d981b2 0x1f761d687548fb7)) (q (w 0x17c4156811906e9 0xb3c2e585d300e2 0xf8441c82850c06 0x3940c889830002) (w 0x1f74002839706d2 0xd5c29583670762 0x14ac09983688003 0x394351800106ae)))) (q (q (q (w 0x46610d85de8003 0x144c181b70001 0x39c47c40018bda 0x12d428281b90bbe) (w 0x4ce20c84290ac6 0x6640c980410235 0x180c2ff81cb0b7a 0x7744c18a9301ce)) (q (w 0x2a4c09980cd084a 0x260c2ff807106ea 0xd5c1f08003071e 0x1d5445c80050a56) (w 0x106000826704de 0x109408a81dd0331 0x1dc0d482cd06ea 0x180c2ff85f90b5e))) (q (q (w 0x9bc133804107c2 0x22e44c1852b06ae 0x143aa838f0002 0x1a8c295835706d2) (w 0xf6c549404181ca 0x4ce11381ca81cf 0x39a0c8c5010d89 0x28dc1ba80eb061e)) (q (w 0x260c1ab800300e6 0xf841ed86028007 0x4ca073c26d1306 0xc3c08a816b07b6) (w 0x6a41ba81d7019a 0x16bc03d80e9059a 0x9bc00180e70bf2 0x1fac1b2826d1306))))) (q (q (q (q (w 0xe00083570a56 0x130c205832d137d 0x1aa42d08543144a 0x39434e86a70d22) (w 0xe8c3e98041078e 0x141f180050eaa 0xcbc0c882d680f7 0x44c1852b06ae)) (q (w 0xe3c03d87d30082 0x243194001800a 0x1ec00180048083 0xc1f080008007) (w 0xaea000c131000a 0x2431b40038912 0x1ee1b68a3c800b 0x712072c2070add))) (q (q (w 0x121c4d940e789fa 0x7fc10285de822b 0x6a61a084f28323 0x1a0c2d080b30c11) (w 0x2dc4c8863e836f 0x159c27741b9814e 0x8242ef4227848a 0xec441c82470326)) (q (w 0x874441864a850b 0xa12156c0a70162 0x23c411342858152 0x41418a390176) (w 0x7c3aa85570ba2 0x1684207422793e6 0xb3603689f28577 0x18b410e8227100d)))) (q (q (q (w 0xd5c1ba830f0bfe 0x89e3aa83b1071e 0xd3c0da82850c7d 0x103434b821d0d8a) (w 0xe8c1e3806d044e 0xeb434e80b30d26 0x18dc02280870eaa 0x1a7405980010cea)) (q (w 0x1a72113c755075a 0x6e4207428587a2 0x89c35382850b42 0x6e63aa83a3078e) (w 0x89e13d89f91059 0x2cc44d8a030c6d 0xa1634880010cea 0x6e61e8869d0372))) (q (q (w 0x4ca1a0c2170395 0x1d4c36c822d0416 0x8b621286aa8267 0x6cc008856b0b5e) (w 0xda40e381c309fa 0xec41c783570aae 0x1d541d682070d96 0xdd61f0852b0372)) (q (w 0x6cc0e381ff11d5 0xda413784190b5e 0xcbc176878287b7 0x1d544c1838f07c2) (w 0x35a1bac3d106ea 0x8b42db44b58b8a 0x13f40d980110ad6 0xb3c1b481c70386)))))) (q (q (q (q (q (w 0xd5c1d8820707c2 0x6e44c1838f0a56 0x9a430741b98eaa 0xd5c2f98369038e) (w 0x260c1f082cf0a56 0xcbc1768368845b 0xd5c0dc83e10aaf 0x260c1fd838f0a56)) (q (w 0x4ca0dcc75506ea 0xec44c1838f07c2 0xdd60dc86a88267 0x1bbc02784d3010d) (w 0x158e4fc872a89a7 0x81c059822d09a5 0x4347838f06ea 0x1d541d687190762))) (q (q (w 0x4cc354422d8372 0x4ce0dc8755045a 0x155a03dc1b900f5 0xe3c29583570db6) (w 0x1d540dc813300f6 0x99c0f9407b87c2 0xc942ca41338a56 0x9637d80248373)) (q (w 0x16dc21181f10a09 0xd5c0998a2883e3 0x288c0f84133875a 0x7c61b481c9038e) (w 0x16bc25d826f0d3d 0x2b4038857d093e 0x18dc07f81e50a1e 0x150c012821106d2)))) (q (q (q (w 0x260c29586910cb2 0xd5c1b8801d00da 0x1e435386750ab2 0xeb41d1873d0002) (w 0x11120f9c07b132e 0x72c04480a50992 0x13d40e181b1040a 0x170c1b480110392)) (q (w 0xc2445985af1526 0x2b44bb8071093e 0x14ac1b8801d1306 0xeac1d2873d06ae) (w 0x1cf400e8133132e 0x265c0f9835706e2 0x196a044c98300f6 0x29606280c30f36))) (q (q (w 0x1e404482850d39 0x5c2099c07b0e7a 0x27e438741f38022 0xa0c133822d8e22) (w 0x10940b842858dc6 0x6cc00882570ad6 0x71c0e1836909fa 0x81c24a852b06ae)) (q (w 0xdd600e86cb02e3 0xd9c0e481f103e5 0x8442be41f386d2 0x1c3c29d83e18976) (w 0x111426485db07b6 0x79438880e10512 0x6b428081b113b2 0x156436582a903e6))))) (q (q (q (q (w 0x199c01281490a86 0xbb41d186b300da 0x1c5c1b3836900e2 0xd5c1b8801d06ea) (w 0x1cf429580010d06 0xa1403d81330112 0x1a0c29586b306d2 0xd5c1b8827b0002)) (q (w 0x26ea142c08900f6 0x1e414243758986 0x1ca2142c07b0e7a 0x5c2211c59d13f2) (w 0x83a0b8c01d1306 0x10743af845701fa 0x14fc1e0853b090e 0x127e004860081fb))) (q (q (w 0x6dc33e83f1108e 0x18a414841b78b42 0xaac2d684ed09e6 0xe340db828304d2) (w 0x18e425385eb065e 0xe8c00e806d1306 0x14ac1b4836705da 0x434685a10caa)) (q (w 0x1cf41ab837102e2 0xa14044813300f6 0x2cc000867700e2 0x6de142807b0e7a) (w 0x234a148c9e10dd9 0xaec108816307d6 0x6b40f182350c72 0x16844c1807103e6)))) (q (q (q (w 0x1ab405280250a86 0xd9c1d1829113c2 0x1af2148c06d06ae 0x3f435b44238846) (w 0x1c6a07ec65b0fe2 0x21e44ec81610a76 0x15642a181e3014a 0x181c28281ad01fa)) (q (w 0x108c2d080710b6a 0x99c134832f0726 0xa44154828304fa 0x7413d806d1306) (w 0xda41b382ed0746 0x5c405981b706ae 0xa1403d873d06e2 0x14ac09983570112))) (q (q (w 0x441028a628113 0x1cc3b681c703e2 0xd9c1b48089035e 0x1cf41b8801d02e2) (w 0x14ac1ab81331306 0x1bba044c07b0002 0x158c42540a593c2 0x3f613d82a90506)) (q (w 0x92a052c0b30149 0x25da099c21b032a 0xf6c391848b057e 0x9ec36d82890c06) (w 0xda41768261003a 0x14ac1b383a50dde 0x148436741b786ae 0x6da0f8c48913b2)))))))) (q (q (q (q (q (q (q (w 0x7c4395804f14fe 0xdc413d86ef0d7e 0x1aa439e806d06ae 0x224000868f00f6) (w 0x6dc0528718836f 0x1cf403680010d1e 0x7ca052c08900f6 0x6bc03981c7040e)) (q (w 0x7436d852b014a 0x1aa439e835706e2 0x1cd2039c07b0112 0x1db40b880c9086e) (w 0x1cac35f8487083a 0xaa414180fd1096 0xdc41b4826100e6 0x22434786a90e7a))) (q (q (w 0x4295835700f6 0x1b3a03dc3e300e7 0x219a044c6330912 0x9a453e40a580f2) (w 0x97c044861c81fb 0x6de26685868113 0x1c220f9c88d00e5 0x1ac07b427d844a)) (q (w 0xea4549843f0a0a 0x1dac3f983110eaa 0xdc400e82530a9a 0x1cc39e852b06ae) (w 0x209c2a9832e80d7 0x138c52d40f78512 0x1fba142c54713f2 0xcb45234227844e)))) (q (q (q (w 0x20ec15e86d3149e 0x7c4350804f0d26 0x984154806b05da 0x9ec0f886a10512) (w 0x89c3aa873d00da 0x19d4348835706e2 0x1cc03d87830002 0x912035c0730f4e)) (q (w 0x1334277422791d2 0x3144ec866a8523 0xbb4128827c857f 0xd5c1b883fb0727) (w 0x1e0c0f9807b00e6 0xdc41c9807287b7 0xaac4bb807b06ae 0xaae03d835706e2))) (q (q (w 0x95a1c9c4050e21 0xa0c11683a500e2 0xf6c3c1825104ce 0x1cf41ab837104f6) (w 0x1fdc2c5422d80f6 0x81452b44238432 0x94419785ff0846 0x154c410442385da)) (q (w 0xa261448422886f 0x77c11f81010725 0x162c27e8213038e 0x2a4c18483110b0a) (w 0x14ac48584370512 0x7403682ed04a2 0xd5c39e8371045a 0x7cc03d806b00e6))))) (q (q (q (q (w 0x2a4a116c3db0f06 0x1e0a144c2890596 0x1ada155c1f30556 0x9ec160848901ee) (w 0x1cc1ab83fb06e2 0x94413081f300f6 0x1ab4027878305da 0xa2207bc22d0556)) (q (w 0xe9417682511216 0x1cf41b88289803a 0xd5c15580f70d66 0x7cc03d806b00e6) (w 0x3de3aa822d0f06 0x5c44c082ed04f9 0xdc433c806b00e6 0xfec03d873d06ae))) (q (q (w 0x14ac1b380f70002 0x54406b417186ae 0x173406bc1c9038e 0x99c12b89fb0366) (w 0x14ac1ab8a7504d2 0xeb43c18289074a 0x1cf41b8867900e6 0xd5c0b8868300f6)) (q (w 0xd9c00080f700d6 0xac203dc3570a56 0x1b5c03940f785d2 0x1c92035c07b00d6) (w 0x12640708101088a 0x1b40f280738936 0x403586890e7a 0x1ee351806a8003)))) (q (q (q (w 0x5c624e849712a5 0xcb439885a10815 0x126424b84ed07c6 0xe8c1e88713078e) (w 0x1ec0b8872d0eaa 0x1cc20b8c06b0a56 0x5c42c280010a86 0x6bc35c81ad0932)) (q (w 0x14ac1ab849d0a0a 0x6035807b0936 0x114a035ca1508ad 0x8dc0b0407b89c6) (w 0x77c0c484e282e3 0x4040f889d90a2e 0x7ce06d878883e3 0xa42116c3d1132d))) (q (q (w 0x3bc222425791d2 0x12bc3b7427d8992 0xaae05b863e8513 0x13ba174c4f91499) (w 0x1a92184c4f3061a 0x624107439384ee 0x135429f8a2487b7 0xedc1de80048847)) (q (w 0x89e1118226886f 0x115221fc1950521 0x9844ae44d38986 0xa9626a82a489eb) (w 0x96a28bc011114d 0xea40e54557906e 0x34c0e543a98762 0x134e13d84d28ac7)))))) (q (q (q (q (q (w 0x27c40de882b0875 0x159e24588688877 0x5120ddc1bb06d1 0x18441d984cb0c26) (w 0x16760d28966828b 0x1d7a08cc2150231 0x1e7a2d6c3c1041e 0x98408a45bd844a)) (q (w 0xcdc19745c38192 0x165c19388a88b8b 0x94407e45cb8ab2 0x70c50c864281fb) (w 0x133426582e88b9b 0xba6485858b0b12 0x25822e9c02d08ad 0x11fc33e45ed88fe))) (q (q (w 0x17ce23f86868be3 0x19522fcc47f0d1d 0x11cc387460788fe 0x198402787928c13) (w 0x18a626b84528c1f 0x1a22316c47f0ce9 0x119c000463988fe 0x196e30786548c87)) (q (w 0x115a330c17f107d 0x2430e407b80f6 0x1b4e233871a8d57 0x170e3c185c30ed9) (w 0x14fc0a387c10c51 0x1b6e13a87c68c53 0x23ea384c54714b1 0xeec2be446588ca)))) (q (q (q (w 0x384269455b8ab6 0x1dbe1e0875e8ea7 0x8443ba84d7041d 0x1e4e26f880e8eeb) (w 0x15d23cdc5b50321 0x18923e0c4b90786 0x172c3c947c785d6 0x1e4e25381ce8b97)) (q (w 0x15ea3e9c7c7137d 0x1f761078147097a 0x20fa3f9c1950321 0x131c09047f789ae) (w 0xd2c02983048243 0x1fe625c82750786 0xd82415c0cb0389 0x6f43e681fb073e))) (q (q (w 0xe7e01c811a83f7 0x28d2416c53b0edd 0x1514487483787e6 0x1f5629387d4908f) (w 0x12aa098c47f0261 0x14ec3e044ab816e 0x95612a87b88f83 0x2a623dcc5371445)) (q (w 0x150c3de484b88de 0x219e23d8a1e8f7b 0x200a434c545126d 0x14cc40d48038a92) (w 0x21e629989529037 0x2a4a072c53301c9 0x944308425384a6 0xa2624b82888c23))))) (q (q (q (q (w 0x482078c49701e1 0x149c2b641218932 0x10ae29a842a9103 0x13da16bc53505ad) (w 0x23042ee425184a2 0x17764778a4c89ef 0x94244cc463145d 0x99c41942519182)) (q (w 0x22e618d84509067 0x2306288851d03d1 0x45a467c15509dd 0x215c2c548d388d6) (w 0x116c19187bc90af 0x41426b848503d2 0x10740fd81470fee 0x17820fdc6fb0a86))) (q (q (w 0x7ea46bc19b032a 0x11f42f841fb837a 0xd5c16587c48be3 0xeac1d282528597) (w 0xd5c1b9801d0eaa 0xd5c1e787c50596 0x7443a9858a84a7 0x9da165c3cf0f8a)) (q (w 0x51a15cc2b905e6 0x156c3d841fb83f6 0x7ec25d87890862 0x156420e853b041e) (w 0x181c1b682950fee 0x11742f8841d0db6 0x119c2f985ed0a76 0x241c12941fb8002)))) (q (q (q (w 0x11fc33b4253879e 0x115c0708806879f 0x422e89f304f6 0xb2a2adc53f00f2) (w 0x14840f142cb843e 0x197c1e747538a26 0x7ee000862d03f6 0x62413d82cd0a29)) (q (w 0x151c082883f08ae 0xb3620e800108ba 0x8941f1885706e1 0x17e422e83570a8e) (w 0x119c2f9841d03f6 0xf3a3aac0010bda 0x7ec2fc8755014a 0xb2c34e41fb8002))) (q (q (w 0x11cc36942cb8d22 0x4ac0ab80de8bf3 0x224c027845d13a2 0x7ec00085f90202) (w 0x27cc1308a1c81bf 0x1b4e000845d0f06 0x13c06f889100f2 0x37e0fd80011126)) (q (w 0x27c429081bd0c51 0xa12314c1010df6 0xd5c4e647558312 0x37c0fd89f904f6) (w 0x119c129872a8f13 0x923d8c00108fa 0xf4439e806d07c2 0x37c29d87b10ab2))))))) (q (q (q (q (q (q (w 0x422e847d0c1e 0xd5c1b383a303f6 0x119c35043e18a56 0xf863c483e08f63) (w 0xa1403682bf0c51 0x422e82cd13e6 0x7cc4fc827b087a 0x37c000845d083a)) (q (w 0x119c388428583f6 0xafe000828507c2 0x18c2166c7b50d21 0x94c35f83e18ace) (w 0x7ec21e847d0d5a 0x71a129c00101be 0x1ed4129462983fe 0x159c31b4253857e))) (q (q (w 0xb2c23e86a90d2e 0x37c0fd82bf06ae 0x1aca165c00108ba 0xafc16582530cbe) (w 0x1ec432f873884a7 0x415f82530597 0x1b405989e084a7 0x119c373804f0da6)) (q (w 0xa1423e825303f6 0x17ec14742858002 0xdc4404801d0432 0x51416483d90e7a) (w 0x7f4102875f0d7e 0x11f406481c30392 0x1ae41d182ed022a 0x1e0c2e1836704c2)))) (q (q (q (w 0x7ec00083570ac2 0x14ac4c1825307f6 0x37c29d8285087a 0x2942ad86a8803b) (w 0x37c20e801d0d22 0x1b44dc401d850a 0x400e82ca814b 0x119c373401d850a)) (q (w 0x51606885cc81bf 0x1bac0e180d50171 0x5c07c41fb8a6e 0x71c109881481f3) (w 0x1fcc1254253848e 0x33c2da4285848e 0xef44f5428f8322 0x133414742bf876e))) (q (q (w 0x91427e858b0392 0x1c404e882107c6 0x68429687b300ee 0x4042a38a16851f) (w 0x97c12d86ce8593 0x156e3aa8a888597 0x9922b3c19103f5 0xdbc1ec85ff066e)) (q (w 0x7f412189d684cb 0xf660d881c686df 0x13b22e1c53714dd 0x67c08e45cd88fa) (w 0xdce1ae83728bf7 0x1b3e11780e30f91 0x16243a0855312e1 0x11f41b7823f066e))))) (q (q (q (q (w 0x1bae0368a068da7 0x1cf60d081a50c79 0x220bdc82902f5 0x10323aac2f3063e) (w 0x1b4c3fa47898166 0x3245038265024e 0x129c21f81c90ace 0x84c2be8013008a)) (q (w 0x77c0d6851d0c3e 0x14b437c898313b2 0x40400e820503fa 0x156c37a831308fa) (w 0x29040f881df0dbe 0x7437f86eb0202 0x260c1478a068393 0x1bfc1e081c90cfe))) (q (q (w 0x74379801d0df2 0x7c644e89d88393 0x7c433f81a11561 0x1a64375852d0392) (w 0x1aba0e4c01d0dfe 0x7437f81c90f4e 0x7c625388308393 0x8e2132c1af144d)) (q (w 0x37a147c1370276 0xc7c22840df88fa 0x108e1f884228ab7 0x1e4362850310b9) (w 0x15d425c89ea80f3 0x1194089841a8acf 0x2743a741138a52 0xed652a83b48837)))) (q (q (q (w 0x9ae01d826b1145 0x1242232c9070e61 0x32421c8435083a 0x13cc08e8261094e) (w 0xaa40d1803d10e6 0x110406781168da7 0x1bae2628a4e822f 0x3040618a5f0015)) (q (w 0xbc41da47c5800e 0x1fd623e86ee8fe7 0x10c2403c47d0d59 0x2552179c2f705e6) (w 0x25ba40ac82107c6 0x6c431448218336 0x73c212811c8c53 0x20a619d81a11146))) (q (q (w 0x19da174c79705d1 0x712418c68f043e 0x173c06a85d703fe 0x100429b80bb0d2a) (w 0x113c19284de81ab 0x146c460838b030a 0x14de2a185990b36 0x20fe23a82671275)) (q (w 0xe0242bc0810ed1 0x1d9438e487387de 0x18e423e84730dd2 0x7cc37d88c28c73) (w 0x1a8c43c872d0b42 0x19b424b841d090e 0x115a0f9c3ef093a 0x234244ec2970912)))))) (q (q (q (q (q (w 0x99c21548c18676 0x237e068847b0857 0x234419d81f30e25 0x4c434487650dd2) (w 0x1cc4392871d0c72 0xa0f9c6b90e0e 0x1be413386e9052e 0x98439288d1065a)) (q (w 0x4c43448529123a 0x7ca31cc1f30e0e 0x110a0f9c63908e6 0x9ec47e463988de) (w 0x119c344844300e6 0x1ae424d84990262 0x1a8a039c70703e6 0x148c40941f390f2))) (q (q (w 0x1194040854903c6 0x126424e87fb0b02 0xf1c2c544658d72 0x126e0ef88030426) (w 0x1d9629482671239 0x1ca3fdc50d0701 0x1e2a039c70708ca 0x129c43c446581c6)) (q (w 0x12062408a688f17 0x13ba409c08103d1 0x1a92475c4a908ee 0x2512289c5070a26) (w 0x1c0a348f18b42 0x151433782a7031a 0x63616d89c70706 0xa9a47cc3b71345)))) (q (q (q (w 0x14340b048fb9336 0x1fbc46a869e920f 0x314063852491ab 0xc601881e89213) (w 0x1a6a486c3e911f1 0x2ae2487c699003a 0x7430f491b8a0e 0x24861338904923b)) (q (w 0x2192492c3df0b0d 0x6da432c27b0986 0xfb44ac41b78466 0x1ea63d486649253) (w 0x27aa499c5491411 0x116a49bc927003a 0x24ee2a283810a3e 0xa9a4a2c5411449))) (q (q (w 0x26524a6c31b0012 0x141c3ae494f87da 0x1fee28387fa8ebb 0x1a62439c54110e5) (w 0x22da4a9c52b0a5a 0x1dfc2ba45118a22 0xfe23bfc5110eba 0xe761c18387073a)) (q (w 0xfe61e984cb0b15 0x22de26a829d13e9 0x134e3b584d306e1 0x50202cc32900b1) (w 0x16920a0c54107de 0xca62bd857d0ab2 0x255631f804b0d2d 0xe02105c20b1055))))) (q (q (q (q (w 0x1882415c25b04ba 0x2566109821f0282 0x1aba4adc21d1389 0x1b4a4aec6b1003a) (w 0x189c25b46d3867a 0xce445a44b78bc2 0x14540c487088c4f 0xdda082c137020a)) (q (w 0x72a1bbc825117a 0x1e2c21a44b38966 0x70c0e380c909fa 0x18ec1654515840e) (w 0x1e2e00e86f28e13 0x115a412c5271381 0x151414b80c3018e 0xfcc00248b58cca))) (q (q (w 0xee417148bd87ea 0x31c061886a92c3 0x63c0d287c490d7 0x259e10382448f8b) (w 0x114c22b813f09c5 0x19c448e862b0a8a 0x25b606180c7000e 0x30c06080490251)) (q (w 0x1c23e89bb0016 0xfbc2d0841292e3 0x120419680a70cce 0x18040d089bf0496) (w 0x1c48e862b12e2 0x98c25b448188fa 0x13b415888050336 0x86c10a833b14d2)))) (q (q (q (w 0x204c0a086310cce 0x11f433184810426 0x114c13d84c312da 0x2474315854508ae) (w 0x31c06180c50ce2 0x856003861d0cda 0x204c10dc21d0c61 0x2582240c0c50426)) (q (w 0x10d43344961877e 0xd3415c88050982 0x2dc4b0840d065a 0x1584060813907de) (w 0x4fc271829d04f6 0x198c4dd800b08ae 0x31c2a284530986 0x19a2260c0070186))) (q (q (w 0x20fc27682b109ea 0x130433380c10676 0x130c331845704f6 0x30c063854508a6) (w 0x854003861d08fa 0x1c03542158cd6 0x18c2035c0c70186 0x14fc2a386730f4e)) (q (w 0x19ac10a866500d6 0x1c30f406b800e 0x3de17680f6842b 0x121c30d87c31509) (w 0x117400381990caa 0x666336865d0bfe 0xbb622e80010429 0x1202260c66500d6)))))))))) (q (q (q (q (w 0x19ac2a284818186 0x1802271c0070982 0x121c29d84390f26 0x7c415844f58cd2) (w 0x18040d0833b09e6 0x30400384870a76 0x1ff20f8c45d018e 0x1c0f8861b04ce)) (q (w 0x20320f8c67108ba 0xf1c33380b312c2 0x16042b0837b0e86 0xae440284f48cc7) (w 0x2cc1e0840d065a 0x117406380c1000e 0x13d61e382b984f6 0x18dc30d88df01a9))) (q (q (w 0xae41bc89090a76 0x13e40b9801b00de 0x20240e8874d0a96 0x199c27a85890b16) (w 0x18c4331867103e2 0x3142c0823b1026 0x19740a1813f0186 0xa7410a827b0cda)) (q (w 0x1304335854510d6 0x138c003861d00d6 0x7c61f7894481ab 0x7c411dcaaf0ccd) (w 0x6844b386588573 0x201433484870c02 0x2cc4b0840d065a 0x19c453f866707de)))) (q (q (q (w 0xa7413d80070572 0x1e3c11c42b990d6 0x31409c85590b3e 0x13d62a28143027e) (w 0x92c20382e70331 0x2b41e683d511c6 0x81c32c4199875a 0x20411c4663848e)) (q (w 0xb8c2ae89c70b3e 0x2c4b0840d069a 0x199c33180a70152 0xf1c27a86710332) (w 0x138c06a86210572 0x21ac14e82150a56 0x50c09f84c10a8a 0x1ac003861d0cd6))) (w 0x1ab 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6980034645),(1,8523332621290513662121),(2,119860593524788),(4,119860593524871),(5,9664774160),(14,16979255381),(18,9408663730893022838934),(20,13825794191),(24,74356280566225577106915463),(32,1035947774888738918),(42,140752589652175),(44,122607224619151),(53,127556771930214),(57,7181353014),(60,56630687899703),(61,76775866388575340004229286),(68,7305734904838517211208),(73,572025879938302012),(82,83021651173429),(87,53330475032593),(92,2353021977261412141442458263273476),(93,10847144907794660253702),(94,1153045214430617760),(95,218259904036963),(106,130855306813542),(107,88255864926882133520482308),(108,5922733506630612869701197491388420),(110,11544101029),(111,15436677225),(114,68726725247029),(115,554006529867948068),(120,32946955232168386186657838),(122,262460819745340580137078677510),(123,468425493705203782),(124,10847144912193109417993),(126,262470492295739760873408970758),(130,1044962119425319062),(132,17614319690372888063741565640026431525),(133,1035927981531660455),(134,1035923583082487942),(135,12684083241),(137,4058770141607484596265),(138,9003051565391419875492),(139,274854124593013465284138573829),(140,1819512527802261548),(143,68725986992181),(144,33551491928950896100589612),(146,563013729055580196),(152,876585),(153,3691372576),(154,37480611392548597437677612),(158,57180980633648),(160,1148557008301646014),(162,77380587498686663618895913),(163,102266259734690),(176,633901773896676362166604251298),(184,5192928284428645734132113135296674),(186,30239925592079),(189,139650795970704),(192,105014636109975),(193,1144045712428351662),(198,323985703827996526502515824529388394954894),(200,1819512527668027438),(201,385041),(212,6815157053311060340750722628190224),(213,8523726907),(219,8523825199),(220,77380661420849020725223623),(221,2515306024981997740813762331000898),(223,12215279771),(224,262474119626695511910847709250),(225,4026966052),(228,1144053409075953751),(229,262470492037476332793191841836),(231,59380607877161),(232,572008833883758630),(238,68727262249019),(239,104465886920854),(240,4026925073),(243,67708074096648892068585638),(248,1148557009174143191),(249,68727664902251),(252,105015844151461),(253,32040260759361126771572742),(261,4612208465124576829481),(262,70126220825214540153864254),(263,139100905914530),(266,1335380),(268,1819524075560099884),(269,12214911039),(275,69827176136751),(278,6510313559),(285,123156241825865),(292,103908009967648),(295,1097795),(296,123314270960358154520010800),(297,74355690090234391747272736),(298,32039670540121858879045636),(299,572024230133956655),(300,13221773446),(301,13355991174),(302,14161297542),(303,1859718),(306,463901001746030614),(309,3837377684225164386309),(312,11953868503918762827780),(313,12027664488512367419431),(315,13691846853),(316,15302492357),(318,468430992672481327),(319,56631426146377),(322,1819512527735136288),(323,3837386691974174916615),(324,37782953658532082238308398),(325,19275956109533567250093589241644040236),(326,12027736550504854511622),(327,12819284141),(328,572016533283668015),(330,9408884439714182586569),(338,77077839584549018143350918),(339,1035941177416278150),(341,123705863077904),(342,123156107624503),(345,3837377677628094857224),(349,9408979012007554154656),(351,1139534415615606868),(355,1567320846489067599),(356,574474002033391393988452622470),(357,8560329682331811201158),(358,100062068400180),(359,15053020595190753755202),(361,13758644358),(363,3837377684775725842509),(364,13892862086),(366,4280086028997496553522),(367,14698168454),(368,6510067753),(369,119860593524899),(371,68725181653069),(372,2576153253793247949535326067212324),(374,15637700695),(377,9003056068993060839629),(384,130307430523052),(388,59380607868976),(393,69824827482185),(395,118210990497954),(396,563006585048834121),(401,122608969900183),(404,9335151509363517784252),(407,307041169819187842248950251586),(416,262470492037476332793527386156),(432,14631485651),(437,6174711876),(439,626473226745130290490632544289),(441,51683154124822),(442,131398619439121),(443,5192928283521803164900275335512086),(445,69827377741886),(449,122060220711062),(452,1013428127551529110),(457,76171329691790631067287752),(458,9408695262138332397718),(459,63778050498645),(462,76775866352537745550262422),(463,3837251556495415623687),(464,1139534415481462938),(468,2535563671855448907461402672087084),(474,307041169708493863709275947074),(487,100066833276982),(492,63775701426229),(493,1139542110183596194),(495,554003234286264358),(496,77077544427629491501998134),(507,30240126869509),(508,69825498570814),(510,4058752127206894788649),(512,55528894382125),(525,423386197956911137),(529,1148557008704381135),(533,3837377684775725768740),(538,1062977070777794724),(539,1139534415615606836),(541,631419546256333135290557579426),(543,69826236973103),(547,51682885648391),(550,1076488417469587590),(554,1071984270166769830),(556,495452590638030889),(559,69825901404230),(562,2150098843603716459575852614696964),(576,1108003716772970559),(586,68725584339004),(589,7932924201696448471150),(591,981897982156013608),(592,56628540252201),(593,6752183940747769995358),(594,454910296507981865),(597,1013431976714641553),(601,1393940871913751135491817438233121715793543212),(602,14315123785353289572356),(603,307042076882518952194490089516),(607,53332018831392),(617,574473999819390250738065793106),(622,139654017630414),(623,131407076245678),(624,139654017433774),(635,37480537763218633274179632),(648,138003139313814),(649,9298271529816292950212),(650,8560320682276428873781),(651,382838957232398341),(667,77380661294731186580938902),(683,1107994922022486178),(685,74357498236005668240351430),(687,1148555905367113890),(689,17614319690372888063741565640496234533),(690,1139532215182164040),(691,5192923331761572799417164544720980),(692,4612235521360984342605),(701,1153060608667254972),(703,1148536116574019782),(717,1153061708313116862),(718,59380608016401),(724,1751936540138848260),(725,122602056810528),(726,9408979022453115568290),(727,1787965337157812228),(728,68725651447861),(729,1751958533056086060),(730,1823994134176776196),(731,1842008532686258180),(732,4280131071041755308100),(734,8523669598),(735,3350793),(736,217710416355372),(737,55528894382121),(738,2515281263158786803705049862709314),(739,3219749),(740,3252517),(741,77380661434359820144066734),(742,60480387940425),(744,3252519),(745,74357498236005667501695111),(746,74357498236005667501957255),(747,1769972931565568044),(748,626471413061253009550160543838),(749,1783483730447679532),(750,19275915559573569869821917159032733732),(751,1819512527466643500),(752,1842030525603495980),(753,14499618272979467206722),(754,563013732343971899),(755,63778855731250),(756,3837386691973973729321),(757,59380607868999),(758,15302197353),(760,13423149161),(761,126455112343654),(762,4949492320208892266954423460503590),(764,15436906601),(765,468396903650959368),(767,14942340130748496445506),(768,11275386920),(769,14610298737421724516418),(770,224307217989731),(771,11275624553),(772,125359358812256),(773,67103315764164038528655398),(775,127554691555400),(776,37480611550193828399530053),(777,3318109),(780,1097835),(781,15301918820),(782,13422870600),(783,1097812),(784,17046749310),(786,307042076661112988414421516332),(787,495453140394188877),(788,7785111605),(789,14362394710),(790,11275149364),(792,12214911030),(793,15436136550),(794,15033483360),(795,1097780),(796,495452590436827177),(797,1044935730206638215),(801,6912925781),(802,109960827248721),(807,3557138473),(811,6510272585),(813,127554288156712),(815,5838921781),(816,8560329707621518287023),(823,1035941177416278183),(829,35062686146492527439945764),(837,4021858607171692167176),(842,252559716987521837668862312452),(850,76171329691790631067287748),(853,981897982156275784),(861,59380607877137),(864,68726255165481),(866,5838921778),(868,68727664844860),(870,8560329705973257527462),(871,571987392802971689),(873,73752924361940055533887505),(874,6752310062980900307046),(875,69824827285557),(876,4026982453),(877,76473561146694288360972489),(878,9408663734191759048854),(885,69825901322327),(893,1148522920622260386),(900,8560329682331811217570),(906,2251609936497483573855380341899308),(911,69825297104943),(915,1031448024156020871),(919,69825297080375),(921,4026925103),(923,463922444504809545),(924,126456051867702),(925,69827377741879),(926,11275468849),(927,4612208495363965493316),(928,69825297276990),(929,69827377766455),(930,8523317280),(931,69827176489022),(932,1153061708313116883),(933,572017629976780822),(934,69825297047574),(935,51682885394454),(936,34088551882774),(937,124807321936022),(938,1076480171736342663),(939,1148539965200285846),(940,68723637919785),(941,47834460635191),(942,1153060609405583580),(943,9408979022453115945148),(944,60480052396080),(945,64987179143083960426365063),(946,481942341511979081),(947,74357498236005668642955430),(948,1040449725517078678),(949,69827377872990),(950,3691421732),(951,1148557009576796348),(952,1107986125593690175),(953,69827377872958),(954,77380661434351571055337634),(955,69827176415287),(956,9408852905719019782279),(957,1013429776953188487),(958,5132068673494926748087891515539488),(959,77380587570808036982833302),(960,1148522370866495638),(961,5839167556),(962,1867893),(963,1044947826982305928),(964,123709958095056),(965,139103254085719),(966,8781695141206178586793),(968,4280113056093489889316),(970,1153060607593250925),(971,69825297342526),(972,116010759012502),(973,262463237855265752722788368388),(974,63777379221555),(975,69825901346878),(976,1153060608667254963),(977,69825968529475),(978,59380540940324),(979,8523538487),(980,12282257494),(981,463926292795432998),(982,1040445326731427912),(983,69822679760934),(984,15435898932),(985,8523218976),(986,6510272567),(987,9445881522749001547998),(988,55528894382085),(989,2150190453584585897409895756611588),(990,77078245444448234050519202),(991,522450545815232548),(992,1153060609606852813),(994,11342733361),(995,307042076661112990063823175724),(996,34088551882790),(997,3984965149814021595204),(998,75566866777478066511241399),(999,3837377660034230853670),(1000,55528894308390),(1001,20605265269624962039032705512294940713),(1002,69827377856604),(1003,69822679785510),(1004,76473634987712128990462130),(1005,4612208489865736052791),(1006,77380587498742194661343394),(1007,68727261798450),(1008,53332488560672),(1009,4279923881266553200681),(1010,68723033899040),(1011,68727664967725),(1012,6510329873),(1013,454914145604223049),(1014,9039976579837755703462),(1015,1026930671908069428),(1016,8412616117598292582454),(1017,307042076882487434695424983106),(1018,139651399532649),(1019,9408884439714383716527),(1020,1139536613565079697),(1021,134705074331846),(1023,9408965512754617892927),(1024,4538421519069932724292),(1025,999917327058518166),(1026,454910296977907782),(1027,109963377451062),(1028,69825297104947),(1029,334869421927155714342669342632053876006948),(1031,9445881522749001547966),(1032,68727664844892),(1033,9076766462650871070886),(1034,69825901289545),(1035,67707446857794294348103816),(1036,3691421734),(1037,68727664451629),(1038,8302025743298712887456),(1039,6510051369),(1040,69826236964909),(1041,157908300264026684373581145366796356141092),(1042,68723033915428),(1043,69827176489054),(1044,3837377684225164386312),(1045,1108007568553558150),(1046,1148557008570163388),(1047,1040455223679312073),(1048,1144014372185038888),(1049,55531042127945),(1050,4161241129),(1051,1148538315932745878),(1052,14942340133497879494722),(1053,126452360929332),(1054,563013732344258651),(1056,11208491143),(1057,69827377684535),(1058,572014334193483838),(1059,1071983720276877513),(1060,35062243352584862363623495),(1061,463901001410486280),(1062,468414497984487432),(1063,17047142463),(1064,69827377725500),(1065,4990022472863264745527480802885670),(1066,69827377684542),(1067,1040449725517078711),(1068,126457259827241),(1069,126452360929364),(1070,463918595878494230),(1071,9076843046387410083975),(1072,69827377815646),(1073,9076870067985376133286),(1074,609136927596228781012104896583),(1075,3800484189480675614761),(1076,70126220933327874010955926),(1077,1071983719337214115),(1078,9445872500153832145056),(1079,1013430327111630998),(1080,1148541614467629206),(1081,1148541614467727558),(1082,59378527240209),(1083,1040432131183132807),(1084,68727664902197),(1085,8560329696077853819015),(1086,1148541614467727510),(1087,100616455241791),(1088,68727664771132),(1089,4161011729),(1090,572016533284118576),(1091,9408965512753543241791),(1092,56631627399206),(1093,9335151509363249086587),(1094,8523849815),(1095,15301681204),(1096,125356540239926),(1097,15302459497),(1098,15301681236),(1099,109963377180735),(1100,495452590638293065),(1101,12282159156),(1102,74357461319993474833260710),(1103,454896551270432809),(1104,12683968544),(1105,468427692459982856),(1106,69826371133495),(1107,46733808074805),(1108,9445881522749001416894),(1109,69825498677280),(1110,69822679760918),(1111,572013784303329321),(1112,69825498669118),(1113,15053020599039849799746),(1114,1044962120633180246),(1115,9408884439714182652111),(1116,74357719601440902302277839),(1117,53332421550112),(1118,1148540514956050484),(1119,4026867744),(1120,58830852202569),(1121,9445881522747390746814),(1122,6375833623),(1123,1148536116574019785),(1124,69822679752751),(1125,21103644608692307073844409395480739884),(1126,121503820193874),(1127,495453137709432877),(1128,7181500496),(1129,463897152650002468),(1130,68916150938140284161794100),(1131,224857241894961),(1132,53331683303456),(1133,123314344747334449425301536),(1134,68727262240860),(1136,30239724142614),(1137,68727262117947),(1138,9408965508355497582782),(1139,468430992672415785),(1140,69827176046639),(1141,563010433339228201),(1142,69825296998447),(1143,522476387627212836),(1144,77078356088885531173904590),(1145,563013731270107168),(1146,563007134804615245),(1147,55529028624425),(1148,1153060607929073883),(1149,609136020754357694537387278535),(1150,118210789040294),(1151,3837386691975651647561),(1152,563013732343963701),(1153,105007051849766),(1154,4280131071041889673284),(1155,633901773896568270827745034402),(1157,8523595835),(1158,1153060607929049303),(1159,16980295732),(1160,12819341344),(1161,1026940575633997924),(1162,8389091360),(1163,77078319285472674971369662),(1164,752158315597078536),(1165,134702926586022),(1166,16979640407),(1167,69826370846779),(1168,35062833733975160203681865),(1169,5172633490890096238072543470485671),(1170,4685968447862754230310),(1171,981902380337037398),(1172,9445746393866841956512),(1173,522468140417458244),(1174,34088820334614),(1175,69822679662614),(1176,8560329699926614810760),(1177,118211594469559),(1178,906210193905181372407999758382),(1179,1139530566855147724),(1180,9297978721614351212598),(1181,8781690632659889864870),(1182,8388976672),(1183,1044960471366025352),(1184,609136625549358428175966994566),(1185,131407076245695),(1187,3837359659931050475552),(1188,53331616145440),(1189,56628540227631),(1190,8486484173537817460935),(1191,9445746393866841620625),(1192,140202431144134),(1193,117),(1194,75321378766864),(1195,13429788191944442781740),(1196,9335065929419684569143),(1197,6510051383),(1198,139102583701558),(1199,1108007568553951415),(1200,123709890871459),(1201,53332622778400),(1202,110016271317446433922424869),(1203,68723637919792),(1204,116011966939273),(1205,126457260343401),(1207,69826236964912),(1209,563003286044188745),(1210,53332153073696),(1211,6510272592),(1212,131407076384942),(1213,69825297277007),(1215,522476937315917860),(1217,67),(1218,1013431976714698897),(1219,3691421718),(1220,10133889077),(1221,8302025743298712903840),(1223,8523218961),(1225,77078097838972647616594086),(1227,6510329948),(1228,34087612186641),(1229,1108007568553951367),(1230,122060220784775),(1231,6510067760),(1232,6510010416),(1233,140752589668572),(1234,77380661420849021262217422),(1235,572025878663061559),(1236,68723503702066),(1237,68723503718453),(1238,450577),(1239,8302034753246612496544),(1240,8449545647194900054152),(1242,69827377815614),(1243,69823015346224),(1244,69822679785494),(1245,60480119447569),(1246,1108007568822427783),(1247,60480119504937),(1249,7933032307332180639879),(1250,6510067772),(1251,1108007568822427798),(1252,6510067729),(1253,6510329936),(1255,123709488029832),(1257,110511657238663),(1260,1040432131183288470),(1261,118209782030471),(1262,1144037465621381325),(1263,9335178535360133562461),(1265,76473782561670216290910256),(1266,2150158270771006118243477641109550),(1268,68723637919776),(1269,119860593524820),(1270,1040453574143000726),(1271,139654017433777),(1274,9408911461862038323398),(1275,15053034108739421585474),(1276,1040457421293019305),(1277,123314344747336099095494722),(1279,122060220711095),(1280,16040902799),(1282,122609573044256),(1284,1108003719927611575),(1285,1148541614467629239),(1287,47832447205414),(1288,9335178535351274446865),(1289,4021858626415561875526),(1293,8523726942),(1296,4026966066),(1298,9408979023553500029150),(1301,33539064520742),(1302,4058752127208774099017),(1305,121502545084448),(1311,4161241133),(1314,57179973738535),(1315,2515291169097210980392989583048770),(1316,13221158997),(1317,122060220211335),(1321,53332622811168),(1326,8412679160296561352741),(1332,495453140125556784),(1333,1008926177124515936),(1336,999917328266281095),(1337,572024230133956687),(1340,8560329705974398263431),(1343,68725987065941),(1344,1153060608667295932),(1345,436895898468458528),(1346,262470492037476332793191866412),(1347,9076870068535266394151),(1348,1071983720276615337),(1349,572025878663061566),(1350,963883583378350217),(1352,1157563657800638679),(1354,1108003718115508390),(1355,463904850171043881),(1358,53332488618001),(1359,69825498677328),(1362,262470492037476332793393225777),(1363,47832447229990),(1364,122604070346807),(1366,7896134315035445354647),(1367,6510329929),(1369,118209782218888),(1371,1842030525804879918),(1373,1044949476249747601),(1374,8523849822),(1375,14966317181),(1376,563013732344225877),(1378,262474118076930293647676858374),(1380,468426593351049284),(1383,69825901084731)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2509049,get4 s2509049 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2509049 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cc4b0834d0819 0xfbc17189bb0016 0x130c00384d512a2 0x87c40986308333) (w 0x1c06287730426 0x121c33442b98186 0x26fc27686550952 0x18840cc86670676)) (q (w 0x130c22e80070572 0xf1c50d41998896 0x112e10f874a8573 0x27fc1c1863100da) (w 0x113433980070572 0x1c06a84c300d6 0xf1c1f7823a8573 0x103c17a82e28477))) (q (q (w 0x168405b890d0826 0x26fc3e286548983 0x1304333833b14d2 0x13544dd800b0476) (w 0x18740cc86710572 0x1c22684c308ba 0x356335806b01aa 0x19940ccc0010c3d)) (q (w 0x1c035845d01aa 0x18040d088ea80d7 0x1c24284890c36 0x3540cc88b481ab) (w 0x183c30340d5800e 0x19ac06a845d0552 0x120431540d580d6 0x504333423b800e)))) (q (q (q (w 0x73412580ad0472 0x24743158143027e 0x164c1c142b9800e 0xae431888130102) (w 0x8ec31580c3018a 0x18c2062c007123a 0xe0c03680810e96 0x31433984e1064e)) (q (w 0x227430081a10476 0x24743158545052e 0x30c26180d50ce2 0x19ac003813f018e) (w 0xa5c43540c580d6 0x2474421867081ab 0x19ac00380d50cca 0xbb422985470c62))) (q (q (w 0x199406380c3000e 0x66215cc66b01aa 0x188429f845308ba 0x31406a86650572) (w 0x31c061866b00d6 0x11bc32d406b800e 0x187c15480010187 0x316003806b05da)) (q (w 0x31430e846d0331 0x30a062c00700d6 0x23c2061c45d08da 0xfd417140c787de) (w 0xefc4d740d587e6 0x50c09f82388573 0x2722176c0c50f52 0x18c4058800b043a))))) (q (q (q (q (w 0x2cc333444d800e 0xc3c0e5444d889a 0x1e7c27c85530886 0x197410f8747098a) (w 0x14c00544818cda 0x22c10e80951392 0x188422681410cce 0x81433883c30902)) (q (w 0x1b640fe820703fe 0x252c16a82e50286 0x1c31881af0186 0x18ac32c87a905da) (w 0x30e003806b018a 0x3542a089c705c5 0x16c048898a85ab 0xd3c025806900ce))) (q (q (w 0x18c2048c13f000e 0x1c06287a90db2 0x24400542ed8cb2 0x1b40c781a5031a) (w 0x60c26281d30ec2 0x10342d0832d0ce6 0xfa4486823900b6 0x50c09f813905c6)) (q (w 0x18c44ac806b087a 0x24605983c1000e 0x20741c1806d0ea1 0xf04059809107da) (w 0x1c31881af12b2 0x12fc12187608123 0x19b432e84c51166 0x197410f88b10396)))) (q (q (q (w 0x252c0ff82050bc2 0x81c33880910cce 0x18c40d7806b042a 0x30c176866d0f52) (w 0x196400380c50c56 0x1d5c1aa83668273 0x8ec295875100da 0x4e4310854101aa)) (q (w 0x178432e830713f6 0x19c404886671296 0x6bc0358215040e 0x19b410287a90c62) (w 0x18ac06182ed03fe 0x3560038659018a 0x19cc09c84cf1149 0x8743a8806d05aa))) (q (q (w 0x19c404886670c62 0x19643d482ed040e 0x31431580c300d6 0xd9a003c0d5000e) (w 0xc6c153406b86b6 0x30e2a488128123 0x1cfa062c229123d 0x110a06ac263095e)) (q (w 0x2a5a09cc44504e6 0xcc412a413f8462 0x1b43a886368287 0x96c4ff83830c62) (w 0x18c20c6c0070307 0xf1c03680810e9a 0x15142de8632842b 0x6341e38215070e)))))) (q (q (q (q (q (w 0x636003825d04b6 0x150410ac3ef1055 0x636003818d0c42 0xb7c0c680ad14d5) (w 0x63600382d305b2 0x1504318821f0c41 0x894310423b8a92 0x8545354273831a)) (q (w 0x63411d8273015a 0x1c16982d905be 0x15040038214831b 0x18c449681ca842b) (w 0x20425f88bb07aa 0x258c1e3838b00da 0x97412d824f0c32 0x6540cd8541000e))) (q (q (w 0x854535818d0496 0x1c16f82d305b2 0xe0450282bc8477 0x96411d86ab009a) (w 0x2c2a0825d04b6 0x92c0d086011392 0xb6410a8a6b031a 0x187c00382df05a6)) (q (w 0x97412d8a088017 0x115c319418d800e 0x96c12f845d08ce 0x63410d4215800e) (w 0x352005c00b0a82 0x1d3431040d58762 0x1b404086310016 0x1c12e825b070e)))) (q (q (q (w 0x1e7c319418d878e 0x18841e3818d0a8a 0x89400381830016 0x1382005c00b0c42) (w 0x60e22b8451030a 0x244a0c6c54d1021 0x86e22e84730d4a 0x2c493847f0331)) (q (w 0x1c16f82d305b2 0x38455386308477 0x423382150112 0x96c12c89130a26) (w 0x249c30f823b0c02 0xb4c16f800b126e 0x86a044c00705b2 0x96412f80010a7a))) (q (q (w 0x2c49b861f124e 0x1c16c82d305be 0x2044c089083e 0x2c493808908ba) (w 0x1c16982d905be 0x28b2044c6370c3e 0x4042494215898a 0x66210dc45b08a2)) (q (w 0x2c493808908fa 0x1c16f82d905a6 0x6661f4899a8113 0x177a11dc5a111f1) (w 0x18aa10cc2190e3e 0x67c0f0424f80fa 0x741d68734833f 0xcd41d7840684b3))))) (q (q (q (q (w 0x1a4190805e84bf 0xb4e0d088d284e7 0xe0a16ac4fd0d91 0x250216cc325064e) (w 0x62c27042e38ba6 0x5540a7824c8317 0xc8620e86cc85db 0x271a222c3310b89)) (q (w 0x2a44cc444d87d2 0xeb417384068903 0x107453c86368983 0x1174447862d0f62) (w 0xc7417a8004899f 0xd1c002431d8732 0x1fc31b4399869a 0x20ec19d89be89c7))) (q (q (w 0x18da27ac6a108e2 0x2d420a45138106 0x10541f483988a7b 0xefc00245d3881e) (w 0x2d42e983b9129e 0x181e11583a88ba7 0x12b44b7814b12fd 0x292c12e460f8a52)) (q (w 0xa5c22f86a08c33 0x11f434b445f84f6 0x187645e87568c37 0xa9e4a889bd054d) (w 0x18ae34d80010d31 0xcb4319c0ad080d 0x196e1e0869d0746 0x18b232ec54912bd)))) (q (q (q (w 0xb2c316466393f2 0x117432c86630536 0x1ec417a8351111e 0x1a743a186a68597) (w 0xf1416d82cb0d22 0x1ec2165c65b05ea 0xb6c1a88951052e 0x1aa432d82f5078a)) (q (w 0x8b434d42cb8596 0xb2e1d1869d0596 0xd0c331c3b90009 0xb2e16582f50c36) (w 0x19a61a1882f0009 0xa5c1e2839b0701 0x434d85450cd2 0x196c17a831d0d32))) (q (q (w 0xbd4331466d8596 0x10743f686d28cc7 0x13cc07084250d3e 0xf408d811d109a) (w 0x12ca338c6750346 0x153c2a88197033a 0x12a440884f309f2 0x1aa4421869a832f)) (q (w 0x1a4422889f50a8a 0x1a7c20e8a89090e 0xcb43518693032e 0x18fc18d831f060e) (w 0xd1c31f8671068e 0xcb4331831f0636 0x196c35382cb0746 0xf120cbc66d0d2e))))))) (q (q (q (q (q (q (w 0x65c0cec35105b6 0x65e336865b05ea 0xf16118883b0ee5 0x8c43b944b38d52) (w 0x1a444a884b28aa3 0x196418b44b38cba 0x141cd84b28cc7 0xc7433182f50686)) (q (w 0xe6e32d86a7032e 0x18fc4a883450009 0x101c3a180ab0d52 0x204348839b0d3a) (w 0xe8c19686630706 0x196c35382f5063a 0x12ce131836a8737 0x26ea2bfc7490afd))) (q (q (w 0x18fc2bf86a91076 0x141cc894d063e 0xbd418e84090772 0x65c1cd86970596) (w 0xc7610f8690832f 0xe6c17a81970339 0x65e165862b0cb6 0x67618f831b0afd)) (q (w 0x263a165c21f0b0d 0x9b434c42f5834a 0x1fbc22f80028637 0x19d4279832d0d32) (w 0xc6c0e580cd0296 0x20ec078842704c2 0x1a4c17484cd0996 0x13e42c5872f0d46)))) (q (q (q (w 0x243c11885890aa6 0xe20f873b0d4e 0x243a066c3d71435 0x211c41d431b899e) (w 0xb4044439b8986 0x135436d8005106e 0x211c20e848508ae 0x243c2a0853b052e)) (q (w 0x1d8c12d83828813 0x74c070818700da 0x7ac0f78a2b028e 0x12fc1d2804d0396) (w 0x68434c84070cea 0x91c125819b09d2 0x1ef42cf86910426 0x1a4c25c84bb117a))) (q (q (w 0x131c2a086590d46 0x1a74508863f0992 0x1aa42ac853b03e2 0x130c42386a10736) (w 0x15f2026c31b121e 0xf1c1d1859f1222 0x7ae2ac8405080e 0xca42cf83a30b55)) (q (w 0x93412581fd0426 0x14ec02681eb09d2 0x7c434e85590a82 0x243c261839b0d52) (w 0x1aa40f8869d015a 0x13648784c30736 0x18fc1dd87f90009 0xc6c2ac853b1422))))) (q (q (q (q (w 0x1a42267c90f118e 0x105c0e9852503b2 0x84c13d84430a02 0x18742cf838100da) (w 0x150402687f9117a 0x14ec508863f121e 0xc6c20486a10ab2 0x122c170867483b3)) (q (w 0x167c1a28abb0426 0x196445e8005062e 0x14ec508863f0a82 0x7641af831b0ab2) (w 0x284431f87f9121e 0x76618d85590a76 0x137c0bf895500c5 0x18fc15482d10606))) (q (q (w 0x18e0cb84091402 0x22f418b86190579 0xd541b2826100c6 0x19641d18197099e) (w 0x14ec5088699121e 0x76418d89530ab2 0x2844154895480c7 0x5fe18d85590a76)) (q (w 0x5fc32c83170579 0x198c487417f921e 0x83c217832885c3 0xd1426d817f1576) (w 0x19641708951000a 0x284431f83fb121e 0x76418d85590a76 0x284431f87f900c6)))) (q (q (q (w 0x18e18d85590a76 0x24a405388830555 0x5042d082131286 0x243c031869d03e2) (w 0x61422b40638812 0x151414b841d090a 0x21120bfc4dd09c2 0x9ec14b86a1044a)) (q (w 0x112c4ff869083b3 0xf1c0ec838300da 0x13403186a91436 0x243a026c31b121e) (w 0x112c348406393fe 0x243c1c1806d00c6 0x1a7c487845f078e 0x422031ca1b009a))) (q (q (w 0x1a64213867504da 0x11542ee80f10912 0x1ddc07084f90aa6 0x1a8c34981d11216) (w 0x132c26684c30d3e 0x243c031883b052e 0x1e1418d8691043e 0xa5c1c1404d809a)) (q (w 0x243c031883b03b3 0x24ea136c04d078e 0x1b40ebc1d701c2 0x87c02683c704da) (w 0x20ec14b84c30d22 0x222026c90f00c6 0x147c22d826d820e 0x1342a284c310ae)))))) (q (q (q (q (q (w 0x243c031883b052e 0x18fc2d085d2809b 0x243c05680a90d3a 0xb86271890e80c7) (w 0x100c19983a50681 0x1a8c34983c7080a 0x9243be4303897e 0xe0a124c33f034a)) (q (w 0x243c32c831b862e 0x66c181434185c2 0x7f4123824d0442 0xaf417e82fb0652) (w 0x1aa445e869907f6 0xd041bc850d009a 0xbee32c890f12d2 0x18fc19481a51141))) (q (q (w 0xbec0cb834b05ee 0xd0445e83fb0a1a 0xbee02686a9121e 0x196417d8317070d) (w 0x13435482e10a82 0x62448342fb921e 0x16841c4887d086e 0xbec34e81f10282)) (q (w 0x1aa42ac890f0cb2 0x1aa403182e1009a 0x6d40fa404d809a 0xb4616889dc85c3) (w 0xa3217dc8010b11 0xc0e15882b70032 0xd0620e848714f1 0x103a1a2c8430d21)))) (q (q (q (w 0x72a0cbc413032e 0x183c13e8627018a 0x265a13ec4c50832 0xfb40024379878e) (w 0x534125440987d2 0xfe413e8a4688bf 0x1a4c41d833b136a 0x9f645886a10d46)) (q (w 0x2692049c5270125 0x6243db448b8aba 0x5862ac859902c2 0x2492057c21f015d) (w 0x62427044cf898a 0x9de17f827689bb 0x12a417fc5b91065 0x13f410544df84ce))) (q (q (w 0x9c2105c5330fce 0x85c2d9400f801e 0xa6c2ea42718442 0xa8c2ea44e18a8e) (w 0xd7c3ec44e98a8e 0x16ae03e88768aff 0x16e633f801d0d01 0x7a622d859303d1)) (q (w 0x18ea2e9c0a90c95 0x1756243802501b6 0x41c2a382a11325 0x177613387ca8543) (w 0x21e412284e70b0d 0x7e2273c2070a9a 0x77c09581f9837a 0x1224384804f13b2))))) (q (q (q (q (w 0xbac0e5460f8202 0x934123856f02d6 0x5820b5c8f311c6 0x15be1e0853b0b42) (w 0x186629d84b913c5 0x1fbc34f80f105f5 0x154c0e5819b0c32 0x162426684cb0a96)) (q (w 0x10dc17282250b16 0xf1c1f684091216 0x254c34c86930d46 0x11f432c89ed05f7) (w 0x1a6a204c04d0d2e 0x186648786a7111a 0x824122814f0ad5 0x1f541758a128ad7))) (q (q (w 0x61c02c42eb81ee 0x17ce23385f2830f 0x8ea127c081049d 0x30412d423b87d6) (w 0x187629d86da8183 0x662313c5331201 0xfd40ce419986be 0x18ee2988ac0833b)) (q (w 0xaca32dc3c30fb9 0x14d449042b388f2 0x12de24b84b68cc7 0x19a210ac4690429) (w 0x11ec13546698692 0x86e2a3821a84d7 0x20a2336c5390c51 0x23bc174447b88f6)))) (q (q (q (w 0x5ae46e816a85d3 0x16a338c1110da5 0x186034806102fa 0x1a320bec2750589) (w 0x119c39442c588fe 0x145652485148ce7 0x1452352c62d0001 0x1456295800108ba)) (q (w 0x42f682c50d4a 0x145433942c5803a 0xb0414d87b10bf2 0x11743c1808904c2) (w 0xb14027801d0002 0x7ce24b81f2858b 0x1bb228ac0070df5 0xbc2ea467388fa))) (q (q (w 0x175620e89f90592 0x1754403827b0eb5 0x1c2f8889301be 0x4162836d08ba) (w 0x283c0d7861a8d4b 0x201c352845701c2 0x37c20e853f0baa 0xdb400385f11126)) (q (w 0x1756162800108ba 0xdb41648843100d 0x224c20e845d0be2 0x400e867301be) (w 0x179c0e085048593 0x40c1f184d28383 0x37c33987f50592 0x11741ab801d0be2)))))))) (q (q (q (q (q (q (q (w 0xb1616285d50002 0xb2634b84830ce9 0x96c12e89330c61 0x153c1c7856c84b7) (w 0x16843fd816086af 0x7437a44d387de 0xcd619a8a828a0b 0x7be0f781ed03a5)) (q (w 0x151420e84850ecd 0xaee1f782ba8bab 0x179e2a083ef1335 0x1bda318c34d0081) (w 0x9c0434673803a 0xb7a013c3830122 0x10341a7802700fe 0x1c141e0866b07d2))) (q (q (w 0x18c2013c0b5003a 0x12e418242df868e 0x1fac1b2871b04c2 0x1d042a984cb065e) (w 0x1c9436885890b16 0x89429582e50ac2 0x66c0d443658dce 0x178c0e580f10c1a)) (q (w 0x162c2a984cd0996 0x1c94368890b0b12 0x1cac112805d07f6 0x1fe438d85f90552) (w 0x104172805306ca 0xb7c20683c707da 0xfec15d872b004e 0x7438280b50782)))) (q (q (q (w 0xd1c1f6840c804f 0x9e01386f680bb 0x21b20d4c6730e09 0x2a43a242bb8166) (w 0xfbc39582bb03fa 0x268c0d480270c9a 0x15402042bb8782 0x6a41e0890d0576)) (q (w 0x9c17a864c8083 0x9e02085a10e56 0x10619f80ab12e9 0x1560b781770891) (w 0x1fea055c19d0825 0x11ac442416f91f6 0xaee05687e0833b 0x91c0f7814d0269))) (q (q (w 0x874056824b11c2 0xe0c13d8844826b 0xd6c07e41ef878e 0xb7e1b5836706b2) (w 0x120217ac07f13a5 0x11844824347843a 0xbc412a43658a52 0xd9e133836b1066)) (q (w 0x18da1f4c33f1539 0x12209c69705ea 0x1f9a002c199133a 0xd9a0ccc54d0a5e) (w 0xe434c88050622 0x11ec13581cf137e 0x1a5c23b86a30676 0xd9a135c6a7009a))))) (q (q (q (q (w 0x1aa2230c03b0072 0x1344ff8a0b05f6 0x2352235c6a7121e 0xac4159833108c2) (w 0x1a8c133846b04f6 0x13434b8477083e 0x9ac34e86a70a52 0x138c20444618d32)) (q (w 0x87412580630d52 0x130c0f84063921e 0x1a8445784590d52 0x684135869d00c6) (w 0x118434886a7121e 0x5dc084842880c7 0x1b2412284f90a9e 0x23ac186852f0bca))) (q (q (w 0x12a40e788f50342 0x138c4f6410988ee 0x17741d6869d07de 0x11dc31584a90cb2) (w 0x19a43c4426b80c6 0xe8c1d6869d07de 0x246449d430d8c56 0x23ac15e84c3006a)) (q (w 0x12a423b87cb04c2 0xfbc33482970342 0x9ac34b830d0c56 0x29fa214c47700c6) (w 0x152c2618595078e 0x1a742d3881111d6 0x9ac34b830d0852 0x158423b853f0d32)))) (q (q (q (w 0x9ae0d080630d42 0x23d40e5883d1579 0x77453981cf0522 0x9ac354854d0332) (w 0x14bc23b86930d46 0x6660d080630952 0x23aa0eec3a30fa9 0x1a62089c4a90226)) (q (w 0x44c47a81210c76 0x4241008209039e 0x12a423b86930d46 0x5ba031c0630332) (w 0xf540e541098a1a 0x5be05688aa8227 0x66614e83ed13fd 0x243c0408409121d))) (q (q (w 0x2cc0cb42018d52 0x1a9c3548abf0b46 0x5ba0cbc69d0402 0x1aa40b7c699075a) (w 0x160c1254201832e 0x68419d89bf12c6 0x362104c04d0d2e 0x116c2fb80e10b8e)) (q (w 0xec01c827b051a 0xcec21e88a30562 0xb2405682088077 0x65c3548111009a) (w 0x36410086a681b3 0x23f4151863681b3 0x186406c86750202 0x36c38440d98d52)))))) (q (q (q (q (q (w 0x164c1c54197890e 0x18ac15182018436 0x186c06c85470c6e 0x65e32c81970c1e) (w 0x92104c5470401 0x1e640ef8659032e 0x10f42c086d50a42 0x9644d810101b2)) (q (w 0x65e0a3855f0f99 0x96012862d0c55 0x9ae1c5844f0b3d 0x169a148c3c71395) (w 0x29fc34e42c98ab2 0x27b2186c3c707de 0x102601285130cb2 0x1a5c026830d0d4d))) (q (q (w 0xfbc34e80ad12c6 0x9406c8409078e 0x44c53f40258d32 0x2b445d89150982) (w 0x44e040831a81b3 0xeb4203833b0d2e 0x1ec43158659015a 0x148c2ab4409804a)) (q (w 0x152432c8a0b0cba 0x18ac18684090d3a 0x31a186c0250f62 0x1ec40f8846b064a) (w 0xca2204c6a7004a 0x130c3de82110976 0x20143f78a470a76 0x156434986590562)))) (q (q (q (w 0x1ec434e833b0522 0x1a9c0268697004a 0x58c05880948853 0x92404583290c7e) (w 0x1ef410982350422 0x943d886590b3e 0xcec20383a30ab2 0x58e34e804d0d2e)) (q (w 0x5840b1858f0f01 0x20dc1c5850d0a46 0x152432c842904f6 0x252419a88bb0102) (w 0xcec20383a30522 0x18ac204869d015a 0x13434b80250f62 0x27fa0b1c30d0d4e))) (q (q (w 0x21143cf827b078e 0x1aa411280250d42 0x943d8862b02c6 0x58e0b58406804b) (w 0x92c0b4816d0891 0x9434c405580aa 0x129c05681ea804b 0xcec53481cf0986)) (q (w 0x1a7c026853b0d2e 0x5ae2a081a100c6 0x1a9c0f5c3ad0575 0x104a124c6a902d6) (w 0xe5c4594291814e 0x100c203893d0bc2 0x238c12482910266 0x1aa40b586a7075a))))) (q (q (q (q (w 0x1a7434886930d46 0x238c0e5416b804a 0x232c13183ff0c4a 0x130c26681550076) (w 0x29a40e78545083a 0x29c209833b09ea 0x26dc1fc88b10496 0x1a8c0d0816b043e)) (q (w 0x18ac4a986910d26 0x18c34f86990002 0x9433a869d0c5a 0x18e19d8a9e8077) (w 0x5ae2aa822905c1 0x1a9a114c0250599 0x5be34e804d02de 0x1a740b780630d2d))) (q (q (w 0x1a441eb800280c7 0x186c001c69f004a 0x9260b7869d12a6 0x1734117814f096d) (w 0x20ec13e8761018a 0x107c24386a104fb 0xeb430d83ab0492 0x1a4401d80630d32)) (q (w 0x1a5c34e833b004a 0x10f413e424982de 0x9f619d80250d22 0x452166c0250639) (w 0x9ec15882610182 0xfe452384c308a2 0x15141a0841d059a 0x107c29d827d0d42)))) (q (q (q (w 0x1a9c1d283ab0d26 0x18c34c83ad0c36 0x1a5c34e833b0076 0x186c001824902de) (w 0xe0b7869d12a6 0x1a6c4878a8b0d4d 0x1a44118869d0006 0x8a434e4003804a)) (q (w 0x18c148869a80c7 0x1a9c1d682a90806 0x45634c869d009a 0x1a7408a8aaf0d2d) (w 0x220c44389ba822b 0x16fc09e825082df 0x205c134803f031e 0xa7c01582b1056a))) (q (q (w 0xae009833b04f6 0x4d403780fd06d1 0xd5431b801307aa 0x9434881150d46) (w 0x1a741d283ad12a6 0xac31b40fd8d32 0x44427180fd0716 0xf1c00186a90a82)) (q (w 0xe9434b861b022a 0x18c34d86990d3a 0x5bc01d863f0092 0x101c1d686a70ab2) (w 0x150434b861b0676 0x4541e380030d52 0x1a74031869b0d32 0xeb447980d88007))))))) (q (q (q (q (q (q (w 0x1a8c001804d0d4e 0x1a4409986990d26 0xe34e8953004a 0xe00180ad0d39) (w 0xae34d82c50d31 0x18fc01289ad0d21 0xe644de86368077 0x9434889ad0c7e)) (q (w 0xac2a0800307de 0xb6c24540638d52 0xefc002863681b3 0xc1f780b7081a) (w 0x18c354802b0a82 0x2cc00140058076 0x130c0eb883a8077 0xc22582fb043e))) (q (q (w 0x943488005121e 0x18e353804d0c36 0x243c00182fb0705 0x1a9c026861b000a) (w 0x24ba031c06300da 0x24ec1c180e100da 0x130c00280250d22 0x186c1cd888e81fb)) (q (w 0x2aa407e4115800a 0x18c00280250d22 0x18c012834481fb 0x3f607e869b000a) (w 0x3f403185510009 0x1a441e280250d22 0x18e0028063004a 0x3f600288550d35)))) (q (q (q (w 0xcb427281dd0819 0x5343ed83a8826b 0x24c3ea84f306c6 0x5be26584cd0a4e) (w 0x1f6c0e9801504a9 0x9a40b78289036a 0x2fc09a82b50562 0x133400180b309be)) (q (w 0xf1c29380250d22 0x1a8c265860306f6 0x9ec00282eb0d26 0x1a6434b83dd00c6) (w 0x18c1bd80fd052e 0x1a441188005087a 0xaa05fc005004a 0xaa05fc0bf022a))) (q (q (w 0xae031861b052e 0x9434880bf0aa1 0xaac20640bf800a 0xa7421b832d067a) (w 0x1a5c00282fb00c6 0x1a9c015890f009a 0x10c207ec003017e 0x19c417b8675090e)) (q (w 0x14ec130863f06a6 0x3f415887ef083a 0xbec01d840d04f6 0x13434b80050d32) (w 0x243c14e84370056 0xc05f86a700c6 0xe840df857e822b 0x103408a8399026b))))) (q (q (q (q (w 0x1fbc29d841d0076 0x10dc17d80fd0562 0x1a5c2a2829d0d32 0x2fc353804d121e) (w 0x1400180250056 0xb2a001c06304f6 0x94348844309f2 0x20ec350806304f6)) (q (w 0xe00187b1000a 0x294c202814d0e29 0x33447688b11216 0x894056824b0e8a) (w 0x961878442800b 0x249a015c3eb11f1 0x1bf201dc3eb07e2 0x362026c70b058a))) (q (q (w 0x23240bc406387e6 0x8bc0ba84d101de 0x15041f989c6817f 0x36617a8088819b) (w 0x1bfa077c5f30001 0x45638680fd858a 0x53649382c513d5 0x1c140b7c2c50ded)) (q (w 0x5e631381ca82eb 0x6d611582330395 0x1c0a0dfc78b0e01 0xbbc00741d78a0a) (w 0xd42007c7a50f22 0x13f443c41dd863e 0x77617c81dc8453 0x1c2a124c34d0829)))) (q (q (q (w 0xb9c0e542518d82 0x9a61e0853c84ab 0xb0a13ec3c906e5 0xa4616084550eaa) (w 0x21a20bcc81b02f1 0x26e43eb806d01c2 0xaae03f8088853f 0xef4004800b126d)) (q (w 0xb3615589ec8017 0x19fa170c85f10f5 0xb02173c67d04ce 0xa42160c29b10be) (w 0x222011c023005a 0xefc1dc802d8012 0x92605a82488523 0xb2175c34d1309))) (q (q (w 0x2b12177c3bb0786 0x59c03d42f983fe 0x59e21e80e1158a 0x26aa17dc3490059) (w 0x8744f4430d840e 0x2f41f5802c863b 0x4221a0c249081e 0x42628487fb0372)) (q (w 0xb544d441b987de 0xb4e07582d285ab 0x19fa1a2c3f5093d 0xb9424f4349858a) (w 0xa4e14989c286a3 0xd5633f80010d01 0x1a02002c3d70009 0xfcc1534363858a)))))) (q (q (q (q (q (w 0xe9c20142a785b6 0x133447484f085b7 0x21e40a580e686e7 0x81429682ed049a) (w 0x9bc3ce87b881cf 0xbb623f85fa84df 0x11cc17482d70ac5 0x162427c87410a56)) (q (w 0xb5e2c584cd0996 0x29cc31d825702f1 0x6d20bcc54d0952 0x4620dac3e507ba) (w 0x145c0e141198b6a 0x384432843484af 0x129c27882b50a16 0x19c408d82610192))) (q (q (w 0x21341768875067a 0x11f415481a3007a 0x23a44f2403d8222 0x29cc277883d03da) (w 0x15a43b587730126 0x166a049c54d0a4e 0x46e29f859f0592 0x146428f892308a9)) (q (w 0xfd445b84d50f1a 0xd0c17d41a3853a 0x24ec0c0859e84c3 0xe0c14a84d50912) (w 0x15141c0851f0a36 0xe7c2da42c9852e 0x14fc17142ed88ca 0x1c12d42e3883a)))) (q (q (q (w 0xa6403f838284b7 0xe24437800885f7 0xfbc05543998532 0x178c30b83e68157) (w 0x25c04c81d28737 0x3a403a81d4812f 0x3a6065868a8133 0x7f41038a810e15)) (q (w 0xe8648a812083ab 0x5ce0b981770f91 0x2e20bbc0ad0e01 0x32c067850111ce) (w 0xc21d3c1c3038e 0x12141714031805e 0x15642c8817085c7 0xea6130840a82e3))) (q (q (w 0x66c0e2815309dd 0x7c07a4153840a 0x13bc0aa82448777 0x3341a242458336) (w 0x18021a2c6550636 0x18f43fc834500fe 0x19f41d6833f0d1a 0x2b44b18403080a)) (q (w 0x3bc34085bd0d1e 0x582077c67f087a 0x14ec2d0854107de 0x127a1a2c6550b72) (w 0x12ac05b82a700ba 0xe021dec3ef0a82 0xbcc28f85e70122 0x2cc15c840d0922))))) (q (q (q (q (w 0x3bc34183ef0a82 0x24621e85bd0d1e 0x9841c680a90741 0x267430042b98cf2) (w 0x12bc15c83530703 0xcb43b084f30962 0xef4206863d0e7a 0x10f42f980910166)) (q (w 0x1a3c1f783450d1a 0x24607786830b7a 0x197433b80a90639 0xef215cc50d07de) (w 0xc15c863d05d6 0x1a3421e83ef0122 0x1a3c0778683068a 0x24633f83630b7a))) (q (q (w 0xb32077c2230e3d 0x195439d868f07de 0x25cc34185f106aa 0x19fc33e80910d0e) (w 0x92454882ea8447 0x1514040844d093e 0xae605b805d0ac2 0x1a0c15c82230ced)) (q (w 0xd5433f867d12e6 0x88e04886870be2 0x1cf4001820703c1 0x7020f0c2230c7a) (w 0x15f42ec854b0996 0x52e0a587be8383 0x178a111caaf0cf9 0x116c2e7829d06a2)))) (q (q (q (w 0x132c07080bb089a 0x1b400d85530986 0x3bc3bb858b03a2 0xd1434788310e9a) (w 0x1a240e682230d06 0xd542a2841d0cf2 0x1a3404886870be2 0x7f451f40bb83c2)) (q (w 0x1d0426581c10396 0x154c077858b1012 0xb9425c82250b12 0x1a3c226849f1216) (w 0x19e434483450332 0x19fc2a2852b083e 0x2040f0868d0a76 0x17c41aa80bb0cee))) (q (q (w 0x1a0a05dc0910d0e 0x2ee33e80bb155e 0x18020ccc3630cfd 0x1074417826105c2) (w 0xb820e0c545090a 0x107430082c10eaa 0x6644238545090a 0x78604886870176)) (q (w 0x604292853b122d 0x157441b82e303b6 0xd7c002868f07e6 0xa5c0e0868303c2) (w 0x2ec0cc85450baa 0x1a240488687083a 0xcec2e640918cf2 0xf1c32a82cc8177))))))))) (q (q (q (q (q (q (q (q (w 0x2a9412541818122 0xf5405689c5066a 0xeac25941c1879a 0xf4c05d8289148e) (w 0x19fc33c833b0796 0x2ee34384c508d2 0xcb419e89850c79 0x53e262814f0ec2)) (q (w 0x178425b89f70965 0x19e43448289029e 0x72a0a7c67f078e 0x53c27683371042) (w 0x131423486790d12 0x24405d83dd0d06 0xf940c08687083e 0x2b3c34340bb8122))) (q (q (w 0x29141ef414f8456 0x10fa0edc4c506e6 0x19e419b87730c4a 0x4bc34384c508d2) (w 0x2ec11983e507ba 0x107c0488181029e 0x11a40a780bb03b6 0x91a05dc1810d0e)) (q (w 0xf94048412f88be 0x53c0db8606829f 0x131404989b50962 0x1a1c33f86790d12) (w 0xb3a049c54d0302 0x17840a7c3dd07ca 0x15a44da81ed0466 0x55433c8689098a)))) (q (q (q (w 0x14ac3ea854d0ada 0x1a1c04880930cfe 0x17dc09c40938302 0x247c2c385d709f2) (w 0x76c3e3843e8273 0x131411282450272 0x1a2404983dd07ca 0xdb4048841f0cf2)) (q (w 0x24e05d81810d0e 0x24e04981810be5 0xf1c32a82fb04b9 0x266c30040bb8122) (w 0x1a3c04883c70a82 0x1a3205dc0bb0126 0x19fc05d867d03d6 0x2ec15d867c82ab))) (q (q (w 0x84c0e0800283c3 0xeac52384c30b3e 0x25ac19d81e1074a 0x1a240aa85610ab2) (w 0x2441e3841f0cf2 0x24c34785410302 0xf5433f80bb0cfa 0x81c00141558122)) (q (w 0x14043ef80028383 0x604343846d0886 0x1a3429880bb0cfa 0x1a3c0aa8683068a) (w 0xc3c18a867f0126 0xe5c1cd41818122 0x1a34298818101aa 0x19f40aa8683068a))))) (q (q (q (q (w 0xdb4049868f0176 0x24433f86790d12 0xe02048c67f06c6 0xefc1dc849f07da) (w 0xd2434080910127 0x1f2400d87508177 0x2441d186328037 0x19f405d86830676)) (q (w 0x55629c82de8177 0x19540c0c9890635 0x66400186770176 0x2441d18997078e) (w 0x2441d183788333 0x66432a811283c3 0x1a02089c1e10176 0x2441d18113045a))) (q (q (w 0x1a0439386008123 0x2ec04886830692 0x7f407781fa8123 0x1da4346850d0afa) (w 0xaf417e848f02f2 0x1dec22e83c705ca 0x14441cc80030d1e 0x1de4437893f0706)) (q (w 0x4c14c807f008e 0x19e434480930c02 0x24e04886850cfe 0x3c205dc2f50c01) (w 0x1fa42ce821707aa 0x101c1d289c90326 0x1a1433c85ed067e 0x2c431e867f0122)))) (q (q (q (w 0x24c34180bb014e 0xf040c6868c8127 0x2ee04886850746 0x20ca089c33b0889) (w 0x11d41738ac912f6 0x19fc04886850cfa 0x24ac1c7858482f3 0x13c40ca80f10aa6)) (q (w 0x3c629a81ab09da 0x10ac213800d06cd 0x1a1c2a28451082e 0x9ec07884c3098a) (w 0x1a2415b82b10032 0x11d433f85350cf2 0x1e5a078c0910d0a 0x242c07781cb044a))) (q (q (w 0x18f405d8985078e 0xcec19b833d0d06 0x1a240bc80f1065a 0x19f424982e70cf2) (w 0x2ee04886850126 0x12b421680d30005 0x19fc17385350176 0x1a14049867d08ea)) (q (w 0x90c27840bb8122 0xd9c4538311128e 0x34e23a833b0562 0x7c40a083db0af5) (w 0x34a078c3c10b42 0x11d419d82b10032 0x1a0c451826f0033 0x12a4346800301e2)))))) (q (q (q (q (q (w 0x14d432a8689094e 0x19f423a867f05ce 0x1a3c04886850126 0x19fc29a82ff0176) (w 0x24c33e847505ce 0xaca049c0910d0a 0x17b41aa40bb851a 0xea2048c0910126)) (q (w 0x24e1f785a10476 0xe7a005c3b70015 0x1d9438e40d38906 0xc7c45c40f18dd2) (w 0x260c17685de82f3 0x64e3d386fe831b 0xaca0ccc2670de1 0x1a5200fc017003e))) (q (q (w 0x86408a41e18036 0xecc2d08ac90c26 0x129c17881d5065e 0xdac27f8359084e) (w 0x71c0ff86f11066 0x15841fd89830332 0xc0d7852d0802 0x1b1438381d708f2)) (q (w 0x1d7a0ccc003035e 0x6a20f5c423057e 0xafc2b3407980f2 0x14ec2ac802b0846) (w 0x722015c01d0326 0x1e41fd802b0b42 0xc042bc402b8332 0x81c16a40798aee)))) (q (q (q (w 0xe9c3dd82868327 0x14040d881b3019e 0x6ce23881c70386 0x139a0e1c4630cc5) (w 0xdf41ca41fb843e 0x88e49c86ae8433 0x8ce37f801d0e19 0x1ac435788070001)) (q (w 0x114c1528456848b 0x1abc16286b0850f 0xa9614b8872851b 0xace323801d0c91) (w 0x95c0e282d70969 0x66c12188090b66 0x73c279838d0482 0xb4386890b01de))) (q (q (w 0x9241a083c7065a 0x1c1c2078269017a 0x5dc053852d0d8e 0x1aea05ec47d094e) (w 0x2f432440ef867a 0x2f6253847d01de 0x14b4381826705fd 0x5de2d0817681df)) (q (w 0xd64184833b0b89 0xdac1b4824306de 0x1b1c3838561114e 0x15c42b984a70a5a) (w 0x1622124c0bd08fa 0xc240e58553072e 0x90c11f81ff040a 0xd82121c43f0a5a))))) (q (q (q (q (w 0x24432781cb071a 0x10742a38a890a4a 0x13bc4b784c30352 0x6b421f86c70e0e) (w 0x1ac429681c70362 0x20220d6c47d0db2 0x6b4120819b0516 0x71c27e81b114e6)) (q (w 0x1c1c386843f0486 0x98c23e852d0d8e 0x15c423e80ef02ee 0x92425380bd0ae6) (w 0x15642d08574817b 0x5de12781e481df 0x19ec1078a5d01f6 0x7542bd875d0f42))) (q (q (w 0xf0438185290cca 0x4b60968090835b 0xaf2120c2790525 0x1902121c2fd05ee) (w 0xa32124c6b307d2 0x11fc00042639086 0x116022809084d3 0x29aa094c1290121)) (q (w 0x3e408e42798f0e 0x3e62e880d10f9e 0x1b9a145c5db096e 0x174a149c6e10c86) (w 0xb1432342b9815a 0xf841e742bb8c92 0xafe40387391122 0x167c0e584c3119d)))) (q (q (q (w 0xce420183c7079a 0xb2160c4070666 0x72a16fc3f307ea 0x2b41028ab711b6) (w 0xeac1d2800305c7 0x8844c1823d0582 0x15042ac86b9042e 0x50435982bf015a)) (q (w 0x213c10e821312ba 0x85c45d81ca847b 0x101c12383330672 0xafe0cd8195015a) (w 0x17ac173c66d0395 0x5b41d283ab0562 0xcec279819b09da 0xe941d582e682db))) (q (q (w 0xac61ab82da8337 0xea16dc2c50df1 0x12740f9403b87de 0x18e2a0806283e7) (w 0xa9a092c5330249 0xefc17542a78a82 0xb261fa82c885cf 0x1772166c0070599)) (q (w 0x150426942eb88f2 0x9be29c826e85db 0x42217bc0b50681 0x15040dc41098a0e) (w 0xa1e29f82868373 0x9aa06ac53101a9 0x1534113426b8a7e 0xbee24b8366844f))))))) (q (q (q (q (q (q (w 0x24208cc9830231 0x121c04841a7834e 0xbfe244809085fb 0x242091c1230121) (w 0x13c04840498092 0x3ee07d8090809f 0x242081c1030121 0x36c04841018202)) (q (w 0x3fe07f809081b7 0x242093c1270121 0x44408540918256 0x436088810c8217) (w 0x124a06ec11101b9 0x444248412b8222 0x446088848e8603 0x58a114c2291049))) (q (q (w 0x100c203830b06ae 0x1ae295806a82c7 0x4a2185c04f0121 0x152454a430f809e) (w 0xc5607f80888623 0x151c2cf844f13fd 0xc7607f88fc8637 0x177a022c0450111)) (q (w 0x84032432f9072 0x1f4044402180d2 0x1a60228065810e 0x139a19ec20307b1) (w 0x20c0ef433f844a 0x81451f408381fe 0xd1602480868683 0x20404389db0111)))) (q (q (q (w 0xd462ad840c8693 0x5fc18f82e10111 0x15144238485083a 0x147c0f4838282ff) (w 0x150442b82970a46 0x254413c41e98102 0x13c38882970592 0x9e622e847f08ce)) (q (w 0x3fc42082ad0d65 0x4dc06e843885c3 0x42e088810b04ea 0x12141a9c5c30e1d) (w 0x42e0e681af0216 0x4440d082750be9 0xb8408586b3020e 0x147c286827901c2))) (q (q (w 0x1e1c1218541070e 0x3341c183f50012 0x42e14c804700fe 0x61c088834b1361) (w 0x1e1c1fa81e703d2 0x37409b8058830f 0x9d415e84390696 0x1acc0d783530486)) (q (w 0xe1c28f850d030e 0xe0c1fa80090a82 0x11c3b18299019a 0x240c472400980fe) (w 0xff42f484c30a02 0x40c22a405981d6 0x38430540dd8536 0x1314251849b078e))))) (q (q (q (q (w 0x215c080879881d7 0xc5c18e41878102 0x7be0f7879e83cf 0x12da13cc06f0f35) (w 0x7e40484299866e 0x51a0f2c1df03ca 0x1bec0de81df01f6 0x223438b40fb8dba)) (q (w 0x1cca0a3c36d037e 0xc0dec207032a 0x7e61b681bf0e2e 0x1db2170c0010de5) (w 0x231439b40118022 0x9a4379431d90ba 0x1f94197841a8697 0x12bc092882512ce))) (q (q (w 0xc82092c2290962 0xb82197c10105fa 0x1b2c114812509d6 0x6fc38b81f90e26) (w 0x1174170412586da 0x192c024818f025a 0xd2c09280c9034a 0x1f603e86348193)) (q (w 0x4042cc89790b2d 0x1e040ef81370a3a 0x1acc2a1807d01f6 0x3244b382130cbe) (w 0x51c38c86670696 0xdb40df85a70e2e 0x70445f407d8006 0x4960f281288193)))) (q (q (q (w 0x1e208cc3f70231 0x1e611c828f03ee 0xb32094ca710111 0xcac094414787de) (w 0x24c1f781f10016 0x1ca409f86bc8127 0x77402f41298e6a 0x28043b0818f00ce)) (q (w 0x28c14241c18986 0xcd445d89630bfe 0x94a051c0ad1292 0x101c1d1857d03fa) (w 0x77632282b90a5a 0x7740d38315024d 0x1c07d85590a82 0xf1c3ff828483ef))) (q (q (w 0x22ec4a489630bfe 0x7040fcc0ad066a 0xcec50886410092 0x37c35986ad0d5e) (w 0x15641b680730a82 0x18d20e0c5a70a76 0xae444182130106 0x3fc31a40838c96)) (q (w 0x7dc04181a7024e 0x3ec02284bb01b6 0x14ec00381c10102 0x3fe00185a7091a) (w 0xd941378019056d 0x7043f8833b0d6a 0x37c35986ad0d5e 0x214a0e0c36d00e6)))))) (q (q (q (q (q (w 0x1d4c188859101c2 0x1504290851f082e 0x36c21941f78102 0x4b2114c53b0976) (w 0x7740adc15b02be 0x3ec2ac8541008a 0x1bd20afc0070102 0x222402a83070336)) (q (w 0xc4413d866f01c2 0x57c286850f0716 0xae42038405078e 0x3ec11481490a82) (w 0x191406f80070102 0x9cc014805e80ab 0x69c096809102ba 0x15404140298092))) (q (q (w 0x1c04080fb0052 0x1561ba81f88053 0x1adc0e080b10c82 0x37c35986ad0d5e) (w 0x15044c185a70ab2 0xa202fc36d00e6 0x169c06f81f701fe 0x17c1b680731306)) (q (w 0x108421288228053 0x291c11082170606 0xa142fb84ed09e2 0x7e42ff85e30986) (w 0x258c1c783ab07aa 0x1bdc19d80ad080e 0x37c01487110dce 0x260c2d385590ac2)))) (q (q (q (w 0xdb403985410a5a 0x101c10889de8053 0x12ec29d80a70c8a 0x3ec2d385590162) (w 0x21fa041c0070102 0x192c0b288830246 0x9dc04180b10422 0x14ec25d80db0872)) (q (w 0x20407d85a7091a 0x37c0fb80a7000e 0x36e18a81e48107 0x69c2be86451465) (w 0x156406d812d02b2 0x1c07d815b0a82 0x1b940fc86f481b7 0x163c1c5827b1112))) (q (q (w 0xc440f180e10b22 0x156406d850d0a1e 0x3ec11485411306 0x37c0fb80070102) (w 0xdc17d40db8b4e 0x9fc058864b109a 0x99c20c81c304de 0x36c37986e30e1e)) (q (w 0x37c0fb80830452 0x1c04080fb0b4e 0x193201bc045014e 0x1b9c37b80b100aa) (w 0x17c01480370e22 0x37c1b6854100e6 0xa64c185a70ab2 0x1bc201bc045010d))))) (q (q (q (q (w 0x23444bb86e100aa 0x2c42ac82b30c8a 0x1a40df85431306 0x37c014805592ba) (w 0x91a014c0030b4e 0x2304374405f8ee2 0x230c109828480d3 0xcd445d83c70bfe)) (q (w 0x1abc056894912c6 0x1cc4c180290d5a 0x22ec171408386da 0x92c0ff84bf032a) (w 0x172c1098983048e 0x9ca06dc541026e 0xb402480b100a2 0x63c4e4865b0c8e))) (q (q (w 0x84c056824b01b6 0x3ec09b813b0b96 0x150400380830102 0xdb4039802900c6) (w 0xfd416c87b68107 0x4dc09d865b14d6 0x20c359808101f6 0xa4003854100c6)) (q (w 0x16c202ac0df00aa 0x1abc031c6bd0446 0x25242ff82848107 0xf1c1c785370426) (w 0xcd419d8963080e 0xeb415f824c81b7 0x2b406d86ed040e 0x2a1206dc0811306)))) (q (q (q (w 0x934158891504be 0x1bf410380ad1292 0x14b44c180db0dbe 0x1c04080fb0292) (w 0x1cc02a80290106 0x140406b402986da 0x72c2ed827f0b92 0x35424a833d0107)) (q (w 0x6f407d82570292 0x1c5c04082070632 0x1bcc38886e30d66 0x1c1b680730052) (w 0xa602a852d1306 0x47c36f86570de1 0x1f438040d7809a 0x15401480d700fb))) (q (q (w 0x435840298006 0x235c16740558d5e 0x260c051898681af 0x22ec0ff82e28147) (w 0x1b9c123894b097e 0x7344c180a3112e 0x2b406f8069035e 0xed422080f68147)) (q (w 0x2adc4fb83cd09da 0x256c4a48963080e 0x252c4c18819015a 0x1b7c37b833b035e) (w 0x158406f80690146 0x81c4ad40db8052 0xa406d80a30dfa 0xd6408982b68147)))))))) (q (q (q (q (q (q (w 0x1db41b58369001a 0x4629689830022 0x1bc2d7866d0bb5 0x87407987510682) (w 0x444a589831032 0x1b8c3ef80db835e 0x28c38986f30e22 0xa406f81af0a5a)) (q (w 0xeb40b140298006 0xb72051c52b040e 0x1ed435740f38722 0xfbc003856e81ef) (w 0x273c35e40ff8a82 0x20403c4113808a 0x3fc08484db05b2 0x1564063814103e2))) (q (q (w 0x1e61f781130b42 0x16842b787c10075 0x129c0d640ff8ab2 0x3fc0eb82670386) (w 0xa3402685430b42 0xb1406f800700f2 0x2cc05540798052 0x36a055c5a1018e)) (q (w 0x2ae06f80ab0e5a 0x1e4055870701b5 0x1e601482c501be 0x1e4055c0270e51) (w 0x245404140798052 0x14ac3f280e7032a 0x20e24a82571306 0x22206dc0d5040e)))) (q (q (q (w 0x39e173802d133a 0x2acc06d80a90c81 0xa9c1f780b301ce 0x1ad206dc41f008a) (w 0x1adc06d80e785aa 0x11410380b31566 0xb5404140db861a 0x192041c0d5040e)) (q (w 0x2cc05482bb0092 0x12418680548093 0x7cc06d81750106 0x12603c802901be) (w 0x7c41e0831f0821 0x1e61f785a1018e 0x20e2d083c105ed 0x1c1fd856505d9))) (q (q (w 0x1bb406381f1064a 0x1ab2054c2c50dc2 0x2cc0228ab30db2 0x2a410382c50dc2) (w 0x12600180290092 0x19c02980570059 0x29c02f40218042 0x20432e8ab30a46)) (q (w 0x15c36c86ae80af 0x17e2a083ef008a 0x29c05a88830c8d 0x1bf40a080790426) (w 0x124001805f040e 0x140c0e3405f8052 0x1bdc29686f1063a 0x132407a40678dbe))))) (q (q (q (q (w 0x141403b88990f56 0x1dbc283853b06ee 0x1bf42d085590056 0x7f4103820503fe) (w 0xa0c37c80df00ce 0xc37b86df0de2 0xa6024805f0052 0x15041f7804500ad)) (q (w 0x12600581608057 0x2724126823d0445 0x2c43208249034a 0x8202bc6b3014e) (w 0x1fa42028641065a 0x22418b8383078e 0xaac0568007019a 0x8f41254021809e))) (q (q (w 0x2b4010818f049a 0xa4359805700c6 0x15e0f380888043 0x8601080070052) (w 0x143401682430651 0xc5c1c1838707ea 0x214046808f019a 0x17e00380d90a82)) (q (w 0x2c402f89ad0ca1 0x29c4c180a301b2 0x84014804f01b2 0xab417a863480bf) (w 0x86010802900be 0x93202fc33311b1 0x88410b82e301ae 0x12fc02f85ff050a)))) (q (q (q (w 0x96a02fc8bb1306 0x81c01580e70e4e 0x602015c0930226 0x8401583ef000e) (w 0x1c02b40218052 0x2c44d686468057 0x1abc4c486af010e 0x84014804f0056)) (q (w 0x15e056805e8043 0x19e38080638e0e 0x47c39440778002 0x1dc23387110352) (w 0x13c03240778042 0x19436c805480cb 0x20b402640798166 0x1e40fe8207010b))) (q (q (w 0x19203cc2c50e06 0x28e014808d8166 0x1544d680830575 0x1e40c9804d0146) (w 0x1dc0ba84670052 0x197c35740778042 0x191c058806480f3 0x197c37986af0082)) (q (w 0x1dc01086f10052 0x1bc405180788053 0xc014802100ee 0xc2412a84f28043) (w 0x119c0d440298c76 0x19639c80548083 0x1de38886430e01 0x228c00c816d05d5)))))) (q (q (q (q (w 0x1acc35a87f104de 0x664c186ad0d72 0x2ea03cc0f100ad 0x16ec522803f0662) (w 0x16dc2d486950bfa 0x26b400f875100de 0x1c3c1378819043a 0x1e201fc6e3003f)) (q (w 0x10f401f845d05fa 0x6417e845d06da 0x664c1845d05fa 0xfe35c80570d65) (w 0xbe2034c06900ad 0x256c0b4801b025e 0x2064056821d1342 0x20e374805680f3))) (q (q (w 0x18d2034c06908fa 0x38422b80a38546 0x7c29f841d1032 0xfc03486e308fa) (w 0x260c010843d0032 0xb14031401986da 0x6403e8019003f 0x107427480888033)) (q (w 0x1cc02b403f85fa 0x222054c36d00d3 0x77c29082010546 0x204188803f0f32) (w 0x6401081010a7e 0x65c2918218816b 0x107429d82290a2a 0x40417e83210fee)))) (q (q (q (w 0x217c01781248177 0x107417e8321050e 0x18a017c1010a7e 0x1f401788930002) (w 0x660108019016a 0x18e00c81470041 0x1c07f830d0099 0x91416280210a7e)) (q (w 0x13205ac0630032 0x2d438181990326 0xb1403182450dc2 0x20440140b58032) (w 0xbc01040c787de 0x1d7c2878176819b 0x1684211800b0eea 0x3343818193009a))) (q (w 0xb1405a810100c6 0x8429f80070032 0x175408180888033 0xb243c3802c80c7) (w 0xa5c17f804f12a2 0x3360108019016b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6980034645),(1,52),(2,69826102698050),(3,163),(4,5172569111055954951545414887055401),(5,139103322218702),(7,6571787945108127219751975408402441),(8,307041170114299709283891585029),(12,1148527861846941736),(13,34088551882759),(14,16979255381),(15,117654254428213),(16,17114644520),(17,70126220915305778919956615),(18,4058752127208774164559),(19,139103657795686),(20,20771378196851228430582132252265005100),(21,118210990366760),(22,14631420108),(23,77077544427636639535652904),(24,9076694405056833142919),(27,10738647080),(29,1148541615004549206),(30,1108011407313805329),(31,1040457422433869864),(32,139103657705577),(34,1122344),(36,5192928284428498160182274318516386),(38,16913186940),(39,13490004008),(42,117659958837302),(43,58280626528309),(44,5172633486054134205238603736866857),(46,8302025743298712567953),(47,477434892519907360),(48,62871743399174749788635270),(49,1040457422434017320),(50,126458199982134),(51,1008923970047221813),(52,436896448559628341),(53,6174711827),(57,7181353014),(59,1035951073959608405),(60,3911169164118422102056),(61,76775866388575340004229286),(62,15034138720),(65,900773257492889653),(66,9408870925615960129660),(68,134),(70,123708548505640),(72,1044931881714384936),(73,1148557008301646025),(75,30239925477403),(76,30239925542919),(81,1040454673654931552),(82,83021651173429),(84,968327251903299637),(85,126458937704550),(87,572010482681323537),(90,1148544913002537000),(92,2353021977261412141442458263273476),(93,631425893117061770072116445224),(94,5132036479801309560133411154599969),(95,572013781216280623),(96,13356015750),(97,968378385771675814),(98,69826370822199),(99,1148541614467506342),(100,8388943904),(102,1148536108184150056),(105,328789163828887559),(107,32039854985043497655418929),(110,8781695141206379520040),(111,15436677225),(114,68726725247029),(116,4021858611570007154696),(117,7932924192898811756647),(119,9408979022453854183644),(121,522471439086608434),(123,100062068400212),(124,8052374135009219403103691220566057),(125,9408663730892552978472),(126,17046683735),(128,127005875298344),(130,1044962119425319062),(133,631417127814447626470826967093),(134,1035923583015108649),(135,12684083241),(136,128108541542441),(138,17047404670),(139,274854124593013465284138573829),(140,262462330939540111768424693766),(141,9408911461311812714686),(143,68725986992181),(144,33551491928950896100589612),(147,792724804889280552),(148,76776087740470080383131689),(149,128108407095337),(152,876585),(153,3691372576),(154,626472017819337763989004935350),(156,172881721430971722680908198335741566500908),(158,57180980633648),(159,572013781216305193),(160,1148557008301646014),(161,262468981064691778740520271876),(162,77380587498686663618895913),(163,140203236532439),(165,4279914871318385139757),(166,119861130412236),(167,15053115179580162408514),(169,4280140078237788553261),(170,32039928803546089866567686),(179,345767763258634889695437556463690940997638),(181,571990141984759834),(183,15435874391),(184,631425893596650097140116676770),(185,61026586763311),(186,15436791910),(188,9076843046387410673871),(189,139650795970704),(190,8560320688878868045960),(191,1144041314314805449),(193,76775866388575340004491462),(195,1040449724912951336),(197,139654017433743),(198,144297005019182631150448742424893144055812),(200,1819512527668027438),(201,8389435445),(204,9335079445721493610551),(206,572016533216559145),(207,4026867729),(209,9408884439713444389047),(211,97318390079528),(212,139103657705574),(213,8523726907),(217,2353021988444455646778186919149609),(218,38387305910391853193617452),(219,8523825199),(220,77380661398322226696741064),(221,2515306024981997740813762331000898),(223,139103255052384),(228,1144053409075953751),(229,262470492037476332793191841836),(231,59380607877161),(232,572008833883758630),(234,77379960331966627763953717),(235,139103523487844),(236,1040453574143320214),(237,572014334193565743),(239,104465886920854),(240,16948995738812707946740435164724346884),(244,9408879927316784275622),(245,77078356151939224693080148),(247,7932775561465181298750),(248,1148557009174143191),(253,69827377422389),(260,347126400342684525696321383179562964672662),(261,68723033874473),(262,70126220825214540153864254),(263,139100905914530),(266,572013784102264905),(269,71939609689777462985670839),(275,69827377463343),(278,6510313559),(281,139654957023358),(285,140204712927451),(288,8412683685344585523335),(295,12282159190),(296,9298122839000980299817),(299,46733271146501),(300,9371513496330056687701),(302,14161297542),(304,123709689569481),(305,963870384339263575),(306,463901001746030614),(308,5839167529),(309,5172633488774476053746941877870742),(310,15503646887),(312,213862125658156),(316,2150098844510410864821968847290372),(318,53332421566486),(324,37782953658532082238308398),(325,11327853224224823142456847554874268314548499218473),(326,14362787894),(328,15101305038),(329,1035945575461855304),(330,9408884439714182586569),(332,307042076661072453267787989036),(335,574474001885821943895132921909),(336,9408879933364500881543),(338,9408879932815282159817),(339,1148544363515273416),(341,1761431),(345,139102583390224),(348,15033565217),(349,14362476560),(352,190836492476256271991277138913165055365270346119102496),(354,712789),(355,1567320846489067599),(357,69827176546359),(358,15503966423),(360,139653010940109),(361,56628540153892),(363,21103644618595827572617410329906200629),(364,131406069620886),(365,876631),(367,140202699579596),(371,123709957972113),(372,314471832664633096645871386660),(375,16980353230),(377,9003056068993060839629),(382,128108608659496),(383,128108608430120),(384,128108541313065),(388,59380607868976),(389,1044945626281066536),(390,8389058613),(391,1044945625609961512),(392,118209782366374),(393,69824827482185),(395,118210990497954),(397,631424986422665533903313756327),(401,122608969900183),(404,9335151509363517784252),(407,1040457421293019176),(415,8523849781),(416,4161183789),(418,87970997739560),(419,3691323409),(420,14429905056),(424,40878466961410821040019089664431931552),(445,69827377741886),(449,122060220711062),(452,1013428127551529110),(457,76171329691790631067287752),(458,9408695262138332397718),(462,76775866352537745550262422),(474,307041169708493863709275947074),(477,262464748901864310168371920935),(507,30240126869509),(529,1148557008704381135),(541,631419546256333135290557579426),(547,51682885648391),(550,1108009218089869462),(576,4161085457),(586,68725584339004),(592,56628540252201),(594,454910296507981865),(597,1013431976714641553),(601,50583239761993),(603,37480722248663321169739820),(615,572014334193418278),(622,139654017433791),(624,8560329705973458854023),(627,69827377479733),(635,37480537763218633274179632),(650,140200551833772),(690,1139532215182164040),(692,4612235521360984342605),(693,563017031415742509),(695,77078356160945324436471970),(718,59380608016401),(725,127005875388551),(726,9408979022453115568290),(727,1787965337157812228),(729,1751958533056086060),(730,1823994134176776196),(734,8523669598),(736,217710416355372),(741,77380661434359820144066734),(746,1040457422434017446),(749,1783483730447679532),(751,1819512527466643500),(752,1842030525603495980),(764,15436906601),(770,224307217989731),(772,125359358812256),(776,37480611550193828399530053),(782,9335097462319832735945),(783,1097812),(784,17046749310),(786,307042076661112988414421516332),(788,7785111605),(794,15033483360),(796,495452590436827177),(801,6912925781),(811,6510272585),(814,122060220809399),(815,5838921781),(816,8560329707621518287023),(871,571987392802971689),(875,69824827285557),(876,4026982453),(885,69825901322327),(893,1148522920622260386),(915,1031448024156020871),(930,8523317280),(931,69827176489022),(935,51682885394454),(936,34088551882774),(940,68723637919785),(950,3691421732),(954,77380661434351571055337634),(959,77380587570808036982833302),(970,1153060607593250925),(972,116010759012502),(973,262463237855265752722788368388),(975,69825901346878),(977,69825968529475),(979,8523538487),(982,1040445326731427912),(983,69822679760934),(985,8523218976),(988,55528894382085),(990,77078245444448234050519202),(992,1153060609606852813),(996,34088551882790),(1000,55528894308390),(1001,20605265269624962039032705512294940713),(1003,69822679785510),(1009,4279923881266553200681),(1010,68723033899040),(1017,307042076882487434695424983106),(1018,139651399532649),(1020,1139536613565079697),(1027,109963377451062),(1029,334869421927155714342669342632053876006948),(1031,9445881522749001547966),(1034,69825901289545),(1035,67707446857794294348103816),(1036,3691421734),(1037,68727664451629),(1039,6510051369),(1043,69827176489054),(1047,1040455223679312073),(1049,55531042127945),(1050,4161241129),(1051,1148538315932745878),(1058,572014334193483838),(1060,35062243352584862363623495),(1061,463901001410486280),(1063,17047142463),(1064,69827377725500),(1068,126457259827241),(1069,126452360929364),(1072,69827377815646),(1073,9076870067985376133286),(1075,3800484189480675614761),(1080,1148541614467629206),(1084,68727664902197),(1086,1148541614467727510),(1088,68727664771132),(1093,9335151509363249086587),(1094,8523849815),(1097,15302459497),(1098,15301681236),(1103,454896551270432809),(1106,69826371133495),(1108,9445881522749001416894),(1110,69822679760918),(1119,4026867744),(1120,58830852202569),(1126,121503820193874),(1138,9408965508355497582782),(1147,55529028624425),(1150,118210789040294),(1151,3837386691975651647561),(1157,8523595835),(1165,134702926586022),(1176,8560329699926614810760),(1178,906210193905181372407999758382),(1189,56628540227631),(1195,13429788191944442781740),(1198,139102583701558),(1201,53332622778400),(1202,110016271317446433922424869),(1203,68723637919792),(1211,6510272592),(1217,67),(1220,10133889077),(1223,8523218961),(1231,6510067760),(1232,6510010416),(1235,572025878663061559),(1238,450577),(1242,69827377815614),(1243,69823015346224),(1244,69822679785494),(1247,60480119504937),(1250,6510067772),(1263,9335178535360133562461),(1271,139654017433777),(1285,1148541614467629239),(1288,9335178535351274446865),(1296,4026966066),(1298,9408979023553500029150),(1314,57179973738535),(1347,9076870068535266394151),(1350,963883583378350217),(1355,463904850171043881),(1366,7896134315035445354647),(1371,1842030525804879918),(1373,1044949476249747601),(1378,262474118076930293647676858374)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2509049 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x7e066801f00f9 0x2440ab85150875 0x40417f804f061e 0x21c4011825c819b) (w 0x8e4178297054a 0x35611d861d0299 0x134066830d0519 0x8c20e829501aa)) (q (w 0x8400c82ff003e 0x98420a40d5800e 0x108c005823b0166 0x1c0c0c9804d0b42) (w 0x6417f802301aa 0x7c16280070042 0x168402440198006 0x1e4357401f87de))) (q (q (w 0x10f400380bb0047 0x1bf437986f90042 0x16c40b40498032 0x191c14e82a3034e) (w 0x1145088209046e 0x148429181df01f6 0x1c18880810a1e 0x6444a85590de6)) (q (w 0x6437e80210202 0x1be4010843d0046 0x2d400c80490de6 0xebc06b40238042) (w 0x93410b838f07aa 0xcec4e28963080e 0x2d436f4049815a 0x1b0c37c804880b7)))) (q (q (q (w 0x643798023040e 0x8e00c802100b6 0x1c06686570dbd 0x1bc407b80190042) (w 0x8e00c80230de6 0x7ac28785ab0c3d 0x8400385a10eea 0x1bd2024c0190046)) (q (w 0x12437e802f0326 0x8c00380cd018e 0x12601081010032 0x840a3865f0de1) (w 0x6401180490d5e 0x8e1f5814c8033 0x13ba00cc0190005 0x239426189bf0532))) (q (q (w 0x8140ff82130442 0x15642b088bf0496 0x140431c40498342 0x12dc0748153055e) (w 0x130c4df84ef066e 0x84c10b822111ca 0x16e0d085590ac2 0x18942be83591199)) (q (w 0x13bc19b8331094e 0x6842b0852b137e 0x20d40fe834110ce 0x2ee07680d2816b) (w 0x1ef425d89df02a9 0x2d40fe84c3098e 0x14ac003805b106a 0x2ec29d88670ab2))))) (q (q (q (q (w 0x202a02dc0190342 0x15f40fe81b30196 0xf0c0d0855902e2 0xfd41f9802d0972) (w 0x219c387853b00b6 0x1c4435986e30102 0x1cc295800700ae 0x21644c18541003a)) (q (w 0x74034405b8032 0x18d4085800880d3 0x6402d80690013 0x16c02b870080b7) (w 0x13200ec01d00e6 0x16e00e80a9023e 0x81c00481b30dc5 0x1c4438b80770416))) (q (q (w 0x7402d86cb0e26 0x15a004c0190a56 0x1c4200ec0190262 0x64004801d0942) (w 0x146c13d80588013 0x1662a083850706 0x24c0dc81890b59 0x15042d08a250282)) (q (w 0xb9c1c9405b87de 0x219c390803d0ca2 0x1c18b83010dda 0x282c32e850d0a3e) (w 0x16c1f785410d7a 0xf600380090032 0xb414884ab054d 0xa41738289060e)))) (q (q (q (w 0x125410b82210c82 0x81c1058759033e 0x43202dc3ef0342 0xc42cf8395030a) (w 0xc410987588063 0x1974040851b0a46 0xfbc2a0805b1416 0x11bc16280731306)) (q (w 0xf600c803d0012 0x166132806d00b1 0x11bc00483ef007a 0x1d64055403d8032) (w 0x146c29180310426 0x1504505865d0102 0x8743ac405b87de 0x1adc013872900d3))) (q (q (w 0x2400c803d00b6 0x20d425381d4807b 0x22a4261821309de 0x16e2d081a1144a) (w 0x13bc253891b01dd 0x172c40781850986 0xfc400585a10342 0x5d4237854300b6)) (q (w 0x12f40ea40778032 0x1dc10986fb106a 0x1c2d0805b0076 0x150c00c817508de) (w 0x12ac19886e080ef 0xc1c2638291137e 0x85c15d80290512 0x1c1c363819f0442)))))) (q (q (q (q (q (w 0x125416281a108de 0xa4a049c01902ea 0x129c198830504ea 0xa244df834d00a6) (w 0x85c09082bb0052 0xa44172819f0442 0x125404983f10076 0x81c10587590e06)) (q (w 0x1b1c03b804d04a2 0x6840ba846f0e0e 0x6401e8009058a 0x212032c03d00ca) (w 0x32c05c830d03fa 0xb4c3818015001a 0x99447b894b1096 0x1c1c0d08065035e))) (q (q (w 0xb1401e81750d8e 0x2600c852b0012 0xa4407283070511 0x67c15d84ab0746) (w 0x1d641038221042e 0x5605486b2801b 0x1434287826b0729 0x83c01ec4a70652)) (q (w 0x135426b84ef05de 0x20d4109811b0986 0x6842ac847f000e 0x3e402440658032) (w 0x11fc110823f0b82 0x8140d0836d00e6 0x130c01e84ee8093 0x20da01ec5590236)))) (q (q (q (w 0x25431a808b0546 0xf411a86fb00a2 0xa8431a40518102 0xbbc0d1812b083a) (w 0x92c05382b900a2 0x15c03281fd0092 0x11fc004843d000e 0x54040836d00e6)) (q (w 0x1b8a024c0190342 0xdb4039804900ae 0x26fc4ab84ee8093 0x46c2d984c30c46) (w 0x84c11082170196 0x68441a889f038a 0xf426a82ee80a3 0x764024403d8236))) (q (q (w 0x12600480150102 0x1634277820f0f29 0x18d2032c4c309ae 0xc2449a4077820e) (w 0x11fc55b828b0c5e 0x2160ff82050342 0xa8c08388630e1d 0x7a2045c635094a)) (q (w 0x19404586e300ee 0x14fc003805705de 0xdb4039847f0012 0x68402483f5002a) (w 0x15c38b40158032 0x561b68073002a 0xcc401c82810569 0x2e400986348073))))) (q (q (q (q (w 0x1d6412b80a90442 0x260c29582070416 0x6400a836d00e6 0x7fc037818c802b) (w 0x14407187510682 0x6bc23f8819043a 0x1b8c00881a10262 0x14ac098800903b2)) (q (w 0x5400e801908fe 0x5403480151312 0x43c2be40498032 0xbbc29d84b9043a) (w 0x7438b870f0ab2 0x23dc1f983f5005a 0x6402480690032 0x9e43f14015802a))) (q (q (w 0x206410e80e30ea2 0x30a00ec1af0132 0xb3400440498636 0x19c00ac01507de) (w 0x3ba028c01904d2 0x1c0a032c53b0972 0x16c01d8065028a 0x2c2d0826908fe)) (q (w 0x2e29f84230032 0x12c01d805300c1 0xe4370834f001a 0xa2405c83070026) (w 0x88410b82bb0052 0x2cc4b3819f092a 0x11fc29582570416 0x81c0d087070d8e)))) (q (q (q (w 0x144004800b009a 0xc00a801904d2 0x7b411082c08013 0xc2005c24b0426) (w 0x150443e88710a36 0x6844d0400d87de 0x2440f86f28027 0x1fe408840158032)) (q (w 0x239418b82df1576 0xcb419d84c30dbe 0x16740e784ef0c8e 0x240d0847f000e) (w 0x1fca014c5590032 0x258c203813d071e 0x3c08e40318676 0x17bc31184b712ca))) (q (q (w 0x2c138822105e2 0xc40ff82050a5a 0x2e23f81a1047e 0x1b0c37c82130052) (w 0x6437e85590a82 0x6844cf80090dee 0x9b40f4400f8032 0xf41e389630dbe)) (q (w 0x6843798213047e 0x7f400c800908fe 0x3c4cf8081002a 0x1bf40d086f3002a) (w 0x2435780190012 0x32400c400f8006 0x24379800f015a 0x7c416c801e801f))))))) (q (q (q (q (q (q (w 0x12400640158a82 0x5437e87590426 0x197428d850d0a46 0xfbc00380030102) (w 0x3c00c80090d5e 0x340098018801b 0x462007c0090de6 0x26454b826500de)) (q (w 0xb3437b4015835e 0x11fc00783ef00b2 0xc00680190012 0x16d408b84ee801b) (w 0x111c1b880710016 0xd7413e85df010a 0xed410281ff0442 0xccc19c88bf0496))) (q (q (w 0x6841168977015a 0x1be42c086fd0ab2 0x1abc2a1847f0d86 0x34378801907a2) (w 0x1f92005c0090de6 0x1bcc00581a1015a 0x1bca005c0090032 0x2400580190026)) (q (w 0xfc4011400b8006 0x34003856f0f82 0x3e2ac800b0b42 0xf0400781450de9) (w 0x150c00c847f0b42 0x2e00180090016 0x2c357865f0005 0x1bf4004800d0de2)))) (q (q (q (w 0x1d3c0e3400b8012 0x1f94293809d0142 0x222007c759040e 0x4e20e848509c2) (w 0x24006800f0de1 0x640d080190016 0x17c37f40098006 0x2304004896307ae)) (q (w 0x3602b86fe8017 0x3e004873100ad 0x14841c5832708b5 0x20408083110f32) (w 0x1b7a00cc29d0a8a 0x1ca005c00b0106 0x7e24e84990596 0x162a005c0ad0015))) (q (q (w 0x224a011c22f02e6 0x2c40380df007e 0xc600487f48053 0x74201cc01f0009) (w 0x229411884c3150e 0x224c2a2841d07ae 0x2c018845d01be 0x260c01c400b8052)) (q (w 0xc64c180048053 0x1cc400e403b80e6 0xfdc4c1852d0012 0xdb401c800b0152) (w 0x6c3cd40399306 0x1b3c296821f0fc6 0x9c388403d803e 0x87c05281ee804f))))) (q (q (q (q (w 0x12e05b83448093 0x1461c4844d0059 0x72a003c007062d 0x30409340538966) (w 0x116022817b0546 0x15e03a806f0b5d 0x151414e83ed06a1 0x40417e845280b3)) (q (w 0x1f4c0ce405b883a 0x17e0d084c50dd6 0x1ca202dc54700b5 0x5e401640618352) (w 0x107417e813505e6 0x26c0fa40658a76 0x80c0d8890b0456 0x27c01140678a9a))) (q (q (w 0x25c12340238266 0x8c56281ff02d6 0x87c45683410036 0xb5a011c1af0f5e) (w 0x89448585890aa6 0xf9427b805280d3 0x14e0db858907ba 0x1bfc38c80390e19)) (q (w 0x2435f40398012 0x1d6004872a80e3 0x1c6203bc0090e69 0x6c451040838012) (w 0x24398408583fe 0x24e4ae86bc8117 0x25636c81510ed9 0x814296814b136d)))) (q (q (q (w 0x9e0138728812f 0x24c204cc1e10f91 0x276417809b84c2 0x1aba04fc0090e45) (w 0x832050c6f5065e 0x1f5c14f80e1078e 0xb6c03940a5843e 0x1b8416286de8153)) (q (w 0x2b616d87068157 0x9205ac0090465 0xb2c09c858b09f2 0x1bba012c21f003e) (w 0x2437f40b78012 0x1e8c0da88268173 0x119c4da85691036 0x2ee2a6852d098a))) (q (q (w 0x224c2fc81870e05 0x27bc04840c188e6 0xc94370804f0012 0x40402d832f007e) (w 0x144130817c8187 0x2042a4804f089a 0x30c388870501be 0x14622e847d0182)) (q (w 0x59c22984c30189 0x25c3eb801b01c2 0x13c04e40c1843e 0x117444986090e06) (w 0xd0c161409d88e6 0x62c01940c58f5a 0x1b4044829b01ba 0x13c3eb89b901c2)))))) (q (q (q (q (q (w 0x2408a8033818a 0x1f437086b1009e 0x31623e805108ba 0x1640c18323006d) (w 0x1bb40328565081a 0x107422e80b303f6 0x201c00487f50a8a 0x31423e80630dc6)) (q (w 0x9a031c051013a 0x14435b807503f6 0xbfc04d405180c6 0x139c0134063809e) (w 0x21e2013c075044a 0xda04dc54d0952 0x1f404ec0b3049e 0x13c17f8032818b))) (q (q (w 0x31435881990dc2 0x1f42c0809b0e16 0x2438640338e06 0xce3828033009f) (w 0x12c47e804503bd 0x11600481010102 0xb32025c82f00c5 0x1ad43578069078e)) (q (w 0x9c022801f1306 0x7c01140638066 0x50c419406380c6 0x2640168a4505ca) (w 0x1b4037805d089a 0x206400d87510ca6 0x2cc1e0884f135a 0xc3403b86ff0022)))) (q (q (q (w 0x2dc2a2808b1306 0x1d402280710096 0x144031809f0012 0x28c10d402d8066) (w 0xc440ef852109ba 0x40404081870032 0x8c35940198012 0x1c4438980330032)) (q (w 0x41200cc02d0106 0x1ec26c82a9155a 0x40402d832f0186 0xb620e82fd0a8e) (w 0xb435887070045 0x13c00c87050b02 0x60c1bf8036805b 0x2cc1e0840d00b2))) (q (q (w 0x2419f86bd00ca 0x1074022854505fa 0xbf4004801f0182 0x64016841d0a8a) (w 0x18a40b34027804e 0x213c40c83410036 0x242a2808b0a5a 0xbf420e804500e2)) (q (w 0x64016802700ea 0x20c3898022804f 0x1f4388803f0d66 0x13200cc0270032) (w 0xdb40fd80238392 0x8a013c5810032 0x642c0836d0136 0x2e400c82c50dea))))) (q (q (q (q (w 0x242011c019058a 0x1ec1928a8d0cc2 0x151c080805b065e 0xb6017841d05fa) (w 0xc9401689ef0615 0xa34050810100b6 0x9c00482fd083e 0xdb401180090dfe)) (q (w 0x640b78019058a 0x3f2013c0790047 0x1c32016c009134e 0x8c004802d067e) (w 0x14119402d887a 0x260c016804d015a 0xb621e80230012 0x10f40048731004d))) (q (q (w 0x9c14b80a4804f 0x8c016800b05fe 0x2a40024027887a 0x1c3412c822c800b) (w 0x10f401180090dfe 0x8c0138983000a 0xc40384005887a 0xdb40058073030e)) (q (w 0x10f40118027000a 0x8e3838030800b 0x9e00280210229 0x1e9c049402d84c6) (w 0x1caa013c027005a 0x1401086ff0c86 0xb2017c88d005b 0x1b7a019c0ad0062)))) (q (q (q (w 0x14030802d102a 0x6fc046802f058a 0x9c017804d0066 0x19c2b585e0804f) (w 0x14b41128745029e 0xb6103854d1306 0x89c44083b10e0e 0x1c342a686f1040e)) (q (w 0x218400280270042 0x14010870d0e0a 0x8c386402f804e 0xce0028021004e) (w 0x13ec2a988ff0375 0x1d1c3cf802509f2 0x260c2968033098a 0x2fc04b802f0e0e))) (q (q (w 0x1c3410f8705035e 0x9c37880050042 0x14017804d0082 0x76c27b8848804b) (w 0x1d1c1dd84fb032a 0x16f426788450682 0x1bc44c1852d044a 0x13140d580250e0e)) (q (w 0x1c34382802f0066 0x860028021004e 0x1c04010808d0155 0x9404980270066) (w 0x1340028041005e 0xdb40144021805e 0xdea013c021004b 0x21441788225005a)))))))) (q (q (q (q (q (w 0x62014c20710f2 0x62016c01f0176 0x1534014402f8092 0x9c00786fe8053) (w 0xdb4017800f8012 0xcb40ed402f8042 0x6ac1e383bb081a 0x16f442284cf0682)) (q (w 0x8941e080b3098a 0x1acc1b6801f0032 0x3c01786bd0042 0x27c3dc85b4805f) (w 0x188436c87270322 0x6bc00487311306 0x2142ed403380e2 0x2dc1a0801100ae))) (q (q (w 0x74c00d806f0066 0x252c3988983043a 0x2437f8019035e 0xbc007808300e2) (w 0xb2008c02106da 0x84008836d001e 0x3c1868070801f 0x119c00c400f8022)) (q (w 0x3c010836d004e 0x44233872a8023 0x160048005001e 0x12007c08101d5) (w 0x82008c0210056 0x3c002400b8016 0x2c010836d0032 0x274041400f8022)))) (q (q (q (w 0x841b6802b0016 0x1b8a007c00f000a 0x2c00c846d013a 0x14010836d0056) (w 0x2bc3234005801e 0x10bc088400b8d5e 0x4a416182bd0efe 0x100c20283ad065a)) (q (w 0x2c0038383078e 0x29c00480b1011e 0x242d28005010e 0x1c404a8014800f) (w 0x24003872b0e62 0x5fc1204007800a 0x241ce82d10112 0x1c0ec82970a8a))) (q (q (w 0x11c04440078556 0x23dc3874007800e 0x4fc07087110baa 0x1c35980830fae) (w 0x9401c4007800a 0x1842003c00706da 0x18141b482c701e6 0xf447b835b00d6)) (q (w 0x2adc379861507ee 0x4fc10f81fb0fc6 0x20c38981af0d9e 0x14b41b689830d66) (w 0xea003c007000a 0x2e003836d039a 0x120432580b10691 0x2c0028007044a))))) (q (q (q (q (w 0x734039800c8017 0x2c1b680090e32 0x263c3204007800e 0x142968983003a) (w 0x10c0d0811d019e 0x1fc0598087006a 0x14044836d003e 0x1c0598349000e)) (q (w 0xd1c02186528017 0x240028071010e 0x22403f80070166 0x1c05983490016) (w 0x1c23f8004800f 0x1db4067801c800f 0x1c02a89830e0e 0x15436b80050a5a))) (q (q (w 0x2e0038009022a 0x36003803100f9 0x2d2007c0070de1 0x1c385807d0046) (w 0x16f400981a88023 0x1c05a84ab078e 0x222c02940138782 0x7fc00980ab017a)) (q (w 0x20d41a082b303fa 0x260c112898f0f66 0x68405a87070016 0x3c1e083fb000a) (w 0x1c385853b0022 0x12ac0aa80aa802b 0xacc1e383e509ee 0x260c112898f05d2)))) (q (q (q (w 0x5c1e083fb016a 0x1f440d080d1023a 0x75c002852d000e 0x1c3858707002a) (w 0xa2007c011001e 0x81c0048115044e 0x3e00780070e0e 0x1be4004800d0dfd)) (q (w 0x1bfa006c00f0002 0x3c0008009131e 0xaca008c0050342 0x1b7c00580110026) (w 0x3c00086fd000e 0x14040a9400b801a 0x5d442d821500be 0x107c00581c90626))) (q (q (w 0x1429680071306 0x437e80090dfe 0x1e00683fb001e 0x260c1f1822505d1) (w 0x34400486ff0a5a 0x3c00080070dea 0x2437f888d000a 0x1423f800f0002)) (w 0x6 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  intro h15 h28 h32 h44 h56 h59 h60 h64 h74 h76 h78 h92 h108 h120 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u78 (R u76 (R u74 Z486 74) 76) 78)
  have u66 := (R u78 (R u76 (R u74 Z496 74) 76) 78)
  have u90 := (R u78 (R u76 (R u74 Z497 74) 76) 78)
  have u106 := (R u78 (R u76 (R u74 Z498 74) 76) 78)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u143 := (R Z3460 u205 205)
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
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2509049 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u32 Z1504 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3663⟩,⟨(R u76 Z548 76),Z1772,(R u56 Z2666 56),Z4024⟩,⟨Z971,(R u101 Z1939 101),(R u57 Z2927 57),Z4124⟩,⟨(R u85 Z1166 85),(R Z2217 u108 108),Z3211,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z115 65),(R u32 (R u15 Z1561 15) 32),Z2547,Z3774⟩,⟨(R u15 Z734 15),Z1810,(R u101 (R u85 Z2742 85) 101),(R Z4043 u90 90)⟩,⟨Z1021,(R u101 Z1988 101),(R u121 Z2943 121),Z4146⟩,⟨(R u56 (R u32 Z1200 32) 56),Z2325,Z3293,(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨(R Z163 u12 12),(R u32 Z1614 32),Z2613,Z3902⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1868 u108 108),(R Z2803 u120 120),Z4080⟩,⟨(R u85 Z1068 85),Z2033,(R u121 Z3037 121),(R u85 Z1068 85)⟩,⟨Z1293,(R u78 Z2371 78),Z3388,Z1293⟩⟩,⟨⟨Z401,Z1712,(R u60 Z2649 60),Z3994⟩,⟨Z936,(R u101 Z1901 101),(R Z2856 u120 120),Z4104⟩,⟨(R u85 Z1111 85),(R (R Z2112 u73 73) u106 106),Z3158,(R u85 Z1111 85)⟩,⟨(R Z1389 u92 92),(R u15 Z2400 15),Z3525,(R Z1389 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u32 Z1515 32),Z2475,Z3670⟩,⟨(R (R Z643 u5 5) u14 14),Z1782,Z2683,Z4028⟩,⟨Z983,(R u37 Z1959 37),(R u121 Z2931 121),Z4128⟩,⟨(R u85 Z1170 85),(R Z2221 u108 108),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1566,(R Z2563 u178 178),Z3820⟩,⟨(R u32 (R u15 Z785 15) 32),Z1818,(R u56 Z2764 56),(R Z4049 u90 90)⟩,⟨(R Z1039 u92 92),(R u101 Z1999 101),(R u60 (R u57 Z2948 57) 60),Z4152⟩,⟨(R (R Z1230 u96 96) u120 120),Z2335,Z3317,(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨(R u76 Z184 76),(R (R (R u32 Z1630 32) u64 64) u160 160),(R (R Z2619 u59 59) u179 179),Z3908⟩,⟨Z883,(R u37 Z1879 37),(R u56 Z2813 56),Z4084⟩,⟨Z1076,Z2048,(R u121 Z3041 121),Z1076⟩,⟨(R (R (R Z1312 u10 10) u28 28) u154 154),Z2383,Z3491,(R (R (R Z1312 u10 10) u28 28) u154 154)⟩⟩,⟨⟨Z405,Z1727,(R u56 Z2653 56),Z4002⟩,⟨Z944,(R u37 Z1907 37),(R u56 Z2869 56),Z4108⟩,⟨(R u21 Z1130 21),(R (R (R Z2141 u10 10) u44 44) u170 170),(R (R Z3179 u64 64) u190 190),(R u21 Z1130 21)⟩,⟨Z1393,Z2409,Z3602,Z1393⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u78 Z1546 78),Z2485,Z3746⟩,⟨(R u78 (R u74 Z715 74) 78),Z1791,(R (R Z2698 u120 120) u124 124),(R Z4034 u90 90)⟩,⟨Z989,(R u37 Z1970 37),(R u121 Z2935 121),Z4134⟩,⟨(R u32 Z1187 32),(R u37 Z2281 37),Z3247,(R u32 Z1187 32)⟩⟩,⟨⟨(R u65 Z130 65),(R u15 Z1572 15),Z2588,Z3854⟩,⟨(R u78 (R u76 Z814 76) 78),(R (R Z1839 u44 44) u164 164),(R u56 Z2768 56),Z4055⟩,⟨(R u21 Z1050 21),(R u56 Z2017 56),(R u57 Z2952 57),Z4160⟩,⟨(R u57 Z1242 57),Z2346,Z3322,(R u57 Z1242 57)⟩⟩,⟨⟨(R u78 Z287 78),(R u37 (R u1 Z1666 1) 37),Z2641,Z3916⟩,⟨Z898,(R u101 Z1889 101),Z2824,Z4089⟩,⟨(R u21 Z1081 21),(R Z2058 u120 120),(R u57 Z3112 57),(R u21 Z1081 21)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R u15 Z2389 15),Z3501,(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u15 Z525 15),Z1734,Z2657,Z4014⟩,⟨Z955,(R u37 Z1913 37),(R (R (R u56 Z2884 56) u64 64) u184 184),(R Z4114 u106 106)⟩,⟨(R u21 Z1141 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3186,(R u21 Z1141 21)⟩,⟨(R u21 Z1456 21),Z2416,Z3635,(R u21 Z1456 21)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u32 Z1557 32),(R u57 Z2490 57),Z3756⟩,⟨(R u15 Z727 15),Z1800,(R u37 (R u21 Z2716 21) 37),(R (R Z4039 u90 90) u106 106)⟩,⟨(R (R Z1013 u28 28) u148 148),(R Z1983 u167 167),(R u121 Z2939 121),Z4140⟩,⟨(R u32 Z1193 32),(R u101 Z2304 101),Z3260,(R u32 Z1193 32)⟩⟩,⟨⟨Z151,(R (R Z1600 u79 79) u96 96),Z2592,Z3872⟩,⟨(R u21 (R u1 Z836 1) 21),Z1845,Z2796,Z4059⟩,⟨(R u85 Z1061 85),(R u56 Z2025 56),(R u57 Z2956 57),(R u85 Z1061 85)⟩,⟨(R u57 Z1254 57),(R u78 Z2359 78),Z3328,(R u57 Z1254 57)⟩⟩,⟨⟨(R (R Z350 u69 69) u79 79),(R u101 (R u65 Z1692 65) 101),Z2645,(R Z3984 u90 90)⟩,⟨Z908,(R u101 Z1894 101),Z2851,Z4094⟩,⟨(R u85 Z1104 85),(R u57 Z2070 57),(R u121 Z3132 121),(R u85 Z1104 85)⟩,⟨Z1379,Z2394,Z3519,Z1379⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z1763 u66 66) u106 106),(R u60 Z2661 60),Z4020⟩,⟨Z962,(R u101 Z1935 101),(R u57 Z2923 57),(R Z4118 u106 106)⟩,⟨(R Z1154 u151 151),Z2207,Z3207,(R Z1154 u151 151)⟩,⟨(R u85 Z1490 85),(R Z2432 u79 79),Z3645,(R u85 Z1490 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1507,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3665⟩,⟨Z558,Z1773,(R u60 Z2667 60),Z4025⟩,⟨Z972,(R u101 Z1940 101),(R u57 Z2928 57),Z4125⟩,⟨(R u85 Z1167 85),(R Z2218 u108 108),Z3231,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u32 Z1562 32),Z2551,Z3810⟩,⟨(R u15 Z743 15),Z1811,(R u101 (R u85 Z2745 85) 101),(R Z4044 u90 90)⟩,⟨Z1022,(R u101 Z1995 101),(R u121 Z2944 121),Z4147⟩,⟨(R u56 Z1201 56),Z2329,(R (R (R Z3312 u96 96) u120 120) u124 124),(R u56 Z1201 56)⟩⟩,⟨⟨(R u76 Z172 76),(R u32 Z1620 32),(R (R Z2615 u59 59) u179 179),Z3905⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1869 u108 108),Z2806,(R Z4081 u106 106)⟩,⟨(R u85 Z1069 85),Z2042,(R u121 Z3038 121),(R u85 Z1069 85)⟩,⟨(R (R (R Z1309 u10 10) u28 28) u154 154),(R u78 Z2375 78),Z3449,(R (R (R Z1309 u10 10) u28 28) u154 154)⟩⟩,⟨⟨Z402,Z1723,Z2650,(R Z3996 u106 106)⟩,⟨Z941,(R u101 (R Z1904 u69 69) 101),Z2858,Z4105⟩,⟨(R u85 Z1112 85),Z2122,Z3166,(R u85 Z1112 85)⟩,⟨(R Z1390 u92 92),(R u15 Z2401 15),Z3559,(R Z1390 u92 92)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),Z1518,(R Z2482 u108 108),Z3689⟩,⟨(R (R (R Z670 u69 69) u73 73) u79 79),Z1785,Z2689,Z4029⟩,⟨Z984,(R u37 Z1960 37),(R u121 Z2932 121),Z4131⟩,⟨(R u85 Z1171 85),Z2222,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u15 Z1569 15),(R Z2565 u178 178),Z3823⟩,⟨(R u15 Z786 15),Z1819,(R u56 Z2765 56),Z4052⟩,⟨(R Z1040 u92 92),(R u101 Z2000 101),(R u60 (R u57 Z2949 57) 60),Z4153⟩,⟨(R (R Z1232 u96 96) u120 120),Z2340,Z3318,(R (R Z1232 u96 96) u120 120)⟩⟩,⟨⟨(R u76 Z185 76),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2625,Z3909⟩,⟨Z894,(R u37 Z1880 37),(R u56 Z2814 56),Z4085⟩,⟨(R u21 Z1077 21),Z2050,Z3105,(R u21 Z1077 21)⟩,⟨(R (R (R Z1314 u10 10) u28 28) u154 154),Z2385,Z3495,(R (R (R Z1314 u10 10) u28 28) u154 154)⟩⟩,⟨⟨(R u1 Z420 1),Z1728,(R u56 Z2654 56),Z4004⟩,⟨Z945,(R u37 Z1908 37),(R u56 Z2872 56),Z4109⟩,⟨(R u21 Z1131 21),(R (R (R Z2143 u10 10) u44 44) u170 170),(R (R Z3180 u64 64) u190 190),(R u21 Z1131 21)⟩,⟨Z1447,Z2411,Z3603,Z1447⟩⟩⟩,⟨⟨⟨Z88,Z1553,(R Z2486 u108 108),Z3747⟩,⟨(R u78 (R u74 Z716 74) 78),Z1796,(R (R Z2699 u120 120) u124 124),(R Z4036 u90 90)⟩,⟨Z990,(R u37 Z1971 37),(R u121 Z2936 121),Z4135⟩,⟨(R u32 Z1190 32),(R u37 Z2284 37),Z3257,(R u32 Z1190 32)⟩⟩,⟨⟨Z139,(R u15 Z1573 15),Z2589,Z3866⟩,⟨(R u78 (R u76 Z816 76) 78),(R (R Z1842 u44 44) u164 164),Z2770,Z4056⟩,⟨(R u21 Z1057 21),(R u56 Z2019 56),(R u57 Z2953 57),Z4161⟩,⟨(R u57 Z1245 57),(R Z2353 u14 14),Z3323,(R u57 Z1245 57)⟩⟩,⟨⟨(R u78 Z288 78),(R u37 (R u1 Z1672 1) 37),Z2642,Z3917⟩,⟨Z901,(R u101 Z1890 101),Z2832,Z4090⟩,⟨(R u21 Z1083 21),(R Z2060 u120 120),(R u57 Z3117 57),(R u21 Z1083 21)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z2390,Z3505,(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z528,Z1735,(R u60 (R u56 Z2658 56) 60),Z4016⟩,⟨Z956,(R u101 Z1932 101),(R (R (R u56 Z2885 56) u64 64) u184 184),(R Z4115 u106 106)⟩,⟨(R u21 Z1142 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3195,(R u21 Z1142 21)⟩,⟨(R u21 Z1458 21),Z2420,Z3637,(R u21 Z1458 21)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u32 Z1558 32),Z2511,Z3765⟩,⟨(R u15 Z728 15),Z1801,(R u37 (R u21 Z2719 21) 37),(R Z4040 u90 90)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1985 101),(R u121 Z2940 121),Z4141⟩,⟨(R u56 (R u32 Z1197 32) 56),(R u101 Z2307 101),Z3261,(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨Z157,(R (R Z1603 u79 79) u96 96),Z2593,Z3899⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1865 u108 108),Z2797,Z4060⟩,⟨(R u85 Z1062 85),(R u56 Z2028 56),(R u121 Z2977 121),(R u85 Z1062 85)⟩,⟨Z1256,(R u78 Z2365 78),Z3351,Z1256⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u101 (R u65 Z1698 65) 101),Z2646,Z3986⟩,⟨Z922,(R u101 Z1895 101),Z2852,Z4101⟩,⟨(R u85 Z1106 85),(R u57 Z2074 57),(R u121 Z3137 121),(R u85 Z1106 85)⟩,⟨Z1381,(R u15 Z2395 15),Z3521,Z1381⟩⟩,⟨⟨Z532,Z1765,Z2663,Z4021⟩,⟨Z967,(R u101 Z1936 101),(R u57 Z2924 57),(R Z4119 u106 106)⟩,⟨(R u85 Z1157 85),Z2209,Z3208,(R u85 Z1157 85)⟩,⟨Z1496,Z2435,Z3649,Z1496⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u32 Z1511 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3666⟩,⟨(R u76 (R u74 Z592 74) 76),Z1774,Z2676,Z4026⟩,⟨Z980,Z1957,(R (R (R u57 Z2929 57) u59 59) u185 185),Z4126⟩,⟨(R u85 Z1168 85),(R Z2219 u108 108),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u32 (R u15 Z1563 15) 32),Z2560,Z3816⟩,⟨(R (R u15 Z748 15) u143 143),Z1813,(R u101 (R u85 Z2746 85) 101),(R Z4045 u90 90)⟩,⟨Z1034,(R u101 Z1996 101),(R u121 Z2945 121),Z4148⟩,⟨(R u56 (R u32 Z1202 32) 56),Z2330,(R (R (R Z3315 u96 96) u120 120) u124 124),(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨(R u76 Z175 76),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R Z2616 u59 59) u179 179),Z3906⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1870 u108 108),(R u56 Z2811 56),(R Z4082 u106 106)⟩,⟨(R u85 Z1073 85),Z2044,(R u121 Z3039 121),(R u85 Z1073 85)⟩,⟨(R (R Z1310 u28 28) u154 154),(R Z2376 u106 106),Z3488,(R (R Z1310 u28 28) u154 154)⟩⟩,⟨⟨Z403,Z1724,Z2651,Z3998⟩,⟨Z942,Z1905,(R u56 Z2862 56),Z4106⟩,⟨Z1128,(R (R Z2138 u44 44) u170 170),Z3168,Z1128⟩,⟨(R Z1391 u92 92),(R u15 Z2402 15),Z3560,(R Z1391 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1525 u14 14),(R Z2483 u108 108),Z3690⟩,⟨(R u78 (R u74 Z709 74) 78),Z1787,(R (R Z2694 u120 120) u124 124),Z4032⟩,⟨Z985,(R u37 Z1961 37),(R u121 Z2933 121),Z4132⟩,⟨Z1180,Z2276,Z3245,Z1180⟩⟩,⟨⟨(R u65 Z128 65),(R u15 Z1570 15),(R Z2567 u178 178),Z3824⟩,⟨(R u32 (R u15 Z787 15) 32),Z1822,(R u56 Z2766 56),Z4053⟩,⟨(R Z1041 u92 92),Z2011,(R u60 (R u57 Z2950 57) 60),Z4158⟩,⟨Z1235,Z2341,Z3319,Z1235⟩⟩,⟨⟨Z186,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2626,Z3911⟩,⟨Z896,(R u37 Z1885 37),(R u56 Z2815 56),Z4086⟩,⟨(R u21 Z1078 21),Z2052,(R u57 Z3106 57),(R u21 Z1078 21)⟩,⟨Z1341,(R u15 Z2386 15),Z3496,Z1341⟩⟩,⟨⟨Z512,Z1729,(R u60 Z2655 60),Z4007⟩,⟨Z946,(R u37 Z1910 37),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4112⟩,⟨(R u21 Z1133 21),Z2170,(R (R Z3181 u64 64) u190 190),(R u21 Z1133 21)⟩,⟨(R u21 Z1449 21),Z2413,Z3613,(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u32 Z1554 32),(R Z2487 u108 108),Z3749⟩,⟨(R u78 Z721 78),Z1797,Z2700,(R Z4037 u90 90)⟩,⟨Z992,(R u37 Z1972 37),(R u121 Z2937 121),Z4136⟩,⟨(R u56 (R u32 Z1191 32) 56),(R u37 Z2285 37),Z3258,(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨Z141,Z1592,Z2590,Z3868⟩,⟨(R u78 Z818 78),(R (R Z1843 u44 44) u164 164),Z2771,Z4057⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2022,(R u57 Z2954 57),Z4167⟩,⟨(R u57 Z1248 57),(R Z2354 u14 14),Z3325,(R u57 Z1248 57)⟩⟩,⟨⟨(R Z323 u5 5),(R u37 (R u1 Z1677 1) 37),Z2643,Z3982⟩,⟨Z903,(R u101 Z1891 101),Z2849,Z4092⟩,⟨(R u21 Z1085 21),Z2064,(R u57 Z3118 57),(R u21 Z1085 21)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R u15 Z2391 15),Z3506,(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u15 Z529 15),Z1750,(R u56 Z2659 56),(R Z4017 u90 90)⟩,⟨Z957,(R u101 Z1933 101),(R u57 Z2916 57),(R Z4116 u106 106)⟩,⟨(R u21 Z1143 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3205,(R u21 Z1143 21)⟩,⟨(R Z1470 u157 157),Z2425,Z3639,(R Z1470 u157 157)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u32 (R u15 Z1559 15) 32),(R u121 Z2516 121),Z3769⟩,⟨(R u15 Z730 15),Z1808,(R u37 (R u21 Z2720 21) 37),(R Z4041 u90 90)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1986 101),(R u121 Z2941 121),Z4142⟩,⟨(R u56 Z1198 56),(R u101 Z2313 101),Z3262,(R u56 Z1198 56)⟩⟩,⟨⟨Z160,(R u32 Z1608 32),Z2594,Z3900⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1866 u108 108),Z2799,Z4063⟩,⟨(R u85 Z1064 85),(R u56 Z2030 56),(R (R (R Z2998 u90 90) u106 106) u124 124),(R u85 Z1064 85)⟩,⟨(R u121 Z1274 121),Z2369,Z3353,(R u121 Z1274 121)⟩⟩,⟨⟨Z353,(R u101 (R u65 Z1703 65) 101),Z2647,Z3991⟩,⟨(R (R Z930 u66 66) u90 90),(R u101 Z1896 101),(R Z2853 u120 120),Z4102⟩,⟨(R u85 Z1108 85),(R u57 Z2076 57),(R u121 Z3143 121),(R u85 Z1108 85)⟩,⟨Z1384,(R u15 Z2398 15),Z3522,Z1384⟩⟩,⟨⟨(R u76 Z546 76),Z1770,(R u60 (R u56 Z2664 56) 60),Z4022⟩,⟨Z969,(R u101 Z1937 101),(R u57 Z2925 57),(R Z4122 u106 106)⟩,⟨(R u85 Z1158 85),Z2211,Z3209,(R u85 Z1158 85)⟩,⟨Z1500,Z2437,Z3651,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u32 Z1513 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3668⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z1775,Z2677,Z4027⟩,⟨Z982,Z1958,(R u121 Z2930 121),Z4127⟩,⟨(R u85 Z1169 85),(R Z2220 u108 108),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u85 Z1169 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u15 Z1565 15),(R Z2562 u178 178),Z3817⟩,⟨Z777,Z1814,Z2753,(R Z4048 u90 90)⟩,⟨(R Z1036 u92 92),(R u101 Z1998 101),(R u60 (R u57 Z2947 57) 60),Z4149⟩,⟨Z1220,Z2332,(R (R (R Z3316 u96 96) u120 120) u124 124),Z1220⟩⟩,⟨⟨(R u76 Z176 76),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R (R Z2618 u59 59) u179 179),(R Z3907 u106 106)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1873 37),(R u56 Z2812 56),Z4083⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2046,(R u121 Z3040 121),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R (R Z1311 u10 10) u28 28) u154 154),Z2382,Z3489,(R (R (R Z1311 u10 10) u28 28) u154 154)⟩⟩,⟨⟨Z404,Z1726,(R u60 (R u56 Z2652 56) 60),Z4000⟩,⟨Z943,(R u37 Z1906 37),(R u56 Z2863 56),Z4107⟩,⟨Z1129,(R (R (R Z2140 u10 10) u44 44) u170 170),Z3178,Z1129⟩,⟨(R Z1392 u92 92),Z2403,Z3599,(R Z1392 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u78 Z1536 78),(R Z2484 u108 108),Z3742⟩,⟨(R u78 (R u74 Z710 74) 78),Z1788,(R (R Z2695 u120 120) u124 124),Z4033⟩,⟨Z988,(R u37 Z1969 37),(R u121 Z2934 121),Z4133⟩,⟨Z1182,(R u37 Z2278 37),Z3246,Z1182⟩⟩,⟨⟨(R u65 Z129 65),Z1571,Z2579,Z3825⟩,⟨(R u32 Z797 32),Z1825,(R u56 Z2767 56),(R Z4054 u106 106)⟩,⟨(R u21 Z1044 21),Z2016,(R u57 Z2951 57),Z4159⟩,⟨(R u57 Z1239 57),Z2343,Z3321,(R u57 Z1239 57)⟩⟩,⟨⟨(R u76 Z187 76),Z1659,Z2639,Z3913⟩,⟨Z897,(R u37 (R Z1888 u5 5) 37),Z2823,Z4088⟩,⟨(R u21 Z1080 21),Z2055,(R u57 Z3111 57),(R u21 Z1080 21)⟩,⟨Z1353,Z2388,Z3500,Z1353⟩⟩,⟨⟨(R u15 Z524 15),Z1732,(R u60 Z2656 60),Z4008⟩,⟨Z954,(R u37 Z1911 37),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4113⟩,⟨(R u21 Z1140 21),Z2188,(R (R Z3184 u64 64) u190 190),(R u21 Z1140 21)⟩,⟨(R u21 Z1452 21),Z2414,Z3632,(R u21 Z1452 21)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u32 (R u15 Z1556 15) 32),Z2488,Z3752⟩,⟨(R u15 Z725 15),Z1799,(R u37 (R u21 Z2710 21) 37),(R Z4038 u90 90)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1974 37),(R u121 Z2938 121),Z4139⟩,⟨(R u56 Z1192 56),(R u37 Z2287 37),Z3259,(R u56 Z1192 56)⟩⟩,⟨⟨Z148,Z1597,Z2591,Z3871⟩,⟨(R u76 Z821 76),(R (R Z1844 u44 44) u164 164),Z2778,Z4058⟩,⟨(R u85 Z1060 85),(R u56 Z2023 56),(R u57 Z2955 57),(R u85 Z1060 85)⟩,⟨(R u57 Z1251 57),Z2358,Z3327,(R u57 Z1251 57)⟩⟩,⟨⟨Z333,(R u37 (R u1 Z1678 1) 37),Z2644,(R Z3983 u90 90)⟩,⟨Z906,(R u101 Z1892 101),Z2850,Z4093⟩,⟨(R u85 Z1103 85),(R u57 Z2067 57),Z3129,(R u85 Z1103 85)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R u15 Z2392 15),Z3517,(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z1760 u66 66) u106 106),(R u56 Z2660 56),Z4018⟩,⟨Z959,(R u101 Z1934 101),(R u57 Z2918 57),(R Z4117 u106 106)⟩,⟨(R u21 Z1144 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3206,(R u21 Z1144 21)⟩,⟨(R u85 Z1475 85),(R Z2430 u79 79),Z3644,(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u32 Z1560 32),Z2541,Z3773⟩,⟨(R u15 Z731 15),Z1809,(R u101 (R u85 Z2736 85) 101),(R Z4042 u90 90)⟩,⟨Z1016,(R u101 Z1987 101),(R u121 Z2942 121),Z4143⟩,⟨(R u32 Z1199 32),(R u101 Z2320 101),Z3263,(R u32 Z1199 32)⟩⟩,⟨⟨(R Z162 u12 12),(R u32 Z1609 32),Z2606,(R Z3901 u90 90)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1867,(R Z2802 u120 120),Z4064⟩,⟨(R u85 Z1065 85),(R u56 Z2031 56),(R u121 Z3036 121),(R u85 Z1065 85)⟩,⟨(R (R Z1282 u73 73) u90 90),(R u78 Z2370 78),Z3359,(R (R Z1282 u73 73) u90 90)⟩⟩,⟨⟨Z400,(R u101 (R u65 Z1704 65) 101),(R u56 Z2648 56),Z3992⟩,⟨(R (R Z934 u66 66) u90 90),(R u101 Z1898 101),(R Z2855 u120 120),(R Z4103 u106 106)⟩,⟨(R u85 Z1109 85),(R u121 Z2102 121),(R u121 Z3144 121),(R u85 Z1109 85)⟩,⟨(R Z1388 u92 92),Z2399,Z3524,(R Z1388 u92 92)⟩⟩,⟨⟨(R u76 Z547 76),Z1771,(R u60 (R u56 Z2665 56) 60),(R Z4023 u106 106)⟩,⟨Z970,(R u101 Z1938 101),(R u57 Z2926 57),(R Z4123 u106 106)⟩,⟨(R u85 Z1159 85),Z2214,Z3210,(R u85 Z1159 85)⟩,⟨(R u32 Z1501 32),Z2439,Z3661,(R u32 Z1501 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
