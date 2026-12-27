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
private def s2691904 : Store4 := (node (node (node (node (node (lf 57349) (lf 62126769446953) (lf 52232641437727) (lf 11275165736)) (node (lf 7674638256168252850312) (lf 4362575917) (lf 1957999) (lf 15034138710)) (node (lf 1318945) (lf 5167947781) (lf 141303419248833) (lf 1318945)) (node (lf 22542538801160) (lf 7583965263) (lf 3244397) (lf 22542538801160))) (node (node (lf 4630585349) (lf 106114751733905) (lf 1062977070777794724) (lf 136351522422836)) (node (lf 12147925139) (lf 4362592315) (lf 62129789599792) (lf 15772450916)) (node (lf 319523) (lf 56630687883271) (lf 3293463) (lf 319523)) (node (lf 385069) (lf 51132995510293) (lf 116557896908816) (lf 385069))) (node (node (lf 11208302727) (lf 32988906012692) (lf 136904835916005) (lf 15033958464)) (node (lf 10671546515) (lf 106115691372703) (lf 2072805) (lf 10671546515)) (node (lf 88255274414894044026257412) (lf 1695949) (lf 3260715) (lf 88255274414894044026257412)) (node (lf 7315267629) (lf 15101255893) (lf 10604077086) (lf 7315267629))) (node (node (lf 11342520455) (lf 1531963) (lf 68727060930661) (lf 1925187)) (node (lf 6241394715) (lf 106115557105825) (lf 68727664902204) (lf 6241394715)) (node (lf 88859811084653856798556166) (lf 14027432133) (lf 3244363) (lf 88859811084653856798556166)) (node (lf 7449600047) (lf 1810525) (lf 15436374118) (lf 7449600047)))) (node (node (node (lf 1106053) (lf 91882494582086001678942224) (lf 123710025097375) (lf 100067638165556)) (node (lf 3422724115) (lf 68723570810925) (lf 7449927759) (lf 15772336214)) (node (lf 4362346513) (lf 55531042086981) (lf 3195139) (lf 4362346513)) (node (lf 128104447402149) (lf 62127843418129) (lf 3244399) (lf 128104447402149))) (node (node (lf 10000343173) (lf 8855301943827497320616) (lf 56631493189671) (lf 116560447045686)) (node (lf 14295670933) (lf 35738356146207) (lf 9445818464107209818288) (lf 15435915366)) (node (lf 1368227) (lf 963883583311200390) (lf 3195173) (lf 1368227)) (node (lf 876603) (lf 50583239688212) (lf 136349106503696) (lf 876603))) (node (node (lf 13355835527) (lf 1499191) (lf 132506789388457) (lf 15772155968)) (node (lf 14429708439) (lf 864796144299327662) (lf 1876149) (lf 14429708439)) (node (lf 125906229469349) (lf 1794255) (lf 3211569) (lf 125906229469349)) (node (lf 7315365933) (lf 16711950549) (lf 138549069316126) (lf 7315365933))) (node (node (lf 5167521805) (lf 4501284810151336230938) (lf 68727060930605) (lf 16644595832)) (node (lf 6241394709) (lf 9445602264933595480224) (lf 8255299679) (lf 6241394709)) (node (lf 127005875314855) (lf 6376005711) (lf 3178833) (lf 127005875314855)) (node (lf 16040583343) (lf 68725718556749) (lf 16644333688) (lf 16040583343)))) (node (node (node (lf 1335431) (lf 132504104607919) (lf 1876069) (lf 116560312827956)) (node (lf 1220629) (lf 139101174472891) (lf 1080995317913600174) (lf 15302656100)) (node (lf 106113677910161) (lf 954875284410613892) (lf 3293443) (lf 106113677910161)) (node (lf 97318121808009) (lf 132506252353681) (lf 3252619) (lf 97318121808009))) (node (node (lf 13221666949) (lf 3557187603) (lf 56631426072614) (lf 12214689846)) (node (lf 47830836371475) (lf 4228341791) (lf 1007699) (lf 16107044971)) (node (lf 29139809902597) (lf 5436399625) (lf 3326245) (lf 29139809902597)) (node (lf 1925293) (lf 52232641372183) (lf 98966650126366) (lf 1925293))) (node (node (lf 7305658333200028598407) (lf 34088551858198) (lf 1925227) (lf 14227767363)) (node (lf 100615985488007) (lf 35738356260897) (lf 8389615707) (lf 100615985488007)) (node (lf 1368103) (lf 1053962173398220994) (lf 3277119) (lf 1368103)) (node (lf 15906218149) (lf 136354475983060) (lf 12215148598) (lf 15906218149))) (node (node (lf 113810124955783) (lf 4362575931) (lf 110016382146554406048989228) (lf 15034122324)) (node (lf 1302559) (lf 581699) (lf 8188182590) (lf 1302559)) (node (lf 6715398561535624495238) (lf 5302181903) (lf 3293523) (lf 6715398561535624495238)) (node (lf 62125695688745) (lf 139103322218715) (lf 105564391079976) (lf 62125695688745)))) (node (node (node (lf 873787397950718084) (lf 132503030833321) (lf 59380406698052) (lf 126455917625396)) (node (lf 3556941829) (lf 1135011022429913260) (lf 62129856946225) (lf 16107962480)) (node (lf 15100813457) (lf 6912925767) (lf 3211529) (lf 15100813457)) (node (lf 1044931881915957412) (lf 6107619411) (lf 98965710602256) (lf 1044931881915957412))) (node (node (lf 4764803079) (lf 1482805) (lf 1071984270166769830) (lf 138550679928886)) (node (lf 47832447049751) (lf 96111964126363120197550110) (lf 679987) (lf 16913358972)) (node (lf 55528894341157) (lf 5369282568) (lf 3326247) (lf 55528894341157)) (node (lf 1053944579064430754) (lf 51682885550102) (lf 117658348077086) (lf 1053944579064430754))) (node (node (lf 1140924421) (lf 12752183462) (lf 1007723) (lf 1835075)) (node (lf 1269787) (lf 35738154827808) (lf 2072701) (lf 1269787)) (node (lf 56628540153895) (lf 6241755205) (lf 3342661) (lf 56628540153895)) (node (lf 4228259887) (lf 6376087635) (lf 1835043) (lf 4228259887))) (node (node (lf 2951623176328392572936) (lf 8389107771) (lf 132507057823949) (lf 15772319828)) (node (lf 8191075032088930599054) (lf 1630403) (lf 141304224686305) (lf 8191075032088930599054)) (node (lf 22542605918217) (lf 16040730831) (lf 3228003) (lf 22542605918217)) (node (lf 62125695672361) (lf 1826911) (lf 117659019165736) (lf 62125695672361))))) (node (node (node (node (lf 155653) (lf 62125695639569) (lf 6376054815) (lf 15771959336)) (node (lf 7674638256168252833928) (lf 68723839311917) (lf 7584211047) (lf 125358687682646)) (node (lf 2214846481) (lf 6778691653) (lf 1157563659344150720) (lf 2214846481)) (node (lf 26391030841352) (lf 5436465169) (lf 3309933) (lf 26391030841352))) (node (node (lf 2483200005) (lf 132504104607913) (lf 1892455) (lf 138550545711156)) (node (lf 14295408787) (lf 35738356211759) (lf 62129655382064) (lf 131956697071716)) (node (lf 417827) (lf 98531217821735768159698950) (lf 3326231) (lf 417827)) (node (lf 483373) (lf 50583239802948) (lf 117657408552976) (lf 483373))) (node (node (lf 13355786375) (lf 29140413874196) (lf 128108608659625) (lf 125357211287616)) (node (lf 12282159251) (lf 106115691307167) (lf 2072789) (lf 12282159251)) (node (lf 99517413531813) (lf 1679555) (lf 3309867) (lf 99517413531813)) (node (lf 4094009381) (lf 1761493) (lf 15771877406) (lf 4094009381))) (node (node (lf 11342520453) (lf 4228358203) (lf 62129722662989) (lf 1925315)) (node (lf 6241345557) (lf 869299194305052832) (lf 68727664771132) (lf 6241345557)) (node (lf 88859811120685952352403462) (lf 15906513101) (lf 3260747) (lf 88859811120685952352403462)) (node (lf 11879702695) (lf 68725718605909) (lf 1335403) (lf 11879702695)))) (node (node (node (lf 1335429) (lf 106114751783081) (lf 9445746397716005126304) (lf 105565196386356)) (node (lf 3422740499) (lf 8389107765) (lf 7449927727) (lf 131955757547606)) (node (lf 10805829777) (lf 46734412128261) (lf 3227907) (lf 10805829777)) (node (lf 97318121824393) (lf 7583965201) (lf 3285391) (lf 97318121824393))) (node (node (lf 11074084997) (lf 8855234388183685070992) (lf 61029808136231) (lf 117659958689846)) (node (lf 954862087049461892) (lf 4362592303) (lf 9445818464106941382832) (lf 15772467302)) (node (lf 1351717) (lf 1035941177349128326) (lf 3227941) (lf 1351717)) (node (lf 10994736881380318609442) (lf 1761367) (lf 138548129792016) (lf 10994736881380318609442))) (node (node (lf 11208417415) (lf 34638307680279) (lf 1117020816129425576) (lf 131954281152576)) (node (lf 12282159239) (lf 860289795624386718) (lf 1745077) (lf 12282159239)) (node (lf 6641602578041397330052) (lf 1925327) (lf 3244337) (lf 6641602578041397330052)) (node (lf 11879686309) (lf 1843413) (lf 11275624488) (lf 11879686309))) (node (node (lf 87420906365063) (lf 12819325083) (lf 62129722466349) (lf 16912449603)) (node (lf 6241624097) (lf 1153027620231053472) (lf 8255168575) (lf 6241624097)) (node (lf 127004935774343) (lf 7449747535) (lf 3211601) (lf 127004935774343)) (node (lf 8781505959783715618958) (lf 6241820749) (lf 16912769148) (lf 8781505959783715618958)))) (node (node (node (lf 1597575) (lf 132503030849681) (lf 59930162520133) (lf 117659824472116)) (node (lf 3556941843) (lf 106115557138605) (lf 1076488969238724782) (lf 15436873830)) (node (lf 123705863954577) (lf 1630279) (lf 3318163) (lf 123705863954577)) (node (lf 128104984289445) (lf 5839167571) (lf 3187075) (lf 128104984289445))) (node (node (lf 1105927) (lf 3959873587) (lf 60480052314150) (lf 15772074038)) (node (lf 47832446984211) (lf 4228309039) (lf 1007667) (lf 16108052592)) (node (lf 55528894308389) (lf 5436383241) (lf 3211559) (lf 55528894308389)) (node (lf 1433763) (lf 51682885648454) (lf 100066161770526) (lf 1433763))) (node (node (lf 1122313) (lf 30239925518358) (lf 893035) (lf 14228676692)) (node (lf 118209782210711) (lf 35738289143856) (lf 8389615675) (lf 118209782210711)) (node (lf 30239724216359) (lf 5436448837) (lf 3309887) (lf 30239724216359)) (node (lf 8707709976289488437388) (lf 6376104027) (lf 14227767331) (lf 8707709976289488437388))) (node (node (lf 927828394321764486) (lf 68723839311931) (lf 110016824881924623630434348) (lf 125358553464916)) (node (lf 52229017165847) (lf 680003) (lf 8188051518) (lf 52229017165847)) (node (lf 8486285992611741450374) (lf 7449862223) (lf 3211615) (lf 8486285992611741450374)) (node (lf 35737416622097) (lf 139103322218709) (lf 11274838056) (lf 35737416622097)))) (node (node (node (lf 1089541) (lf 106114751766673) (lf 59380406698020) (lf 12080472116)) (node (lf 5704425477) (lf 1564735) (lf 62129856716849) (lf 16644833400)) (node (lf 15101075617) (lf 5839052807) (lf 3162391) (lf 15101075617)) (node (lf 1044928033423917192) (lf 5839151123) (lf 100065222246416) (lf 1044928033423917192))) (node (node (lf 2617434119) (lf 29140480991253) (lf 127558852591782) (lf 12885450816)) (node (lf 47832446984199) (lf 106115691405495) (lf 67076786634802) (lf 136355548954736)) (node (lf 55528894275589) (lf 5369266184) (lf 3162411) (lf 55528894275589)) (node (lf 1417261) (lf 14967038151) (lf 15033679902) (lf 1417261))) (node (node (lf 2751537157) (lf 12752183446) (lf 1941739) (lf 1835203)) (node (lf 2080595987) (lf 106115691421873) (lf 68727732019293) (lf 2080595987)) (node (lf 56628540203047) (lf 7315497029) (lf 3342663) (lf 56628540203047)) (node (lf 7449485359) (lf 8255168603) (lf 1835171) (lf 7449485359))) (node (node (lf 2951695242168969052172) (lf 35738221977645) (lf 132507057823917) (lf 131955623329876)) (node (lf 8191210140627843104918) (lf 1613893) (lf 141304224686273) (lf 8191210140627843104918)) (node (lf 26940786663433) (lf 14966972615) (lf 3309923) (lf 26940786663433)) (node (lf 35737416605713) (lf 6376087639) (lf 15033761832) (lf 35737416605713))))) (node (node (node (node (lf 155655) (lf 62126769446929) (lf 6375989279) (lf 136350717116456)) (node (lf 1204243) (lf 8389140541) (lf 7584211023) (lf 126458199326806)) (node (lf 4362346527) (lf 5704818693) (lf 3162371) (lf 4362346527)) (node (lf 26391030824968) (lf 7583965261) (lf 3342701) (lf 26391030824968))) (node (node (lf 4630683653) (lf 132503030800529) (lf 61029808365639) (lf 105565330604086)) (node (lf 12147925125) (lf 35738356211743) (lf 9445818464107210014928) (lf 136354743648356)) (node (lf 811043) (lf 127008023044231) (lf 3277083) (lf 811043)) (node (lf 483375) (lf 50583239802900) (lf 15033565200) (lf 483375))) (node (node (lf 10134610055) (lf 32988905898004) (lf 136905372803303) (lf 126456722931776)) (node (lf 10671546503) (lf 105015911309471) (lf 2072757) (lf 10671546503)) (node (lf 125905692598437) (lf 1925325) (lf 3326251) (lf 125905692598437)) (node (lf 3020201997) (lf 1843415) (lf 131951999451166) (lf 3020201997))) (node (node (lf 11342585993) (lf 4094124083) (lf 62129722662957) (lf 16107724912)) (node (lf 6241624091) (lf 1153027620231151792) (lf 68726725247036) (lf 6241624091)) (node (lf 100617059377319) (lf 14832738445) (lf 3293515) (lf 100617059377319)) (node (lf 12819226791) (lf 6241869909) (lf 1925283) (lf 12819226791)))) (node (node (node (lf 1597573) (lf 132503030849705) (lf 6913040483) (lf 12080144436)) (node (lf 3025491222364862709779) (lf 8389107757) (lf 110620845065368920025317422) (lf 136353804124246)) (node (lf 12953329823) (lf 55531042021381) (lf 3252619) (lf 12953329823)) (node (lf 128104984289447) (lf 12396716465226540220432) (lf 3309935) (lf 128104984289447))) (node (node (lf 10000375941) (lf 3691421747) (lf 60480052543558) (lf 15033876534)) (node (lf 1237015) (lf 4362592287) (lf 9445818463007429755056) (lf 136354877866086)) (node (lf 29140078370853) (lf 5436399685) (lf 3260709) (lf 29140078370853)) (node (lf 1433773) (lf 52232641470487) (lf 10940039198) (lf 1433773))) (node (node (lf 13355901063) (lf 34638307581975) (lf 1117024664621465768) (lf 136352327729216)) (node (lf 14429905047) (lf 1581121) (lf 2039929) (lf 14429905047)) (node (lf 8412490009117514285188) (lf 1794243) (lf 3326257) (lf 8412490009117514285188)) (node (lf 15906250925) (lf 2040021) (lf 12080021539) (lf 15906250925))) (node (node (lf 96217938927759) (lf 1548349) (lf 68726792429645) (lf 16913031292)) (node (lf 6241624085) (lf 1153027620096835744) (lf 7449862207) (lf 6241624085)) (node (lf 127005875364007) (lf 6375989319) (lf 3293521) (lf 127005875364007)) (node (lf 1450033) (lf 8389369941) (lf 98967321215016) (lf 1450033)))) (node (node (node (lf 1335443) (lf 106114751766697) (lf 59930162520101) (lf 15033860148)) (node (lf 5704425491) (lf 139101174472885) (lf 1974385) (lf 1835115)) (node (lf 123708011454623) (lf 5839118407) (lf 3326211) (lf 123708011454623)) (node (lf 128104984289417) (lf 6107603027) (lf 3219847) (lf 128104984289417))) (node (node (lf 1543577607) (lf 3691405331) (lf 130857454854342) (lf 131953610063926)) (node (lf 30238650327047) (lf 4228309023) (lf 811091) (lf 16644923512)) (node (lf 55528088969221) (lf 5369282628) (lf 3227943) (lf 55528088969221)) (node (lf 1925295) (lf 51682885648406) (lf 105563719991326) (lf 1925295))) (node (node (lf 1140924423) (lf 34088551759894) (lf 909419) (lf 14362001475)) (node (lf 1237141) (lf 35738289143840) (lf 1007707) (lf 1237141)) (node (lf 56628003282983) (lf 6241787981) (lf 3350935) (lf 56628003282983)) (node (lf 1433647) (lf 6241869907) (lf 14228414548) (lf 1433647))) (node (node (lf 927837190414786694) (lf 4094124085) (lf 110016824868412175078228012) (lf 126458065109076)) (node (lf 34636696870935) (lf 811075) (lf 7382745150) (lf 34636696870935)) (node (lf 1384489) (lf 7449731087) (lf 3318163) (lf 1384489)) (node (lf 35737416605737) (lf 139103322218701) (lf 13087604776) (lf 35737416605737)))) (node (node (node (lf 1409359877) (lf 132504104607917) (lf 55531914428452) (lf 15772057652)) (node (lf 5704687637) (lf 35738356244535) (lf 62129789829200) (lf 16913268860)) (node (lf 123708011454609) (lf 6912794631) (lf 3211543) (lf 123708011454609)) (node (lf 1044931881915957384) (lf 102157552558725185994768402) (lf 105562780467216) (lf 1044931881915957384))) (node (node (lf 4764917767) (lf 33538661720085) (lf 130857387475110) (lf 116561118134336)) (node (lf 10256632915856606773254) (lf 106115691405471) (lf 2072825) (lf 138554572243056)) (node (lf 88253503491431971867082756) (lf 876635) (lf 3195179) (lf 88253503491431971867082756)) (node (lf 3288703013) (lf 122609976533143) (lf 125354929586206) (lf 3288703013))) (node (node (lf 2751602697) (lf 12282282134) (lf 1958123) (lf 15301640259)) (node (lf 10404369013426501148690) (lf 106115691323553) (lf 68726792364093) (lf 10404369013426501148690)) (node (lf 56628540137479) (lf 7315628109) (lf 3162443) (lf 56628540137479)) (node (lf 4228243495) (lf 4501428942933745877018) (lf 15301640227) (lf 4228243495))) (node (node (lf 2951695242168969035784) (lf 4362575925) (lf 139104396091565) (lf 136353669906516)) (node (lf 8191210140627843072142) (lf 5704884293) (lf 141304224555201) (lf 8191210140627843072142)) (node (lf 26940786647049) (lf 16040714439) (lf 3342691) (lf 26940786647049)) (node (lf 62126769446957) (lf 6376087583) (lf 125355600674856) (lf 62126769446957))))) (node (node (node (node (lf 9518817198302440767492) (lf 91880723694654925561987088) (lf 12913148743045081579550) (lf 138549740404776)) (node (lf 1543675923) (lf 4094074925) (lf 7584210991) (lf 14362173526)) (node (lf 35736342749201) (lf 6778560517) (lf 3187075) (lf 35736342749201)) (node (lf 97318121824421) (lf 5436448785) (lf 3211631) (lf 97318121824421))) (node (node (lf 4630814725) (lf 132504104607889) (lf 61029808365607) (lf 12214362166)) (node (lf 14295408773) (lf 4362592311) (lf 9445818464107210014896) (lf 138553766936676)) (node (lf 1351843) (lf 1035945575865442498) (lf 3178789) (lf 1351843)) (node (lf 876591) (lf 46734747664404) (lf 15771762704) (lf 876591))) (node (node (lf 11208351879) (lf 103366241058964) (lf 132506789404841) (lf 12885778496)) (node (lf 12282224791) (lf 105015642808479) (lf 1876181) (lf 12282224791)) (node (lf 99517145063557) (lf 1695939) (lf 3178801) (lf 99517145063557)) (node (lf 7315234853) (lf 2040023) (lf 136350046027806) (lf 7315234853))) (node (node (lf 756683911430455428) (lf 4228341811) (lf 68727060930637) (lf 16643981379)) (node (lf 4093911061) (lf 1153027620231151776) (lf 1153060608667254972) (lf 4093911061)) (node (lf 100616656707719) (lf 5436465223) (lf 3342667) (lf 100616656707719)) (node (lf 11745419407) (lf 8389369947) (lf 16107462768) (lf 11745419407)))) (node (node (node (lf 1204359) (lf 106114751783057) (lf 106993846205060452603936802) (lf 13087703092)) (node (lf 10403094675) (lf 106115557187765) (lf 131407143362735) (lf 138552827412566)) (node (lf 15100813471) (lf 97926681115943859833552900) (lf 3260675) (lf 15100813471)) (node (lf 128104447402121) (lf 132506252353743) (lf 3342703) (lf 128104447402121))) (node (node (lf 11074183301) (lf 3959857203) (lf 60480052543526) (lf 125356540198966)) (node (lf 30238650327059) (lf 4228341815) (lf 1007715) (lf 138553901154406)) (node (lf 55528357437477) (lf 4765294601) (lf 3309861) (lf 55528357437477)) (node (lf 1532077) (lf 47834326425623) (lf 92369580261406) (lf 1532077))) (node (node (lf 13356032135) (lf 34088551858214) (lf 1117024664621449384) (lf 138551351017536)) (node (lf 100615985488019) (lf 35738356260913) (lf 1024123) (lf 100615985488019)) (node (lf 8412526040113556504708) (lf 1925339) (lf 3277107) (lf 8412526040113556504708)) (node (lf 12684992677) (lf 2040033) (lf 12080930868) (lf 12684992677))) (node (node (lf 113810124972175) (lf 35738222026805) (lf 68726792429613) (lf 117661971955796)) (node (lf 270233571573268492) (lf 565315) (lf 8188182622) (lf 270233571573268492)) (node (lf 127005875298439) (lf 7449731143) (lf 3277139) (lf 127005875298439)) (node (lf 35737416622121) (lf 8389369933) (lf 100066832859176) (lf 35737416622121)))) (node (node (node (lf 1597587) (lf 97318390276241) (lf 59930162274341) (lf 125356405981236)) (node (lf 46732801122323) (lf 139101174472877) (lf 62129856946257) (lf 1925344)) (node (lf 12953329809) (lf 6912860231) (lf 3350935) (lf 12953329809)) (node (lf 792726454291169416) (lf 5704933395) (lf 10939924496) (lf 792726454291169416))) (node (node (lf 2617319431) (lf 92484965266054652776169490) (lf 130857454854310) (lf 136351656640566)) (node (lf 47830836371463) (lf 4228243487) (lf 811059) (lf 16912449643)) (node (lf 29140078338053) (lf 4698177544) (lf 3309863) (lf 29140078338053)) (node (lf 1925307) (lf 47834259308566) (lf 116558836432926) (lf 1925307))) (node (node (lf 2751537159) (lf 104465886920854) (lf 876643) (lf 14362894422)) (node (lf 87970997764232) (lf 35738289045536) (lf 1007675) (lf 87970997764232)) (node (lf 30239321546759) (lf 7315529805) (lf 3227973) (lf 30239321546759)) (node (lf 3288719399) (lf 8255152219) (lf 14362632278) (lf 3288719399))) (node (node (lf 1187857) (lf 68723570860085) (lf 139104396091621) (lf 14227955796)) (node (lf 52228882882575) (lf 1614019) (lf 67077592039486) (lf 52228882882575)) (node (lf 26940786663461) (lf 4058707078566841466894) (lf 3162467) (lf 26940786663461)) (node (lf 26941055115281) (lf 1008927827197329612) (lf 116559507521576) (lf 26941055115281)))) (node (node (node (lf 2483101701) (lf 132503030833297) (lf 59380406452260) (lf 131953475846196)) (node (lf 46732801122309) (lf 35738356244511) (lf 62129789829168) (lf 15301697636)) (node (lf 303139) (lf 56630687948871) (lf 3277079) (lf 303139)) (node (lf 1044931881915941000) (lf 1744981) (lf 13087408144) (lf 1044931881915941000))) (node (node (lf 4765048839) (lf 32988906012708) (lf 132506789404901) (lf 117660629778496)) (node (lf 10256777031044682629126) (lf 106115691372719) (lf 2039989) (lf 138555109113976)) (node (lf 88255274378863047984037892) (lf 12175328519692063703106) (lf 3244331) (lf 88255274378863047984037892)) (node (lf 4094042157) (lf 122060220711062) (lf 126454441230366) (lf 4094042157))) (node (node (lf 9740061023700435124228) (lf 104465886920854) (lf 1941613) (lf 15302418532)) (node (lf 119859250946194) (lf 141300197744817) (lf 68727664902236) (lf 119859250946194)) (node (lf 88858040197222780681601030) (lf 7315496973) (lf 3195211) (lf 88858040197222780681601030)) (node (lf 7449468967) (lf 14967087323) (lf 15302156388) (lf 7449468967))) (node (node (lf 97316511015049) (lf 68723839311925) (lf 9298226494919463764140) (lf 138552693194836)) (node (lf 8191210140077751713934) (lf 6778626117) (lf 141303956119745) (lf 8191210140077751713934)) (node (lf 26391030841380) (lf 1712209) (lf 3178861) (lf 26391030841380)) (node (lf 35737416572945) (lf 6376054863) (lf 126455112319016) (lf 35737416572945))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa9608282a505a9 0x13ca360c3190765 0x1b1615a86c3899e 0xe8a363c3930769) (w 0x13ca364c4df0962 0x12dc12946cb8962 0xc641dc46cd8862 0xacc0a9824e8d9f)) (q (w 0x149c29f813f0356 0x141428585070a1a 0x62c1714505800e 0x1b4624184f08a0f) (w 0xed2369c4b304a1 0x8b412846d58972 0xe9236cc0b90daf 0x133c27146db8726))) (q (q (w 0xe4c05c83b68dbb 0x2e420183b48dbf 0x4542e446e18726 0x6e2371c69d0c9e) (w 0x10b215ec2bd0586 0xe4c1d942c3881a 0x1b9e2ca855e8dcb 0x1ba608d810d0b75)) (q (w 0x1072375c3cb0bf5 0x133c27746ed896a 0x1bc625884ee8ddf 0xe4c1d346f38766) (w 0x1bde26784f08deb 0x133c37cc2a709e5 0x147628e80bc8df7 0x90a37ec2150371)))) (q (q (q (w 0x88c17646ff845a 0x1884054867c8e03 0x1c1623b84e68e07 0x19ea289c5130a41) (w 0x1592290c61f0152 0x6ac19f85430aea 0xdc41ba86f28e0f 0xdd614d825a86e3)) (q (w 0x15160d585170a89 0x1bce160816704ad 0x1072384c16700a1 0x120c27a470b896e) (w 0x148e28b85228e1b 0x19a62f486690031 0x182a387c16504ad 0x18f2388c6150236))) (q (q (w 0x18fa389c6710236 0x66a38ac6810236 0x13ca0cdc1270252 0x12cc279471789aa) (w 0x1c6e25c83a68e33 0x12822a1c5430355 0x1b2c1da471d8906 0x4a412e85d08e3f)) (q (w 0x1c8e15382d48e43 0x1382392c22d0481 0xa9c1274727899e 0x161a395c22d0e53) (w 0x1234396c33f0dce 0x1cc625986f88e5f 0xab416b47338e52 0x1cde2c8850a8e6b))))) (q (q (q (q (w 0x158239cc0070a7e 0x1cde19f80070e6e 0xe8a39dc22d047d 0x8b4127473d8606) (w 0x1d06099841c8e7f 0x3f407c826b0591 0x145628b85148e87 0xe8c28bc4b50831)) (q (w 0x1d1e099817e8e8b 0xe923a4c4cf09bd 0x4cc20f474b813a 0x1d3e18186428e9b) (w 0x13823a8c46909c1 0x142c00347538932 0x12e41d2450b8a1a 0xd8c23f450d8486))) (q (q (w 0xcda1b1c4a70956 0xc0c30b447f8606 0x1d56181862e8957 0x13c23abc35b09bd) (w 0x6aa3acc2e30536 0x14fc0d547398e72 0xe9425884de8a7f 0x1d7625784188eb7)) (q (w 0x6e22b0c561067d 0x12c4271475f851e 0xc0c19a47618746 0x23e04780de8ec7) (w 0x35a3b2c4b9076d 0x2741204767815a 0xe8a3b5c28b0ed3 0xf8426f476d8e9e)))) (q (q (q (w 0xef41bd83288edf 0xa24270437b85f2 0x14c06b43bd88d2 0x1b9c2b94771815a) (w 0x79c03a4573867e 0x1d7e149875e8dcf 0x1dce20182ad09e5 0x138a3bac0c704b5)) (q (w 0x106a3bbc28b07da 0x1b6a3bcc243096e 0x1df604e877b87da 0x10b23bfc4030771) (w 0x1d7a3c0c3b7096a 0x1e0e17582e7041e 0x2023c2c3ed0749 0x120c277478780da))) (q (q (w 0x1e2e25784de8f13 0x1ae43af478d8832 0x1d3c1d3478f852a 0x134027825c8f23) (w 0x1e5609582468f27 0x1c1a248c37d0921 0x1b723cbc4890916 0x12d4218479987da)) (q (w 0x1e760ac84328f37 0x10b23cfc4030d89 0x120c24f47a18906 0xbb410e82bc8f47) (w 0x33439047a585ce 0x1e9e23084e08e43 0x17223d4c461083d 0xbaa3d5c68f0806)))))) (q (q (q (q (q (w 0x1d7c15e87ad83c6 0x86c15e47af8526 0x7aa3d8c2e705da 0x1ebc15e820f00da) (w 0x1b63d882930ebe 0xaec15f821d0371 0xe8a0f5c2e705da 0x1ece18187af87da)) (q (w 0xeda3dac16d04b1 0xaec0dc479b8f36 0xa401582468f6f 0xae04887948053) (w 0x1ee633d84830ce9 0xeda3ddc4030d85 0x10f422647bd8632 0x1efe20186c6889b))) (q (q (w 0x1a3e0c38b0675 0x8443af45158a2a 0x170c3df86888f87 0x1f1605680c7019a) (w 0x1a3a3e3c16f04b9 0x31c06687ab0d8e 0xafc3af47c9815a 0x16da3e5c2ed05d6)) (q (w 0xe2c38e47cd8806 0x1f3e14d82568e3b 0x9b43ca47d182a2 0x1f4e14287988f2b) (w 0xb1c12b81e701f9 0x78e0f1825683cf 0xc643eac40d0861 0x1f6626787728faf)))) (q (q (q (w 0x19ea3edc26d0f31 0xbaa3eec5a10406 0x1c823efc115057a 0xa440dc47218492) (w 0x2743c247e1852e 0xafc0f182ea8fc7 0x172405c863883c7 0x1f2c3e181ea8fcb)) (q (w 0xa4c10e82ec8f87 0x1f9e18186a68f97 0x124a373c0470dcd 0xbe4193449388ba) (w 0xcae17c832a864f 0xc42194c2f90651 0x4a40b842f785ee 0x5ce094817282e3))) (q (q (w 0x52a0a6c1270299 0x49c0a7414b824e 0xc4622e8490829f 0x11ca23ac45308e9) (w 0x114c238447388a6 0x57e090815e88e3 0x5820b1c12102c5 0x48c11b41218242)) (q (w 0x8de179839c82c3 0xc8a187c2ef061d 0x47c09e432385e2 0xe7622a848c827b) (w 0x4fa207c457081d 0x47c0a0413f823e 0x34606886f28283 0xdc2246c1110f61))))) (q (q (q (q (w 0x11543cb437187fe 0x1b6088806c8923 0x1a282c11f0a09 0x142400345118a22) (w 0x1e28780068a13 0x6aa287c53b0355 0x15040d5453b8a7a 0x5862a781608357)) (q (w 0xcfa29ec55d067d 0x158c19f45418abe 0x15762b2833e8a9f 0x8da19fc567067d) (w 0x15bc11b455f8ae2 0x158e2bc840e846f 0x103a2b2c57d081d 0x15dc20745678af6))) (q (q (w 0x146e2c9851a881f 0x14f2287c5930a1d 0x164c207453d8b26 0x14a62ca8528881f) (w 0x14ea284c5950a11 0x16542a0453b8b2a 0x14ae2c8852a8a83 0x155a29ac5910a69)) (q (w 0x16442b145578b22 0x14b62c5852c8ac7 0x6aa003c58b000d 0x162c2a741ab8b16) (w 0x15b62ba856c8a9f 0x1572288c5750a21 0x15d42af455d8aea 0x14c62aa85308abf)))) (q (q (q (w 0x153229cc5550a71 0x198c00c454d8aaa 0xd1e1a380188aab 0x6217cc2f90031) (w 0xd3400c43438686 0x15be2fa8018869b 0x622b8c65f0031 0x19b400c45758ca6)) (q (w 0x15e633280188aef 0x622bdc6570031 0x183c00c457d8cb6 0x662cf80188b17) (w 0xd4200bc01706a1 0x4c1a8400d801a 0xd462f285548027 0x159a2aac1250ac9))) (q (q (w 0x4942074565824a 0x158e0928562881f 0x15c22b3c5cb0add 0x17542ba456f8bbe) (w 0x15d62f585768ae3 0x15ea2bbc5e70af1 0x176c2be45798bae 0x15f62e7858a8af7)) (q (w 0x1de200cc5970031 0x1c2c11f458b8266 0x8bc39c45918266 0x91412081310462) (w 0x165602e81848b27 0x1b622cbc1690875 0xab416a459f856a 0x183e13e82d88beb))))))) (q (q (q (q (q (q (w 0x17d2329c09d074d 0xc6430c45f584fa 0xe6c18d850a8caf 0xa9232dc3b50772) (w 0xe2c251465f850a 0x1996099823e8cc7 0xb9c107821b0f6d 0xafc175466d85da)) (q (w 0x19b43f0820f0db3 0x1bce3c5841a8cdb 0x1c2e1cb83950e6d 0x12d4123812b0839) (w 0x1cde1d483a30122 0x6e238dc71b0481 0xb8a107c21b041e 0x80416c421b8536))) (q (q (w 0x114c22a849e8e73 0x15742c184748ef3 0x1e5e1ad83a88f17 0x9423d8c23504a1) (w 0x104c25d47b78972 0x1fa60ac84308827 0x93a3d0c40d0f41 0x55c12947eb8966)) (q (w 0x1fbe15884f28fdb 0x197433584610831 0x1ada3f8c2ef05ea 0x1fce229845909c2) (w 0x137a3fac4cf0f4d 0x134c27147f788b2 0x1d223fdc2790ff3 0x76c27847fd88c2)))) (q (q (q (w 0xbbc1d147ff83b2 0x76c27a480185e6 0x15fc239480383b2 0x704402c4530a7a) (w 0x75c3f587fe900f 0x14f42b447eb83b2 0x202e0bb824e9013 0x10c2406c4570835)) (q (w 0x764127480f896e 0x1fde22987f69023 0x1d12272c1bf09c9 0x1fe2409c46d0612) (w 0xd4c3c647f984e6 0xf4218478d88da 0x205e206841a902b 0x107240ac03b1029))) (q (q (w 0x103420c4819804a 0xd641ae841e9037 0x201e1ae8806903b 0x207e22c845509dd) (w 0xa84410c4d709e5 0x2096265867e9047 0xb52406c4531019 0x1d7427048278542)) (q (w 0x20a601181808ebb 0x3400b80130add 0x13960e084e49057 0x1e3a412c4c51049) (w 0x13ca3c7c2950bd6 0xd5c3a2482d8536 0x16241ce482f86a6 0x20ce15482d69063))))) (q (q (q (q (w 0x20d622984570831 0x97a41bc4d709e1 0xd5c364425f82a2 0x160c23846c986a6) (w 0x163c1ce48398aba 0x20f626884e29077 0x150a413c273104d 0x15e241fc1ef03ea)) (q (w 0x1a2400b800d0026 0x210e1ca83a29083 0xe72398c73104a1 0x7a43af48458b1a) (w 0x444246806d0f06 0x87410881b880db 0x1e0e18983be891b 0x1d82423c24b0975))) (q (q (w 0x16823b0c73704da 0x175433c85b700da 0x1cc615387309093 0x20ca425c4830b7d) (w 0x11b420c41f383e6 0x2004328483385fe 0x56e0ad824e909b 0x574129484f8546)) (q (w 0xdac1b3842c90a3 0x21560b2825890a7 0xdea42bc27f09c1 0x147c05e437b809a) (w 0x2b412b4859800e 0x2176230849e90b7 0xbb427381cd0455 0x1f8424686d8839b)))) (q (q (q (w 0x1d8242fc1eb0522 0x10421e47618606 0x217e27d885e90c3 0x3f2431c0b90d8d) (w 0xdfc254486580ea 0x21a624284ee90cf 0xc541b8c37106ed 0xc0c20e4377890a)) (q (w 0x44410782e290d7 0x3fe06f80fe8223 0xe9a08ec11d0cd9 0xf641d2420f8a2e) (w 0xa9c128451787a6 0x1d4e3a984f08cdb 0xe9a400c3ed1001 0x21b604e82ef05e6))) (q (q (w 0x19aa437c09d0de9 0xe44205466b9002 0x524123480189f2 0x21ce029833690e3) (w 0x21d6205837f0669 0x213407680e90e45 0x1bd632882ef0dea 0x35a426c187086d)) (q (w 0xf2c32c487390e6 0x21e61e2865890ef 0xedc08d80ad10e5 0xbcc178865507a2) (w 0x24443c84cd05de 0xbbc1798651074e 0x19406b487390ee 0xf3c32c410b8216)))))) (q (q (q (q (q (w 0x21e613e824090ef 0x90243dc2bd05c5 0x195243ec22d0516 0x18ec1e583c50dea) (w 0xbaa313c62710e6 0xb4a31dc19903ca 0xa0c3a846f5854e 0x21ce116866c8ea3)) (q (w 0x81443fc38b0941 0x22062678776840b 0x189e31388770ccd 0xeca333c2010941) (w 0x112a43bc2f305e2 0x189c32c488382ea 0x22161bf840a8c4f 0x95a382c4f90e09))) (q (q (w 0x8ec25d482d905a 0xf2c4368650910f 0x5a412e486d8cb2 0x1944262866a9113) (w 0x1946436860d0996 0x19ae14d81ed05a5 0x58a2fac1050be9 0x1b54129486d8a6a)) (q (w 0x3400b85709117 0x15c2446c6790026 0x1bf2447c0a1014a 0xe4c1db46fd8416) (w 0xd741e9833e9123 0xabc15987069127 0x10c40ef815e912b 0x27c28a4897885a)))) (q (q (q (w 0x9ac06f4899812e 0x8c28a88929137 0x8fc271824109c2 0x1140638072913b) (w 0x3e2022c6e704ae 0x9c42c40739136 0x904122822d0462 0x110c2cb46e78742)) (q (w 0x2ec3f6813e8b2f 0x150c29f85110a56 0x94c01f83b690b3 0xab438f489b8176) (w 0xe4c3de489f8806 0x215615f88549143 0x107426583030ba5 0x49408f84c90bba))) (q (q (w 0x17761f68760824b 0x1b3a451c28505a9 0xf2c2ec48a58806 0xe4408c80808bb3) (w 0x1bc637883b48103 0xcd2453c10d05cd 0x46c17548a986b6 0x21ee086887a9157)) (q (w 0x22b6065806101ad 0x48c08f809d0485 0x174a08fc1250b9a 0x128a08fc11f0bb2) (w 0x9f4122412386aa 0x118413f8726824b 0x12b41bc84928b9b 0x117c2524379894e))))) (q (q (q (q (w 0xbd42b244938902 0x158e17a8562894b 0x103a2aac2f50aa9 0x2a444742f585ea) (w 0x15962298892881f 0x7ca2e9c3e91025 0x114c3c541f3820e 0x82e105863a8bb3)) (q (w 0xdda08ec4fd0239 0xd54417437787fe 0x1e2e1aa878c8c77 0xdda364c3e90d91) (w 0x4cc37f43778702 0x1d0620687408703 0x1c2c26a8887074d 0x71c00f8037100a))) (q (q (w 0x1f5419a833706ae 0x103420c841d0f42 0x155425d478d823e 0x2cc1258515100b) (w 0xed4361831b0632 0x47c12486270766 0xe4c18183051027 0x90a417c3930746)) (q (w 0xe4c39e48878276 0x98c132824e911f 0x10b618c842c9127 0x1a8441548af881a) (w 0xedc01d84329057 0x1454252831b0906 0x12d41bb833f0aba 0x2405548b1823e)))) (q (q (q (w 0x118c20c40ab801e 0x94a231c4b505fe 0xe8a459c0b3046a 0x50245ac3e90eae) (w 0x7dc1c648b7837a 0x118433141f783f2 0x1c7a45dc6b31173 0x22f605c8403056a)) (q (w 0x107420c81c708e5 0x5c00c48bf896a 0x23062d38013001a 0x1d32461c4b110d1) (w 0x1184379858b0742 0x7042ec46f38266 0x8da3a6c49d0942 0xa0c271423787b2))) (q (q (w 0x93c01d80be918b 0x119438340bf84a2 0x47c20e841b06b6 0x13541fd84ee86b7) (w 0x1b4e36984f0918f 0x47c1fd83ff0e0d 0x124608f84909193 0x1a2c9c11f0b25)) (q (w 0x47c2844007823e 0x1c2e08f870a8a13 0x142a28ac11f0a29 0x47c288450b823e) (w 0x150e08f85428a23 0x14fa2a2c11f0a89 0x47c287453f823e 0x14ee08f853a8a1f)))))))) (q (q (q (q (q (q (q (w 0x196a0d5c11f0355 0x47c383465b823e 0x20fe08f883e8e0f 0x1b9a44ac11f1129) (w 0x47c44e46e7823e 0x226608f8898913b 0x48208fc11f10b1 0xed242cc5110a6e)) (q (w 0x110c21b48cb816e 0x14d40af48cd82d2 0x4c2bd48cf8a7e 0x3634b8017001a) (w 0x20fa009c515067d 0x5e16a82d9053a 0x121427783690939 0xe9c11e841e91a3))) (q (q (w 0xc541d9441f8606 0x22642aa48d387fe 0x147246ac3190636 0x4e411f451d8a12) (w 0x23660ed839c91af 0x4a3b4c27d0ed1 0x133c36848db85fa 0x237e1e7869691bb)) (q (w 0x1aca470c09d0751 0x1742d382270de6 0x1bce09981ed030a 0x60a471c1690879) (w 0x1174472c43702a2 0x23a60a8843c91cf 0xd3c1a2834b0019 0x54439f863291d7)))) (q (q (q (w 0x1a842218437119a 0xa6c22e84a308c2 0x23be26386a091db 0x23041c581ed11d9) (w 0xd141a7834b0442 0x2382476c2230d66 0xf8433c882b0606 0x238627384c30982)) (q (w 0xd2c1a288ed0d72 0xb7c16d845b069e 0xd2c1a288e091db 0xb6c16f845b069e) (w 0x230402e88e691c3 0xd140f68227087e 0x102a473c34f0696 0x1bdc1fc84970ede))) (q (q (w 0xce41bf84cf0d86 0xa6c22e843d0626 0x1bfa24bc18302a2 0x2b40bc80d70122) (w 0x14c11682510e7e 0xb043dd85c28edf 0x1a243b7863311e3 0x239c3598497078a)) (q (w 0x7b447586f30d42 0x180c16f82dd0536 0x125e47086b911da 0xd14379c3cb0019) (w 0x612470c34f0696 0x238433c48e78266 0x187224bc49711db 0x2132479c4970996))))) (q (q (q (q (w 0x10d20c9c45d0326 0x213622e8437009e 0x11740b787930879 0x2443c286b88f27) (w 0x12e40958247098a 0x634301824f02fe 0x18cc30e81ed02a2 0x13143bd86b88f0b)) (q (w 0x13434480d70122 0x1e1421e83250086 0xa6c22e884d0f26 0x1a5a3c2c6790c3a) (w 0xc0c3b083e110ea 0x1324262882b0d72 0xd2c1a283290776 0x1dea43ac313069e))) (q (q (w 0x22ec46048f58122 0xd140f682210446 0x10f245dc34f0696 0x5c243ac45d10ea) (w 0x6d412488751176 0x20ac26286b90cf2 0xb7c47987850992 0x125c30e82db05ba)) (q (w 0xb7e1a58345069e 0x100c34b83c51081 0xd2c1a287858d86 0x18cc16085c3069e) (w 0xa6c26286b905be 0x1f5a16fc4970c3a 0x228433c449782b2 0x33416548758996)))) (q (q (q (w 0x2b443a88410192 0x6d401480a501ae 0xd3c1a58345036e 0x22ee066825c90eb) (w 0xd14479c3c50019 0x19e247bc34f0696 0x93a47cc0a911ea 0x6443b34427884e)) (q (w 0x23e4123814d1142 0x1a2426584c90cf2 0x1aac43a81b111ee 0x131435c82dd05be) (w 0x130c35c414d85b6 0x1d9e1c9874a85b7 0x4cc37f825d0c65 0xc40b984211056))) (q (q (w 0xd140da8009005e 0x24422d834f0696 0x1c2a018c60301aa 0xe9c1d4837307d2) (w 0xbec37b86c30cf2 0x130421086b9098e 0xcc09981310d42 0x6d40a8817302fe)) (q (w 0x180c330845b08a2 0x22860ac873e90eb 0x2284319887504b9 0x52c30186ab0536) (w 0x24430e81b10062 0xf3c006403181aa 0x230438e86b281ab 0x7b401882210446)))))) (q (q (q (q (q (w 0x1aac1a7834b068a 0x4a018c14d05be 0xc1417e80b30176 0x14c16083370c66) (w 0xfec20180d70b86 0x1ef446983b3015a 0x198422883930632 0x21020a5c8e10cf2)) (q (w 0xd140a5887591e6 0x1aac16e834f0696 0x1ae2018c03105be 0x170c22584c10f0a) (w 0x133445086330582 0xa6c1a7834b068a 0x1ad20a5c6030d56 0x1acc111814b01aa))) (q (q (w 0xb7c1a7834b068a 0x356018814d0c3a 0x52c110871d1181 0xc406a88df0d6a) (w 0xd140f6814d0c3a 0xb7c355834f0696 0x35612c86328063 0x60c0a5c15102b2)) (q (w 0x7b411388c100ba 0xc41a7834b068a 0xcc4219414d8c06 0x60c35984830942) (w 0x180c01881ed0296 0x11a4383414b829a 0x23040f6887e829b 0xd141a7834b0442)))) (q (q (q (w 0x52c11186b30906 0xb76099861c8297 0xb7e22d81930841 0xd2c1a284ff0019) (w 0x1fd435c444b869e 0x112c173826d097a 0x131435c444b8062 0x20ac02e88e689ff)) (q (w 0xd3c1a58345087e 0x7b402e88e48d6b 0x88c30182271182 0xd2c1a7814b0d56) (w 0x10d23c2c45d068a 0xbec1c583350626 0x52c355845d05be 0xd3c1a582211182))) (q (q (w 0xf0c33c42df868a 0x10d418983290ec6 0x11740a586ab02d6 0x20ac11088c10716) (w 0xd3c3c286b305be 0x117421b834b068a 0x1a220b5c14b0d56 0x96c05680cd1122)) (q (w 0x213433c831302e2 0x1d1c35084c7086a 0x117430181b502a2 0x11740f6816b086e) (w 0x5ae0a586ab0062 0x1554288839b0975 0xa2413b85450a86 0xb7e0bc805b047e))))) (q (q (q (q (w 0x204c12882af1191 0x1984228839b010e 0xabc3614785899e 0xd743c2811f113a) (w 0x114411e86dd09c2 0x1e16267822d0cc2 0x7b411386b51181 0x1aac1a7834b068a)) (q (w 0xddc3c247f58296 0x4b409988f70d12 0x1e160ab81530262 0x1acc3c284c10d71) (w 0x4cc35087250fea 0x5ac116826d047e 0x60c3b882528f0b 0x9b439280910f0a))) (q (q (w 0x8b401881ed05ce 0x141445988748ee3 0x4b40988035055e 0x60c3a38253049e) (w 0xd3c1a5834502fe 0x1e16116866108a2 0x13f435c84cf05bd 0x1144227841111d6)) (q (w 0x54c3b8822d0cc2 0x35c064868902ae 0x1e140bc86ff0122 0x170c02981ed0296) (w 0x8ac08b876f056a 0x6c40b586030fea 0x25c4764179836a 0x1dbe27584ba85bf)))) (q (q (q (w 0x324344839b076a 0xad429f85c30ac6 0x11440568251055e 0xfe406c80fa8ee3) (w 0xe6c1da85c3011a 0xb7c43a88bd0166 0xc41a7834b068a 0x614099812d0ee2)) (q (w 0x8b40f6878502a6 0xbf419b40d98296 0xf6411b83230ac2 0x13cc24284bb075a) (w 0xabc41b84d704a2 0x1c28284a50ab6 0x36428585110a2a 0x614099812d0262))) (q (q (w 0x7b43c2815702f2 0x8b40a5866108a2 0x1fd411581170d66 0x6d40d8816b0c06) (w 0x1104225882a81b3 0x1aac1a7834b068a 0x45c06c81798296 0x6c43fa86b30456)) (q (w 0x366301816b036a 0xc4c344877f0b85 0x10f405680cd018e 0x117406c863304ae) (w 0x3660a586ab0062 0x133c1e587770cf1 0xd2c1a286b9001a 0x4cc35084c1069e))))))) (q (q (q (q (q (q (w 0x7b40a8860302fe 0x45c0bc40d981b2 0x6c422286b30456 0x5e60a586ab036a) (w 0x9b417384fd0019 0xed2115c22d047e 0xc4c21e42378166 0x11741158417066a)) (q (w 0x1aac1a7834b068a 0x8ae23086b90716 0x634115811b0019 0x884460838b0946) (w 0x20ac11186b303da 0xd3c0b580d90886 0x52c355834b068a 0x32c194400d8062))) (q (q (w 0x95c21e80cd0457 0x3640c6800d0c66 0xc41a5845d02d6 0x60a006c14b0d56) (w 0x113c11388c100ba 0xd3c1a5834503da 0x5e430184c902a2 0x3430e825902d2)) (q (w 0x3660a586ab0062 0x36421a83130efd 0x33406386890b86 0xc422e825b015a) (w 0xd4206cc14b0d56 0x3fa0b5c0a1014a 0x126007804d0092 0x35c07fc0a101bd)))) (q (q (q (w 0x3ec07e807500fe 0xd3c1a581b7036a 0x3241dd810d0062 0x187203fc34b0652) (w 0x18ca03fc07f001a 0x170c34480d9117a 0x1fe34b83c500fe 0x1b7c1fc80490b85)) (q (w 0x6dc06c86330dca 0x1a241898031069e 0x52c355807f064a 0x22f408685c28063) (w 0x187431980a901ae 0x134021800d01b2 0x1aac03f83250d12 0xc601886790296))) (q (q (w 0x13613687990f1d 0xea426483030d41 0x238433c84ff07da 0x1fe006861d0122) (w 0x1fc06b82e1048d 0x104301817f0256 0x5440c681710096 0x36430e843d086a)) (q (w 0x7b40da845d001a 0x36018814b0d56 0x19e2018c1050e69 0x1fe1c9804b8996) (w 0xca2064c45d0869 0x1a2206cc34b0756 0x213406c814b878a 0x122064c6970192))))) (q (q (q (q (w 0x6d40db82c9069e 0x36614286b88093 0x4cc181804b0c39 0x1a843018185066e) (w 0x5e613f82da8097 0xecc1db84030a39 0x5e411f84b90462 0x92433084cb0c3a)) (q (w 0xf4c1b4801285b7 0xedc19a808706aa 0xc0c1d383a30766 0xb7e33084510726) (w 0x19e426582dd05b5 0xcc025805b05be 0x7b41a583130652 0x1a84301800d0c92))) (q (q (w 0xfb435c404b8d12 0x19e418183a3098a 0x4cc30e807f0996 0x12c21e815102fe) (w 0x7b422e88f70d12 0x32421f86a10c06 0x6d400681b10452 0xf941f585608097)) (q (w 0x198422882db8a16 0x2cc11a866c85bb 0xb7c1d1831505ba 0x16c02b83030726) (w 0xb8647b868885bb 0x12c319864905ba 0x8a4064843f0d42 0x180c0da800d0362)))) (q (q (q (w 0xb74474818285bb 0xb7630181ed08ba 0x15c02d82df05c1 0xc4c3018303066e) (w 0x8a421f86a105ba 0x3240da800d0362 0x4cc0bc823e85bb 0x7b437a4179845a)) (q (w 0x3402586330c92 0xb861e1868885bf 0xb7c06cc4c501b1 0xb7433c81790c3a) (w 0x10fc350804b0c66 0x6c430182290192 0x12e0068649036a 0x3ea064c719049d))) (q (q (w 0x3cc12385c3011e 0x9541368101015a 0xa9c06486f505ae 0x6d40a881870592) (w 0x12c0f6834f036e 0x10dc00686490492 0x9f4169408f88ba 0x1874006864903da)) (q (w 0x3432482a7011e 0x28402482f8811f 0x91c08285c3014a 0x64c21e827d0c3a) (w 0x63412485e508ba 0x23c169826d05ae 0x192415381ed0096 0x1e4c1944049801a)))))) (q (q (q (q (q (w 0x18cc0b4843d11ee 0x12c1a5845d0092 0x1241fc882c8093 0x23c37c8632811f) (w 0x3432483b30962 0x1241bd831307f2 0x13e1928689009e 0xd6c29981c30a75)) (q (w 0x121c25784d50242 0x13d437c803b090a 0x32439886f51046 0x7b43308451054e) (w 0x1241fc81750846 0x111c35984430d42 0x23e025800d0c92 0xd2c02783bb0651))) (q (q (w 0x1174471404f8092 0x1174047843882f3 0x23e02581790c66 0x18cc04781510e65) (w 0x12c006864902f2 0x126027804907f2 0x170c025c0c704ad 0x3413e8648809f)) (q (w 0xab40278632811f 0x23c169829b0dea 0x13e006864903da 0x23e006866b0c91) (w 0x7b404786f501a9 0x1a82047c00d0c92 0xec412a40d58992 0x3406c86488327)))) (q (q (q (w 0x8c09e40d98c3a 0x13c06c808e827b 0x5644078728809f 0x3661818740811f) (w 0x8a619080bb0f35 0x216a16ec52b0a7d 0x64c06442df8536 0x23e0ac82a7011e)) (q (w 0x62e020818b02e5 0x13c0a887d711dd 0x64e17080490d56 0x61e0c681870841) (w 0xb4c14d87c504b5 0x1cac35c863304fe 0x1a8406a861d0982 0x64c33c815103da))) (q (q (w 0x36027800d0c92 0x6361e283190d11 0x13c0a8800d0faa 0x3634b80490d56) (w 0x12a024c3190f41 0x804169404f8536 0xb8618183a68327 0xc3a17cc22f047d)) (q (w 0x210a190c5150ab2 0xeca191c30307c6 0xc9618c839907f6 0xe321a2c50f0afd) (w 0xc3420e437b9012 0xa8441b43bb826a 0x1c1c1e986c287b3 0x9cc16884870f16))))) (q (q (q (q (w 0x127c25188d109be 0x198422884610f4e 0x1282168c4cf0ea2 0x142a21fc369090a) (w 0x137a220c53f02ae 0x1382222c4d107a6 0x14fa225c4d304ee 0x9b427344d1890e)) (q (w 0x15661d2824107c2 0x1e222adc1bf0e0d 0xa6c16a45e5899e 0xa6614c82e28cd7) (w 0x119c26f83550939 0xda41b683348cdb 0xaac15085428d13 0x1ca616082ea8dbf))) (q (q (w 0x1a8410082d105ad 0x1aac44484c90c06 0x31c12d829b11ba 0xb4627f87d90b86) (w 0x60c45a872d11b1 0x35c1e580530cf2 0x1fc12e816b02a2 0x198422884230f26)) (q (w 0x11c06f80f880ff 0x6dc0da8173001e 0x180c03f825d069e 0x352023c10f018e) (w 0x63412e81510faa 0xb4402388890d56 0xffc1fc84cf09e2 0x31c1ba86c307f6)))) (q (q (q (w 0x13fc32487d90b86 0x48c26f40478296 0xb4c13988c908ce 0x121c3a8866108a2) (w 0x19e203fc4cf09e2 0x23241f480df8796 0x126427084df04e6 0x11443a8848700fe)) (q (w 0x133c27886490cc2 0x2ec00f850a80ff 0x954459817f0306 0x161c1ce88d903be) (w 0x198422885610a82 0x5ae1c988b48247 0xdcc047812301be 0x1fc1fd84cf09e2))) (q (q (w 0x11c31982a70df6 0x1d203fc4ff0c92 0x6d408580d700c2 0x1d0c07d80ff0696) (w 0x6d40db82c9069e 0x18c0a3819680eb 0x31412a835102a2 0x180c03a80ad0182)) (q (w 0x1e7c2e1810f00fe 0x1bec1fc82a7001a 0x13fc32480470c66 0xa6c47840478296) (w 0x1acc3d380d480eb 0xbac171850104da 0x46c267800d00ea 0x2324434407f8296))))))))) (q (q (q (q (q (q (q (q (w 0xf9c2338469112a 0x9b435984e309c2 0xacc17582e30a02 0x1984228829b055e) (w 0x35608d84cf001a 0x11740b883290879 0x218207dc34b036a 0x19e447a80d70086)) (q (w 0x10e08d845d0796 0xca421e818f0869 0xd2c22e804301f6 0x46c47c80d70756) (w 0x2cc18285148087 0xc643de83370176 0x5ac19f80430d56 0xf2c02986790726))) (q (q (w 0x46c330845101ae 0x1e9a021c8f90c66 0x1984228835b0f2a 0x20cc237870681f7) (w 0x1404176826d09c2 0x132435080fb0d66 0x95425b823303be 0x23e402180ad04a2)) (q (w 0x1b0c278837307f6 0x34330845101aa 0x1fc319811b099e 0x10e0a584ff008e) (w 0x1ad419c83190d55 0xe442d381ff00ba 0x13e425384a906fe 0x11e006845b08ba)))) (q (q (q (w 0x3640a884370d55 0x1304350844f0e8e 0x237c22e83cb0cf2 0x18740ba82010c06) (w 0x1f3c368407f892a 0x10b421984af02a2 0x180a06ac483031a 0x354355817900fe)) (q (w 0xeac021834b0652 0x10ac3c640d98c92 0x234c181842d0fae 0x1a841c986ab081a) (w 0x180c2248679088e 0x13e402384a70986 0x198422d845108ba 0x1ae4021861d001a))) (q (q (w 0x1840a78196808f 0x180c0b7884d0886 0x6c406a807f0d56 0x3640048043001a) (w 0x1f1406f40098c92 0x11c35986b90012 0x19e2004c6970c92 0x187411683cb0ed2)) (q (w 0x2431986970086 0x2634b814b0c92 0x11e1e5877d0cf1 0x1fe122812d0b25) (w 0x10c30e80470011 0x2634b814b0d2e 0xcfa023c0e905a9 0x13dc28a80d586de))))) (q (q (q (q (w 0x12cc013835907ca 0x90412283a50766 0x1b1c38d80b70162 0x198422884030726) (w 0x9b42e1814b013a 0xbac176829b0582 0x46c021861d001a 0x36627e84c30cf2)) (q (w 0x8b422d83930ab1 0x364319809d0296 0x187427e84c30cf2 0x1d414c40d98086) (w 0x46c00681b70362 0x52c02180d90d72 0x234c44d8012801b 0x19e41c983e3012e))) (q (q (w 0x8b433084510796 0x138411f835d0046 0x8b426784e30e4a 0x10c30e80d90d72) (w 0x1ae4145800d0c66 0x52c021861d01b2 0x12a2004c6970012 0x7fc307400d8722)) (q (w 0x1d6257842e8087 0x142a06cc4830f12 0x57411440df8176 0x7740f0842e81f7) (w 0x2fc003851e81ff 0x52e15388a08247 0x142a0b8c3030dd9 0x3ac1694173813e)))) (q (q (q (w 0xa0436f40eb85ae 0x1194464417985b2 0x13b4250849f0c76 0x6363bc82a10556) (w 0x63e16b80e705a5 0x12ea0cbc36d076d 0x6a622c81a902c2 0xecc0d8c36f0ddd)) (q (w 0x5e416b41b587fe 0x6c61b681b082f3 0x20f20d4c4570351 0xc8c19f41b787c6) (w 0x11bc27042998a2a 0xb4618483a28593 0x96a184c4d50975 0x75c0b143298582))) (q (q (w 0x6021a5c181030a 0x134c270434f807e 0x60c0d0816286a3 0x6861a588b70282) (w 0x6821adc2a709e1 0x142428885330a5e 0x10d617e833e885f 0x113e0c088b70305)) (q (w 0x1146411883f02f1 0x13d222dc1330249 0xdbc383445d8856 0x119617886ef103e) (w 0xffc267816b067d 0xf5c06a44a787f6 0x144436f84f309ea 0x1b0c0f0846481ab)))))) (q (q (q (q (q (w 0xf8c14483d78dde 0xb2614182c888cb 0x682254c39305c1 0x14c429c85150166) (w 0xcbc18c83e5067e 0x137e01e8359062a 0x155429385390341 0x194426f44f785ea)) (q (w 0xc141c983b30d8e 0x13fe139835089bf 0x147e18283150025 0xe4c1d284df074d) (w 0x8043bc44a98952 0x12a640f84a889bf 0x1c1a06ac51501a9 0x14fa2acc31f02aa))) (q (q (w 0x1f44386458790da 0x4a40dc40d981b2 0x96c12e82bb057e 0x26c16d45938012) (w 0x169e328831505b7 0xecc01e84a9010e 0x170e40f86c70726 0x612301c01d1051)) (q (w 0xb6a307c01d0046 0x194415384f506de 0xe4c1d9803d010e 0x117230ec81f0d8e) (w 0x14d405e834b055a 0x7d441f853f0a26 0x8c307818103de 0x2f601e8087003a)))) (q (q (q (w 0x117618a837b0675 0x144e22c84570975 0x11422e1c2390b85 0x20fc0c74451820a) (w 0x183e40f8823054e 0xa34319c1e10a7d 0x1e6437786c30ff6 0x1144330c64f0c93)) (q (w 0x144428581a90a3a 0xe4c1d9803d000e 0x198233cc6510d8e 0x131433c860f0c8e) (w 0xe8c01285110a16 0x8e425480870b86 0xe4c1d9803d0ca2 0xc641a5460f8d8e))) (q (q (w 0x1f9a33cc1770cc3 0x113c20884170e92 0x35c02986790302 0xf41d180ad0236) (w 0x105e36383930766 0x1b0c3fd84e50c65 0x105e20b869d0dde 0x1e64272c4c90fcd)) (q (w 0x614095824704da 0x2b408d80d700a6 0x1926324869c8c67 0x8e40d484170c66) (w 0x142429980070746 0xf428585110a5e 0x194436383930766 0x147c1268716800f))))) (q (q (q (q (w 0x14bc18182fd089e 0xe4c1d9803d0a22 0x1d2435b41a98d8e 0x14c0d4441788a6) (w 0x2b408d863381ae 0x105c1c983a30d8e 0x131400384170c92 0x9401e850b0c1e)) (q (w 0x1b1c04383a30766 0x12a404886510726 0x912003c5c30472 0x1c622e1c12d04f6) (w 0x90c1228185059e 0x14fa167c021004e 0x8f413d817f03be 0x20fc15682d309ea))) (q (q (w 0x25c28585110a3a 0x352307c651013e 0xe9c2e18359059e 0x1474288845081ab) (w 0x21c01e8651017a 0x9431940bd9046 0x18742d883a3021e 0x24404380bd10c6)) (q (w 0x12a430d86150c16 0xecc05680070ca2 0x91205ec6c70726 0x1fba167c12d037e) (w 0x200c29f445189ae 0x135419f461d859e 0x18ce27a84f306de 0x14fc096832f0309)))) (q (q (q (w 0x114430e8633056e 0x19260e081848c3b 0xe941d383590c39 0xecc01e85150a16) (w 0x194428e86c70726 0x1b1c1c983b3007a 0x190a33cc81f0c3b 0x4cc3b486978982)) (q (w 0x19e633c82310486 0x141428f82af0e2d 0x2cc37f8133025a 0x1b1c1d9803d045a) (w 0xe4c1d283a706b2 0x207c32886790d43 0x14d43c4834a8cf3 0x75c382853f0c96))) (q (q (w 0x12cc117826d037e 0x6140c086410c86 0x35437f8243048a 0xc098830d0042) (w 0xe941d383e10cf2 0xe4c1d9803d0ca2 0xe04e881f0d8e 0xbf428f88d50611)) (q (w 0xc2604b83930606 0x10ba001c0030179 0xe8a33cc0250606 0xc5418c867905b6) (w 0x2b432880d700a6 0x186c1c983b3007a 0x1aae36380870122 0xe4c1d9832f0351))))))) (q (q (q (q (q (q (w 0x21c30d8651004a 0xb3438886ab0d8e 0x6a600380030952 0xe4c1d9803d0b4d) (w 0xe8c36380870c36 0x1c1c984a90352 0x9140e484728353 0x1a82239c1330b16)) (q (w 0x1a8637f85a78262 0x18bc35185df03d5 0x13f408d84c10012 0x1aae16082e683d7) (w 0x9b4260862f0b7a 0x2c412182410266 0x13f4363861d0462 0x58a359c11b103e))) (q (q (w 0x14ec0f585330f12 0x8bc13681bf03ae 0x9140c281810966 0x4c418680210486) (w 0xecc01e881f0d66 0x58e1c983a70d8e 0x8b437f85130b4d 0x58e328839302c6)) (q (w 0x18bc2ef885f0d45 0x121c27a41eb8012 0x1a8e15788208b4f 0x1416116812d0a09) (w 0x6a4001809d02c5 0x90c118861c8007 0xe4c1d38133061a 0x1ace260869082c7)))) (q (q (q (w 0x1944350869502c6 0x4cc28241638d2a 0xc04e81628a0b 0xa6421740038352) (w 0x5440c083190046 0x182406b825700a6 0x58e08d80910c36 0x180c28a82990aa9)) (q (w 0x93412584bb084a 0x22d414d836f02c6 0x2f426786c30dde 0x186c30a8623010e) (w 0x2b400386510952 0x1b1c1c983b3007a 0x1da432740078006 0xf8c13b83d6817b))) (q (q (w 0x8c412080bd02c7 0xecc098812d0c3a 0xe4c1d283a706b2 0x119432740bd903e) (w 0x914118822f01aa 0x194440f80bd0486 0xd6436383b3007a 0x2f61c983a5074e)) (q (w 0x7b40a8832f0305 0x1b8c16082e304ae 0x58c16686390b92 0x8c4058824104da) (w 0xd641d986c7015a 0x2f41c983a5074e 0x115437786b6817b 0xd2c1f2855881ab))))) (q (q (q (q (w 0x75c167853f0a6a 0x90c0c08185045e 0xecc01e81310042 0xe941d383590d8e) (w 0x4b405e41638726 0x58c30e82310486 0xf7205ec0d50ca2 0x3d41b7856107c6)) (q (w 0x133c36186ef116a 0x1144307864f02c7 0x25c28e850b01aa 0x6a6328803d013e) (w 0x12ec1aa84d50ac1 0xc2446a83a30676 0x46c06b8053062a 0x142c04883930d3a))) (q (q (w 0x92e328809f012e 0x6dc22888b507ad 0x8ec11e824b099e 0x3540568133025a) (w 0xf404f80970a3a 0xecc05e81a90ca2 0x198211dc3930d8e 0x1a7408d80d700a6)) (q (w 0x14cc0d4823b02c6 0x25c28585090a3a 0x194405e8091013e 0xe4c1d9803d015a) (w 0x14205ec0d50d8e 0x274350405180d6 0xc00380d5017a 0x98c27940038ca2)))) (q (q (q (w 0x1574252400789ae 0x35618a8319017b 0x14fa0b1c4a50975 0x11d20d4c1f903e2) (w 0xf8c2b041f186ba 0x9dc17c423b87d2 0xa7c154853e8497 0xc6419786788533)) (q (w 0x27c09886fe853f 0xb3e21a83a28553 0x20fa0f5c1eb0c85 0xc6c28f42f9845e) (w 0xe41a7430985fa 0xec01a81808073 0xb4a01cc039076e 0x1b7c13e876905f2))) (q (q (w 0x130435b42f98aba 0x170c1ac82f90d3e 0xe4c04e83a5074e 0xc1ff83fb0ca2) (w 0xcfc40e82d0869f 0x27c04b851505a3 0x4cc22d880d0072 0xe4c1fd83ff069e)) (q (w 0x190a1a7c0030ca2 0x13040f586910236 0x13e427d864087af 0xe3c02280fc885f) (w 0x102c16080c70722 0x1a7437185c90a02 0xf5c32786390d7a 0x100c04e83a507c2)))))) (q (q (q (q (q (w 0x1602022c3f90726 0xc3411884730a16 0xe941d38243103a 0xffc16843d78266) (w 0xe41eb889907f6 0xd3c0228133101a 0x11600186510726 0x145c2e1835905f1)) (q (w 0x10fc26f83a5074e 0x19441c9809d0402 0xce2168c0450006 0x8c428a830900ae) (w 0x13a424185630976 0x102c1bf83050e9a 0xcfc2b0810f05f3 0xe4c32086470b6a))) (q (q (w 0xfec20183f90ca2 0xbe42dd434f87fe 0x158419f83f90726 0x100c37483ff07f6) (w 0x95c09487e087af 0xb0406382e703c6 0x2420186e907ae 0x1ba444243d78ca2)) (q (w 0x114c22a8695093a 0x18b437482f8886b 0x10d419f856107ae 0xfe43288393069e) (w 0xbe61ff83fb0806 0xbe434b84fd0d65 0xe941d383e106b2 0x11400182d10726)))) (q (q (q (w 0x1f241944045813a 0x11432786390f56 0x11600183ab05a2 0xc342b282310a29) (w 0xe941d3858b0486 0x14741db42d18266 0xc34118836d0802 0xe4c1d3824305a2)) (q (w 0xe404e81330ca2 0xc1c980450266 0x1414059808c808b 0x144c154827501ca) (w 0xe9411682411136 0xeda072c6ff0726 0x13ac40242a98166 0xb46129825102b2))) (q (q (w 0x1944022809d01c9 0x15c19b40458efa 0xcbc0d040e58636 0x2320d0c3b70f7a) (w 0x185a046c0db0162 0x42416c40db8982 0x36e26280da85f3 0xc3630a84f90c3d)) (q (w 0x5e60ff810902f1 0x58a06dc04501b5 0x1a9a0b1c4e90906 0x11406d86230992) (w 0xf5e01a8338869f 0x10061b68369076e 0x15c227803b076d 0x10042ae852f0636))))) (q (q (q (q (w 0xb043ba44358002 0x18e42e4864f089f 0x14bc29b81a088b7 0xa7c1db41a1810e) (w 0x9432883930a3a 0x10d42ae81a1053f 0x19441c9802505fa 0x1196264869e8343)) (q (w 0x39416dc09505b5 0x11d605987b088e7 0xcea254c2350ede 0x3b402344df803a) (w 0x6e600481b8808f 0xd8a15ec0090579 0x243af43638012 0x147e00487a489d3))) (q (q (w 0x1f7a297c0090f85 0x243f045598012 0x1b6004806c8b03 0x217a246c0090919) (w 0x24088458b8012 0x476004811c8223 0x21ea2e1c0090df9 0x8cc25d40098012)) (q (w 0x11ce32884728c1f 0x5820a0c1c70281 0x14b417a84bb04ca 0x11140db81410a4e) (w 0xd3c3fb81a107b6 0xe400280250742 0xe4c00180450802 0x12ec19784f68283)))) (q (q (q (w 0xa7c0438089076e 0xf6c01280450726 0x50402280030342 0x1944043851c8113) (w 0x6de232861a82c3 0x5040448161032d 0x11401281b70006 0x1ebc00184030726)) (q (w 0xeda044c393069e 0xe4c0a0c0bb0636 0x99637480d6832f 0x65c14fc515094d) (w 0x22404a86510006 0xe8406d8417004a 0x14542b184a8832f 0xffc21a833f0ac2))) (q (q (w 0xe4c0cb86b707f6 0x36c0018651008a 0x22617e80250112 0x2241c984730745) (w 0x183a0cbc00307fe 0xfb435b42f589a6 0xe4c04483a3032e 0xffc0d0408981b6)) (q (w 0xfb41d1840307f6 0x36e02280030726 0xa7a0cbc5010a5d 0x56445982290c06) (w 0x224328800301b6 0x1dec1a78045036e 0x36e0f682e28113 0x1c1a044c089069d)))))))) (q (q (q (q (q (q (q (w 0x6863fc88c502d6 0x128a0dbc4c90d21 0xa8c2a142298402 0xcbe26d8412853f) (w 0xd3e04483930f65 0x95409782b31191 0x226c0ab80390466 0x223c04443db8176)) (q (w 0x104e262845a8803 0xb9c12b81290b01 0x13f406382c103c6 0x185431186090b62) (w 0x193a094c6e90826 0x4a43058413898a 0xd3c00180450806 0x105e16d83a68253))) (q (q (w 0x2221edc3db05b5 0x19441ed44358606 0xe9c00183ff0802 0x2240948393086a) (w 0x15d2094c40107d6 0x39420b43db8186 0x104432883930fce 0xffc200834f0112)) (q (w 0x63407540e58006 0x22432880030402 0xd3e26280e4831b 0x187c0bc88010b31) (w 0x43c1f5818d0aba 0x3941a786150b62 0xf841e9840307fe 0xfe432880450802)))) (q (q (q (w 0x20d2001c1290006 0xe04480030606 0x1562022c22d1135 0x22628082230f96) (w 0x108202ac0550671 0x396224814508f6 0x4a60a4820b09d1 0xbaa0a2c2910b85)) (q (w 0xaec2e141498b86 0x1b620bcc2ed05ce 0x5e414885810b86 0x1c403980fc831b) (w 0x205444b4071818a 0x82e264862e80e7 0xe8c10584110ea9 0x10a4090420b8726))) (q (q (w 0x9bc13d8542869f 0x112423b84208803 0xc4c2cb86568853 0xcd418d82da886b) (w 0x15d222dc393074e 0x181c2e4864f01a2 0x119608a85b281a3 0x6e21a7c34f0975)) (q (w 0x225a162c2c7058a 0x51439442c7881a 0x11ce04f8160828b 0x13341d5839f07a1) (w 0x6de0db861488ef 0x12a61c984c90ed9 0x105a269c73d0b79 0xf941c983150612))))) (q (q (q (q (w 0x1a4c2cb8690862b 0x136e13d88d6882f 0x13de3f385970d5d 0xb6416a81fb0531) (w 0x7ce0f98401020e 0x6e214cc4f70c71 0x78c2c042bb8576 0x77409044f782f2)) (q (w 0x14be45984750a5b 0x1ef4297809b0a29 0x16bc22785ef0282 0x129c29c83930806) (w 0xcda301c0030be6 0x35c28a8053060a 0x180c05683b1010e 0x50404885f3094e))) (q (q (w 0x100c2d7844f0bde 0x180e1c980030236 0x96c2f782db105d 0xecc14d80ad007a) (w 0x133c30184f30d8e 0x17cc2fd84c50c0e 0x180e001839311a6 0x145405987bd0a5d)) (q (w 0x113c29b85ef0282 0xfec2d7855d067e 0xc52307c5f30806 0xb0438c85af011a) (w 0xe942f9825b0536 0x2cc18a46178726 0x2b401e86170bde 0xc1430786c70766)))) (q (q (q (w 0x180c1d383a506b2 0x17cc2f885ed11a6 0x962301c0030726 0x1194316460f82d2) (w 0x185e262869c88cb 0x18e42c980cf01a1 0x50c0a384c50b92 0x215431c40cf848e)) (q (w 0x33e06782950f1e 0x17aa30ec4c50c71 0x5140bc4661898a 0x13ac159834e828b) (w 0x12921a7c25104a6 0x99c19784bb084a 0x133c277800706a2 0xae4058830884cf))) (q (q (w 0xbbc2ae855303c2 0xe4c1d984ef06de 0xcbc0598308865f 0xbbc1b7855d04ce) (w 0xf8c1d383b309de 0x1b0c36d86c707d2 0x512133c393099e 0x620a2c4fd022a)) (q (w 0x3142b785771172 0x8840c882650182 0x21c4044800903da 0x1ba412381470286) (w 0x641f684d28033 0xeac1cf887107a2 0x100c3ed84cd0726 0x6cc02682468033)))))) (q (q (q (q (q (w 0x1cda00cc019024e 0x8842d5838b08b6 0x1a9c04480090d7a 0xf4426287ab0fce) (w 0x91c43881270286 0x194426683ab073e 0x6420186e907fe 0xb6c28a82ce8013)) (q (w 0x26c04a8141009b 0xe4c0488019019e 0xffc1fd86510006 0x35425d40198806) (w 0x6ce00c877a819f 0x2414a84e5074d 0x260d980190726 0x34630e84c501a1))) (q (q (w 0xedc0b1832d0e99 0xc0c28a80b3046a 0x157419f83a7060a 0xcc35e86db07d6) (w 0x13143d585750112 0xfec32883930756 0x6420186e907fe 0x2405280a10366)) (q (w 0x294068866108ee 0x180c0d980090142 0x190a004c4030006 0x35a00cc8710f66) (w 0x62068c061018a 0x6647a83930fb6 0x13604d80950099 0x104a0d9c4c90f21)))) (q (q (q (w 0xe4c0d940198032 0x2400c41b38122 0x5a40c540098c06 0x12c17180d702ca) (w 0x35200cc2c1018e 0x145411a84bb0f66 0x3041db857d0036 0x5040688651015a)) (q (w 0x3561c980190c12 0x142c182809b074d 0x35c031857d010a 0x64304814101aa) (w 0x1f6c06886510726 0x133c253816b0ac2 0x182c1ff83fb0ca2 0x1c4430184030b62))) (q (q (w 0x85415e40198012 0x156206ac8a705da 0xa5c14881418b86 0x620c5c4fd01aa) (w 0x16c40c5862311ea 0x173c30a87110c16 0x2630184030012 0x82c00cc0ad04b5)) (q (w 0xfb43cf87bf0536 0x46c37486170d86 0x8d615f82ba8417 0xb8a105c0090415) (w 0x21120c8c2470322 0x642132c55d0f82 0xa6c05680d70fb6 0x2410586c30d8e))))) (q (q (q (q (w 0xf6c2c942bb8c06 0x50c262861d115a 0x6420a3c247028e 0x2b43f280d7057a) (w 0x1b1c1238143024e 0x50e0a38249098a 0x51e15f87c90e1d 0x1af42d584e50f81)) (q (w 0x35c044810b00a6 0x17ac36380ad0fca 0xa543c7869d028e 0x2410582bb0286) (w 0x2cc14c41438c06 0x19441f283090632 0x1b6c1d383b30626 0x99c26283930d8e))) (q (q (w 0x2430181430122 0xecc18a84a88287 0xe4c36380b1016e 0x190408785b50ca2) (w 0xe720a3c1430012 0x163419d859d0716 0x14c032831903c2 0xecc46986ef0aba)) (q (w 0x5ac1f183a101ae 0x99c36384a9015a 0x19441c984cf0d86 0x50c0a386030012) (w 0x50c0d981430826 0x141c0ca84388287 0x1bbc14d848105c6 0x2e430441478d86)))) (q (q (q (w 0x13f42d881790323 0x173c0a386230316 0xf8c1d08264828f 0x1bbc36e816b03c2) (w 0x194426786c304ce 0xe4c1d9831911a6 0x13dc0c841798012 0x62c27e85b10323)) (q (w 0x51c13681790c46 0x19418986570b32 0x2b406b83b300a6 0x182c2e783930d8e) (w 0x180c004871108ee 0x50c30a41478286 0x173c056819082f3 0x62c27e85b10f7e))) (q (q (w 0x244133862302f2 0x173c3058711028e 0x2630180090286 0x159c297801b0a29) (w 0x31406380c10bde 0x117200dc5390be6 0x19c18180770f52 0x974264816f0bfa)) (q (w 0x4ac267816b07f6 0xa402985ff048e 0xedc18d801b01ae 0x17cc25383930f7a) (w 0x17ec20185af021e 0x77c090401b8006 0x17bc15386d304aa 0xedc3de831b0036))))))) (q (q (q (q (q (w 0x17cc25385390726 0x13242fe401b8006 0x35c02983370606 0x43c00d80ad0762) (w 0xc2fd84030b5e 0x1314303401b8fb6 0x6e001801b0053 0x24436d83ed0051)) (q (w 0xe8a00dc0030036 0x1504284830b062a 0x77c01f81210a66 0xedc36982550856) (w 0x7419b403f8726 0x236a00ec305074e 0x1341d34067860a 0x6c00440c180ce))) (q (q (w 0xa41ba86c28037 0xe1426f40298bde 0x163c185839d074e 0x14cc29c85410a12) (w 0xdbc21581df0242 0x2cc27a80c909aa 0xf400182a70df2 0x31636383930766)) (q (w 0x6c36380ad0052 0x6e00480030be6 0xffc1fd8003007d 0xa615384750ca2) (w 0x11c401fc48709e1 0x6843a483030dbe 0x15742c183a1118a 0x1ebc064c4cf02d6)))) (q (q (q (w 0x19441ff83fb0726 0xcda0a1c77b0012 0x51e18d83b7006a 0xffc1c983a105b6) (w 0x13143f3416f8ca2 0xe8c0a181798992 0x12a0b7c39302de 0x5e41d3404b858a)) (q (w 0xe4c0a1816f02f3 0x5be26485bc8287 0x1dec1c9809102f1 0xe4c06041798122) (w 0x2ec00482a708ea 0x26c28e40298052 0x21c1d9803d05e2 0x3060a183930d8e))) (q (q (w 0x1320c8c3550675 0xbc4060877309aa 0x234c36383b3007a 0x30600481430726) (w 0xe4c26783e3019d 0x13242b740cf85e2 0x43c06b80d100c6 0x2b428e808502de)) (q (w 0x344058831481a3 0xc0c01e82f1036e 0x30436d83a7060a 0x50c36383930766) (w 0xbc406281790036 0x241c981430766 0x18340a3804c8037 0xe9c00d83ff07f6))))) (q (q (q (w 0x1304311404d8726 0xfec30680090192 0x13400d84ab07fe 0xe2c186840a8183) (w 0x214184833906fe 0x166402980630afa 0x183408580d7115a 0x3260638615021e)) (q (w 0x3462cb83111199 0x13e445888150c32 0xce41bf840b061a 0x17b43068067006a) (w 0xc1400d86150006 0xe4c1db830305fa 0x12c22f81868217 0x20c0f68217093e))) (q (q (w 0x1d34102837f0b32 0xbc214861f02c6 0x22c2be8063005a 0x10d41db810b010a) (w 0xfb431180c90156 0x157406086db07c2 0x79c25582fd0606 0xe4c1cf80c7021e)) (q (w 0xc2f6860d0012 0xfec1fc86090b9e 0x100c2d8861507fe 0xb602682fb0036) (w 0xf400d860d0629 0xe9c04383a30766 0xbe01686c70726 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,5839167529),(3,6308732987),(4,4464589495232673349684),(6,77380144857966263972266129),(9,262470492037476332790507159556),(11,122105418783588137889505312),(12,12752183319),(13,6678266348517724954676),(14,46734747680773),(20,164714279787730134302842218592769598218292),(21,103366240018453),(22,36573917180975958020505652),(23,36573917144946060349063220),(24,4362469407),(28,391858250309730311),(31,67077793103919),(33,292763115588943889),(34,391858251249393671),(35,51131653275669),(36,62129320009815),(39,100616455315519),(40,59847953106111429574983815),(42,43985162870791),(51,262470492295739758674184388614),(54,9445602259984048185489),(56,67103426701361151028117639),(57,88859848212345678522023959),(58,67627347927078),(63,262463237818372264576912883718),(64,8892344050210917433480),(68,596755108134165072296501575839),(70,3210102791484777594899),(71,463918594737496105),(85,116560313360519),(94,262474119626695511910847709250),(95,84023517582450822507380754),(98,32040002599533431780548663),(103,2535563673971364280235026295611442),(104,8855477612800871088297),(106,77378373745318368619266207),(108,824241202765029470),(109,869299194304921649),(111,119989097627488584571437060),(114,1085493417432424617),(117,51131653275696),(125,56630687752199),(127,56631426015279),(136,58337681405932862709162129),(142,9335065917328345809041),(143,1182075622925584638699248678375628351238979588),(144,10847144907794660253702),(145,1744450652739608897727085804568580),(146,35737684967444),(148,5192871331931180512407868379775136),(158,10773132750418941878293),(159,10773348923201055662084),(160,633893309312749000191349375135),(162,76472859994753809337565343),(164,77378373754334914192621728),(165,463906499438485545),(166,20771479616327491572077834781940203566),(167,1026919682631049348),(173,463904850171019311),(175,10846928735012546469894),(176,1992383480595245744132),(177,122105677245192745599516722),(181,563017029469773901),(184,55531042136100),(185,119989023840511190087385094),(197,76472859994746112286392479),(198,77380587377132908953485472),(199,35738289045525),(200,51132458631176),(201,508942496182009897),(203,72846082535909922618753184),(205,127554691555464),(212,14610330271413866733609),(213,1806001728584532012),(216,8389255239),(218,68725315878991),(220,102266259734690),(230,42540427909024748703890405990354649232),(241,9445602261084432236694),(243,8191178623676855869590),(245,76472970526560426597548086),(248,13429788191944442880044),(249,122116118079801222796402705),(251,101552757571491347288137769),(263,486444290798026772),(269,869298093987987519),(276,508966136890007593),(277,963883583311110295),(282,869299743725289634),(283,423386199232012307),(285,119688268305299409180672066),(293,68723436593188),(303,104465886789671),(332,623981627863460582041726787638),(335,122105418783589787358388268),(338,35738154885151),(340,391858252256043027),(350,869299742987010207),(353,60480052568134),(354,860288145685758111),(355,88859848225856477404135430),(356,563017030409134125),(360,1010189298707611369461237751830),(366,1319612968828518444),(367,100616454529047),(368,55531042127892),(378,563003834994483255),(379,116561924366468),(380,35738154827793),(388,262470492369558261266127536146),(391,11953940565911115702276),(392,131957435981998),(394,262471399063922972237806845958),(400,247613398103503846055725809668),(401,68726255476821),(402,6912958551),(403,126458200178887),(404,106115154305174),(405,126457663250566),(415,15053020595190753755202),(417,923326993851793540),(418,1643872141999194156),(419,932334193106534532),(421,88859811120683203371794438),(422,986377388634980484),(423,5963263656866654314376557530103814),(429,67077591801911),(433,633901471333153050184327233708),(440,4058707082415199346758),(442,12282150975),(443,7584014415),(444,77380144848956866029813934),(445,277330608654923736974124138512),(448,454893802491289620),(462,13503521126143398363182),(477,454917444138770437),(478,563017031214342189),(491,43985162919943),(492,7382507579),(512,14905446628856040955950),(519,99515802632276),(523,8265033158364754657380),(527,3984951630218375176245),(531,4095641109555126394930),(534,60480052543575),(535,141304224686144),(538,69217755492009345446109236),(543,62128782958640),(544,17613609726801645310645872814238875652),(546,68726725271643),(549,68726724976693),(550,74962256325247207124304038),(551,12953510047),(552,6308716575),(561,62129185644621),(562,869294794445602846),(568,13429734148748914294828),(569,25691666153878105062809606),(570,47832917008403),(571,123153423196245),(575,55531042029576),(582,1085473625552068770),(584,33551491928950896100589612),(585,9445818460806795092077),(587,463926292795285545),(597,1026919676791791668),(616,14610330274165867102252),(621,454899300049502253),(628,869298644079460514),(635,633901771793472790146952986774),(639,68726725025851),(642,17613609726801645568886776846857846788),(644,1769950938648330244),(645,1787965337157812228),(646,414377898519330836),(647,1751958533056086060),(648,1823994134176776196),(649,7181320242),(650,1842008532686258180),(651,52232909922324),(653,3186967),(654,19949268407121976427069444),(655,77380144655277888233537695),(656,1080945831702069300),(657,3350807),(660,3219749),(661,3252517),(662,10847144917140509089798),(663,88859811269309687924940806),(664,3350821),(666,3252519),(668,3350823),(669,1769972931565568044),(670,14352044320389790793794),(671,1783483730447679532),(672,14499618272979467206722),(673,1819512527466643500),(674,1842030525603495980),(678,3350833),(679,14794766178158820032578),(682,224307217989731),(683,3252549),(684,77379554359460933129224351),(685,2150158270771006118243477641109550),(686,14942340130748496445506),(687,14942268070955837972498),(688,14610298737421724516418),(689,218259904036963),(690,15053034108739421585474),(694,3318097),(696,954843394345042004),(697,12950091770787864870978),(698,1134987379439861884),(700,963850593599782998),(701,123155101302916),(702,810728206269186100),(704,1139516821281816738),(707,262474118076966323544475885574),(709,9335137974922383736992),(712,454900949786730537),(713,106115154411670),(714,26391030824977),(715,1040457421293019305),(719,47832447229983),(723,62128715710511),(737,869296994543542434),(742,563012082606809141),(745,68726255427661),(748,307042076661112988414421516332),(750,99514191749205),(754,68727060881502),(762,4362510367),(775,127006345191593),(787,1491011),(793,123314344733815953424924734),(797,55531042119757),(804,490917101146767368),(808,67),(809,46734747664437),(813,14647138180723541983236),(815,68723839262751),(817,62129655119889),(818,454896551270432809),(819,508967236401635369),(820,1116972980930379896),(821,105007723020320),(822,563017031214809165),(836,6375989316),(849,6308716599),(853,9445602263833748177055),(857,16980377700),(864,56631157776466),(865,8389378110),(866,68725785419807),(867,51682885672982),(868,68725181653069),(869,6308913214),(870,463909248217432086),(871,56631157776406),(874,51682885394454),(875,34088551882774),(878,8389361724),(879,1819512527936544812),(880,47834460512287),(882,51682885673030),(883,1886474563802689492889026859032582),(884,12953329694),(885,14295564328),(887,8389509214),(888,60479448473622),(889,119861063303372),(890,35738154885168),(891,8389509182),(892,67076518060087),(895,30240126828564),(896,9445818439364976648352),(897,1116974629257904180),(899,262470492037476332793191841836),(900,59848580340445931772117127),(901,262468981064678267941168398340),(905,116559037759552),(906,117658549403712),(909,382843355748802580),(910,62129319575569),(911,51682885484566),(912,14429905059),(913,35738154885152),(914,32989040254996),(915,8389492796),(917,35737819324454),(918,13540387581146570522690),(919,2271904730338006202848682145497134),(922,35737349390367),(923,6936790978778857381956),(924,508942496047636512),(925,32989040255012),(926,55531511914578),(927,34088551882790),(930,486444291267928132),(932,8389492828),(933,50583239802933),(934,2515298598550835422096582739853378),(935,1026926273861558336),(936,563017031214440493),(937,4612235519708495314993),(939,563017029805252677),(940,7121289985949594239086),(941,563009333223923732),(942,563009333827764284),(944,815220258809544789),(945,55531042111558),(946,47833453846550),(947,50583374045237),(948,46733606690866),(949,68725181423666),(953,67076048298015),(954,12752183455),(956,7584178224),(957,68725315903508),(958,68725315903541),(960,495452589698629654),(961,122060220317767),(963,62870636662092569238446216),(964,67077793439838),(965,68726255394893),(968,8412580035474758303764),(971,490942942623146004),(972,8389304380),(974,495452588557656105),(975,68725315657759),(977,62129655570480),(979,563017031214735420),(980,563012082606833700),(982,9445602264932722991264),(986,127006345191599),(987,45633893752854),(988,1080990368634101844),(989,68725315715103),(990,56630687973398),(992,62126970511368),(995,127005875159175),(997,9445818439364506919072),(998,954849988797194324),(1000,100615380787239),(1001,8389304385),(1002,56631627399206),(1003,56631627538470),(1004,68725315739679),(1005,12684599381),(1006,8855391997672062066729),(1009,68725181661237),(1011,1135032458745126981),(1012,463924642386993193),(1013,3691388975),(1014,247725470047715335),(1016,138553766846531),(1017,16912310332),(1020,68725651284027),(1022,68727060865116),(1023,8187682863),(1024,76473450434700800018350225),(1027,307042983687532610109160570929),(1029,2287643990610569142309),(1032,247725470584791078),(1034,56631425687559),(1035,59380540940324),(1036,454917440850272261),(1037,59380540940356),(1039,876638),(1042,12147720276),(1043,68723839295520),(1048,14610325770565971460142),(1051,7382483003),(1052,2271899778577775274351287710793772),(1053,15053047628335000698926),(1055,14905446628855839596585),(1056,981902380337037398),(1059,4501446951832817950743),(1060,77379074744117759553290256),(1061,1035914783298019358),(1063,463906499438460975),(1064,463901001544548359),(1065,56631426162767),(1067,563017030878896181),(1068,252559716987521837668862312452),(1070,563012083211083824),(1074,4503205020737253030085446568378502),(1075,9445818464107209556049),(1077,55531914567716),(1079,47834460618805),(1080,1031427680908943508),(1081,35737819324438),(1083,6308945987),(1084,35737685082132),(1086,68723168157716),(1087,62129789337617),(1088,8389304373),(1089,1117020816129425449),(1091,454892702778163205),(1092,127005875314838),(1093,423386197419933718),(1094,981901280825409620),(1095,55531511930965),(1097,33539064520742),(1098,262470492037476332793527459884),(1100,15089819494550180372486),(1102,170161456337575601869779096912309474443270),(1103,47833118138390),(1104,463904850171043881),(1105,68723839320096),(1106,56630687555606),(1108,59928753053766),(1109,1153045212618539184),(1111,60480052568151),(1113,47832447107091),(1114,563017029335531597),(1117,14429905062),(1118,5838921759),(1119,110016824881920224040419396),(1121,62128715882575),(1123,7382720599),(1124,262472003526792244406432153644),(1125,423386199231815687),(1127,262460819745340580137078677510),(1128,67077793480783),(1129,5839142991),(1131,454896551270432813),(1132,13503521126143398363185),(1134,68727060881470),(1145,119861197521100),(1146,81922005590101)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2691904,get4 s2691904 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2691904 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe4c1d984350955 0x6c00185ed0c12 0xa2016c02d005e 0xb406283fb07fe) (w 0x26004801b0c1a 0x7ac353401b90de 0x1abc2f081448053 0x62c312402d8c8a)) (q (w 0xc64444802c805f 0x136087818a8097 0x20e27888d905a5 0x13b419c849f0719) (w 0x3bc16980350212 0x71c0de81c5076e 0x4fc033830901ba 0x1da41228231045e))) (q (q (w 0x24001839304fa 0x15042b583a10806 0xcfc298854f0a4a 0xbbc1ff83fb06b2) (w 0x193a042c303060a 0x2192060c50109f2 0x35c0cd80ab058a 0xe3c1c8833900a6)) (q (w 0x394060840b06fe 0x43c06381e70892 0x179c0a2864a8157 0x12c01480ab0d7a) (w 0xb2014c0c7021e 0x12e18983190b2e 0xec0af81dd09e1 0x120c2168433095e)))) (q (q (q (w 0x12c1db80d1005a 0x177c0a2402d892a 0xa2055c74f0fce 0x214055802d07f2) (w 0xe4c1cf830307da 0xbec00482390006 0xd642a0853307c2 0x6c17783ff07f6)) (q (w 0xfe408780c703ce 0xc4c2cb85be8053 0x13dc05683b70f7a 0x16f42da86e909fa) (w 0x16b41c98303010a 0xb620183ed0b92 0xb2055c7ff05a5 0x22014c01b0052))) (q (q (w 0x22014c0290ece 0xa423b402d8efa 0xc2411880ce8053 0x6a060c30305de) (w 0x174401740c5810a 0x3143b3402f821e 0x18b40168639005e 0x100c00480290b66)) (q (w 0x316243849e8053 0xb0427e858105cd 0x43c2e585f103ce 0x1d2a064c5ef018e) (w 0xb430380c9010a 0x6c01485fb0b5e 0xc1c983f90806 0x142c11d40298012))))) (q (q (q (q (w 0xe9c1d18097013e 0x32644485e0810b 0x642067c11b09ed 0x1b9a068c63300be) (w 0xf417785f504fa 0x16d206ec3930766 0x12e1c987910096 0x2c402584fd019d)) (q (w 0xc6414c80c9062a 0xc4c05683a105de 0x1b1c1d980dd007a 0xb401480090726) (w 0x374363404b8036 0x105a064c0090052 0x12c00d83030632 0xa41c983b30626))) (q (q (w 0x2c405b83148097 0x32401785b30766 0xbbc01483930d8e 0xb402586390036) (w 0x243b3804b0c5a 0x7cc28c80d08037 0x142c2888509055a 0x25c04f889908e6)) (q (w 0x17cc00480c9074e 0x1b1c1c983b3007a 0xb601480030036 0x5ac04283e30181) (w 0xbe1c988d3099e 0x78c025c5810399 0x181c08e84fd0b16 0xb42f8811b005e)))) (q (q (q (w 0x17bc2e585f30012 0xe4c1d9803d015a 0xa4001801b0d8e 0xe4c004874b07c2) (w 0x6e001801b0bf6 0x12ec2aa841f11ad 0x13ac157853b0aca 0x944299853903ba)) (q (w 0xec418c834f04a6 0x924313822d0726 0xd5419a402987fe 0x1454033833f005b) (w 0xa41db801d0166 0x189c1c980450006 0xfec004801b0492 0x8b43b4401d87fe))) (q (q (w 0x14fc15986328053 0x9c0e185150a16 0xd643738243000e 0x1b1c05986530742) (w 0x114116801d0dca 0x167c12486270726 0xe4c3a5801b0012 0xa6c30740098012)) (q (w 0x116421684f10d52 0x180400dc45708aa 0x1de200ec0030012 0x1fcc358826d01b6) (w 0x191c08a84c50112 0x170414d82a70d2a 0x11642f188bd09e2 0xc004860108aa)))))) (q (q (q (q (q (w 0xbc00e8630805f 0x18c200ec0090c36 0x116425d822d0036 0x180400e84570726) (w 0x17a2001c0090006 0x10da004c5cf097e 0xf3c310401b8622 0x1cf4352401d8c2a)) (q (w 0x131435f83ed0992 0xc00e84bf0726 0x18dc37085c6803b 0xcd2022c003005f) (w 0xf3c34e408586ae 0x3063ff80c48113 0xbb2062c4670299 0x32608a8559039e))) (q (q (w 0xfda067c1df09e1 0x1df400e40d187be 0x2ae15580aa81b7 0x37600180db0d7d) (w 0x11c2072c4810871 0x22406e40ef868a 0x7206dc0db0113 0xc0c1c983a7013a)) (q (w 0x39618980e481bb 0x42e1fd84d50f11 0x36c0a1c4c10d49 0x4fa0a2c0dd0006) (w 0x100c2e3414785ba 0x57e14e829e829b 0xa5c14882bd0291 0x50a06ac10d01aa)))) (q (q (q (w 0x36a06ec0db01ba 0x51206dc145097a 0x4c42824143897a 0x5261e785da828b) (w 0x19a0b5c54505a1 0x274170406785de 0x5e608686aa82df 0x1e1a00dc01b0875)) (q (w 0x54407241878426 0x13bc150849081cb 0xd5c2ec418b89e6 0x58601e81608323) (w 0x8fa0c8c1910ccd 0x15c0c14195825a 0x686179870a8337 0x2320d9c6510a39))) (q (q (w 0x49c064408d8736 0x3e00780708193 0x14ba038c4530189 0xabc41b4005800a) (w 0x3e1a4800e818b 0x6de1c2805b0025 0xcda0dec2f70841 0x14fa0dbc335036e)) (q (w 0x4c41a541c58376 0x102403780fc839b 0xfc41fa888c81fb 0x77e1188240839f) (w 0x78e13882810a85 0xfec1cc84d507b9 0x9d4143854283cf 0x7ce117824083d7))))) (q (q (q (q (w 0x1bc418984810879 0x39437842058772 0x44e089880081cb 0x20c2105c1ff0309) (w 0xee4378865b06de 0x85e1a983368427 0x1bc41da81e10d95 0xe2c02a42138426)) (q (w 0xfec1cc83b480ab 0x84c0b083b28477 0x58632883fb0732 0x8fc3f581770241) (w 0x1424299827d031e 0x1cac153822d0ca2 0x128423584d08243 0x15840d483850946))) (q (q (w 0x142c05b865a82ef 0x84e1cd82368353 0x8de15981530e7d 0x1b7c03f80930a21) (w 0x5fc0c1812d00ae 0x15ea03fc2ab04fa 0x1512051c0a3014e 0x11d410982d103ba)) (q (w 0x5141cd80b31166 0x1c940e1822d0702 0x2ec3f640a78dfe 0x29e11680a704ab) (w 0x55c1d6851102c5 0x20dc003825108ea 0x4c405382af1126 0x29e11686ff0702)))) (q (q (q (w 0x94427983ad02c5 0x144415784d7106e 0x55e1168255028a 0x58446980390025) (w 0x12e4118802505fe 0x4cc3328591048a 0x151441d40138ca2 0x58e11a825a82c3)) (q (w 0x1c9411f80230241 0x11d405d827d045a 0x1442090c2a710e6 0x16da132c0930132) (w 0x99e05680c7113e 0x97c0bf813100fd 0x184413386770ca2 0x130c33d829b0402))) (q (q (w 0x17dc10082d30286 0x99c33d827d1112 0x1fe0a184c30c22 0x199425987730025) (w 0x97e26086728027 0x22242fb827d0026 0x924133807f092a 0x130c30886770846)) (q (w 0x48431440138286 0x130c30884230026 0x16c03e40138286 0x40c28880690712) (w 0x2c426a85430e0e 0x1c24284871196 0x13d4365871f09e6 0xa6c11a84030376))))))) (q (q (q (q (q (q (w 0xb9c2d087dd0b6e 0x63408e81790bee 0x13f42ea86770ca2 0x1e13681430cf6) (w 0x954034c26503d5 0x3542fb80a7046e 0x18a4116859f0b6e 0x175433b8651000e)) (q (w 0x50c33d84fd0c22 0x16dc2cf8628800f 0x50c2ea804d031a 0x4cc12f407d89fa) (w 0x4742d087dd0b2a 0x5aa03fc6710baa 0x2cc23a8213055e 0x8c09681570736))) (q (q (w 0x8dc3928665047e 0x1c03f8629045a 0x17dc33b86510cf6 0x50c308867100fa) (w 0x1fe33b8068800f 0x97a053c38104bd 0x954053807f0cca 0x162c314822d046e)) (q (w 0x18f403e85f7000e 0x19c42ea86510026 0x1e0a184c30c22 0x1c4c08785f50b6d) (w 0x130c3388611000e 0x26444340078286 0x6b40d782ca8027 0x4d4183841c80fb)))) (q (q (q (w 0x29e08d858a80ff 0x150a06ac2110b01 0xe42884103855e 0x21c045808c8073) (w 0x5a043c1a90cb6 0x7bc16b401783c6 0x82a00bc0170546 0x12c4360408d80ba)) (q (w 0xb6209ac7890243 0xe720abc28103ea 0xee20b5c4ef03c2 0x1b0418c84b500e6) (w 0x2ce05980de80e7 0xce419a8021061d 0x14241cd82a881bf 0xce4010805f0a32))) (q (q (w 0x194418c80fb066a 0x1dcc20181208043 0x4863db87bc80bf 0x14fc28880b310a1) (w 0x10ca0bcc29d02be 0x151a0d4c781049a 0x21aa0ddc2090a1e 0xf1434a41e38266)) (q (w 0x54c22041ef8d0e 0x9ac10f81b88417 0x3f403780f90102 0x1be08c838f030e) (w 0x147c2ac828f0919 0x7943d640818f96 0x3f6261863c81f3 0x139a021c1090085))))) (q (q (q (q (w 0x19f208cc47d052e 0x50c2ea41878796 0x120422641e58bae 0x3e412c42118626) (w 0x63408e804b057e 0x12e08d84fd014e 0x12c07cc72103c9 0x1304341404b8796)) (q (w 0x1743e081e58606 0x50c2fc868b0b46 0x3e40c6811d014e 0x46c27e804b07e6) (w 0x1c38e8674843f 0x19ec2fb87dd0b42 0x87c337425f8286 0x63408e84c504be))) (q (q (w 0xfcc07c80a709fa 0x12e1e2811b0096 0x9b4053c09d0e49 0x47614b82bc81f3) (w 0xed20c6c2890329 0x14fc1ea8563108e 0x1a8c24281e100e2 0x133c37786c30f12)) (q (w 0xeb4128419588d2 0x158c2a1823305ea 0x15842ae803f11ba 0x6541ff83d3112a) (w 0x656234835d099e 0x87e31581430c51 0x3f412fc0030c7d 0x99e1e7867084cb)))) (q (q (q (w 0xbaa0b6c16d04b9 0x9fc169426b843a 0x50c2618670850f 0xa661e685708523) (w 0x176a0a4c1490bd1 0x5400185710796 0xb2005c0110016 0x2c2eb401186b2)) (q (w 0x561e285da8017 0x2a016c573080d 0xcd2005c149002a 0xb200ac853062e) (w 0xdb438341498912 0x5ce04b8172853f 0xaa60ae831d0865 0x120c46e82df0f01))) (q (q (w 0xaf634487068577 0x133c15387530de9 0xd1c1a688f2858b 0xa62165c00b0686) (w 0xb2c4208239003a 0x2c1a68343068e 0x743be857c803b 0xb2c42081430aea)) (q (w 0x2c1a68343068e 0x120c216401d8532 0xa3406087068533 0x1e9c1f783e704f2) (w 0xc37985708183 0xd0c1a382cb1082 0x74334800b069a 0x1024087800e803b)))))) (q (q (q (q (q (w 0x10fc24286ee801f 0x1c414684e084f3 0x2344060428d8a8a 0x30623084cf0e92) (w 0xb2e05080a50af1 0xb3e1e583030cdd 0xde20b8c1710745 0x6b60d681cb03a2)) (q (w 0xb620e5c201050d 0x82a0e8c1c90382 0xd4c187428784ee 0xb6e14282f885a3) (w 0xb8216ec2850e45 0xf2c30842df917e 0xbbe1e786210006 0xaee21981510575))) (q (q (w 0xbbe17783c50c25 0x94a0fcc1f90945 0xbc625c83970416 0x13ca06fc55701bd) (w 0x1404006416b82d6 0x1184107400d844e 0x30c2b8420f8606 0xe6c0db42278196)) (q (w 0x12cc0c641b78732 0xc34742f78ea2 0xa1431e42f98cfe 0x16dc00185c685fb) (w 0x32e06587c6860b 0x19bc309876b0d1d 0x19f40a1868c8613 0xdcc1e9872e8617)))) (q (q (q (w 0x13cc27881db0932 0xd7426c87f305a6 0x9fc36e84cf10ae 0xc3e45e85b6861b) (w 0x1384041835d0e59 0x138c1e984cf0dba 0x1bdc3618373099e 0x94429682528107)) (q (w 0xc4e14280828623 0x14443a483010109 0x122c24885430022 0xb4c0e084e0810b) (w 0x109c17a43018506 0xfec04283ad0466 0x115436184750242 0x3ec18c82490c4e))) (q (q (w 0x1b041cc80848243 0x48415784ed0426 0x189c22a831901f6 0xc1c19a40858492) (w 0x15741bb836b08e2 0xd5c454412188aa 0x142a008c0110e92 0x1c1c090836b07ae)) (q (w 0xee41d983990736 0x14fc46485850dde 0x1bba090c5430a8a 0x73a109c6c303c2) (w 0x34c19441cf87e6 0xb3e1e282ce85eb 0x2020b0c45502c1 0xc0c0b840818a02))))) (q (q (q (q (w 0x21e43b808682e3 0xbc2037c40900dd 0x1bd431f42f185e6 0x2f425d43078c56) (w 0x71c39d40bd8a26 0xa3218ac2890e4e 0x19ca146c33f099e 0x18f218bc6830286)) (q (w 0xca6326825f84be 0x19d20bfc81102fd 0x1b72196c1430986 0x1bba197c0e701d2) (w 0xb6219ac36b06d2 0x784219434384fe 0xb4419b434583ba 0xf1417c42d18672))) (q (q (w 0x213c0bc42f98796 0xbe617c869c82f3 0xbe617c83cd0d7d 0x1a437f43478cfe) (w 0xf1434e434b8e76 0x19fc1a6c0890d1e 0xe5c03342f985f2 0x19e1d483a5072a)) (q (w 0xea4170835d0341 0xfb403341a18606 0x225429180be80cf 0x12e41ca8397067e) (w 0x85e10b8338869f 0xbfe17f878b0675 0x1fa21a8c76504a1 0x8cc1344353896e)))) (q (q (q (w 0x7e2134c4d7055e 0x1e0c3b141f988d2 0xbbe177861486ab 0xd5e1cf84cd07a1) (w 0x19bc343848500cd 0x10fc03343698066 0x244343836909de 0x28405285790066)) (q (w 0x2a433781ed099e 0x1b14202806686d7 0x2040cb85b90c56 0x19bc04886870bae) (w 0x2942bc80330152 0x1a2a033c11b0142 0x1d621b5c06706d6 0x46c271836904da))) (q (q (w 0xdac267866f07da 0x28405285790122 0x131417c43698152 0x19c17c436986d2) (w 0x19e1b4868b098a 0x1c041b4c2cd0e29 0x88c094836286d7 0x132c33741298526)) (q (w 0x4a422486830bba 0x13a41b482eb03d2 0x131417c85d706d6 0x140434041298446) (w 0x54c0bf41298252 0x5fe27482ee82a7 0xbba0f4c3cb0cdd 0xa5417743638992)))))))) (q (q (q (q (q (q (q (w 0xd661ac8756852b 0xda626180030ce5 0xdcc383803f1071 0x22521b5c6c309e2) (w 0x2221b6c6cb1186 0xde61c981430fc6 0xdfe34780890cfd 0x1c9a0adc2b302b5)) (q (w 0x220433743818516 0x1a1400186748713 0xd641ca8838871f 0x72409983a50752) (w 0x133c3ad84e30a1a 0x1c9c0e382448727 0xcb434243a18512 0xeb61488680865b))) (q (q (w 0x19c21b4c3690d05 0x12cc42b43b19102 0xf5e0a1868087ab 0x1ed21eac3d50481) (w 0x12d41d342bf857e 0xf1c34041e383c6 0x1a041bc8670874f 0xbba1edc3cd078e)) (q (w 0xf3c1ed83dd897e 0x78e18181e287b7 0x57c05d80230a21 0x22cc11f824109b6) (w 0x924313873f04a6 0xf3413340bb845a 0x36e1e7868101b6 0xf3c1e383d70ce1)))) (q (q (q (w 0x130c2db4267879a 0xc0c3ae43cd8286 0x1e6433843d788c2 0xf8e1f687fc87bf) (w 0x9243138289050d 0x18fa04bc097013e 0x50c31f409f850a 0x9b401542878c7a)) (q (w 0xc0c1eb820f0f52 0x1b7407482408057 0x83e142822d05ba 0xb760a1877b0111) (w 0x35617580d505cd 0xa32175c4610701 0x31433683ff0566 0x133c46386ef0dee))) (q (q (w 0xfa61e285f887af 0xfc624387ff0941 0xfce35b84c30ced 0xd2a1fac4c5000d) (w 0x13ec08c4237846e 0xd641c2833a8233 0x2f404583b6870b 0xccc2858345036e)) (q (w 0x5dc336885d0662 0x121c3ff803f07e2 0x15c1bb84cf034e 0x1a5205ec65100b6) (w 0xa320d3c6770796 0x1c43a481a707de 0x2f63288377017a 0x12ec11484610ac5))))) (q (q (q (q (w 0x2cc2a8808b0572 0x14fc0d58511010e 0xed419881f90a86 0xecc36181350426) (w 0x2f419e839907f6 0x194402d8057099e 0x2f614782ee8117 0xbba0d5c29305dd)) (q (w 0x91c17740a98152 0x28605082ee836f 0xbba052c0a505dd 0x132c17741f9898a) (w 0x53e11c814e8453 0xbba123c73705dd 0x2124177428d904a 0x1b603682ee851f))) (q (q (w 0xbba149c87105dd 0x1d8417742b9881e 0x65e0cb82ee8663 0xbba003c239000d) (w 0x8e418440818102 0xc262ee82ee8473 0xbba033c06705dd 0x4a417742cb8596)) (q (w 0xae01582ee8253 0x612017c02f0d19 0x7941d442ef8406 0x19bc1f081f9013a) (w 0x106425a816e83cb 0x7e433783690606 0x79427e84e708be 0x19bc0fc80f90982)))) (q (q (q (w 0xa4a07cc04b043e 0x19c01586830fb6 0x3e41bf81290d16 0x145c1b540678cde) (w 0x19c11682388253 0xdfa033c62b01f2 0x5be33780f91102 0x1b0c016c3730059)) (q (w 0xdfa0f2c4cf09e2 0x8e633780f907da 0x195434383311071 0x13c41b984e30392) (w 0xff411c8749099e 0x19bc07c837f0d86 0x1ec0bd80788527 0x94412780f701e6))) (q (q (w 0x1b2445a835f0972 0x19c2fc862b0526 0x120400685a30d86 0x117c34584cf09e2) (w 0xdfc33782390e92 0x147c2dc400d81f2 0x9b408d85d7001a 0x1a2c280823909c6)) (q (w 0x3607c837f099e 0x3439f80970725 0x1a1c27886c306e6 0x19c2fc862b0caa) (w 0xdfc267823909c6 0xb9a006c66f01f2 0x1a2c280800d0536 0x8e4271826d0236)))))) (q (q (q (q (q (w 0x3607c837f099e 0x1ff403cc3630d05 0x3e41bf8239001a 0x5cc01a825280f7) (w 0x51201ac22d012e 0xe9437f839700ae 0xd626784e3006a 0xd3c19a81b10671)) (q (w 0x602079c23d074a 0xd407986ff012e 0xacc157853f00f6 0x18ac32a8687056a) (w 0x17e426784e30392 0x1d24006846700ce 0x3e41bf866f0472 0x9dc04b8128806b))) (q (q (w 0x1b0c0e484cf0e7e 0x1ff4233803500f2 0x8e42718749001a 0xdfc32a8687099e) (w 0x17e4337862b01f2 0x844210400d80ce 0x117c250833902a2 0xe2c0c182fb0256)) (q (w 0x1743e082ef0cc6 0x5d424a84cd0406 0x5bc0158078806b 0xae07c837f0cde) (w 0xac3458881032d 0x3e41bf811b001a 0xf2c006c5d70cde 0x19e15781448057)))) (q (q (q (w 0x11e425683610841 0x1ee038838080f3 0x156a015c02b0d01 0x127c22282630ffe) (w 0x1bbc37b872711a2 0x1a3204bc4cf0cda 0x1a0401580f3879e 0x16dc0a185b88057)) (q (w 0x82c0cd851081ef 0x1b0c1f381488253 0x1b72095c6dd0dee 0x4ae142812b07de) (w 0x13b444580e50771 0x526060867281cb 0x93a0b7c3cf0cf9 0x5ce0ac831906a6))) (q (q (w 0x66e33a83f50cdd 0xf320e4c8950ded 0x13614880fd009a 0x87c07ec04b01f9) (w 0xd1c1d582910986 0x1a741e0868e8407 0xf04315420b8cfe 0x19c207ec0fd0c52)) (q (w 0x3f4108c6810786 0x22207ec2030416 0xf1407c40898286 0x6bc2c940f9873e) (w 0x60c02e85a50222 0x17ec2c080d30bb6 0x176c34085bb0c5a 0xb8a07cc08901f2))))) (q (q (q (q (w 0x34c2c982150dd2 0x1a042dd862d0b02 0x21fc2cd40d38bb6 0xba411182210c6a) (w 0x13f42e884650b02 0x22407c80d30096 0x1902069c0fd069a 0xd3414380f9878a)) (q (w 0x78407e80d3073e 0xadc15981d903ba 0x34e14d81d50556 0x1a6a07ec4030269) (w 0x4b43244111878a 0x6be1ae8470825b 0x13ec06a811d0a3d 0x476079868081ab))) (q (q (w 0x6ba0eac02b0c7d 0x68c125844b0266 0x20608a8080835f 0x127a04bc071012d) (w 0x9ec0fe823f038e 0x76613781f2822b 0x169a0eec00307d1 0xdcc1ec41e18556)) (q (w 0x1d20fec83901de 0x18120ebc7ff03ae 0x1bac2fb83cf03ba 0x150c24586f683bb) (w 0xec36b42038dbe 0x7742fd420b8e7e 0xcec1b3847e83bb 0xe7c0a1800c8443)))) (q (q (q (w 0x132079c14301e6 0x175400682cd117a 0x1b02026c3c501e6 0x1e743f484b509da) (w 0xc6402681dd02e6 0xf14079800d0336 0x99c185404d8796 0x1361e5804d078a)) (q (w 0x3ce1e783cb0615 0x92431381290a85 0x66e097817082e7 0xa6026802904c9) (w 0x7a211cc20b10b1 0xa607981f90052 0x5e4126839b0f79 0x820bcc2490c4e))) (q (q (w 0x152c08482090936 0xd4416a82d30166 0x213c18c88af02f2 0xcb2010c2490c4e) (w 0x4ec010817987ea 0x8b426d873b0176 0x13641f9804d04ca 0x994014827d0286)) (q (w 0x1340fc80f306d2 0x125c0bc402182ea 0x3cc010836903ba 0xbc401e847e8053) (w 0x1cf4094851102fa 0x9c4076801702e2 0x924313828101ce 0xe3201ec09b012a))))))) (q (q (q (q (q (q (w 0x15c19d82210c76 0x15e181856d0a22 0x3a4119880b02e1 0x15c00b883f02be) (w 0x92431381f503fe 0x924183809b012a 0x9941b48687007a 0x3cc026802103ba)) (q (w 0xa740cd8172802f 0x8040c980e90546 0x26c01e80170e72 0x7740268265012a) (w 0x3cc343802106d2 0xa8c14e8172802f 0x5f4110403d81d6 0x4bc01e8201100e))) (q (q (w 0xe541dd886b0832 0xb841d484b5072e 0x1a1c3378303002e 0x136412486270052) (w 0x840ee826506d2 0x13041e5804d01e6 0xacc067873e802f 0xf6415588c88043)) (q (w 0x120c46e85e50cda 0x822014c4cf0ea2 0x1f542a6833902f6 0xffc0fe856506f6) (w 0xf618c81c10316 0x15e2b0837b01bd 0xcd424483ff06e1 0x38c134811e812b)))) (q (q (q (w 0x84392873b0132 0x8b426786dd062a 0xa9c186409b8516 0xacc18a81028177) (w 0x18a4001862a819f 0x16840a185a281bf 0xd041a483f681cf 0x134025862a81d7)) (q (w 0x1da425c82e081db 0xf2c337809d0d06 0xaa079c1f90982 0x67c0ee41038786) (w 0xd8c1848690823f 0x4a60fc82f90ce2 0xae0158103078a 0x1a6a081c0030ce1))) (q (q (w 0x8a4081412f87b6 0x4be0158103825e 0x16da0a1c30f0c51 0xc06f815f8f3e) (w 0xbc33e41738756 0xac0b9c3ab02e6 0x7e417c83dd0452 0x19ec33b814882eb)) (q (w 0xf8c35241498006 0x52435d81798cfa 0xf7411482f906c6 0x5ee015865103f2) (w 0x5d2017c003005d 0x4bc08d81970102 0x49e0db812702f6 0xbe01781430055))))) (q (q (q (q (w 0x1b414780030bd1 0xaa036c07701e2 0xf2c0368143008a 0xba036c3cf0056) (w 0xf2c01583ab079e 0x19ec01a8148805f 0x17542d0867d0102 0x1b41e5802f0fb6)) (q (w 0x49c14a82f90ca2 0xbe01583cf03ba 0x1c9c36e80c10329 0x1e6433b86290cf6) (w 0x9b401586510796 0x1404093829505f2 0x502017c02f006b 0x2f40d580450bd2))) (q (q (w 0x5ca022c02b0006 0xf2c2ea85c30ab2 0x2f40d5802b008a 0xf3c093829505f2) (w 0x1752017c02f006a 0x8a41ef40358452 0xa5417c826d005e 0x223c348402f824e)) (q (w 0xac33883ed06c6 0x116093829505f2 0x1b618c84830575 0x532022c2290089) (w 0x1ab40158135089e 0x5fc15f81970d76 0xf3c08d8009024e 0x112004c02f008a)))) (q (q (q (w 0x100c2f240778796 0xbe406380770b6e 0xc0178127052a 0x6ac2c9802b0012) (w 0x19d433d802f024e 0x5fc0cb82bf00ee 0x46c0048003006a 0xac093802f008a)) (q (w 0xbe4036867a8013 0x2c054804b032e 0x2401580030236 0xffc1598096805f) (w 0x1e2408588dd018a 0x2a400186770ca2 0x13417c8483099e 0xac001802f0c52))) (q (q (w 0x2292022c0090152 0x148404085b70172 0xbc314800b008a 0x24054802b0006) (w 0xbe447a8702805f 0x24054802f0616 0xbe1e7802b0756 0xbc00480a90ce1)) (q (w 0x2404882dc805f 0xbe015802f008b 0xaa030c06103b9 0xd8c3394045808a) (w 0xfd417c80c100ef 0x19d401586770ca2 0x240548045005e 0xd4040815e812f)))))) (q (q (q (q (q (w 0xfd417c80970a42 0xac15c80cb0c52 0x2405480450cea 0xac1d583d1005e) (w 0x261ed80090152 0x1cfa015c87d0d39 0x131c348402f82a2 0x1163388133006b)) (q (w 0x92431381530695 0x11411682550d2a 0x8740e940458006 0x25e1b981608103) (w 0x16e201fc0d3007d 0xf3c1e28105060a 0xc2d040b98796 0x97205ec5a30b52))) (q (q (w 0x10605c80c70082 0x106403f80150341 0xd8c341840d059e 0x774001838f03de) (w 0x1a343bd86be802b 0x1da00ac0150616 0x19bc33a83190faa 0x1443848151002a)) (q (w 0x2a408480bd00d6 0x10406b83cf0122 0x3c3e383c5064e 0x2e406381010066) (w 0x19a400182ca801f 0x29405082b9078a 0x5606380d7079e 0x1a0c18481f905f1)))) (q (q (q (w 0x1061e2800306c6 0x10418587d30d7d 0x1061e783c50796 0x2ac1f3803d05a5) (w 0x1b74393829b0106 0xbfc12d8285099e 0xd8c339828d0182 0x424020866f0cee)) (q (w 0x5402983cb078a 0x40405c80c7001e 0x8a4094400f8ca2 0x130c10f400f801e) (w 0xf604483f2802b 0x222020c45301dd 0x115439740518f76 0x1de229883880d7))) (q (q (w 0xf5203fc1db03ad 0x133c05540a184fe 0x25618f8094814b 0x772054c2f306d9) (w 0x8640ee40ab842a 0x32e11181dc8173 0x772069c44303b9 0x8940ee40ef888e)) (q (w 0x41610681dc8203 0x772032c06503b9 0x5940ee406380c6 0x49e0b481dc8237) (w 0x772094c18903b9 0x6640ee412f82ce 0x50e0ce81dc8283 0x4b6144812d0e4d))))) (q (q (q (q (w 0x106a0a4c0cb0285 0x90c12284b709ba 0x54e3ff81ba829b 0x5e1d580170759) (w 0x2e605c81050371 0x30439280930135 0x17242e085c50516 0xf9c0384105917a)) (q (w 0x57e1c086dd00e3 0x596000808b0399 0x1eec37b884b0b89 0x814056825c82cf) (w 0xf2c2dd4169824e 0x5a420181738b6e 0x60c18d858682eb 0x80423381210116))) (q (q (w 0x215c05282f70542 0x16d4267827f061a 0x22e1e685c90b82 0x161c288805b0305) (w 0x2c405b840104f6 0x227c0f082010326 0x21a058c403055a 0xef429f853502ca)) (q (w 0x99432784cf0426 0x100c228881f0162 0x732045c3ab0116 0x14d4043800100b6) (w 0x58c24381c48163 0x5dc463823b015a 0x100c228881f0162 0x22c0b982490016)))) (q (q (q (w 0xddc328824902ea 0xf3408285b28117 0x79a05bc651092a 0x18e411d80f507ce) (w 0x84c03d83ab002a 0x114400a86390f76 0x22c05b84030b3e 0xc32883ab06ee)) (q (w 0x1944145815e80f7 0x1b0c15882b706ee 0xeac19686af0806 0x1f4203dc07b0b7e) (w 0x1e042198167015a 0x100c1e685c90632 0x120c2118495026a 0x1ec07e80b700f6))) (q (q (w 0x904011813e80f7 0x14ec13b822f0496 0xab418640238a52 0x1fe40d7800e8117) (w 0xb6c02b40b7904e 0x2dc101883f0592 0xc94008855d0b06 0x25400184cf0632)) (q (w 0x18b434a86590052 0xeac1d6869d011e 0x8a205bc3db0d36 0x196403b81c10686) (w 0xce405c886681eb 0x1204248803704c2 0x1f5c45782c9058e 0x3d201bc319099e))))))))) (q (q (q (q (q (q (q (q (w 0x117c01b80570212 0x19c42ed82850e4e 0x14e412482cd0a06 0x4404a8325067e) (w 0xa434c80b70632 0x1a7400186950cb2 0xeac1ed869b075a 0xd6c18080848053)) (q (w 0x133c014862d054e 0xa61d583ad0d3a 0xc6404281a90ded 0xeb434e862d062a) (w 0xa432080090756 0x5443ea8034806f 0x16ec16080c704ae 0xcfc29c80730806))) (q (q (w 0x196418c83250022 0x25400186710d2a 0x1a6c1d583ad0d3a 0x924014864107b6) (w 0x100c0434035806e 0x5443ea82d0806f 0x31c06b825700a6 0xdc2dd86e90582)) (q (w 0x155c01486410006 0xc6400883250ac2 0x1a6c1d6869d012a 0x1a5432c83ab07b6) (w 0x5540fb8706806f 0x92c0c08339030a 0x14f42b4813100b6 0x77a043c6590d2a)))) (q (q (q (w 0x28c01985150516 0xcfc04380370122 0x196418c83250022 0x25400186710d2a) (w 0xd41d583ad0d3a 0x190400483db0d36 0x16c0c040338052 0x22cc06780670a22)) (q (w 0x18b40ac80fb1142 0x190400480350066 0x1a7434a86590052 0x5a2014c3ab075a) (w 0x31c019c5bb0806 0x16ea01ac0290d26 0x1964045830d009e 0x19c201bc693024e))) (q (q (w 0xa6c2dd80510452 0x49c12e8259018e 0xca027c0290d26 0x49c01a82570582) (w 0x13c01b86410d26 0xeac1d6869d0052 0xdbc03d81608067 0x40c36a83b9031a)) (q (w 0x114410986ef01e2 0x1a7401480330806 0xf6c34d83ab075a 0x1a743dd829b0032) (w 0x190200cc3ab075a 0x96c14d82c1061a 0x196400c85bb018e 0xeac1d6869d0052))))) (q (q (q (q (w 0x11431640198206 0xce1ed869b0032 0x8c29980050135 0x196418a80210066) (w 0x6431684cf0d2a 0x10441d583ad0d3a 0xb1404140338052 0x190401ac285054e)) (q (w 0x1a5432c80330012 0x1a7400c862d0052 0x5aa019c3ab075a 0x133c23684611192) (w 0x1a541c085450b1e 0x8418a80330d22 0x1a740148659099e 0x6431683ab075a))) (q (q (w 0x221c09d8818806f 0x6c425a83b90166 0x14fc01b81b507fe 0xc5401986910d2a) (w 0x19642678021045a 0xeb434e80190c5a 0x82c44e40378756 0xabc13b83ff08ea)) (q (w 0x196411680370d46 0x6431684cf0d2a 0xde1d583ad0d3a 0x13fc162846d00d5) (w 0x133c1ad81a504e6 0xb140528160808b 0xa9c267830106b6 0xfec1ff8045050a)))) (q (q (q (w 0xdc00486410df2 0x6431680330d22 0x1a7432c84cf0052 0x50a00cc3ab075a) (w 0x1bfa014c12701de 0x7ca013c027004a 0x34c21d403384ee 0x3fc14f4037824e)) (q (w 0x124427882c30dde 0x106a022c4cf081a 0x6b2027c46f0272 0xcac1df40518252) (w 0x49c1e180eb01a2 0x2041b2825d025e 0xb9411a811908fa 0x1f202dc0cd0196))) (q (q (w 0xa5c17682e5021a 0x504031814e80cf 0x16a035c1510286 0x46c2c0859300a2) (w 0x146066825d019a 0x18f4026804b0c51 0xbe14d802e8097 0x7603080630039)) (q (w 0x1b32026c0190d01 0x16e18e80b502ba 0x6f202cc0590f81 0x104050406188f6) (w 0xa240a3407d8066 0x20639286ff0066 0x152043c1271175 0x33412d40558636)))))) (q (q (q (q (q (w 0x26e00486428117 0x1de0d180770895 0x286005810d01a9 0x14600584fb00a1) (w 0x14fa051c3c70221 0x1562059c2770512 0x2c2c040b58016 0x2e005806e816f)) (q (w 0x8b404980990245 0x55403f818280df 0x49c069843680ff 0x346093825c8173) (w 0x28c3468379030d 0x30c00e40d58d36 0x18603c8060803b 0x1a611f80690485))) (q (q (w 0x120c08581910f45 0x36c06a40798402 0xcb435740a38146 0x356076863e8187) (w 0x1a3a025c04b0cfd 0xd1437b40d581aa 0x441d084910e0e 0xcc18c8095064a)) (q (w 0xc441d783368067 0x4013801f0976 0x1bfc11680810ac6 0x639280b30a6a) (w 0x206144846f0e4d 0x1bfa00ac0150c71 0x9a2059c7250386 0x103402740db81c6)))) (q (q (q (w 0x25404281c8809f 0x21619283190022 0xcc2ae86df008d 0x25400883250dba) (w 0xca071c27f0632 0x1fc3834033865e 0x4402b807700ba 0x4cc125804480ef)) (q (w 0xc9404a801100ee 0x11618c80a30006 0x13c096805d00ad 0xc9404a8011008a) (w 0x11618c80a30006 0x12ea027c2390e7d 0x9d4120405d882a 0x17411f4077845e))) (q (q (w 0x1fe06a868080bb 0x18a206ac04b0ce1 0x1a1a075c673006e 0x130c025403d807a) (w 0x12e1d6807f0006 0x3b61ac846d1035 0x1f2006c00d0c7d 0x8ac068407d8742)) (q (w 0x1a3c079807e81eb 0x194405d40f3809a 0x2ee05d862a81f7 0x31c04182ad0b71) (w 0x1a14343865101a2 0x2ee32880bb04fe 0x2ec07ec3cb0019 0x2ee051804d01e6))))) (q (q (q (q (w 0x19442fa806f10f1 0x1be153820b045a 0x18b207fc3c50175 0x40e349808700de) (w 0x13c1f3855f019d 0xe0404986dd00ba 0xac14588810026 0x136411686950ca2)) (q (w 0x21c31684cf0042 0x1ac39f40138d26 0x28403385bb056a 0x32c009869d085e) (w 0x3bc31681030c82 0x1a4c34c8691010e 0x972009c0bb01fe 0x49c2fa85b9018e))) (q (q (w 0xae34182eb00fe 0xac027c06f0c55 0x1a1434182eb00fe 0x1761e2802b8026) (w 0x1a54033c6510181 0x2a401f82bc80d7 0xb842588463072a 0x194404e80b300ee)) (q (w 0x19c401fc3030146 0x1ac043862d0786 0x17434a86930d22 0x5b2009c0130056) (w 0xdc00d848f0456 0x13c06981270172 0x4c07f84950d0a 0x6c07e80a28037)))) (q (q (q (w 0x130434e401b878a 0x1341e186711102 0x62009c0130036 0xae009801b8796) (w 0x40405e810705ad 0x16dc01482ad03da 0x34411380c700c6 0x1334015867b01be)) (q (w 0x28c00980030756 0x34400e81488053 0x37c19480ef024e 0x1334014801b0cf6) (w 0x28c00980030756 0x76003837e8037 0x4c1d5802981f6 0x22ac0178140806f))) (q (q (w 0x32c28085b70192 0xdc06a83290f3e 0x6c015867b01de 0x6400183ab099a) (w 0x7200dc0a30026 0x7600983ab0b9a 0x19cc00e82eb01a9 0x4c001801b0056)) (q (w 0xdf407a401b8146 0x104406f80eb0172 0xac014801d8146 0xeac05180030036) (w 0x18c08f40298026 0x140406480b500c2 0x9c190402f8196 0xe1405e87c100aa))))))) (q (q (q (q (q (q (w 0x1944266805300ca 0x28c00184cf0756 0x2b407286d6806f 0xf5c048803701ae) (w 0x14017867b0002 0xc5401080230a66 0xca4267879f0b6e 0x7401480d50e26)) (q (w 0x1044069802b0cee 0xeac32884cd0036 0x28c00980190006 0x41e5838e8003) (w 0x28c00983ab0032 0x742002c4230003 0x6e39380e30066 0x5200ec3cb0099))) (q (q (w 0x21200ac37f002e 0x37c00183150cee 0x7432880150002 0x194400d40158146) (w 0xc194827f0cee 0x7405184cd0002 0xb540fd86de8037 0x157413e810905b2)) (q (w 0xce407383870706 0xf4328805300ca 0x140618319064a 0x7400d837f050e) (w 0x6cc09b88ce8043 0x10c43de848b0076 0x12dc25c8231085a 0x17c18c812510f2)))) (q (q (q (w 0x8406b809103b2 0x17c07b80c7021e 0x1406180150492 0xdfc1d68287007a) (w 0x1f3200dc01d0036 0x14dc45580730582 0x19ec2ae85010196 0x4404a806d064a)) (q (w 0x5412486510632 0xc33b80010036 0x600e80a3009a 0xb34000808901a9) (w 0xe22000c01d0036 0x3cc0008011803a 0xf1431640018002 0x41d5806e802b))) (q (q (w 0x407c8001002a 0xfac1b3855c8037 0xea419d833707ca 0x7ac2888027003e) (w 0x2bc03480a7013a 0x194415a805b04a2 0x1a54009822d02b6 0xeac1e183c50ce2)) (q (w 0x81c3d1401f8002 0x9c1d4805903e2 0x14ac2c28549027e 0x70c29f85450a76) (w 0x1a4053809d007e 0x1a6424182a9018a 0x19c400f85bb0142 0xf141e1869d0d2a))))) (q (q (q (q (w 0x8b40ad82cd0ca2 0x4e00083ab0026 0x4c1e283c30761 0x400a801b0002) (w 0x1a7418186b28027 0x9f404e88810e36 0xf141e186410ce2 0x14200dc001002b)) (q (w 0x6c0098001000a 0x7c440869c803f 0x41e183c50ce2 0x445d8012803f) (w 0x13c4055821a8043 0x46c03a8593016e 0x4c066802102a2 0x7c34c84830036))) (q (q (w 0x220434e80050d26 0x41e183c50ce2 0x1d341f587968043 0x16941c58355093a) (w 0x2744408021022e 0xfe424186710ca2 0x33406c83fd080a 0x7c34c82f50b76)) (q (w 0x6c00980050d26 0x600083c50786 0x78c35940058086 0x1a741e180d5013a) (w 0xf140008015059a 0xf141e186711102 0x234a00ac01d0027 0x14fc1ce818d0972)))) (q (q (q (w 0x194402280b10b12 0x1b0c15886ef0426 0x4c026401b8002 0x8600980f2803f) (w 0x12c0a5832d000e 0x5406f800106fe 0x32011c0130146 0x5400f80df041e)) (q (w 0x3601180130146 0x24c36e80db0289 0x194443e828b046e 0xc33b822d04aa) (w 0x8c00080df001a 0x3605180150026 0x4600980110041 0x3a40ab88270081))) (q (q (w 0x1b7405283ef00fa 0x8614580010702 0x29413c82a100e1 0xa2c32883810dba) (w 0x8e00082010396 0x3412484030035 0x2640d9401b8022 0x12d41cd8879102a)) (q (w 0x92436086cf0972 0x9e008805f001a 0x73c0058053042d 0xfe41ff811300ae) (w 0x31c00280e7004e 0xc64192805f01ee 0x19442088007071e 0x19fc33b800d0026)))))) (q (q (q (q (q (w 0x4400180150cf6 0x124a002c01f0146 0x39c45788170722 0x1c046838f1106) (w 0x13e400286730266 0x4c266867b003e 0xc00a867f0002 0x452002c0a30022)) (q (w 0x1ee414c8079096e 0x10440038377071e 0x19fc00080130ca2 0x28c0088003002a) (w 0xe3a005c005092a 0x2c33980070092 0x54009867f000a 0x1605180110006))) (q (q (w 0x1e00284110041 0x9425c82310071 0x19940a6824b0a86 0x194409980810b22) (w 0x9fc27180a50cee 0x440018015099e 0x600280a30002 0x43398023000d)) (q (w 0x440018015000a 0x5406a80018146 0x1605180110006 0xb04280826b0b25) (w 0x16dc374804d018e 0x412f86770036 0x19ec002800d0026 0x28c0088003002a)))) (q (q (q (w 0x14227807a800b 0x4400a800104be 0x600980a3001a 0xd8a002c3c30039) (w 0x40fc40078002 0x3600082468017 0x22008c0010519 0x400740098002)) (q (w 0x4e000813c801f 0x25a000c0010135 0x1b0c37b82730506 0xf4c27940158106) (w 0x24194401b89aa 0x22c142866a803b 0xeac00e401f801e 0x11c16f401d800a))) (q (q (w 0x143c006857f07d6 0x1fac0df826d04e2 0xc0c32f8031054a 0x16ec15386950d22) (w 0xd6a006c62d000e 0xb8425886cb005a 0xa9c1f5801b008e 0x2fc28d85268037)) (q (w 0x12e41cb81c70026 0xe8c1d4874502e2 0x174c0f240138606 0x1a4400d80128043) (w 0x1c07882a70d2a 0x8619180208027 0x5c425c880b031d 0xc0c00d83a30752))))) (q (q (q (q (w 0xa9c00680f10026 0x189c348862d0d2a 0xbe2006c0070422 0x1a441f1800b8016) (w 0x19040068211000e 0xa6c451800a801b 0x1904006800f0116 0x2c1ab868c8017)) (q (w 0x261d380090422 0x1c35283690d4d 0x2600c80088017 0x1c341800d878a) (w 0x2c1e483168027 0x2435380130756 0x197c095400b800e 0x2c153869f0cba))) (q (q (w 0xa9c18980070002 0x2c34f865d0002 0x7c0004019800e 0x1a0c00c862f0016) (w 0xf2c3394001800e 0x4005c0090006 0xf6c3524001800e 0x3ca000c0070002)) (q (w 0x197c0104019801a 0xa9c33786870002 0x5407687068037 0x1b0c3ff837307fa) (w 0x209c15687350dee 0x600084cf0592 0x3c166809f05a9 0x42dc80c706ea)))) (q (q (q (w 0x6c06f800f0d0e 0x640028651001a 0x3614d87748003 0x2400083c50239) (w 0x241e281d48003 0x1f6400840018002 0x400180050b6e 0x3841348152802b)) (q (w 0x228c36e82d30212 0xbe426782fd0602 0x19dc16682a7002e 0x2400083cb0006) (w 0x3600688a2802f 0x5c06f800f0022 0xc1d580150796 0x400e80010012))) (q (q (w 0x1406e867c802b 0x5600a80178002 0x4008c0030021 0x404780348037) (w 0x37c007800c803f 0x1433b85b7003e 0x1f6400183ab0ca2 0x3600080150036)) (q (w 0x5c006801d0001 0x19c009400187b6 0x360f780010032 0x2c006400f8022) (w 0x1fc4060400b800e 0x4007800b09b2 0x3400181a7000e 0x24044816e8007)))))))) (q (w 0x2004c003001a 0x14004800302f2 0x3db000e 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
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
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have good : Claims4 f s2691904 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1200,Z2400,Z4028⟩,⟨Z404,(R u14 Z1514 14),Z2806,(R Z4124 u48 48)⟩,⟨Z777,(R u36 Z1725 36),Z3310,Z777⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u36 Z2017 36),Z3813,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z39 1),Z1225,(R Z2590 u113 113),Z4047⟩,⟨(R u76 Z488 76),(R u63 Z1557 63),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4143⟩,⟨(R u21 (R u1 Z842 1) 21),Z1785,Z3428,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1044 21),Z2135,Z3907,(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2675,(R Z4070 u48 48)⟩,⟨(R u76 Z539 76),Z1585,(R u122 (R u121 Z2977 121) 122),(R u76 Z539 76)⟩,⟨Z908,(R u101 Z1889 101),Z3522,Z908⟩,⟨(R u21 Z1080 21),(R u108 Z2250 108),Z3975,(R u21 Z1080 21)⟩⟩,⟨⟨(R u76 Z175 76),Z1447,Z2764,Z4092⟩,⟨(R u14 Z675 14),Z1646,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u14 Z675 14)⟩,⟨Z959,(R u101 Z1932 101),Z3665,Z959⟩,⟨(R u21 Z1144 21),Z2329,Z4004,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1205,Z2417,Z4034⟩,⟨(R u1 Z414 1),Z1518,(R u63 Z2823 63),Z4128⟩,⟨(R u14 Z791 14),Z1729,Z3319,(R u14 Z791 14)⟩,⟨Z1019,Z2027,Z3821,Z1019⟩⟩,⟨⟨(R u65 Z63 65),Z1230,Z2610,Z4054⟩,⟨(R u76 Z501 76),Z1561,Z2909,Z4148⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1813 u100 100),Z3489,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1057 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3915,(R u21 Z1057 21)⟩⟩,⟨⟨(R u65 Z127 65),Z1341,Z2686,Z4074⟩,⟨(R u76 Z545 76),(R Z1601 u127 127),(R u122 (R u121 Z2981 121) 122),(R u76 Z545 76)⟩,⟨Z924,(R u101 Z1895 101),Z3546,Z924⟩,⟨(R u21 Z1085 21),(R u108 Z2261 108),Z3979,(R u21 Z1085 21)⟩⟩,⟨⟨(R u14 Z262 14),(R Z1470 u157 157),Z2768,Z4098⟩,⟨(R u14 Z684 14),Z1656,(R u63 Z3225 63),(R u14 Z684 14)⟩,⟨Z971,(R u37 Z1960 37),Z3689,Z971⟩,⟨(R u85 Z1170 85),Z2346,Z4012,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1217,Z2541,Z4039⟩,⟨Z459,Z1530,(R Z2856 u127 127),(R Z4133 u48 48)⟩,⟨Z811,(R Z1760 u100 100),Z3325,Z811⟩,⟨Z1027,Z2057,Z3854,Z1027⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1245 57),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4059⟩,⟨Z525,(R u63 Z1569 63),(R u57 Z2924 57),Z4154⟩,⟨Z897,(R u36 Z1825 36),Z3496,Z897⟩,⟨(R u85 Z1064 85),Z2188,Z3964,(R u85 Z1064 85)⟩⟩,⟨⟨Z139,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2700,Z4081⟩,⟨Z555,Z1609,(R u57 Z3111 57),Z555⟩,⟨Z936,(R u101 (R Z1904 u69 69) 101),Z3610,Z936⟩,⟨(R u85 Z1109 85),(R u108 (R Z2270 u100 100) 108),Z3986,(R u85 Z1109 85)⟩⟩,⟨⟨Z344,(R u14 Z1503 14),Z2776,(R Z4115 u48 48)⟩,⟨Z724,(R u37 (R u1 Z1672 1) 37),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),Z724⟩,⟨Z983,(R u37 Z1971 37),Z3704,Z983⟩,⟨Z1189,Z2358,Z4019,Z1189⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1221,(R (R (R Z2562 u52 52) u58 58) u178 178),Z4043⟩,⟨(R u14 Z476 14),(R Z1551 u78 78),Z2863,(R Z4137 u48 48)⟩,⟨(R u76 Z821 76),(R u36 Z1773 36),Z3352,(R u76 Z821 76)⟩,⟨(R Z1037 u92 92),(R u57 Z2076 57),Z3901,(R Z1037 u92 92)⟩⟩,⟨⟨(R u1 Z92 1),Z1288,(R Z2643 u113 113),Z4063⟩,⟨Z531,Z1574,(R u57 Z2928 57),Z4159⟩,⟨Z901,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z3506,Z901⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3971,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u36 Z154 36),(R (R (R Z1389 u89 89) u92 92) u123 123),(R u37 (R u21 Z2720 21) 37),(R Z4085 u48 48)⟩,⟨Z618,(R (R (R Z1632 u28 28) u64 64) u160 160),Z3158,Z618⟩,⟨Z945,(R u37 Z1910 37),Z3641,Z945⟩,⟨(R u21 Z1131 21),(R u37 Z2287 37),(R Z3999 u48 48),(R u21 Z1131 21)⟩⟩,⟨⟨(R Z375 u136 136),(R u14 Z1510 14),Z2791,Z4119⟩,⟨Z772,(R u101 (R u65 Z1698 65) 101),Z3304,Z772⟩,⟨Z992,(R u101 Z1987 101),Z3769,Z992⟩,⟨Z1195,Z2382,Z4024,Z1195⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1201,(R u63 Z2401 63),Z4029⟩,⟨Z405,Z1515,(R u63 Z2811 63),Z4125⟩,⟨(R u14 Z779 14),(R u36 Z1726 36),(R Z3313 u127 127),(R u14 Z779 14)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u36 Z2018 36),Z3816,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z43 1),Z1226,Z2594,Z4048⟩,⟨(R u76 Z489 76),Z1558,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4144⟩,⟨(R u21 (R u1 Z847 1) 21),Z1791,Z3430,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1046 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3908,(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2677,Z4071⟩,⟨(R u76 Z541 76),Z1587,(R u122 (R u121 Z2978 121) 122),(R u76 Z541 76)⟩,⟨Z920,(R u101 Z1890 101),Z3524,Z920⟩,⟨(R u21 Z1081 21),(R u108 (R u76 Z2253 76) 108),Z3976,(R u21 Z1081 21)⟩⟩,⟨⟨(R u76 Z181 76),(R u21 Z1449 21),Z2765,Z4094⟩,⟨(R u14 Z678 14),(R Z1653 u92 92),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u14 Z678 14)⟩,⟨Z962,(R u101 Z1934 101),Z3666,Z962⟩,⟨(R u85 Z1156 85),Z2335,Z4007,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1213,Z2485,Z4035⟩,⟨(R u1 Z420 1),(R u14 Z1519 14),(R u63 Z2824 63),Z4129⟩,⟨(R u76 Z808 76),Z1730,Z3321,(R u76 Z808 76)⟩,⟨Z1021,(R u36 Z2030 36),Z3823,Z1021⟩⟩,⟨⟨(R u65 Z64 65),Z1231,Z2613,Z4055⟩,⟨(R Z510 u78 78),(R u63 Z1562 63),Z2910,Z4149⟩,⟨Z883,(R Z1814 u100 100),Z3491,Z883⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2170,Z3916,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z128 65),Z1353,(R Z2697 u100 100),Z4075⟩,⟨(R u76 Z546 76),(R Z1605 u127 127),(R u122 (R u121 Z2982 121) 122),(R u76 Z546 76)⟩,⟨Z930,(R u101 Z1896 101),Z3547,Z930⟩,⟨(R u85 Z1103 85),(R u108 (R u76 Z2262 76) 108),Z3982,(R u85 Z1103 85)⟩⟩,⟨⟨Z331,(R u85 Z1487 85),Z2769,Z4099⟩,⟨(R u14 Z687 14),(R Z1657 u92 92),(R u63 Z3227 63),(R u14 Z687 14)⟩,⟨Z972,(R u37 Z1961 37),Z3690,Z972⟩,⟨Z1180,(R u14 Z2347 14),Z4014,Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1218,Z2547,Z4040⟩,⟨(R u14 Z465 14),Z1537,(R Z2858 u127 127),(R Z4134 u48 48)⟩,⟨Z812,Z1765,Z3326,Z812⟩,⟨Z1028,(R u57 Z2067 57),Z3866,Z1028⟩⟩,⟨⟨Z88,(R u57 Z1248 57),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4060⟩,⟨Z528,(R u63 Z1571 63),(R u57 Z2925 57),Z4155⟩,⟨Z898,(R u36 Z1831 36),Z3500,Z898⟩,⟨(R u85 Z1065 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3965,(R u85 Z1065 85)⟩⟩,⟨⟨Z141,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u37 (R u21 Z2710 21) 37),Z4082⟩,⟨Z557,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u57 Z3112 57),Z557⟩,⟨Z941,(R u37 Z1906 37),Z3611,Z941⟩,⟨Z1128,(R u37 Z2278 37),Z3995,Z1128⟩⟩,⟨⟨(R Z348 u69 69),Z1504,Z2777,Z4116⟩,⟨Z731,(R u37 (R u1 Z1677 1) 37),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),Z731⟩,⟨Z985,(R u37 Z1972 37),Z3752,Z985⟩,⟨Z1190,Z2367,Z4020,Z1190⟩⟩⟩,⟨⟨⟨Z35,Z1222,(R (R (R Z2563 u52 52) u58 58) u178 178),Z4044⟩,⟨(R u14 Z477 14),Z1553,Z2869,(R Z4138 u48 48)⟩,⟨(R u76 Z822 76),(R u36 Z1774 36),Z3422,(R u76 Z822 76)⟩,⟨(R Z1039 u92 92),(R u57 Z2080 57),Z3902,(R Z1039 u92 92)⟩⟩,⟨⟨(R u1 Z102 1),Z1296,(R (R Z2644 u113 113) u123 123),Z4065⟩,⟨Z532,Z1580,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4162⟩,⟨Z903,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z3517,Z903⟩,⟨Z1076,(R u108 Z2201 108),(R Z3972 u48 48),Z1076⟩⟩,⟨⟨(R u36 Z157 36),(R (R (R Z1390 u89 89) u92 92) u123 123),(R u101 (R u85 Z2736 85) 101),(R Z4086 u48 48)⟩,⟨(R u14 Z619 14),Z1634,Z3166,(R u14 Z619 14)⟩,⟨Z954,(R u37 Z1911 37),Z3651,Z954⟩,⟨(R u21 Z1133 21),(R u37 Z2290 37),(R Z4000 u48 48),(R u21 Z1133 21)⟩⟩,⟨⟨(R Z377 u136 136),Z1511,Z2792,Z4120⟩,⟨Z773,Z1712,Z3305,Z773⟩,⟨Z995,(R u101 Z1995 101),Z3773,Z995⟩,⟨Z1196,(R u63 Z2394 63),(R Z4025 u48 48),Z1196⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1202,(R u63 Z2402 63),Z4031⟩,⟨Z406,(R u14 Z1516 14),(R u63 Z2814 63),Z4126⟩,⟨(R u14 Z780 14),(R u36 Z1727 36),Z3317,(R u14 Z780 14)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u36 Z2023 36),Z3817,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z44 1),Z1227,Z2606,Z4050⟩,⟨(R u76 Z499 76),Z1559,Z2906,Z4145⟩,⟨(R u21 (R u1 Z849 1) 21),Z1811,Z3446,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1050 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z3909 u48 48),(R u21 Z1050 21)⟩⟩,⟨⟨(R u65 Z125 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2678,Z4072⟩,⟨(R u76 Z543 76),Z1591,(R u122 (R u121 Z2979 121) 122),(R u76 Z543 76)⟩,⟨Z922,(R u101 Z1892 101),Z3525,Z922⟩,⟨(R u21 Z1082 21),(R u108 (R u76 Z2256 76) 108),Z3977,(R u21 Z1082 21)⟩⟩,⟨⟨(R u76 Z184 76),(R u21 Z1452 21),Z2766,Z4096⟩,⟨(R u14 Z681 14),(R Z1654 u92 92),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u14 Z681 14)⟩,⟨Z967,(R u101 Z1940 101),Z3668,Z967⟩,⟨(R u85 Z1166 85),(R u14 Z2336 14),Z4008,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1215,(R u57 Z2490 57),Z4036⟩,⟨(R Z429 u137 137),(R u14 Z1520 14),Z2829,Z4130⟩,⟨(R u76 Z809 76),Z1732,Z3322,(R u76 Z809 76)⟩,⟨Z1022,(R Z2035 u48 48),Z3824,Z1022⟩⟩,⟨⟨(R u65 Z66 65),(R u57 Z1239 57),(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z4056 u48 48)⟩,⟨Z512,(R u63 Z1563 63),Z2911,Z4151⟩,⟨Z894,(R u36 Z1819 36),Z3493,Z894⟩,⟨(R u85 Z1060 85),Z2183,Z3962,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1358,(R Z2698 u100 100),Z4076⟩,⟨(R u76 Z548 76),Z1606,Z3052,(R u76 Z548 76)⟩,⟨Z932,(R u101 Z1898 101),Z3551,Z932⟩,⟨(R u85 Z1106 85),(R u108 (R u76 Z2265 76) 108),Z3983,(R u85 Z1106 85)⟩⟩,⟨⟨Z334,Z1500,Z2770,Z4100⟩,⟨(R u14 Z690 14),(R Z1658 u92 92),(R u63 Z3231 63),(R u14 Z690 14)⟩,⟨Z980,(R u37 Z1969 37),Z3694,Z980⟩,⟨Z1182,(R u14 Z2348 14),Z4017,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1219,Z2548,(R Z4041 u48 48)⟩,⟨(R u14 Z466 14),Z1539,Z2859,(R Z4135 u48 48)⟩,⟨Z813,(R u36 Z1770 36),Z3327,Z813⟩,⟨Z1034,(R u57 Z2070 57),Z3868,Z1034⟩⟩,⟨⟨(R u1 Z90 1),(R u57 Z1251 57),(R (R Z2641 u113 113) u123 123),Z4061⟩,⟨Z529,(R u63 Z1572 63),(R u57 Z2926 57),Z4157⟩,⟨Z899,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z3501,Z899⟩,⟨(R u85 Z1068 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3966,(R u85 Z1068 85)⟩⟩,⟨⟨(R u36 Z148 36),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u37 (R u21 Z2716 21) 37),Z4083⟩,⟨(R u108 (R u76 Z595 76) 108),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u63 (R u57 Z3117 57) 63),(R u108 (R u76 Z595 76) 108)⟩,⟨Z943,(R u37 Z1907 37),Z3613,Z943⟩,⟨Z1129,(R u37 Z2281 37),Z3996,Z1129⟩⟩,⟨⟨(R Z349 u69 69),(R u14 Z1506 14),Z2778,Z4117⟩,⟨Z736,(R u37 (R u1 Z1678 1) 37),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z736⟩,⟨Z989,(R u37 Z1974 37),Z3756,Z989⟩,⟨Z1193,Z2369,Z4021,Z1193⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1223,(R (R (R Z2565 u52 52) u58 58) u178 178),Z4045⟩,⟨(R u14 Z478 14),Z1554,(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4139 u48 48)⟩,⟨Z823,(R u36 Z1775 36),Z3424,Z823⟩,⟨(R Z1040 u92 92),Z2086,Z3903,(R Z1040 u92 92)⟩⟩,⟨⟨(R u1 Z103 1),Z1305,(R (R Z2646 u113 113) u123 123),Z4068⟩,⟨(R Z533 u12 12),Z1582,(R u122 (R u121 Z2973 121) 122),Z4163⟩,⟨Z904,(R u37 Z1885 37),Z3519,Z904⟩,⟨(R u21 Z1077 21),Z2214,Z3973,(R u21 Z1077 21)⟩⟩,⟨⟨(R u36 Z160 36),(R (R (R Z1391 u89 89) u92 92) u123 123),(R u101 (R u85 Z2742 85) 101),Z4087⟩,⟨(R Z644 u5 5),Z1640,Z3178,(R Z644 u5 5)⟩,⟨Z956,(R u37 Z1913 37),Z3661,Z956⟩,⟨(R u21 Z1140 21),(R Z2299 u173 173),Z4001,(R u21 Z1140 21)⟩⟩,⟨⟨(R Z379 u136 136),(R u14 Z1512 14),Z2794,Z4121⟩,⟨Z775,(R u36 Z1723 36),Z3306,Z775⟩,⟨Z1001,(R u101 Z1996 101),Z3774,Z1001⟩,⟨Z1197,(R u63 Z2398 63),Z4026,Z1197⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1203,(R Z2404 u48 48),Z4032⟩,⟨(R u1 Z408 1),(R u14 Z1517 14),(R u63 Z2815 63),Z4127⟩,⟨Z785,(R u36 Z1728 36),Z3318,Z785⟩,⟨Z1016,(R u36 Z2024 36),Z3820,Z1016⟩⟩,⟨⟨(R u1 Z45 1),Z1228,Z2607,Z4051⟩,⟨(R u76 Z500 76),(R u63 Z1560 63),Z2907,Z4146⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1812 u100 100),Z3488,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1052 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3913,(R u21 Z1052 21)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1335 u89 89) u92 92),Z2680,Z4073⟩,⟨(R u76 Z544 76),Z1596,(R u122 (R u121 Z2980 121) 122),(R u76 Z544 76)⟩,⟨Z923,(R u101 Z1894 101),Z3545,Z923⟩,⟨(R u21 Z1083 21),(R u108 (R u76 Z2259 76) 108),Z3978,(R u21 Z1083 21)⟩⟩,⟨⟨(R Z190 u100 100),(R u21 Z1458 21),Z2767,Z4097⟩,⟨(R u14 Z683 14),(R Z1655 u92 92),(R Z3208 u125 125),(R u14 Z683 14)⟩,⟨Z970,(R u37 Z1959 37),Z3670,Z970⟩,⟨(R u85 Z1167 85),(R u14 Z2339 14),Z4010,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1216,Z2511,Z4037⟩,⟨(R u65 Z437 65),Z1527,Z2851,Z4131⟩,⟨(R u76 Z810 76),Z1737,Z3323,(R u76 Z810 76)⟩,⟨Z1025,Z2045,Z3825,Z1025⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1242 57),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4057⟩,⟨Z524,(R u63 Z1566 63),(R u57 Z2923 57),Z4152⟩,⟨Z896,(R u36 Z1822 36),Z3495,Z896⟩,⟨(R u85 Z1062 85),Z2185,Z3963,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2699 u100 100),Z4077⟩,⟨Z550,Z1608,(R u63 (R u57 Z3106 57) 63),Z550⟩,⟨Z934,(R u101 Z1901 101),Z3559,Z934⟩,⟨(R u85 Z1107 85),(R u108 (R u76 Z2268 76) 108),Z3984,(R u85 Z1107 85)⟩⟩,⟨⟨Z335,Z1501,Z2771,Z4114⟩,⟨(R (R u14 Z692 14) u142 142),(R u37 (R u1 Z1666 1) 37),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),(R (R u14 Z692 14) u142 142)⟩,⟨Z982,(R u37 Z1970 37),Z3703,Z982⟩,⟨Z1187,(R u14 Z2349 14),Z4018,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1220,Z2560,Z4042⟩,⟨Z469,Z1541,Z2862,(R Z4136 u48 48)⟩,⟨(R u76 Z820 76),(R u36 Z1771 36),Z3328,(R u76 Z820 76)⟩,⟨(R Z1036 u92 92),(R u57 Z2074 57),Z3899,(R Z1036 u92 92)⟩⟩,⟨⟨(R u1 Z91 1),Z1256,(R (R Z2642 u113 113) u123 123),Z4062⟩,⟨Z530,(R u63 Z1573 63),(R u57 Z2927 57),Z4158⟩,⟨Z900,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z3505,Z900⟩,⟨(R u85 Z1073 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3970,(R u85 Z1073 85)⟩⟩,⟨⟨(R u36 Z151 36),(R (R Z1388 u89 89) u92 92),(R u37 (R u21 Z2719 21) 37),Z4084⟩,⟨(R (R u76 Z612 76) u92 92),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u63 (R u57 Z3118 57) 63),(R (R u76 Z612 76) u92 92)⟩,⟨Z944,(R u37 Z1908 37),Z3635,Z944⟩,⟨(R u21 Z1130 21),(R u37 Z2284 37),Z3998,(R u21 Z1130 21)⟩⟩,⟨⟨Z353,Z1507,Z2790,Z4118⟩,⟨Z742,(R u101 (R u65 Z1692 65) 101),(R (R u63 (R Z3237 u59 59) 63) u191 191),Z742⟩,⟨Z990,(R Z1983 u167 167),Z3765,Z990⟩,⟨Z1194,(R Z2377 u78 78),Z4023,Z1194⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1224,(R (R (R Z2567 u52 52) u58 58) u178 178),Z4046⟩,⟨Z479,Z1556,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4142⟩,⟨(R u21 (R u1 Z836 1) 21),Z1782,Z3427,(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1041 u92 92),Z2117,Z3905,(R Z1041 u92 92)⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2674,Z4069⟩,⟨(R Z534 u12 12),Z1584,(R u122 (R u121 Z2976 121) 122),Z4165⟩,⟨Z906,(R u37 (R Z1888 u5 5) 37),Z3521,Z906⟩,⟨(R u21 Z1078 21),(R (R Z2222 u105 105) u123 123),Z3974,(R u21 Z1078 21)⟩⟩,⟨⟨(R Z162 u12 12),(R (R Z1393 u89 89) u123 123),Z2753,Z4088⟩,⟨(R (R Z669 u69 69) u78 78),Z1641,(R (R (R Z3179 u58 58) u64 64) u190 190),(R (R Z669 u69 69) u78 78)⟩,⟨Z957,(R u37 Z1915 37),Z3663,Z957⟩,⟨(R u21 Z1142 21),(R u101 Z2304 101),Z4002,(R u21 Z1142 21)⟩⟩,⟨⟨Z385,Z1513,Z2804,Z4122⟩,⟨Z776,(R u36 Z1724 36),Z3309,Z776⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2011,Z3810,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨Z1199,(R u63 Z2399 63),Z4027,Z1199⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
