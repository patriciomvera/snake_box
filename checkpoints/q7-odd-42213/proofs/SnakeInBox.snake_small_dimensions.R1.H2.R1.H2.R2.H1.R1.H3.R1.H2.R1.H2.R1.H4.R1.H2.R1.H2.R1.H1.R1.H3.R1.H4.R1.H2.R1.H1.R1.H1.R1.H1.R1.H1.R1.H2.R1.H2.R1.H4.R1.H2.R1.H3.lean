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
private def s2650072 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087604776) (lf 57349) (lf 57349)) (lf 26391030824968) (lf 125908377247941) (lf 139104127590605)) (node (node (lf 112161729937549) (lf 14227955796) (lf 112161729937549) (lf 112161729937549)) (lf 12819226767) (lf 7449747535) (lf 16712114405)) (node (lf 12282224791) (lf 1098981675319459988) (lf 16711868629) (lf 3187075)) (node (lf 319523) (lf 4362592303) (lf 9003056068993060733092) (lf 3219847))) (node (node (node (lf 4630585349) (lf 125356405981236) (lf 4630585349) (lf 4630585349)) (lf 876591) (lf 56630687883271) (lf 132507192058031)) (node (node (lf 7674566190327676371080) (lf 136354743648356) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 91882494582086001678942224) (lf 663631) (lf 2039929)) (node (lf 87970997764232) (lf 4228358203) (lf 761947) (lf 3211559)) (node (lf 55528894275589) (lf 105015642808479) (lf 131407143297191) (lf 138548129792016))) (node (node (node (lf 1105927) (lf 136351656640566) (lf 1105927) (lf 1105927)) (lf 7315267629) (lf 876635) (lf 141303419314385)) (node (lf 14161240211) (lf 132503030800529) (lf 6107603027) (lf 68726792364093)) (node (lf 6241624085) (lf 4362575931) (lf 121510666338508) (lf 3277119)) (node (lf 30239724216359) (lf 141300197744829) (lf 136905372803241) (lf 138549069316126))) (node (node (node (lf 7305658333200028598407) (lf 14362894422) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8707709976289488437388) (lf 6241755205) (lf 2056437)) (node (lf 117110136283269) (lf 6863008549520194945170) (lf 14295916693) (lf 9335178535360133824700)) (node (lf 1318945) (lf 106115557187765) (lf 106993846205060452603936802) (lf 3318163)) (node (lf 100617059360903) (lf 581699) (lf 62129722662989) (lf 15301640227)))) (node (node (node (node (lf 1204357) (lf 126455112319016) (lf 1204357) (lf 1204357)) (lf 128104984289445) (lf 1026937276964839618) (lf 9298226494919463764140)) (node (node (lf 96217938927759) (lf 138552693194836) (lf 96217938927759) (lf 96217938927759)) (lf 1450033) (lf 495439944778039310) (lf 16980549845)) (node (lf 14429905047) (lf 34088551858214) (lf 16644751572) (lf 3260675)) (node (lf 1368227) (lf 4228341791) (lf 56631493189671) (lf 92368640737296))) (node (node (node (lf 2508919334607006007301) (lf 131953475846196) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 1532077) (lf 1035945575865442498) (lf 1076488969238724782)) (node (node (lf 7674638256168252833928) (lf 131956831289446) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030849705) (lf 7583965261) (lf 1153058410315284712)) (node (lf 10404369013426501148690) (lf 4501284810151336230938) (lf 6241820749) (lf 3162411)) (node (lf 125905692598437) (lf 1581121) (lf 9076843046387410583718) (lf 98966650126366))) (node (node (node (lf 2617434119) (lf 116561118134336) (lf 2617434119) (lf 2617434119)) (lf 7315365933) (lf 1794253) (lf 8892402629997261095088)) (node (lf 5704425491) (lf 8855301943827497320592) (lf 14430150867) (lf 563017030879117372)) (node (lf 414364152811913228) (lf 8389107771) (lf 122609976598687) (lf 3227973)) (node (lf 56627600613383) (lf 106115557105825) (lf 1117024664621449384) (lf 12080930868))) (node (node (node (lf 2751537159) (lf 1925187) (lf 2751537159) (lf 2751537159)) (lf 7449485359) (lf 14832771277) (lf 2056439)) (node (lf 47830836371475) (lf 32988906012708) (lf 1761367) (lf 8188182590)) (node (lf 2214846481) (lf 139101174472885) (lf 59930162520101) (lf 3342691)) (node (lf 6715398561535624495238) (lf 1630403) (lf 62129722466349) (lf 1925155)))) (node (node (node (node (lf 1335431) (lf 136350717116456) (lf 1335431) (lf 1335431)) (lf 1044931881915957412) (lf 1630279) (lf 62129856897071)) (node (node (lf 113810124955783) (lf 15772336214) (lf 113810124955783) (lf 113810124955783)) (lf 35737416605737) (lf 14027448463) (lf 16443416757)) (node (lf 118209782145159) (lf 100617327796375) (lf 549489738181656602) (lf 3211543)) (node (lf 29140078370853) (lf 4228243487) (lf 56631426072614) (lf 13087408144))) (node (node (node (lf 13221568645) (lf 13087719478) (lf 13221568645) (lf 13221568645)) (lf 1925295) (lf 4765294601) (lf 62129789829200)) (node (node (lf 3422740499) (lf 16108052592) (lf 3422740499) (lf 3422740499)) (lf 106114751766697) (lf 7583965201) (lf 8389615675)) (node (lf 119859250946194) (lf 12819325107) (lf 761933) (lf 3309867)) (node (lf 99517413499013) (lf 292768064666468384) (lf 136904835916005) (lf 116558836432926))) (node (node (node (lf 11208302727) (lf 12885778496) (lf 11208302727) (lf 11208302727)) (lf 11879686285) (lf 1925327) (lf 1007715)) (node (lf 5704687637) (lf 3557187603) (lf 14430134419) (lf 141304224719037)) (node (lf 34636831121431) (lf 4362575917) (lf 753744) (lf 3227975)) (node (lf 88859811084653856798556166) (lf 869299194305052832) (lf 876643) (lf 12886237248))) (node (node (node (lf 11342520455) (lf 16107724912) (lf 11342520455) (lf 11342520455)) (lf 4228243471) (lf 15906480325) (lf 2056419)) (node (lf 47832447049751) (lf 32988905898004) (lf 47834259308566) (lf 141304224751809)) (node (lf 532513) (lf 1135012671898730668) (lf 55531914428452) (lf 3342701)) (node (lf 1384489) (lf 5704884293) (lf 110016382146554406048989228) (lf 16107462768)))) (node (node (node (node (lf 873787397950718084) (lf 12080144436) (lf 873787397950718084) (lf 873787397950718084)) (lf 385069) (lf 6912925767) (lf 7449927727)) (node (node (lf 1187857) (lf 126459138850916) (lf 1187857) (lf 1187857)) (lf 35737416572945) (lf 16040845519) (lf 16577781975)) (node (lf 1237129) (lf 1107986125593821334) (lf 14967070875) (lf 3178789)) (node (lf 55528088969221) (lf 106115691372719) (lf 131407277777095) (lf 126453501706256))) (node (node (node (lf 11074183301) (lf 126456051843126) (lf 11074183301) (lf 11074183301)) (lf 1417261) (lf 4698177544) (lf 141303419363565)) (node (node (lf 10403094675) (lf 16913358972) (lf 10403094675) (lf 10403094675)) (lf 132504104607917) (lf 131955422773452) (lf 16980598971)) (node (lf 4093911061) (lf 16845856923) (lf 8389369941) (lf 3326257)) (node (lf 6641602578041397330052) (lf 35738289045536) (lf 136904835915945) (lf 10604077086))) (node (node (node (lf 13355835527) (lf 138551351017536) (lf 13355835527) (lf 13355835527)) (lf 15906218149) (lf 1679437) (lf 811059)) (node (lf 117110136283283) (lf 12550840499) (lf 50583239802948) (lf 9445872513900345131228)) (node (lf 8191210140627843104918) (lf 68723570810925) (lf 655392) (lf 3244363)) (node (lf 127005338443943) (lf 1153027620231053472) (lf 1925347) (lf 14227767331))) (node (node (node (lf 11342585993) (lf 16913031292) (lf 11342585993) (lf 11342585993)) (lf 12819243183) (lf 15906480269) (lf 1859763)) (node (lf 10671546515) (lf 1098981675319574692) (lf 16577716439) (lf 141304157634752)) (node (lf 106113677910161) (lf 4362592315) (lf 128108474179749) (lf 3309935)) (node (lf 26940786647049) (lf 5704818693) (lf 132507057823949) (lf 98967321215016))))) (node (node (node (node (node (lf 155653) (lf 116559507521576) (lf 155653) (lf 155653)) (lf 97318121824421) (lf 117111747289221) (lf 139104127590573)) (node (node (lf 112161729912964) (lf 15772319828) (lf 112161729912964) (lf 112161729912964)) (lf 16040583343) (lf 7449731143) (lf 16712114389)) (node (lf 14429708439) (lf 1499191) (lf 1761493) (lf 3195139)) (node (lf 417827) (lf 4362592287) (lf 9003074083391570215076) (lf 86871082516496))) (node (node (node (lf 2483200005) (lf 126455917625396) (lf 2483200005) (lf 2483200005)) (lf 10994736881380318609442) (lf 98531217821735768159698950) (lf 132507191861423)) (node (node (lf 7674638247921714299016) (lf 138553766936676) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 91882494649641645491191824) (lf 7583965263) (lf 17249018103)) (node (lf 1269787) (lf 4094124083) (lf 68725718605909) (lf 3227943)) (node (lf 88253503491431971867082756) (lf 864796144299327662) (lf 9076870068535266394310) (lf 10603487262))) (node (node (node (lf 1543577607) (lf 138550679928886) (lf 1543577607) (lf 1543577607)) (lf 4094009381) (lf 12175328519692063703106) (lf 141303419314353)) (node (lf 7748434236364146507923) (lf 132504104607889) (lf 5704933395) (lf 68727664902236)) (node (lf 6241624077) (lf 68723839311931) (lf 138553297944788) (lf 3309887)) (node (lf 56628003282983) (lf 106115691323553) (lf 1117024664621465828) (lf 11274616867))) (node (node (node (lf 1122313) (lf 15301640259) (lf 1122313) (lf 1122313)) (lf 1433647) (lf 7315497029) (lf 2007267)) (node (lf 954862087049461892) (lf 1482805) (lf 14832804037) (lf 9445872510601273245884)) (node (lf 4362346527) (lf 139101174472891) (lf 15504023779) (lf 3195235)) (node (lf 127005875364007) (lf 680003) (lf 62129722662957) (lf 15302156388)))) (node (node (node (node (lf 1335429) (lf 11275165736) (lf 1335429) (lf 1335429)) (lf 128104447385737) (lf 954875284410613892) (lf 1957999)) (node (node (lf 113810124972175) (lf 125358687682646) (lf 113810124972175) (lf 113810124972175)) (lf 35737416622121) (lf 14027448519) (lf 16980549813)) (node (lf 118209782145171) (lf 34088551858198) (lf 1794139) (lf 3293443)) (node (lf 1466531) (lf 34638307647519) (lf 61029808136231) (lf 98965710602256))) (node (node (node (lf 9463472261) (lf 136351522422836) (lf 9463472261) (lf 9463472261)) (lf 1925293) (lf 963883583311200390) (lf 1974385)) (node (node (lf 1204243) (lf 136354877866086) (lf 1204243) (lf 1204243)) (lf 106114751783057) (lf 7583965261) (lf 2056315)) (node (lf 102815008776339) (lf 12819341499) (lf 8389369941) (lf 3195179)) (node (lf 99517145063557) (lf 35738356260897) (lf 9076870068535266164902) (lf 100066161770526))) (node (node (node (lf 4764917767) (lf 117660629778496) (lf 4764917767) (lf 4764917767)) (lf 7315234829) (lf 1925325) (lf 9445818464107209818288)) (node (lf 46732801122323) (lf 1466419) (lf 14698586323) (lf 68726725247036)) (node (lf 1302559) (lf 35738221977645) (lf 122610177982670) (lf 3293509)) (node (lf 56628540203047) (lf 141300197728433) (lf 1925227) (lf 12214255651))) (node (node (node (lf 2751537157) (lf 1597547) (lf 2751537157) (lf 2751537157)) (lf 4228243495) (lf 15906513101) (lf 2023651)) (node (lf 47832446984211) (lf 32988906012692) (lf 47834326425623) (lf 999486)) (node (lf 4362346527) (lf 139101174472877) (lf 59930162274341) (lf 3178861)) (node (lf 8486285992611741450374) (lf 1728707) (lf 68726792429645) (lf 1335403)))) (node (node (node (node (lf 1597575) (lf 138549740404776) (lf 1597575) (lf 1597575)) (lf 1044928033423917192) (lf 5839118407) (lf 7584211023)) (node (node (lf 113811198828687) (lf 131955757547606) (lf 113811198828687) (lf 113811198828687)) (lf 62125695672361) (lf 14966972615) (lf 16712130791)) (node (lf 7896026205551422750854) (lf 855784546461073558) (lf 14967087323) (lf 3277079)) (node (lf 55528357437477) (lf 96111964126363120197550110) (lf 60480052314150) (lf 116557896908816))) (node (node (node (lf 10000375941) (lf 116560447045686) (lf 10000375941) (lf 10000375941)) (lf 1532067) (lf 5436399625) (lf 62129789829168)) (node (node (lf 5570224147) (lf 16643981419) (lf 5570224147) (lf 5570224147)) (lf 97318390276241) (lf 7583965201) (lf 1007707)) (node (lf 2214813717) (lf 12819325083) (lf 1024093) (lf 3326251)) (node (lf 125906229502117) (lf 35738289143856) (lf 128108608659625) (lf 117658348077086))) (node (node (node (lf 13355786375) (lf 15772155968) (lf 13355786375) (lf 13355786375)) (lf 15906250925) (lf 1794243) (lf 1007699)) (node (lf 46732801122309) (lf 3959873587) (lf 8043744303020015894674) (lf 141304224653501)) (node (lf 34636696870935) (lf 68723839311917) (lf 6174670880) (lf 3342663)) (node (lf 88859811120685952352403462) (lf 1153027620231151792) (lf 1007723) (lf 1597475))) (node (node (node (lf 9731907717) (lf 16643981379) (lf 9731907717) (lf 9731907717)) (lf 7449600047) (lf 13758931085) (lf 2056403)) (node (lf 47832446984199) (lf 103915996995749) (lf 5839044630) (lf 141304224686273)) (node (lf 4362346513) (lf 1135011022429913260) (lf 59380406452260) (lf 3211631)) (node (lf 26940786663461) (lf 6778626117) (lf 110016824881924623630434348) (lf 16644333688)))) (node (node (node (node (lf 1089541) (lf 13087703092) (lf 1089541) (lf 1089541)) (lf 483373) (lf 5839052807) (lf 7449731119)) (node (node (lf 2951695242168969035784) (lf 15301697636) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 62126769446953) (lf 14966972559) (lf 16577781943)) (node (lf 1319061) (lf 1107989974220062870) (lf 1810525) (lf 3227941)) (node (lf 29140078338053) (lf 106115691372703) (lf 135805324288167) (lf 15771762704))) (node (node (node (lf 13221666949) (lf 12214689846) (lf 13221666949) (lf 13221666949)) (lf 3288703013) (lf 5369282568) (lf 141303419363561)) (node (node (lf 14161191059) (lf 136355548954736) (lf 14161191059) (lf 14161191059)) (lf 132503030833297) (lf 114912791199888) (lf 16846119099)) (node (lf 6241394709) (lf 9224227824150620029082) (lf 8389369933) (lf 3277117)) (node (lf 8412490009117514285188) (lf 35738154827808) (lf 136905372803301) (lf 15771877406))) (node (node (node (lf 11208417415) (lf 14227767363) (lf 11208417415) (lf 11208417415)) (lf 12684992653) (lf 5436448837) (lf 679987)) (node (lf 12147925125) (lf 12148170899) (lf 50583239802900) (lf 9445872513900345131196)) (node (lf 8191210140627843104910) (lf 8389107765) (lf 6174670880) (lf 3260747)) (node (lf 100616656707719) (lf 1153027620096835744) (lf 2056427) (lf 14228414548))) (node (node (node (lf 756683911430455428) (lf 117661971955796) (lf 756683911430455428) (lf 756683911430455428)) (lf 12819226791) (lf 8707854109071898083468) (lf 1728691)) (node (lf 12282159251) (lf 1098981675319574676) (lf 14430036119) (lf 141304157569216)) (node (lf 12953329809) (lf 35738356211759) (lf 9003074085041039229124) (lf 3342703)) (node (lf 26391030841380) (lf 6778560517) (lf 132507057823917) (lf 100066832859176))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 117659019165736) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318121824393) (lf 125907840311429) (lf 8855504637150434525356)) (node (node (lf 87420906365063) (lf 131955623329876) (lf 87420906365063) (lf 87420906365063)) (lf 16040452239) (lf 5302181903) (lf 16712114357)) (node (lf 12282159239) (lf 34638307680279) (lf 2040023) (lf 3227907)) (node (lf 811043) (lf 34638576148511) (lf 9003074085041038983332) (lf 9663963152))) (node (node (node (lf 4630683653) (lf 12080472116) (lf 4630683653) (lf 4630683653)) (lf 1433773) (lf 127008023109831) (lf 131407143362735)) (node (node (lf 7674638256168252850316) (lf 15435915366) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751783081) (lf 7583965263) (lf 17249018101)) (node (lf 2080595987) (lf 8254890043) (lf 6241869909) (lf 3309863)) (node (lf 88255274378863047984037892) (lf 864796144299262110) (lf 9076870068535266394278) (lf 10940039198))) (node (node (node (lf 2617319431) (lf 12885450816) (lf 2617319431) (lf 2617319431)) (lf 7315234853) (lf 1695949) (lf 9445818464107210014928)) (node (lf 1220629) (lf 8855301943827497320616) (lf 6107619411) (lf 68727664902204)) (node (lf 414348759649124364) (lf 4094124085) (lf 138553297944780) (lf 3350935)) (node (lf 30239321546759) (lf 141300197744817) (lf 1117020816129425576) (lf 11275624488))) (node (node (node (lf 22541129293831) (lf 15302418532) (lf 22541129293831) (lf 22541129293831)) (lf 3288719399) (lf 7315628109) (lf 2007251)) (node (lf 1237015) (lf 33538661834773) (lf 121510330671253) (lf 8255299647)) (node (lf 270367) (lf 139100906021045) (lf 8634112179769926238370) (lf 3228003)) (node (lf 127005338427527) (lf 811075) (lf 68727060930637) (lf 15435874339)))) (node (node (node (node (lf 1597573) (lf 15771959336) (lf 1597573) (lf 1597573)) (lf 128104984289417) (lf 1026932878448541828) (lf 7584211047)) (node (node (lf 113811198713999) (lf 126458199326806) (lf 113811198713999) (lf 113811198713999)) (lf 62125695688745) (lf 14966989007) (lf 16443547861)) (node (lf 100615985488007) (lf 30239925518358) (lf 6241869907) (lf 3326211)) (node (lf 1859747) (lf 4228309039) (lf 60480052543558) (lf 100065222246416))) (node (node (node (lf 10000343173) (lf 138550545711156) (lf 10000343173) (lf 10000343173)) (lf 1433763) (lf 1035941177349128326) (lf 62129856946257)) (node (node (lf 1543675923) (lf 138553901154406) (lf 1543675923) (lf 1543675923)) (lf 132504104607919) (lf 925777) (lf 1024123)) (node (lf 120407194820755) (lf 12685107355) (lf 761941) (lf 3244331)) (node (lf 125906229469349) (lf 35738356162593) (lf 9076870067985174806694) (lf 105563719991326))) (node (node (node (lf 4765048839) (lf 125357211287616) (lf 4765048839) (lf 4765048839)) (lf 11879686309) (lf 1695939) (lf 9445818464106941382832)) (node (lf 3556941829) (lf 3691421747) (lf 14295916691) (lf 141304224768237)) (node (lf 18144022454295) (lf 4362575925) (lf 122610177917086) (lf 3342661)) (node (lf 56628540137479) (lf 141300197728417) (lf 893035) (lf 12215148598))) (node (node (node (lf 2751602697) (lf 1925315) (lf 2751602697) (lf 2751602697)) (lf 3154436111) (lf 14027432077) (lf 2023635)) (node (lf 30238650327047) (lf 29140413874196) (lf 5839142982) (lf 901182)) (node (lf 4362346513) (lf 139100905971885) (lf 59380406698052) (lf 3244397)) (node (lf 8486322021408760414342) (lf 1859779) (lf 68726792429613) (lf 1925283)))) (node (node (node (node (lf 1335443) (lf 100067638165556) (lf 1335443) (lf 1335443)) (lf 1044931881915957384) (lf 6912860231) (lf 7584210991)) (node (node (lf 927837190414786694) (lf 136353804124246) (lf 927837190414786694) (lf 927837190414786694)) (lf 35737416605713) (lf 16040714439) (lf 16712130775)) (node (lf 1237141) (lf 1107989974220161190) (lf 16846135515) (lf 3326231)) (node (lf 29139809902597) (lf 106115691405495) (lf 131407277777123) (lf 117657408552976))) (node (node (node (lf 11074117765) (lf 117659958689846) (lf 11074117765) (lf 11074117765)) (lf 1925307) (lf 5436383241) (lf 62129789599792)) (node (node (lf 3025491222364862709779) (lf 16644923512) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 132503030833321) (lf 132505178595473) (lf 1007675)) (node (lf 4093911067) (lf 16845889723) (lf 68725718556749) (lf 3178801)) (node (lf 125905692565637) (lf 35738289143840) (lf 136905372803303) (lf 125354929586206))) (node (node (node (lf 10134610055) (lf 131954281152576) (lf 10134610055) (lf 10134610055)) (lf 12684992677) (lf 1925339) (lf 1007667)) (node (lf 12147925139) (lf 3691405331) (lf 1744981) (lf 141304224522429)) (node (lf 7010483411371519295630) (lf 8389140541) (lf 753696) (lf 3162443)) (node (lf 100617059377319) (lf 1153027620231151776) (lf 1941739) (lf 1335363))) (node (node (node (lf 92918464454789) (lf 16644595832) (lf 92918464454789) (lf 92918464454789)) (lf 4058562945784431820814) (lf 15906611405) (lf 2056371)) (node (lf 10256632915856606773254) (lf 99517816152213) (lf 14967038163) (lf 141303956250817)) (node (lf 10805829777) (lf 1564735) (lf 130307497681061) (lf 3244399)) (node (lf 22542605918217) (lf 5167947781) (lf 110016824868412175078228012) (lf 16912449571)))) (node (node (node (node (lf 1409359877) (lf 116560312827956) (lf 1409359877) (lf 1409359877)) (lf 876589) (lf 6912794631) (lf 110620845065368920025317422)) (node (node (lf 97316511015049) (lf 15772450916) (lf 97316511015049) (lf 97316511015049)) (lf 62125695639569) (lf 16040714383) (lf 16577650871)) (node (lf 1220745) (lf 9076653868811560468630) (lf 6241869909) (lf 3309861)) (node (lf 55528894341157) (lf 106115691307167) (lf 128108608413863) (lf 131951059927056))) (node (node (node (lf 13221798021) (lf 15772074038) (lf 13221798021) (lf 13221798021)) (lf 4094042157) (lf 5369266184) (lf 141303419347177)) (node (node (lf 14161207443) (lf 138554572243056) (lf 14161207443) (lf 14161207443)) (lf 106114751733905) (lf 1728595) (lf 1135045110511911098)) (node (lf 6241394701) (lf 1548349) (lf 139103053766869) (lf 3309885)) (node (lf 8412526040113556504708) (lf 106115691421873) (lf 132506789388457) (lf 131951999451166))) (node (node (node (lf 13355901063) (lf 14228676692) (lf 13355901063) (lf 13355901063)) (lf 15906349229) (lf 6241787981) (lf 67076786634802)) (node (lf 14295408773) (lf 12550856883) (lf 46734747664404) (lf 9445872513900345000124)) (node (lf 8191210140627843072142) (lf 8389107757) (lf 1859683) (lf 3293515)) (node (lf 127005875314855) (lf 1597507) (lf 1941613) (lf 14362001443))) (node (node (node (lf 1155085) (lf 125358553464916) (lf 1155085) (lf 1155085)) (lf 11745419407) (lf 1695823) (lf 9224480056518695862450)) (node (lf 14429642899) (lf 1098977826827436180) (lf 122609976533143) (lf 141303889133760)) (node (lf 1335331) (lf 35738356211743) (lf 9003074085041039229092) (lf 3252619)) (node (lf 22542538801160) (lf 55531042086981) (lf 139104396091597) (lf 105564391079976))))) (node (node (node (node (node (lf 1106053) (lf 125355600674856) (lf 1106053) (lf 1106053)) (lf 128104984289447) (lf 125908377182341) (lf 9298240007368015970476)) (node (node (lf 96216999387271) (lf 136353669906516) (lf 96216999387271) (lf 96216999387271)) (lf 8781505959783715618958) (lf 7449731087) (lf 16980549861)) (node (lf 14429642887) (lf 34638307581975) (lf 2040021) (lf 3252619)) (node (lf 1351843) (lf 4228341815) (lf 1892455) (lf 10939924496))) (node (node (node (lf 4630814725) (lf 15772057652) (lf 4630814725) (lf 4630814725)) (lf 1417379) (lf 127008023044231) (lf 1080995317913600174)) (node (node (lf 7674638256168252850312) (lf 15772467302) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318524493969) (lf 663629) (lf 17249018089)) (node (lf 3959676955) (lf 8254906427) (lf 8389369947) (lf 3326247)) (node (lf 99517413531813) (lf 860289795624386718) (lf 8781695141208057757862) (lf 92369580261406))) (node (node (node (lf 4764803079) (lf 13087801408) (lf 4764803079) (lf 4764803079)) (lf 4094009357) (lf 1679555) (lf 9445818464107210014896)) (node (lf 3556941843) (lf 8855234388183685070992) (lf 5839151123) (lf 68727664771132)) (node (lf 414364153214615572) (lf 68723570860085) (lf 138553297895628) (lf 3178821)) (node (lf 56628540153895) (lf 141300197744801) (lf 1117024664621465768) (lf 12080021539))) (node (node (node (lf 1140924423) (lf 15436636262) (lf 1140924423) (lf 1140924423)) (lf 4228259887) (lf 14027432133) (lf 2007219)) (node (lf 30238650327059) (lf 33538661720085) (lf 9003002017000365523092) (lf 999534)) (node (lf 35736342749201) (lf 106115557138605) (lf 1876069) (lf 3309923)) (node (lf 127005875298439) (lf 1614019) (lf 68727060930605) (lf 15436374118)))) (node (node (node (node (lf 1204359) (lf 131952670539816) (lf 1204359) (lf 1204359)) (lf 792726454291169416) (lf 1026937276495052932) (lf 62129856897103)) (node (node (lf 96217938911367) (lf 14362173526) (lf 96217938911367) (lf 96217938911367)) (lf 62126769446959) (lf 16040730831) (lf 16443547829)) (node (lf 118209782210711) (lf 34088551759894) (lf 8255152219) (lf 3350935)) (node (lf 1351717) (lf 4228309023) (lf 60480052543526) (lf 105562780467216))) (node (node (node (lf 11074084997) (lf 105565330604086) (lf 11074084997) (lf 11074084997)) (lf 1532079) (lf 5436399685) (lf 62129722499121)) (node (node (lf 5570207763) (lf 16107044971) (lf 5570207763) (lf 5570207763)) (lf 132503030849681) (lf 663569) (lf 8389615707)) (node (lf 119859250970779) (lf 16845873339) (lf 8389369933) (lf 3260715)) (node (lf 125905424130181) (lf 35738221944865) (lf 132506789404901) (lf 13087522846))) (node (node (node (lf 10134560903) (lf 126456722931776) (lf 10134560903) (lf 10134560903)) (lf 12685025453) (lf 1794255) (lf 9445818463007429755056)) (node (lf 5704425477) (lf 3959857203) (lf 14698602707) (lf 139105067180221)) (node (lf 34636831121435) (lf 68723839311925) (lf 6241787937) (lf 3211591)) (node (lf 88858040197222780681601030) (lf 141300197630113) (lf 909419) (lf 12885426211))) (node (node (node (lf 9731907719) (lf 16107044931) (lf 9731907719) (lf 9731907719)) (lf 7449468967) (lf 14832738501) (lf 2023603)) (node (lf 47830836371463) (lf 270245118056103956) (lf 5839142934) (lf 141304224751857)) (node (lf 270353) (lf 864795044787683500) (lf 59380406698020) (lf 3309933)) (node (lf 8486322024707295297670) (lf 1613893) (lf 110016824881924623630630988) (lf 16107044899)))) (node (node (node (node (lf 1597587) (lf 105565196386356) (lf 1597587) (lf 1597587)) (lf 1044931881915941000) (lf 5302181895) (lf 7449927759)) (node (node (lf 927837191354310790) (lf 138552827412566) (lf 927837191354310790) (lf 927837191354310790)) (lf 62126769446957) (lf 13893165199) (lf 16712130743)) (node (lf 1319063) (lf 1107989974220161174) (lf 14832853147) (lf 3277083)) (node (lf 55528894308389) (lf 106115691405471) (lf 135805726957799) (lf 125353990062096))) (node (node (node (lf 13221601413) (lf 125356540198966) (lf 13221601413) (lf 13221601413)) (lf 1053944579064430754) (lf 5369282628) (lf 62129655382064)) (node (node (lf 10134659219) (lf 16912449643) (lf 10134659219) (lf 10134659219)) (lf 106114751766673) (lf 132505178579089) (lf 16980599003)) (node (lf 6241345557) (lf 12550824091) (lf 6241820749) (lf 3244337)) (node (lf 125906229436549) (lf 292768064666468384) (lf 132506789404841) (lf 126454441230366))) (node (node (node (lf 11208351879) (lf 136352327729216) (lf 11208351879) (lf 11208351879)) (lf 11611185293) (lf 1053962173398220994) (lf 811091)) (node (lf 14295408787) (lf 12282405043) (lf 51132995624981) (lf 139104127525053)) (node (lf 8191075032088930599054) (lf 4094074925) (lf 6174670880) (lf 3195211)) (node (lf 96218610196615) (lf 9445602264933595480224) (lf 1958123) (lf 1597603))) (node (node (node (lf 11342520453) (lf 16912449603) (lf 11342520453) (lf 11342520453)) (lf 11879702695) (lf 14832738445) (lf 1859795)) (node (lf 10256777031044682629126) (lf 846776247694688404) (lf 14967038151) (lf 141304157634800)) (node (lf 12953329823) (lf 35738356244535) (lf 130307766132901) (lf 3285391)) (node (lf 26940786663433) (lf 6778691653) (lf 139104396091621) (lf 16912769148)))) (node (node (node (node (lf 2483101701) (lf 117659824472116) (lf 2483101701) (lf 2483101701)) (lf 483375) (lf 47834057990151) (lf 132507192058063)) (node (node (lf 6493974569610265067656) (lf 131956697071716) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 91880723694654925561987088) (lf 1712209) (lf 1117028512710705334)) (node (lf 1319049) (lf 1531963) (lf 8389369947) (lf 3326245)) (node (lf 55528357404677) (lf 105015911309471) (lf 127008828350631) (lf 136349106503696))) (node (node (node (lf 7231862348606289805445) (lf 131953610063926) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288702989) (lf 647245) (lf 141303419347121)) (node (node (lf 12013756563) (lf 138555109113976) (lf 12013756563) (lf 12013756563)) (lf 132504104607913) (lf 5839167571) (lf 2072701)) (node (lf 6241624097) (lf 35738222026805) (lf 139103053717709) (lf 3211583)) (node (lf 1368103) (lf 106115691421857) (lf 136904835899561) (lf 136350046027806))) (node (node (node (lf 13356032135) (lf 14362001475) (lf 13356032135) (lf 13356032135)) (lf 15906218125) (lf 7315529805) (lf 2023669)) (node (lf 14295670933) (lf 12282388627) (lf 50583239688212) (lf 9445872513899808129212)) (node (lf 8191210140077751713934) (lf 95509714830349899919687724) (lf 6913040483) (lf 3342667)) (node (lf 127004935774343) (lf 565315) (lf 68727060930661) (lf 14362632278))) (node (node (node (lf 95117487743109) (lf 126458065109076) (lf 95117487743109) (lf 95117487743109)) (lf 16040452263) (lf 5436465223) (lf 16980582645)) (node (lf 10671546503) (lf 9002857884217955877012) (lf 9076798001593970114710) (lf 3162371)) (node (lf 303139) (lf 4362592311) (lf 8707908163813707907236) (lf 3187075)) (node (lf 26391030841352) (lf 97926681115943859833552900) (lf 139104396091565) (lf 11274838056))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23060b1837d0769 0xc6a461c41909d9 0xc02189c3130cde 0xc5a17bc2f70cce) (w 0x1ab4375431b85ae 0x13ba463c38f118b 0x194c26c48c9897e 0xfdc2b948cb8d86)) (q (w 0x194c37548cd8bbe 0x1b8c33086de919f 0x164432c830c8dbf 0x234620c84f28dc7) (w 0x15fe2bf86630b09 0x88c1c681c10611 0x1c1c38c872d034a 0x1437f87050e02))) (q (q (w 0x19bc33c85a48b0b 0x235630686e891a7 0x235e37586550615 0xc2a46cc65b09dd) (w 0x237607888db859a 0x6246fc4bf09b5 0x1b1a470c0d501b6 0x3fc00c48e38d5a)) (q (w 0xb7409848e581f2 0x17dc41048e785be 0x21f2474c829105a 0x23ae44288890bee) (w 0x23b6342868b117d 0x8da477c6690db1 0x13b21cbc397073a 0x1e043ab48f1897e)))) (q (q (q (w 0x23d632b857091e7 0xc5a47bc5f70af5 0x1ab437348f98d3a 0x23f600e82ec91f7) (w 0x13b447fc6530dcd 0x240e35686e89203 0x69c0d6889d046d 0xdfc3754905830e)) (q (w 0x3d2484c6ad120f 0x19bc17d490b8e22 0x243e38880f6921b 0xbb2488c2b1046d) (w 0x9b41844913859a 0xafc1ed426d84e2 0x245632a86e684e3 0x245e40180df0ff1))) (q (q (w 0x2466342867f1059 0x246e40a80df1065 0x247641580df110d 0x1b6a48fc5f70dbd) (w 0x1a2444349218cea 0x37c44249238cfe 0x1d843ae49259052 0x249e11184430e62)) (q (w 0xbea494c1db0631 0x2402495c0d905b6 0xc5a242c485090e 0xda436e448786ea) (w 0x1c3c399492d8d16 0x76c18947338446 0xc5a498c39b125f 0x19642b8493385be))))) (q (q (q (q (w 0x24de35c8236926b 0x1bb249cc2a50562 0x1c3c38a493b8c1a 0x24f612682368e2b) (w 0x21d63f988750031 0x24fe0ee869b0b55 0x85a4a0c1d50625 0x6241094943857e)) (q (w 0x177436f4945830e 0x252635986ea928f 0x252e336867b0631 0x88a4a6c6550dd5) (w 0x183431a47318e62 0x254633386d8929f 0x254e15881a7042d 0x624aac8cf09dd))) (q (q (w 0x3f43d7c7a50f5e 0x1eca4abc103020e 0x255c3ef886111ca 0x255e34e831891cb) (w 0x25660c4818b0f9a 0xbaa4adc37f0769 0x14cc363495d859a 0xdfc14d83b892bf)) (q (w 0x1b124b0c6ef1126 0xdfc18449638d5a 0x9ec13b83d092cb 0x25a6166896492cf) (w 0x124c28cc5190a95 0x19f24b5c15d02aa 0xd6c17446bb8d76 0x25be32d82ea92db)))) (q (q (q (w 0x187422188f30ee5 0x25c632a890691e7 0xe0c1dc497392ca 0x1c124bbc16b12eb) (w 0x1439689798efa 0x160412c860692f7 0x96410b497d8af6 0x19f24bfc60704a6)) (q (w 0xdb411b49818d7a 0x19ec36a84e69307 0x139a4c2c2fd05ee 0xd944c149878a36) (w 0x1d624c4c2fb1307 0x25e6221800512f2 0xba24c5c40712f9 0xb5c17e498d859a))) (q (q (w 0x26461fb84d8931f 0x15f24c9c52d0ab5 0x196418449958c02 0x26661668308932f) (w 0x15c24cdc1710771 0xccc1d1499d832e 0x1c324cfc15d02ae 0xb6c061470d8e1e)) (q (w 0x268632b856c8e1f 0x95411b49a389b2 0xc6c17e82fb073e 0xb7433e49a585ae) (w 0x26a60b88554934f 0x26ae1ba86ab0dd5 0x8da4d6c19703f5 0x1ab436149af85ba)))))) (q (q (q (q (q (w 0x26ce35b867c9363 0x26d629680d109b5 0x26de25f841109d9 0x21324dcc1970ae5) (w 0x12b42ad49bb87ee 0x19341298644937b 0x1b124dfc6450c12 0x14cc2aa49c18bce)) (q (w 0x271614d81fe9387 0x1aa24e3c4b30ab1 0x1c1400249c98d0a 0x1a042bd47058e0e) (w 0x9ec13b83d28e0f 0x273625d86449397 0xbb44e7c65b09b5 0x274e1ad86c693a3))) (q (q (w 0x275e29589d58d5a 0x191c326846b0c11 0x276e1fb843893b3 0x208235dc4cf0d75) (w 0x1ccc3bd49dd87ee 0x78c4d7831693bf 0xb5c17c49af8312 0x278e19a867c93c3)) (q (w 0x624f2c2d7104d 0x76411b49e785b6 0x27ae256843a93d3 0x27824bdc97b0445) (w 0x1cb411149ed8366 0x136c32986c28e5b 0x27c6328856c93df 0x8da3acc7590885)))) (q (q (q (w 0x6ac4f349f386c2 0x1b1a4f3c30105f6 0x27de26c89f58ca6 0x137a4fcc3f7086d) (w 0xe417d49fb8a5a 0x27fe12a82fa93fb 0x154205fc0bf05c1 0x180c2be4a018a5a)) (q (w 0x281629685549407 0x12503c52909b1 0x228a37fc7010dfe 0x1c063408919032e) (w 0x136a504c52d11bd 0x28360628a0b8a5a 0xf42507c0e509e5 0xde44ef4a1182f2))) (q (q (w 0x1b9c37582730c3a 0x284e166830c93bf 0x269e11b86cd134d 0x279a50ac4ad1125) (w 0x19fc0c481d91306 0x7a416b8988942f 0x196c18649898312 0x101c2c04a1989e2)) (q (w 0x287629988e29437 0x7f250fc54509cd 0x19543634a21832e 0x2852512c2eb1447) (w 0xe6c4b54a15884a 0x28a61658316944f 0x28ae26682df0cf9 0x1774364c6ad0d91))))) (q (q (q (q (w 0x28be1bf899a945b 0x23c440f4a318536 0x14142838411103a 0x25cc47888329467) (w 0x29c0b08960946b 0x2714031806d0f2a 0x28d44028893106a 0x212a4b0c6ef0a0a)) (q (w 0x78c4b0884911e2 0x1bc450b898904ee 0x122c2288411037e 0x2384282842b092e) (w 0x25861f4805f0312 0x225c20888f11111 0x141451989611313 0x1a4c35485071232))) (q (q (w 0x134a4b0c9190b3a 0x14b44d440c18182 0x28de0688a08942f 0x23c444b4a39912e) (w 0x28251dc67f1112 0x141451c4a3d80e6 0x269a51fc9611473 0x242be8a0309a6)) (q (w 0x1026204840b007a 0xb7400484d30cf9 0x1b3430182370372 0x222a366c57b0b02) (w 0x28dc2088a1513f2 0x28fc37784090d9a 0x11140f182e30312 0xfa421586a5089e)))) (q (q (q (w 0x7742cf850500be 0x269e2ce869312c2 0x1b3414d89ad10f9 0x1bc420488851092) (w 0x269c44488030dde 0x10ac222844f0d4a 0xfa40c481bf0a0a 0x7740f182e300be)) (q (w 0x1a4c2ce859f12c2 0x1aa42828a3a8813 0x167420886930812 0x1b36282842a8813) (w 0xfa4283840908a2 0x6fc51a440980be 0x1e405349a78822 0x269c4b48834946b))) (q (q (w 0x10244b08507037e 0x1cc04144098a0a 0x21224d3c0a7014a 0x1aa4378884b146e) (w 0x167434984090a0e 0x2222204c50512c2 0x10244b085071472 0x19fc34189888813)) (q (w 0xbaa204c5050812 0x26261ad896181a2 0x155251cc16b0aa9 0x28fe2998a3b82ca) (w 0x274a520c5df0d85 0x19f24e9c4090a56 0xccc05f86bd0182 0x2fe1f4896b02ae))))))) (q (q (q (q (q (q (w 0x30620486ad13a5 0x5840b88a271091 0x10ac24b85330aaa 0xfa428387b10a0a) (w 0x21224e9c40900be 0x125c05f817712d2 0x20cc282842b089e 0x6fc28388830f62)) (q (w 0xb8c02f83e90312 0x17c1f486cc817f 0x1a4c4e980bf0926 0x102435286bf0b3e) (w 0x141443d40bf8182 0xb844c040c18a0e 0x40c279887a85c3 0x1b3607284110f62))) (q (q (w 0xcde19c83370cf9 0xcdc0ad833113c5 0x40407c84d305c2 0x113c24b88f10f66) (w 0x1b3428281170856 0x104434981890a0e 0x1afc2cf805f07d2 0x2fc35282e30812)) (q (w 0x13f4249842a85c3 0x10aa198c05f07d2 0xb8422887bb0206 0x17c1f480bf0662) (w 0x179c1ac86c4817f 0x1bd4256888485c3 0xe0c0a888490ab2 0x23c427986ad0dd6)))) (q (q (q (w 0x141c05f84090822 0x1bd450a85508663 0x21ec2958a391096 0xfa4283842b0662) (w 0x141405f840900be 0xcc60318120817f 0x12b42a844fd81ca 0x260613e80948d9b)) (q (w 0x4c24e9c65309d9 0x28560ae815b01f2 0x7a205fc0bf1465 0x9ec1cd83c113ce) (w 0x289e02f83e90312 0x3e426983370261 0x5dc513815b02ba 0x238441a88c70f66))) (q (q (w 0x1a141f4805f0312 0x27ce1b389f2944f 0x289c16b81e305f6 0x141c2cf89b71096) (w 0x1144342818911c2 0x10ac24b8493089e 0x14141f48693017e 0xdc22cfc40900be)) (q (w 0x3c43d84a2784aa 0x259c0bb8a3389e6 0xbec16b883303d2 0x624470841113ce) (w 0x1ec2470c3e900be 0x78c41988c7142a 0xd841e683c1046e 0x21ec42488e106ce))))) (q (q (q (q (w 0x141c20481890b3e 0x124c22784510d0a 0xfa405f842b092e 0x26a205fc05f0a0a) (w 0x2fc204859f8a66 0x8941178370817f 0x279e1608a3491c3 0x134a51ac52b11c5)) (q (w 0x5bc2aa4a43817a 0x291e2998550948b 0x292e4428a49895a 0x237c526c1390aa9) (w 0x28d4295835b103e 0x111424589bf1496 0x1a04282842b08a2 0x1a4c4e485070d52))) (q (q (w 0x16842ce805f07d2 0x2fe05f84090d7e 0x15f2204c65709d9 0x1baa4dfc58108e2) (w 0x40418b4a4f8706 0x294e29c86c694a3 0xbb452ac6590add 0x296629c88de94af)) (q (w 0x9f404b4a5b81a2 0x21b4521867c812f 0x290e2ed84550bb2 0x297627886570b19) (w 0xf641ea82ab13e5 0x1b6c2bb82f894bf 0x19d412682f894c3 0x136a531c2530db6)))) (q (q (q (w 0x2240534a658a72 0x29a630686e694cf 0x29ae11282290749 0x1a4c2d885630b51) (w 0x29be14183a694db 0x27f616b89fd13c1 0x27ca538c6510d85 0x160a539c3691172)) (q (w 0x157c2c74a7587de 0xb640dd82f894ef 0x17c18c4a798452 0x63c17b4a7b80ba) (w 0x2dc01c887494fb 0x29fe16b82fb13c2 0x249a540c4950c4d 0x1642541c6170c32))) (q (q (w 0x158c2d24a858cae 0x18340e38592950f 0x2a2e306858e9513 0x18ca546c60d0b19) (w 0x19442c64a8f8c1a 0x2a4e2ee86da9523 0xf541ed82b9072d 0x2a5e4ee84dc952b)) (q (w 0x4244ac4a99897e 0x9dc08281ea92b3 0x2a6e18a83170312 0x16b254ec5df0d89) (w 0x2a863058a9f8822 0x15ca551c3751189 0x39418c4aa58bbe 0xcac5134aa7837e)))))) (q (q (q (q (q (w 0x16b2513c2fd05f6 0x9dc1ec4aa980ba 0xd9c4f983971557 0xf6c15b8396955b) (w 0x2241434aaf87aa 0x27cc55683970556 0xbea556caaf06ce 0x2a4c2b94ab18cea)) (q (w 0xc0417d818f0cea 0xe6415c82369527 0x2ace1ea83db072a 0x2ad61fb853909b1) (w 0x13c255bc1e30629 0xe5411b4ab9950a 0xb401782f69577 0x2af62fb86da805b))) (q (q (w 0x21fa55fc6db1171 0x24f2560c8850c1a 0x314532493d84f2 0xc0416c893c9587) (w 0xbe2180c3db05f6 0x10f2562c6630cf2 0x19e417e4ac78962 0x1a642d64ac98cc6)) (q (w 0x1c3638680049597 0xab41ec82830c95 0x16bc34c85a8959b 0x94c2c14acf8ac6) (w 0x2b4e036843c95a3 0xc5256ac2ad13e5 0x224256bc3991556 0x2b6607281091192)))) (q (q (q (w 0x27ca56dc1e70631 0x2b761ed83d90732 0xbf256fc32b0749 0xc52570c68f036e) (w 0x9ec18c4ae384fe 0x253a572c2d70636 0x1a6c55b494f8962 0x2ba634d831a95cf)) (q (w 0x2b7e18d8ae515bd 0x44a4ffc9ff05f9 0xc4a575c009000e 0x2bbe0df8aed86ea) (w 0x19f253ec33d14f9 0xd5451a4af1865e 0x2bd613b831295e7 0x106457bc55f0b21))) (q (q (w 0x293e3568a4e95f3 0xbec57289a515bd 0xa7445e4adf85ae 0x15c04f4afb8f42) (w 0xc0c4ac4afd80a2 0xdac1b1823695ff 0xe6457a83d89603 0x2c0e1cd831295eb)) (q (w 0x22b2582c3551085 0x3c44214b0786aa 0x2b545594b098f82 0x19c42c14ad595ba) (w 0x1b6a585c6d915bb 0xbec18086750baa 0x228a180c36907aa 0xb6c0894b0d87ee))))) (q (q (q (q (w 0x95c0dd4b0f85ae 0x15c04b4b11806a 0x260602b8980812f 0x7b2588c1871621) (w 0x176c35e41ed8312 0x18a62eb86288d7b 0x10b2214c3e90851 0xfb42b2442d87d2)) (q (w 0x10ae1f4842a8acb 0x102a269c3eb09a5 0xf9c206440b87ce 0x103e1f3840e881b) (w 0x7ba0f4c18903d1 0x6240f541ef8312 0x189e2eb862683d7 0x181a302c5d50c09))) (q (q (w 0x175430446078baa 0x6ee0c381ba8c13 0x6f20dcc1870371 0x1a144f041bd830e) (w 0x2c5634b831a9627 0x263a380c67f0e01 0x1a5c4e4498f8d0a 0x24f60c3893c962f)) (q (w 0x17ba540c5d71501 0x17342fa45ef8b9a 0x17ce2e685f28beb 0x73a2f8c5cd0be1) (w 0x6040e941cf8302 0x7460c081d083a7 0x108a1ffc3df07fd 0x5fc0d1442387c2)))) (q (q (q (w 0x18762e7861c8347 0x6922b0c5d10ac1 0x43449841a582fe 0x24c63438994821b) (w 0x29424cac6871405 0x1a3450d4a038d2e 0x29463438b0a9437 0x2612531c36d14c5)) (q (w 0x1a6c4d749858d16 0x25fe2ea897e935f 0x2aba53cc23314f1 0x1a344c54aaf82f2) (w 0x2a0e2e78a829317 0x2692556c1791559 0x1a2c54949a595ca 0x16160bf85849527))) (q (q (w 0x12385c70b0009 0x1c2400247038e06 0x1c263948222800b 0x88a394c72b0445) (w 0x1d5422142238e5e 0x1cbe3ab84428e57 0x110a3aac75b0885 0x1d7c22147578eba)) (q (w 0x1d6e3b285608887 0x15823aec7690ac1 0x1d9c2b0475f8ec6 0x1c263bf87088ac3) (w 0x1c0a395c77f0e55 0x1e0439447038f02 0x1cbe3c0872e8e53 0x1c6a3afc7810ebd)))))))) (q (q (q (q (q (q (q (w 0x1df4391471b8efa 0x1d263be87488e47 0x1d6a3a8c77d0ea1 0x1ddc002475b8efa) (w 0x88e3bb8222800b 0x1d2a3aac7770ea9 0x1d84385474b8ec2 0x1d5e3b087568e17)) (q (w 0x1c9a38fc7450e3d 0x1d1439c47278e8a 0x1d1643680188e73 0x62226c44d0031) (w 0xf9c00c43eb87d6 0x1d863e9801887cf 0x623b1c86b0031 0xfa400c43dd87ba))) (q (q (w 0xfb61f6801887d3 0x62223c4470031 0x200400c445388a6 0x1d9e43280188ecb) (w 0x623b4c85d0031 0x21e400c4777908e 0x1dfe43880188efb 0x623c0c8610031)) (q (w 0x219c00c47d39062 0x206e40d80189003 0x115a00cc7910031 0x1f5c22b4017802e) (w 0x3600684568f23 0x1e42009c01308ad 0x1fb43a244578fda 0x15960c685648e8b)))) (q (q (q (w 0x1d8a3b0c17d0ec1 0x1f541ee47638fd6 0xfb60c683ec87bb 0x1d723c8c68513f9) (w 0x6142b0475d830a 0x1d7e0c2875e8ac3 0x1d923adc1850eb5 0x1f8c3b347658f8a)) (q (w 0x1da63ed87688ecf 0x1df23bbc7d10eed 0x1fc43bf477d8fee 0x1e063ef87808eff) (w 0x20023e9c7cd0fa5 0x1f2440d47d78fce 0x663c380189003 0xc4a3c3c68b14c5))) (q (q (w 0x65c52b481b935e 0x41407d87769063 0x65c49a82e8908f 0xb44167897a90bb) (w 0xbc4175819510c3 0x27fc01781ba90cb 0x5c43a486785fa 0x21ae45a800d0026)) (q (w 0x21b608280fb07cd 0x21c608280fb10e9 0xba243cc06d0401 0x3c418549af94aa) (w 0x1a6c2d449fd86fa 0xdba531c1dd14af 0x1b6432786b9056a 0x16f434385f70dbe))))) (q (q (q (q (w 0x181412e86dc9617 0x2c6e13c82c89633 0xbf246ec38f11b9 0xed258ec1ad05b6) (w 0xd341dd4b1f8706 0x2c8e1a68b1e9643 0x1c12592c4191045 0x13bc27984c70836)) (q (w 0x20a43068822964f 0x2cae0d582fc9653 0x76c1f54b2d85ae 0x2c6436c4b2f9296) (w 0x41407d88009633 0x2cce25886369663 0xba259ac1dd0b49 0xadc55d4b37832e))) (q (q (w 0x2aee1ed83d50556 0x139a59cc39907b1 0x195459b4b3b87de 0x2bf418c4b3d953a) (w 0x1ba259fc69d0222 0xa0404f4b418c16 0xe417c4b4384f2 0x29e653c82d9168b)) (q (w 0xf543c38279046e 0x15ba5a3c30107b6 0x13044bc4a7194e2 0x12b421e49798986) (w 0xbdc0c785709693 0x137c26c80c50cae 0x2d3612c86049697 0x1b7417c8b4f88ea)))) (q (q (q (w 0x2d46334866f0db6 0x1b7c36e8253126d 0x70c0e4897a926f 0xda43458b4696a7) (w 0xe412c81ba968f 0x1b7433a82f905f6 0xea437e4b558dbe 0xb6453c82fa96af)) (q (w 0xadc155823694f3 0x2d6e1ba83d096b3 0x163a5aec38f0f61 0x2d7e2af860d038e) (w 0x2d8625284ab0885 0x29da5b1c6750dc1 0xa6c1dd4b65838e 0x17342e7863296cf))) (q (q (w 0x6040bf81fa96d3 0x22d45ac879e96d7 0x1dbc2fa4b6d8fe6 0xe6c18b4b6f8eae) (w 0x2dc634e82d7021e 0x15525b9c51d09b1 0x146c4a34b758a3a 0x2de635c86dc96ef)) (q (w 0x15525bdc08b0149 0x2dfe5b08b7d8a42 0x20a5c0c24d0375 0xfbc2b94b8388e6) (w 0x11c401e840c970b 0x2e261c786ec970f 0x1dda546c55f1519 0x2e2e0068013002e)))))) (q (q (q (q (q (w 0xc325c6c6550611 0x146c26d4b8f838a 0xe243754b918dc2 0x6142b787e09727) (w 0x1ab454e4b9582fe 0x2e661ba83d6972f 0xd245cdc6b10d8d 0x2e7e2ef89b0973b)) (q (w 0x2e8613382690dd1 0x2e8e1f183df09b1 0x2e9613382690dd9 0x2e9e395876b0be5) (w 0x2ea62e6824108be 0x2e825d3c5cd174d 0x2e361338265171a 0x1cd25d5c61d0dcd))) (q (q (w 0x17ca151c2a30e12 0xb5c17d4bad8482 0x2ec62e8856e975f 0x16425d9c61d0dd1) (w 0x99c1844bb58cb2 0x6040bf81fc976f 0x17ac1fe89a29773 0x2eee025859087fb)) (q (w 0x2ef6134826514ed 0x2eba5dfc55f0add 0x2eea5e0c68b06d2 0x157c2b64bbb8092) (w 0x1a2c4c182fe9787 0x2f1e2508758978b 0x2f26345836913c1 0x210c41786f3107d)))) (q (q (q (w 0x118423285729797 0x21bc3798844979b 0x19d436e4bcf90ee 0x1ccc3b84bd185fe) (w 0x1b9a5d6c5cd175a 0x1baa5e9c5d30b9e 0x2f5e1bc8bd58d6a 0x22225e8c68b17a1)) (q (w 0x157c5dd4bd98d22 0x2f7619e83b497b7 0x15645efc4810dcd 0x2ec62e68bb097c3) (w 0xf9a5f1c4a10875 0x17fc0dd4be5807a 0x2fa601181fc97cf 0x3400b80130ecd))) (q (q (w 0x2f663458bd897d7 0x29ca5f6c69d0635 0x1baa539c3690fee 0x61c5f24bef86ea) (w 0x2e2e4298b8a97cb 0x238a5f8c18f0ae5 0x117c4d14bf3867a 0xb0c3c64bf588b6)) (q (w 0x1dd430e4bf7907e 0x2fee15d864a97f3 0x2fea5fec6b50dd1 0x6fc18e4bff8c16) (w 0x232a601c0e51803 0x17c2602c45b08be 0x1872603c7570ede 0x1d443ac477b8ef6))))) (q (q (q (q (w 0x1abc3634c098846 0xa2c14887309817 0x18840f185a4981b 0x340098780981f) (w 0x221a608c891002e 0x2f5c4934c138a5a 0x305e26084d8982b 0x1b9a4b8c9710615)) (q (w 0x14cc45f4c198c16 0x30761978a789837 0x1b6a60fc44f0a89 0x17fc36d4c218d72) (w 0x2dca611c2371306 0x122c25c4b738982 0x297c14189f2984b 0x2ab60bc8aaf155a))) (q (q (w 0x8da613c52b0aa9 0x1562614c2b9055a 0x61c17c4c2b895e 0x12bc3c94c2d8316) (w 0x39420884fe985f 0x30ce29588429863 0x2d3e33a8b4f0db5 0x2d2c61ac33d13ed)) (q (w 0x14ac2ef89a2986f 0x1ec455687929873 0x1e6a61dc7db1106 0x4c3bf4c3d8586) (w 0x25c261fc8b1002e 0x9fc0f4497186fe 0x1592620c5a90b46 0xe0c37645658bb2)))) (q (q (q (w 0x2d165a282fa9887 0x292622c1c703f5 0x31261578c478112 0xbfa625c3a1156d) (w 0x139417f4c4d85b6 0x2d145f382f889cb 0x2f9e334866f0db6 0x68a627c48f0c4d)) (q (w 0x17ac2b6471f8e3e 0x2e8c42d4c5187e6 0x314e39181d09747 0xdec62ac1cb0611) (w 0x31660e6830c98af 0x316e240847f0b19 0x29262ec411086d 0xc52015c0a70056))) (q (q (w 0x9140d14c5f83aa 0x318e1a786c498c3 0x150a632c3350d79 0x7422a1c5470892) (w 0x394189454781e6 0xcc23b808298cf 0x94605080a704a2 0xc02634c5df0c65)) (q (w 0x17dc36c43018d16 0x2c046148b3898d7 0x30da559cab306c6 0x1a6c56d4c3787ee) (w 0x31be2ee856c98db 0x7aa4eac53313a9 0x31c602f827f0b42 0x1562559c6f31565))))))) (q (q (q (q (q (q (w 0x12cc2ad4c73895a 0x15f419e8a2c98eb 0x2b840db867905ee 0x2d42516c0db0d1e) (w 0x15e40dd4b5197ce 0x2b242c04be7807a 0x31e64ff81ba98ef 0x94c3704c7b85fa)) (q (w 0x185435a892698fb 0x13b437686eb0906 0x320626584e698ff 0x230a641c69105f5) (w 0xc4c0df8a85950a 0x2314468837501ca 0x6cc2be4c858832 0x1a4c3544c878bf6))) (q (q (w 0x1a4c2da86a89913 0x168c05f85a49917 0x32360b58558817f 0x1aa2647c5630af9) (w 0x158c3834c918b76 0x9dc04f4c938b62 0x2b8a64ac1e90112 0x79c5364ae38506)) (q (w 0x32463778c90992f 0x18da64cc05b03d5 0x6fc1894c9b895a 0x327e28d8554993b) (w 0x1a4c2d88563017d 0x1a4c2d886a89943 0x329630986e69947 0x184c20984850911)))) (q (q (q (w 0x17dc4778c90890b 0x1c6c3ac44898d02 0x329e1fb857091df 0x32a60bc8b5907a1) (w 0x24f20afc13102bd 0x1372655c9e1072a 0xfdc26f49a19342 0x6040c18308995b)) (q (w 0x32c61bf830a995f 0x197259ec34f1679 0xb6c5f24cb38d5a 0x32d627382f705f6) (w 0x328265bc2cd0cb9 0xa140ae4cb98c16 0x32f60b489c69977 0x2e8a65fc33d1439))) (q (q (w 0x256a5d1c85b0a5a 0x330e1a68cc182e2 0x13b2662c1ad05ed 0x10da663c3e307c2) (w 0x80c2d24cc9893e 0x33363478b1c9997 0x333e1f283df1339 0x482668c36b0db5)) (q (w 0x33560ba8cd380f2 0xbea66bc2990771 0xdfc46a4cd98d0a 0x3376296899099b7) (w 0xdf61be816b0771 0x160266fc5f70af9 0x24c64988ce18816 0x8524b9c1c712e5))))) (q (q (q (q (w 0xd341754ce380e2 0x339e1cb83d099cb 0x146c674c1610aa9 0x33b624f855099d7) (w 0x31aa677c16d0771 0xafc3274c6b8d0e 0x84413d83d899e3 0x30862fb8c2099e7)) (q (w 0x2af267ac5630b01 0xdfc1d94abd8d0e 0x27061a989c099ef 0x18d267cc2cd1961) (w 0x9743034cfb8962 0x33fe14d863499fb 0x1712680c1711641 0x5c41da4d0383e2))) (q (q (w 0x217c2818ba29a0b 0x1a046484ba3998e 0x341e0b08a049923 0x23da684c1730775) (w 0x1a7418e48f78d0e 0x19fc37786a89a17 0x343e289854c9a1b 0xbf2688c1dd0631)) (q (w 0xeca689c0df0d22 0x2c8a68ac3750512 0x37c5e04b2382c6 0x34662da8d0c9a2f) (w 0x346e16b868f05f9 0x1a3c0d680d505f9 0x347e39181d29a3b 0x346a690c2570371)))) (q (q (q (w 0x23641864d23835a 0x3400b87689a4b 0x1da2693c8830026 0xbe2694c0d501b6) (w 0x2442695c1ad05b2 0xaa410a4911854a 0x1a6c18a4d2d83b2 0x34c625f84f09a5f)) (q (w 0x16942d386990855 0xe1c1c689269a67 0x34de01e81b89a6b 0x16342c8826f039d) (w 0x34ee2b18a629a73 0x34f606580d30e19 0x1c3a4fbc52b13ed 0x4c206cc4cd01b2))) (q (q (w 0xcac11b4d3f8666 0x22c40068c3e9a83 0x218643082ea987f 0xc020abcd3f02ad) (w 0xd6c4af4d3f8de2 0x350e1ac86c692bf 0x351625781690ab1 0x34ea6a3c0db13fd)) (q (w 0x2e3c0d24d3b8b66 0x1cb4385871b01e6 0x9143654d498e62 0x13c26a5c35905d2) (w 0x3536079830d009a 0x25526a7c2db0ec1 0x10642c84d5186fe 0x35560ba81209aa7)))))) (q (q (q (q (q (w 0x1c403b8b1d0ec1 0x60c0c0830c963b 0x35660b58c269aaf 0x1d826adc38312a9) (w 0x36c5704d5d81f6 0x41407d876115c3 0xe6462f4d5f85ae 0x2e562ef8b9498bf)) (q (w 0x354e0c281811aa5 0x1f826b0c41911e1 0x2a2c3f24b95972a 0x1a74551831a9517) (w 0x1ab432e84bf0fba 0x358e6af8183030a 0xcf4273851b11c5 0x344c17d85791acb))) (q (q (w 0x1a3c6b187d901be 0x1ab432e84bd05ae 0xbea2bcc183030a 0x358e34880df1aca) (w 0x358c6b2c3f70fb1 0x15e43f0857107de 0x5fc0c1865d097a 0x15e635682d7030a)) (q (w 0x2cae34880e11655 0x1d82494c1111251 0x347418c80db03b6 0x359e16b8d5f1a46) (w 0x35a60c2817f194d 0x1f846b48d170fb1 0x15e43fa8bc9035a 0x1f6428187dc9ad7)))) (q (q (q (w 0x1f843f28d691aa6 0x1fba6b6c5bd0b6e 0x1f3c0b88d6d18e6 0x3144fd4d6b9ad6) (w 0x10c43ee869d15be 0x16bc3f285911aa6 0x6143f4817d1abe 0xea42bc87f50d16)) (q (w 0x1fbc0bf818103fa 0x35ac3e18b6b0536 0x27ec6b487e093f7 0x2fb41ba88ce93f7) (w 0x41446f84db0fba 0x35406d87610a5a 0x27ec3e78bc1018a 0x2b7a4fdc5790fea))) (q (q (w 0x1e8c27381010cda 0xed42aa83830a36 0x27fc0b8833d17ce 0x37c68987cf05f6) (w 0x5f44fd87d91a2e 0x1fd434582d70fd2 0x2daa2bccd6b0af2 0x60454549fb853a)) (q (w 0x58c58f4a8b830a 0x2f9e0828d5c82c7 0x1f9434e8d530fb9 0x23243ec4d538d36) (w 0x4245f387dd1656 0x35025f3c2d701ca 0x1dc17b8217049e 0x35063f4817d0356))))) (q (q (q (q (w 0x1fd46aec539186d 0x344c17e87d90d16 0x354c6b387e105ae 0x2b7c33280c29acf) (w 0x69c11b83950666 0x5f46a087611ace 0xc6c57285790fd2 0xb5c5f3831903b6)) (q (w 0x36c3b040c39aa6 0x76c061833381aa 0xb5c6a98be70632 0x15e62ef8a708187) (w 0x1f643fa84bf1965 0x6140c186910d16 0x32ce1ba895497cf 0x78c3f2818115f1))) (q (q (w 0x357c3f08cb3062a 0x2b9407281090fba 0x2a1a659cd5305ae 0x14b451d4a8783c6) (w 0x357e21884de9a83 0x1f643f285910a5a 0x31419980df03ce 0x5fc0c081fd030a)) (q (w 0xb5c18c80c30f86 0xbec34587f49acf 0x1f3c1da833d06aa 0x1e126b5c16102f6) (w 0x359c0908d6b00da 0x18c16b831b06ea 0x1f0c0bf818103fa 0x2eba061cd530186)))) (q (q (q (w 0x356c3e789f317ce 0x4243d183330fba 0x30c0728101020a 0x30e65987e902fa) (w 0x259247fc8ff09dd 0xbf25f3c1830302 0x5dc1ea4cb38cf6 0x359e5f387ce9aa7)) (q (w 0x24441e98375195d 0x1a2c3f4817d1a56 0x35ae1b480c30f96 0x17741e989390db5) (w 0x1f84657856f06ea 0x5fc3f4817d1ad6 0x30c3e5868b030a 0xa241e9493986d2))) (q (q (w 0x1f0c6578b6b06ea 0x30c3e583691272 0x24e606187cb1ace 0x10da6b3c33d0dc1) (w 0x2f9c3e54d6b88c6 0x146c2a84d6d8186 0x271a6b8c6e11adf 0xaf43c28d7382de)) (q (w 0x1fbc1b4817707a2 0x28426bac9390de6 0x27ec5b587850512 0xe3c3d18d750f86) (w 0x1fbc1b48caf06ea 0x1f2c5f387cf0de6 0x102a49cc9390186 0x159c5ca49fb88e2))))))))) (q (q (q (q (q (q (q (q (w 0x28463f089390fea 0x48403b80710ec1 0x4840bd87848ec3 0x2ee4072806300da) (w 0x1f3c0c18181061a 0x1e1606187cb1ada 0x14e426f84350aa1 0x2ee406280df0fb2)) (q (w 0x2dae49c87f50f0a 0x16043f785f90815 0x6b451684ad0afa 0x154434785b30ac6) (w 0x1f646b4852b0fc2 0x1f0c28189390fea 0xccc58e4a2d96d6 0x27cc69582368667))) (q (q (w 0xafc2fd821103b2 0x35b43e787e902fa 0x158c34781ad0afa 0xb46a74b6b8b66) (w 0x77c0ec89f305f2 0x1fa40be8211042e 0x156a5cacd6d0f9e 0x13346b14be7895e)) (q (w 0x37c5ca876105e6 0x1f641f783d10d22 0x35a42b8817706ea 0x39407887a3195e) (w 0x16dc5b587e11aae 0x1f2c0c2817f057e 0x1f3c49c87f50186 0x30e51687dd1ada)))) (q (q (q (w 0x31406f8a590fb1 0x24e43fa87850ec3 0x1fd23d1ca2d0fba 0x1f0a3b0c9390ec2) (w 0x25fa061c0c30f46 0x15f42c08b1d08e2 0x1f0c2d981ad0ec2 0x284434785630f46)) (q (w 0x1f7449c80c30fde 0x5dc67340c3945a 0x1a3c1b08d2a8ec3 0x1f2e0618a8a8f47) (w 0x85c34780710665 0x24443e587ef0b7a 0x1fa40be81ad0f46 0x357a0becd6d0f9e))) (q (q (w 0x31406f87d90a72 0x6045dc85910f0a 0x1f0c49c87f5030a 0x5f606187e502fa) (w 0x3592199c4c10cb9 0x6140bf85710a06 0x1f720bec17d0fc2 0x1f942c8817d0832)) (q (w 0x30e0c281810186 0x5f62d284950855 0x251a0c0c0710241 0x3441764185867a) (w 0x1f0e34b86a88f0b 0x299a3e5c17b07b1 0x50452642a7854e 0x5fc0c182e905da))))) (q (q (q (q (w 0x274a061c0c30f8e 0x60e5f0817f88fe 0x15623e3c69b150d 0x2a8447f47cf893e) (w 0xc54072867909e6 0x258a3ecc69b0626 0x2dda3eec5df069e 0xf420547e1867a)) (q (w 0x1fa62688b2e8fcb 0x15823f7c2890c8d 0xf943ad456187ca 0x1d761f2875c8eb7) (w 0x34a21f2c3e50ebd 0x1a4c05f475f81be 0x1fd634d8c4a817f 0x122249cc6871841))) (q (q (w 0x1a7449444898dde 0x251e2db8d2c9253 0x24324e9c68f1a55 0x18bc5d4490d8cbe) (w 0xff629a83fc8c5f 0x2d42508c5cd16dd 0x1a2c5aa4a2d8cbe 0x2a1e3488cb4949b)) (q (w 0x308a545c2a519e5 0x111460f4aa18d16 0x169c33585aa963b 0x16ae16d8d1c8b4f) (w 0x30125a8c45d17e9 0x128c24245358a6a 0x128e0cb8912890b 0x2d5628e85290885)))) (q (q (q (w 0x26e25b5c55f1339 0x1f8642e89910fc2 0xc840568bbb12f5 0x7ec17682e904ce) (w 0x71c1668999061a 0x8f4174497b8186 0x71c166897b03f6 0x173c5d182cd11fa)) (q (w 0x157c0e381fd16ca 0x1c343ae865c91fb 0x106c20c80eb060a 0x2e8c27684ef118a) (w 0xfdc1fc83058186 0x25ee25f84d9097e 0x26425b2c1a105d9 0x71c1864b6f897e))) (q (q (w 0x2e562e08d0c96ef 0x212a5d4c5650cf9 0x14b45b78bb98a0a 0x2fd62dd884d1092) (w 0x2fd2602c4710dbd 0x11bc3f24bf58a0e 0x12242bd857d183f 0x35844244c218bee)) (q (w 0x1a4c2838c23909e 0x2fd428286a91096 0x1f0a5fac6ef0cfe 0xc8c1844c4b8b82) (w 0x265c2c743238642 0xfaa4cbc26904ce 0x19ec017886700e2 0x10642c64caf830e)))))) (q (q (q (q (q (w 0x2cea673c55f196b 0x33ce2768437097a 0x1b7a5f5c89d17d5 0x136a686c5ff06da) (w 0x1140e74d1d8cae 0x1c40ed82129a53 0xfcc2f0856c9a57 0xb541864d2d8cae)) (q (w 0x31e46894d4f81d6 0x20263cc0df0d22 0xfe271803f08ee 0x10da040c9c3112d) (w 0x270c4564d578832 0x192c24f80811aae 0x355e0ec827f0b86 0x1e6c6afc53317cd))) (q (q (w 0x18246ab89f314e6 0x139c1f784070806 0xf341078217007e 0x1a440b0817b0792) (w 0xda41b380770016 0x19ec06f81ab05ee 0xfe28385031656 0xafc3cd8d731161)) (q (w 0xf64201c2bd1222 0x355e46888ac8c13 0x16dc50e8d65912e 0x18241e582170dee) (w 0xda419e81ab0016 0x287445c4d6981ca 0x35d619e83971adb 0x27cc488827f041d)))) (q (q (q (w 0xb646b44d778bae 0x2cac16b8aeb1aea 0x6ac17b836706d2 0x141c01f81210016) (w 0xfe06f80770a06 0x111c22983e7143d 0x84c15f85c295d7 0x16c02e85ad041e)) (q (w 0x19ec16d8d7715d6 0xbf4564866f0316 0x35a61b083690d22 0x14546bac40d09cd) (w 0xda434886bd0892 0x1a7c33e451586c2 0x35e634885b70a2a 0x1f046bdc16518e5))) (q (q (w 0x35fe4628d7d917a 0x1bdc1ec8d8186ea 0xbcc1b482091af2 0x1eec65e88b09af3) (w 0xaf448882bf0f36 0xa1a6c1c18706c2 0x27cc4a385951b02 0x338c6bc85d90aca)) (q (w 0x41402d80551b06 0x45c1b4850301fe 0x141c08c8d69030e 0x15e202ac0df007e) (w 0x28fc3da87bd0a66 0x1a7c5d445799afa 0x145465f8a73128e 0x2bac07d80f90af2))))) (q (q (q (q (w 0xda4281869100aa 0x35a4179818f030e 0x37c01f85070232 0x16dc65f8d6480ab) (w 0x16c2bc8d8319c6 0x15426683eb01fe 0x37c6b48187031e 0xda42838503007e)) (q (w 0x229a02ac11901ca 0x16b4488889111a2 0x2bac02d805d041e 0x19bc0c5867b1aee) (w 0x16ac0d682fd1592 0x1a44072811900aa 0xda4281803f01be 0x270c539405586c2))) (q (q (w 0x5841e4820f03ae 0x19ec57580710242 0x16ac0d682fd0316 0xda401f80df0d22) (w 0x12ec325451580aa 0x27cc22584510baa 0x85c0ef81d70b86 0x5ec1e483cd041e)) (q (w 0x2bac03881211aee 0xbf40c5867b05b6 0x141c01f80df0d22 0x35b21e6c36106d2) (w 0x355a25dc369067a 0x16561b489c31612 0xa1c04080590b5a 0x10a234fc1d706d2)))) (q (q (q (w 0xa140308599092a 0x2cbc0eb8ce30d3e 0x1666336867707d6 0xc4c1b485950101) (w 0x251c2bc408183ae 0x1a442cc8aeb0102 0x27cc0c783690a06 0xd8401f84bb1222)) (q (w 0x58428a83cd030e 0x15409083bf02ee 0x145c6ba408181be 0x133406c812f0892) (w 0x4840bb8081025f 0xd8401f80df0d22 0x4ba040c51500aa 0x32bc575412f8d22))) (q (q (w 0x145e0c380df0d22 0x1e722bcc40d143d 0x16662568595895e 0xda437b46778ab6) (w 0x19242a58cba8d3f 0x11d4234869f143f 0x1e8234fc44507b2 0x287c37b4b098a66)) (q (w 0x1a7c273847108ce 0xe5c1ec8579088a 0x133406c812f025a 0x47c10580710a2e) (w 0x12ec4f989110102 0x15428a83cd030e 0x1a441b3836906c2 0x141c281803f01be))))))) (q (q (q (q (q (q (w 0xe5c0b487ae80ab 0x146c1e880190cee 0x854543811f00f2 0xb6c33d8c2d19c6) (w 0xbdc0d3869105f6 0x206152823101be 0x5ec543851b0ced 0x19ec4b381d702c2)) (q (w 0x36634880df05f6 0xf4408982831551 0x1b8437b41138242 0x146c273840d08e2) (w 0x1d8408981610aaa 0x364040820b0b86 0x140c01f8231054a 0x2ebc6168cc50a0e))) (q (q (w 0x19ec33c86750cde 0x69c34882fb05b6 0x20606f805505ee 0x10342568d6f09cd) (w 0x20411b844b1162 0x19ec6168cc5007e 0xbdc0d382fb05b2 0x20634880df00aa)) (q (w 0x1e6c45885df1665 0xaf448888b9120a 0xf6c1808289054a 0x1b6c2bc40d985ee) (w 0x44e22584550baa 0x155428d892d1afd 0x44c48883d306ea 0xfc06c816102ee)))) (q (q (q (w 0x19ec33a8c2d198a 0x37c02a82fb05b2 0x44a040c0810d22 0x19ec33a8cc5007e) (w 0x36634880df05f6 0x139c06c86f30a89 0xfc2258455081a 0x15417d867b198a)) (q (w 0x366040869101be 0x1e44f386410429 0xdd44628d648227 0x5a42aa412f87a2) (w 0x146c46287c10f42 0x19ec662840d09ce 0x1bcc34880df05f6 0x5a615f83d106ea))) (q (q (w 0x251c09080e5025d 0x44c0b4844700e2 0x30b41e889670502 0x1a4406f82fb05b6) (w 0x44e28186f3057e 0x5ec2aa8c2b1611 0xfc379811302c2 0x1d8417d82d9046e)) (q (w 0x69c04082bf01b2 0x1a4461680df05ee 0x113c2bc411380aa 0x2bac0308429088a) (w 0x4be5f3879e80c3 0x251c0308c9f1259 0x58408b811f0502 0x44c13883d31396))))) (q (q (q (q (w 0x20415f80d9046e 0x19ec16d82d9034e 0xbec61682f70cea 0x37c3488055198a) (w 0x255201fc503007e 0xc4a02ac0f1071e 0x1861cc81d5022e 0x2060b2816f0f05)) (q (w 0x366333865f1a21 0x15c42b682450be5 0x5c00c41138cae 0x5a63cd8013001a) (w 0x18d2105c50d0aa1 0x2842138c26504de 0xa9631886350482 0xc2c184804901ed))) (q (q (w 0x10a635986e6879b 0x12ee2ac845d0aa9 0x2a0a28ac0c313bd 0x30c43245178186) (w 0x15e60618b528a8b 0x12320c0c30dfd 0x30c38140058186 0x1bfe06189788d3f)) (q (w 0x1c12381c0c30e19 0x30c38547058186 0x1c3606187308e17 0x1cb2398c0c30e65) (w 0x30c384472d8186 0x1ca606187288e13 0x2c9a111c0c30445 0x30c60a47338186)))) (q (q (q (w 0x2446061892690cb 0xa8a493c0c31819 0x30c5d642a38186 0x259e0618c7e928f) (w 0x21824bcc0c31a69 0x30c69e48618186 0x30e0618d489397 0x238a4efc4a11221)) (q (w 0x140c44a4a1f869e 0x141c4424a838a0e 0x2bae3778c4a9553 0x2c26385872503a1) (w 0x2eec3858725039d 0x10742c84b27815a 0x18743828774965f 0x230c27684830836))) (q (q (w 0x2d4e14a89109667 0xc625d4c0ef09dd 0x16cc2d24bad91a6 0x83a606c56303ba) (w 0x12bc3d04c1580f2 0x694385871c9897 0x1cb439181ce98ff 0x2bae33f8aea995f)) (q (w 0x110a65dc4ad0c69 0xddc4934ce38e06 0x163a1bbc3b50776 0x301269ac30d0cb2) (w 0x1adc2a04c0588de 0xbb269ec6db0dbe 0xbc1084d49832e 0x19d44a84d57842a)))))) (q (q (q (q (q (w 0x27a60c489e892a3 0xba4175802318fd 0x97412983d698ff 0x359620984ec84a7) (w 0xba2485c69f1215 0x9a430e4d69833a 0x25861a689609adb 0x34426bac3f119c5)) (q (w 0x3842734d118d36 0x14e436140e18d22 0x35e606884de9aef 0x16b26bec1dd0b59) (w 0x1a1c36d4d7f83d2 0x15f26c0c5d50bb6 0x1754225857b0fca 0x14ac2a84d838bb2))) (q (q (w 0x361e0df85a49b0b 0x22e26c4c69b1819 0x175428d852b0dbe 0x1e6c16188b09b17) (w 0x176c34486da9b1b 0x14c2154d8f8baa 0x364e2bf889c9b23 0x2cd262ec3ef18b9)) (q (w 0xfdc6bc4b358d36 0x146c4418beb1b2b 0x1b7c36d86891b02 0x1154228844b0bb6) (w 0x365e1de83c50baa 0x7d409080c51225 0xb34185899901ca 0x65c1004d9980c6)))) (q (q (q (w 0x367655188b89b37 0x138433e4d979b2e 0x176c16b8baf0d36 0xc2a6cfc6910bb2) (w 0x63c165820109fa 0xfc17b82fb101a 0x1a441e1828901be 0x209c6cf883d06ea)) (q (w 0x332a6cfc3bd1b2e 0x8262ec85d70412 0x175c2d2805f0b45 0x29ec2d64ccb8bb2) (w 0x36862ec85d703ce 0x1a2c0628a651171 0x196c0c782f905ee 0x81c406830903f6))) (q (q (w 0x20f44138289037e 0x1a2c52c88b89b47 0x134c090867d018a 0x109c029805d1122) (w 0x332c6d08da30b5a 0x11542eb85db001e 0x220c41383750bb2 0x19f405d87449b47)) (q (w 0x17642ed8b4505f6 0x369e0628a589b4b 0x1a2c6d4c8c51171 0xf0c1ba8da31b4a) (w 0x367c6cb8827077a 0x22446d388b89b47 0x197c34c86db05f6 0xf142ea85db1b46))))) (q (q (q (q (w 0x220c6cb8827077a 0x1b6c6ce4d979b3e 0xf142ed83bd0cce 0x16b26cbcd970baa) (w 0x71c57c4d9d8856 0x197c3378b449b3f 0x369608483189b47 0x176c6d5c68b0db5)) (q (w 0x369c4414dad8baa 0x1ab44bd4da781be 0x363e6c788b892f7 0x1d126d7c8db1079) (w 0x26626d8c0fb020a 0x35844484db3838e 0x36d628385051106 0x27326dbc60d1975))) (q (q (w 0x114422585d70586 0x36dc45849cd8baa 0x229c1e28289139a 0x36d445349cd9b2e) (w 0x17146c08da89b73 0x2dba6ddc3750d42 0x220c4488beb1b16 0x22d428385050b76)) (q (w 0x112c45882bf1b76 0xef41e2845508a2 0x5a26dec9cd1b2e 0x22d46dd82bd129e) (w 0xa244e68dbd1b6a 0xf1422a84510896 0x22d66cb88a7077a 0x29d24a7c16f1325)))) (q (q (q (w 0x1754100843d031e 0x5bc2ad49938bb2 0x10640848c10939b 0x20f41f783130872) (w 0x63c0df81c70b06 0x1144225820103fe 0x1b42ec85d508aa 0x5a440688b50512)) (q (w 0x112c22a84510586 0x3116622883c9b2f 0x6fc0e383151079 0x197c333806d03fe) (w 0xa2416181691b2e 0x22d422a84510896 0x179c4884d97901a 0x36ee2828c109b6b))) (q (q (w 0x365c45882891b6d 0xe3c1874d97913a 0x4243dd883d038e 0x7fa6dbc0e50206) (w 0x1b461e4dbd838e 0x20f45af8dbd1162 0xfdc4ce882717da 0xa246db85031106)) (q (w 0x365c406855f116a 0x112c22884551822 0x30f60e389ac933b 0x326618a8c99062d) (w 0x112c22884551b75 0xbf46d388b89b77 0x220a5e4c2d71792 0xcf45398a351ac6)))))))) (q (q (q (q (q (q (q (w 0x2f240dd803d1b46 0xb5c54d865f0cda 0x8c41158d9f107a 0x365c2b38587116a) (w 0x234254dc99d101a 0x6fc5e4c31301ca 0x267445a828903f6 0x209c4068d97032e)) (q (w 0x209c0cb8c451536 0x20346cb82891536 0x5a41448cfa933b 0x112c22a8451057a) (w 0x267415f88b10c1a 0x132434e867c933b 0xb5c54dc5d90bb6 0x12bc6c64c458d22))) (q (q (w 0x17943bd4d8d895a 0x10445074d978e62 0x1a6c2d68a0f863a 0x160c01d840a9b47) (w 0x1754225868f05ee 0x65c4134dbf8bb2 0x15ec32f82089b83 0x8262ec85d50afe)) (q (w 0x22e42ef8d8d0c6d 0x1b626e1c2890de2 0x37162ea85db0cfe 0x146c6e28b971171) (w 0xcf41fb84bf09b2 0x370c28383d51106 0x29cc6d64dc3916a 0x366a6e3c8b90462)))) (q (q (q (w 0x16bc5f58d9b80da 0x372622a84510896 0x22746e5c65f0af9 0x6fc0c781970b4a) (w 0x1b46e6c1ff0402 0xb0c0b485d50512 0x267445382bf101a 0x112c22884550bb2)) (q (w 0x175c6e64dcf8bae 0x15ea6e6c5d90baa 0x8ac69bc57d1a6e 0x372a6e8c5d90baa) (w 0x10442d385a30406 0x8241f784b1086e 0x229c2ec85d50bae 0x114415e8169133a))) (q (q (w 0x2d92104c44b08aa 0x5dc3858121018a 0x3c41c387bb0e1a 0x1a644488d4f01e6) (w 0x39418488690b96 0x220a6e5c2cd061a 0x10ac4fc8dd38a06 0x9cc6e585a30822)) (q (w 0x77c41e82cd0612 0x229c0df81dd040a 0x18d42eb85d9133a 0x5a425886370bc6) (w 0x8245f58289057a 0x112c22a8dcf1162 0x6f4109420588a2 0x169c6998053000e))))) (q (q (q (q (w 0x11442eb822b040a 0x8244ce88a70bb2 0x8166e788b105c6 0x3940848d311121) (w 0x220c20881e9062e 0x199c34685a31996 0x63c44e857d0cbe 0x8c40df81fb135a)) (q (w 0x175c2ec880d0baa 0x48402e8d328413 0x17642d3806308a2 0x2fac25180c50bae) (w 0x197c34d8dd1107a 0x5ec6e682090b4a 0x373c102880d058e 0x8c42eb822b0512))) (q (q (w 0x176422a84510896 0xb8c4ce88a7116a 0x1ab42638304840b 0x30c1c388c48413) (w 0xb3443485cb0412 0x2cc3ad865c8413 0xe341c385850e5a 0xc240c8819500d2)) (q (w 0xb340fd81ff061a 0xb0c6e481688167 0x1154228844b0512 0x27aa182c99d114e) (w 0x175c699c699153e 0x8244484dc98bb2 0x6540c881971b92 0x264a104c1f50382)))) (q (q (q (w 0x82445c86871b1a 0xc14458828903ea 0xcf41748197113a 0x8144ce88a7059a) (w 0x7fc27e830c8413 0xcf44ae80c50412 0xb3445a828907aa 0x2cc3728cba8413)) (q (w 0x21a42e589ad0612 0x36346b840b3859a 0xf2c2ea85db0dee 0x175c21585ad0cbe) (w 0x82445385d908a2 0x314090810301fe 0x22c405981f51226 0x1eec0318289133a))) (q (q (w 0xb1c0bd8d99071e 0x8ac102880d060a 0x131c27742098462 0x34cc60843cb81d6) (w 0x114422585d70796 0x22c445385d908aa 0x13f64ce8205060a 0x16144c9c38717a9)) (q (w 0x65c0c8819509fa 0x2cc0e282090402 0x267443485cb0512 0x203418288b1059a) (w 0x370c5f54209840a 0x114422585b11b76 0x13f64ce88a708aa 0x22c4163817b0412)))))) (q (q (q (q (q (w 0x814118822b060a 0x13cc4484209901a 0x16b407281090822 0x82441e869b0626) (w 0x229c45a85d90bae 0x36c44994209933a 0x275445c49338e8a 0x48456c88829a67)) (q (w 0x1a1c2c1803b080e 0x18c0bd889d1a66 0x7fc163818f032e 0x8c4115830503f6) (w 0x6fc40685d90baa 0x166c0f389330512 0x8144ce88a70412 0x5ec27e459b916a))) (q (q (w 0x8ac2da88b1058e 0x13f64ce88a70462 0x20f418280b31161 0x203410481bf0b36) (w 0x2ce102899d0512 0x10dc062856b05d9 0x16b407284110242 0x17642eb8dcb061a)) (q (w 0x5042a84209859a 0xc16166891305d2 0x1a6434f83cb1121 0x10440e885ad0e42) (w 0x15ac21e843700ce 0x185410483050342 0x229c43485d90bae 0x156a104c5e30962)))) (q (q (q (w 0xf3c1e486df0a36 0x7c42ea820902c2 0x22e431a820d040e 0x5a425886370bbe) (w 0xafc4588289057a 0x81405985b317d6 0x229c228844b08aa 0x4142154209933a)) (q (w 0x1a6c18985ad0212 0x2cc1038209107a 0x176422885d7040a 0x2ce4ce88a7116a) (w 0xb0c0b4806d03fd 0x114422582890b92 0x36c457081bf08aa 0x13f4406869b0636))) (q (q (w 0x209c16b8d2f03ba 0x267445388b50166 0x168c20884f282d3 0x394084889102d2) (w 0x17642eb869b0636 0x209c4ce88a7116a 0x36c3a241698166 0x15c0af420581aa)) (q (w 0x4c2104c00f00b6 0x274090820d81aa 0x8c40ac815d012a 0x22d422a8451046a) (w 0x10ac08184f702ee 0x2cc413409d88a2 0x15441e409d813a 0x2743dd889102d2))))) (q (q (q (q (w 0x3f406a8120813b 0x6dc16383e902f6 0x360c2d785830b66 0xfbc1fb889d0d1e) (w 0x363421d843700c6 0x8c43f6822b09aa 0x209c20885d90baa 0x2674453809d0166)) (q (w 0x224204ec09d1ba6 0x229c04e8427136e 0x5dc3dd4305933a 0x20f406f812100aa) (w 0x14c0598169104e 0x274213889100ba 0xc14441899d114e 0x5ec036879a80a7))) (q (q (w 0x16c028812103fe 0x6fc10381e9101a 0x8c42eb85ad0b46 0x267445382890bb2) (w 0x209c06f816900a6 0x2874539409d8166 0x19bc17d8305867a 0x209c34880df013a)) (q (w 0x29ca04ec2310166 0x22e21e7c33d146a 0x136c52c851b0dc2 0x12fc1e782fb018a) (w 0x197c33786991122 0x13de2ea82310bb6 0x22e434585410dc1 0x175422a844b0bb6)))) (q (q (q (w 0x166e1fb889c89fb 0x13f429c84df1b7e 0x203414481fb031e 0x16b40df85a3040e) (w 0x229c04e888309ee 0x14c2ec85d7133a 0xf3c0598827018a 0x220c05988270462)) (q (w 0xf2417b43cf813a 0x7ec0c783cf0242 0x7a402d8051101a 0x16b42d181bf040e) (w 0x2cc0b4882709ee 0xa242ec82310bae 0x220c029899d114e 0xcf417f4053813a))) (q (q (w 0x175c05f409d8766 0x1a4444140b38bb2 0x176c25e84bf0cfa 0xfdc6c941698bb2) (w 0xbf21e4c5d507de 0x31441382d70d16 0x1bfc38184dd0196 0x129c5b984a10886)) (q (w 0x140c44183c9086e 0x7ec034806b031e 0x104443485cb03fe 0x13de228842a879f) (w 0x10dc441818f0791 0x191424f850303f6 0x175427b83cf0df2 0xb14059880d0512))))))) (q (q (q (q (q (q (w 0x6fc20880530456 0x16941188ccb03d2 0x13ca059c5d70bb2 0x57c3dd83cf81e2) (w 0x13dc007805d00b2 0x20f41d188910a96 0x1044059869b0d32 0x8c422a8451046a)) (q (w 0x57c3dd405980a6 0x3c02d805706fa 0x20f41d181e90a96 0x168c2d3869b0d32) (w 0x115422882350bae 0x214c11882890bb2 0x22e202cc05900a6 0x32426e405b86aa))) (q (q (w 0x128422186ff0e06 0x2dcc034806b094e 0x220c1fb8439086e 0x21a42e584110a06) (w 0x1642d7889d101a 0x8c4029822b058a 0xcf46c58b4a8167 0xdd444183b307ee)) (q (w 0x209c16b83171a26 0x4240fd818f032e 0x227402988530512 0x175c05985ad037e) (w 0x190c2d7869b0bb2 0x8c4029822b058a 0x31e2059c80d00b2 0xd3c6c7437d85ae)))) (q (q (q (w 0x196c27644f7867a 0x209c27b82e9116b 0x220c1be8dc106fa 0x1044215800711e2) (w 0x2034029885308a2 0x22e24cec891113a 0x31417e868b0a72 0x220c1fb84dd09b2)) (q (w 0x209c16b81691a26 0x6fc0fd818f032e 0x2cc448899d0b5a 0xa242ec85d70d36) (w 0x16bc44e8643101a 0x14c11582c500b2 0x14dc3ac40b38462 0x21a42e587050a4a))) (q (q (w 0x3ac16a8cb08a4b 0x23c426c84130a4a 0x1ac03483f7097e 0x264432d89648a4b) (w 0x1a642d681bf0a5a 0x17642eb85251122 0x2274059883d10a6 0x8ac16280590b5e)) (q (w 0x1496406823100a6 0x13741bf80c50139 0x209c37f865f0cde 0x65c23f8b510b5a) (w 0x6fc0e2818f0332 0x7fc1008439087a 0x17642e585d70a4a 0x20f4429828910d2))))) (q (q (q (q (w 0x22741fb880d0166 0x8ac16280590b5e 0x227204ec23100a6 0x8ac16285af19ba) (w 0x149602c823100a6 0x195c2b881f512c9 0x10e429283f70cb6 0x214c1fb809d0822)) (q (w 0x16bc44e80b3107a 0x14c11582c500b2 0xba204ec80d0462 0x13de166819709ee) (w 0x20f4429828919ed 0x2242292c0530166 0x36b402d45378a06 0x13dc4138525067a))) (q (q (w 0x2cc41e809d1106 0x16432185af113a 0x8c4115880d058a 0x220a02cc05310a6) (w 0x22e45aa86d90d12 0x18542ef85e30e62 0x32ec31b851b0c26 0x12b437e8bd70aa2)) (q (w 0x16cc2db889d1162 0x17542e585db0b72 0x14c429828910d2 0x175c59a409d80b2) (w 0x28bc41e40b38bb2 0x214c144809d0166 0xc2202cc05900a6 0xd341d9409d929a)))) (q (q (q (w 0x13de1a688268167 0x17642eb869b1af9 0x22c4160879a8a4b 0x28be306899d82e6) (w 0x92462d8c571221 0x195432886b308be 0x2354547863517fa 0xa2443485cb0c1a)) (q (w 0x214c1bf8059114e 0x33dc1dc899d00a6 0x14c429828906fe 0x23543288cb4933b) (w 0x1e6c16088b10c1a 0x33ba51ac059114e 0x28d402988530512 0x267441e869d1122))) (q (q (w 0x31e60808312966b 0x229c306841914b9 0x31e43dd4a5d80b2 0x2cd41ba83831963) (w 0x14c429899d107a 0x22e425f8b90966b 0x31406f83551106 0xcf42ea85db05f6)) (q (w 0x14c1a688529723 0x332e17384de996b 0x33dc1c18cb11079 0xa2465a83b306ea) (w 0x1d126b8c05310a6 0x34544294d7d8356 0xb5c18a4d1580a6 0xa2468a8cf7107a)))))) (q (q (q (q (q (w 0x209c59a805310a6 0x1a2c02d4d159ae2 0x16e413805310a6 0xc6433e84e11485) (w 0x17642ed82d7175e 0x14c5c8885289c3 0x48417a82129487 0xee4185816101ca)) (q (w 0xb2c02988530512 0xcf4270883d1486 0x209c4488d1500b6 0xbd61bf8b351ae2) (w 0xbd401680710e89 0x138441e8a4305b6 0x224468a833d00b6 0x209c59a805310a6))) (q (q (w 0x9242b742f59ae2 0x40c09044e18486 0x24a46be82129487 0xb5c18c810b05ae) (w 0x209c59a899d107a 0x36925c8c2f51ae2 0x1e43cd4d1585ae 0x20f41bf83b902da)) (q (w 0x209c17a8b911a2a 0x214c1448b351ae2 0x43c18942f580a6 0x2e4646788c2966b) (w 0xe9268acdc51171 0x6ac1094d7d8202 0xdc417c4d8b80ee 0x363e28d8cec9b1b)))) (q (q (q (w 0x15f26c9c3830f75 0x2ed44b24dad8d1a 0x27946854bb5838e 0x27961dc83751642) (w 0x13da6ddc3f716d5 0x36dc4f244f785ae 0x214c17a880d0512 0x279602c88a700a6)) (q (w 0x374417481971139 0xb2c33382d7104e 0x20341ba83ab1a16 0x14c27b88528757) (w 0xeac1d9831909ef 0xa246db869d13ca 0x14c42982f5101a 0x243a1d5c059114e))) (q (q (w 0x1ac16a890f8d3e 0x36f4187896500d2 0xeac41e81c706fe 0x20344bb886909d2) (w 0x214c17a8059114e 0x20f21d5c28900a6 0x2ed446780e515da 0x224420c88c309e6)) (q (w 0x229c02988530756 0xbd617a880d00b2 0xeae1ba80e50639 0x2ae24f2c4191509) (w 0x345255cc42101e6 0x23425dac51b0a56 0x2bb44674d0b81e2 0x4241894d1581ca))))) (q (q (q (w 0x1eec59a883c9b6f 0x2cd61ba838306fe 0x36fe32f866f05f1 0x20346e0c1c70139) (w 0xdfc02c88a7133a 0x2afa4cec05310a6 0x17542ed833d069e 0xc5408783a4957f)) (q (w 0x2cd41d984f70632 0x214c14482350462 0x267441e869d00a6 0x220c09f88de89ef) (w 0xcf417d80c501be 0x214c14483b90766 0x267627b889100a6 0xc4c18c83750cbe))) (q (q (w 0x26740808d92966b 0x2cd402988530cbe 0x364c6be83149b27 0x14c11a8231166a) (w 0xa241ba80b2966b 0x14c4298b35104e 0x364e1c183b29afb 0xa2408087bb069a)) (w 0x6e1c05310a6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,657604719426961424),(21,7674638256168252850309),(22,103366240837765),(31,117110941851817),(41,15772164273),(42,5838921759),(44,15772475569),(45,1103511113200803892),(48,869295345141883041),(64,10604380193),(75,113260906135695),(78,4161200166),(89,35738289086512),(95,1121527164670107874),(96,16710811732),(97,1182075622925584638699248678375628351238979588),(108,1103508914581086358),(112,8117526774614708363397),(134,869295344739147911),(137,110016824881920224040419396),(151,1116971880478900256),(171,549711270947254738863902572686),(175,549711270910478344306795102350),(177,4362567711),(180,9076856529695279865939),(190,609136625549358436973200851078),(191,67625804243023),(192,761196308023378055),(193,47834192273440),(194,1153060607592603709),(209,10773132750418941878276),(210,10773348923201055662084),(220,810742502202318980),(221,1026915284316102788),(222,1026919682631049348),(231,10846928735012546469894),(232,10847144907794660253702),(233,10847144912193109417990),(244,819750800968704134),(245,1035923583082487942),(246,1035927981128999046),(247,1035927981531652230),(258,129204764188806),(260,67103426624814251550957703),(261,6107586640),(262,981886985496125589),(273,1806001728584532012),(296,66800826099900788803485832),(297,9445800424966601416864),(310,30239925592079),(312,62127776063527),(337,277330607695589446404865884176),(338,2515298598550835422096582739853378),(339,62870599741582824055120008),(368,563017031214342189),(378,129208186970278),(379,103366241058964),(384,77380587377131808972079252),(386,106115557138606),(393,104465886920854),(397,1107989974220185750),(401,33539064520742),(408,87970997764105),(409,549493036716564530),(411,9076897086833086128283),(443,122105418783588137889505312),(446,8412674664949647474820),(459,8633945526239057166495),(469,9076622340864583655447),(484,1058473466787438661),(485,5838921747),(486,84023517582450822507380754),(487,47833453879327),(494,80273342496835),(498,216060880781411),(499,887298196832829572),(500,896305396087570564),(501,950348591616016516),(502,124804368744580),(510,68726255427661),(511,11953940565911115702276),(513,869296994543542434),(516,6644490310),(517,116561924366468),(518,125358017388676),(519,125358554259588),(529,12027736550504854511622),(532,901211),(533,117661570228358),(534,126457663250566),(545,15053020595190753755202),(547,923326993851793540),(550,932334193106534532),(553,986377388634980484),(555,119860593524899),(578,7584014415),(579,1107986125593690175),(580,1139547611097506012),(593,454893802491289620),(605,630816),(617,981902380739747986),(624,55531914371117),(626,604181540181999570305777287332),(635,129207046119590),(638,1058462473282560124),(650,36876370046356341597413420),(651,33551491928950896100589612),(652,122609909481627),(658,1058472919314129065),(666,68725181653069),(667,15772328022),(673,16913244372),(674,2150098844208105591415721020260358),(675,727939573918184966781059522583),(688,222108194734179),(690,15436906723),(700,2150190453584585897409895756611588),(703,1062977070777794724),(706,144296340263207871467024375518977994047492),(714,131951059927121),(716,16107307089),(717,129207917781061),(719,1024065),(723,1071984270166769830),(725,125906229469331),(759,13429788193594314358860),(760,13429734148748914294828),(761,13429788193594314162220),(762,13429788191944442740780),(770,1080994217999302828),(771,1135039063399170220),(772,77378373754334914192621728),(782,13503521126143398363182),(787,131957436039342),(788,131407076245678),(791,37480722203630075017445425),(800,1751936540138848260),(827,131951059763232),(847,1769950938648330244),(861,74357940935341591244529842),(862,138555311210682),(868,68726725247036),(870,925788),(879,1153060608667254972),(881,463909248217432086),(895,262468981064678267941168398340),(896,1121531005711491109),(897,1842008532686258180),(898,1787965337157812228),(899,9187541525778134745284),(900,1751958533056086060),(901,1823994134176776196),(902,1819512527466643500),(903,7748447747163028619411),(906,3350807),(909,3252517),(911,15089670863666976956420),(913,3252519),(915,3350823),(916,1769972931565568044),(917,14352044320389790793794),(918,1783483730447679532),(919,14499618272979467206722),(920,1842030525603495980),(921,1787976885251260420),(924,3350833),(930,129202415255684),(932,3252549),(933,3318085),(936,3252551),(938,14794766178158820032578),(939,14942340130748496445506),(940,14610298737421724516418),(941,218259904036963),(942,224307217989731),(943,99515802632276),(944,70729281737441757120184479),(945,80273342496875),(946,756685010740740136),(947,1026900988382969956),(948,954843394345042004),(955,864771401797632064),(957,15053047628335000698926),(958,1134987379439861884),(959,1080944183911415920),(960,963850593599782998),(962,46732801359908),(963,1153060604975915181),(968,1121499673590669445),(977,1031430430090764457),(983,711649014467035166),(993,1153058410180968631),(995,8781695141208258961583),(997,1153027620231053457),(999,1712160),(1001,819735405523927094),(1003,1035908187637710950),(1004,1040435979809505367),(1006,563012082606809141),(1008,633901768398830479985848262697),(1010,116561924366501),(1012,64987548154537074985451652),(1015,9445818464107210014769),(1018,1040432131183337631),(1024,810728206269186100),(1037,8634116662475879710870),(1048,486444288650321940),(1059,864791743903596608),(1070,454900949786730537),(1072,2150098844208105591415719610859524),(1074,262470492037476332793661603884),(1075,73752887527039391577047177),(1077,1117012568181407864),(1078,887309742778802308),(1080,1116993323036344440),(1082,1116972980930379896),(1084,26391030824977),(1114,5839044659),(1120,35738154885151),(1121,6912925778),(1122,1024062),(1123,8389058591),(1124,5839167510),(1125,563009333223923780),(1126,563012082606972964),(1127,679998),(1128,6912925718),(1129,1071984270166614182),(1130,67077793439806),(1131,4161200150),(1132,5838888982),(1133,34088551882774),(1134,47832447229983),(1135,50583374045204),(1136,138551351550127),(1137,8389361724),(1138,83021986971678),(1139,119859049816219),(1140,8744567407048492089396),(1141,8744711522236567945300),(1142,134702322122872),(1143,10810269458237556883522),(1144,5839167558),(1145,2271904730338006202848682145497134),(1146,55530907795492),(1147,9335137996365948010692),(1148,968378385771675798),(1149,1024110),(1150,3800484172986658922532),(1151,7382687766),(1152,7382687814),(1153,8389509182),(1154,6863004042621361627236),(1155,8187813943),(1156,8389140535),(1157,19949268407121976427069444),(1158,135802303979668),(1159,25994340227052891329839108),(1160,262470492037476332793191841836),(1161,30240126828564),(1162,901171),(1163,756686656652083240),(1164,136905640345652),(1165,819737051435286580),(1166,1116974629257904180),(1167,9445872508951536042172),(1168,9445872510601272983731),(1169,139104663568468),(1170,1080945831702069300),(1171,14905446628855839596585),(1172,968374537145360519),(1173,1098995419684708499),(1174,9445872513898734166197),(1175,855784545856962695),(1176,626471412913719610253556088964),(1177,9076856534643418120324),(1178,55529901023268),(1179,5192923329947815094563755007525026),(1180,9445872508951535780027),(1181,7584145470),(1182,1053947328648847525),(1183,8781695141206178586793),(1184,855784546259771542),(1185,8892375584755768656008),(1186,127554691555464),(1187,307042983687456031321362907180),(1188,745534),(1189,116010759012502),(1190,507955),(1191,5704908817),(1192,1153060608667254963),(1193,8560158544446727987336),(1194,5838979094),(1195,968374537145335958),(1196,118209782243382),(1197,35738154885152),(1198,32989040254996),(1199,8389607477),(1200,46733606690866),(1201,8389492796),(1202,35737819299878),(1203,2292174755705008302659255218454572),(1204,35737819324454),(1205,64684874009295898050478222),(1206,68723033915428),(1207,45633759518740),(1208,4362526742),(1209,56629211357225),(1210,35737349390367),(1211,4362469407),(1212,262470492037476332793527459884),(1213,563000536795357239),(1214,5111771407403575510474127448834244),(1215,76171182140357687318487176),(1216,113260906021007),(1217,9335106447525834768546),(1218,77682818922115706425475220),(1219,9002970490152766570589),(1220,68725181423666),(1221,5111761502069798697521240633606277),(1222,32989040255012),(1223,1121496924677243028),(1224,55531511914578),(1225,483383),(1226,9335097462319832473764),(1227,463901001477644326),(1228,34088551882790),(1229,4362584112),(1230,73753145781456424114896958),(1231,549703412597448901392638066830),(1232,486444290798026772),(1233,486444291267928132),(1234,4990076947966394960892562672631956),(1235,62871669684270893737582734),(1236,753729),(1237,2056383),(1238,454892702644117542),(1239,486444289120182308),(1240,8389492828),(1241,76473634987712128990462130),(1242,5704925237),(1243,13355376725),(1244,486444289657053225),(1245,1026926273861558336),(1246,7584055328),(1247,9003056068993060806820),(1248,563017031214440493),(1249,1024032),(1250,508942494772543496),(1251,7583563793),(1252,1153058410315186357),(1253,15089819494550180372486),(1254,6174670865),(1255,50583239548948),(1256,414377898519330836),(1257,1031427681311695017),(1258,1024053),(1259,8389304373),(1260,5192920853161189796119410466226348),(1261,55531042029576),(1262,1026919676791791668),(1263,262470492148156797235449151532),(1264,1098981675453816996),(1265,74357940935336641831592114),(1266,6912925734),(1267,8892267485169968095374),(1268,8634116660276118233255),(1269,7583875080),(1270,9003042535651304448173),(1271,563009333223923732),(1272,67627213692996),(1273,8633945525140149616802),(1274,68725651431484),(1275,68725181546556),(1276,55531042111558),(1277,130306356584580),(1278,391848905400533023),(1279,1098977826827509908),(1280,696400),(1281,1121500773102272671),(1282,696352),(1283,46734747738180),(1284,5839167508),(1285,5704925204),(1286,9999917138),(1287,74356280566225577107046487),(1288,307042076661112988414421516332),(1289,30240126844950),(1290,67103426624814251081195662),(1291,696385),(1292,391851654179504150),(1293,8560320698775009263749),(1294,1024060),(1295,68725651284021),(1296,454892702174330888),(1297,68725651243059),(1298,563000534983155732),(1299,76171329511625752231428244),(1300,1107989974219931699),(1301,75566940623001156706558099),(1302,77380587620352029118341288),(1303,71030922810930924028960801),(1304,62126769496105),(1305,7822131103828367949879),(1306,8670766944692105363472),(1307,5839167541),(1308,6174547999),(1309,753695),(1310,7674566190327676371077),(1311,1024031),(1312,563017031214735452),(1313,968361891486400648),(1314,753681),(1315,1024080),(1316,1024113),(1317,131955623436372),(1318,77380587534779238151790760),(1319,8389140511),(1320,77380587570812985120686244),(1321,68727664713788),(1322,59380406312996),(1323,8560329705973257527462),(1324,68725315903508),(1325,68725315903541),(1326,1058443226795139094),(1327,633896029395861152452834492561),(1328,5192923331761572817436508843057330),(1329,8560329705973257527465),(1330,68725181661204),(1331,62870636662092569238446216),(1332,8188207207),(1333,105565935476894),(1334,1121523316177813670),(1335,1076465326785740958),(1336,563009333827960868),(1337,869298644079460476),(1338,9003074083391569952837),(1339,60480052568102),(1340,9003038032051945513128),(1341,1107994922022486151),(1342,99515734925349),(1343,614092010897345138692159750264),(1344,131957435981998),(1345,14295171158),(1346,56630687875110),(1347,66498779337639292866560134),(1348,508963387439767593),(1349,77379812613877415105822880),(1350,62129320009798),(1351,62129655570480),(1352,67627347927110),(1353,77380587354613809895219268),(1354,633898146528692006745246269599),(1355,8412525992279229759508),(1356,8412525993378942713876),(1357,9003069572094488928434),(1358,563017031214735420),(1359,9076870067985174544455),(1360,5192923331761462141452026243301538),(1361,1564797),(1362,563012082606833700),(1363,1107986125592780823),(1364,136905304703060),(1365,9445602264932722991264),(1366,77379886400857008009109649),(1367,77379886400860856299806865),(1368,1130537659506532500),(1369,76473450475217251263070368),(1370,68726255427666),(1371,9076838520244908998831),(1372,463918594066268167),(1373,633896029395852146353091379345),(1374,9445872513900143747260),(1375,9445831973245347668021),(1376,1080990368634101844),(1377,81922005573714),(1378,124807187701924),(1379,62126970511368),(1380,124806717800596),(1381,8781690634858913120422),(1382,77380144848943669407244448),(1383,8892371100950437871782),(1384,73752924623199418436657316),(1385,43985028849681),(1386,633898146528692003997742284960),(1387,77380329122715877623849120),(1388,129204898422869),(1389,9076838516396282527879),(1390,9261364533069014925476),(1391,4990076947966727011303534261092500),(1392,125906229543045),(1393,1108016912255041711),(1394,1107986125795221654),(1395,1040435979809603759),(1396,1040435979809628310),(1397,1139547611097129129),(1398,100616455241791),(1399,100615380787239),(1400,74357940935336641697374386),(1401,8389304385),(1402,9445602261084432236694),(1403,56631627399206),(1404,56631627538470),(1405,9298239956233342033961),(1406,6494006103054195196039),(1407,14429905059),(1408,9335106449725394895010),(1409,869295344537821334),(1410,1135007166018068534),(1411,1135033556780195901),(1412,252559716987521837668862312452),(1413,5192923329040936262423042153939113),(1414,1135032458745126981),(1415,7896021713497137275014),(1416,125355601207437),(1417,1121499673590669476),(1418,1121500773102297238),(1419,1153058409375260853),(1420,633901773896676373164203933900),(1421,8855301951524280041616),(1422,16913244367),(1423,35738154696735),(1424,35737685065760),(1425,4362510367),(1426,1035926876180766772),(1427,17115798285296357108853676720672382980),(1428,1080990366486618164),(1429,959366238378991749),(1430,9002835366219214913669),(1431,56631425810439),(1432,824257697989820468),(1433,277332119701522287818879156228),(1434,8670793972893047201958),(1435,454896551270432809),(1436,9445602261084499468448),(1437,9003002017000365129797),(1438,4612194980714980483113),(1439,532369531816794499237045960839),(1440,16040017982),(1441,7047444454062500708488),(1442,1098981675319574661),(1443,5192923326925279062997258722361504),(1444,7583858696),(1445,6936790978778857381956),(1446,1080994217999302821),(1447,5192923329948036491539579221205157),(1448,55531042119757),(1449,17614096554156082120668583234478915601),(1450,15053020596840490975298),(1451,141303889133633),(1452,8633945523490613641361),(1453,869298093987987519),(1454,954849988058800183),(1455,508963389520142377),(1456,15053052129185043718210),(1457,9335151509363249086643),(1458,454892702778163205),(1459,508942496047636512),(1460,7584178224),(1461,463926291520200745),(1462,9150454357554480742416),(1463,55531511930965),(1464,968380035039142047),(1465,6107603012),(1466,6107602976),(1467,463901001544704022),(1468,9445872510600199241915),(1469,62871780364728738858016908),(1470,745504),(1471,15053052129184439615520),(1472,1026918033095172228),(1473,108313439215748),(1474,108309143920676),(1475,130307430326437),(1476,7382425631),(1477,981897982156210240),(1478,3691388975),(1479,247725470047715335),(1480,6912925758),(1481,8187764767),(1482,1139547611433148585),(1483,68727060865084),(1484,9445602263833278414911),(1485,68725651243067),(1486,8389361723),(1487,68727060865116),(1488,8187682863),(1489,67),(1490,401455),(1491,307042983687519092713074475052),(1492,47834258989063),(1493,13503566162689427882030),(1494,74357719601440899416244374),(1495,1098981675453816980),(1496,7181475876),(1497,110621214004751793209720878),(1498,1153058409575850069),(1499,247725470584791078),(1500,136902083264576),(1501,56631425687559),(1502,56631627227183),(1503,59380540940324),(1504,1139516820879220884),(1505,59380540940356),(1506,626468388717372965990725599380),(1507,14610298737421925843010),(1508,855784545655251031),(1509,9482446177196128600118),(1510,55531578957860),(1511,1157493281471881280),(1512,77380587498732848476881044),(1513,107),(1514,507963),(1515,532539),(1516,134702322122836),(1517,56631627014151),(1518,103908211408928),(1519,8187945039),(1520,8187928608),(1521,5302173704),(1522,108312969494662),(1523,6174277649),(1524,184668476852469765),(1525,1026940575633997924),(1526,968378385771700374),(1527,1564794),(1528,90716957876292),(1529,12684599388),(1530,1139547611097202752),(1531,7121262964898364047376),(1532,14610325770565971460142),(1533,77380144857966262831390865),(1534,7382483003),(1535,77380144848943668064821359),(1536,9076653868811560337447),(1537,9076653868811559428119),(1538,1153060606586691772),(1539,2271899778577775274351287710793772),(1540,2150187984959095415146879673450502),(1541,68725651497020),(1542,9076870067985376010409),(1543,74357830281905344559374511),(1544,981902380337037398),(1545,136353669906525),(1546,792726454291169425),(1547,50583642480708),(1548,1958010),(1549,138555109081181),(1550,9261364528668149719208),(1551,121510263562405),(1552,626472924513770032804258398420),(1553,1035944475413372992),(1554,131955422757063),(1555,8389304352),(1556,8892384591956164354210),(1557,262161),(1558,134153036538019),(1559,116557896908881),(1560,9076798001593969074199),(1561,1135007167897313334),(1562,851249055224471620),(1563,815220258809544789),(1564,563012082606972996),(1565,77379074744117759553290256),(1566,3800484172986658979881),(1567,1080983771162443888),(1568,609136625549358428175966994566),(1569,7382507551),(1570,1058464124227739829),(1571,62870636662092569238446220),(1572,72845455265533977341075596),(1573,138548129792081),(1574,9002857884217016221843),(1575,131957436063918),(1576,68726255534157),(1577,14647174186978827886598),(1578,463904850171019311),(1579,463906499438460975),(1580,463901001544548359),(1581,56631426162767),(1582,13356277840),(1583,9076667379610442653865),(1584,10773389459995748507652),(1585,563017030878896181),(1586,138555311210687),(1587,104465886920727),(1588,563012083211083824),(1589,9445872513900143747292),(1590,1040432131183132807),(1591,130298906689604),(1592,131404995559591),(1593,925728),(1594,62128581246993),(1595,73753035317174659844440212),(1596,104465886920863),(1597,73752887527039391577047172),(1598,76473782561661418051346605),(1599,2028404386586195586886435954900998),(1600,9003002020299101733012),(1601,959370086871089300),(1602,100613703393367),(1603,73753367372096930460377261),(1604,1153058410180968679),(1605,1153058410181042407),(1606,5369241631),(1607,9003074085041173471396),(1608,1139547611433148645),(1609,1121526065091354820),(1610,3691814546196360548097185681571974),(1611,9187519006128649724039),(1612,74357424264358147099312296),(1613,7584186416),(1614,104465886789671),(1615,1810464),(1616,136905171460325),(1617,1153058410180960485),(1618,8188207183),(1619,55531914567716),(1620,579414276066963901515499298961),(1621,604185468453016533304583037105),(1622,55531511914516),(1623,262460819745340580137078677510),(1624,1058450378318987294),(1625,1098994319703179412),(1626,129204495032373),(1627,549493036112338997),(1628,136904701681775),(1629,7584202800),(1630,7583555601),(1631,1548413),(1632,4362567735),(1633,4362526773),(1634,1031427680908943508),(1635,712771),(1636,14026326084),(1637,3394583752918373408805),(1638,1031423831812767891),(1639,55529833930793),(1640,77380587633871627314798765),(1641,761196308023378065),(1642,761195758267564177),(1643,292768063391268881),(1644,1121499673456427156),(1645,549501283858915383),(1646,6778691666),(1647,76473561187228334476247204),(1648,604184865318429938479590047876),(1649,262470492037476332790507159556),(1650,35737685082132),(1651,60480052568151),(1652,1319004),(1653,1810593),(1654,1712220),(1655,35738289045521),(1656,77380144848956864553558185),(1657,73752592523232902189285446),(1658,9003056070092773687460),(1659,35738154885168),(1660,35737819324438),(1661,62129789337617),(1662,1135039063399170237),(1663,508967236401635369),(1664,4362510384),(1665,1117020816129425449),(1666,4362584124),(1667,1318997),(1668,35738154827793),(1669,56630687752223),(1670,9445872508950931742893),(1671,122610379243678),(1672,1040432131183288470),(1673,117110136520868),(1674,100616454692887),(1675,1139527816666603701),(1676,1139547611433148647),(1677,1031424932129833108),(1678,54432000286740),(1679,14647174191377277050886),(1680,810740302977540228),(1681,1031424932129874068),(1682,47832447107094),(1683,981901280825409620),(1684,10846928735012546469897),(1685,1044935730206638215),(1686,62129185644621),(1687,1040435979809603750),(1688,47834460635158),(1689,16913358901),(1690,495452587550883862),(1691,604186074354943536044875022504),(1692,88859848212345678522023942),(1693,1040457421293019305),(1694,77380587606845629893542076),(1695,76473745438468247414636692),(1696,696351),(1697,563017029805056045),(1698,253969),(1699,1098977826827509893),(1700,454892702778335252),(1701,563000534513369133),(1702,391858251249369095),(1703,47832447107091),(1704,47833118334998),(1705,1153027620231151775),(1706,716154814057291912),(1707,1044931881915957381),(1708,68725181521951),(1709,47833118138390),(1710,99514191749205),(1711,8388870161),(1712,6912925781),(1713,7859258839086304477309),(1714,5839142991),(1715,9335178535360133824573),(1716,454896551270432813),(1717,59928753053766),(1718,13503521126143398363185),(1719,1810512),(1720,129204495892533),(1721,925713),(1722,2150158272886700103058918511525892),(1723,68727664902229),(1724,50583239688245),(1725,925727),(1726,8670830002789577793702),(1727,4990062091780815668180820811907206),(1728,1153060608600219836),(1729,1099007517265797332),(1730,8389304400),(1731,9076870068535266394151),(1732,1071983720276615337),(1733,1044934630695026821),(1734,623995531359215644281723519140),(1735,1810641),(1736,117661570228361),(1737,35738154827807),(1738,55531511914549),(1739,20771439051508284711458845205685714988),(1740,5903237357004080357385),(1741,454892702644117521),(1742,609138438938087858917432672390),(1743,463926292795285545),(1744,9076856557183406850183),(1745,589329282504707861550000816215),(1746,1108003718115508390),(1747,1058445428234625111),(1748,16913358910),(1749,9445872513899807867061),(1750,8707908163813708046500),(1751,1058445972151377942),(1752,129204898422916),(1753,463904850171043881),(1754,20771479616327491572077834781940203566),(1755,118210252169382),(1756,16712032486),(1757,463926292661051433),(1758,463901001410486280),(1759,135802303979684),(1760,56629010030633),(1761,1058446529625514037),(1763,1153050710176604284),(1768,9003069581441411481768),(1769,15772344404)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2650072,get4 s2650072 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2650072 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x209c6e18d7d0639 0x2bb41d94d7d966a 0x370c6be865f157e 0x2cd441382890c86) (w 0x2bb6029885305ea 0x297459ac37518cd 0xb241628099146a 0x8c41158aed1162)) (q (w 0x2bb627b889100a6 0xb1427b8a351121 0x8ac11882c90132 0x16c67b42c980a6) (w 0xa246b88827133a 0x214c576883d06fe 0x2b4468405b80a6 0x106421c80690e0a))) (q (q (w 0x2274396858307de 0x65c0c883790702 0xbac1d9818f032a 0xb5c4138abf05d2) (w 0xb143218973107a 0x172c118822b101a 0xa2443485d90baa 0x214c02c88a705ea)) (q (w 0xb2c27b889100a6 0x32c2162c05b0cce 0xecc41e816706ea 0x214c1448cf70776) (w 0xb14160879b00a6 0xb5c484883c82cf 0x2afc36d88271172 0x176c3218167067a)))) (q (q (q (w 0xbd402d86670baa 0x20f202dc05310a6 0xdd41bf8a5d18ce 0x214c02d88b10592) (w 0x16e27b889100a6 0x229c02d81bf13c9 0x10b20b3c53700b2 0x14ac50f42c580be)) (q (w 0x1a3c34388271172 0x1c0c7840b0b06 0x81c40681eb03f6 0x17642ea844b0462) (w 0x214c02d81bf0512 0x59c441805900a6 0xf240c782e8840f 0xd3c36389f70caa))) (q (q (w 0x1a1c41388b90a56 0x220c1038d830d1e 0x81e029885302ce 0xeea164c6111221) (w 0x29dc1448cb5145e 0x229c0df805310a6 0x16c103889d00b2 0x6fc14489ad101a)) (q (w 0xbd6103889d00b6 0xf2645c868b0dc1 0x314656851b0a56 0x220c2ea85db05ee) (w 0x209c103889d02ce 0x80e02d820305ea 0x80c19e81710775 0x80e02988530512))))) (q (q (q (q (w 0xbd6029817110a5 0xc843988b550aa9 0xbd41dd83b904e6 0x80c40681fb0326) (w 0x220c14488690b96 0x2bdc53b848302ce 0x81c44e805310a6 0x16c0df8059114e)) (q (w 0x1665da8b6e80a7 0x175c2ec80bf1b71 0x59e0c782f080b7 0x141c44880591105) (w 0x1a9c02d40598a0a 0x1064546405980b2 0x22742d88db88407 0xba202cc05b00b2))) (q (q (w 0x1784488405b869a 0x106454442078bc6 0x10b614d83b285eb 0x6e227bc3f709b9) (w 0x31842b645378072 0x145c37346118ae2 0x13ba321c6ad0a3e 0x1a6c18b816901ca)) (q (w 0x185c373416985ae 0xfdc2918c16933b 0x28be26284ec943f 0x1c243b54a358832) (w 0x64c148820094bb 0x1a2454d889094ef 0x220c461883d0596 0x2dd428689070cba)))) (q (q (q (w 0x2ff2286c5550a1e 0x714382450f86f2 0xd1c3624a898e5a 0x14bc4884a9b8d62) (w 0x229c2088524957f 0x2bde30a872c95db 0x2dd628d833d0dbd 0xc4c5dac05d0855)) (q (w 0x149622881dd0a4a 0x160a60bc6ad14d1 0x318644e89050d1e 0x319e31a82410c61) (w 0x17642ea86870b05 0x32d653984fc9963 0x1c82630c3ef18c1 0xdd41da4d718e52))) (q (q (w 0x1b0c22e86309afb 0x35c40e84d838bca 0x36e665f83d29ae3 0x370e1c083790e19) (w 0x7aa6e2c0f112e1 0x8244c0820519aa 0xc6c189815d0d36 0x115422882350462)) (q (w 0x7c38242098202 0x353c0fd81ff01e6 0x18746b6826f061e 0x172c3ac872f0ee6) (w 0x1c404a498190d2 0x11441188cd50242 0x11544cf8159041a 0x25611882350746)))))) (q (q (q (q (q (w 0x7fc0ca81910af1 0x83643485cb0402 0x229c1d1c69b0639 0xde40ff820d037e) (w 0x1512106c3b306ea 0x220a6e4c2f10322 0xb5c56c8db11656 0x36c611d82e895b3)) (q (w 0x33dc45c833d1b55 0x36ae2ea85db1212 0x1e6c1ba81750411 0x20f40b889c70772) (w 0x1bf44bb87bb1b56 0x18ac02c83a90536 0xda468b84fc9b57 0x2a8c6dc4dcb8d7e))) (q (q (w 0x14c6e588b90dee 0x32fc1ed4db980b2 0x16402988b90dee 0x373e28d86cc9b9b) (w 0x1a2c1b48dd58dc2 0x1543dd81771b9a 0x36ac4298db9107a 0x152c2ea85db0c56)) (q (w 0x36ae274845508a2 0x8146dcc8670241 0x1a6c2d18da10b5e 0x13b44618411114e) (w 0x4041048375119e 0x11442a585d90bae 0x368616b84e908aa 0xa4414584bb13bd)))) (q (q (q (w 0x25dc0b58c8d1292 0x2f5c43485cb0706 0x1564257879a9b9b 0x37660b081751baf) (w 0x1a2c6e687bb1b42 0x36ac45880590df2 0x15626d0c3a9101a 0x3684325849f02e2)) (q (w 0x22c402985d50bae 0x12ea6d0c80d1b56 0x13b4241898102e2 0xdfc46786ed1292) (w 0x36ac6d0883d12e6 0x197c64c4da1901a 0x369c65f8169175e 0xb5c6e588b91546))) (q (q (w 0x32fc5ad41698462 0x371a6d3c053118a 0x5dc6d388b90de6 0x5a441e80550f76) (w 0x36ac4588da110a6 0xdd45c84169901a 0x344445382091b43 0x152c0b48ad905ae)) (q (w 0x826274845508a2 0x8226d5c3831721 0x229c6d587bb1bb2 0x5a416b8ad91a22) (w 0xee45a9879a8413 0x5840ba84830976 0x252404a826f09da 0x1eec04e88cf0dda))))) (q (q (q (q (w 0x25c402a837f01ca 0xea45eb8209107a 0x11442a588690b96 0x2560b484e908aa) (w 0x369c104c161184d 0x214c01f8883196a 0x2561188169012a 0x17542aa8b750775)) (q (w 0x184c55f416982e2 0x23ec471851f05c2 0x5a445c86ad069e 0xa6c37e80b30702) (w 0x209c43485cb0c56 0x1645eb83a9012a 0x230c28a40b3901a 0xa4448886b3098a))) (q (q (w 0x12ec250834d0776 0x172c1c081710ab2 0x20340598bd710d2 0x15c20b4c095104e) (w 0x227451081970862 0x168c2d685af037e 0x194420888a70d36 0x233c37584ed1186)) (q (w 0x209c0b485d90bae 0x2cc458880d012a 0x1e6c14c8b2082d3 0x10f2218c16102ea) (w 0x260459984a707ea 0x366405984ed0906 0x70446786ed1292 0x25c44b4837f01d6)))) (q (q (q (w 0x10c40b4883d12e6 0x21a44068dcd0f76 0x163a059c095104e 0x183453481698ca2) (w 0x6fc4f288a68863 0x14962748c790a4a 0x233c27688c315d9 0x2afe29283751443)) (q (w 0x1a7c1a5819b05d1 0x162c0e887210e52 0x233c37684ed04de 0x25a41bf80eb01e6) (w 0x21a42e582cd12e2 0x1204488419b97ae 0xd2c5d284bb15b3 0x5ac64686ed1292))) (q (q (w 0x1eec1c1816312ee 0x7c40cd883d157e 0x21a42e58bd70166 0xc5a059c095104e) (w 0x15c0f5869b11ce 0x4040ae81590626 0x5dc22a82310736 0x66e0ca80c280af)) (q (w 0x4e448984a30796 0xe1c16688690b96 0x2dfc2ac41eb871a 0x172c1ab873103d6) (w 0xe1c04a882710d2 0x3ac39941eb871a 0x65c0c880c30e5a 0x172c4ae82e90046))))))) (q (q (q (q (q (q (w 0xe341c382cd10d2 0x2afe0e389e491cf 0x22c4576c6f31a65 0x239c19e81eb07ae) (w 0x254413805306ea 0x7ae059885302ee 0xcf4473c13b12b9 0x1b34639851b0dc2)) (q (w 0x15425a9c5d50bb6 0x129c0ca889d179a 0x22c44c08b330b5e 0x169c2d6865f16a6) (w 0x229c07584110906 0x22e40df81c109da 0x1bb44a48db30616 0x7ac4628999119e))) (q (q (w 0x175c02b883d059a 0x11442a588690bb2 0x25441384e908aa 0x15e40680b310a6) (w 0x22e20f5ca051105 0x1bcc1b949818de6 0xf441ec8d7b1162 0x8ac6a2879b02f6)) (q (w 0x2543dd8053046a 0x15621b9c0b310a6 0x12e44d34b338102 0x1144225822b0c56) (w 0x15625bac17b00a6 0x1bcc325849f02ca 0x16b404b8b751162 0x230c3cd88a70d36)))) (q (q (q (w 0x22e427684111a8a 0xdcc1ba8aa3119e 0x15c3dd88dd107a 0x17642ea84510bae) (w 0x214c04a882700a6 0xe6c29240578166 0x1bdc3688b528a4b 0x5dc02983d107b2)) (q (w 0x214c02b8525107a 0x16404a88270166 0x197c2d646d18c56 0x13b44538b530822) (w 0x233c49d88b9037e 0x1b441ba8aa31332 0x149441e85d90bae 0x209c059885300ae))) (q (q (w 0x2bb41ec4525812a 0x1b46458805306ea 0x1bcc45385b70c8d 0x231446788b91186) (w 0x5dc29288b10da2 0x209c02985d50bae 0x2cc4298057012a 0xdd451083a6812b)) (q (w 0x8c402b809506e6 0x1a1c6e84057846a 0x83c2db81ee812b 0x3cc38240b3842e) (w 0x14960e68ab886e7 0x1b4613582730b1d 0x42418d83751a09 0x288602b88910d3a))))) (q (q (q (q (w 0x1d7432e820b0885 0x183430986e508ca 0x12b465d85510c6e 0x21a42e582e9032e) (w 0x65403487048417 0xc7410681bf03f6 0x1cb410582cb05a2 0x42443485cb0e62)) (q (w 0xdd402b88910d3a 0x28844138bd70536 0xb2c600420b8702 0x82a106c2e903f6) (w 0x42414d820d0322 0xdd402b88910d3a 0x31ca105ca21104e 0x31403b812102c2))) (q (q (w 0xb7c0ed82eb0e8a 0x203418b83130596 0x224434e81090416 0xdd4510882700ae) (w 0x25437c420b9162 0x14c2ea85d70c8e 0x32c6e9405980b2 0x21a42e58579012b)) (q (w 0x25438246f9914e 0x110a04ac86900d2 0x156425d84a10a42 0x2540ff83ad0aaa) (w 0x15c44888690df2 0x209c5eb872d0e62 0x2562e583811442 0x151432c81c9165d)))) (q (q (q (w 0x16bc453809505d6 0x65c0c8889d00b2 0x82c43485cb032a 0xe044068a21104e) (w 0x143445c405990a6 0x1cc428a86430886 0xa445f085550976 0x83432a8659075a)) (q (w 0x2f5c1c0805905d2 0x1a7408488690b96 0x18ac1ba80571122 0x214c51088270416) (w 0x18bc2b64059901a 0xfdc295851d0abe 0x1564441889d0942 0x140c2de83bb0aaa))) (q (q (w 0x1dc090821702c2 0x1d1445380c5031e 0x76c0ee82eb05d2 0xc5c18982cb05be) (w 0x424029886900b2 0x209c02b88910d3a 0x214c10583751442 0x20f202cc8531a0a)) (q (w 0x16642980591982 0xecc4cc81f305d1 0xf340028712812b 0x140c018840a8417) (w 0x375a106c44b0242 0x160c106816102f6 0x3140c78197113a 0x17642ea82eb05d2)))))) (q (q (q (q (q (w 0x199c02c80571122 0x2fb418b88270596 0x15c44881090d3a 0x14ac4c043ad901a) (w 0x140c45888830c96 0x15542ac849f0966 0x14c2ea85d702de 0x5ec18283d08a1b)) (q (w 0x14c118850d0f36 0x1e6a182c0571122 0x3446e945cb82de 0x209c02b88910c5f) (w 0x209c4ae8375060a 0xdd41d6883d060a 0x31844fb464380b2 0x5ec1e88a731aba))) (q (q (w 0xfc441850d0f36 0x17642ea82350462 0x15c448837500a6 0x7aa286c0590c86) (w 0x7ae09081610a06 0x24cc03b82eb018a 0xc4c18b81db0596 0x22441ba81090d3a)) (q (w 0x1434413864300ae 0x1e6c0bd8cd28c87 0x20f4317895c8cb3 0x209c02b88910c86) (w 0xc1402c450d8a1a 0x1646e58da88c87 0x16bc44e46f98a1a 0x10e44f583f71162)))) (q (q (q (w 0x1a642d685a50822 0x175c0df81c7114e 0x1d7602b88910bb2 0x109c0bd82050241) (w 0x1b434c85ad0f36 0x71c3ae88a700c6 0x17642eb809d037e 0x16437c883d0a1a)) (q (w 0x140c44180571122 0xe9a4c0c0571122 0x8c44c08a218206 0x190c02b8891046a) (w 0x24124c0c80d0df2 0x474107852d195a 0x14c11a8231018a 0x16ac2cd843c920b))) (q (q (w 0x1c43cd8745095e 0x166e031807700f2 0x20c5028afd0b95 0x48406d8205120a) (w 0x14c225822b0b36 0x81601f88831a0e 0x190c37c89811442 0x15c44882350462)) (q (w 0x27ac458444b80b2 0x169444e84110b5e 0x65c0fa86990b5a 0x36cc17481bf114e) (w 0x17642eb82cd1332 0x36022cdc0571122 0x32c410683bf078e 0x3140c78197113a))))) (q (q (q (q (w 0x22e44a682eb05d2 0x166c41e83ad118a 0x143402c80571122 0x8362258827101a) (w 0x834084859b1079 0x143402b8891101a 0x1962106c44b104e 0x32b21d6c7bb1a8a)) (q (w 0x160c441889d0a5a 0x199c499803b01ba 0x1754189831703b6 0x1fa21dfc69d0bb2) (w 0xb1404f84ff0066 0x1e410781dd012e 0x1eec6a2879b02f6 0x1fb41df839b0a9a))) (q (q (w 0x1a74029845508a2 0x24cc03b81ea812f 0x7ae34e831303b6 0x25c0f5839b0759) (w 0x253431782ef031e 0xf346a2879a812f 0x1a7c107871100f2 0x124056818f0046)) (q (w 0x266418582e9037e 0x25c41e82cd12ba 0x15c448805310d2 0x83422588270a1a) (w 0x4246d7405980b2 0x15c448805901ca 0x16622588270a1a 0x311404bca171105)))) (q (q (q (w 0x25e06f809683d7 0x20343ae81f71335 0x22440f5883d06fe 0x1ac487420d80ae) (w 0x5ac1d781ff00d2 0xc3c18482d5140a 0x203402c8869041a 0x209c0f5883d06fe)) (q (w 0x22446e980571122 0x146c1e441eb80ae 0x220c1fb8b4b1aba 0x22442ea85db0a06) (w 0x25c662889d00ae 0x209c0f58059067a 0x7ae1bf8db2812f 0x214c04b834d00b1))) (q (q (w 0x37c46284fc812f 0xc141ba8059067a 0x2ebc41e420d812e 0x7f40dd875d0d1e) (w 0x341c0908063005e 0xbdc0c7880d0456 0x374c1068059067a 0x25a106c0571122)) (q (w 0xc12102c20d040a 0x8140818109074e 0x15c44882350462 0x233c4da4205812e) (w 0x14c68383d106ea 0x209c04b8059067a 0x12b45004053840a 0x22440298dd280b3)))))))) (q (q (q (q (q (q (q (w 0xfdc5a5405380ae 0x25e1fb88f480af 0x8161bf833d1a09 0x26d2106c17319ad) (w 0xf42115c9610cb6 0x34c382423182ee 0xeec1a88dc2846b 0xee409c83b2858b)) (q (w 0xc16079870285df 0x74a162c2c50771 0x9960fe820104ca 0x1b9a1d6c04d03f9) (w 0xefe37083af8d56 0x22ba1e3c6b10d89 0x8f431b43c98c62 0x174c63188508897))) (q (q (w 0x249c16244518b9a 0xd2c0ce82f0858b 0x2c44626877688ab 0x1436149896689fb) (w 0x19722a6cd1f0e59 0x2bbc49d4325864a 0x79c2d4459b8862 0x1b744d583d48b97)) (q (w 0x1aac5f783168bab 0x62411b45d78cd2 0xc5c18c83950732 0x17745f845d980a6) (w 0x2fa22edc6df17a2 0x174432e462f803a 0x120c31846438ba6 0x26c445b465988fe)))) (q (q (q (w 0x1ad45c946f98b9a 0x120c35984428e8b 0x17ca3aec6ed0dd6 0x65c41882f10492) (w 0x1eee1cd83d48f37 0x1f823f4c6150dd9 0x6442c247e187ee 0x1baa3f6c197059a)) (q (w 0x1582406c6b50642 0xa3439645618eae 0x53419448278526 0x654489414d82a2) (w 0xc9c32e483d81a6 0x2f1442c43278612 0x214e02988170fa2 0x2942434ca7305ed))) (q (q (w 0x17dc48f833d02ce 0xeb602383ac82cf 0x13c4024804303f9 0xd469043ad875a) (w 0x62418a48838b06 0x359c17548918316 0x6441ab82f0913b 0x22c63018b62914f)) (q (w 0x22e620d80690871 0x2d609280e90169 0x10ea092c2991a11 0x4143be48f58086) (w 0x24ce2d7857a920b 0x1c0c013802103f9 0x180c0dc49619a9e 0x24ce2b189329303))))) (q (q (q (q (w 0x208c47488290d0e 0x14c11b49ab9042 0xe5e0298396846f 0x206a4c5c0531315) (w 0x14c4d2481b80a6 0x276602989d8934b 0x27ca4bec05312f9 0x14c54a49f380a6)) (q (w 0x2a560298ad49443 0x2aba49ec0531279 0x14c5804aaf80a6 0x260e02989829573) (w 0x297a56ac05315bd 0x14c0064a5f80a6 0x2b7e0298b46801b 0x24da55dc0531575))) (q (q (w 0x14c5ac493780a6 0x4e029801295db 0x2a8200bc053002d 0x14c5564aa180a6) (w 0x2bf60298c28955b 0x32a2559c0531565 0x14c6554b0180a6 0x1d860298760965f)) (q (w 0x1972029c05313d1 0xb4c19349e985a6 0xc961698324864f 0x2d1e5d180ad1215) (w 0x27a25a9c0f90ef9 0x3440049e98d62 0x2d8e14d863696b3 0x1b2e5388a7d0d95)))) (q (q (q (w 0x2b7a538c4bf1569 0xda43458a7d985a 0x2dd606a8776956b 0x2dfe00680170fa5) (w 0x31da365c5df0d95 0x2e4e0d685bd0d1e 0x2d6600b801316b1 0x16f40d485fb0af9)) (q (w 0x19e033843a978b 0x1d925e6c07103dd 0x85a5e8c00d002e 0x100a5f0c7610352) (w 0x2fa61ed83d5072a 0xd8c55c84031671 0x55c0ae4b3997d2 0x34e2048c0ff0122))) (q (q (w 0x195417441579776 0x2fc62d98cf497d3 0xcfe19f834b0e19 0xbf25f4cbe90d8d) (w 0x15c2600c18b030e 0xd0c1da4c278abe 0x1a3c0d68bf08687 0x24be082892e97e3)) (q (w 0x30a615482b5046d 0x311634781ad13c1 0xe7e1d0839f046d 0x313627484d50a11) (w 0x1abc2884c618d42 0x2416482884298ef 0x3442654c34b1ad1 0x4c5e84cab85be)))))) (q (q (q (q (q (w 0x2dfe0098b7e97a3 0x3442658c395046d 0x19e45314cb585ae 0x2ac44964cd39a22) (w 0xe5a66bc68b06d2 0x33d66a983db0562 0x83a658c3991961 0x2b9268fc1d700e2)) (q (w 0xfe46ba4d218d36 0x34e630a86e89a67 0x303263cc39f18f1 0x303634d8d3b1502) (w 0x18ca6a7cba10765 0x2ae41ea4d538c2a 0x62c68887e69acf 0x334e2db8cd29ad3))) (q (q (w 0xf5a22ec45d086d 0x263c3f94d7595fa 0x26926c0c1870f92 0x5f42d44d998202) (w 0x16926d3c5b902fb 0x26444504da99502 0x5943df4daf9a46 0x22fc29c8dae9b8f)) (q (w 0x31425f88571782 0x372e6a087ae9b5f 0x3736080810501f6 0xb5c4ff85d915a9) (w 0x263c0d58dcc9ba3 0x36bc34b86851ba2 0x1ea26c0c0c51b02 0x4046d7c55502ca)))) (q (q (q (w 0x3354522878a9b9b 0x14b46e680c51b5e 0x317c4f94d819b02 0x318450b8d8098bf) (w 0x36be2ae85a89b03 0x373617d8983144d 0x374e5e08a65117d 0x2dc08280db10e9)) (q (w 0x12fc63088571ba6 0x27cc65889409baf 0x29944764dd986ce 0x2e443a4ddb897e) (w 0xc4c11b81db0676 0x176465886691282 0x376c5a289e1034e 0x215c6e98dd71bb2))) (q (q (w 0xb5c63084bf0fe6 0xcee07288c88173 0x21624a0c2d718bd 0x317e25f898314ca) (w 0x159405d89e3046d 0x2c4c6228777034e 0x1a146e68c5f0f22 0x6245728b15196a)) (q (w 0x2e434b831903b6 0x69c58949e385ae 0x6244f189410bb2 0x2e434b833b0632) (w 0x2e66c082d7142e 0x8522ecc16b18e5 0x8dc15a89e39b22 0x298c1418a81092a))))) (q (q (q (q (w 0x19e418985b911a6 0x2c4e34b831905ba 0x2a5a48cca651231 0x20b437887c30b7e) (w 0x318441584bf14b2 0x318441584bf1232 0x360405c8a17102e 0x1f0e2dc8c888173)) (q (w 0x21d248cc1a91329 0x1692532c0f901fe 0x5cc5f34a978c42 0x2f9e311864a962b) (w 0x10da62fc07110e9 0x18345484cb588be 0x17dc2de857c9523 0x2b144ca82369b03))) (q (q (w 0x85c13b898313a6 0x3e43e949d38426 0x25ee295897a9b9b 0x1df246fc0c511bd) (w 0x33726e9c07700e2 0x11c43034dd7897e 0x181a6ecc5810afa 0x11c435483710dea)) (q (w 0x15f433782d904ba 0x331456482fd0b02 0xdc60d685bf0d0a 0x2b0e25f88371586) (w 0x2b0a6edc9fb0af9 0x2e46268dd712f6 0x28260628a089587 0x375c56188a306e2)))) (q (q (q (w 0x5c46394371989a 0x37761bf893a9587 0x46c16c840307b5 0xda43788c2d05f2) (w 0x5c44de4ddf8d0a 0x227c6f1c52d1bc3 0xda4337884d172a 0x379634282f705fa)) (q (w 0x377c44f8de11099 0x21326efc52d172a 0x36fc1b4855502e2 0x375c6f2852d1bbe) (w 0x1ba430585a49b7f 0x1e5c3778aac9bbf 0x5bc3da889f109a 0x155451d86cd02e2))) (q (q (w 0x36fc0c38dd70a5a 0x15f26dfc371189a 0x1b4e17b8ac90da6 0x274e0d6894513a5) (w 0x1dc03883ed1261 0x16fc0d685ab13a6 0x313434284d51b7e 0x2e846a9437186e2)) (q (w 0x15f401d89fa8b7f 0x19bc17e89318b02 0x108427849fb8cd6 0xb640d382368843) (w 0x36d26a9c2fb05ee 0x25ec40a4db58bca 0xdc441683710172 0x15640b9878a9b7f))))))) (q (q (q (q (q (q (w 0x39454c80c519aa 0x12b446480f10f52 0x205c05c8371102a 0x1f0c5ca86f11052) (w 0x19fc6b088230d26 0xdc4630882b1b7e 0x2a661bf86ec82e7 0x1f0c30586f1102e)) (q (w 0x20544788b251942 0x5cc630882b0cfe 0x2e61b88dbf0172 0x25f20b9c26f0dd1) (w 0x1c41f643718816 0x16f44e98d8100ee 0x15024e9c1ad0b56 0x180c1cb45138a26))) (q (q (w 0x278a6dfc6db07aa 0xb7446984951852 0x278e0ee8d1119a6 0x2d4a669c3811a9d) (w 0x182c2d34b5381fe 0x37860ee8b129a9f 0x369a6f2c41b19c5 0x3fc6e64de783ba)) (q (w 0x37a653d83e89b9b 0x2d6a0f7c27703dd 0x28fc3de4b5b867a 0xe861d0831c9bd7) (w 0xc626f3c6971bcd 0x1a043544ded81f6 0x61c0c482109bdf 0x369e3498da69be3)))) (q (q (q (w 0x353a6f9ca370171 0x18ac37e4d4f8822 0xd8c1cb86089beb 0x18260bb8cf506d6) (w 0xf4a6fbc4ab12cd 0x37e615f85ff1962 0x3e607c80ff0eed 0x1fc26fdca811941)) (q (w 0x1fb26c0c1871b02 0x65c47e47ed832a 0x1086079842091fb 0x267a6fec279126d) (w 0x267e3128499093a 0xa0c142896b14d9 0x166a6ffc62704fe 0x2b1a700c4ef01ca))) (q (q (w 0x12bc5694e0380da 0x16d42dd88989c0b 0x38266eb88209c0f 0x335c17b8b4f19b1) (w 0x2a4a5a7c67f1c12 0x16d4703882307ee 0x19fc3548b4f1ac2 0x33642bb89209527)) (q (w 0x208a2bbc67f05ee 0x16c42bb89219186 0x19fc35484bf1526 0x2a4e5b788208aef) (w 0x14b454985b11241 0x1aa42bb8b4f86d2 0x24822bbc67f097e 0x15dc34984bf121a))))) (q (q (q (q (w 0xda46b088229c0f 0x15de2bb86931c0e 0x1f24549851b126d 0x9e433f8a7d0cfe) (w 0x298253ec3db07aa 0x1e1c11b86b905b2 0x29f42d88921185a 0x12fc1ea83db04f2)) (q (w 0x46c5a7867f0d52 0x298633f84bf0d52 0x23a2516ca2d1525 0x1fe4411881505ea) (w 0x29f62b386db0d7e 0x36fc4618a3b0f6d 0x28b453e8c2d0236 0x19fc25f86dd0a36))) (q (q (w 0x298434b86930cd2 0x28b41b48920945b 0x12fc2bb8a610d26 0x21322bbca371be6) (w 0x213c2d889219bae 0x19fc35484bf1186 0x2986461884e945b 0x12fc2bb8a2d0d26)) (q (w 0x267e4cf8dfe8aef 0x15dc3788a37102d 0x3e40db86d2945b 0x2e243d6899f022a) (w 0x1bbc33f84e9105e 0x328430585b10de2 0x2b5464b8b748da7 0x2b8457188471502)))) (q (q (q (w 0x15624cfc7d105ae 0x267c3698a7d82c2 0x19fc25689211942 0x298437886ef10aa) (w 0x15dc37884bf145a 0x2bb22bbc5770d46 0x5e455d83d906c6 0x22446b346a38736)) (q (w 0xf7e1ef8d328da7 0x61617881851061 0x6e2490c67f1841 0xb343c2499f84aa) (w 0x28b607984ee8f0b 0x31323ddc1770f75 0x26042c045778aee 0x337a4c0c6870af6))) (q (q (w 0xb746974a618d0e 0x251420182149527 0x100c0298210969f 0x158c3d181ad1232) (w 0x2dd60e384309233 0x2bd60bb810115e9 0x35d2610c6871141 0x188455c4c4d872e)) (q (w 0x24e457e4cdf8c8e 0x3540f387769a67 0xb5c42382fb0632 0x17fc11b4d678d36) (w 0x299e1578a669b7f 0x15da5d6c69b1759 0x188c3224577942e 0x34dc126857c8c8b)))))) (q (q (q (q (q (w 0x353e0df8d4e9bff 0x1c1c2be8c050fc9 0x1bbc33f8abd0ce2 0x323a383c5bb0bee) (w 0xe7c40d47e58b5e 0x323e385833e980b 0x11f623e82631221 0x2d1a703c7ed05d1)) (q (w 0xb3c4884b478096 0x382e195836e9c13 0xcfa1d0c1e30741 0x183c164428f851e) (w 0x183e0c882e88593 0x7fa1d0c69b0741 0xa146ce4e0d80d2 0x2e0a049c093011e))) (q (q (w 0xb5c5704285806e 0x2e0e0808dcc95c3 0x303a6c0c18d1b01 0xf8c37f4c0f8d36) (w 0x1bfe120894687c7 0x242a1dec3bd165d 0x1afc4d5490b9746 0x2d626380b4928f)) (q (w 0x26924d5cc2d1aa5 0x14e44e749a59802 0x2460078090939f 0x27ea597c17719e9) (w 0x17346da465f8cbe 0x81e2e6820693f7 0x248267ac6f31bf1 0x16cc48c49218b76)))) (q (q (q (w 0xb262e782c89233 0x2b52049c27d0125 0x72c4cb427d9802 0x175e33a85d6932f) (w 0x278a56ac38717f9 0xf843ae49e38b6e 0x14565e9851487c3 0x274a3aec6871b01)) (q (w 0x113c04849d38d0e 0xf865e983e08123 0x248268cc6931a31 0x338a490cc910cd6) (w 0x1bb26a9c4a900d6 0x1ae46df4cb99972 0x36ca6c0c6dd0dbe 0x12545da4d9d86ea))) (q (q (w 0x278e6c48d3b13c6 0x10e2319c2490c65 0x29e25dac4371aa6 0x36e26a9c68b06ca) (w 0x23526dac2d70202 0x8e439648d582d2 0x226c1fb856c9b73 0x26aa2e8c5cd0ba2)) (q (w 0x353c37649ab9306 0x102a6dfc4ed013a 0xdfc6df446788ce 0x19ac33c83169b9b) (w 0x1f9412a8d369bf3 0xdd43764e0f8ac6 0x169c33c860b063a 0x13bc20880e50b52))))) (q (q (q (q (w 0x26aa708c69b09da 0x2de411b49ab8d16 0x30325bcc68b1306 0x65c0c24c0d8506) (w 0x370c3f4870c830b 0xbc40d088609c27 0x1140e9445588aa 0x2186316891483a7)) (q (w 0x2f4629e853f17a1 0x322642486f11911 0x24de1eb82ab126d 0xc6270ac2ad07ad) (w 0x213270bc18b0312 0x60c2ac4e19869a 0x14c438184431c37 0x387643788af0a42))) (q (q (w 0x242a70fc1e3046d 0xa3c1dc4e21875a 0x654132428f876a 0x1a6c70b8c049c47) (w 0x57424680a69c4b 0x37f41ed4e278116 0x35a45894dfd87aa 0x298a589c1dd0b0e)) (q (w 0x35a62dc8de700ba 0x379e29e853f10d5 0x1f0a714c279046d 0xa5c6e147c38de2) (w 0x169c4698a0e852f 0x233c37383750c16 0x283e34d8e110ca6 0x38461f683e914c5)))) (q (q (q (w 0x1c32606cc0d1b11 0xeea715c34106a2 0x144214bc3b5052e 0x38b626285118d66) (w 0x38be1a283570e19 0x6845b283fb1269 0x13146968758926b 0x1214718c4ef0e66)) (q (w 0x16b433c8d2e9c67 0x233c208860b06ea 0x1a6c27784f311fe 0x182c54f84ec9c6b) (w 0x20a254fc6ed119e 0x353c47f4e378b6e 0x36a66d48a6c9a9f 0xd2c178823b0775))) (q (q (w 0x233c2db8dcc9c73 0x25726e6c37f0dfa 0x4fc6394e3b869a 0x36fa71fc6cd1c7b) (w 0x1342794dbf919e 0x25a2720c0f3061a 0x377a2a3ccf90a8e 0x377e33486710d56)) (q (w 0x19d43558c191b45 0x30663558bef0ce2 0x3624208860b1201 0x65c4d749019a76) (w 0x368e14c8200935f 0xf9a721c0e51c69 0x100422b8013002e 0x7745074e45880e))))))))) (q (q (q (q (q (q (q (q (w 0xfcc6f24e478b6e 0x2fe26f2c43d0876 0x13cc47f87330906 0x392602e831297f3) (w 0x233a60cc1e31831 0x2fe447f84ef04e6 0x65c0c880c297f3 0xd441a08e129c97)) (q (w 0xb347254297852e 0xc40504e139746 0x19a206c40d006e 0x131427740678962) (w 0x1cb439185469c97 0x2fe45a384ec8a8f 0x7425a3cba3098a 0xbbc1748b8d03e6))) (q (q (w 0x2e8c34f8721069a 0x7ce4b4837f059a 0x18dc31a85e915ed 0xbbe3ac88270952) (w 0x12a638280ef0e65 0x2f1a2f4c02305d1 0x209e25d855916fa 0x266257bc139166d)) (q (w 0x209a5e3c38d0382 0x2fe4079870515ee 0x2bde06380cd059a 0x2442680c29b1a01) (w 0x3ec6554e4d8a62 0x29ae5358b1a9957 0x227258dce3b0fa5 0x2276375894d0d56)))) (q (q (q (w 0x38ba62fc07718bd 0xf2c3f64e3b8e16 0x3cc5c74e4f9226 0x20341668e4f171f) (w 0x17fc1d082369c9f 0x1b7436f86750d72 0x39460628b3a8743 0x394e344818510ba)) (q (w 0x2d1c6b283ad19c5 0x196c168802507e6 0x65c59b885d05e2 0x1cc43bd4b479746) (w 0x338e658881a8ef7 0x2574174802303e5 0x17fc62641f3859a 0x313636e86df0d72))) (q (q (w 0x38bc06380cd0e15 0x29d272bcb8f1cab 0x1a1c3f24a758bba 0x396e1668b369cb3) (w 0x2ae272ec33d166d 0x397e1ec83db04f6 0x1dfa5b2c0cd16c9 0x126c2a54e6181ae)) (q (w 0x228224dc15902aa 0x1fcc1448d33187a 0x398e5a0864a987b 0x398c732c49f0aa5) (w 0xf4c28d86ab06ea 0x2ce436f86db02c2 0x1fcc34482bf19ea 0x398e0bb8ab299eb))))) (q (q (q (q (w 0x383e2fb85af1c1d 0xfec20985211bc9 0x12bc702843b0aa6 0x3994325455380da) (w 0x1b7c28d8de70c3e 0x1fcc1e98cb10bfe 0x37960b288dd1082 0x123424580911afd)) (q (w 0x1b6c32586690ce2 0xf5c1cb839d0bfe 0x35fe30f8e6302ee 0x1e0a685cd0b1081) (w 0x39444dc4e65895e 0x12bc036843a9373 0x342c559817b0f3e 0x342e40887f30832))) (q (q (w 0x2102030c0611671 0x2ae403083cf879e 0xf3a030c4190fe6 0x342c20c806119ea) (w 0x45c40d40618f7e 0x23744208ab30732 0x22ac3f9836b1572 0xae41e1881a879f)) (q (w 0x210455981171bca 0xf3c45587f311ba 0x572030c7bf00c2 0x22471381550a32) (w 0x383c59b88a08787 0x1a2419e8abf1156 0xb3417186091022 0x1fcc0308e631082)))) (q (q (q (w 0x30f46ce83d6879f 0x1e7c6cd88a08a33 0x35fc14482c31a66 0x31346f385191156) (w 0x398c4088841079e 0x1fcc34481770c12 0x21a43e4406180c2 0xbe21e7c187045a)) (q (w 0x13942c14519834e 0x2b7a434c1b309cb 0x146c0974adf82ee 0x37c1808cd702f6) (w 0x4be3df81650fe6 0x30f61128229074d 0x33d60bb80df0601 0x2be2685c4b30f2d))) (q (q (w 0x31aa6f2c315037e 0x187c2718e450d6e 0x39462fb8ca11926 0xbdc33a8b4d0db5) (w 0x2f1c72b8912969b 0x3140b34e57859a 0x139a0b3c68909ce 0x2f9a29bc5830a6e)) (q (w 0x2f9e1b18ab915fa 0x176a733c0df05f5 0xda434485db9676 0x15c2496c92d0ce6) (w 0x360259dc19907f6 0x2a9c57c4d819572 0x1dd2553c41909e6 0x26bc44f47758e46)))))) (q (q (q (q (q (w 0x13845d34e69901e 0x2dac59b8bbf07e6 0x2de25b5c55f032e 0xb0410a4e6b9a1a) (w 0x2604222840a9cdb 0x39be1568ab89303 0x9449383ad0e15 0xbc432d82cf05a2)) (q (w 0x65c5d88b3710ba 0x230c18388ce9ce3 0x1e9a739c9e511a2 0x2ec457b4e7580aa) (w 0x2e8c73a81970946 0x229457b84a29ceb 0x128e3158ba31012 0x154425384a10885))) (q (q (w 0x4cc09d8af79c5a 0x8c3818705104e 0xf2c5d1895d05d2 0x1e2273bc2cd1c82) (w 0x15546bf816f0586 0xcf4626851b17a2 0x202c3e286891cee 0x395a73cc7fd02ee)) (q (w 0x2cdc5d88e7b9746 0x39d42518e79032e 0x128e73982cd0c56 0x1e2473ac17b1565) (w 0x1fec3fe87a71a8a 0x185c5b54e798f8a 0x230c673865b098a 0x331c73ec6bf16d7)))) (q (q (q (w 0x1ff273fc62b1cf2 0x1f14740c7fb1cc6 0x333c3158e7c9d07 0x12a273ece7f1d06) (w 0x146c0c280c7019a 0x39fe0b28555104e 0x39d40b08e650ab1 0x399673f87ab1566)) (q (w 0x331c7328e7f0f59 0x1e92732c1971762 0x65c5d88e651cfe 0x20e2732ccc71cf2) (w 0x2fdc6bf4e799cc6 0x14fc2a88b7f095e 0xcf4626851b0a7a 0x39e47318177168e))) (q (q (w 0x2ec40a5862b0d12 0x2e9a5bfce81032e 0x4d41ab88311c5a 0x155425384a10272) (w 0xcf41d0851b0aa2 0x213c4178101168e 0x18ac34486bf16fe 0x65c5d88ccf0296)) (q (w 0xe867328e7d1d02 0x1f343f3839b0fb1 0x39941d081890fa2 0x66a1d0c4a31cfa) (w 0x39dc72b880d06ae 0x226c1668bc70796 0x35143cb419b90c6 0x20dc7318e750f6a))))) (q (q (q (q (w 0x1f8c403884d0336 0x9bc3bd419b8742 0x233c37684ed0906 0x2f4c1bf896917ae) (w 0xe861668e731952 0x32ba251cdab0f4d 0x18645ed865b1952 0x2be467388d11186)) (q (w 0x2c825bfcbd717a6 0x2dfc0b8834d1ce2 0x187448a4b7f998e 0x1cbc48887731952) (w 0x12ec5be8ba50942 0x2f4c0b88b210ab2 0x2ec6663862b17ae 0x2fde2508757124d))) (q (q (w 0x18ac1d08b7f1761 0x2df45fb43a18336 0x5c459085590976 0x218c4038b7f97ae) (w 0x66e0cd83a11136 0x1ff402a8cf50f4d 0x2ad21d0c7c50ff2 0x24b606f892d19d6)) (q (w 0xf625d8c7a90f5a 0x36041568bf7873a 0x31360bb87c90d12 0x22c6bf836b134d) (w 0x127c257878b0586 0x14f429f855116b2 0x208c0bb8c4d0a36 0x313634487c9102e)))) (q (q (q (w 0x31243258479134d 0x5d41578089195f 0x15642a9849f0f1e 0xfec03580288aa7) (w 0x1d6438280298332 0x4ec29084130836 0x15446798531027a 0x333c24f8cae999f)) (q (w 0x5bc3c782af0112 0x2de4310855302c2 0x1f4406f86891a1a 0x89415789a68aa7) (w 0x2c4451e81ba995f 0x1f4411b82d910a6 0x214c2ff8bfa90a7 0x187c3c7808b195e))) (q (q (w 0x2e2c24f84af02c2 0x14f429f85510aaa 0x24b442785530a36 0x2ec462686bf01be) (w 0x367c5e983cb1746 0xe860cd83a100aa 0x1ea46a28e750f15 0x154e40a87c9102e)) (q (w 0x1ccc05680b10169 0x2ec600d80b58952 0x20bc0b2837d104e 0x154c663892d0f5a) (w 0x154e0cd83a117a6 0x205a5fdc51b1475 0x313640a87c91cc6 0x1564675c4af0f1d))))))) (q (q (q (q (q (q (w 0x20bc6da816102ea 0x24b634480df125a 0x154c0cd83a1189a 0x230c1378c528743) (w 0x233c376809d104e 0x25c41bf817101e6 0x98c71545539016 0x1d5c6868b7906ee)) (q (w 0x12ec250851b0a42 0x31360b885590aaa 0xee21bbce2b06ed 0xddc1bd8c538516) (w 0x2df43ab82c486ef 0x156425d84a1058b 0x20645eb882506f7 0x102272bc7f902e2))) (q (q (w 0x8ec2b9856f085e 0x244471583bb0dfe 0x1d5c6868b7904c6 0x15642aa84a10a36) (w 0x2f5c0b88b7d0976 0x1afc3ff87c51016 0x5d46da442f8c56 0x2e8c1bd4d0d81be)) (q (w 0xdee5e98bd702e2 0x66c1d08e57085e 0x15640c182c48743 0x5c46dac4bb085f) (w 0x1b46d14e5797ae 0x15456f87b49b47 0x345c41b4adf8fc6 0xeea56fc82115be)))) (q (q (q (w 0x39ac49382631c56 0x2df4250851b0eae 0x2f5c25d85590aaa 0x208456f884d02e2) (w 0x226c3f18863100e 0x269a0cdc19b0742 0x29321d0c2c30116 0xe04629486386d2)) (q (w 0x2f9c20c8cc89137 0x14dc40483ef1c8a 0x1adc1b583691c1e 0x31ac48f86710ce6) (w 0x249e3e285f70d12 0x2f9c6bf8e731011 0x2acc16184b50ff6 0x5bc0b287890f4e))) (q (q (w 0x146c5e8855502c2 0x1a243e287fd124e 0x381a493c19b0bee 0xb345c783cb070e) (w 0x2f9c44887cc95bf 0x58450a808098a7 0x124425a848d0ab2 0x2342248cc53093e)) (q (w 0x20bc42789e51806 0x383c7228adf0922 0x331c34482e302ce 0x19a42fb895117a6) (w 0xcf435b86b90ce6 0x1aac3758375123e 0x2c94664416798d6 0x14dc57e83ef0c96))))) (q (q (q (q (w 0xda41b58e0f0f92 0x19c448f85f70d12 0x124663586b90ce6 0x139c32584b51c89) (w 0x5bc3c780df055e 0x192c1578cea8a6f 0x39ac29b8559093e 0x59c24887d1102e)) (q (w 0x1aac35b86e70c16 0x17dc3448c6b0ce6 0x2e3c5ea87ec82cf 0xb341e58adf05d2) (w 0x2b3455c449197a6 0xe843d2453782c2 0x115c0b781650032 0x14dc00a800b0022))) (q (q (w 0x58429f853d06d6 0x440b780188743 0xb0c69980150016 0x1aac373860b0c96) (w 0xe862fb83a1157a 0x96e052825b134d 0xdbc705832d02a9 0x20bc080825b0576)) (q (w 0xdbe171833d0922 0x1aac11b8bff0dcd 0x32bc1b78abd1272 0x5943c787ad0116) (w 0xe843e88b8b02de 0x14fc29e8cc70bee 0x2f9c5ac436f82c2 0x1f221d0c3690f92)))) (q (q (q (w 0x192c699818709ca 0x19d435586e70c16 0x1a241d08abd0ce2 0xe8629f853d0bee) (w 0x19c433a8869046d 0x32bc4c18abd1272 0x5943c787ad0116 0x1f4440b8b8b02de)) (q (w 0x58424f836f0742 0x14f429f85550aa2 0x17dc34481670a36 0xc720b3c19b124e) (w 0x1f3c325436f9706 0x182c0b883bb0512 0x31ac35585f70dce 0x26a21d0c91f067a))) (q (q (w 0x59c1d084e58a36 0xabc11b41678336 0xe865768c468337 0x5bc0b287890f4e) (w 0x1f143fe83631572 0xe843d4453782c2 0x2ae40b781650f16 0xe8640b87c906c6)) (q (w 0x1543fd8cb10f95 0x2923e5c7fd0f8a 0x1e9c3e7c08902f2 0x2ae43c48aed0f96) (w 0x203c3fe89c706c6 0x31cc73447cb8f8a 0x74c0fd4869867a 0x64c1498bbf0402)))))) (q (q (q (q (q (w 0x2f4c02a87450e62 0x74c3e787a883a7 0x2df43ab84430e4a 0x2ae43c5826315da) (w 0x205c3e489c706c6 0x1f2c43488291042 0x11642ee85590306 0x974302847908d6)) (q (w 0x1ed20e9cbd3198e 0x20dc55c816515ea 0x26bc24887e3109a 0x14dc1d08cc7067a) (w 0x11ac23c81d302c2 0x74e2ee825d0c0a 0x16942d181e50855 0x2ae440483a18b92))) (q (q (w 0x1f1440787fd14d2 0x18b444f446b89d2 0x156419e88691ca6 0x1f2e63988288a6f) (w 0x1b9c305846b0a6e 0x19a433886730d56 0x1a840e986890db2 0x213456b8ab88f9f)) (q (w 0x124472988370fc6 0xe8455c4869867a 0x21a440b87c91652 0x182c23587cf02c2) (w 0x19cc3558cc70dce 0x1b644a886690ce2 0x1a8434484e903a6 0x12b41e58cce83a7)))) (q (q (q (w 0x5943d680df125a 0x2144422868918e6 0xda43fe884d10aa 0x269a0e9c16703a6) (w 0xe86576808d02f6 0x271c2ac8789093e 0x168a235c7c5088a 0x2344d3848b0b92)) (q (w 0x5bc3c486d995da 0x2ae4404846b02c2 0x203c3fe8a6906d6 0x1e2a235c4450f8a) (w 0x12cc1b58ab90742 0x20a440b87c9093e 0x182c23585370ab2 0x1aac35c86730dce))) (q (q (w 0x111458c86690ce2 0x1e2a1d0c6a10d12 0xdac55c816f0db2 0x21a440b87c91652) (w 0x182c23583a102c2 0x19a43508cc70dce 0x1aac33a86730ce2 0x1a242228b190d72)) (q (w 0x103461285a28743 0x37c04684e70b92 0x31cc0b0816f0f1e 0x1b9c534860b109e) (w 0xdb43e8885516f2 0x19cc35583a106d2 0x111458c86690ce2 0x59c350868903a6))))) (q (q (q (q (w 0x2bb404689a683a7 0x5bc24f8789011b 0x2ae42aa855102c2 0x1ff45e8836306d6) (w 0xe8629f851b0f8a 0xb4446c80cd1c41 0x594178865b059a 0x213440b8197166e)) (q (w 0x2cdc43089ae881b 0x11ae5f58c3f16b2 0x941d681511215 0x196c4a682d111b2) (w 0x21740cb8b3705e2 0x23455c40258922 0x1f24046c36b06c6 0x127c41484b30f16))) (q (q (w 0x227c0468d0a86c7 0x11ac1b180250fc6 0x58424f840d198e 0x23619e85550aa2) (w 0x2341b486cd10a9 0x146c29e853f0742 0x24da046c16703a6 0x35cc3c441d382f6)) (q (w 0x203c3e2868903a6 0x1b7435586eb06ea 0x2abc3d343638d12 0x15540b781650f12) (w 0x1f143fe83630a36 0x1a244dc818486c7 0x271c0e98796830b 0x1e2a1d0c7e3113e)))) (q (q (q (w 0x20a43e489c703a6 0x1b7c2ee83a1030a 0x1aac37583750ce6 0x17521d0c6890dba) (w 0xe8634483a102c2 0xeb641f80550f79 0x1b7433a8e670741 0x59c04683630d12)) (q (w 0x11ae0b083d48743 0x65c22d89671051 0x14de467856f0ada 0x8e429b8df7113d) (w 0x194436d85dd0c0a 0x1bac4a488cf0d56 0x11aa29bcbd3198e 0x15542a8853706ea))) (q (q (w 0x15540b08ab488d7 0xe8428d853f08d6 0x59c04683630d12 0x205c06f85da8743) (w 0x1b742ee8673030a 0x373c42686890dbe 0x2341b183a110aa 0x2b0c407408d82ce)) (q (w 0xa5c5be8756830b 0x36d40c242978976 0x5c45eb8bd3198e 0x13b2046c167011a) (w 0x196c46c85450096 0xbac45385cf04d2 0x153c09d86310c6e 0xaac5fb4185998e)))))))) (q (q (q (q (q (q (w 0x5943c487a704d3 0x2ae4639816102de 0xd8e3e2880f0ffa 0x31c32d8ba90e09) (w 0x64445382e9019a 0x2df413187591222 0x331c19e87f11572 0x2f4c3a28c730976)) (q (w 0x2ae21d0c5590306 0x1fc441f87bd15ea 0x31cc663833d0922 0xda41b187cb0742) (w 0x11ae0f187d88743 0x2ae40b28af50f79 0x329229bc7f1107e 0x229c1758a110caa))) (q (q (w 0x14c409d81850a42 0x1afc3668185998e 0x175629b833d0a8b 0x17522edc1011605) (w 0x175619e8cc70922 0x2ae43c582690f51 0x17543e4816f02ca 0x5841b483630ace)) (q (w 0x9a60b3808d0742 0xe8653486531c01 0x31cc19e85670a89 0x2341b1826910aa) (w 0x19b42d6454582ce 0xfbc4b084e7037e 0x1c142b1806b087a 0x106420d860b109e)))) (q (q (q (w 0xa943ac84430822 0x14c4290848519e6 0x21142b385510a36 0x17561e580df10a2) (w 0xb5c20c87f5109d 0x175428d882f19e6 0x1eb406f84ad0d9a 0x151440b81651306)) (q (w 0x31cc3e886890d7e 0x59c1b1826910aa 0x194c4614269811a 0x74c2ca436394d2) (w 0x1b7435586eb06ea 0x1a242aa85590a36 0x74e0b382690fe2 0x124472782e71cf5))) (q (q (w 0x15165e98cc70923 0x20fa0e9cc7303a5 0x34ba2cac8291a2e 0x1eec040460583ce) (w 0x1242334c1611576 0x19ce40788af10de 0x19cc3de8cf51051 0x1fc4334883f00aa)) (q (w 0x1bac1448b988ce7 0x1b742ee86ab0c6e 0x12b4366851b0dbe 0x59c33981610d12) (w 0x1f220e9c1d304d2 0x12b42ea4673985a 0x30644178545102e 0x1ae45348237109e))))) (q (q (q (q (w 0x1b7c36e86030d56 0x373c3e886890d7e 0x9a40e987fd10aa 0x1dfa046c08d02ce) (w 0x21bc16241d380de 0x60c25d8bd7115e 0x2340b3880f0ab2 0x234561808d02e2)) (q (w 0x59e06f84e6811b 0x399a134c17907b1 0xb1634480df169a 0x39da2eac0df1b31) (w 0x1eee71f86d99016 0x2a3470084eb11fd 0x11ac55c44eb8c1a 0x404514446b8782))) (q (q (w 0x4ec3d382eb0736 0x15442ac813f02ca 0x13ac404869b095a 0x201c3dd87fb0ffa) (w 0x2343fe86f3101e 0x139c2ee8b848f77 0x19d433d818f0dc2 0x1a2448b8e6705ee)) (q (w 0x373c3fe87f906d2 0x203c40385770f76 0x1eee04687fd0de6 0x370c0ce8a551951) (w 0x2c841da82670dfe 0x1ffc2a947cb869a 0x19b42ea87a68f9f 0xf419e84e7163e)))) (q (q (q (w 0xb5c1be82fb1a26 0x1fec3e287f9122e 0x60c3ab87cf0f96 0x2f5c25d85590c56) (w 0x15dc35f8b7d0dfa 0x1ffc04686a10d12 0x5c41d488071016 0x1eec0b88c9f0f76)) (q (w 0x3342548b468f77 0x1e6c73b8b6b018e 0x60c3ab876f0eb2 0x12a65be84bb0ab2) (w 0x1544178bb106f9 0x2c4414289848f9f 0x37c1b689831892 0x7a42d3484582ea))) (q (q (w 0x22c04480850856 0x18fc2fe85ff134e 0x1baa2fec6390c7a 0xefc355861d071a) (w 0x213c42285fd0dc2 0x5d4686882f1b3e 0x12a440b87cf0f5a 0x1a2427484af0f1e)) (q (w 0x155428d87d10f76 0x1d5c3bc8759093e 0x12ec5e785590306 0x1afc315884d16fa) (w 0x18f604686f310a2 0x13845df86511755 0xd7c10c81930492 0x18f440681410f36)))))) (q (q (q (q (q (w 0x1d5c39e876f0ef2 0x12ec2aa85590306 0x18ac4288bcf16fa 0x1bcc42687bb0d7e) (w 0x35bc6674219811a 0x211455886e08c7b 0x13f231fc0df0d12 0x29c052802b00de)) (q (w 0x22c65788530576 0x14f429f86d51716 0x18f424f85fd0c7e 0x2f3c2748d9f109e) (w 0x58442887d1109a 0x343441783cb01be 0x5943d6816f0f1e 0x1afc31586f30d12))) (q (q (w 0x2f3c2068025014b 0x21343dd86bf0c56 0x103604686f30432 0x1dbc3cd80a5102d) (w 0x2f3c25384a10eae 0x214442686bf0c56 0x2f7c5d340a58de6 0x3524418865508be)) (q (w 0x38b405244fd86ae 0x4fc09c81350aa2 0x2343dd8219081a 0x8665d184a8814b) (w 0x19ec3708b8709cd 0xda473382f70cea 0x1a242bb8829124a 0x1e6c0a08218881b)))) (q (q (q (w 0x60c3ab876f081a 0x2e8c35f88af113e 0x1eec63985210a36 0x2942ac85550976) (w 0x29404686a10dfa 0x154471684fc8283 0x9409f8139026a 0x2c4424f8b7a804b)) (q (w 0xbdc2a88c3f15da 0x146c29e853f1aa6 0x20a4492840d06d2 0x21543ce87bd004a) (w 0x15dc35f87f1113e 0x5845d180a50f76 0x960a0816502de 0x60e09f813b05e1))) (q (q (w 0x2c0210cc1970d9a 0xe6c235831705ba 0x208c40a840d8d36 0x3102254c78b0f52) (w 0x1e3441c867900de 0x345c733890d0242 0x38cc07284a906d2 0x33cc00183cb0822)) (q (w 0x1a2435f83cf0c7a 0x5bc0b08ba3011a 0x2f4c2a8851b02ca 0xa438143cf8406) (w 0x10407f84a90796 0x35c3e487a91002 0x110c1e780df01ba 0x17245e98203090a))))) (q (q (q (q (w 0x5940b78ba30d42 0x4ec09e85210a62 0x1d82014c08d0aa2 0x4f657686e104b2) (w 0x50401282190051 0x1a8437e80a50f76 0x9425680a5011a 0x80e1148b008053)) (q (w 0x10c444c881b08d6 0xe6c0808313037e 0xdd46df42198fc6 0xda46a98b010b92) (w 0x15145ba88211132 0x1e5c3da8219106e 0x9401487e3109a 0x1a840a0816f02ca))) (q (q (w 0x9605287bb011a 0x2d22014c06f0241 0xc12052c06b07f6 0x39020a0ccc70796) (w 0x331c381814111b2 0x14c42a841418796 0x2f5c21742198956 0xf3e34d85d4860b)) (q (w 0x96012837b0f75 0xeea182c1710609 0x203a148c3510522 0x2343fe86f318e6) (w 0x1c142f48dc886f7 0x12432d84c71c5e 0x279446188d10386 0xefc3058648885f)))) (q (w 0x16bc2b18e0f1bfe 0x10bc42743bf8bee 0x943448817077e 0x18ac3798851179e) (w 0x2f2a255c08d0d7e 0x71c46784f3166a 0x27944618419037e 0x9fb)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(18,9335079439121337229399),(20,720658413684662407),(21,7674638256168252850309),(22,103366240837765),(31,117110941851817),(41,1040433780048076967),(42,5838921759),(43,846776242526715989),(44,925781),(45,35737685082148),(48,5192923331156999137072963677511733),(51,62127104729095),(64,10604380193),(70,9445872493554278801495),(72,999912927468445831),(73,74357461319992923332534415),(74,19647332235249081842548777),(75,55531042136100),(78,4161200166),(82,62129185300485),(89,596742111554383391329491157126),(90,1787976885251334148),(92,92914571714612),(95,1121527164670107874),(96,16710811732),(97,1182075622925584638699248678375628351238979588),(108,1103508914581086358),(112,8117526774614708363397),(124,864778549764063296),(134,869295344739147911),(137,110016824881920224040419396),(146,35738154770449),(151,633901773822749759439239364728),(158,344407298648310698891864107393491863330961),(160,224855966801924),(166,36874451373274902995132439),(171,88859848212345678522023959),(175,549711270910478344306795102350),(177,4362567711),(179,9003002017000365523125),(180,67627347927078),(185,67074370428967),(190,74357498236005668575559814),(191,67625804243023),(192,761196308023378055),(193,51130847756321),(194,2515298595528262605121182192967713),(205,8892168410377017901201),(209,10773132750418941878276),(210,10773348923201055662084),(220,810742502202318980),(221,1026915284316102788),(222,1026919682631049348),(231,10846928735012546469894),(232,10847144907794660253702),(233,8855094760649968877680),(244,819750800968704134),(245,463906499438485545),(246,1035927981128999046),(247,1035927981732978822),(249,30830006747148843965628422),(257,58337681405925715883581585),(258,12684107831),(259,279807395833728110513388732462),(260,10805551189),(261,1744450652739608897727085804568580),(262,35738288988177),(268,925773),(273,1806001728584532012),(277,5704785973),(280,869299194305052831),(282,119989023840511190087385094),(283,102266259734690),(296,66800826099900788803485832),(297,9445800424966601416864),(301,62871669742819887916654734),(306,88859811120683203371794438),(308,9445602264932790034577),(310,30239925592079),(312,62127776063527),(318,74357940782199410422628500),(322,13221855373),(327,122105677222655503794348064),(328,35737148137504),(331,4169441585104243138592),(337,277330607695589446404865884176),(338,2515298598550835422096582739853378),(339,62870599741582824055120008),(354,633901773527669419250957123765),(356,279808000370424893023302664236),(368,563017031214342189),(375,980482667179540401472563265577),(378,508963388580618281),(379,103366241058964),(384,77380587377131808972079252),(386,3911101598579877748777),(393,104465886920854),(397,1107989974220185750),(401,33539064520742),(402,441397847553171511),(403,441397847418920998),(408,87970997764105),(409,549493036716564530),(411,9076897086833086128283),(413,10134151253),(415,14905446628856040955950),(417,562985691710447648),(433,7584145495),(439,609123930057148853117671997494),(440,5111771407403501709985383521550468),(441,119989097627488584571437060),(443,14905446628855638204448),(445,626462041376947890256882237472),(446,8412674664949647474820),(459,869299742987010207),(463,860288145685758111),(464,100612898086999),(465,8523251546600273920150),(469,9076622340864583655447),(470,1080963976731164759),(471,2056302),(478,9002880407713986551985),(479,5132053817309347941821541843894440),(481,4340906125595579059362017093755016),(483,68726724984891),(484,1080924390957080656),(485,5838921747),(486,84023517582450822507380754),(487,73752998351621771561812127),(494,80273342496835),(495,32039855016569794759639046),(496,224305472921662),(497,32039670540121858879045636),(498,216060880781411),(499,887298196832829572),(500,896305396087570564),(501,950348591616016516),(502,124804368744580),(510,68726255427661),(511,11953940565911115702276),(513,869296994543542434),(516,6644490310),(517,116561924366468),(518,42706581386206781862532154865728233559),(519,125358554259588),(528,463918595878346759),(529,12027736550504854511622),(532,901211),(533,117661570228358),(534,508942496182009897),(535,1000375541541357676285311492137),(536,7584145446),(545,15053020595190753755202),(547,923326993851793540),(549,508966136889974829),(550,932334193106534532),(552,105561505751093),(553,986377388634980484),(554,2150185501824687082370019671310342),(555,119860593524899),(558,51132458647620),(563,116562259910788),(565,636377653274041147291476443223),(574,512560070679870683213390626860),(578,7584014415),(579,1107986125593690175),(580,1139547611097506012),(584,3911101593081581314089),(589,65894353231232738511765654),(593,6198817634138221715496),(596,2865990155837785696590028677845082793444622352),(597,36907343384933009793356920612656866618730133061673),(605,630816),(617,981902380739747986),(624,55531914371117),(626,1810497),(629,824220861128810583),(635,55531042127892),(638,77678059207229993396994089),(646,18777495598735428015384618749579894825),(647,7382507579),(648,50583642456090),(649,122610379292876),(650,4501510013223724130348),(651,33551491928950896100589612),(652,9002857884217955950761),(658,56630687752199),(666,68725181653069),(667,633901773527511780063684509729),(673,16913244372),(675,17614339965350921806653631394841198632),(678,262474118076966323544475885574),(681,6198497858222236819496),(688,262474119626695511910847709250),(690,15436906723),(699,16979255381),(700,2150190453584585897409895756611588),(703,1062977070777794724),(706,144296340263207871467024375518977994047492),(714,76473413487153506903572532),(716,16107307089),(717,100615381196903),(719,1024065),(723,1071984270166769830),(725,125906229469331),(735,67077793480751),(741,74357498236005667501957255),(744,15301697621),(746,74357940876775002597507231),(747,16845824150),(748,7583834143),(749,106115154362527),(759,13429788193594314358860),(760,13429734148748914294828),(761,13429788193594314162220),(762,13429788191944442740780),(770,1040435979809603719),(771,1135039063399170220),(772,9445872482559229968543),(775,270245118056177705),(776,88255311515560969450618884),(782,13503521126143398363182),(787,131957436039342),(788,131407076245678),(791,22542538678277),(793,508967235126427693),(800,1751936540138848260),(801,7181320242),(802,77380144848956864553672879),(812,62129655373895),(815,9113736533434378395812),(820,9445602263833748193313),(825,134153036390452),(827,131951059763232),(847,1769950938648330244),(849,77380587377132908483698833),(861,74357940935341591244529842),(862,138555311210682),(868,68726725247036),(869,6678387956154769383516),(870,925788),(872,56631426015279),(873,633901773748872709502720655520),(876,6198497854923030831144),(879,1153060608667254972),(881,463909248217432086),(892,16912310364),(895,37480832969660160073408558),(896,1121531005711491109),(897,1842008532686258180),(898,1787965337157812228),(899,9335174030110769184956),(900,1751958533056086060),(901,1823994134176776196),(902,1819512527466643500),(903,7748447747163028619411),(906,3350807),(909,3252517),(911,15089670863666976956420),(913,3252519),(915,3350823),(916,1769972931565568044),(917,14352044320389790793794),(918,1783483730447679532),(919,14499618272979467206722),(920,1842030525603495980),(921,1787976885251260420),(924,3350833),(930,483359),(932,3252549),(933,3318085),(936,3252551),(938,14794766178158820032578),(939,14942340130748496445506),(940,14610298737421724516418),(941,218259904036963),(942,1139536611148849264),(943,99515802632276),(944,7121289985950399873183),(945,80273342496875),(946,756685010740740136),(947,1026900988382969956),(948,954843394345042004),(954,3006759),(955,864771401797632064),(957,277332120402588641210264829996),(958,1134987379439861884),(959,1080944183911415920),(960,963850593599782998),(962,46732935602212),(963,1153060604975915181),(968,1121499673590669445),(977,1031430430090764457),(983,711649014467035166),(993,9335174031760170688681),(995,8781695141208258961583),(997,67128529083259713449504407452880642080),(1001,819735405523927094),(1003,1035908187637710950),(1004,1040435979809505367),(1006,563012082606809141),(1008,77380586962747861326274601),(1010,9003096605238333579428),(1012,7583809583),(1014,2150098843603716500108249126813702),(1015,9445818464107210014769),(1018,1040432131183337631),(1024,810728206269186100),(1030,499771),(1037,1040435979809554582),(1043,217710416379936),(1054,382836208453361669),(1059,864791743903596608),(1070,454900949786730537),(1073,77380587534779238487335080),(1074,262470492037476332793661603884),(1075,73752887527039391577047177),(1077,1117012568181407864),(1078,887309742778802308),(1080,1116993323036344440),(1082,1116972980930379896),(1084,26391030824977),(1089,604186074244249544311061151885),(1096,135252682399907),(1101,35737282355232),(1102,76473561164703728061030420),(1107,29140078370836),(1112,76473561133178539126186157),(1114,5839044659),(1116,47833319546887),(1120,35738154885151),(1121,6912925778),(1122,1024062),(1123,8389058591),(1124,5839167510),(1125,563009333223923780),(1126,563012082606972964),(1127,679998),(1128,6912925718),(1129,1071984270166614182),(1130,508967237945114662),(1131,4161200150),(1132,5838888982),(1133,34088551882774),(1134,47832447229983),(1135,81919790997589),(1136,138551351550127),(1137,8389361724),(1138,83021986971678),(1139,418867754385711137),(1140,8744567407048492089396),(1141,8744711522236567945300),(1142,134702322122872),(1143,10810269458237556883522),(1144,5839167558),(1145,2271904730338006202848682145497134),(1146,43985162919943),(1147,9335137996365948010692),(1148,968378385771675798),(1149,1024110),(1150,463926290647785513),(1151,7382687766),(1152,1040457420286271575),(1153,8389509182),(1154,9297839136966555172918),(1155,8187813943),(1156,8389140535),(1157,1992383480595044417540),(1158,135802303979668),(1159,25994340227052891329839108),(1160,262470492037476332793191841836),(1161,30240126828564),(1162,901171),(1164,76473081517817778801025186),(1165,819737051435286580),(1166,1116974629257904180),(1167,9445872508951536042172),(1168,1139547611097506004),(1169,139104663568468),(1170,1080945831702069300),(1172,968374537145360519),(1173,1098995419684708499),(1175,104465886945415),(1176,73753035317191154599231637),(1177,9003096605238333579460),(1178,55528894136325),(1180,9445872508951535780027),(1181,7584145470),(1182,105015844151461),(1183,8781695141206178586793),(1184,74356059200793093166407842),(1185,8892375584755768656008),(1186,127554691555464),(1187,76471790025011701868167220),(1188,745534),(1189,116010759012502),(1190,507955),(1191,5704908817),(1192,1153060608667254963),(1193,8560158544446727987336),(1194,5838979094),(1195,968374537145335958),(1196,118209782243382),(1197,35738154885152),(1198,32989040254996),(1199,8389607477),(1200,1012661248817965633038679588870),(1201,8389492796),(1202,35737819299878),(1204,35737819324454),(1205,64684874009295898050478222),(1206,68723033915428),(1207,45633759518740),(1208,4362526742),(1209,56629211357225),(1210,35737349390367),(1211,4362469407),(1212,262470492037476332793527459884),(1213,68725315903543),(1214,623995533130310267332200071364),(1215,76171182140357687318487176),(1216,5132024103121443089841977275252868),(1217,1139514621721690274),(1219,9002970490152766570589),(1220,68725181423666),(1221,623994323909329235074650570885),(1222,32989040255012),(1223,1121496924677243028),(1224,55531511914578),(1225,483383),(1226,9335097462319832473764),(1227,56628540219439),(1228,34088551882790),(1229,4362584112),(1230,8188125263),(1231,851279296895164548),(1232,486444290798026772),(1233,486444291267928132),(1234,74357940741665912788271252),(1237,9334867748498441519252),(1238,454892702644117542),(1240,8389492828),(1241,76473634987712128990462130),(1242,5704925237),(1243,13355376725),(1245,1026926273861558336),(1246,7584055328),(1247,9003056068993060806820),(1248,563017031214440493),(1249,1024032),(1250,508942494772543496),(1252,1153058410315186357),(1253,15089819494550180372486),(1254,6174670865),(1255,68725181407252),(1256,414377898519330836),(1257,1139543212245295273),(1258,1024053),(1259,8389304373),(1260,633901471333153050184327233708),(1261,55531042029576),(1262,1026919676791791668),(1263,262470492148156797235449151532),(1264,1098981675453816996),(1265,72846304058985436283216034),(1266,6912925734),(1267,8892267485169968095374),(1268,563003834994483255),(1269,7583875080),(1270,9003042535651304448173),(1271,563009333223923732),(1272,67627213692996),(1273,869298644079460514),(1274,68725651431484),(1275,68725181546556),(1276,55531042111558),(1277,309519165997544756919495245870),(1278,391848905400533023),(1279,1098977826827509908),(1280,696400),(1281,1121500773102272671),(1282,696352),(1283,46734747738180),(1284,9999933525),(1285,5704925204),(1286,9999917138),(1287,1044962119425245271),(1289,30240126844950),(1291,696385),(1292,391851654179504150),(1293,8560320698775009263749),(1294,1024060),(1295,68726255476821),(1296,77380144655277888233537695),(1297,68725651243059),(1298,563000534983155732),(1299,76171329511625752231428244),(1301,75566940623001156706558099),(1302,47834259185671),(1303,6107619398),(1304,62126769496105),(1305,7822131103828367949879),(1306,6912958551),(1307,5839167541),(1308,6174547999),(1309,753695),(1310,7674566190327676371077),(1311,1024031),(1312,563017031214735452),(1313,968361891486400648),(1314,753681),(1315,1024080),(1316,1024113),(1317,131955623436372),(1318,77380587534779238151790760),(1319,8389140511),(1320,77380587570812985120686244),(1321,68727664713788),(1323,8560329705973257527462),(1324,68725315903508),(1325,68725315903541),(1326,1643872141999194156),(1327,77378373754332164943773841),(1328,9335137996365948010660),(1329,8560329705973257527465),(1330,1116980128896811128),(1331,72845455265533977341075592),(1332,8188207207),(1333,8855301951524279926928),(1334,1121523316177813670),(1335,1076465326785740958),(1336,68726255444053),(1337,869298644079460476),(1338,9003042556540749717573),(1339,454899299512557576),(1340,9003038032051945513128),(1341,1107994922022486151),(1342,1318992),(1343,614092010897345138692159750264),(1344,131957435981998),(1345,14295171158),(1346,56630687875110),(1347,66498779337639292866560134),(1348,17613609726801645310645872814238875652),(1349,77379812613877415105822880),(1351,62129655570480),(1352,67627549253702),(1353,1040435980078080166),(1354,77380144655275140729553056),(1355,74357830281905344559308966),(1356,7382507575),(1357,68726724976693),(1358,563017031214735420),(1359,9076838540034976702526),(1360,633901773896662832675353378978),(1361,1564797),(1362,563012082606833700),(1363,9076622340860356108375),(1364,136905304703060),(1365,9445602264932722991264),(1366,9445602259984048185489),(1369,9335137974922383736992),(1371,9076838520244908998831),(1372,1139516821281816738),(1374,9445872513900143747260),(1375,56630687752233),(1376,1080990368634101844),(1377,925761),(1378,124807187701924),(1379,62126970511368),(1380,124806717800596),(1381,8781690634858913120422),(1383,8892371100950437871782),(1384,73752924623199418436657316),(1385,43985028849681),(1386,7382458423),(1388,2251609936497483573855380341899308),(1389,9076838516396282527879),(1390,9261364533069014925476),(1392,125906363785349),(1393,1108016912255041711),(1394,1107986125795221654),(1395,1040435979809603759),(1396,1040435979809628310),(1397,1139547611097129129),(1398,869296994543485073),(1399,100615380787239),(1400,74357940935336641697374386),(1401,8389304385),(1402,1153027619761283231),(1403,15053020596290869280794),(1404,56631627538470),(1405,9298239956233342033961),(1406,1085473625552068770),(1407,14429905059),(1408,58337681405932862709162129),(1410,1135007166018068534),(1411,1135033556780195901),(1412,252559716987521837668862312452),(1413,5192923329040936262423042153939113),(1414,1135032458745126981),(1415,7896021713497137275014),(1416,125355601207437),(1417,9187518997881305768086),(1418,6174547985),(1419,1153058409375260853),(1421,55011511845290072835792916),(1422,16913244367),(1423,35738154696735),(1424,35737685065760),(1425,4362510367),(1427,17115798285296357108853676720672382980),(1428,1080990366486618164),(1429,959366238378991749),(1430,9002835366219214913669),(1431,9445602263832808669343),(1432,824257697989820468),(1433,10604380240),(1435,454896551270432809),(1436,77380587377132908953485472),(1437,55531914207237),(1438,4612194980714980483113),(1439,532369531816794499237045960839),(1440,16040017982),(1441,7047444454062500708488),(1442,1098981675319574661),(1444,7583858696),(1445,6936790978778857381956),(1447,8560158547195238596744),(1448,55531042119757),(1449,1134994527406293116),(1450,15053020596840490975298),(1451,141303889133633),(1452,981897982156111924),(1453,869291495843684413),(1454,954849988058800183),(1455,508963389520142377),(1456,15053052129185043718210),(1457,508966136890007593),(1458,55528894382085),(1459,508942496047636512),(1460,7584178224),(1462,9150454357554480742416),(1463,55531511930965),(1464,968380035039142047),(1465,6107603012),(1467,463901001544704022),(1470,745504),(1471,477417848747499561),(1472,1026918033095172228),(1473,87421308928054),(1476,7382425631),(1478,3691388975),(1479,391843407506776071),(1480,6912925758),(1481,8892362075606959333524),(1482,1139547611433148585),(1483,68727060865084),(1485,68725651243067),(1486,8389361723),(1487,68727060865116),(1488,8187682863),(1489,67),(1490,401455),(1491,307042983687519092713074475052),(1494,8781695141205171814550),(1495,1098981675453816980),(1497,110621214004751793209720878),(1498,18777495598732707489532599266479063046),(1499,247725470584791078),(1500,136902083264576),(1501,56631425687559),(1502,56631627227183),(1504,1139516820879220884),(1505,59380540940356),(1506,9003096601389706879145),(1507,30240126918697),(1508,855784545655251031),(1509,9482446177196128600118),(1510,8486322024707429556361),(1511,1157493281471881280),(1512,9335047913926496157736),(1513,107),(1515,532539),(1516,134702322122836),(1517,56631627014151),(1518,103908211408928),(1520,4706086062922787807425692590923912),(1521,5302173704),(1522,108312969494662),(1524,563000534983155748),(1525,1026940575633997924),(1526,968378385771700374),(1527,1564794),(1528,1040457421158785193),(1529,12684599388),(1530,1139547611097202752),(1532,4132530087506116526084),(1533,1810463),(1534,7382483003),(1536,134152566628500),(1538,8523220015354494574742),(1539,2271899778577775274351287710793772),(1540,2150187984959095415146879673450502),(1541,68725651497020),(1542,8855477612801408032937),(1543,8892375605650314944687),(1544,981902380337037398),(1545,136353669906525),(1546,792726454291169425),(1547,8389533799),(1549,138555109081181),(1550,9261364528668149719208),(1551,121510263562405),(1552,1139547061609234532),(1553,1035944475413372992),(1555,56631627382820),(1556,1085469776657326242),(1557,262161),(1559,116557896908881),(1560,9076798001593969074199),(1561,1135007167897313334),(1562,851249055224471620),(1563,815220258809544789),(1564,563012082606972996),(1565,77379074744117759553290256),(1566,105015575683230),(1568,609136625549358428175966994566),(1569,7382507551),(1570,1031427681043259561),(1572,72845455265533977341075596),(1573,138548129792081),(1574,42540427911488840611652436785721958441),(1575,131957436063918),(1576,68726255534157),(1578,463904850171019311),(1579,463906499438460975),(1580,463901001544548359),(1581,56631426162767),(1582,13356277840),(1583,1116985626119446648),(1584,8120885333),(1585,563017030878896181),(1586,138555311210687),(1587,62129789599789),(1588,563012083211083824),(1589,9445872513900143747292),(1590,1040432131183132807),(1591,130298906689604),(1592,131404995559591),(1593,925728),(1594,62128581246993),(1595,563000537063768090),(1596,824253300950188191),(1597,73752887527039391577047172),(1598,76473782561661418051346605),(1599,2028404386586195586886435954900998),(1600,9003002020299101733012),(1601,959370086871089300),(1602,100613703393367),(1603,73753367372096930460377261),(1604,626472924513729499856714235968),(1605,1153058410181042407),(1606,5369241631),(1607,2150098845719558045365482201071620),(1608,1139547611433148645),(1609,1121526065091354820),(1610,3691814546196360548097185681571974),(1611,9187519006128649724039),(1612,74357424264358147099312296),(1613,7584186416),(1614,104465886789671),(1615,1810464),(1616,136905171460325),(1617,1153058410180960485),(1618,8188207183),(1619,55531914567716),(1620,454899300049502253),(1621,127005875314835),(1622,55531511914516),(1624,869299743725289634),(1625,1098994319703179412),(1626,59928551669828),(1627,549493036112338997),(1628,136904701681726),(1629,7584202800),(1630,7583555601),(1631,1548413),(1632,4362567735),(1633,4362526773),(1634,1031427680908943508),(1635,712771),(1637,3394583752918373408805),(1638,1031423831812767891),(1640,77380587633871627314798765),(1641,67074571862063),(1642,761195758267564177),(1643,9445872497404247711892),(1644,1121499673456427156),(1645,549501283858915383),(1646,6778691666),(1647,42540427911505465924779328036943560866),(1648,604184865318429938479590047876),(1649,8523265057398753345686),(1650,35737685082132),(1651,60480052568151),(1652,1319004),(1654,1712220),(1655,35738289045521),(1656,77380144848956864553558185),(1657,73752592523232902189285446),(1658,77380587467210399864340639),(1659,35738154885168),(1660,35737819324438),(1661,62129789337617),(1662,1135039063399170237),(1663,508967236401635369),(1664,62126769479721),(1665,1117020816129425449),(1666,4362584124),(1667,1318997),(1668,35738154827793),(1671,122610379243678),(1672,1040432131183288470),(1673,117110136520868),(1674,100616454692887),(1675,1139527816666603701),(1676,139104932995303),(1677,1031424932129833108),(1678,54432000286740),(1679,792729753027379335),(1680,1040432131384664214),(1681,1031424932129874068),(1682,47832447107094),(1683,981901280825409620),(1684,10846928735012546469897),(1685,1044935730206638215),(1686,62129185644621),(1687,1040435979809603750),(1688,47834460635158),(1689,633901773564567400001813487778),(1690,495452587550883862),(1691,604186074354943536044875022504),(1692,67077793103919),(1693,1040457421293019305),(1694,77380587606845629893542076),(1695,76473745438468247414636692),(1696,696351),(1697,563017029805056045),(1698,253969),(1699,1098977826827509893),(1700,454892702778335252),(1701,563000534513369133),(1702,391858251249369095),(1703,8560329629548675391510),(1704,47833118334998),(1705,1139536062601142440),(1706,716154814057291912),(1707,1044931881915957381),(1708,68725181521951),(1709,47833118138390),(1710,99514191749205),(1711,8388870161),(1712,6912925781),(1713,7859258839086304477309),(1714,5839142991),(1715,604184561721744820637487104064),(1716,75264155684703895750516887),(1717,59928753053766),(1718,13503521126143398363185),(1719,1810512),(1720,262474118076930293647676858374),(1721,925713),(1722,633898145016045481903791554720),(1723,68727664902229),(1724,50583239688245),(1725,925727),(1726,105007723020320),(1728,633901773675301922483341738146),(1729,563017031214809165),(1730,8389304400),(1731,9076870068535266394151),(1732,1071983720276615337),(1733,1044934630695026821),(1734,623995531359215644281723519140),(1735,1810641),(1736,117661570228361),(1737,35738154827807),(1738,55531511914549),(1739,20771439051508284711458845205685714988),(1741,454892702644117521),(1742,860244157368016937),(1743,463926292795285545),(1744,12818636887),(1745,35736879661073),(1746,1108003718115508390),(1747,75264155684703894810968198),(1748,5050929130352703849243490825650342),(1749,56630687834143),(1750,8707908163813708046500),(1751,9076843046385531273315),(1752,270245118056210477),(1753,463904850171043881),(1755,118210252169382),(1756,1783520567308533806),(1757,463926292661051433),(1758,463901001410486280),(1759,1044962112981942327),(1760,56629010030633),(1761,1819512527936544812),(1762,47833118335007),(1763,136350046027809),(1765,711649014467035221),(1766,636376142116762114403821166647),(1767,1810545),(1768,74357940741665912989597844),(1769,1135000024628928636),(1770,9335178535360133562481),(1771,6778708053),(1772,623995533130310267332199809188),(1773,604184865318429938479120285828),(1774,62129319714871),(1775,1130531065322324030),(1776,75264155630643656852258966),(1777,7583998017),(1778,74355948493304299130757207),(1779,9335169515514951745656),(1780,74356280534697629862477956),(1781,131951999557744),(1782,1107986125593821331),(1783,1153058410315186405),(1784,127555161366691),(1785,11342110805),(1786,141303888740465),(1788,124807321936022),(1789,9187559539626888192174),(1790,633901773675207332047424340128),(1793,62126970707985),(1794,4563738641),(1796,2150158270771006118239079124811820),(1798,26391030841351),(1799,626471413245770012427306827944),(1800,574474000446768720772995268740),(1801,17614035657403322253988199937570127876),(1802,77380144655278989490118816),(1803,135252212474006),(1804,1026926274868125749),(1805,5839118368),(1806,594245072211417970039423287300),(1807,8523233532201361793186),(1809,727939572700690847966047551493),(1810,1040432130780553366),(1811,512564606734553706001419346056),(1812,860289795288826018),(1813,1819512527936528430),(1814,50583642497050),(1815,1819512527668027438),(1816,279806489139349888742625296388),(1818,1040432130377310230),(1819,8597223168829962453044),(1820,292763115857379348),(1821,262463237855265752722788368388),(1822,7584063549),(1823,925757),(1824,47832447205383),(1825,1040432130377834583),(1826,1031444175731146949),(1827,1085494516071604311),(1828,896320791733649543),(1829,6107619350),(1830,262471399174571908733356851244),(1832,77380587629366378084737237),(1834,32038969464754120205443078),(1835,477429393686798377),(1836,9335137998565105508516),(1837,454896551404675113),(1838,851235858467405865),(1839,77380587377129060528570528),(1840,8855396504023824629872),(1841,9335137974922383736991),(1843,1098995419684708530),(1846,8892375571561427640456),(1847,9335137974922786513058),(1849,6912925751),(1850,9335137974922383736977),(1851,477429393284063285)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2650072 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18740fe830711fd 0x36fc0a0838d00d6 0x359c60789828a8b 0x63c0db85451796) (w 0x213c2d785630fca 0x1d5c3b984ab09fa 0x2df439787590886 0x942fb837b0d12)) (q (w 0x1bcc42887d1179e 0x127c2aa851b1c36 0x23435f862b0ab2 0x1b9c139861c8957) (w 0x17a632988cf0a8b 0x2d43018c050f79 0x9942eb81950dc2 0x13bc20d843301ca))) (q (q (w 0x22a423585e909da 0x2e8c248842f1796 0x1fc445786bf10aa 0xbdc09e83ac885f) (w 0x399c68b867505b2 0x10bc414892506d2 0x1a242bb84af0f3a 0x1c843b987f110aa)) (q (w 0x4f639787590eae 0x146c5d188af1c36 0x31cc2ac85550a42 0x10dc03583fe875b) (w 0xeb2217c4ad13d6 0x234012837b0956 0xb64580437b8976 0x12ae1b48e67075b)))) (q (q (q (w 0xbac2fec3750ff2 0x1f14344865b119e 0x17f404e463d8ffa 0x1ff43e286890db2) (w 0x5943d3816f0f12 0x10343fd45fd86f6 0x106c07281d10bfa 0x1c9431e84ed09de)) (q (w 0x1d5c3c487a70c2a 0x59409f813b054a 0x1afc10c852102de 0x2e8c1bd80250ace) (w 0x12b4242880b0f8a 0x203c1b188090d9a 0x103604687fd0de6 0xbac1ba84ab1051))) (q (q (w 0x1fc4344865b119e 0x20a4248883e8957 0x1fc45d1836908d6 0x1bc543446b8de6) (w 0x249473381210cf6 0xb4407a45fd9052 0x11ac2fe849105d6 0x106c45480e50e26)) (q (w 0x13b446184ef0eaa 0x4ec29884ab1aca 0x1a242bb8521027e 0x1e745e98ba302c2) (w 0x1bcc0b287bd02de 0x129c5d1813c88d7 0x39424d413d8942 0x38b427783750246))))) (q (q (q (q (w 0x4f428584c51292 0x584274846b0aa2 0x1bcc0b287bd17a6 0x1de427e85e8827b) (w 0x2e8c262846b8eae 0x48416d81d28937 0x20a4492801b1cce 0x74e5d184910282)) (q (w 0x80e1cd82031035 0xf8473383750759 0x20fc24881d31052 0x13bc45480e50406) (w 0x128424d84ed1186 0x146c36a8551094e 0x5943ce87bd027a 0x584344857702de))) (q (q (w 0x1fc435f8bd31746 0xa4c4bc413d8de6 0x2d24013820104ca 0x131c467870300d6) (w 0x1d5c392844306c6 0x804183850c83a7 0x1ac5a4802712c2 0x74c27784430282)) (q (w 0x4fc0c243ad890a 0xf863e484a8830b 0x18c0c2812101be 0x3d400183ff1692) (w 0x74c27780e5075a 0x1d1c389842f0836 0x594290872b0eaa 0x15dc35f821902de)))) (q (q (q (w 0x15445e98ba302c2 0xe1b18485095a 0x160c2bf85630b8d 0xfbc2ee818f030b) (w 0x1b456986370402 0xc09e41d3853a 0x10341bd80250ace 0x1de42f44003811a)) (q (w 0x13f467984130eae 0x14c4175881701be 0x154428d813f0276 0x131432d88511746) (w 0x129c250846a827b 0x21445d184c5027a 0x205c06f8120827b 0x154421e818300c6))) (q (q (w 0xc1c6df43ad82c2 0x7f40df8a0f105e 0x63c1f783ad0866 0x16bc2b187e50af6) (w 0x230c277884f01ca 0x17dc42a813d09da 0x23434486bf10aa 0xc206837b004a)) (q (w 0xdee3208746827b 0x2343508df50279 0x1bcc40740038006 0x35b4376413d8ffa) (w 0x52c251838312ee 0x2f4c3ab8779060a 0x323463985210942 0x52e25d8ba31472)))))) (q (q (q (q (q (w 0x106432b815709e5 0xf3c1df43ad9186 0x1e9c3fd83ad1012 0x2e8c34487c50aa6) (w 0x2f4c3ab8725060a 0x148424f84a10dfa 0x23435085550ab2 0x2e8c00183a9004a)) (q (w 0xc0a58c9f0976 0x20e2001c00302e2 0x80a012c8231a2e 0x1ea40808c0506d6) (w 0x1f240b781650f16 0x19343108d80811b 0x1edc3f386088297 0x127c28d814a8407))) (q (q (w 0x52e37985590aaa 0xdd40a5816107b1 0x80c2db8dbf1be2 0x1bcc34480551ce6) (w 0x239a0a5c003057e 0xefe2a88305827e 0x24d2206cc73095a 0x387444f842f819a)) (q (w 0x2bda235cc730aaa 0x39dc0a0813f026a 0xb345e9889f16ca 0xf2c5d1846b081a) (w 0x11ae1668e410296 0x19442f189790dd5 0x2d2400f85710ae6 0x1484221814107f6)))) (q (q (q (w 0x8645e984850d9a 0x52c23588211052 0x11ae001803f1746 0x1bcc3d58e470405) (w 0x20dc72388988923 0x16dc6f886088937 0x10bc05a82030922 0x209c39183ad0936)) (q (w 0xafc3798ba303e2 0x594485420397a6 0x13b405680230096 0x233c4aa82eb05d2) (w 0xf6419e8375129a 0x11ac101816107b6 0x80e00182bf0de6 0x12463c58d450f51))) (q (q (w 0x20543e48e750c12 0xc01f86f30406 0x2ae41e8420388d6 0x1e740bd8b388947) (w 0x31cc25787f1107e 0x12ae1c886ec8953 0x156227ec2811571 0x14dc33444a98952)) (q (w 0x1eaa286c7f1107e 0x5840b286091672 0x1f9c7218d108a6f 0x14dc0c581890f9a) (w 0xc254850d06c6 0x3982254c46b0406 0x1ef4090810d01ba 0x5ec39980b501ca))))) (q (q (q (q (w 0x1e74217882700f2 0x31cc257889f1796 0x15645e983a91746 0x1e41e184a2821b) (w 0x1e74080839b057a 0x2f2c0b2816f0f7a 0x5841d486bf0fe2 0x13b402580f48787)) (q (w 0x196c16888d90e26 0x4ec29082eb0eaa 0x2e8c10c8165027e 0x2f4c36684850097) (w 0x1afc254810d0786 0x11ac101800309d2 0x940468c7281eb 0x1654410881509d6))) (q (q (w 0xfc235820301ea 0xa8459040258006 0x1cdc10e822110a2 0xf2c0a087050886) (w 0x156425784a10976 0x155429082cd1c82 0x10bc70c895c811b 0x3352046c08d019a)) (q (w 0x1e3c07c80f581be 0x38aa07cc7ad102e 0xed404e86ed04de 0x6c07c837f021b) (w 0x23422187570282 0xc0f884af16fa 0x1545e980251746 0x18ac2ac84bb1c36)))) (q (q (q (w 0x10bc71d8e768407 0xb347208bd30796 0x213c2db8dbf071a 0x8767398003109a) (w 0xd2c376826f0a8d 0x2f5c0f9896906fe 0x39cc720821d17a6 0x2e8c00181f1059a)) (q (w 0x3e20f9c3cb004a 0x5bc02985b71b16 0x39cc112822f109e 0x1f4440b80df1356) (w 0x1dd430e421d8006 0x9bc4618d6503a2 0x27437688cf01e6 0x7cc10e837f12e2))) (q (q (w 0x18ac012800303e2 0x34520f9c20300aa 0x279446188d1037e 0x20bc723884f0407) (w 0x1f2c1d6849a843b 0x2df441387570e46 0x2f5c5e9862b03e2 0x1d62168c4bb1c36)) (q (w 0x194c2628723133a 0x10be5e988c3075a 0x8745d1817105a1 0x25d45d28e2a85a3) (w 0x1eda235cbd3163e 0x335224dc7ab1c8e 0x1e62251c78d1236 0x128c723882301ea))))))) (q (q (q (q (q (q (w 0x13bc072846b0936 0x1cbc3ab87730bd2 0x2f4c3158ba316fa 0x12bc21784bb1c36) (w 0x7c45d185590976 0x1afc168821d02e2 0x7cc01280030aee 0x20a449289aa81eb)) (q (w 0xa9c04681f38fe2 0x371403c87bd02ea 0x31cc25788550f3a 0x2e8c00181f10aee) (w 0x156424f80f5004a 0x2df43ab846a811b 0x31cc4578ba30976 0x2542168c5590942))) (q (q (w 0x344405486fd04be 0x31e408081750566 0x22a416881dd0f7a 0x2df43ac8723075a) (w 0x22bc41f879d00f2 0x128425788550fe2 0xc0f886a118e6 0x12ec07a80251746)) (q (w 0x155428d8559093e 0x97e0b2808d811a 0x33cc07284131c61 0x146c06f8cd50036) (w 0x10342a8881701f2 0x21543d6878f095a 0x5c40b78851109a 0x9400186891746)))) (q (q (q (w 0xb4612f808d01ea 0x12c17584131169 0x4ec09f80df102e 0x40403c85510242) (w 0x1eb4417878f095a 0x5c40b7885110aa 0xc12f82d102c2 0x9604680f5004a)) (q (w 0x38ba046c6f319e1 0x39dc066889d071a 0x110c0a0808d102e 0x17dc4e98bd30eae) (w 0x127c25d8ba30b7a 0x148428d85590942 0x16cc45440f58aaa 0xa9c55c8e7317c2))) (q (q (w 0xaf403c817b04bf 0x3d442a879d0f7a 0x1564257849f0d12 0x1540018c730eba) (w 0x3344ae40f5804a 0x22c31442d1869a 0x5d403c89e7054e 0x1e2c1608dcd0c92)) (q (w 0x110c0a082d10f52 0x17dc4e98b0b17a6 0xea45d186a10b7a 0xa9c16881f28117) (w 0x110c03c81750282 0x22c457879d0f7a 0x146c290805501ea 0x31cc24f84a1095e))))) (q (q (q (q (w 0x15dc2ac85550976 0x22e0128ba30006 0x1bb4214835712f1 0x1284324860b1cee) (w 0xc142a8849f094e 0x21443c788170582 0x16f42fb89d30296 0x5c40128ba30006)) (q (w 0x97a07ac08b02de 0x154415e8079093e 0xc143ae879d0f7a 0x5bc0b28161081a) (w 0x8540ec8ab88283 0xd8c41185b317c2 0x1f243c582bd00f2 0xfc0a088290f52))) (q (q (w 0x5bc0b280250006 0x3820a0c0f50116 0x146c2038b2b0cf6 0x10342a8881701f2) (w 0x3d40a08855095a 0x22c0b8816502de 0x213a045c0250006 0x208a07acbcb1202)) (q (w 0x36c207cc81513c6 0x99c6b682a1122a 0x3e41a68b21076a 0x1ce43b983ad01ea) (w 0x2f4c221872f0e4e 0x146c290808d1616 0x12ec24f84a1095e 0x13a435f85590aaa)))) (q (q (q (w 0x17dc2de8ba303e2 0x236315875d13a6 0x5c410e86f30a6d 0xc315875d011a) (w 0x22a2046c08b004a 0x110c39383ad1202 0x1284290883f115e 0x15642aa84bb18e6)) (q (w 0x14da07acba303e2 0x3e63ae88550786 0x104c15285cf0095 0x2e8c175865b09da) (w 0x148409f813b0432 0xf82025c4ad0aa2 0x1ea429b810106c6 0xc01f87c9102a))) (q (q (w 0x205c06f8d228277 0x3e4025813b105e 0x3d40b8816502de 0xc27486bf011a) (w 0xe04580250ace 0x61c0c48c150031 0x9600a800b0022 0xf22025c0eb06e5)) (q (w 0xffa045c5cd0b9e 0x23621d84370042 0x7e00f80210ae5 0x3d65a783951525) (w 0x230c46884c71215 0xecc0a888d081f3 0x125c0ad413b8776 0x6c462083970926)))))) (q (q (q (q (q (w 0x19e4620413f800e 0xe041d941418cde 0x6dc20385828297 0x1bbc379885682a3) (w 0x7ce1b1885482b7 0x22ac10cc3631175 0x7cc427421d82b6 0x7ce0ad821d0de2)) (q (w 0x8766a48e55166d 0x215c10c800300c1 0x7cc28388ab1056 0x32744f242198006) (w 0xa8632d82e884bf 0x20ac0cb834d1186 0xc45088111156 0x1cd210cc2190a0e))) (q (q (w 0x141c40842a78e12 0x1fcc67a812e85a3 0x188c3f7412f8006 0x3846f386d70776) (w 0xc0b88aa70cda 0xb5c3448b45067a 0x354c6898be5046e 0xb5c00480071a8e)) (q (w 0x215c4b9884106fa 0x1fcc45085c5025e 0xc10c82d10d12 0x14fc52643058a0e) (w 0x215a162c369058a 0xc45d82c51586 0x8641828507058b 0x139c3368aa6860b)))) (q (q (q (w 0x344c17d803d0daa 0x228434480df06fa 0x25cc42082d70006 0x7cc10c86ef1022) (w 0x7ca10cc003060a 0x864001830516ae 0x141c45541f38a0e 0x24420f9c1f30006)) (q (w 0x184415421986f2 0xb3402d40618006 0x65c20d826480b7 0x1c8c15084ed0866) (w 0xd340cb8559104e 0x161c00188b310e6 0x2284415819700b6 0x18442b81710006))) (q (q (w 0x16e001881103e6 0x1fcc45988731899 0x3945fc40618006 0x37c1be801b1ba2) (w 0x210434d87f310e6 0x1a24097885700c2 0xc31588110b0e 0x22ea02dc1f300b6)) (q (w 0x60c2ac40619586 0x65c097c4ad0d9a 0x228416280031056 0x16c00188111176) (w 0x6ec12c8dd480b7 0x5dc09f41838d12 0x14f46f387bf0262 0x60c0038a8700aa))))) (q (q (q (q (w 0x19d433c867b05b6 0x21046a9890d05ee 0x15dc68b891d1cce 0xb8c00187f30d12) (w 0xc45d86fd06d2 0x65c09788ba827f 0x4fc00188a11056 0xc40881f30b92)) (q (w 0x38ac1da412f80b6 0x2df43ab8dc31136 0x5c42ac84a1094e 0x204445988730522) (w 0xf3c3df413f82e2 0x1fcc1bf83831082 0x4fe001813e8307 0x7ce2578b430f3d))) (q (q (w 0x16c097813f02b5 0x80202dc5070006 0xa6c5a48b630ad6 0xdfc5c8412f895a) (w 0x9961fb8c38827f 0x22e45784ad0115 0x136a150c197194d 0x1bbc72842c592de)) (q (w 0xdce51f87b0860b 0x26641bec1c11511 0x149c3ac43958d62 0xca21d6cba30e0a) (w 0x42418e4127824e 0xf0e2048c5a8767 0x16942d1805f03d1 0x7a613d8aaa80bf)))) (q (q (q (w 0xf2642480031095 0xf3e4ee89a11041 0xf860c5818d0cf9 0x17fc217c36b0dbd) (w 0x20742bb881e88d7 0x22542bb89228927 0xc2bb87688937 0x2c00887df0947)) (q (w 0x15dc3ed44a9802a 0x14361fb8bc289d7 0x158c2d681891c3d 0x26e0a1809a8a6f) (w 0x50e60885771a4d 0x1bb22a3c0d112b9 0x67c2b745538c26 0x16565b488ae833f))) (q (q (w 0x23e22e3c36b072d 0x8bc16345e98736 0xd6430742c78452 0x20d42bb88328bfb) (w 0x1876630884a8c1f 0x12c40e9463d8792 0x1854309820683a7 0x1cc43b885f48c7f)) (q (w 0x45c08d8dd08beb 0x1ac637a8a948cd3 0x3043588dab1091 0x1f6c34b86850cd2) (w 0x368450146d990fe 0xd8c44286d90f62 0x1b6606082d710fe 0xc644d281e70ebd)))))))) (q (q (q (q (q (q (q (w 0x222236fc2d70202 0x1ac468c8849149e 0x1b7c3d887db0cd2 0x19a634b86850db2) (w 0x21246588ab713e5 0x1f6c4ff8cd9191a 0x1b6436f87b105ae 0x221425686970d0a)) (q (w 0x2b6c3af46698cd2 0xb5c36c8669022a 0x1bc435141158d2e 0x5c43c987b11092) (w 0x19a63ed816f02ca 0x1602351c4ad0ab2 0x1a8c44446b18b62 0x16d4351c8851496))) (q (q (w 0x4042ec87b08db3 0x1b7e33f8c888bb3 0x22241b9c10106e5 0x176636c85d90dbe) (w 0x78c40d82831759 0x275440e4725844a 0x19a45b34735822a 0x1b7c08a881d069a)) (q (w 0x378440187351112 0x1b642ec87db09d2 0x182c47d45d98182 0x222236cc0bf0cd3) (w 0x17644428d190e6a 0x454591881c8bb3 0x2aca08ac1010f62 0x21241b98889022e)))) (q (q (q (w 0x2e4208ac7db022a 0x21fc08a89e515de 0x27ea08ac0c10bb2 0x14cc5ce86c70d5e) (w 0x45608a86a286e7 0x38422ecc03112fd 0x7741098d2b00ee 0x146465846a39956)) (q (w 0x14665f682d71282 0xafc20187a30b85 0x16a236fc20f0426 0x124a39ac189031a) (w 0x1da239bc81f0006 0x194465387398a06 0xdd41f685a51682 0x62c0c4869b0766))) (q (q (w 0x1d1e2dd8dee8e7b 0x2b2a3aec2bf1be1 0x36323bac18d0312 0x61c0c582270d0a) (w 0x16c46ec47798466 0x1afc59e87e30d02 0x1fc40c68187044e 0x1e664ac87d2844f)) (q (w 0x8b40c48dfb14d9 0x385c5c183a48f37 0x543e986971122 0x8cc11680110016) (w 0x1de42bb875e8f3b 0x440c5868505fa 0x1de628287df030e 0x15dc3ddc5070ed1))))) (q (q (q (q (w 0x1f2e008800b002a 0x1f7c3bb813f0f39 0x2c008879d8a0a 0x187c21547cd802a) (w 0x1a4c2da85a90b4a 0x6340c487cd0fce 0x1f3600887f30a0a 0x2c008879d0fe5)) (q (w 0x446d3479d802a 0x36a23e7c18d0312 0x15dc3b4805b0b62 0x1f3c3b282270fee) (w 0x1f343ce87e70d26 0x14143ef87791002 0x8b40c681890fe6 0x4400580150eee))) (q (q (w 0x1de62fb8e58844f 0x2b41be86511675 0x244c6548b4117fa 0xb341bf896919f2) (w 0x540cb873d0fa6 0x1fac3ea80110016 0x63434c85a50c16 0x7d44ed473d8312)) (q (w 0x13244b287db194e 0x2d041f086550ca2 0x10442d2837f1bbe 0x6340c486990b52) (w 0x1cf43e4868b0f32 0x2a043bc87670eca 0x1a642d285a9045a 0x6240c684a30f02)))) (q (q (q (w 0x440058015030e 0xa246778018845b 0x2c4a28df100f2 0x1f4c1bf80150022) (w 0x128c3c0822d15fe 0x4400a800b0fee 0xecc1bf87d2845b 0x62c00a83b386ea)) (q (w 0x1a641f0c0110016 0x182c48144c98312 0x6240c686990b4a 0x8b63f3822d0992) (w 0x6340c4801102f9 0x1f4c1bf8dbe82fb 0x8b43ef817d0d36 0x4400587e70eee))) (q (q (w 0x23143fb422d802a 0x4400580150946 0x1176230845c8993 0xdfc3e98b830745) (w 0x293c26487a506ea 0x1fdc3f381890316 0x2c00a87770946 0x1ce21d1c7df0022)) (q (w 0x118600880150016 0x1ddc0c4818b0765 0x2c1d187e70d32 0x10da1d9c0150022) (w 0xa6c256863714ea 0x16bc34387650fe2 0x4400580150b66 0x2192264c18d030e)))))) (q (q (q (q (q (w 0xed41dc889b047a 0x1d9408989910a9e 0x1dfc3ab85b70ede 0x10dc25684a116a2) (w 0x2524264876707ee 0x1f54008800b002a 0x167c20887f70fd6 0x1f9c3ba84610eee)) (q (w 0x44005822d0746 0xf82089c3b3002a 0x1ddc30586ed0312 0x44c11687e70b2e) (w 0xe8e00a80110016 0xdfc3d2836f0fa5 0x1fdc4818a4f06ea 0x165c1d187df0946))) (q (q (w 0x62c11681130c16 0x2c00a87770312 0x36b2089c7e70022 0x2192116c18d030e) (w 0x339c2f686190c2e 0x11942ee822d0ece 0x1ab447186c5145e 0xd5420c87eb0faa)) (q (w 0x128c3fb8c610ed2 0x8b600580150022 0x1fda183c30711a1 0x5400884a312c6) (w 0x4ec07c436f8016 0x1d940e381f700d6 0x8b4316877f0b7a 0xfbc21c8045086e)))) (q (q (q (w 0xd541b785dd0b06 0x1f8c346818d030e 0x44c20c8c610ed2 0x89c3bb84a30fee) (w 0x3e600a80110016 0x4ee20c84090b19 0x106409d80f91509 0x219207cc2270226)) (q (w 0x1ab43628a2f0bda 0x10643f587d50786 0x9bc2af8c5106aa 0x128c3fb8ce715f2) (w 0x4ee00580150022 0x7de0c3818b1a25 0x67438583c70e19 0x844c680c70ad6))) (q (q (w 0x7dc4008455086e 0x106409d843b008a 0x31841aa87eb0ed2 0x339c57c826f0faa) (w 0x128c3fb811301f2 0x4400580150eee 0x131c34f436f844e 0x34a4593872109e2)) (q (w 0x7dc400845506de 0x10ec21b8021008a 0x171413781f10276 0x159c2af8ce715f2) (w 0x1da41aa822d01f2 0x128c3fb841918c2 0x543bb87eb0faa 0x161c35080110016))))) (q (q (q (q (w 0x1e02010c2270226 0x5400580f98e72 0x33043bb413b8022 0x54008800b0fa6) (w 0x1fda116c673067a 0x1ddc116868b15e6 0x4400587c90276 0x1e0457f8021002a)) (q (w 0x4400a800b0042 0x1a1c2fb8582845b 0x1e021b7c18d030e 0x44005801515fe) (w 0x44c0f587648747 0x2c1d187d30eee 0x82a1d9c0150022 0xf1e16680cb01a6))) (q (q (w 0x54008800b1635 0x1c2c0e6896887c3 0x10263f587d5067e 0x6940e68bdb0619) (w 0x1f54396871b0e0a 0x1ad40a644558fd6 0x73411d83c708aa 0x33e44b48cf7076a)) (q (w 0xecc0f887d506fe 0x32c0698409131a 0x44c1668c5707c2 0xe8c3e9813b0eee) (w 0x2c1138021045a 0x8d2010c0150022 0xcc421e40d38196 0x10742c94113895e)))) (q (q (q (w 0x130c26d413b839a 0x4c40ac40cb8196 0x8cc00a844f0a92 0x4c61ba802102ee) (w 0x137c1ab83f11221 0xe34068852d12ba 0x4c422b850b070e 0x2442098c7eb0faa)) (q (w 0x1f5432b84c10da2 0xc8412189b50fd6 0x344166895d05da 0x1e04472813108b2) (w 0x1e9400880150016 0x5426a80e28263 0x1c220a6c2e30016 0x6941f18719064a))) (q (q (w 0x90c1fc83f107ee 0x16244ae82ed0226 0x48403184af0876 0xb343f58019029a) (w 0x1e940bb81cb039a 0x4400588e50042 0xaf40124113802a 0x7341e381130132)) (q (w 0x4c46d989990f8a 0x30aa089c0210faa 0x44c39c413182de 0x4400580150f02) (w 0x2e7406384548227 0x14cc4ae898d1a96 0x72c1668b6506b6 0xc3fb88fd15f2))))))) (q (q (q (q (q (q (w 0x19443688394829b 0x2e743638c7f0e1a 0xb343f585331a96 0x257406380cd0e16) (w 0x5343fb87d506b6 0x1fca0a6c0030a4a 0x536089814d0a0e 0x1f6c2bb897b0fed)) (q (w 0x62089c113029a 0x540318079158e 0x1f7a0a6c0110016 0x2c3b4850300aa) (w 0x5660898011002a 0x17ca113c38f0225 0x1c2c1f1876f13d2 0x117c0ce81a108aa))) (q (q (w 0xfdc2868ca7087a 0x83c3b380630abe 0x72c3ae82bf0b7a 0x26643e280e701da) (w 0x18ac1138db30616 0x1fac3ea8189030e 0x56408982cd0042 0x68600880150016)) (q (w 0x16241f186b3196d 0x10ec1fc83f107be 0x83c2588063029a 0x1fac0c48187004a) (w 0x26640d087f102b2 0xb3418580ed01ce 0x966d987c50226 0x9415e8cbd0031)))) (q (q (q (w 0x44c0108db30f8a 0x1fc400880150016 0x96089838f0342 0x1f6c5b7852b0fed) (w 0x1d1c28387670f96 0x541b1877f0dea 0x2bfc3ef80110016 0x2c3e980210d2e)) (q (w 0x2f22089c0150022 0x21d425187f71546 0x1f4c57f87df0226 0x440058015004a) (w 0x1a3c33940258312 0x357447187e3067a 0x344c3ed87c90a56 0x44e3e4818b030e))) (q (q (w 0x1fda0a6c9f509b5 0x19ca089c0250226 0x5663e483690d16 0x9601080250226) (w 0x2672089c2c307b1 0x185c20a858d0ca2 0x26fa012c0250317 0x820c6c18d030e)) (q (w 0x16c27541a18752 0x89e01287d68397 0x1fcc3e1879b0395 0x5425185771246) (w 0x1fda0e5c0110016 0x943f381cb148e 0x6843e884ad0c56 0x4400a800b01f2))))) (q (q (q (q (w 0xa7a07cc4ad1402 0x140c3c041a1854e 0x8b663088748397 0x89a119c2e302b1) (w 0x89e00a80110016 0x1da211ac5390299 0x189a14fc50300b2 0x9fe2d485a304fe)) (q (w 0xa9e1ea893d07b5 0x304417180b90f75 0x114c223844d053e 0x8bc64c40b981f2) (w 0x50c05c8c650d7a 0x111c229829f0a0e 0x1a5c16b867d089a 0x1a141f680f907d6))) (q (q (w 0x177c6498bea845f 0x16c460e43258bba 0x19f4117827f0d7a 0xfb4315869705ae) (w 0x2e434283eb07d2 0x114c14f85070286 0x8be07c844d088e 0x50c3be83251aed)) (q (w 0xa7c283876907ce 0x3e42298447089a 0x16c43b383f713e2 0xfb434983251882) (w 0x1df405c83e907ce 0x111c229829f0286 0x141c3b480f9089a 0xbd43eb4143845e)))) (q (q (q (w 0x1d9411787d30286 0x113414f8c110172 0x2e607c8453088e 0x1df405c8a5b1001) (w 0x113414f8c110aee 0x2e607c8453088e 0x1eea0a1c24d15a1 0x16fc48840b98172)) (q (w 0x14ec293834906ba 0x7742e4422f953a 0x1df217ac5ad0b46 0xa7c60884a31492) (w 0x3e42298447089a 0x59a05cc0b910ea 0x1a4464041678d22 0x27ec1ae86c4853f))) (q (q (w 0x329411743258e62 0x8be2ef86ad1362 0x2d2432c80471811 0x14a428e84ad13f2) (w 0x36c3c0433187ee 0x4143c0439581aa 0x37c64143a381f6 0x1cc03787808767)) (q (w 0x1c403b8780878f 0x1b445de83b087c3 0x288c59b43b18abe 0x25e04b84d887f3) (w 0x1d1a204c1c71425 0x115634b84158dea 0x146222bc5f90af5 0x5bc6af44598d3a)))))) (q (q (q (q (q (w 0x128e57e86f688c3 0xeb63ac83ad1815 0x1ac2264c45b07fd 0x3082275c6810ac6) (w 0x14d42ad450b8cfe 0x141c24945198a56 0x207a249c82d09d2 0x124e249851d8a0a)) (q (w 0x2eb2292c52d1379 0x152627d87251502 0x27e45a480690845 0x11c42ec454f895a) (w 0x15ae0d7857d0b02 0x16d43548663017d 0x141c41545898d26 0x124c4bd851c8b1b))) (q (q (w 0x14762c6881d1056 0x20842828b6f103d 0x147440a8697082a 0x124c2c6881d0a56) (w 0xa4c31b451d9056 0x163652088208527 0x124a2cbc44504fd 0x20ac28e88291492)) (q (w 0x16fe3408ca28a3b 0x17661568ab91a65 0x27a32ccbf31059 0x186c52e467395da) (w 0x81a30dcba70be6 0x91430d85530c2a 0x31622a9c56d0ae2 0x18e436e461b9776)))) (q (q (q (w 0x1bcc2ec46a98dc2 0x10be301842e8bb3 0xaac0bc808904b5 0x19ec18884fe82f3) (w 0x1ac61f88a0684b7 0x20645d384a11401 0x1542362c6bf0c56 0x914362852916a2)) (q (w 0x1b165b98ca70ada 0x10da2a2c5450dd5 0x1b4625086e70906 0x2774362865719b9) (w 0x11c21146c59042 0x1542211c437087a 0x1b34414471b8942 0x15ce12185728e73))) (q (q (w 0x203448883530725 0x1ab437588fb04e6 0x15621a9c7570e86 0xdfc106473d8942) (w 0x1d1e14186268e87 0xde01b84730815 0x1da21e1c47f0785 0x38a223fc10501f6)) (q (w 0x2ed2127c32b049e 0x17f23b2c4c5098e 0x11ea2fec9c10caa 0x1e4736447b9106) (w 0x13b432b81568edf 0xa0c18e415789e6 0x1dd634d81e30f8e 0x2ba2195c32b175d))))) (q (q (q (q (w 0x1a3c05d832b017a 0x2ebc05b8ae88177 0x2ec33e832f066a 0x1a3c16b85630d36) (w 0x2f61aa88488177 0x15f412e80d505fd 0x158c0f182370366 0x2ec00a868f05ae)) (q (w 0xb5c05b83188657 0xbfa3ccc69b0656 0x1a3c0d9857d04ba 0x1dd4085842a8f37) (w 0x12543cc879b046e 0x2ec1958a570b4a 0x158c34d800f002a 0x134c57840bb85ae))) (q (q (w 0x17ec22782ff046e 0x6dc2be842b1262 0x1fc2085c68f000e 0xcae0c380f90ef2) (w 0xd9411b47998fee 0x10143cd82ff0c0e 0x42c2c0857d1262 0x6240f383e9036e)) (q (w 0x1a6c2d285a30f8e 0x2ec34782d70ac6 0x6cc498879a8217 0x1e6e34782d70ac6) (w 0x1a6c0f38a7b14ad 0x8b23cec2d70ac6 0x9fc2bd8639162e 0x11343b4878107ce)))) (q (q (q (w 0x158c34d879d07d2 0x2b8408580bb0d1e 0x240c1d58d30845b 0x1f6c39a87990822) (w 0x182c11681890fbe 0x42e16b869b0216 0x4a116c68f190d 0x19f42658e4508ae)) (q (w 0x10ac02e831d066a 0x8dc34782d70b42 0x5f42b18c0f045a 0xc7630f869b0216) (w 0xeae2c08a1b07cd 0x2f942fb8d630ef9 0x79c1d581b707d6 0xb5c05d831d0b52))) (q (q (w 0x42c0be85630d1e 0xeac5f2857b0d36 0x158c18e85a903ce 0x42c0be80bb0d1e) (w 0x6dc1d5431d8d36 0x16942d181e707d2 0x5f405d868f0ac6 0x1dfa22bc69b0216)) (q (w 0xeac0db84cb8172 0x1dd454043ab8d1e 0xeac0f38a5700ba 0x5f405d82d70ac6) (w 0xc7422b869b0216 0x5f6281810b88ae 0xc7634d84270b95 0x341b2861f0c0d))))))))) (q (q (q (q (q (q (q (q (w 0x2f9420282ff0afa 0x1a3c2b183e70076 0xfac1d7867c8757 0x1aec1d58581036e) (w 0x78c305879b046e 0x1a6c2d485a30e6a 0x5f405d868f05ae 0xeae2b1810b063a)) (q (w 0x78c54b86cf0c0d 0x1aec26782370cfa 0x24c420282ff001a 0xfa40db85810afa) (w 0x1a3c16b869b0f36 0x158c18e817d0176 0x2ee08583ab084a 0x2c0c3818d19c1))) (q (q (w 0x1a3c2b1817d0176 0x3e607c87f08177 0x37a2085c4cf1365 0x167416b8ae11bda) (w 0x1a6c05d85af01f2 0x63624c874682fb 0x27cc18ecae30a6d 0x1a6c5d789ff06c2)) (q (w 0x16bc07c868f05ae 0x189a1d5c17d0176 0x224a1d7c6bd089e 0x27b21f4c805138a) (w 0x115e3478cb113e6 0xb5c29bc10518d9 0x167457084ca8b3b 0x115a2cec0bb0b5e)))) (q (q (q (w 0x3e416b860515c6 0x79c2d680bb0b5e 0x16860be85630d36 0x1a6c5748ae508ad) (w 0x172e05d85af01f2 0xd844f983670639 0x172c05b84cb168a 0xb5c34d83ab0b42)) (q (w 0x2ec2d780f90d1e 0x3ec13e40b782fa 0x167405b868f0d36 0x2dc06a859c816f) (w 0xde01b8582816f 0x2ee40185771009 0x21ec40f8989112d 0x20ac630881e82fb))) (q (q (w 0x15dc44a431d903a 0x11b423d459d910e 0x11ce23b847908e6 0x31da23bc3f71345) (w 0x24f223cc4c10a46 0x1a442ea447b85ba 0x35c06e88748a47 0x11c0228a188b43)) (q (w 0x1114224854a808b 0x24cc60f87788b97 0x3fc01445d58bee 0xbec16d80b88053) (w 0x181617b868f036e 0x7e1fd801f0879 0x15542ac851f13bd 0xfd465a46398976))))) (q (q (q (q (w 0x1c3422e870b1362 0x10da1fac6190a2e 0x121424085f107f6 0x365a1fdc5cf0eae) (w 0x1dc438683fb087e 0x23221fc5cf0e62 0x11743ab8481003e 0x1d2c385843f1362)) (q (w 0xfd4462838d0e1a 0x31845d185cf01e6 0x117c6b5401f898e 0x1c121fac45d1362) (w 0x24441fd848111ea 0x13cc27684c5098e 0x1cc4396877111f6 0x9cc47d43fb8e1a))) (q (q (w 0x3e222ec8c5087f 0x19fc24d436f86de 0x186633f87c28937 0xe8a35dc75d01f1) (w 0x1a4449543a38212 0x8ce1198d3e8d7b 0x542195c32b1231 0x43c2f441518d1e)) (q (w 0x1b3e2e0876e8bd3 0x383a22bc39908ad 0x1bcc6c047358d0e 0x6260c48e5e8e97) (w 0x1dea2fac5cd0be9 0x30046e8475d8b9e 0x25e1fb80968edf 0x2d2399ccc70e65)))) (q (q (q (w 0x1a440c140b5998e 0xbd634d82f48307 0xa5a1a9cbd306a5 0x7c40e9429782e2) (w 0x169413b805e83a7 0x158432e405f8c92 0x6b46ed42778c86 0x15862b1868f17e2)) (q (w 0xd644b182451319 0x110c35683248c87 0x1dc637a89c8864b 0x15dc43e47758b82) (w 0x8ec2b7477b9116 0x187630e88488eff 0x2edc0fd479b90ae 0x18b4240875c83f7))) (q (q (w 0x23ec2a8851704e6 0x36c17b462d918a 0x17dc56e8abc8f3b 0x17a3d2c6870de6) (w 0x1a640db81ad08ce 0x16bc49987e50ac6 0xc43f405f8d1e 0x120447d44678aee)) (q (w 0xb745e282368f77 0xc40147c38cf2 0x9cc2c947c79026 0x132421c426b84d6) (w 0x2c3421e44c98876 0x1f2e215827e8b27 0x842371c1c70dc5 0x1f360d687a30806)))))) (q (q (q (q (q (w 0x3940818d51112d 0x1f3e06d81750242 0x204c3e787430f41 0x1f4629680968f9f) (w 0xb43d0833d0249 0x1f3e40987cf00e6 0x2d3c24a85491b21 0x19e416e88d314c6)) (q (w 0x318445f47d583ba 0x1f9e15f83d88fc7 0x1fae06d80d50ef9 0x1fbe3f1837f1971) (w 0xa0c215805d12d5 0x125654084950126 0x3104222800706e1 0x26dc3f8c56304fe))) (q (q (w 0xc0c26a86810b62 0x2d5240dc7e30d26 0x13744e58551090a 0x21dc45b8b0d095a) (w 0x22b4315881b097e 0x206e41684bf145a 0x102c003842b1881 0x206e1b1881a8817)) (q (w 0x22dc6d983870b09 0x6540cb8191059a 0x10845bb80eb10ee 0x20b440984bf059a) (w 0x161637a8a208843 0x10843c2c7851059 0x187c238840a8843 0x32842b187e509d6)))) (q (q (q (w 0x63c38081971146 0x22b434985b50f0a 0x20b440d88bd0842 0x204c3f184d509d2) (w 0x2d544c8440b8606 0x66438188f10826 0x232407580f3097e 0x12fe5aa80968843)) (q (w 0x169c398860b15a9 0x7f453b81bf0382 0x104c25f870300d6 0x232407580f30822) (w 0x1fbc45188f10842 0x22dc64586f510b2 0x102c476881310ee 0x22b43f185b50d42))) (q (q (w 0x3ac36688bc81d7 0x5dc24a40eb8a5a 0x204c55f80ea81e7 0x102e1cd8a0281d7) (w 0x14b42058a3b0f81 0x28dc3f1849305ae 0x3ae42c80eb1086 0x2412210cdf3142e)) (q (w 0x169e59684bf81f6 0x222401f8ac310b1 0x210a30fc8bd0842 0xb2c1d945a78b4e) (w 0x222446089fd067a 0x169c42c87018842 0x1e163e0842117b2 0xb644708c290165))))) (q (q (q (q (w 0x1dc0d58b2b05ee 0xfc3c28b5301fe 0x22243fb85a70606 0x2ce30f842117b2) (w 0x1e840b68c4b0ab1 0x3fe42c80b319aa 0x27fc19688e1046d 0x133416d870f0d7a)) (q (w 0x289c497877c82db 0x1c0442182d7165a 0x216407f87c102da 0x22240598bd90fee) (w 0x1084444803f0842 0x5ec6258a7c8167 0xeac16b886681ff 0x312c0b785588757))) (q (q (w 0x97c45645a78f42 0x1fdc42183ab08ae 0x1df45ec82db10ce 0x4842d3806f00e6) (w 0xeae059842101fe 0xe5c04485cb02b9 0x127c02a87c102f2 0x187e53984e90fee)) (q (w 0x15441f7851b02cd 0x27fc1d5861f087a 0x1df426682db0d7a 0x18c2d3807300de) (w 0x2f6444480ff0242 0x141c45f40ff8842 0x187e08b80fe8757 0x1c063d08c4b1399)))) (q (q (q (w 0x6fc2d6863b0ded 0x5043808aad061a 0x1fdc28d8b1d0856 0x19bc00386a109d2) (w 0xb2c5bb88ad0cf2 0x50616b88431026 0x24c70286730f41 0x29cc1b383ef050a)) (q (w 0x22b40a08a8709ce 0xb64587884316ee 0xb2c33c867b05ae 0x222427487f70cde) (w 0x394409842117b2 0x1ccc4134093800e 0x27c04487c102ca 0x1fdc43b88b715da))) (q (q (w 0xd42d3801b01ca 0xbec17e8a7306c2 0x187c2108bd90126 0x24e07f81190166) (w 0x1f0402a84bf1085 0xeac07f809316a6 0x156a049c4211112 0x312c14c81250136)) (q (w 0x204c3be806f0f42 0x1fdc059816d02e2 0x26e42c80630d22 0x11207fc1630f81) (w 0x395448940458086 0x1bc3be4141931a 0x24c42c416380e6 0x15640ba8c4a82db))))))) (q (q (q (q (q (q (w 0x1f3c5a9809b0242 0x2cc0b88dc50f82 0xea4281889701be 0x140c44b80df02da) (w 0x1fdc29180fe8137 0x210c16b83b3067a 0x22b2059c8590136 0x225c059869b0406)) (q (w 0x24c04d88430a06 0x24e06f8503112e 0x222204dc1750051 0x32ca059c093142e) (w 0x16ac2c940ff8cca 0x18c03c8dd31896 0x1f020b6c0931112 0x5b409081031a82))) (q (q (w 0x24c4448421112e 0x24c502888882db 0x225a0b6c16d02c2 0xa1644484210a0a) (w 0xeae26084c307bd 0x14b450684df0e36 0x36c06a877d0082 0x222445b816d018a)) (q (w 0xeac26d416d8126 0x58c38043ab89be 0x1c6c1d580c50242 0x41c020800f116e) (w 0x24c4448421112e 0x12fe2968888801f 0xb5c4ab45238126 0x3e291800e8b27)))) (q (q (q (w 0x1e82041c46d0105 0x2ac45e81630962 0x120445183df0b5e 0x18c21d89db0872) (w 0x158c451443b916e 0x182c21d89db0b4a 0x18c21088970d32 0x12c61c788d68877)) (q (w 0x169e07281030f82 0x22b421d84831811 0x6fc0e381c50d62 0x252404e88cf0877) (w 0x21dc45b838f1712 0x10ec376461f8842 0x22dc4a4809d119e 0x7fa21dc42110ee))) (q (q (w 0x1c140e281fd0476 0x312403e8149019e 0x1c5c11c8129046e 0x1f63ac87551222) (w 0x1f409184c10a21 0x1c3c0958b01067a 0x58c45e80ab09a2 0x127c62584ad094e)) (q (w 0xe34291871b0aa2 0x187c3e0843b06ea 0x264c2d3812100c6 0x21dc45b80b310b2) (w 0x222421088970fee 0x204c00787eb0126 0x1ad42a9407d82da 0x129c37586ed0ca2))))) (q (q (q (q (w 0x228c5868b73087a 0x1dbc1ba80630d1e 0x42434e831b0242 0x3c3f5807d1086) (w 0x108444b8877116e 0x222468380931112 0x11941f1400f8126 0x1f61fb84df09ee)) (q (w 0x110c4bc87150799 0x24e32d84c10986 0x2b4a055c1dd01e9 0x2ce44584af07ee) (w 0x258a07ac5031039 0x238a091c5ed09c2 0x147c7168555026a 0x1f432986d08257))) (q (q (w 0x48406283cf09ee 0x18c034810902f6 0x20741fb80a51692 0x1cdc2b388250a06) (w 0x1f641684931056 0x27e424183e319b9 0x1a42f08503103a 0x4bc0528b6319fe)) (q (w 0x20b439b8825095a 0x1f440b84931056 0x4be281873680fb 0x124c415816d905a) (w 0x4be097882a879b 0xf3440e83f71c05 0x36ba03ec07d0f16 0x7d441185710d32)))) (q (q (q (w 0x153a1e6c1bf038e 0xf8c3a883270592 0x15a465d84830eb2 0x17842f187d103f2) (w 0x2dcc2748819104a 0x10441e68069014a 0xfdc5a484ad086e 0x20ac39b807d102a)) (q (w 0x18ac2b3882d0b92 0xcc203ec1f10926 0x209403e89a30a1a 0xfdc39b84e91032) (w 0x3d4249882b105a 0x20b4249882b0e6e 0x2064412822e80fb 0xfbc552407d80fa))) (q (q (w 0x3d62098be2814b 0x16320cdc2bb0335 0x1f441441f98d5a 0xb261aa8b968577) (w 0x1474193c59f102d 0x1f92198c4930d42 0x1b1415d43cd8d1a 0x5c45be42bb9042)) (q (w 0x10ee50b881c879f 0x120e39787730a89 0x20644128a1f0e36 0xff4356807d0b0e) (w 0xaec416852b1042 0x19a441642bb903a 0x17ec15c8e750c92 0x12bc414878b0b5e)))))) (q (q (q (q (q (w 0x338c500849f095a 0x205c15d831d0212 0xcc43e4881d0876 0x146c2fd87388577) (w 0x101c0da84e70b06 0x19ec0f3880101ba 0xdd451583170626 0x20b434d88c50bae)) (q (w 0xcc441585030e6e 0xff615d868d0ac6 0x1c6c471880d0eb9 0x23cc1f786d08927) (w 0x124c28d852f09ce 0xb7c0f3880101ba 0x23ec22e86670cf6 0x23141ba83170626))) (q (q (w 0xff4410807d0256 0x20943e48ce30472 0x207c34d85871032 0x140c39b882d0d5a) (w 0xff6198882b0576 0x13cc47d841f0eb9 0xe44263872d0e0a 0x1f446284ef0712)) (q (w 0x1f640c88251042 0x13bc25e8bfb09cd 0x140c40f868d080e 0x195c2b7441f81ba) (w 0x1f427785ed0326 0x6c3d4841f1042 0xff40728b310202 0x1cdc416881f0b0e)))) (q (q (q (w 0xcc441582bb0a06 0x140c39b882d064e 0x6e198882b0576 0x38da03ecaa30fb1) (w 0x182c6c48bad03f2 0xc4c29583750dd2 0x207c2818109103a 0x1fe40ee86ad00fa)) (q (w 0x1c943e1407d8036 0x20743e485b70d8a 0x42468880d90a06 0x1fe4198882b0e6e) (w 0x63427f40d98036 0x20844fc841105ea 0x3644148c0d095a 0x3444189894b0cf2))) (q (q (w 0x1cdc2818109103a 0x20ac34d807d105a 0x6c3fc81dd0662 0x1f633386e08037) (w 0x140c39b859f1059 0xcc44158a17103a 0x6361e1844281b3 0x14bc2a8845f0d85)) (q (w 0x1cdc51f882c8327 0x7e6198882b09d2 0x207415dc52b1475 0xbd60fc881f0a06) (w 0x39d4084859b1051 0x36440b88230f92 0x1e2c17a882d0036 0x6e0fc881f1a8a))))) (q (q (q (q (w 0x205c00d81770f51 0x1bcc6ba41f981b2 0x14cc0b6881c85eb 0x5b6198882b0a5a) (w 0xb0c559865907a1 0x12bc256878b1052 0x1ea41cd87c90aa2 0x7e406c88170036)) (q (w 0x129c049401b82da 0x29441f784d9087a 0x36f40fe823b031e 0x11cc5ac40d9838e) (w 0x1e2c0448e27013e 0xe5c06c806300da 0x20943e487a90206 0x6c3fc88151032))) (q (q (w 0x10bc34384e9103a 0x3641c78dc081b3 0x1adc411852d133a 0x1cd43a586710d56) (w 0x17dc2ec891f18d6 0x20543e486c50d0e 0x1bcc00d87f9103a 0x5dc0bd849081b3)) (q (w 0x18bc064890e82db 0x4ec0e383ab1a6a 0x175430588231712 0x17dc2ec871b0c96) (w 0x1b1428d8d8f0d0e 0x1f24379816d01b2 0x207440a8819104a 0x366274801b0ff2)))) (q (q (q (w 0x4ee60380931321 0x4ec049813518ed 0x9244638193140a 0x1c6c35686c70d86) (w 0x4e426f416d8a56 0x4e6295851907e2 0x18ac40c882502d9 0x207400d881509d2)) (q (w 0xcc418e80d9105a 0xc34618859081b3 0x5b632d84bd0cae 0x36606c843b102d) (w 0x1ad41c382d30651 0x20a402c881c83f3 0x179c14940d981b2 0x1ac1e5837a8477))) (q (q (w 0x104c07a808d008a 0x184c11d8978808b 0x48c02240f5895a 0x128432b84f3003e) (w 0x2afc4798d650826 0x23144c9819301ea 0x207c22e88fb0256 0x206441285030d5a)) (q (w 0xcc43fc882b102a 0x7e06c84d50036 0x20b2022c331025d 0x7e06c8045003e) (w 0xe34488813508f1 0x23ec46285510902 0x20942aa81931326 0x14ac4d882491032)))))))) (q (q (q (q (q (w 0x6c40a86ad14a6 0x2064412813a808b 0x231c38d881d09d2 0x1b1c28189b10492) (w 0x4e400d88150d5a 0x1ab4363881d0c56 0x361c19140d98a06 0x27ec34c85630b66)) (q (w 0x20a4594858d0c2a 0x26c4481860b01b2 0x7c40c86ad0d8e 0x6c40a89490e36) (w 0x168c62e857a81b3 0x182c59486990ac6 0x1ba432986b081eb 0x159c34380f5054a))) (q (q (w 0x2524281881d1032 0x3d641484ad105a 0x17ba091c6c51059 0x233c358872b0ed6) (w 0x1ce431581230ace 0x1c6c40e8819104a 0x48e06c85031292 0x4be0568bbb07bd)) (q (w 0xc2c0e682d507bd 0x15ec2ae812f061e 0xfbc2de8687128e 0x136c26c882111d2) (w 0x6c40a88251322 0x18ac416881d003e 0x129c00e83e2825f 0x208a09ac4370872)))) (q (q (q (w 0x6fc208858b159e 0xeac23b81351042 0xc2c374804907be 0x196c32984c30612) (w 0x1c6c40e8825025e 0x6c40a85031292 0x42a097c12301b2 0x6fc5ac83090596)) (q (w 0x168c2d28601084a 0x158c2d9868701ea 0x182c59488210d32 0x20a4256863108ee) (w 0x3644168123025e 0x207400f801b102a 0x182206cc5030e36 0x1f2436688290de6))) (q (q (w 0x1ea41bf8817003e 0x20b400d8815071e 0x140c40e80d9008a 0x7e281881d0a5a) (w 0x27ec4bc844b12c5 0xe1c1c684850326 0x20a425688c50256 0x20543568819104a)) (q (w 0xc1c4f240458036 0x1cdc523882c81b3 0x1284198882b003e 0x64c47d80d911e6) (w 0x2094462812b071a 0x6c40a86ad1032 0x1cdc41680450c56 0x7c40f83311056))))) (q (q (q (q (w 0x18d412081a08037 0x12044bc401f8c62 0x257446786e706ae 0x137c32984c108b6) (w 0x14b42a880d1136a 0x3663508508808b 0x123404840f589aa 0x29c04f846d0972)) (q (w 0x3362048c08500de 0x1e0204fc2db01aa 0xf141e0809f0122 0x1f7c55686f502ee) (w 0x141c6c2887a8247 0x3c37a8893095a 0x5ec3ef8a5f0de2 0x2d0c04180a6825f))) (q (q (w 0x21ea041c2250556 0x59406f8135940a 0x4bc06d81230f66 0xda437883d48247) (w 0x176453c8afc825f 0x4e615f83690d16 0x4e409dcce907b5 0x6863ef86f306d2)) (q (w 0x682149c91f1499 0xda437982930a36 0x68401f81348343 0x1bcc09c83db02c2) (w 0x21ea09ac7df06d2 0x4d40078d5d007e 0x16f41f082168343 0x68444585ab035a)))) (q (q (q (w 0x8f456c41a1857e 0x25243a284bb0ab2 0xee458f8c43174a 0x7ea0b5c38302d6) (w 0x27cc00d41c18382 0xa963d1801a83f7 0xbda169c3690035 0xe741cb89f30366)) (q (w 0x158c2d7822c860f 0xc3e29984be845b 0xc760018c6110f9 0x34ba193c32f046d) (w 0x29a2194c1dd181a 0xb5c689432f9522 0x45c08d876e8663 0x1a5c37a8a950d0a))) (w 0x31ec06a84ca86f7 0x225c2108888873b 0x783 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,139102516093015),(2,1805979735667294212),(6,119860593524869),(7,16912916604),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(13,1474612),(15,2292184664060767528668248936874000),(16,1573027),(18,1335399),(20,720663361486987399),(21,7674638256168252850309),(22,103366240837765),(27,73753182891143744275644557),(31,117110941851817),(34,477428294175088693),(37,14647106643980540108804),(41,1040433780048076967),(42,5838921759),(43,846776242526715989),(44,925781),(45,1139536064345866327),(47,4888650045273899197649841059971253),(48,136355548954689),(51,62127104729095),(62,9335178530961013309619),(64,10604380193),(65,477902587829124466117000102020),(69,1966187),(70,11953940565911384195142),(72,8855229876886603702407),(73,17614015441850944126937938658496708638),(74,19647332235249081842548777),(75,55531511914532),(77,87421107708039),(78,4161200166),(79,136901815607443),(82,887277853652852772),(85,8560329687830308921480),(89,8412679115216517406737),(90,218258896838660),(91,127008962437301),(92,80273342496881),(93,1139528367697362984),(94,954868682508107837),(95,1121527164670107874),(96,16710811732),(97,1182075622925584638699248678375628351238979588),(101,50583239565331),(105,14647097636781151133702),(108,14363033721),(112,8117526774614708363397),(117,9297915686062572347456),(121,4990067045959009042490299283677343),(122,14362288213),(124,1966243),(127,116010624778388),(133,76473634987712128990503090),(134,14905446628856108081184),(137,9445818439365110792337),(138,136903426236500),(145,75263528346768457698779222),(146,35738154770449),(147,4501284810151336230943),(149,8389353559),(151,9335174003719872618656),(152,17),(154,9335137986467927072854),(156,9335137974922249642146),(157,1153027620096835676),(158,9482765956958927716392),(159,56630687834167),(160,32038969437732522441342982),(161,9003042556542897758381),(165,35738154827823),(166,563000536660934676),(168,8707894651364685815941),(171,10847149433936289382440),(172,139101174259764),(173,1157564208629350464),(175,549711270910478344306795102350),(177,1134987380178100348),(179,990909030104334517),(180,67627347927078),(181,58278545989663),(182,74357129228998971589320742),(185,67074370428967),(188,62871669760841434258464913),(190,9298122900030184144946),(191,67625804243023),(192,761196308023378055),(193,74961924171235297130455103),(194,614092012816045239529502998692),(196,9445872482559699771552),(197,843855),(198,1010191112391524742975638306882),(201,8389607501),(205,1085469776657268881),(207,486444291670253573),(208,8892294519963281334358),(209,10773132750418941878276),(210,10773348923201055662084),(220,810742502202318980),(221,1026915284316102788),(222,1026919682631049348),(224,247725470450524196),(229,959346993972412502),(231,10846928735012546469894),(232,10847144907794660253702),(233,74962403908204791326908433),(244,1153027619224346784),(245,463906499438485545),(246,1035927981128999046),(247,1035927981732978822),(249,614075992150516293606721912913),(251,14295670947),(252,32989308706842),(253,869298643609600052),(257,12281765975),(258,12684107831),(259,279807395833728110513388732462),(260,10805551189),(261,1744450652739608897727085804568580),(262,35738288988177),(268,2150158270771006118245676999884844),(270,262473816140654823666065154054),(273,1806001728584532012),(275,1884323),(277,5704785973),(278,1085494519158710445),(279,563012082942648386),(280,869299194305052831),(281,9335174003719268466836),(282,68725181480980),(283,102266259734690),(285,563012081197359145),(295,105016045478050),(296,66800826099900788803485832),(297,9445800424966601416864),(301,74357129229051205103542439),(303,855784544581509207),(306,68727060865109),(308,9445602264932790034577),(309,56629546967087),(310,30239925592079),(312,62127776063527),(315,2474706541639984282934696663859250),(318,74357940782199410422628500),(319,74357793388417197140459718),(322,138555176943740),(327,122105677222655503794348064),(328,35737148137504),(329,77380587593326033307607208),(331,508965037244170305),(335,8117553797861740028052),(336,454917444138868777),(337,277330607695589446404865884176),(338,1031430430090666036),(339,9445602263833949544608),(349,8389304351),(354,414377898989232148),(355,1080966726785761424),(356,68727060865089),(360,117109263630376),(361,139101174472756),(368,563017031214342189),(375,980482667179540401472563265577),(378,626470504780333200254396809376),(379,103366241058964),(384,77380587377131808972079252),(386,9335174030110903541973),(387,69218124476437017641869460),(391,16913170525),(393,104465886920854),(397,1107989974220185750),(398,1139536058171293783),(401,33539064520742),(402,2535581006945192283979031268245550),(403,1130507421997170850),(404,8855477612800871121065),(405,9335092958717990576297),(407,7584145478),(408,117110270763172),(409,549493036716564530),(411,9076897086833086128283),(413,10134151253),(415,14905446628856040955950),(417,562985691710447648),(425,309512213530320783239559954462),(433,7584145495),(439,139103590449315),(440,5111771407403501709985383521550468),(441,37783101318053064834777134),(443,14905446628855638204448),(445,9187564022332707479714),(446,2150098843603716459575852614696964),(458,963869836059918422),(459,869299742987010207),(462,604187283132972998913174847620),(463,860288145685758111),(464,100612898086999),(465,100615448461398),(469,3911124121526621863942),(470,65799321355020657353726916203624054788),(471,9298289548613519884462),(472,3800484178484686872608),(473,117110606307506),(478,9002880407713986551985),(479,43984156532769),(480,138552828133500),(483,963850594338021462),(484,9335016377178527531072),(485,5838921747),(486,8892393620049025999012),(487,745537),(494,80273342496835),(497,32039670540121858879045636),(498,216060880781411),(499,887298196832829572),(500,72543445139993318931087368),(501,950348591616016516),(502,124804368744580),(506,8389238854),(508,4612140932571314167849),(509,20771398479255693815495819495978942508),(511,11953940565911115702276),(513,869296994543542434),(516,463901001746030614),(517,1121502422369714335),(518,7583752245),(519,125358554259588),(522,1121531563320582337),(528,138546787311701),(529,12027736550504988786756),(532,901211),(533,117661570228358),(534,508942496182009897),(536,7584145446),(543,8389124143),(545,15053020595190753755202),(547,923326993851793540),(550,932334193106534532),(552,105561505751093),(553,986377388634980484),(554,1121528813735911607),(555,8449478085502700003490),(556,604179726055337331169753841814),(558,1024047),(560,1024017),(563,1139537157682937943),(565,9445872508950931841197),(571,59380406648917),(572,68725584338970),(573,860288146155643045),(574,512560070679870683213390626860),(575,954863736451006548),(577,302091223419751156963953180738),(578,7584014415),(579,1107986125593690175),(580,1139547611097506012),(586,4990067045959009042490299283407007),(589,139104664338552),(593,77682782186251897032548514),(596,139102583545977),(597,7382360095),(600,3691241494),(605,630816),(612,11953940565910712549380),(613,131951194325124),(617,981902380739747986),(626,1810497),(629,1121523316177797284),(638,9334921801041160978575),(645,139104663568484),(646,59380540940373),(647,7382507579),(649,122610379292876),(650,4501510013223724130348),(651,33551491928950896100589612),(658,7583997984),(666,68725181653069),(667,127005875388551),(673,16913244372),(675,46733271162933),(676,72544109506577676493054118),(678,262474118076966323544475885574),(688,70126220964851420994281604),(690,15436906723),(693,623995533130310267332199784581),(697,486444289657118765),(699,16979255381),(700,2150190453584585897409895756611588),(703,1062977070777794724),(706,75264524470952287177801887),(708,1153058409979691239),(713,968374537346662550),(714,16107003952),(715,74357793388417197140451526),(716,16107307089),(717,100615381196903),(718,1139547059529613432),(719,1024065),(720,1117009815576559736),(725,125906229469331),(735,140754200355045),(739,9334921801041160978591),(741,14967029965),(744,15301697621),(746,76473561187227784720392404),(747,16845824150),(748,9335137994714264248482),(749,106115154362527),(756,968380035039117471),(760,13429734148748914294828),(761,13429788193594314162220),(762,37480722248663321169739820),(766,4612194960922965811241),(770,8449455562004655816817),(771,1135039063399170220),(772,9445872482559229968543),(775,1139528367697477686),(776,88255311515560969450618884),(780,1139547610426122409),(781,463924641380319239),(782,963886881375723584),(787,131957436039342),(788,131407076245678),(790,309517956444535842684684156972),(793,508967235126427693),(796,37782842869970252465537056),(798,1139528366354800704),(799,34156250072245528466833466),(800,1751936540138848260),(801,68723168157741),(802,77380144848956864553672879),(815,9113736533434378395812),(820,1958013),(827,131951059763232),(847,1769950938648330244),(849,8560329682331811217570),(852,76473782561672966346342588),(861,127556302217379),(862,117110606307475),(868,68726725247036),(869,6678387956154769383516),(870,925788),(871,1121528809709158545),(872,8187928644),(873,633901773748872709502720655520),(876,1121523866068074621),(879,5030607092461034819025519951233160),(881,463909248217456662),(892,16912310364),(895,37480832969660160073408558),(897,1842008532686258180),(898,1787965337157812228),(899,9335174030110769184956),(900,1751958533056086060),(901,1823994134176776196),(902,1819512527466643500),(903,7748447747163028619411),(909,753743),(911,15089670863666976956420),(913,3252519),(914,1044962119425319062),(915,3350823),(916,1769972931565568044),(918,1783483730447679532),(919,14499618272979467206722),(920,1842030525603495980),(922,76473450461726243993059496),(926,647200),(929,35737819226129),(930,483359),(931,131957436039359),(932,3252549),(933,76473561187221734990135458),(938,14794766178158820032578),(939,14942340130748496445506),(940,14610298737421724516418),(941,218259904036963),(943,99515802632276),(944,7121289985950399873183),(945,80273342496875),(946,18777495591306578706251749383349805062),(947,1026900988382969956),(948,954843394345042004),(951,9076897063191639670932),(952,9187586566722411831477),(954,9187586566719794487465),(955,864771401797632064),(956,1139543212379906212),(957,1139536064413335652),(958,1134987379439861884),(959,486444291670286381),(960,963850593599782998),(963,1153060604975915181),(968,1121499673590669445),(972,127008962273404),(973,1117010369560707136),(974,103366241058949),(978,76473450452700903064961188),(983,711649014467035166),(989,8389271631),(995,6198664521646495924264),(997,609139043437913678975182946438),(998,70126147015728496335175842),(1001,819735405523927094),(1002,72544109506565580791373993),(1003,1035908187637710950),(1006,563012082606809141),(1008,77380586962747861326274601),(1010,9003096605238333579428),(1011,9445818439365110866080),(1012,7583809583),(1014,2150098843603716500108249126813702),(1016,343045504566678581970258927184829006397608),(1018,1040432131183337631),(1030,499771),(1043,217710416379936),(1054,382836208453361669),(1059,864791743903596608),(1070,454900949786730537),(1073,77380587534779238487335080),(1074,262470492037476332793661603884),(1075,73752887527039391577047177),(1077,1117012568181407864),(1078,887309742778802308),(1080,1116993323036344440),(1082,1116972980930379896),(1084,26391030824977),(1101,35737282355232),(1107,29140078370836),(1112,76473561133178539126186157),(1116,47833319546887),(1122,1024062),(1123,8389058591),(1124,5839167510),(1125,563009333223923780),(1126,563012082606972964),(1127,679998),(1128,6912925718),(1129,1071984270166614182),(1130,508967237945114662),(1133,34088551882774),(1134,47832447229983),(1135,81919790997589),(1137,8389361724),(1138,83021986971678),(1141,8744711522236567945300),(1142,134702322122872),(1143,10810269458237556883522),(1145,2271904730338006202848682145497134),(1147,9335137996365948010692),(1149,1024110),(1150,463926290647785513),(1151,7382687766),(1155,8187813943),(1156,8389140535),(1158,135802303979668),(1160,262470492037476332793191841836),(1161,30240126828564),(1166,1116974629257904180),(1167,9445872508951536042172),(1168,1139547611097506004),(1169,139104663568468),(1170,1080945831702069300),(1172,968374537145360519),(1176,73753035317191154599231637),(1177,9003096605238333579460),(1180,9445872508951535780027),(1181,7584145470),(1182,105015844151461),(1183,8781695141206178586793),(1184,74356059200793093166407842),(1185,8892375584755768656008),(1188,745534),(1190,507955),(1191,5704908817),(1193,8560158544446727987336),(1194,5838979094),(1197,35738154885152),(1198,32989040254996),(1199,8389607477),(1201,8389492796),(1206,68723033915428),(1209,56629211357225),(1212,262470492037476332793527459884),(1213,68725315903543),(1214,623995533130310267332200071364),(1216,5132024103121443089841977275252868),(1217,1139514621721690274),(1219,9002970490152766570589),(1221,623994323909329235074650570885),(1222,32989040255012),(1223,1121496924677243028),(1224,55531511914578),(1225,483383),(1226,9335097462319832473764),(1227,56628540219439),(1228,34088551882790),(1229,4362584112),(1231,851279296895164548),(1233,486444291267928132),(1234,74357940741665912788271252),(1238,454892702644117542),(1240,8389492828),(1242,5704925237),(1245,1026926273861558336),(1246,7584055328),(1249,1024032),(1252,1153058410315186357),(1254,6174670865),(1255,68725181407252),(1256,414377898519330836),(1257,1139543212245295273),(1258,1024053),(1259,8389304373),(1260,633901471333153050184327233708),(1264,1098981675453816996),(1271,563009333223923732),(1273,869298644079460514),(1275,68725181546556),(1277,309519165997544756919495245870),(1279,1098977826827509908),(1280,696400),(1281,1121500773102272671),(1282,696352),(1284,9999933525),(1285,5704925204),(1287,1044962119425245271),(1289,30240126844950),(1291,696385),(1293,8560320698775009263749),(1294,1024060),(1296,77380144655277888233537695),(1298,563000534983155732),(1301,75566940623001156706558099),(1303,6107619398),(1304,62126769496105),(1305,7822131103828367949879),(1306,6912958551),(1307,5839167541),(1308,6174547999),(1309,753695),(1310,7674566190327676371077),(1311,1024031),(1313,968361891486400648),(1314,753681),(1316,1024113),(1317,131955623436372),(1319,8389140511),(1321,68727664713788),(1324,68725315903508),(1327,77378373754332164943773841),(1328,9335137996365948010660),(1329,8560329705973257527465),(1330,1116980128896811128),(1331,72845455265533977341075592),(1332,8188207207),(1333,8855301951524279926928),(1334,1121523316177813670),(1335,1076465326785740958),(1336,68726255444053),(1340,9003038032051945513128),(1343,614092010897345138692159750264),(1344,131957435981998),(1345,14295171158),(1349,77379812613877415105822880),(1351,62129655570480),(1355,74357830281905344559308966),(1356,7382507575),(1357,68726724976693),(1359,9076838540034976702526),(1360,633901773896662832675353378978),(1361,1564797),(1364,136905304703060),(1366,9445602259984048185489),(1369,9335137974922383736992),(1372,1139516821281816738),(1374,9445872513900143747260),(1375,56630687752233),(1376,1080990368634101844),(1377,925761),(1378,124807187701924),(1380,124806717800596),(1386,7382458423),(1392,125906363785349),(1393,1108016912255041711),(1394,1107986125795221654),(1395,1040435979809603759),(1397,1139547611097129129),(1398,869296994543485073),(1401,8389304385),(1402,1153027619761283231),(1405,9298239956233342033961),(1406,1085473625552068770),(1407,14429905059),(1408,58337681405932862709162129),(1410,1135007166018068534),(1411,1135033556780195901),(1412,252559716987521837668862312452),(1416,125355601207437),(1417,9187518997881305768086),(1418,6174547985),(1423,35738154696735),(1424,35737685065760),(1425,4362510367),(1431,9445602263832808669343),(1433,10604380240),(1435,454896551270432809),(1439,532369531816794499237045960839),(1441,7047444454062500708488),(1442,1098981675319574661),(1444,7583858696),(1445,6936790978778857381956),(1448,55531042119757),(1453,869291495843684413),(1454,954849988058800183),(1455,508963389520142377),(1456,15053052129185043718210),(1457,508966136890007593),(1458,55528894382085),(1459,508942496047636512),(1462,9150454357554480742416),(1464,968380035039142047),(1465,6107603012),(1470,745504),(1471,477417848747499561),(1472,1026918033095172228),(1476,7382425631),(1478,3691388975),(1479,391843407506776071),(1480,6912925758),(1481,8892362075606959333524),(1482,1139547611433148585),(1483,68727060865084),(1485,68725651243067),(1486,8389361723),(1487,68727060865116),(1488,8187682863),(1489,67),(1490,401455),(1491,307042983687519092713074475052),(1494,8781695141205171814550),(1495,1098981675453816980),(1497,110621214004751793209720878),(1500,136902083264576),(1504,1139516820879220884),(1506,9003096601389706879145),(1507,30240126918697),(1510,8486322024707429556361),(1512,9335047913926496157736),(1513,107),(1515,532539),(1516,134702322122836),(1518,103908211408928),(1522,108312969494662),(1524,563000534983155748),(1526,968378385771700374),(1527,1564794),(1529,12684599388),(1530,1139547611097202752),(1539,2271899778577775274351287710793772),(1545,136353669906525),(1547,8389533799),(1549,138555109081181),(1553,1035944475413372992),(1555,56631627382820),(1557,262161),(1559,116557896908881),(1561,1135007167897313334),(1562,851249055224471620),(1563,815220258809544789),(1565,77379074744117759553290256),(1566,105015575683230),(1569,7382507551),(1570,1031427681043259561),(1573,138548129792081),(1575,131957436063918),(1578,463904850171019311),(1581,56631426162767),(1583,1116985626119446648),(1584,8120885333),(1585,563017030878896181),(1587,62129789599789),(1588,563012083211083824),(1590,1040432131183132807),(1591,130298906689604),(1592,131404995559591),(1593,925728),(1594,62128581246993),(1597,73752887527039391577047172),(1598,76473782561661418051346605),(1599,2028404386586195586886435954900998),(1602,100613703393367),(1605,1153058410181042407),(1606,5369241631),(1607,2150098845719558045365482201071620),(1608,1139547611433148645),(1609,1121526065091354820),(1610,3691814546196360548097185681571974),(1611,9187519006128649724039),(1613,7584186416),(1615,1810464),(1616,136905171460325),(1621,127005875314835),(1622,55531511914516),(1624,869299743725289634),(1629,7584202800),(1630,7583555601),(1631,1548413),(1632,4362567735),(1633,4362526773),(1634,1031427680908943508),(1637,3394583752918373408805),(1638,1031423831812767891),(1640,77380587633871627314798765),(1641,67074571862063),(1642,761195758267564177),(1643,9445872497404247711892),(1644,1121499673456427156),(1645,549501283858915383),(1647,42540427911505465924779328036943560866),(1649,8523265057398753345686),(1650,35737685082132),(1652,1319004),(1654,1712220),(1661,62129789337617),(1662,1135039063399170237),(1663,508967236401635369),(1664,62126769479721),(1665,1117020816129425449),(1666,4362584124),(1668,35738154827793),(1671,122610379243678),(1672,1040432131183288470),(1675,1139527816666603701),(1676,139104932995303),(1677,1031424932129833108),(1678,54432000286740),(1679,792729753027379335),(1680,1040432131384664214),(1682,47832447107094),(1686,62129185644621),(1691,604186074354943536044875022504),(1692,67077793103919),(1693,1040457421293019305),(1694,77380587606845629893542076),(1696,696351),(1697,563017029805056045),(1698,253969),(1700,454892702778335252),(1701,563000534513369133),(1702,391858251249369095),(1703,8560329629548675391510),(1705,1139536062601142440),(1706,716154814057291912),(1707,1044931881915957381),(1708,68725181521951),(1709,47833118138390),(1710,99514191749205),(1712,6912925781),(1716,75264155684703895750516887),(1719,1810512),(1720,262474118076930293647676858374),(1721,925713),(1724,50583239688245),(1725,925727),(1726,105007723020320),(1729,563017031214809165),(1730,8389304400),(1735,1810641),(1737,35738154827807),(1738,55531511914549),(1741,454892702644117521),(1742,860244157368016937),(1743,463926292795285545),(1745,35736879661073),(1746,1108003718115508390),(1749,56630687834143),(1753,463904850171043881),(1755,118210252169382),(1756,1783520567308533806),(1757,463926292661051433),(1759,1044962112981942327),(1761,1819512527936544812),(1763,136350046027809),(1765,711649014467035221),(1767,1810545),(1771,6778708053),(1774,62129319714871),(1777,7583998017),(1778,74355948493304299130757207),(1780,74356280534697629862477956),(1781,131951999557744),(1785,11342110805),(1788,124807321936022),(1790,633901773675207332047424340128),(1796,2150158270771006118239079124811820),(1798,26391030841351),(1800,574474000446768720772995268740),(1801,17614035657403322253988199937570127876),(1802,77380144655278989490118816),(1805,5839118368),(1809,727939572700690847966047551493),(1810,1040432130780553366),(1813,1819512527936528430),(1814,50583642497050),(1818,1040432130377310230),(1820,292763115857379348),(1822,7584063549),(1823,925757),(1824,47832447205383),(1828,896320791733649543),(1829,6107619350),(1830,262471399174571908733356851244),(1834,32038969464754120205443078),(1835,477429393686798377),(1837,454896551404675113),(1838,851235858467405865),(1841,9335137974922383736991),(1847,9335137974922786513058),(1849,6912925751),(1850,9335137974922383736977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2650072 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf0e1b4813907b5 0x9d21efc38d18a9 0x15dc4424275971a 0xd6c4b143e18006) (w 0x107e4eb887a87fb 0x13e028804f0625 0x193432585f90b89 0x18b40a78478884b)) (q (w 0x231440685550326 0x14ac4d882490d5a 0x389415c83d0885f 0x6a15cc39b0202) (w 0x91417844399542 0x18b221dc35912c6 0xd2409589b10326 0x14cc35688e306ba))) (q (q (w 0x6c60d8879c8257 0xd264628b5b11c5 0x119c446444b8586 0xc7618e888a88b7) (w 0xe4a233c19712d9 0x189a236c7290e7e 0x100430344738dea 0x158c34084eb0afa)) (q (w 0x1222240c1b90b62 0x1414307448d8baa 0x16c42b044918a0e 0x12e64ea801a8927) (w 0x1b6225ec5051069 0x210c25fc5b10ac6 0x1a0424644918922 0x141c1424305860a)))) (q (q (q (w 0x79c7248c96850b 0x131e2cf8284891b 0x28aa268cd691625 0x158c3408693075e) (w 0x2dc2408229044a 0x13863038d368903 0x77469d854909a1 0x152227bc5b10ac6)) (q (w 0x6d44c0451198e2 0x389439289950c4e 0x15dc62187b30202 0x2dc282811509ee) (w 0x16c42b180bf0c16 0xc142838491098e 0x1cd438341b5898e 0x2162182c0b715d6))) (q (q (w 0x141c22a8305097e 0x1bea182c491036a 0x141c08a85bf0aee 0xc140da84911772) (w 0x262c240844c836b 0x11cc5408445192e 0x1bc407c85b10ac6 0x123421544558b7e)) (q (w 0x78c312828314da 0xca20f1c50108aa 0xdc2194c5b10faa 0x19f428284d30012) (w 0x113c2708229075e 0x1a4c5718473088a 0x2fc19481e3016e 0x16c42df86f10ac6))))) (q (q (q (q (w 0x1c3e540098d02 0x25f412c81b9088a 0x1a043498c9309d6 0x48212cc5b10ac6) (w 0x2a042d483110412 0xec01884e1044a 0x2dc3408693080a 0x1bc42d88563017e)) (q (w 0x189a018c3290b7e 0xdc443684450e4a 0x3e405b82590062 0x158c05f832903c6) (w 0x16c42df86f1050a 0x96a018c0090d02 0x14442d4827f0932 0x78c00481150062))) (q (q (w 0x2fc18281b50652 0x12442d885630d26 0x298c27d84d08013 0x1a4c18a83130cf2) (w 0x28f2018c5b903ba 0x8547088a6b006a 0x45c08c81050156 0x34443518cab0202)) (q (w 0x313c24e8a630cf2 0x3e414187471502 0x2fe01885b903ba 0x85401a80a114d5) (w 0x45c08c8de90156 0x3e43518cab0202 0x122c018869303ba 0x16e427d842b092e)))) (q (q (q (w 0x24fc5d688d300ba 0xc62dc81dd017e 0x14144198df31069 0x20da018c0310a0e) (w 0x17625e80091bae 0x17602e85071065 0x3541d18c6d0171 0x2aa2050c2d701b6)) (q (w 0x42444980e51192 0x14dc1ce80db0ede 0x2ae349868505ae 0x221205fc39915cd) (w 0x37aa08cc57700b6 0x6d608c88bd0816 0x78e45e8aa31405 0x78c3de8d591551))) (q (q (w 0x22f402e81b510aa 0x6d600480310232 0x22f444f8467101d 0x6c0da82cb0232) (w 0x24018805d0156 0x2ac28288928157 0x1e4405f89f28157 0x16c08a40bf85ae)) (q (w 0x195c26e41b58aee 0xfdc06881e38542 0x96628381148413 0x361212dc05d0412) (w 0x6d44518259095a 0xc4004825b1116 0x96e28280ab00ba 0x9fe402805b0175)))))) (q (q (q (q (q (w 0x141413f8a491025 0xc4004825b0156 0x63c466825884b7 0x6d406d8813131e) (w 0xb5c3428537073a 0x31ea12cc805100e 0xb5c34280bf0142 0x4046c987b2817f)) (q (w 0x28417d827d067a 0x1a4c05f884b0536 0x2fca050c2d70d0a 0xe7421087910a56) (w 0x1a1429b8115036a 0x96428380a105ae 0x141412d801b01f2 0x2ac02e80310012))) (q (q (w 0x16d433186d88063 0x19fc34183c10062 0xfdc0f140a18a0a 0xc40508c8a8157) (w 0x145420983fa8143 0x4545388bb8817f 0x2442688590a0e 0x28437a86ef00ba)) (q (w 0x1bbc14240098062 0x242cf80310142 0x1a4c2da87708013 0x158c2b584928063) (w 0x2aa202ec6a50b72 0x141c4448d191586 0x165c1b840a18b3e 0x158c650856b092a)))) (q (q (q (w 0x6d62dc86930d02 0x222434987751495 0x186444484b90c32 0x28628380a11092) (w 0x78e050897b0011 0x5dc0da8b9f1115 0x14ac00488c70f66 0x18ac26a86190782)) (q (w 0x135430c83c103c6 0x365444541b58142 0x224c3b884150036 0x1a4c29581b512f6) (w 0x135430c83c10012 0x5f20dac5b90142 0x1354004801b059a 0xb2444542598d7e))) (q (q (w 0x1afc26a889300ba 0x1762dc86931392 0xe540d588e519a9 0x1b3c16081df042e) (w 0x96e3d985b900f2 0x28e412d8b150f29 0x78c425825900ba 0x1760da80a10a56)) (q (w 0x212c2bb8de31125 0x1741e085771a32 0x14140da80a109aa 0x256166809480bb) (w 0x2e8c0e08b8f0439 0x3aa050c197059a 0x212c424857712f6 0x17400485050a0e))))) (q (q (q (q (w 0x284431801a81d7 0x16fc02e80090a36 0x2aa443e86cd0de2 0x200c3788d190b7e) (w 0x141c06088891102 0x15a050c0eb00ba 0x82400d83690a5a 0x15dc05d85bf1116)) (q (w 0x28426a83c10de2 0x286075850500ba 0x1fc446380f30f65 0x222c2b185b11942) (w 0x1a14018889304ca 0x1afc00483030d26 0x141c282887b00ba 0x141435f817c8063))) (q (q (w 0xc400d82cd0a0e 0x19a42c440318012 0x25ec55440f38dea 0x292407980310012) (w 0x2424018c0eb0142 0x336400d40a18012 0x3ce1aa89f681d7 0x6d628285070ef5)) (q (w 0xc20f1c0a11146 0x24650860b1532 0xfdc40141e383c6 0x378c68c8892843b) (w 0x141428383c10182 0x46212cc0310142 0xc412c8d191462 0x2ec0f185670012)))) (q (q (q (w 0x28428285070782 0xd54409400980ba 0x1761aa884a8063 0x28642485771095) (w 0x4662d484950b49 0xaa0f1cd2d07c5 0x1414402402b8336 0x5bc089878884b3)) (q (w 0x23141ba855502c2 0x962089c5330dea 0x96e2b3881300b6 0x204c12d85050175) (w 0x123c5e889208177 0x17dc2ec864f0c8e 0x2ec40385bb0912 0x44c37a87c51026))) (q (q (w 0x20241b182588177 0x2ee05d880f0012 0x1d62089c60d1711 0x35343828c7f0bd6) (w 0x194c35780c7019a 0x352c363895d0d92 0x154212cc2cd06b6 0x5fc363425b894a)) (q (w 0x6a0bfc35b04b2 0x10bc4714259968a 0x3184402427f8a56 0x1eec23c89108543) (w 0x64c1248391029e 0x231436385550aa2 0x1d1429586ad1362 0xf6473783d4829f))))))) (q (q (q (q (q (q (w 0x23144bc83528593 0xa861508802860b 0x1f1a188c4a10905 0xb6c00d431598c2) (w 0x38e470482ea85b7 0x99e1da83bb04ce 0xca630a8ba10c69 0xd4e45b80031101)) (q (w 0xb221b4cbc70281 0x1bcc23543958de6 0x9dc05884f08733 0x10d4382826b0eca) (w 0xbbc6c18c690866 0x18545d08d390652 0x1a424286ad0442 0x22a110cba300d6))) (q (q (w 0x14ec192426b8c56 0x8844fd89b104d6 0x1d6a110cba3090a 0xe4c32e8b630bbe) (w 0x2d402587410162 0x1c3439682230e16 0x117427784330476 0x131427688c506c6)) (q (w 0x1a435682210882 0x6a058cba300d6 0xbe400d41a7834e 0x88e17e801a8443) (w 0x6a11dc31b0035 0xd8400d426b85f6 0xbee1b3801a85f3 0x6a06fc0df0035)))) (q (q (q (w 0xbdc00d42fd85fe 0x38e17180e285ef 0x6a06ac0d50035 0x1a1400d40db81b6) (w 0xc6e345801a85ff 0x6a192c6910035 0x6ac00d43298d1e 0xb5e16b801a8357)) (q (w 0x6a179c2f30035 0xd9400d42d985b2 0x6b60d6801a86c3 0x6a0d9c1b30035) (w 0xb8c0dc41b7836e 0x6f617181bc8373 0x6a1b2c36d0035 0x254c00d436791da))) (q (q (w 0xe4e4f0801a86db 0x6a1d7c9a50035 0x1e1c00d402d805a 0x10164ff801a87c7) (w 0x6a205c9830035 0x29fc00d427d84fa 0x10be572801a8857 0x6a21aca5f0035)) (q (w 0x2b2400d4441958a 0x119e53c801a88ab 0x6a180c3010035 0x333400d446b9696) (w 0x11e6433801a88e7 0x6a240cbd90035 0x2f0400d448397da 0x122e5d7801a8913))))) (q (q (q (q (w 0x6a246cb710035 0x2ab400d448f9876 0x124e662801a8923 0x6a1dec3bd0035) (w 0x8cc00d44959a2e 0x125e3af801a8467 0x6a24cc70f0035 0x16ac00d449d9a36)) (q (w 0x12e6486801a894b 0x6a01fc03f0035 0x38400d44bd986e 0x12fe570801a81c3) (w 0x6a262cd5d0035 0x1dbc00d44c78d96 0x134e4a0801a89a3 0x6a26ecd210035))) (q (q (w 0x311400d44e19726 0x13b666b801a89d7 0x6a278c65f0035 0xcac00d44f793a6) (w 0x13ee6a9801a8657 0x6a1d9c3b30035 0x60c00d415182a2 0x140636f801a8307)) (q (w 0x6a22cc4590035 0x59c00d41f783ee 0x1446171899e82cf 0x6a28ac6bd0035) (w 0x115c00d429f853e 0x14663ba801a88af 0x6a0bec2e302f9 0x2dc00d42e38c0a)))) (q (q (q (w 0x17e02f801a816f 0x6a28ec5930035 0x3c00d45238f9a 0x3fe07f801a801f) (w 0x6a29dc79d0035 0xf0c00d43318662 0x4d609a801a8787 0x6a091c1230035)) (q (w 0xc1c00d41a18342 0x4be097801a860f 0x6a0d8c1b10035 0x4e400d439d873a) (w 0xa4e149801a8273 0x6a04fc09f0035 0x8b400d437b86f6 0x6e02b801a845b))) (q (q (w 0x15e443800910fd 0x3dc1c2838b0e19 0x16002870b0e26 0xff21c2c3870fd9) (w 0x15dc3d8438b93f6 0x5fc2a845458006 0x2e8c29986c70ba6 0x15dc3d9417f86b6)) (q (w 0x15dc44645498f62 0x5e40fd454f80ae 0x139c23a858282f3 0xbce200867b05e6) (w 0x154e6928d4f09e5 0x1dfa2aec22f10f9 0xd6c5f442418482 0x10862bb84208ac3)))))) (q (q (q (q (q (w 0xc34184861b0009 0x88a2b5c65b0986 0x10ac22c4571818a 0x1fcc26982d71252) (w 0x3b4186442b8d3a 0x2f3410840ed838a 0xd3c50e41c5842e 0xaac0bd83d088b3)) (q (w 0x15ee14e887889a7 0x1d842c4c8c70f65 0x224c09a82ad112e 0xbdc0c787df0af6) (w 0x134a156c84b01be 0x5ec1e380870106 0x20d411b82ad0f2a 0x6dc0d982d90f02))) (q (q (w 0xbdc13585150916 0x201406f868d0fbe 0x225a156c84b007e 0x212c15682d3197e) (w 0xb242e38a20855b 0x31465644d38de6 0x30450b884a8af7 0x305c449458b912a)) (q (w 0x22342c584150b1b 0x7122c9c8950012 0x35e40d041c59516 0x14ac1fb82651126) (w 0x2254445858b0182 0x224a2c9c5930b2f 0x225c5ca80c100b2 0x22322c9c8950b26)))) (q (q (q (w 0x1ecc1c780091276 0x1f7c2c586f10c12 0x22542c98697106a 0x7146ab81bc8b47) (w 0x17044908c3d0312 0x68428382c9057e 0x1bc430485a31126 0x1a5c2c580090fbe)) (q (w 0x16220dec8950b26 0x7142cb81a9072e 0xafc37a85c10fce 0x20d42c580090fbe) (w 0x225c44a85930d2e 0x305c44b41a9837a 0x22340d48893037a 0x1e520d4c8950012))) (q (q (w 0x12cc44941bd9a8a 0x14cc4ea85570342 0x14b40c780968343 0x30408f82171116) (w 0x141c15f85c11242 0x68444b85a31126 0x6a40b0817b0f2a 0x4d20d0c8950b16)) (q (w 0x2014004888d1b66 0x24820d4c8950342 0x1d0c42541c59506 0x201449d88930352) (w 0x2254004888d0342 0xcf464f82928aaf 0x2c8c449895b0dde 0x1e540bd884b1bba))))) (q (q (q (q (w 0x24446838f0aae 0x155e0b081a1112a 0x45c4458dbb09a1 0x223464880c10236) (w 0x126c0d088050012 0x22542ab88350d2e 0x1834621884a8aaf 0x162e44a8009111a)) (q (w 0x162c0bd8c2b0f29 0x225c0b085571126 0x212a2c5c9d50aaf 0x155c3ef837b149e) (w 0x155c2c688950b16 0x162e44a8009111a 0x155c2c588c71069 0x8ec1ba83b68aaf))) (q (q (w 0x1e5414c816108b2 0x1740d0880502ea 0x225434b81771096 0xede2ab87b30202) (w 0x20d402e816112b5 0x1ecc0bb884b076e 0x2cc06043b78aae 0x1ecc0ba8795112a)) (q (w 0x2ce0d088050aae 0x5dc425834d0249 0x5d43ca81a1100a 0x20d22c5c5570f66) (w 0xfa40c781c70726 0xeec19e88050402 0x201414c8009111a 0x1b405981c50b16)))) (q (q (q (w 0x5840d08805112a 0x5d43ca81771096 0x225c24d85570f66 0x36ec060406d876e) (w 0x244468c911116 0x225434b81a1100a 0x12b43068cfe8167 0x2444680b31126)) (q (w 0x2ce44a81a1100a 0x223405981eb1069 0x68440288950012 0x2cc22c88968167) (w 0x32b40c785708167 0xa4410c41eb812e 0x8660b88d051136 0x330441a82d703d5))) (q (q (w 0x141c43d82ff0a5a 0x225405981c51116 0x7ac19e846a83d7 0x71444583f70a5a) (w 0x224c44b850710f6 0xf1a059c8950166 0x28720e2c47905b6 0x26f405983a900ba)) (q (w 0x225406081710a5a 0x9e4163823680bb 0xb4c09183db07c6 0x8cc378812f026a) (w 0x212c03681a10fbe 0x224a059c89500ba 0x2cc44b853318ea 0x2254091879502de)))))))) (q (q (q (q (q (q (q (w 0x1622097c05d1096 0xef441a812f0b0a 0x1b43ef83d507b6 0x2254059889705fe) (w 0x33ea097c05d1096 0x1bd4449860d053a 0x22340918795025e 0x212c0d088050012)) (q (w 0x57a091c89500ba 0x11242e58307011e 0x28ec1b887b311ca 0x6dc0d982370d4e) (w 0x1354132888b05c6 0xbdc04f85330fbe 0x3ac16c867905fe 0x225437a88930246))) (q (q (w 0x2cc44b805d1096 0x27e0608894811f 0xb6404f808f054d 0x1b409180eb05ee) (w 0x23e44a805d1096 0xcf40598a1d112d 0xa2465d408f811e 0x13540be86f107b2)) (q (w 0x1b4004888d0c1a 0x23c166805d1096 0x23c6ce8895013e 0x2444681a1100a) (w 0x28ec3d940b3912a 0x12b459941238736 0x1b4c57a82ab025f 0x212c03686f107b2)))) (q (q (q (w 0x57e44a869700ba 0x57c44b89cf02f9 0x20d409180d109aa 0x23c04f852d0166) (w 0x6a2059c05d1096 0x2acc164883506ea 0x224c37a89d7112e 0x1f7c047809f0166)) (q (w 0x225402e884b00da 0x9bc139899880bb 0x26c6d1879480db 0x14540c781b70f02) (w 0x23e15680df05ee 0xa1c0ae86230a95 0xdd411b88930112 0x4b4144829b037e))) (q (q (w 0x8040fe8d05065a 0x1e0403184cd0932 0x1e540ba80290242 0x9540db88e5024a) (w 0xab406f87df031e 0x27e3d9808f067a 0x1e0404d81250f29 0x238c44b40b38f66)) (q (w 0x54407086d70a36 0x88c16d80b3080e 0xcf404f845501fe 0xab406f8329011e) (w 0x1b5c303408f8f66 0x54407084e104ba 0x88c17980ff080e 0x27e19481ad08aa))))) (q (q (q (q (w 0x225c1448d1f0815 0x33543ca84611a12 0xcf404f88e50f02 0x20140d68493094a) (w 0x37c3ef87b3011e 0x223c156816b055a 0x174350850910be 0x27e0ba8090811f)) (q (w 0x2ce1ad85331449 0x2732070c5211c99 0x191420540ff8966 0x1ffc09541238daa) (w 0x11c3814125862a 0x1c2421f8948825b 0x17c438d876b180e 0x140c40241518d82))) (q (q (w 0x200a092c2d1024a 0x200a0afc125142e 0x1fea0bec1251a82 0x247c73182d3008a) (w 0x1ffc3e2880b027a 0x1ff440781251006 0x54209ec17d0f4e 0x26c40c983210492)) (q (w 0x1ab44628a530a56 0x54409e881282a3 0xe043f4413d82be 0x1ffc405813c82bf) (w 0x18ac09288030ace 0x4f402c880e827b 0x48209ec1251006 0x1cba0bec06f020e)))) (q (q (q (w 0x74439083e50666 0x64e184830b0092 0x10da0d0c74f0845 0xb120d4c3f1094e) (w 0xfc447741d181a2 0x9e01381a50982 0x1264cc804911b5 0x4f20d2c6551a95)) (q (w 0x7ae35f81250a86 0x26d426f871b004d 0x3444e882c50486 0x146c2b387ff1016) (w 0x9e0928803027a 0xc8419181cd0325 0x12341af87fb043e 0x20143ff880b0752))) (q (q (w 0x64e09288030842 0x370c7158ba10771 0x202c0c987fd02e2 0x134c64d880e8327) (w 0x1ff40a28161039b 0x91c1a882490252 0x1f140c9821b047a 0x9c0f588130ace)) (q (w 0x196c1d58a3b0f4e 0x1c5c3ab84c30ca6 0x137c1f887550e76 0x1c6c4058a0b0982) (w 0x494401813d0a36 0x7343fe41458ffe 0x5840b8824b047e 0x86c09481470292)))))) (q (q (q (q (q (w 0x3412094c7a70f8a 0x1fec24687fd1b86 0x1c5c0a281290126 0x13041f887550eae) (w 0x202c50584df0986 0x108440288130ffe 0x1e9c38d802703d6 0x200c09e851b1476)) (q (w 0x2c043c44129824a 0x203c29282d902de 0x5dc269830704d6 0x28ec3d387c505a6) (w 0x1a1c013813d0a36 0x49440181eb1026 0x4a40628a170ffa 0x682013c1251006))) (q (q (w 0xb9c38f41298e5e 0x2dcc26f84430046 0x1c6c2f585ed012e 0x204c29589b111c6) (w 0x201c10e87ff1016 0x4f60928803004e 0x1c6421e80470c81 0x1b820a2cb510352)) (q (w 0x51e355865118de 0x25a0a4c2490ae5 0xc4421141939996 0x14342b6874f0ca2) (w 0x6862948ba70e5e 0x105c2f980d30ed9 0x128432884370ada 0x34e29481a10da2)))) (q (q (q (w 0x8c26181450c21 0x137c4c88569174e 0x5165b989a30e36 0x14a436883110251) (w 0x14342b684770ca2 0xa84408412996e6 0x15dc01888e28343 0x49440184210a72)) (q (w 0x1ff405d81a08063 0xc627481250062 0x32b412280d10289 0x4f409486bf012e) (w 0x1ffc405852d043a 0x9c40381251006 0x203a018c62b0062 0x78a05dc031095a))) (q (q (w 0x1c6c65684d9019e 0x10dc21e80470a5a 0x201c09288030176 0xc4407880b004e) (w 0x9c4038125043a 0xc60268066804f 0x16a023c1ab05ed 0x109c2b2406780f2)) (q (w 0x133c08584ff0aea 0x2ee2a184750a82 0x33e1c681731331 0x2352085c97b0841) (w 0x13ac01341258c1a 0x10dc00e812c8253 0x7e4061401d887a 0x25744c680cd026e))))) (q (q (q (q (w 0x1ab44718643019e 0x148a061c35b059a 0xdb42d982a500a6 0x30cc41940538b66) (w 0x4b62968832819f 0x4de4198c611069 0x4f63c985770f29 0x15020a2c6a100b9)) (q (w 0x9a20b9c445089e 0x131444541a195da 0x2bf41a441a9811e 0x2e7c19e889308ce) (w 0x23c44587df11c6 0x6a443d803f064a 0x1e520d4c53319d2 0x1eca0e6c17b1ae6))) (q (q (w 0x225c09a88931af6 0x46444641e38352 0x19e42e48c9516be 0x12e40138b11106a) (w 0xecc01481c505ee 0x1e5406f803f092a 0x78c07a8d7310f6 0x734169831b0d42)) (q (w 0x6a444b81351126 0x46602e808f1116 0x9aa09ac217004d 0x9aa0d4c31b05a6) (w 0x9a0e2c6630cf2 0x231c3d841cd835a 0x7ae187834883c7 0x86e14485030d7e)))) (q (q (q (w 0x5ec46384610f05 0x1e0a10dc21b02ee 0x86c08c421d918e 0x87e46387ae8437) (w 0x474119cbf305ed 0x86c100818f0a66 0x88a08ec02700c6 0x9aa100c0d505b6)) (q (w 0x238c41b833d0652 0x20cc06a82db098a 0x1afc28187d3019e 0x86e230878c819f) (w 0x7aa039c0cf00e6 0xecc03d817b056e 0x120c65882fb005a 0x1cc57f82d70212))) (q (q (w 0x147410d40738d7e 0x1cc083806f00a2 0x1ee13f87aa80e7 0x1ce08c811d00e5) (w 0xeaa067c2fb0361 0x1f5c43f80410942 0x9240b28304823b 0x195c26086c318b6)) (q (w 0x53426d85350ca6 0x15442aa80c51746 0x22120d8c6bf0df2 0x5bc25687930896) (w 0x1be408e81b103d7 0x1afc2aa855102c2 0x14cc06a80db018a 0x5840f541b181be))))))) (q (q (q (q (q (q (w 0x37c29985550aa2 0x5943dd809283d7 0x117c12484db1746 0x15442aa89ef0b9a) (w 0x1d9a0a6c0c5029a 0xeac02087d3016e 0x5345e984a1195a 0x3140d881eb0aa2)) (q (w 0x53629980d501b6 0x21404883c502b9 0x42455184828363 0x86e28181eb9066) (w 0x5840bd8c2f0ab5 0x48408181e2847f 0x86c281830f047e 0x6dc119421b8d7e))) (q (q (w 0x8cc0a787b48467 0x1be45d184c5043e 0x3f408386bf0a56 0x53e10d81210206) (w 0x5ec2ad84af0439 0x14ac0a7816102ee 0x5dc521414f8436 0x9fc26287b4843b)) (q (w 0x2bfc084848308ae 0x86c0a7821d00f6 0x4645d18073029a 0xb4c08d848a80e7) (w 0x14b4235407b8636 0x35043da414d87ee 0x3c169814d029f 0x253c3cb421b80e6)))) (q (q (q (w 0x5dc2698599029a 0x3c0ac82d30436 0x1664500414d80e6 0x11a453784248437) (w 0xf4c0bb807b0baa 0xf0c49c82931a7a 0x86c37981390bee 0xb4c18d86a1029a)) (q (w 0x1354039800f02b2 0x4e637983c280f7 0x4720a6ca3b0f79 0x1a640a68637151e) (w 0x1b6c08385dd0176 0xb6419a84cb0442 0x31406d80d50b2a 0x5cc687828915da))) (q (q (w 0x10d41ed83010a36 0xb4c18d8dfd0922 0x5640bd813909aa 0x1544256814c8177) (w 0x5640bd8139023b 0x536039800f00f6 0x6a20d8c17b0361 0x14ea10dc0d505b6)) (q (w 0x11a428941b7836e 0x40c04281b104a2 0x1bc26a851b029a 0xb4c0db84cb02fa) (w 0x5ec0ac81390436 0x1cc007807b0176 0x15d437041038232 0xb6419c83370442))))) (q (q (q (q (w 0x2bb40aa84f509f2 0x24404281b1078a 0x6dc26581070636 0x5ec09c821b05a6) (w 0x14b40a6408582b2 0x3c05d8103010a 0x2ee03d811900e6 0xe72081c4570905)) (q (w 0xe4c12c8b11167e 0x21c041414d85ae 0x1c0378091074e 0x2d0c11b400782f6) (w 0xb4067853b006a 0xf440a680070996 0x46405d84fb15da 0x4e410d82d30636))) (q (q (w 0x3c0ac807b02f6 0x35cc3c9407b80e6 0x115c0a64087910a 0x1e57683d1000e) (w 0x1ec42478d6f0109 0x221425684fb1af6 0x1a042c0990a06 0x140c043808502f6)) (q (w 0x1ec0ac82d30636 0x1e08c8073001e 0x2164428d7b0f61 0x132c0168503043a) (w 0xb4c08c8007092e 0x1ec039800f0436 0xa4c28d823e800f 0x56400386f30272)))) (q (q (q (w 0x1cc00782d30a06 0x145a003c07b0232 0xfc42c78b9d06ba 0x137c68e88990982) (w 0xd22039c4bd09b6 0x14cc5d18073047e 0x238c19e82f7018a 0x83c2db85bd037e)) (q (w 0xfc29982bf1286 0x12f40a74073800e 0x1ec0f181ea80f7 0x14cc471833d0ec2) (w 0x61c0d381ad00f7 0x46401f82bf00e6 0x25c3c94073800e 0x21f2043c55b095e))) (q (q (w 0xfc27b8087140a 0x56409c817b02c2 0x13b2043c18f001e 0xb6421c40998236) (w 0x83c110827b0cea 0xf4c04c851b010e 0xb4c0ac86f30272 0xafc039800f0636)) (q (w 0x69c03d4073800e 0x5401f82bf05ee 0x1ea043c0d508e6 0xafc239808705f6) (w 0x6203dc00f007e 0x5403d401988c2 0x1c408c801901aa 0x1c039807900ee)))))) (q (q (q (q (q (w 0x56409c4019801e 0x66039811f0032 0x11c26581070301 0x212023c21b05a6) (w 0x22c43b040738a5a 0xa940d684030442 0x170a03dc2d30636 0x69c1b6820f03be)) (q (w 0x21603880f90ec2 0x32ec31b831f0c7d 0x12b404282890806 0x14b4290888510fa) (w 0x36c265807300f6 0x146c07c8ba3008e 0xfc187821b05a6 0xfc039407b8d42))) (q (q (w 0x19da039c07b02ee 0x1ee039816102f6 0x982043c2bd0121 0x180c01bc441006e) (w 0x3e43b08085034e 0x1542042c2d30636 0x132c08e80870b32 0x86c03d804701b6)) (q (w 0x2042ad404780e6 0xbe459782bd00e6 0x1a8402386f70806 0x1ee15e859901f2) (w 0x1ec471833d0275 0x3c35086f700e6 0x4640038019008e 0x14145cf88a0800f)))) (q (q (q (w 0x22ea00cc119000e 0x1c08c80190a0a 0x2cbc0f481fa8033 0x140451d87bf02ee) (w 0x141437b8c5f00a6 0x1afc00c84a5035a 0x6608c800701f2 0x132c04281130f7d)) (q (w 0xa940db88ab0806 0x86c16980f90656 0x2282023c8bb007e 0x10ac42080470036) (w 0xd9c1698505110e 0x1c01f8019001e 0x141460940198232 0x1c08c8019007e))) (q (q (w 0x6e34a85188033 0x1d840d3857b05ed 0x35043df852d0fe6 0xfdc61a803f110e) (w 0x11e01f88870a5a 0x6b42de8c5f042d 0x29143cf4053894a 0x3c674813880e7)) (q (w 0x14c45080470fe6 0xafc00d88870a5a 0xfc00381190032 0x6e6a087be8033) (w 0x11e3f9813902ee 0x11c00380591175 0x1c08c8503110e 0xf5416c893c808f))))) (q (q (q (q (w 0xfbc0c2405387b6 0xe5c06281b309be 0x1b0c3df85dd060e 0xca43f983d51a82) (w 0x1ab428188870a56 0x1ee084810280b3 0x5840bd8c750f3d 0x14ac45d86f700b2)) (q (w 0x1662818887001e 0x2160bb88c70f7d 0x21040428a210035 0x140c44387f300f6) (w 0x6cc2fd803680f7 0xf146a087bf072e 0x140c44387f300f6 0xb0c03940378652))) (q (q (w 0x221c295811b07a2 0x6a03dc0370a06 0x9ac16c8afd0462 0x3c02c803700f6) (w 0x4642818887008e 0x228419487f30032 0x28740074019800e 0x6400dc33d05a6)) (q (w 0xde084842e8033 0x21d2023cd450f3d 0x3a02cc0fd020e 0x11ac19e82d311c6) (w 0x140c443852d07ee 0x141400381190032 0x7942d640078232 0x172c532815c8033)))) (q (q (q (w 0x1c27481790056 0x1bdc0fd808905f2 0xb4c0bb87f3086a 0xb4c23088be8057) (w 0x1e7c676802a80f7 0x22fc1cb853300f6 0xae3f982d305f6 0x22fc03dcaa307a1)) (q (w 0x12440bb86f30586 0xb8c02d40858fe6 0x167448e803f0052 0x21445d86f70aee) (w 0x13a40bb87f30922 0x22ea014c02b000e 0x5dc3f984d31ae6 0xf42014c0290f3e))) (q (q (w 0xa9c37b8afd17de 0x5dc3f983b305b2 0xa445f86ad05ee 0xa600384e90a12) (w 0x1ea015c4e90a11 0xac001800f02ee 0x21617b80071702 0x1c274803f0a11)) (q (w 0x1bdc0018508810f 0x1d841ea82d915fa 0xca40d9830704d6 0x1c2748177010a) (w 0x21604382f7030e 0xc9400184670945 0xe5c3b083d50a12 0x5dc04280cf036e))))))))) (q (q (q (q (q (q (q (q (w 0x61c043800709d2 0x9aa014c02905ee 0x131a042c6610cea 0x318443e8885061e) (w 0x24651f87b4810f 0x131c28d80a509cd 0x15146bd83e08133 0xd8c02b40a5800e)) (q (w 0x8da067c0070177 0xb8c30584110032 0x22ac5c484f30366 0x71425c836300b6) (w 0x1efc42080f1030e 0xb64067803f0a0e 0x122417b80a50352 0x6600780070842))) (q (q (w 0x29400c8aa91175 0x66003800f0842 0xfe3df88c71081 0x2441c88c70f6d) (w 0x37ac0038363007e 0xaec443403f8032 0xb5c07583b30f7e 0x24201fc019007e)) (q (w 0xc941d9867b0132 0xfc17b818f010e 0x1c00c8deb0d7e 0xa9c0bd812e80b7) (w 0x16c194826b05b2 0xfc35086f71bd6 0x6617b80190d7e 0x318444288810ab9)))) (q (q (q (w 0x221c13288a0807f 0x3c194803f1176 0x6a407583b304d6 0x221201fc0071746) (w 0x48202dc6a10176 0x141c02d802d0676 0x1c00c802902ee 0x26c2cc8d84805b)) (q (w 0x141c02d802d0996 0xa9c01486f1001e 0x5dc01f82d905b6 0x6617b80070032) (w 0xa616c8afd00f5 0xb607586f500a5 0xb428480290765 0x1c2748139001e))) (q (q (w 0xa600c82f7030e 0xb601481611385 0x3c3798c9f0db9 0x640428667005a) (w 0x1422016c02902c2 0x1c274802d0766 0x153c6cf860e805b 0x1a8400484e9036a)) (q (w 0xc3c2aa403f804e 0x10541bd8507007e 0xa40b0802d0a32 0xbdc0c384b9000e) (w 0x96c1b940198032 0x62014c5330d92 0x35143c940198036 0x4e40bb817b0f62))))) (q (q (q (q (w 0xd8c492812b001e 0x6406f80251746 0x282400c401b800e 0x9a00dc0070036) (w 0xb5c29b402d80e2 0x37c0158006807f 0x282443f402b8032 0x6c003801901be)) (q (w 0x275c003c02b0012 0x6e282805c8033 0x1a8400c802b8842 0x14e1b1805c8033) (w 0x1a8402dc0570a0a 0x9a038c0190a0e 0x1824519407b9b3e 0x1064490887d00f6))) (q (q (w 0x4544198071110a 0xa14378850700ae 0x89c350850500ba 0x94a038c0190012) (w 0x191c4ec837502c2 0x23ec30588c51386 0x1c435f85c1057e 0x21e00c88850dea)) (q (w 0x1ea048c0190181 0x1a8402b8567010e 0x6404881151066 0x5dc1cb83d880f7) (w 0xafc0f18009044e 0x19ac55f8027178a 0x1ec43e84150d02 0x1c444286f50122)))) (q (q (q (w 0x45441986a100ae 0x6402d40718032 0x6628380710d42 0x9a038c5fb0c95) (w 0x64c42e407b8426 0x1f841fb80ab09ae 0x2ac0134087804e 0x2662ff8cd08123)) (q (w 0x2cfa04dc45f0be9 0x31843c040a584ae 0x20d4001860e819f 0x3f62de88f681d7) (w 0x21745b9814901a5 0x65c04883f7012e 0x9c3b183dd0172 0x842db86ba8123))) (q (q (w 0x72c20740d3844e 0x9c1ad885c8207 0xfbc3b384cb01a6 0x21d4001877d03ee) (w 0x8420781030032 0x1f94113410387ce 0x41e29588cb0bba 0x40c089c799044d)) (q (w 0xd6c4fb411987ce 0x1da408c81070652 0x40c5f283ef0996 0x2bc00e410787ce) (w 0xc44172844304ee 0x26c44b1852f0a3e 0xf3435686d10bba 0x159c012822703ee)))))) (q (q (q (q (q (w 0xf743b180b90996 0x40c0838be507de 0x1174488402587ce 0x26c454d852f0a3e) (w 0x1ab421d86d10bba 0x9411381f7079a 0xfbc1ee87630996 0x40c1f3810717ca)) (q (w 0x9608183e70226 0x6443a85030951 0x2be010877d0fb6 0x1d9c00380d3010d) (w 0x132c379802506de 0x21e3be8021015e 0x1e04001850710d5 0x111c229844d0a06))) (q (q (w 0x1c2057c77d010e 0x1ddc379874b1b1e 0x21c1ee876302d6 0x941f68583049a) (w 0x1df426585f70d0e 0x2fbc17a4071844a 0x1bcc04c81770d56 0x8a4043877d0996)) (q (w 0x26411587768133 0x89431480710f5e 0x160c49985110372 0x132c07e86870bee) (w 0x2bc3b4802507da 0x1c6043844d0efa 0x2bc3b484210121 0x1da2038c0710ece)))) (q (q (q (w 0x372a048c0af0456 0x2443bb86f30c12 0x1df405787690996 0xd4a038c071010e) (w 0x116c2a740878842 0x26634385d48123 0x60a069c1770571 0x173c47940fd8012)) (q (w 0x20e14080828207 0x48a083c6ad19a5 0x65470941138dae 0x165d180048233) (w 0x198420283270109 0xac401340858cea 0x47615980268237 0x9a08fc2b5004d))) (q (q (w 0xaf40134123834e 0x4e615f8026825f 0x9a09dc5bd004d 0x16dc01341498b66) (w 0x53e1608026829b 0x9a0aac2a9004d 0x1dc013407980f2 0x1d603a802680ef)) (q (w 0x9a0acc1ab004d 0x75c013415d83aa 0x5f60ec802682f3 0x9a0c0c1dd004d) (w 0x76c0134183835e 0x61e1088026830b 0x9a0c9c20f004d 0x7c40f64027842a))))) (q (q (q (q (w 0x6a60f881ba834f 0x1dda0d5c62b03a5 0x1da40388007142e 0x1d8c0a84071815e) (w 0x1c42b380b907ba 0x1c2057c5030ed2 0x4e401340b993aa 0x6be16b83b2835b)) (q (w 0x1ddc0d789090fa5 0x2fcc03880b9000e 0xfac03881670a36 0x9405c80070042) (w 0x1da41fb80f28043 0x1c3bb80710042 0x1d9c05780ce804b 0x960108769004a))) (q (q (w 0x32b2002c0430009 0x14ac04b89f705ce 0x1c4057876707ee 0x940108769019e) (w 0x14146b087808043 0x243eb85070ed2 0x3692010c02110ea 0x1d405440258d3a)) (q (w 0xbf2021c07f023a 0x244524071864a 0x6442740759166 0x9e4189407f8012) (w 0x56c48f40af82ba 0x4c00680208173 0x31c061400d802e 0x1ef41ad822f12ba)))) (q (q (q (w 0x4e02a87c10f72 0xff4471852713f5 0x40588e22802f 0xdd433c8a9e8187) (w 0x38d407283130632 0x1532067c69b0302 0xfec05881ff0836 0x17f41bc829b0bca)) (q (w 0xd3c4628c63020e 0x1f043dc87ad0d5a 0x1ac0ff40b18a8a 0xcfc1a5854d0e16) (w 0xa6c21680e901de 0x3a61c18d5b02be 0x1cb439180c30169 0x2164356845d05c2))) (q (q (w 0x1d145e980e90c7a 0x388a058c4e90162 0x1c8c05a800100d6 0x338c30a8db88003) (w 0xbbc2148e4b01ca 0x3e43a28bd30002 0x1f0205ac3030c56 0x2c405a854513aa)) (q (w 0x12145d18303019e 0x151400987aa8163 0x38b2009cba30c56 0x210c72581530a4e) (w 0x11741c584e901d6 0x1d140758843118a 0x1214058801311ba 0x5a009cba309d2))))))) (q (q (q (q (q (q (w 0xe442428ba306b6 0x116c45688c50712 0xd8c00987b709d2 0x61408883128027) (w 0x2c60c08024802f 0x4d205ac1590661 0x60c50d40c3829e 0xbda074c1490ac6)) (q (w 0x1342077c0db02b2 0x7bc03d40f3864a 0x11ec01340f9826a 0x4d208ec3130632) (w 0x3ec010411f823e 0x73424e4105820a 0x47608e807a82a7 0x26b40fe80650545))) (q (q (w 0xd140a080c706fa 0x65c6a481c106ae 0x1961668b651cb6 0x14411b81230269) (w 0x26448f405182f2 0x17642d785f719be 0x5340be8a9682bf 0x4ec0e6857e8307)) (q (w 0x1460288186832f 0x820d8c1bf1425 0xb7c0dac02d00ee 0x6e60918392836f) (w 0x3ee07d80d504f9 0x4460c281110a39 0x6e618d83650371 0x22da0ddc375051d)))) (q (q (q (w 0x48c08f41c188a2 0x2c0088020823f 0xb5c058400b802a 0x11c467e82f68023) (w 0xca42be85811262 0x562b18149039a 0x24c411b82d90445 0x8b40e683290306)) (q (w 0x2c60a6800b0ac6 0x9a091c2d90441 0x9e0a6815502fa 0x8ea0c1c007105d) (w 0x2b418641c58212 0xd1c5cd40ad85aa 0x74e4cb8e2a8397 0x820eac53d0019))) (q (q (w 0x5943d640dd81ba 0x281444241d782e2 0xe6c00b41d998e6 0x76e0848120802f) (w 0x21946e18ba50771 0x5dc26941dd8eae 0xe5427e83da83bf 0x29e0bd86f3014e)) (q (w 0x4b20efc00b03bd 0x33040ba80c503b6 0x7741a687b11c72 0x2df442d88811646) (w 0x21220eec0790aaa 0x1e40a781dd014e 0x127c25784a10f26 0x275444484bb0ab2))))) (q (q (q (q (w 0x29e0ec8a050016 0x7661c6806d0dd9 0xf440eec15d1571 0x77c41f41e39b6e) (w 0x154442187ab095a 0x4b441789d702ca 0x233c16f848683cb 0x31401984db01c6)) (q (w 0x42403c81db0152 0x75c09780338d3a 0x154424f81610102 0x21540a780328103) (w 0x2ae462540338f1e 0x46c021834907a2 0xb740ae8021046e 0x17a400b8db705be))) (q (q (w 0x12bc24f80330736 0x14b42a884ad0102 0x29c0b881e502c2 0xfc404940178016) (w 0x2e8c5e980448067 0xe6c0f14017802e 0xefc41940438016 0x77c44284ad0086)) (q (w 0x1e4c09789d51112 0x5c40b787b11092 0x29c0b0801702ca 0x19d43338c7c802f) (w 0x7240fe404387a2 0xcf43d2406980d2 0x11b2040c3ef031e 0x233c1a286e704e6)))) (q (q (q (w 0x26d451d82c50ca6 0x8ac5e980d1114e 0x323a053c0170a5a 0x2f1c1bf80950092) (w 0xcc26f409597a6 0x1c6c06888a7136a 0x20426f40339476 0x214406885471226)) (q (w 0xcc04585d10df2 0x13a429680cb012a 0x5c053883d1746 0x1f633a807c8067) (w 0x221c040c4e91505 0x302053c52d012b 0x29e053852d09d2 0xe7c11b82dd062d))) (q (q (w 0x14ac42c40a98016 0x32e29688488183 0x9d2060c0c11091 0x38e1c6826d04e2) (w 0x2c18981dd07a5 0x53e15181fe8237 0x8da0e4c9d7110d 0x2c1cb41db8016)) (q (w 0x78e0058ab883bb 0xe7a0f2c00b0815 0x2c3a541e98016 0x7b60058e6283d7) (w 0x338a0f7c00b1ce9 0x2c2ec41f18016 0x7ee005824e83ef 0xe520cdc00b0335)))))) (q (q (q (q (q (w 0x2c26941ff8016 0x44e0058112841f 0x682042c00b0109 0x2c02841a18016) (w 0x2e005815e80a3 0x22820afc0a70d99 0x57c45d40ab8156 0x22fc04081c882bf)) (q (w 0x78c01c80828103 0x7fc1ed81210326 0x4e40bd80790312 0x78c01a8b428073) (w 0x7fc1ed80590326 0x5ec03c80390312 0x29c0ad80730272 0x22fa02cc85702be))) (q (q (w 0xf4a02cc05913aa 0x11a432586290506 0x17dc05c8d3d02e6 0x1ce0ad850b03ee) (w 0x1cc041c35b117d 0x36ec45081d1067a 0x29c04a84d500b2 0x1ce455885702be)) (q (w 0x1354068800b0155 0x215c0af815b012a 0x16603980590102 0x1ce16584871299) (w 0xb3406380cd0415 0x3441a682c48103 0x29c02c8503110e 0x25608a883280b3)))) (q (q (q (w 0x46a02cc50500b1 0x22ea053c13902b6 0x5242a940ab98e6 0x16444a83631156) (w 0x2c240cf8d708173 0x264c30a82070cae 0x349472584ef0796 0x106c05c88a111fe)) (q (w 0xd8c45988730826 0x13cc45d8059112a 0x176a05cc059112a 0x22ac05c88410302) (w 0x22ec02c889506c6 0x2e642b80ab1b8e 0xc2c1e583851319 0x16444a82cd0836))) (q (q (w 0x225427988731166 0x2db205cc0b900b2 0x8a41b583d102de 0xe6c1b188ab03e2) (w 0x225405c88410202 0x22ec02c88bf10ae 0x2ac6e380ab02c2 0x210408b80a68157)) (q (w 0x25541ba838f03fe 0x225442b81df0f7e 0x138c0f540a780b2 0x24cc2d786470c42) (w 0x228205cc1f70bee 0x234445580b91cb6 0x2e602c88950b3a 0x7b40f780470f7d))))) (q (q (q (q (w 0x29c05c8841022b 0x108449180ab02b6 0x215c02c8895117e 0x35cc3cf40a793aa) (w 0x48205cc12f0157 0x2ac03c809f0b42 0x1efc0bb859d0172 0x22fc44a88bb01e2)) (q (w 0x210204fc05901ca 0xd8c455809f019e 0x27e02c88951176 0x77c3df8039008d) (w 0x215c45f809f02b6 0x11e50e80a701ca 0x12c0ca80cd05e1 0x121429885210eb2))) (q (q (w 0x225405388b310e6 0x22ec366804700b2 0xe6c0218316808f 0x7c41b5869b02ee) (w 0x1efc6bd88ba8087 0x22541b188ab0086 0x373c07288bb00b2 0x22fc02388411176)) (q (w 0x11e4ea80a710ae 0x1efc0bb820f1835 0x1b1c02c889501e2 0x5dc10788bf0d5a) (w 0x16444a80f10f7e 0x215c08a88be8097 0x12c4208533013f 0x1b1c053804710ae)))) (q (q (q (w 0x12c420809f0d5a 0x11e42b80a7008e 0x22ec36688bb1c7a 0x7ac0ee8e148097) (w 0x83c04140a78732 0x1543df81770096 0x16444a804710ae 0x10e080804280ab)) (q (w 0x2104025835b013d 0x330c023c04700aa 0x15603080468097 0x60418c81b70239) (w 0x372030c69b029a 0x40412f408381ae 0x1844558b9106ea 0x11c59187bf0202))) (q (q (w 0x210402a8059112a 0x21cc5bf404b8096 0x11e023804b1166 0x4641748e5505d9) (w 0x15600c88488097 0x132200cc01910a9 0x104010409f8e92 0x3625b800c8083)) (q (w 0x152055c507008d 0x25205cc0470a0e 0x11c05c80ab1986 0x21fc4b98094808f) (w 0x28dc02340ab8012 0x38a023c05900ba 0x18ca02cc2cd00da 0x43c2cd406d847a)))))))) (q (q (q (q (q (q (w 0x35e01988848173 0x76211801d0ea5 0x283a06ec45b1159 0xcc43f40e38302) (w 0x456019888881e3 0x4661ac85ed12c5 0x210a08dc0331065 0xf2442c40eb81d6)) (q (w 0x4e62bc814e823b 0x12ec5be873d0ead 0x2fa0adc171029f 0x370c1da40bf8d5a) (w 0x57e0b8834d02b6 0x14bc21b84630d91 0x14fc0ea4173894e 0xde423280be8313))) (q (q (w 0x23144b188e3020e 0x234517818c817f 0x1d3420c804718c2 0xd6c0b9408d8e62) (w 0x23620c8ba3011a 0x350a043c087111d 0x2046724107834a 0x1241668ba31646)) (q (w 0x6ec449404986fe 0x184189815b02e2 0x6040b587b30202 0x140c5e98ba3106a) (w 0x38c4ea80ea8103 0x11c04084e90292 0x4643ee80be81c7 0x33c41b80eb069e)))) (q (q (q (w 0x7042748ba301c6 0xea404080030b0e 0x4d2040ccc3008e 0x6c205fc079025e) (w 0x4bc090819301ca 0x5fc42c40e380f2 0x50208cc0470006 0x2fc6df818f071a)) (q (w 0x2f4c1668e411746 0x1b340ce80e0817f 0x228c45e8141090a 0x2fc0a4814d03b2) (w 0x39045d181310f42 0x5fc4c98bd3059a 0x11c00180810232 0x27540678842817f))) (q (q (w 0x2fe0238003017e 0x20408cc5031095 0x9bc0814141817e 0x26644a485310e7a) (w 0xe3c5c48a3b02ca 0x2e8c44b81df0f66 0x27540a085030c56 0x3fa081c587017e)) (q (w 0x13343ca83ef130e 0x18c0da80791692 0x35c4018879480c7 0x26340c7819d01c6) (w 0x3a41c3888b1c7e 0x3944728a1311b6 0x1a2444780630242 0x12b402c89d5112e))))) (q (q (q (q (w 0x161c6bd87b302ee 0xbaa018c141017e 0x224c01880c51c7e 0x140c08182cd017e) (w 0x6b403b83a28063 0x2fc08c814d00c2 0x224a02cc1810102 0x1ecc02c80619af6)) (q (w 0x46441a81810bb6 0x140c04080bf0062 0x242408588488063 0x11c01880d880b3) (w 0x1cba018c031002e 0xfd40ab8721146a 0x20ec47d84190c2e 0xc45d1817f1072))) (q (q (w 0x37473980ea8103 0x80c02380310102 0x11c01889d501ba 0x2fe5d1816a8103) (w 0x12604080491095 0x7c06cc16f029d 0x12b456a8c670e1a 0xb341ef8ba30c1a)) (q (w 0x1e54072803881c7 0x77c3d98d450962 0xea407188930de6 0xc4446888f0092) (w 0xe604089d5112e 0x3143ca80791aa9 0x57c5908e39052a 0x2fc3d9810102e2)))) (q (q (q (w 0xe4075888f1746 0x126023808113aa 0x224c04180630241 0x176c0f68177030a) (w 0x3ac44b86890202 0x2754024884b0072 0x182031c0470102 0x1ecc6a2879503de)) (q (w 0x225c024884b00c6 0x275401c80eb0102 0x20420f8061808e 0x18d4259813c80c7) (w 0x18341e88289025e 0x5dc0ae889303c6 0x22342ed81ed0736 0xe407583c10142))) (q (q (w 0x204024803100c6 0x4f203cc04700c2 0x28444981ef1a8a 0x73c3938b60817f) (w 0x12ac00f86b3009a 0x32f4534832f0862 0x1ecc3a280bf0c1a 0x22344478ba300f2)) (q (w 0x20402483c10062 0x18c01c80eb00c2 0x140c00b401f808e 0x2e8c5bf4017803e) (w 0xcc424801f802e 0x5c145814a8063 0x140c5e980308073 0x1ae40f083a48063)))))) (q (q (q (q (q (w 0x1f43708319062e 0x1ad41a281268093 0xc2c1b480e70fda 0x2e8c166838f01da) (w 0x2e8c022404d802e 0xcc5ae8db2808b 0x186281801701e2 0x27a031c5030229)) (q (w 0x1fb43968005083a 0x263406380cd0322 0x7dc1eb833d12ba 0x220443e8375070e) (w 0xcc2048db311fa 0x2f1c2748ba301e2 0xc43798177002e 0x2754030850300c6))) (q (q (w 0x71c21880d680c3 0x3c203cc503002e 0x18603080790a06 0x18403cc5030235) (w 0x2c032887c80c3 0x5c5d180d70de6 0xc41d4888100c2 0x222420685030066)) (q (w 0x1e44ea85030066 0x7bc6bd80d68017 0x4543d88d450f26 0x2c01885030066) (w 0x1866e780428067 0x7b406b80b901e2 0xc4019850300c6 0x1f02005c9d50016)))) (q (q (q (w 0x2c02387b30006 0x2c08e80468063 0x2c07584d51986 0x21c0264033808e) (w 0x12a026c0470016 0x2e8c5c789930796 0xb34023800b010e 0x2eca025c017178e)) (q (w 0x1aac3b9871b1b66 0x2af4394851b06ea 0xd5c1a280a707ae 0x5c5e38177067a) (w 0x4e2031c1f70de6 0x141c3870d01b2 0x1de406e84091b66 0x31c066818f0322))) (q (q (w 0xc74031895d131a 0x21c5d1889300ca 0x1a245e3804d0062 0x5c1d4804b112e) (w 0x3ac206800b008e 0x275401980470016 0x2e8c1ad8028800b 0x2e8c38283ac8053)) (q (w 0x223c02281368067 0x2c023800510f6 0x1144ea804a808b 0x11c0058005026e) (w 0x7bc0de8030800b 0x223c00f404583da 0x114425401f8016 0x21ec44b8005003e))))) (q (q (q (w 0x37200fc00b1126 0x1b342cd851b0086 0x225c6bd80310202 0x11c00b8d011096) (w 0x21ec00f80050016 0x2a3c06e401f8016 0x50c2c181f10bba 0xf446fc88930512)) (q (w 0xe6c08081ed02ee 0xcf41f78549031e 0x137c51d89d10d0e 0x14b4050831d058a) (w 0x14115820901a2 0x2c00f84d5112e 0x7e4ea8047002e 0x5c35081ab0f41))) (q (q (w 0x1a34023801f0006 0x1e846cd88a28087 0x22e2022c01715f6 0xb3c3818b3707fe) (w 0x24443a480cd018e 0xa2c221875904ce 0x2c8425d82911c36 0xf3c1a681710382)) (w 0x5c6308ba30752 0x12e023801f0006 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,119989651124385840290406431),(1,139102516093015),(2,1490997),(3,1581108),(4,2040039),(5,1761333),(6,1085487370991157393),(7,16912449588),(8,1040449723703918632),(9,711635269162033205),(10,76171182113334440822734888),(11,434216),(12,136905304703040),(13,16711090262),(14,252565762871169660558965383186),(15,704565),(16,9798992004),(18,118209782366374),(19,1085494515534463016),(20,68727060471854),(21,136897520140373),(22,9195020328),(24,959353590370443294),(25,309517049233599238454837821444),(27,1108003718115483700),(28,35738154868783),(31,127005875036212),(32,9798975495),(33,8449568131652764180533),(34,9298240002414173192245),(35,983093),(36,344406634034352428675581653027189691695239),(37,14294720565),(39,104465886683271),(40,70124560519167615516966952),(41,117655798161511),(42,136903425425472),(43,116556286443604),(44,954868682508132407),(45,1121512863501787220),(46,14362280022),(47,4888650045273899197649841059971124),(48,9335092938926110007409),(51,9335079439119793856599),(52,56627600588807),(54,62129789444141),(56,7859159749997756579892),(57,135252212367411),(58,8053940326),(59,9195003944),(61,1044926384022028328),(62,1139540462862303411),(63,16710942784),(65,14295408774),(66,138000387440692),(67,117656066662507),(69,1966187),(70,2535563674878316899348185159680044),(71,125908443381812),(72,1139537163924963430),(73,17614015441850944126937938658496708638),(74,136903425425462),(75,55531511914532),(76,9335137995816192155860),(77,37480722248666069948809260),(78,4161200166),(80,1139528367697559616),(82,4361171204643180596307672125546631),(84,9076622338665963839638),(85,1121512861085474857),(86,30239120072723),(87,824256050333138984),(88,74357830277400644479778856),(89,8389042196),(90,959367334869762088),(91,127008962437172),(93,954829099284226132),(94,954868682508107837),(96,1135023667215573056),(97,8892375568811239211048),(101,116561118208064),(103,127005874642984),(105,8892371081157416509599),(106,10000425012),(109,10000310324),(110,1035945570361876582),(111,14295408692),(112,32039965665502441817620524),(117,963870384137904182),(119,103363018915880),(121,9076757451601110794292),(122,14362288213),(124,70126183859667699789512744),(125,9076897068139576188980),(126,8523355094749503021108),(130,12282159236),(131,68725651185709),(133,5839167543),(134,14905446628856108081184),(136,968374534258720808),(137,626470506219318860588716105780),(140,117110873964608),(143,8892375573758436868136),(145,1098981675722113076),(146,62129319690278),(148,1031427681042202664),(149,8389320770),(150,116560447119414),(152,17),(154,1044931881580167208),(157,132506789388328),(159,56630687834167),(162,16711860310),(163,76473561092628545931092036),(164,128108608659496),(166,132506789404712),(167,222658218704928),(168,4612190479866481254466),(169,1031424929914322984),(170,132503030849576),(172,90718635196456),(173,222658218704961),(174,100617059360808),(177,1134987380178100348),(179,990909030104334388),(180,67627347927078),(181,58278545989663),(182,74357129228998971589320742),(188,96218475716648),(190,127005338427432),(192,127005875298344),(193,100059853537332),(194,100616522227752),(195,1044931881714614312),(196,139103053717710),(197,843855),(201,792724804889280552),(203,8892393618947298459688),(205,132503634845841),(208,9445602264933461123217),(209,10773132750418941878276),(211,1035927981061619753),(212,1026915284114505769),(215,117110606323764),(217,125905692565556),(220,1139511322648936488),(224,138551350878261),(226,1108003718585311284),(229,68725651234869),(230,125905154768936),(233,122105418954727672911421489),(235,12886196257),(237,12483674284),(242,139100905914420),(244,105015642783903),(246,1139543209829392543),(248,1040437629076996246),(249,614075992150516293606721912913),(252,32989308706842),(253,12819341489),(256,134151425646644),(257,12281765975),(258,12684107831),(262,35738288988177),(268,262470492037476332793661718569),(273,1098976176620339252),(278,1085494519158644788),(282,68725181480980),(288,55531914272813),(300,1098981675117879348),(301,7584055375),(303,855784544581509207),(312,62127776063527),(318,74357940782199408342237236),(328,35737148137504),(331,508965037244170305),(335,8117553797861739757620),(363,12282388532),(364,12550823988),(379,103365100077108),(382,9002857882567748780084),(391,16913170525),(393,104465886920854),(397,16980549684),(402,16443416628),(404,16443547700),(408,117110270623796),(417,562985691710447648),(432,139100906020916),(433,7584145495),(443,14905446628855638204448),(457,1098981675453677620),(464,100612898086999),(465,100615448461398),(469,3911124121526621863942),(471,74357940741653817556369460),(472,3800484178484686872608),(473,117110606282804),(486,8892393620049025999012),(496,1139542655241158743),(497,1153060604707446836),(508,4612140932571314167849),(510,8389492789),(514,1098976177224319028),(528,8322211925),(535,1107986125392363572),(544,124807187562548),(554,124805576818740),(560,1024017),(565,6936430685860395515956),(571,59380406648917),(574,512560070679870683213390626860),(575,954863736451006548),(576,134698496589876),(582,968380035038961716),(587,81922609545268),(590,1031424930988851252),(605,630816),(607,125906363392052),(610,68726255427636),(622,1040432130981806132),(626,1810497),(632,9113736533434378256436),(647,7382507579),(649,122610379292876),(650,117110606028852),(688,68725651185700),(693,144296839372812731837691380616004783882244),(699,16979255381),(719,1024065),(747,16845824150),(782,963886881375723584),(796,37782842869970252465537056),(847,1769950938648330244),(852,76473782561672966346342588),(870,925788),(881,463909248217456662),(895,37480832969660160073408558),(900,1751958533056086060),(909,753743),(973,1117010369560707136),(1010,9003096605238333579428),(1018,1040432131183337631),(1043,217710416379936),(1059,864791743903596608),(1077,1117012568181407864),(1080,1116993323036344440),(1101,35737282355232),(1127,679998),(1129,1071984270166614182),(1135,81919790997589),(1137,8389361724),(1141,8744711522236567945300),(1155,8187813943),(1166,1116974629257904180),(1168,1139547611097506004),(1177,9003096605238333579460),(1199,8389607477),(1209,56629211357225),(1224,55531511914578),(1229,4362584112),(1233,486444291267928132),(1245,1026926273861558336),(1258,1024053),(1282,696352),(1287,1044962119425245271),(1291,696385),(1301,75566940623001156706558099),(1309,753695),(1324,68725315903508),(1328,9335137996365948010660),(1331,72845455265533977341075592),(1351,62129655570480),(1356,7382507575),(1376,1080990368634101844),(1377,925761),(1395,1040435979809603759),(1401,8389304385),(1410,1135007166018068534),(1411,1135033556780195901),(1423,35738154696735),(1448,55531042119757),(1459,508942496047636512),(1470,745504),(1483,68727060865084),(1489,67),(1513,107),(1515,532539),(1518,103908211408928),(1530,1139547611097202752),(1547,8389533799),(1553,1035944475413372992),(1555,56631627382820),(1557,262161),(1584,8120885333),(1602,100613703393367),(1606,5369241631),(1615,1810464),(1622,55531511914516),(1632,4362567735),(1645,549501283858915383),(1665,1117020816129425449),(1666,4362584124),(1706,716154814057291912),(1712,6912925781),(1726,105007723020320),(1749,56630687834143),(1759,1044962112981942327),(1778,74355948493304299130757207),(1798,26391030841351),(1805,5839118368),(1813,1819512527936528430),(1835,477429393686798377),(1838,851235858467405865)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2650072 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x106404681c30b21 0x70442a83cd109e 0xff42ee81cb020e 0x15840c7895f0ca2) (w 0xd6c29983f9109a 0x7c0018859002e 0xca026c04b008e 0x1794138828d1c1a)) (q (w 0x134256802904b6 0x2cc1fe80cd018e 0x21640e0835b0a66 0x11c00f8003002e) (w 0x441340298096 0x141818ba302ca 0x58a000c01f002e 0x4042eb81211456))) (q (q (w 0x79c04180010062 0x1a6c2d78563141e 0x21c002820301ba 0x4c43d0817b117a) (w 0x11c00f80030016 0x3972019c68d0052 0xc408080d300e6 0x37400088a30d36)) (q (w 0x5c45e82030066 0x14014801f0006 0xc6023800b010e 0x7c00180430089) (w 0xce018862b008e 0x3740d0822903e1 0xd8c37b839b0202 0x7c02386a10026)))) (q (q (q (w 0xcc31580050016 0x11c00f80030062 0x1552014c9d50052 0xe41488e1b01c2) (w 0x22045d1834d02e2 0x3184014801717ae 0x1ec200bc047003e 0x22140f682030002)) (q (w 0x2224002861d1102 0x318401480170016 0x4a000c01f008e 0x41d0809100c2) (w 0x222400280170c3a 0x11c00f8c610052 0x2982000c9d50016 0x40e6813b08aa))) (q (q (w 0x2e7158218800b 0x23a009c10901e5 0x4281800f0006 0x5240be88d2802f) (w 0xdfc37688ab0c16 0x210400081e506c6 0x88c17b85071176 0xca40e68005093a)) (q (w 0x11f2002c00101be 0x14c429083510682 0x15541da886b03b6 0x81437086b70d72) (w 0x24cc200817109ca 0x17dc5d188ab045a 0xca44b9807506fe 0x97a00fc001000a))))) (q (q (q (q (w 0x12fc4388d0506ea 0xcf400080b71156 0x141c00f8841035e 0x3f44cd401f8002) (w 0x22ec14d83631156 0x141c000801f000a 0xd8c00c400580ba 0x1442b8bf500fe)) (q (w 0x3c281801700ba 0x23a002c001000e 0x6628180178002 0x434e80df0025) (w 0x645d1812a8027 0x7ec0274005800a 0x660c2818700f6 0x8200fc15500a1))) (q (q (w 0xec0aa805101aa 0x110422a81e506c2 0x7342fb8a61032e 0x3e2014c0010276) (w 0x3a018c02100ee 0xa600080290b3e 0x5e40f2812303b5 0xb409a807b07c6)) (q (w 0x5f40f240338002 0xc403b80ef00f6 0x410080330042 0x20cc5608a988067) (w 0x56c0e983b88073 0xdfc45481711982 0x1450b80388077 0xca400780330292)))) (q (q (q (w 0xea401486fd039a 0x336c01d40338002 0x1ab44718b05160e 0x14cc04586bf1746) (w 0x1401986bf002a 0xdda00ac0010052 0xa65e9817102b6 0x12ec5be889b0015)) (q (w 0x62c005c17102b6 0xa65d180288067 0x20ec096871b0015 0x545d180050052) (w 0xb4061878e8017 0x1c100803108c2 0x73427880b10652 0x3c00080050276))) (q (q (w 0x7c01840158002 0x110410081e506c2 0x13c4058801514c2 0x4ec0e680050652) (w 0x1c06540158002 0x54200fc001000a 0x3c2b3884910a2 0x40038001000a)) (q (w 0x5a437283088053 0x1041d540318caa 0x406280db01aa 0xfbc0b684d88073) (w 0x1f42c1846f0a26 0xca417e866f0cf2 0x69a01dc001000a 0x224533828700de)))))) (q (q (q (q (q (w 0x182c24f878f0336 0x1544098837502c2 0x1eb404e8a050dce 0x213c0e380311476) (w 0x7941b08001000e 0x1f9442781c70076 0x1c6c01c85f70652 0x1c4248851003e)) (q (w 0x1542018c001000a 0x1c4407b86e30866 0xeac03580ad0d3e 0x1c6c0e3806903fa) (w 0x79404286a88077 0x213c02f80990c42 0xe4018818f0076 0x214400f871b1476))) (q (q (w 0x17dc19480071092 0x18ac00a81830052 0x560008ba3000a 0xa600080071095) (w 0x7626f80c90039 0x1c42a801f0d99 0x40058029002a 0x7e0038856802b)) (q (w 0x1427480070c39 0x7c00580150002 0x2212005c0010016 0x400780051242) (w 0x5600586a10056 0x7e002859f00a9 0x141404780150216 0x20e2014c0010016)))) (q (q (q (w 0x23c00f80291ac2 0x2c00a80090a0a 0x1402d40158002 0x7e00580150d42) (w 0x7c350810b0035 0x1414005401b8016 0x2400d883900a6 0x2e00a800b0d42)) (q (w 0x88a00ac4210289 0x40d1401b8002 0xa6000831a803f 0xca2015c0010649) (w 0x416b40318002 0xee00082d88073 0x2472020c0010365 0x41c940438002))) (q (q (w 0x11e00083ae808b 0x792025c0010809 0x4235404d8002 0x1460008480809f) (w 0x10ba029c00104b1 0x425f40558002 0x17600084c480b7 0xeca02fc00109b9)) (q (w 0x40b340618002 0x196000851480c7 0x9f2034c001053d 0x406f406b8002) (w 0x1ce00080b680df 0x3a03ac0010661 0x424b400f8002 0x1e6000848c80ef))))) (q (q (q (q (w 0x73203dc0010225 0x4003407d8002 0xfe000803e800f 0xda040c00102b1) (w 0x410040378002 0x21600081288107 0x6ba043c00102a5 0x407d40898002)) (q (w 0x23600081b88117 0x1c2047c001023d 0x408840718002 0x26600080b48123) (w 0x712008c0010021 0x296400b40018002 0x140038848813b 0x29e003879a813f))) (q (q (w 0x221403b813b0031 0x21c042807d000a 0x9400b40198016 0x1340ae80190842) (w 0x2c0428039001e 0x16c0418020804b 0x20e005807d0062 0x274048c00b0122)) (q (w 0x2c04380c50032 0x2bc0c94019804a 0x16c041847f005a 0x2c0ae807d000a) (w 0x960058085009a 0x2c0398c1710fd 0x1400c80251112 0x24421080168033)))) (q (q (q (w 0x31404e40258032 0x9400c8091010e 0x327c02440198016 0x13402280410152) (w 0xe8c04580370042 0x5c41d4803100b6 0x23ac005869d09d2 0x9600288890ace)) (q (w 0x18d4547806d0135 0x159c5b3889b0a1e 0x183400c829b02e2 0x1cc002887f004a) (w 0xd546be40258016 0x9434e81710002 0x2f4c01940258016 0x112016cba30032))) (q (q (w 0x1edc0f4804d0082 0xb40b58001006e 0x1a740188ba3001e 0xb6005807317a6) (w 0x960168af30049 0x3605184b50019 0x220472b8025002d 0x285c5d180050032)) (q (w 0x2812012c09f0033 0x94003802d83ae 0x1427480a68067 0x8d442c40378032) (w 0x314022833d009a 0x15405480470082 0x1a740198079021e 0xc40128037002e))))))) (q (q (q (q (q (q (w 0x141400bc0190016 0x2122012c0191096 0xb600c8005005a 0x16c42388df008d) (w 0x2c00b86970062 0x942bb80c1005a 0x1c00c80051092 0x2e25a807a800b)) (q (w 0xdfc0b8815b0219 0x140c4408833002f 0x223c00b40199746 0x5e5d18019106a) (w 0x5e00b81191091 0xac03280530041 0x1ec442d816a8033 0x238a010cbd30026))) (q (q (w 0x234444830f017a 0x1140528076804b 0xb634e803900d6 0xb402883430c71) (w 0x834144879302ea 0xed419e889b0772 0xdd40f48239004a 0x43c34e81710002)) (q (w 0x2f4c010801310b6 0x18e437f4021802e 0x309c2b7824107e6 0xed41d883bb06f2) (w 0x1ac34d888d0abe 0x5c45e980990746 0x1bc445802b10be 0x22419e8075031e)))) (q (q (q (w 0x35543ca4025800a 0xbc3d982990202 0x940d48b1f0776 0x1d4044804b067a) (w 0xac0b8803900de 0x13400c4025800a 0x7a4189815d030a 0x21ea00cc039011a)) (q (w 0x8600b8021004a 0x8442480131095 0x4c00b4021802e 0x21fc14d80108027) (w 0xdd40b881250772 0x42418c81bf0002 0x4c424869d0072 0x62008c0170042))) (q (q (w 0x26400787b30746 0xcf45b38b97163e 0x1444581710112 0x5c008884b10f6) (w 0x4e50b80118042 0x1c240a7813303f1 0x7c13187190e3a 0x8c122833d009a)) (q (w 0x25c4d1804f195a 0x21344dd805d001e 0x5e002852d10a2 0x10f400e81f50ad5) (w 0x6642b4809316a2 0x25c4c8871b048a 0x5c51d89bb08ee 0x20bc4268ba30a5a))))) (q (q (q (q (w 0x14008801310a2 0x21344678990802f 0x41ba80050a5a 0x5c00880130d3a) (w 0x407a88948003 0x1414000c0070022 0x215a000c001028a 0x460008003027e)) (q (w 0x4274813f0141 0x2008c00f0022 0x44009cba30256 0x76c01d80608023) (w 0x534013808f009a 0x19c615879e802f 0x215c4558171002e 0x1400080110006))) (q (q (w 0xdfc0a68dbe802f 0x427480a110fe 0x10840078011002e 0xf8445d40118002) (w 0x4c000800f0022 0x13a410180ea8023 0x6c040847e802f 0x60434d80770632)) (q (w 0xe400b80dd007e 0x108427480eb0006 0x22aa00bc00f0052 0x6402f87bf1b56) (w 0x2640448105009a 0x5c42b88871082 0x44000800f0842 0x3214067884e802f)))) (q (q (q (w 0x400b859f105e 0x5e28380118022 0x5c02b813f1091 0x13a400880150d42) (w 0x141c04a40198002 0x4427480150032 0x16400040198002 0x1fa00dc019002e)) (q (w 0x7604a859f1ac2 0x6400d80170002 0x63c03840118022 0x1774031856f0cf6) (w 0x19440a386e107de 0x5c41bf8bdd0d56 0x228402884e5120e 0x400184210086))) (q (q (w 0xa046f24017800a 0x18c034866d001a 0x622006c2af0072 0x340c3cf800d0016) (w 0x13445085871856 0x2e00280030112 0x1efc08b81f31919 0x22ac3fa805f15ce)) (q (w 0xf401a802f0016 0x1d4025804d0352 0x210401c81710112 0x22ec42b8043002e) (w 0x144008800f0006 0x1600280010842 0xe42b800310b1 0x2124440885b1cad)))))) (q (q (w 0x40088421000a 0x2e28380058026 0x167c27480150155 0x400880050016) (w 0x14004800b1846 0x2b0c002c0070002 0xa5a001c0010006 0x220442d81711c36)) (q (w 0x421080031092 0x141c001c013000a 0x1a8400a80ba8013 0x427480050006) (w 0x42c05d400b8012 0x2400186a10002 0xc000801d000a 0x3800b0012)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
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
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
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
  intro h12 h14 h28 h36 h44 h47 h48 h52 h58 h59 h63 h64 h76 h92 h108 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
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
  have u130 := (R Z3330 u207 207)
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
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2650072 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4021,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),Z1755,Z2796⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4118,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,(R u85 Z1169 85),(R u37 Z1961 37),(R u121 Z2974 121)⟩,⟨(R u76 Z544 76),(R Z1340 u92 92),(R u108 Z2252 108),Z3318⟩,⟨(R u21 (R u1 Z842 1) 21),(R u63 Z1562 63),Z2591,Z3868⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4042,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1052 21),Z1785,Z2839⟩,⟨⟨Z401,Z4145,Z401,Z401⟩,Z1205,(R u48 (R u36 Z2016 36) 48),Z3052⟩,⟨(R (R u76 Z612 76) u92 92),(R u21 Z1449 21),(R u48 (R u14 Z2333 14) 48),Z3500⟩,⟨Z903,Z1596,Z2639,Z3916⟩⟩,⟨⟨⟨Z88,Z4062,Z88,Z88⟩,(R u21 Z1080 21),(R u37 Z1885 37),Z2902⟩,⟨(R u65 Z450 65),Z1227,(R u57 Z2070 57),Z3178⟩,⟨(R u14 Z690 14),(R u14 Z1503 14),(R (R Z2377 u78 78) u112 112),Z3610⟩,⟨Z941,Z1636,Z2691,Z3979⟩⟩,⟨⟨⟨Z139,Z4084,Z139,Z139⟩,Z1128,(R u37 Z1910 37),(R u121 Z2931 121)⟩,⟨Z505,Z1282,(R u108 Z2147 108),Z3209⟩,⟨Z777,Z1527,Z2511,Z3756⟩,⟨Z979,(R u37 (R u1 Z1672 1) 37),Z2765,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4027,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1028,(R Z1759 u100 100),Z2804⟩,⟨⟨Z334,Z4122,Z334,Z334⟩,Z1182,(R (R Z1983 u47 47) u167 167),(R u121 Z2978 121)⟩,⟨(R u76 Z548 76),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R u108 (R Z2270 u100 100) 108) u112 112),Z3323⟩,⟨(R u85 (R u65 Z868 65) 85),(R u63 Z1569 63),Z2610,Z3900⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4046,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u85 Z1062 85),(R Z1812 u100 100),(R Z2858 u127 127)⟩,⟨⟨Z405,Z4150,Z405,Z405⟩,Z1215,(R u36 Z2023 36),(R Z3100 u92 92)⟩,⟨(R Z644 u5 5),(R Z1470 u157 157),(R u48 Z2340 48),Z3517⟩,⟨Z922,Z1606,Z2644,Z3964⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4068,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1085 21),(R u101 Z1891 101),Z2908⟩,⟨(R u14 Z466 14),Z1232,(R u121 Z2093 121),(R (R Z3182 u64 64) u190 190)⟩,⟨(R (R u14 Z696 14) u142 142),(R u14 Z1510 14),Z2426,Z3635⟩,⟨Z946,Z1646,(R Z2699 u100 100),Z3984⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4092,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 Z1133 21),(R u101 Z1933 101),(R u121 Z2935 121)⟩,⟨Z525,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2170,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R u48 Z786 48),Z1539,Z2548,Z3774⟩,⟨Z983,(R u101 (R u65 Z1698 65) 101),Z2769,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4031,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1037 u92 92),Z1765,Z2813⟩,⟨⟨Z344,Z4128,Z344,Z344⟩,Z1193,(R u101 Z1988 101),(R u121 Z2982 121)⟩,⟨Z558,Z1381,(R (R Z2299 u47 47) u173 173),Z3424⟩,⟨Z894,(R u63 Z1573 63),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3905⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4052,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1068 85),(R u36 Z1822 36),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u1 Z420 1),Z4155,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1219,(R u36 Z2030 36),(R u57 Z3112 57)⟩,⟨(R (R Z669 u69 69) u78 78),(R u85 Z1484 85),(R u48 (R u14 Z2344 14) 48),Z3524⟩,⟨Z926,(R (R Z1627 u28 28) u160 160),Z2675,Z3970⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4073,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1105 85),(R u101 Z1896 101),(R u57 Z2923 57)⟩,⟨(R u14 Z478 14),(R u57 Z1245 57),(R u121 Z2106 121),Z3197⟩,⟨Z730,(R u14 Z1514 14),(R (R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64) u176 176),Z3645⟩,⟨Z959,(R Z1653 u92 92),(R u37 (R u21 Z2719 21) 37),Z3988⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4096,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u21 Z1143 21),(R u101 Z1937 101),(R u121 Z2939 121)⟩,⟨Z531,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3303⟩,⟨(R u48 (R u14 Z793 14) 48),(R Z1550 u78 78),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3817⟩,⟨Z989,(R u36 Z1723 36),Z2776,Z4010⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4036,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1044 21),(R u36 Z1773 36),(R u63 Z2824 63)⟩,⟨⟨Z353,Z4141,Z353,Z353⟩,Z1199,(R u101 Z1998 101),(R u121 Z3039 121)⟩,⟨(R u108 (R u76 Z600 76) 108),(R Z1391 u92 92),(R u101 Z2317 101),Z3488⟩,⟨Z899,Z1584,Z2626,Z3911⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4058,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1076,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2887⟩,⟨⟨(R u65 Z437 65),Z4159,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1223,(R (R Z2058 u100 100) u112 112),(R u121 Z3138 121)⟩,⟨(R u14 Z683 14),(R u85 Z1493 85),(R u14 Z2348 14),Z3551⟩,⟨Z930,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2682,Z3975⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4077,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1109 85),Z1905,(R u57 Z2927 57)⟩,⟨Z495,(R u121 Z1268 121),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3205⟩,⟨Z773,Z1518,(R (R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64) u176 176),Z3665⟩,⟨Z969,(R Z1657 u92 92),(R u101 (R u85 Z2745 85) 101),Z3995⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4100,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1157 85),(R u101 Z1941 101),(R u121 Z2943 121)⟩,⟨(R u76 Z539 76),(R Z1336 u92 92),(R u108 Z2202 108),(R (R Z3313 u112 112) u127 127)⟩,⟨Z811,(R u63 Z1557 63),Z2583,Z3824⟩,⟨Z1001,(R u36 Z1727 36),Z2791,Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4023,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1016,Z1756,Z2797⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4119,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u85 Z1170 85),(R u37 Z1970 37),(R u121 Z2975 121)⟩,⟨(R u76 Z545 76),Z1341,(R u108 (R u76 Z2253 76) 108),Z3319⟩,⟨(R u21 (R u1 Z847 1) 21),(R u63 Z1563 63),Z2592,Z3897⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4043,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 (R Z1059 u5 5) 21),Z1791,Z2842⟩,⟨⟨Z402,Z4146,Z402,Z402⟩,Z1206,(R u36 Z2017 36),(R u108 Z3084 108)⟩,⟨Z618,(R u21 Z1452 21),Z2335,Z3501⟩,⟨Z904,(R Z1601 u127 127),Z2641,Z3961⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4063,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1081 21),(R u37 (R Z1888 u5 5) 37),Z2903⟩,⟨Z455,Z1228,(R u57 Z2074 57),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z691 14),Z1504,(R (R Z2378 u78 78) u112 112),Z3611⟩,⟨Z943,Z1640,(R Z2694 u100 100),Z3981⟩⟩,⟨⟨⟨Z141,Z4087,Z141,Z141⟩,Z1129,(R u37 Z1911 37),(R u121 Z2932 121)⟩,⟨(R Z510 u78 78),Z1288,(R u108 Z2154 108),Z3210⟩,⟨(R u14 Z780 14),Z1530,(R u121 Z2516 121),Z3767⟩,⟨Z980,(R u37 (R u1 Z1677 1) 37),Z2766,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4028,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1031,(R Z1760 u100 100),Z2806⟩,⟨⟨Z335,Z4125,Z335,Z335⟩,Z1187,(R u101 Z1985 101),(R u121 Z2979 121)⟩,⟨Z554,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2276,Z3325⟩,⟨(R u85 (R u65 Z873 65) 85),Z1570,Z2613,Z3901⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4047,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1064 85),(R Z1813 u100 100),Z2859⟩,⟨⟨Z406,Z4151,Z406,Z406⟩,Z1216,(R u48 Z2025 48),Z3105⟩,⟨Z656,(R u85 Z1475 85),(R u48 Z2341 48),Z3519⟩,⟨Z923,Z1609,Z2645,Z3965⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4069,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1086 21),(R u101 Z1892 101),Z2909⟩,⟨Z469,Z1235,(R u121 Z2096 121),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z724,Z1511,(R (R Z2429 u112 112) u127 127),Z3639⟩,⟨Z954,Z1647,Z2700,Z3985⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4093,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u21 Z1140 21),(R u101 Z1934 101),(R u121 Z2936 121)⟩,⟨Z528,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2185,(R (R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨(R u48 Z787 48),Z1541,Z2560,Z3810⟩,⟨Z985,(R u101 (R u65 Z1703 65) 101),Z2770,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4032,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1039 u92 92),(R u36 Z1770 36),(R u63 Z2814 63)⟩,⟨⟨Z346,Z4129,Z346,Z346⟩,Z1195,(R u101 Z1995 101),(R u121 Z3027 121)⟩,⟨Z564,(R Z1388 u92 92),(R u101 Z2304 101),Z3427⟩,⟨Z896,Z1574,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3907⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4054,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1069 85),(R u36 Z1825 36),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u1 Z421 1),Z4156,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1220,(R u48 Z2031 48),(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u14 Z672 14),(R u85 Z1487 85),(R u48 (R u14 Z2345 14) 48),Z3525⟩,⟨Z927,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2677,Z3971⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4074,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1106 85),(R u101 Z1898 101),(R u57 Z2924 57)⟩,⟨Z479,(R u57 Z1248 57),Z2112,Z3199⟩,⟨Z736,Z1515,(R (R u48 (R (R Z2457 u44 44) u47 47) 48) u176 176),Z3651⟩,⟨Z962,(R Z1654 u92 92),(R u37 (R u21 Z2720 21) 37),Z3990⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4097,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u21 Z1144 21),(R u101 Z1938 101),(R u121 Z2940 121)⟩,⟨Z532,Z1319,(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),Z3305⟩,⟨(R u48 Z797 48),(R Z1551 u78 78),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3820⟩,⟨Z990,(R u36 Z1724 36),Z2777,Z4012⟩⟩⟩,⟨⟨⟨⟨Z35,Z4037,Z35,Z35⟩,(R u21 Z1046 21),(R u36 Z1774 36),(R u63 Z2826 63)⟩,⟨⟨(R Z379 u136 136),Z4142,(R Z379 u136 136),(R Z379 u136 136)⟩,Z1200,(R u101 Z1999 101),(R u121 Z3040 121)⟩,⟨(R u108 (R u76 Z604 76) 108),(R Z1392 u92 92),Z2329,Z3491⟩,⟨Z900,Z1585,Z2629,Z3913⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4059,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1077 21),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2890⟩,⟨⟨(R u65 Z441 65),Z4162,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1224,(R (R Z2059 u100 100) u112 112),(R u121 Z3150 121)⟩,⟨(R u14 Z684 14),Z1496,(R u14 Z2349 14),Z3602⟩,⟨Z932,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2684,Z3976⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4081,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1110 85),(R u37 Z1906 37),(R u57 Z2928 57)⟩,⟨(R u76 Z499 76),(R u121 Z1271 121),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3206⟩,⟨Z774,(R u14 Z1519 14),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z3666⟩,⟨Z970,(R Z1658 u92 92),(R u101 (R u85 Z2746 85) 101),Z3996⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4114,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1166 85),Z1957,(R u121 Z2944 121)⟩,⟨(R u76 Z541 76),(R Z1337 u92 92),(R u108 Z2205 108),(R (R Z3314 u112 112) u127 127)⟩,⟨(R u76 Z820 76),Z1558,Z2588,Z3825⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u36 Z1728 36),Z2792,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4024,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1021,Z1757,Z2802⟩,⟨⟨Z331,Z4120,Z331,Z331⟩,(R u85 Z1171 85),(R u37 Z1971 37),(R u121 Z2976 121)⟩,⟨(R u76 Z546 76),Z1353,(R u108 (R u76 Z2259 76) 108),Z3321⟩,⟨(R u21 (R u1 Z849 1) 21),Z1565,Z2593,Z3898⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4044,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1060 85),Z1808,Z2851⟩,⟨⟨Z403,Z4148,Z403,Z403⟩,Z1213,(R u48 Z2019 48),(R u108 Z3090 108)⟩,⟨(R u14 Z619 14),(R u21 Z1456 21),(R u14 Z2336 14),Z3505⟩,⟨Z906,(R Z1603 u127 127),Z2642,Z3962⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4065,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1083 21),(R u101 Z1889 101),Z2906⟩,⟨Z459,Z1230,(R u57 Z2076 57),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R u14 Z693 14) u142 142),(R u14 Z1506 14),(R (R Z2379 u78 78) u112 112),Z3613⟩,⟨Z944,Z1641,(R Z2697 u100 100),Z3982⟩⟩,⟨⟨⟨Z147,Z4088,Z147,Z147⟩,(R u21 Z1130 21),(R u37 Z1913 37),(R u121 Z2933 121)⟩,⟨Z512,Z1294,Z2161,(R u63 Z3226 63)⟩,⟨(R u48 (R u14 Z781 14) 48),Z1533,Z2537,Z3769⟩,⟨Z981,(R u37 (R u1 Z1678 1) 37),Z2767,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4029,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1034,(R Z1761 u100 100),(R u63 Z2811 63)⟩,⟨⟨Z336,Z4126,Z336,Z336⟩,Z1189,(R u101 Z1986 101),(R u121 Z2980 121)⟩,⟨Z555,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u37 Z2281 37),Z3327⟩,⟨(R u85 (R u65 Z875 65) 85),(R u63 Z1571 63),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3902⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4048,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1065 85),(R Z1814 u100 100),Z2862⟩,⟨⟨(R u1 Z408 1),Z4152,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1217,(R u48 (R u36 Z2028 36) 48),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z657,(R u85 Z1481 85),(R u48 (R u14 Z2342 14) 48),Z3521⟩,⟨Z924,Z1614,Z2646,Z3966⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4071,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1103 85),(R u101 Z1894 101),Z2910⟩,⟨(R u14 Z476 14),(R u57 Z1239 57),(R u121 Z2100 121),Z3186⟩,⟨Z725,(R u14 Z1512 14),(R (R Z2432 u112 112) u127 127),Z3641⟩,⟨Z956,Z1648,(R u37 (R u21 Z2710 21) 37),Z3986⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4094,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u21 Z1141 21),(R u101 Z1935 101),(R u121 Z2937 121)⟩,⟨Z529,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),(R (R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨(R u14 Z791 14),Z1544,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3813⟩,⟨Z986,(R u101 (R u65 Z1704 65) 101),Z2771,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4034,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1040 u92 92),(R u36 Z1771 36),(R u63 Z2815 63)⟩,⟨⟨(R Z349 u69 69),Z4130,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1196,(R u101 Z1996 101),(R u121 Z3028 121)⟩,⟨(R u108 (R u76 Z595 76) 108),(R Z1389 u92 92),(R u101 Z2310 101),Z3430⟩,⟨Z897,Z1580,Z2621,Z3908⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4055,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1073 85),(R u36 Z1831 36),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z429 u137 137),Z4157,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1221,Z2047,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u14 Z674 14),(R u85 Z1488 85),Z2346,Z3545⟩,⟨Z928,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2678,Z3973⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4075,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1107 85),(R u101 Z1901 101),(R u57 Z2925 57)⟩,⟨(R u76 Z488 76),(R u57 Z1251 57),Z2117,Z3200⟩,⟨Z771,(R u14 Z1516 14),(R (R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64) u176 176),Z3661⟩,⟨Z967,(R Z1655 u92 92),(R u101 (R u85 Z2736 85) 101),Z3991⟩⟩,⟨⟨⟨Z179,Z4098,Z179,Z179⟩,(R Z1154 u151 151),(R u101 Z1939 101),(R u121 Z2941 121)⟩,⟨(R Z533 u12 12),Z1322,(R u108 Z2197 108),Z3308⟩,⟨(R u76 Z808 76),Z1553,Z2574,Z3821⟩,⟨Z992,(R u36 Z1725 36),Z2778,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4039,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1048 21),(R u36 Z1775 36),Z2829⟩,⟨⟨Z385,Z4143,Z385,Z385⟩,Z1201,(R u101 Z2000 101),(R u121 Z3041 121)⟩,⟨(R u108 (R u76 Z606 76) 108),Z1393,(R u48 Z2330 48),Z3495⟩,⟨Z901,Z1587,Z2630,Z3914⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4060,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1078 21),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2896⟩,⟨⟨(R u65 Z447 65),Z4163,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1225,Z2064,(R Z3155 u127 127)⟩,⟨(R u14 Z686 14),Z1500,Z2361,Z3603⟩,⟨Z934,Z1634,Z2686,Z3977⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4082,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1111 85),(R u37 Z1907 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u76 Z500 76),(R u121 Z1274 121),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3207⟩,⟨Z775,(R u14 Z1520 14),Z2488,Z3668⟩,⟨Z971,Z1659,Z2753,Z3997⟩⟩,⟨⟨⟨Z247,Z4116,Z247,Z247⟩,(R u85 Z1167 85),Z1958,(R u121 Z2945 121)⟩,⟨(R u76 Z542 76),(R Z1338 u92 92),Z2214,(R (R Z3315 u112 112) u127 127)⟩,⟨Z830,Z1559,Z2589,Z3854⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1729,Z2793,Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4026,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1022,Z1758,Z2803⟩,⟨⟨Z332,Z4121,Z332,Z332⟩,Z1180,(R u37 Z1974 37),(R u121 Z2977 121)⟩,⟨(R u76 Z547 76),Z1358,(R u108 (R u76 Z2265 76) 108),Z3322⟩,⟨(R u85 (R u65 Z862 65) 85),(R u63 Z1566 63),Z2594,Z3899⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4045,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1061 85),Z1811,(R Z2856 u127 127)⟩,⟨⟨Z404,Z4149,Z404,Z404⟩,Z1214,(R u48 (R u36 Z2022 36) 48),(R u108 Z3095 108)⟩,⟨(R u14 Z621 14),(R u21 Z1462 21),(R u14 Z2339 14),Z3506⟩,⟨Z920,(R Z1605 u127 127),Z2643,Z3963⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4066,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1084 21),(R u101 Z1890 101),Z2907⟩,⟨(R u14 Z465 14),Z1231,(R u57 Z2080 57),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R u14 Z694 14) u142 142),Z1507,(R (R Z2381 u78 78) u112 112),Z3632⟩,⟨Z945,Z1642,(R Z2698 u100 100),Z3983⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4090,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u21 Z1131 21),(R u101 Z1932 101),(R u121 Z2934 121)⟩,⟨Z524,Z1305,Z2168,(R (R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨Z785,Z1537,Z2541,Z3773⟩,⟨Z982,(R u101 (R u65 Z1692 65) 101),Z2768,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4030,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1036 u92 92),(R Z1762 u100 100),Z2812⟩,⟨⟨Z343,Z4127,Z343,Z343⟩,Z1191,(R u101 Z1987 101),(R u121 Z2981 121)⟩,⟨Z557,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u37 Z2284 37),Z3328⟩,⟨Z883,(R u63 Z1572 63),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3903⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4050,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1066 85),(R u36 Z1819 36),Z2875⟩,⟨⟨(R u1 Z415 1),Z4154,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1218,(R u48 (R u36 Z2029 36) 48),(R u57 Z3111 57)⟩,⟨(R (R Z668 u69 69) u78 78),(R u85 Z1482 85),(R u48 Z2343 48),Z3522⟩,⟨Z925,Z1620,Z2674,Z3968⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4072,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1104 85),(R u101 Z1895 101),Z2911⟩,⟨(R u14 Z477 14),(R u57 Z1242 57),(R u121 Z2102 121),Z3193⟩,⟨Z727,Z1513,(R u48 Z2450 48),Z3644⟩,⟨Z957,Z1652,(R u37 (R u21 Z2716 21) 37),Z3987⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4095,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1142 21),(R u101 Z1936 101),(R u121 Z2938 121)⟩,⟨Z530,(R (R Z1313 u58 58) u154 154),(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171),Z3301⟩,⟨(R u48 (R u14 Z792 14) 48),(R Z1547 u78 78),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3816⟩,⟨Z988,Z1712,Z2774,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4035,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1041 u92 92),(R u36 Z1772 36),(R u63 Z2823 63)⟩,⟨⟨(R Z352 u69 69),Z4131,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1197,(R u101 Z1997 101),(R u121 Z3029 121)⟩,⟨(R u108 (R u76 Z598 76) 108),(R Z1390 u92 92),(R u101 Z2311 101),Z3446⟩,⟨Z898,Z1582,Z2625,Z3910⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4057,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 (R Z1075 u69 69) 85),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u65 Z434 65),Z4158,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1222,Z2053,(R u121 Z3137 121)⟩,⟨(R u14 Z678 14),(R u85 Z1490 85),(R u14 Z2347 14),Z3547⟩,⟨Z929,(R (R Z1630 u64 64) u160 160),Z2680,Z3974⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4076,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1108 85),(R u101 (R Z1904 u69 69) 101),(R u57 Z2926 57)⟩,⟨(R u76 Z489 76),(R u121 Z1265 121),Z2124,Z3204⟩,⟨Z772,(R u14 Z1517 14),(R (R (R u48 (R Z2459 u47 47) 48) u64 64) u176 176),Z3663⟩,⟨Z968,Z1656,(R u101 (R u85 Z2742 85) 101),Z3992⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4099,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1156 85),(R u101 Z1940 101),(R u121 Z2942 121)⟩,⟨(R Z534 u12 12),(R Z1335 u92 92),(R u108 Z2201 108),(R (R Z3311 u112 112) u127 127)⟩,⟨(R u76 Z809 76),Z1554,Z2580,Z3823⟩,⟨Z995,(R u36 Z1726 36),Z2790,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4040,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1050 21),Z1783,Z2838⟩,⟨⟨Z400,Z4144,Z400,Z400⟩,Z1203,Z2011,(R Z3050 u127 127)⟩,⟨(R u108 (R u76 Z609 76) 108),Z1447,(R u48 Z2332 48),Z3496⟩,⟨Z902,Z1591,Z2636,Z3915⟩⟩,⟨⟨⟨Z87,Z4061,Z87,Z87⟩,(R u21 Z1079 21),(R u37 Z1873 37),Z2900⟩,⟨⟨(R u65 Z449 65),Z4165,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1226,(R u57 Z2067 57),Z3158⟩,⟨(R u14 Z687 14),Z1501,Z2372,Z3608⟩,⟨Z936,Z1635,Z2688,Z3978⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4083,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1112 85),(R u37 Z1908 37),(R u121 Z2930 121)⟩,⟨(R u76 Z501 76),(R u121 Z1277 121),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3208⟩,⟨Z776,Z1522,(R u57 Z2490 57),Z3670⟩,⟨Z972,(R u37 (R u1 Z1666 1) 37),Z2764,Z3998⟩⟩,⟨⟨⟨Z285,Z4117,Z285,Z285⟩,(R u85 Z1168 85),(R u37 Z1959 37),(R u121 Z2973 121)⟩,⟨(R u76 Z543 76),Z1339,Z2222,Z3317⟩,⟨(R u21 (R u1 Z836 1) 21),(R u63 Z1560 63),Z2590,Z3866⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1737,Z2794,Z4020⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
