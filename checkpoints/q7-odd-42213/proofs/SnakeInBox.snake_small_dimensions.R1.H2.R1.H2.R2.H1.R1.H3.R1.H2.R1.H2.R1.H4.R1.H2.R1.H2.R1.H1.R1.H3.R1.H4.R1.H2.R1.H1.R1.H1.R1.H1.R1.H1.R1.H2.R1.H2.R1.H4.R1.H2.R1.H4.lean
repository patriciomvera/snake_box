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
private def s2635751 : Store4 := (node (node (node (node (node (lf 57349) (lf 8707709976289488437388) (lf 51132995624981) (lf 3178801)) (node (lf 113811198828687) (lf 32988905898004) (lf 60480052543558) (lf 12214255651)) (node (lf 4093911061) (lf 4362592303) (lf 7584210991) (lf 125357211287616)) (node (lf 88858040197222780681601030) (lf 127008023044231) (lf 17249018089) (lf 88858040197222780681601030))) (node (node (lf 2483200005) (lf 12819226767) (lf 14832853203) (lf 3228003)) (node (lf 7748434236364146507923) (lf 1107989974220161174) (lf 132506789404901) (lf 876579)) (node (lf 270353) (lf 35738289143856) (lf 9445818464107210014928) (lf 16107724912)) (node (lf 26940786663433) (lf 1925327) (lf 139105067180221) (lf 26940786663433))) (node (node (lf 2617434119) (lf 91882494649641645491191824) (lf 138553297944788) (lf 98965710602256)) (node (lf 954862087049461892) (lf 12550824091) (lf 909419) (lf 125355600674856)) (node (lf 1351717) (lf 9445602264933595480224) (lf 2007219) (lf 1925334)) (node (lf 1044931881915957384) (lf 15906480325) (lf 141303956250817) (lf 1044931881915957384))) (node (node (lf 2751602697) (lf 1466419) (lf 59380406698020) (lf 12215107638)) (node (lf 118209782210711) (lf 8389107765) (lf 110016824881924623630630988) (lf 131953475846196)) (node (lf 99517413499013) (lf 5704818693) (lf 16980549845) (lf 16912449643)) (node (lf 3288703013) (lf 925777) (lf 3211543) (lf 3288703013)))) (node (node (node (lf 1204357) (lf 7449485359) (lf 46734747664404) (lf 3227973)) (node (lf 97316511015049) (lf 1098981675319574676) (lf 135805726957799) (lf 548899)) (node (lf 6241624085) (lf 106115691405471) (lf 132507192058031) (lf 131954281152576)) (node (lf 127005338443943) (lf 4765294601) (lf 8389615675) (lf 127005338443943))) (node (node (lf 10000343173) (lf 1450033) (lf 1810525) (lf 3342701)) (node (lf 46732801122323) (lf 1531963) (lf 132506789404841) (lf 16107044899)) (node (lf 12953329823) (lf 35738154827808) (lf 9445818464106941382832) (lf 16913031292)) (node (lf 22542538801160) (lf 1679437) (lf 9445872513900345000124) (lf 22542538801160))) (node (node (lf 13355786375) (lf 132504104607919) (lf 761889) (lf 116557896908816)) (node (lf 12282159251) (lf 4362575931) (lf 1958123) (lf 131952670539816)) (node (lf 55528088969221) (lf 565315) (lf 2023603) (lf 126459138850916)) (node (lf 483375) (lf 15906480269) (lf 141303889133760) (lf 483375))) (node (node (lf 9731907717) (lf 3691405331) (lf 130307766132901) (lf 1753246)) (node (lf 1237129) (lf 139101174472891) (lf 110016824868412175078228012) (lf 116560447045686)) (node (lf 6641602578041397330052) (lf 97926681115943859833552900) (lf 16443416757) (lf 138555109113976)) (node (lf 4094009381) (lf 131955422773452) (lf 3277083) (lf 4094009381)))) (node (node (node (lf 1335431) (lf 4228243471) (lf 9003002017000365523092) (lf 3162443)) (node (lf 7674638256168252850312) (lf 1499191) (lf 127008828350631) (lf 14227767331)) (node (lf 414364152811913228) (lf 105015911309471) (lf 62129856946225) (lf 14228676692)) (node (lf 127005875364007) (lf 5369266184) (lf 16846119099) (lf 127005875364007))) (node (node (lf 13221601413) (lf 35737416605737) (lf 8389369933) (lf 3342703)) (node (lf 46732801122309) (lf 4228341811) (lf 136904835899561) (lf 16912769148)) (node (lf 303139) (lf 141300197744817) (lf 811091) (lf 14227955796)) (node (lf 97318121824393) (lf 6241755205) (lf 1007727) (lf 97318121824393))) (node (node (lf 13355901063) (lf 132504104607917) (lf 6913040483) (lf 15771762704)) (node (lf 14429708439) (lf 8389107771) (lf 68727060930661) (lf 12080144436)) (node (lf 88255274378863047984037892) (lf 1614019) (lf 1859795) (lf 136354743648356)) (node (lf 1925293) (lf 16040714439) (lf 3227907) (lf 1925293))) (node (node (lf 112711552868493) (lf 12550856883) (lf 8707908163813707907236) (lf 1925278)) (node (lf 87970997764232) (lf 139101174472877) (lf 139104396091565) (lf 12214689846)) (node (lf 30239724216359) (lf 1026937276964839618) (lf 16577781975) (lf 30239724216359)) (node (lf 7315234829) (lf 1522262859110170642) (lf 3326245) (lf 7315234829)))) (node (node (node (lf 873787397950718084) (lf 12819243183) (lf 1761493) (lf 3293515)) (node (lf 5570224147) (lf 34088551759894) (lf 8781695141208057757862) (lf 15301640227)) (node (lf 855771900802154638) (lf 860289795624386718) (lf 62129655382064) (lf 15436636262)) (node (lf 8486322024707295297670) (lf 1794253) (lf 68727664902204) (lf 8486322024707295297670))) (node (node (lf 1105927) (lf 35737416572945) (lf 8389369941) (lf 10604380176)) (node (lf 12147925125) (lf 12685107355) (lf 1117024664621465768) (lf 11274838056)) (node (lf 1351843) (lf 141300197630113) (lf 2023669) (lf 138552693194836)) (node (lf 128104984289417) (lf 14027432133) (lf 8188182590) (lf 128104984289417))) (node (node (lf 1140924423) (lf 132504104607889) (lf 1876069) (lf 1294371)) (node (lf 100615985488019) (lf 4362575917) (lf 68727060930605) (lf 125356405981236)) (node (lf 125905692598437) (lf 1613893) (lf 16980582645) (lf 138553901154406)) (node (lf 1532067) (lf 663629) (lf 3326211) (lf 1532067))) (node (node (lf 96217938927759) (lf 32988906012708) (lf 1892455) (lf 11274616867)) (node (lf 120409073901723) (lf 35738356244535) (lf 9298226494919463764140) (lf 138550679928886)) (node (lf 56628540153895) (lf 1630279) (lf 2039929) (lf 56628540153895)) (node (lf 12684992677) (lf 14430134419) (lf 3195179) (lf 12684992677))))) (node (node (node (node (lf 286739) (lf 1433647) (lf 51132995510293) (lf 3211569)) (node (lf 927837190414786694) (lf 103915996995749) (lf 60480052543526) (lf 12215148598)) (node (lf 6241394709) (lf 4228341815) (lf 7449927727) (lf 126456722931776)) (node (lf 88859811084653856798556166) (lf 963883583311200390) (lf 1153058410315284712) (lf 88859811084653856798556166))) (node (node (lf 4630683653) (lf 16040583343) (lf 16846135515) (lf 3309923)) (node (lf 1220629) (lf 1107986125593821334) (lf 136904835916005) (lf 1925155)) (node (lf 532513) (lf 35738289143840) (lf 9445818464107210014896) (lf 16643981379)) (node (lf 26940786647049) (lf 1794243) (lf 139104127525053) (lf 26940786647049))) (node (node (lf 4764917767) (lf 106114751783081) (lf 138553297944780) (lf 100065222246416)) (node (lf 1237015) (lf 16845856923) (lf 876643) (lf 126455112319016)) (node (lf 29140078370853) (lf 1153027620231053472) (lf 2056439) (lf 16107880560)) (node (lf 1044931881915941000) (lf 13758931085) (lf 141304157634800) (lf 1044931881915941000))) (node (node (lf 9740061023700435124228) (lf 3691421747) (lf 55531914428452) (lf 12886196288)) (node (lf 118209782145159) (lf 8389107757) (lf 110016824881924623630630956) (lf 138550545711156)) (node (lf 125906229502117) (lf 6778560517) (lf 16980549813) (lf 16913358972)) (node (lf 4094042157) (lf 663569) (lf 3227927) (lf 4094042157)))) (node (node (node (lf 1335429) (lf 4228243495) (lf 50583239688212) (lf 3211591)) (node (lf 6493974569610265067656) (lf 1098977826827436180) (lf 131407277777095) (lf 1597475)) (node (lf 414348759649124364) (lf 106115691372719) (lf 1080995317913600174) (lf 136352327729216)) (node (lf 100616656707719) (lf 5369282628) (lf 1007675) (lf 100616656707719))) (node (node (lf 11074084997) (lf 35737416622121) (lf 6241820749) (lf 3162479)) (node (lf 3556941829) (lf 4228358203) (lf 136904835915945) (lf 16107462768)) (node (lf 106113677910161) (lf 106115691421873) (lf 1007715) (lf 14363033684)) (node (lf 26391030841352) (lf 5436448837) (lf 9445872513899808129212) (lf 26391030841352))) (node (node (lf 11208351879) (lf 106114751766697) (lf 663585) (lf 14362476560)) (node (lf 14429642899) (lf 68723839311931) (lf 1925347) (lf 138549740404776)) (node (lf 55528894341157) (lf 581699) (lf 2056419) (lf 15301697636)) (node (lf 10994736881380318609442) (lf 8707854109071898083468) (lf 3162371) (lf 10994736881380318609442))) (node (node (lf 11342520453) (lf 12282405043) (lf 128108474179749) (lf 15302115428)) (node (lf 1319061) (lf 139100906021045) (lf 139104396091621) (lf 14362787894)) (node (lf 8412490009117514285188) (lf 125908377247941) (lf 16712130791) (lf 8412490009117514285188)) (node (lf 7315234853) (lf 114912791199888) (lf 3178789) (lf 7315234853)))) (node (node (node (lf 1597575) (lf 7449600047) (lf 14430134471) (lf 3195211)) (node (lf 7674638256168252833928) (lf 34088551858214) (lf 131407143297191) (lf 14228414548)) (node (lf 720663361889681550) (lf 105015642808479) (lf 62129789829200) (lf 1753155)) (node (lf 127005875298439) (lf 181426532745282) (lf 1135045110511911098) (lf 127005875298439))) (node (node (lf 11074183301) (lf 62125695672361) (lf 761933) (lf 3252619)) (node (lf 12147925139) (lf 8254906427) (lf 136905372803241) (lf 98967321215016)) (node (lf 319523) (lf 106115557105825) (lf 811059) (lf 15772319828)) (node (lf 128104984289447) (lf 7315497029) (lf 8255299647) (lf 128104984289447))) (node (node (lf 13356032135) (lf 106114751733905) (lf 106993846205060452603936802) (lf 131951059927056)) (node (lf 12282159239) (lf 35738221977645) (lf 62129722662989) (lf 13087703092)) (node (lf 88255274414894044026257412) (lf 1630403) (lf 1859763) (lf 138553766936676)) (node (lf 1433763) (lf 13893165199) (lf 3252619) (lf 1433763))) (node (node (lf 112161729912964) (lf 12282388627) (lf 9003056068993060733092) (lf 16107421808)) (node (lf 1269787) (lf 139100905971885) (lf 139104127590605) (lf 15772074038)) (node (lf 25841275035655) (lf 954875284410613892) (lf 16577781943) (lf 25841275035655)) (node (lf 11879686309) (lf 14430150867) (lf 3211559) (lf 11879686309)))) (node (node (node (lf 1409359877) (lf 12819226791) (lf 2040023) (lf 3342667)) (node (lf 10134659219) (lf 100617327796375) (lf 9076843046387410583718) (lf 15302156388)) (node (lf 855771350710796430) (lf 1581121) (lf 141303419363565) (lf 1925187)) (node (lf 1384489) (lf 1925325) (lf 68727664771132) (lf 1384489))) (node (node (lf 1543577607) (lf 62126769446953) (lf 139103053766869) (lf 9663963152)) (node (lf 14295408773) (lf 16845873339) (lf 1117024664621449384) (lf 13087604776)) (node (lf 1368227) (lf 869299194305052832) (lf 2056437) (lf 15302574180)) (node (lf 792726454291169416) (lf 14832771277) (lf 141304224751857) (lf 792726454291169416))) (node (node (lf 2751537159) (lf 8855301943827497320616) (lf 59930162520101) (lf 1335454)) (node (lf 118209782145171) (lf 68723839311917) (lf 62129722466349) (lf 126455917625396)) (node (lf 99517145063557) (lf 5704884293) (lf 16712114405) (lf 16107044971)) (node (lf 1925307) (lf 7583965261) (lf 3350935) (lf 1925307))) (node (node (lf 113810124972175) (lf 32988906012692) (lf 61029808365607) (lf 11275624488)) (node (lf 119859250970779) (lf 4362592315) (lf 1957999) (lf 13087801408)) (node (lf 56627600613383) (lf 6912794631) (lf 17249018103) (lf 56627600613383)) (node (lf 11611185293) (lf 8043744303020015894674) (lf 3244331) (lf 11611185293))))) (node (node (node (node (lf 9518817198302440767492) (lf 3288719399) (lf 50583239802948) (lf 3277117)) (node (lf 1187857) (lf 846776247694688404) (lf 56631426072614) (lf 12885426211)) (node (lf 4093911053) (lf 4228309039) (lf 13503521126143666995246) (lf 12885778496)) (node (lf 100617059377319) (lf 1035941177349128326) (lf 2056315) (lf 100617059377319))) (node (node (lf 4630814725) (lf 16040452239) (lf 14832853147) (lf 3178861)) (node (lf 3556941843) (lf 1107989974220062870) (lf 128108608659625) (lf 1335403)) (node (lf 4362346513) (lf 292768064666468384) (lf 8892402629997261095088) (lf 16644595832)) (node (lf 26391030841380) (lf 1925339) (lf 9445872513900345131228) (lf 26391030841380))) (node (node (lf 4765048839) (lf 132503030849705) (lf 138553297895628) (lf 105562780467216)) (node (lf 152833659912198) (lf 1548349) (lf 1007723) (lf 11275165736)) (node (lf 29139809902597) (lf 1153027620096835744) (lf 2023651) (lf 16644751480)) (node (lf 385069) (lf 15906611405) (lf 141304157634752) (lf 385069))) (node (node (lf 9731907719) (lf 3959857203) (lf 59380406452260) (lf 1597598)) (node (lf 1237141) (lf 95509714830349899919687724) (lf 110016382146554406048989228) (lf 105565330604086)) (node (lf 125905692565637) (lf 55531042086981) (lf 16443547861) (lf 136355548954736)) (node (lf 3288702989) (lf 7583965201) (lf 3277079) (lf 3288702989)))) (node (node (node (lf 1597573) (lf 3154436111) (lf 14295916693) (lf 3227975)) (node (lf 7674566190327676371080) (lf 9002857884217955877012) (lf 135805324288167) (lf 1335363)) (node (lf 414364153214615572) (lf 106115691372703) (lf 1076488969238724782) (lf 138551351017536)) (node (lf 127005875314855) (lf 4698177544) (lf 16980599003) (lf 127005875314855))) (node (node (lf 13221568645) (lf 62125695688745) (lf 8389369941) (lf 3211631)) (node (lf 5704425477) (lf 4094124083) (lf 136905372803301) (lf 16644333688)) (node (lf 12953329809) (lf 141300197744829) (lf 1007699) (lf 125358553464916)) (node (lf 26391030824968) (lf 6241787981) (lf 9335178535360133824700) (lf 26391030824968))) (node (node (lf 13355835527) (lf 132503030833321) (lf 6174670880) (lf 125353990062096)) (node (lf 10671546503) (lf 4094124085) (lf 2056427) (lf 100067638165556)) (node (lf 55528894275589) (lf 680003) (lf 2056403) (lf 15772450916)) (node (lf 1433773) (lf 14027448519) (lf 3187075) (lf 1433773))) (node (node (lf 11342585993) (lf 12550840499) (lf 9003074085041039229124) (lf 15436333158)) (node (lf 1220745) (lf 106115557138605) (lf 132507057823949) (lf 125356540198966)) (node (lf 8412526040113556504708) (lf 125907840311429) (lf 16712130775) (lf 8412526040113556504708)) (node (lf 4094009357) (lf 1728595) (lf 3227941) (lf 4094009357)))) (node (node (node (lf 1335443) (lf 4058562945784431820814) (lf 14430036119) (lf 3244363)) (node (lf 1204243) (lf 34088551858198) (lf 9076870068535266394310) (lf 1753123)) (node (lf 855771900802187414) (lf 864796144299327662) (lf 62129789829168) (lf 1753283)) (node (lf 6715398561535624495238) (lf 1695949) (lf 2072701) (lf 6715398561535624495238))) (node (node (lf 13221666949) (lf 35737416605713) (lf 1024093) (lf 3187075)) (node (lf 14295408787) (lf 4501284810151336230938) (lf 1117024664621465828) (lf 100066832859176)) (node (lf 417827) (lf 141300197728433) (lf 679987) (lf 131955623329876)) (node (lf 128104984289445) (lf 7315628109) (lf 1007679) (lf 128104984289445))) (node (node (lf 1122313) (lf 132504104607913) (lf 15504023779) (lf 136349106503696)) (node (lf 14429642887) (lf 4362575925) (lf 62129722662957) (lf 116560312827956)) (node (lf 99517413531813) (lf 1728707) (lf 1728691) (lf 15772467302)) (node (lf 1532079) (lf 16040714383) (lf 3260675) (lf 1532079))) (node (node (lf 87420906365063) (lf 1482805) (lf 9003074083391570215076) (lf 16644292728)) (node (lf 155035032051730) (lf 1135011022429913260) (lf 139104127590573) (lf 131953610063926)) (node (lf 56628003282983) (lf 1026932878448541828) (lf 16577650871) (lf 56628003282983)) (node (lf 12685025453) (lf 14295916691) (lf 3326247) (lf 12685025453)))) (node (node (node (lf 2483101701) (lf 11745419407) (lf 2040021) (lf 3277139)) (node (lf 14161191059) (lf 855784546461073558) (lf 9076870068535266164902) (lf 15435874339)) (node (lf 1318945) (lf 35738356162593) (lf 141303419314385) (lf 1597547)) (node (lf 26940786663461) (lf 1695939) (lf 68726725247036) (lf 26940786663461))) (node (node (lf 2617319431) (lf 62125695639569) (lf 139103053717709) (lf 10939924496)) (node (lf 14295670933) (lf 12819325083) (lf 1925227) (lf 116559507521576)) (node (lf 1466531) (lf 1153027620231151792) (lf 2007267) (lf 15436791910)) (node (lf 1044931881915957412) (lf 14027432077) (lf 141304224751809) (lf 1044931881915957412))) (node (node (lf 1140924421) (lf 8855234388183685070992) (lf 59930162274341) (lf 11275583528)) (node (lf 100615985488007) (lf 8389140541) (lf 68726792429645) (lf 12080472116)) (node (lf 125906229469349) (lf 6778626117) (lf 16712114357) (lf 16108052592)) (node (lf 1053944579064430754) (lf 7583965261) (lf 3211529) (lf 1053944579064430754))) (node (node (lf 96217938911367) (lf 29140413874196) (lf 56631493189671) (lf 12080021539)) (node (lf 119859250946194) (lf 35738356211759) (lf 7584211047) (lf 116561118134336)) (node (lf 56628540203047) (lf 1468229558381068294) (lf 17249018101) (lf 56628540203047)) (node (lf 15906218149) (lf 1744981) (lf 3309867) (lf 15906218149))))) (node (node (node (node (lf 1106053) (lf 4228259887) (lf 50583239802900) (lf 3350935)) (node (lf 26940249612297) (lf 1098981675319574692) (lf 60480052314150) (lf 12886237248)) (node (lf 6241624097) (lf 106115691405495) (lf 132507192058063) (lf 15772155968)) (node (lf 96218610196615) (lf 5436399685) (lf 1024123) (lf 96218610196615))) (node (node (lf 9463472261) (lf 8781505959783715618958) (lf 1126020867820241050) (lf 3309933)) (node (lf 5704425491) (lf 9076653868811560468630) (lf 136905372803303) (lf 1925283)) (node (lf 10805829777) (lf 35738289045536) (lf 9445818464107209818288) (lf 16912449603)) (node (lf 216195324652584968) (lf 1053962173398220994) (lf 9445872513900345131196) (lf 216195324652584968))) (node (node (lf 11208302727) (lf 106114751783057) (lf 761937) (lf 13087408144)) (node (lf 10671546515) (lf 35738222026805) (lf 1941739) (lf 15771959336)) (node (lf 55528894308389) (lf 1597507) (lf 2023635) (lf 16913186940)) (node (lf 483373) (lf 14832738445) (lf 141304157569216) (lf 483373))) (node (node (lf 11342520455) (lf 3959873587) (lf 130307497681061) (lf 14228373588)) (node (lf 1319063) (lf 106115557187765) (lf 110016824881924623630434348) (lf 13087719478)) (node (lf 125906229436549) (lf 55531042021381) (lf 16443547829) (lf 138554572243056)) (node (lf 7315267629) (lf 7583965201) (lf 3326231) (lf 7315267629)))) (node (node (node (lf 1204359) (lf 7449468967) (lf 14832804037) (lf 3342663)) (node (lf 7674638256168252850316) (lf 1098981675319459988) (lf 128108608413863) (lf 1597603)) (node (lf 414364153214615564) (lf 106115691307167) (lf 1974385) (lf 14227767363)) (node (lf 127004935774343) (lf 5369282568) (lf 16980598971) (lf 127004935774343))) (node (node (lf 11074117765) (lf 62126769446959) (lf 761941) (lf 3285391)) (node (lf 5704687637) (lf 8254890043) (lf 132506789388457) (lf 16912449571)) (node (lf 1335331) (lf 106115691323553) (lf 1007667) (lf 126458065109076)) (node (lf 97318121824421) (lf 7315529805) (lf 9445872510601273245884) (lf 97318121824421))) (node (node (lf 11208417415) (lf 106114751766673) (lf 1859683) (lf 126453501706256)) (node (lf 12282224791) (lf 68723570860085) (lf 1941613) (lf 105565196386356)) (node (lf 88253503491431971867082756) (lf 811075) (lf 2056371) (lf 131956697071716)) (node (lf 1532077) (lf 16040730831) (lf 3195139) (lf 1532077))) (node (node (lf 756683911430455428) (lf 12148170899) (lf 9003074085041039229092) (lf 1294443)) (node (lf 1319049) (lf 139101174472885) (lf 132507057823917) (lf 126456051843126)) (node (lf 1368103) (lf 125908377182341) (lf 16712130743) (lf 1368103)) (node (lf 7315365933) (lf 5704933395) (lf 3309861) (lf 7315365933)))) (node (node (node (lf 1597587) (lf 11879702695) (lf 1108003719927611542) (lf 3260747)) (node (lf 1543675923) (lf 30239925518358) (lf 9076870068535266394278) (lf 1753251)) (node (lf 855771900802187406) (lf 864796144299262110) (lf 62129789599792) (lf 15302418532)) (node (lf 8486285992611741450374) (lf 1679555) (lf 68727664902236) (lf 8486285992611741450374))) (node (node (lf 13221798021) (lf 62126769446957) (lf 68725718556749) (lf 3219847)) (node (lf 117110136283283) (lf 12819341499) (lf 1117020816129425576) (lf 105564391079976)) (node (lf 811043) (lf 141300197728417) (lf 67076786634802) (lf 136353669906516)) (node (lf 128104447385737) (lf 3984911095072614285324) (lf 909375) (lf 128104447385737))) (node (node (lf 22541129293831) (lf 132503030800529) (lf 8634112179769926238370) (lf 138548129792016)) (node (lf 14429905047) (lf 68723839311925) (lf 68727060930637) (lf 14362771508)) (node (lf 95119098552453) (lf 1859779) (lf 9224480056518695862450) (lf 131956831289446)) (node (lf 1925295) (lf 1712209) (lf 3293443) (lf 1925295))) (node (node (lf 96216999387271) (lf 33538661720085) (lf 9003074085041038983332) (lf 16912728188)) (node (lf 120407194820755) (lf 1564735) (lf 9298240007368015970476) (lf 136351656640566)) (node (lf 30239321546759) (lf 1026937276495052932) (lf 1117028512710705334) (lf 30239321546759)) (node (lf 15906250925) (lf 14698602707) (lf 3162411) (lf 15906250925)))) (node (node (node (lf 4630585349) (lf 16040452263) (lf 16644751572) (lf 3318163)) (node (lf 14161207443) (lf 1107989974220161190) (lf 9076870067985174806694) (lf 15436374118)) (node (lf 4362346513) (lf 292768064666468384) (lf 141303419314353) (lf 1925315)) (node (lf 22542605918217) (lf 1794255) (lf 141304224768237) (lf 22542605918217))) (node (node (lf 4764803079) (lf 91880723694654925561987088) (lf 121510666338508) (lf 92368640737296)) (node (lf 117110136283269) (lf 16845889723) (lf 893035) (lf 14362673192)) (node (lf 1859747) (lf 1153027620231151776) (lf 2007251) (lf 1753195)) (node (lf 1044928033423917192) (lf 14832738501) (lf 141304224686273) (lf 1044928033423917192))) (node (node (lf 2751537157) (lf 8855301943827497320592) (lf 59380406698052) (lf 12080889908)) (node (lf 118208171532423) (lf 4094074925) (lf 68726792429613) (lf 15772057652)) (node (lf 125905424130181) (lf 6778691653) (lf 16980549861) (lf 16643981419)) (node (lf 1417261) (lf 5436448785) (lf 3162391) (lf 1417261))) (node (node (lf 113810124955783) (lf 270245118056103956) (lf 61029808136231) (lf 12080930868)) (node (lf 2214813717) (lf 4362592311) (lf 62129856897071) (lf 14362869824)) (node (lf 56628540137479) (lf 127008023109831) (lf 16712114409) (lf 56628540137479)) (node (lf 15906349229) (lf 51132995625029) (lf 3326251) (lf 15906349229))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa7614e85490549 0xa161428541051d 0x1012152c26b0541 0x16aa3b5c5970a5a) (w 0x11da2d5c5af0a76 0xa4a238c4710a7a 0x5440e5830502e2 0x17342e985eb0bf6)) (q (w 0x11de00285cb0ba2 0x16be2a48553092d 0xa523b6c4fd0b71 0x98c14a476f8a5e) (w 0x2cc05c80188ee3 0x1dd62c3859a8ee7 0x1dde06380cd0031 0x1de6139827101f9))) (q (q (w 0x1b8437184eb0db1 0x15742b187688ef7 0x1dfe2a185a48efb 0xc26184830f03b9) (w 0x118a3c0c6370c25 0x13ac23647838a62 0x1e1e2ba82a08f0b 0x16e23c4c01b04f9)) (q (w 0x1524144478b8b0e 0x1e3e2f080c48f1b 0x9f23c8c24b03b9 0x7400d879384c6) (w 0x8441068292803b 0x84617f8326841b 0x1e5621484cf0b59 0x1e5e2ae85590dc5)))) (q (q (q (w 0x18623ccc4eb0b55 0x72c1c985fd0c3e 0x1e760c582a28f37 0x2dc3cfc26f0511) (w 0x1e8e12a833c8f43 0x1e962b182ef0b51 0x17fe0e585db0bfd 0x1e9e186818b0539)) (q (w 0x118a3d4c2730541 0x163c0ee47ab8a66 0x1ebe121824b0f5b 0x179a2f1c6330bc5) (w 0x7cc0ee45e78bb6 0x1ab439280188f63 0x6342b9849c8e4b 0x1ed60c2829c8f67))) (q (q (w 0x6fa3dbc2550385 0x16aa3dcc1390276 0x155415147bb899e 0x163421347bd8a8e) (w 0x17f62fe81ca8f7f 0x14323e0c4fd0a2d 0x5540e147c387a2 0x199400c47c58496)) (q (w 0x35406586658cb6 0x1ddc33447c781a2 0x1dde3e386970e2a 0x1a0c3e3c5750545) (w 0xc8a3e4c13b027a 0x98c13d47cb85fe 0xbfc11d83268f9b 0x16623e7c5bb0e86))))) (q (q (q (q (w 0x13e429247d18b0e 0x1f4e17f829289f3 0x16442ab47d584c6 0x1f5e29a827a8b23) (w 0x14141c987810c59 0x1f661ac838a8f03 0x17ec3edc6330ba1 0x7f427b47dd800a)) (q (w 0x70a3efc46d08e6 0x1f8627b81f703fa 0x10423f1c2f303b9 0xbac3f147e58852) (w 0x18523f3c2890fc7 0x1f6e1c980050fb6 0x10123f4c26304f1 0x10bc22647eb86be))) (q (q (w 0x1fbe29982928fdb 0x118a3f8c2630525 0x176c2ec47f3828e 0x176e13780a08bb3) (w 0x10143fac53108bd 0xc440fc81dc8fef 0x9ac152828b0512 0x1fee13885568ff3)) (q (w 0x7723fec1470349 0x161c2cb47ff84e2 0x200e2c685569003 0x201621780af080d) (w 0x1c02403c14708c9 0xf84226480986be 0x203611d81aa9017 0x12407c55d0b05)))) (q (q (q (w 0x11b22e8c5d30ba2 0x14d420345d38ab6 0x166a409c27d1023 0x205e2c3881585c2) (w 0xd7c1c64819885a 0x16461fb85909037 0x1bb240ec35f0db1 0x1ffc150481f86be)) (q (w 0xa1a3ffc13b0322 0x9bc00c482184d6 0x20960c481dc9047 0xcec413c2f70b71) (w 0xe3a288c2290a22 0x1f740e5482987c2 0x20ae0b188208fbb 0x72a416c3e10715))) (q (q (w 0x14b42cb45fb8bf6 0x18541c9482f880e 0x20c617381dc8c2b 0xa3c144815b1045) (w 0x20ce296859a9047 0xd7c1c54835880a 0x20e6217840a906f 0xa2241dc0330511)) (q (w 0x13d4237483d83f2 0x21062158404907f 0x172e2e685cb0009 0x28c2e6c42f080d) (w 0x211613182969087 0x1fee0ee859f0ff5 0x208a423c3e10e85 0x156409d81890fc6)))))) (q (q (q (q (q (w 0x65413587e69093 0xdbc23947e78276 0x213621a87749097 0x642e3816709f1) (w 0x160c144828504de 0x110c20844f98aba 0x9ec297859a8887 0x211e1bf88468b8f)) (q (w 0x1f3a427c41b0dad 0x1843258091023a 0x1d0c375880d00aa 0x1bfc2dd841b0d7e) (w 0x21243f382170322 0xf341d0816f0b7a 0x1dcc20d838307a6 0x1d1c1a980530276))) (q (q (w 0x160c3cb841b109e 0x1e5e3cb848f0ad6 0x2323e7c5590e8d 0x106c3a347e780d2) (w 0x20fc1fd87fa9093 0xdcc01b800908de 0xfec2ab437186e2 0x7740b482710012)) (q (w 0x11b4239859f09ea 0x211c41b873a8013 0x16ec1b8800906f2 0x64413a813b1092) (w 0xe0c2be839f072a 0x124420d805306a6 0x123c2b58797031a 0x8ec3fe872c8b3f)))) (q (q (q (w 0xdc439a86fd0012 0x1ce435e85bb0b7a 0xe541cf857d0b3e 0x4ec0b7841b0706) (w 0x64413a805306a6 0x123c2488797031a 0x106c3e740098ad6 0x123c2b580090b06)) (q (w 0xe8420d83828013 0x14c1a9841d0012 0x22c1de83e88013 0x1b404843718122) (w 0x5bc3ea86ea8b3f 0x2620d80090f2e 0x242c185bd0dfd 0x212420d848f0ad6))) (q (q (w 0xa5a004c41b0f9e 0x2bc13d47978186 0x165a3fdc2e10f9f 0x10b440a484789a2) (w 0x205600485870012 0x1caa428c41d0e65 0x2054429c41d0836 0xb0c1608556902b)) (q (w 0xb0e02a80f08583 0x205442748558186 0xcb44118194902b 0xd4c09d821b061a) (w 0xb0407e485780a6 0x45c08c80c707f6 0x1dcc334812910ae 0x15741a980530276))))) (q (q (q (q (w 0xfee17688308583 0x107424882c10dfd 0x20541c183d3073e 0x14c20d83530ad6) (w 0x58410b84f88583 0x9bc1358019032a 0x4ec41182850512 0x95c2cf44918aba)) (q (w 0x167e216877489f3 0xc6c24882c510a6 0xe841ca83cd0582 0x106c40a87730706) (w 0x14c1a9856b0276 0x242ca8493091e 0x167c17086d68583 0x203c20e841b0e56))) (q (q (w 0xb04004848f0ad6 0x11cc1e0846e8013 0x124606782a08583 0x1182249c4390b35) (w 0xfea3b9c27d0a66 0x20561a1833f048e 0x169c2a781f3050d 0x10e4203482383ee)) (q (w 0x7340e783169063 0x2166111831890af 0x20ee135883b1041 0xfea42dc52b0b2d) (w 0x11d242ec2ef0ec6 0x1144241485f86b2 0x9b40b5828690c3 0x14c1514863839e)))) (q (q (q (w 0xf44285486580a2 0x21a6281879a90cf 0x120a435c455092d 0x13f4240486d89fa) (w 0x21c627e851490df 0xc22240c52b0901 0x21ce19f834504a2 0x16623e4c0d70f91)) (q (w 0xde424f487589a2 0xd0a43cc4fb10ef 0xfec184887b842e 0x93c184487d85da) (w 0x89a43fc33f068a 0x21f4184824700f2 0x89e43f82ed07f6 0x77243ec54f0511))) (q (q (w 0xd14183830b04a2 0x64414f4881867e 0x221618381dc9107 0xa6014802b0509) (w 0x1cba443c4eb0b4d 0x1ec2444c73509fa 0xa3c13687b18432 0xa1a147c3450512)) (q (w 0xe42445c53d0aa6 0x154c145488d87ca 0x15c424f453d8a7a 0x17662ec8004911f) (w 0x115425085710935 0x224e0fb84749123 0x19c244ac0610721 0x64c1514897819e))))))) (q (q (q (q (q (q (w 0x226e03c81189133 0xa2a44ec2b7062d 0xa7a44fc56702ce 0x86c15148a1843e) (w 0x1f02451c26b054a 0x15cc44147c187ca 0x22962b982a49107 0x227615288a31139)) (q (w 0x167a41ec83d0515 0x87408c48a785ba 0xa72454c313053a 0x114424248ab842e) (w 0x22be0b18286915b 0xa2445187f91139 0x8f439a489d84d6 0x12c04548b18c92))) (q (q (w 0xa443e448b3808e 0xbc417481dc916b 0x7340ea82f4916f 0x22e622a849485eb) (w 0x22ae18588ab0685 0x1be245dc30d0539 0xb743ac48bd85ba 0x22fe2a584748eb3)) (q (w 0x131c2d348c18b4a 0xcfc144828f0a9e 0xd7c3a9428f85de 0xbc0fd816a9187) (w 0x13342c948c58272 0x1436264850c8b27 0x115a1c2c3530709 0xd4c1c1445786ae)))) (q (q (q (w 0xdce1a883728707 0xdda1bac35106e9 0x4ec0ca437786a2 0x66609d8198832b) (w 0x142a0cbc13b032d 0x131c27b450b8992 0x5ae09c816a89ef 0x5b20b4c13902d1)) (q (w 0x13243e1416d8272 0x231e2b7880e8f87 0x219a3d8c1390f61 0x12fc27048678992) (w 0x13a625f84e889c3 0x1392273c4bf09cd 0x12fc27144e5897e 0x606099818089c7))) (q (q (w 0xfc20c1c1330305 0xd241b443f1869a 0xd2e1a5837c86d3 0x14120a7c131029d) (w 0x130c229437d8982 0x546098815088a7 0x1e9a0a9c13102a5 0x157c41f450581ba)) (q (w 0x12462b784908f4f 0x230241fc5651095 0xbcc411484b8abe 0x1ffe2b987fe9047) (w 0x218a3f0c4c70fc1 0x4ac43f486383b2 0x21a6260886890ff 0x1fe2113c12b044d))))) (q (q (q (q (w 0x4c423b47f99146 0x175e2eb800488ef 0x122e7c5cf0009 0x17dc0e540058baa) (w 0x72e2fc81ca8bab 0xe4a2fbc6110725 0x185c1c945f98c26 0x184e30c83928c23)) (q (w 0xfc21c9c61b0725 0x188422943f18c3a 0x114e31184528c2f 0x18aa2efc6350bbd) (w 0x18d42ea46198c6a 0x17de31a85f68bab 0x72a2e7c6370b9d 0x18dc2fc41cb8c6e))) (q (q (w 0x17b631985ec8bf3 0x1832304c6330c11 0x18cc30b460d8c66 0x1631780048c2f) (w 0x175a308c62f0c21 0x187c30945d78c3e 0x17c630385f08c27 0x622fac6070be9)) (q (w 0xe7400c46078e3e 0xd561aa8018873b 0x621a8c3510031 0x1c7400c461b8d16) (w 0xd1e1a380188c3b 0x621a9c3530031 0xe5c00c435786ae 0xe8e1d18018872f)))) (q (q (q (w 0x6230fc6bb0031 0x1c4400c46218e2e 0x18ae37d80188c47 0x62317c7290031) (w 0x1c5400c46338e42 0x18de37380188c6b 0x62345c7190031 0x191c00c46bb8da6)) (q (w 0x5e00b83a68033 0xe9a323c68f074d 0x4c1d3400d801a 0xe9e35386468027) (w 0x115a303c6a70c0d 0x4bc30d4457827e 0x1876352861c8c37 0xd5a1a3c68d068d))) (q (q (w 0x157441d4357827e 0x114e09b84528c8f 0x187a30bc1370c2d 0x1a6c310461f8cf6) (w 0x188e34986228c43 0x18ba315c6870c55 0x1aac319462f8d62 0x18d634b86348c67)) (q (w 0x1a2a31bc6830c6d 0x19fc35d46838d3e 0x6631e80188d17 0xa7231ec5631045) (w 0x51c3b9468f8ffe 0x51c3d582788d4f 0x20f4015816a8d77 0x1840d646d38516)))))) (q (q (q (q (q (w 0x1bee2b9849a8dcf 0x86412f4711831a 0x574137828a84bf 0x1c5e16a83288e2b) (w 0x1c6637084fd0db5 0x1c76135815b0515 0x9e238fc3e50a31 0x93c4424721828e)) (q (w 0x1ca61a2833f048e 0xa8a3b9c30b0685 0x1eae2ba80e31166 0x127c3ffc4fb0b71) (w 0x22a411c54b0b0a 0xa1a110c2190442 0x218c136883b8066 0x216e42d846090c7))) (q (q (w 0xe423edc3ef0fb5 0x504231488587c2 0x10140518531050a 0x7dc3d648b38816) (w 0x1f720fbc5ab0b52 0x5aa0bac17502f6 0xa1c144803303fa 0xce2d585a90a9e)) (q (w 0x7f613688630511 0x1eb6127824703b9 0x114427e81790905 0x23061ee839290c7) (w 0x144a464c54f0b59 0x5e443048cb89a6 0x11343ca8518919b 0x233e11d83288f2b)))) (q (q (q (w 0x234625f84c10a29 0x234e09981310349 0x2356309862709d1 0x9ac070830d0541) (w 0x10a43dd48d78aea 0x23660bc84848f77 0x18aa437c45110dd 0x236e0068013002e)) (q (w 0x113246ec52f0525 0x1a6246fc42f07ba 0x2386098813708c2 0x165a43ac58710e9) (w 0x16242cd48e3898a 0x2002168c2d111cb 0x8242dc48e789a2 0xd2420248e9840e))) (q (q (w 0x189427348eb869a 0x23a2476c4bf0bee 0x2376103820511ba 0x23be12085d50c01) (w 0xa22478c1e709cd 0xdf42dc48f384d6 0x23de299848491eb 0x238a47cc2070525)) (q (w 0x4c40d448e3897e 0x78c2ce48fb8266 0x239616588e491fb 0x218247fc0430909) (w 0x1182480c209040a 0xd943ed490388a2 0x241647584070816 0x241e2b182ef11e5))))) (q (q (q (q (w 0x117a47fc04111fd 0xd2c1c7490988a2 0x23c42ff86289217 0xed422f48f1897e) (w 0x243e2b48738921b 0x6a2488c03706a1 0x4c31049138042 0x23f248ac00d002e)) (q (w 0x158c48748fd83ce 0x245e2ba82a4921f 0x217617786b110b9 0x236a488c1391221) (w 0xb143ba48db8e0e 0xeac1d787f69233 0x24762c585b89237 0x1daa48fc0f5021d))) (q (q (w 0x1392490c3ab075e 0x7bc272c6130c4e 0x18c6318837c9247 0x24961a5860d0c29) (w 0x249e11582310bf9 0x5c00680130c69 0x10bc39b49298e82 0x24b62c785a69257)) (q (w 0x7743f184f10b4d 0x10d416e859a925f 0x205411183fa9263 0x89e095887f044e) (w 0x946128824903b9 0x21fe09e8139050d 0xd2a499c3e30c91 0xde420b49358c16)))) (q (q (q (w 0x1be249cc0c3126f 0xb1441a493b885a 0x1fda49fc8b3127b 0x19224a0c42d09a2) (w 0x1a4c3998667044e 0x4f440183a69287 0x6524a2c35706a6 0x251e24d8495043e)) (q (w 0xa2222bc4cb08ad 0x13f4336483b9076 0xf3e1e7850a9293 0x1c3a2f8c5f1029d) (w 0x5f414948eb91d6 0xa5a4a6c2fd1297 0xde41c5494f82fe 0x6061bd818092a3))) (q (q (w 0x9e0488027011d 0x53a047c185053d 0xf441c2495383d6 0xe64220448b8916) (w 0x13f42894441888a 0x25562688514888b 0x1692147c563051d 0x9443b945a589d6)) (q (w 0x220644082e9116e 0x226249fc35f127d 0xae407e48998ae6 0x205e21a881692af) (w 0x1132440c5bf1101 0x14f4239495987ce 0xa2c41e816a92b7 0x93e127833a92bb)))))))) (q (q (q (q (q (q (q (w 0x11ba4afc5690511 0x160a4b0c4ef02c6 0x129c2c149638ad6 0x2424b49658ad6) (w 0x11542374009892a 0x25a6256858292cf 0x174e25184550ba5 0x65403c82170115)) (q (w 0x228611188a092d7 0x149a4b4c5bb12d1 0x14624b6c4cf07ae 0x1154004496f87c2) (w 0x160a4b8c56b0946 0x25a24b9c56b0946 0x1dfe2ad84eb0efe 0x118a4bac5ed0c29))) (q (q (w 0x1eb419d497786be 0xc3432e49798256 0x46e07e811a92f7 0x102a3fac7f50811) (w 0x23f4194497d86be 0x4d4149497f85b6 0xbfc14a49818266 0x261613185369307)) (q (w 0x4624c3c2dd0ee9 0xd342044989844a 0x21324c5c0af0692 0x10bc475498d858a) (w 0x48c3e548eb8e1e 0xa124c8c2d5131f 0x6bc24b499382ba 0x265e2b38714932b)))) (q (q (q (w 0x3c24ccc2f10b4d 0xc9a4cdc12700da 0x1574144499d8472 0x268617f876c933f) (w 0x105a4d1c42f0fd5 0x13ac23740df81be 0x269e1b98472934b 0xcea4d4c2d504f5)) (q (w 0x47c19349ab8612 0x16962af85a4823f 0x2cc13783f90141 0x86c1a149ad8196) (w 0x13ac49649af837a 0x26c622a8472925b 0xc82443c55f110d 0x98c4c149b385fe))) (q (q (w 0x26d61f285169307 0x145a4dbc1ff09ed 0x50423849b98476 0x26f609187169377) (w 0x23aa4dfc1230645 0x25a2475c7130832 0xb542ce49698ab6 0x270e09283289383)) (q (w 0xa9a3c2c55f0f09 0x16ec2c149c58aea 0x63415149c78ab2 0x2f42b4828a9393) (w 0x241e05e89069397 0xa2a4e6c4a7138d 0xa2a4e7c26b0ace 0x27462b3815d0166))))) (q (q (q (q (w 0x273a4e9c1fb02d1 0x2e431149cf82ba 0x9b414349d58166 0x90c3c849d782ba) (w 0x62412281c08f23 0x276e2b9829e93b3 0x125c24c85710705 0x277e1da839293bb)) (q (w 0x278618183050f35 0x1c424f1c03702d1 0x2c42ec49e588aa 0x10b441a49e78152) (w 0xfd405b85da906b 0x27a615e80fc816f 0x44a4f5c2b703b9 0x16f414749e993d2))) (q (q (w 0x20c1bf841693db 0x279625289e493df 0x1a524f8c12701e1 0x1c5430d49f38836) (w 0x227a38ac06700d6 0x32430d889f8172 0x1a524fac26b01a6 0xc2c04749f781ae)) (q (w 0x1a6426888e0811f 0xfec45781dc91c3 0x27d415288a3060e 0x9ac351812f11c2) (w 0x22bc4c38684915f 0x21b6436869c915f 0x12842578865032d 0x10b445786a9082e)))) (q (q (q (w 0x1a542ba88a30546 0x161c29b83ed04d6 0x27d42b38135026e 0x10442148774915f) (w 0xa2423588e1858a 0x22bc34880bd1396 0x14dc1f6826b0ace 0x11ae09a81370b0e)) (q (w 0x15a405e88e10511 0x23861af8690915f 0x1a642318359115e 0x4d429b83ed08d6) (w 0x161c13581370262 0x2e40c5861a88d7 0x27d44e789d10546 0x4c44bb48af84d6))) (q (q (w 0x106434a4987826e 0x1a644c389cf8d22 0x38415149f9895e 0x15cc0c686590d2a) (w 0x5744e549fb896a 0x9ac4fc89f313f6 0x1a64252886c93e7 0x1aa44f98691130e)) (q (w 0x27ce09b813313f2 0x15d444e80a31071 0x1a7424283890d2a 0x1a8c09789f50942) (w 0x11ac3578563026e 0x4c409981a90636 0x19e4469823b0d52 0x261c34c446b93e6)))))) (q (q (q (q (q (w 0x235c32c446b88d6 0x273c23586850d2a 0x4dc099886c88d7 0x21b62ba86949073) (w 0xa140e181f513d5 0x1a8c097815b00d6 0x261e21c893e83eb 0xa2c34885630d5e)) (q (w 0x22bc34c826b1396 0x14fc05048af90da 0x77418382bd113a 0x7d430d88af02aa) (w 0x228c23586a3025e 0x27dc151818b054a 0x186a050c86d04d6 0x2840fac0b30172))) (q (q (w 0x21b44fb82a30316 0x134442d40a184d6 0x186e0c8886a88d7 0x10bc1c4c3890815) (w 0x64c348869d090a 0x4dc05181f5017a 0x19e409881330352 0x21ae13582a30142)) (q (w 0xb7414485630d5d 0x4b43428323058a 0x18431d48af823a 0xbdc43580f1115e) (w 0x6a402a826b054a 0x28433c81310266 0x1f4a050c9f710da 0xa2a435c1350266)))) (q (q (q (w 0x4a419f486d8aaa 0x273e4358684915f 0xcf44f5c2f71301 0x1a8c09789d70f22) (w 0xbbc05086810ac6 0xcf43d785a693e7 0x260423082f7099e 0x1a8c09789f30d32)) (q (w 0x1a042b181370262 0xcf23d7c2ef0142 0x260446982f70452 0x1a0417787af0cf2) (w 0x28434089cf0142 0x273e1d9838a8f5f 0x27ce050886b0d01 0x26021f8c61107e1))) (q (q (w 0x27d605086810b6e 0x94c28b83e70c75 0x234c33c49f78452 0x1a02469c22913ee) (w 0x14da4f5c0a113d6 0x16d421783b507e2 0xf9c4c08513089a 0xcec08e812b0c76)) (q (w 0x27d432c88d313d6 0x1a1417785bf0d52 0x4dc001813510d6 0x28434086a10d12) (w 0xf041b940038f5e 0x6fc0c483fa8257 0x12944c9815d0e2a 0x10b449f86990ace))))) (q (q (q (q (w 0x1a8c09784190d22 0x27cc34280030d5e 0x18ea1f8c38103ea 0x15403080f1025a) (w 0x4cc14b88fb0186 0x1a044f98685026a 0xfc433c85b58142 0x105a1f8c38103ea)) (q (w 0x4d409982970186 0x15c41f880a10d02 0x7d60fa87148143 0xa2c2da815d0cf1) (w 0x24fc34c88310146 0x1a4400186af0872 0x14fc2aa83ed07e6 0xf8c22640a18142))) (q (q (w 0x286050869487e3 0x275a31dc1291355 0x20e232cc56705ce 0x19c0fa46818142) (w 0x1aa425781c30ace 0x57432c87910d02 0x27cc34286a3025e 0x1a4421c8388825f)) (q (w 0x12142da80a3017a 0x1abc09b813311f6 0x1a7409786790006 0x106447040038142) (w 0x1a6409b813108c6 0xe0a001c6950006 0x3c2050c49707a2 0x4d413e412f80ce)))) (q (q (q (w 0x4c6001867d0262 0x186a099c56f0b05 0xb143dd41358ae6 0x7d601b8372826f) (w 0x1a5420c80af0d21 0xe09880030cfa 0x185a098c34f08a5 0x2f44ea434f869e)) (q (w 0x262b580088713 0x1dfa229c55f1259 0x12a44ec45b58b76 0x186e25f89de8c2f) (w 0x1e3233cc56713ad 0x12fc46a467d8a72 0xce2b180328d03 0x27ba342c243135d))) (q (q (w 0x150c41146898ae2 0x1a562b1892e8d23 0x126624c85450939 0x246a24ec26f13a1) (w 0x10dc4904699875a 0x1a860a387928d3b 0x1fca351c42b0725 0x4dc40346a988a2)) (q (w 0x1f7209bc6bb0fd6 0x81c155809711fe 0xa5c0d2827d04f2 0xc0bc82630fe2) (w 0x6940f182788d5f 0x1e240bc82630d5e 0x233426088eb04c6 0x1abe22881790352))))))) (q (q (q (q (q (q (w 0xa5a0a6c14d04f9 0x12cc4e3471582f2 0x1e2622b85568eff 0x7d23c6c41b0dfd) (w 0x11b423783bf877e 0x1a8a3d7c4eb0b6a 0xc3f5840913ce 0x4ce25981328f77)) (q (w 0xab615582ad0525 0x82410387ef0905 0x1b4c03383548fbb 0x1fbe09c85550056) (w 0x101a3f9c74d1229 0x62c0df48238a62 0x1c060483980ce 0x134c22f486b801e))) (q (q (w 0x54a466c53106ba 0x10d41f8415383c2 0x2356094866891a7 0x1d043c848e18832) (w 0x2456426874691f7 0x2486177891b858a 0x6ea496c84d0ec5 0x13241fd8791043e)) (q (w 0x56c4908284925f 0x110a490c0bd0832 0x26061cb83a306a2 0x6ec0df82550969) (w 0x26040278051093e 0x4f42aa826f125e 0x15a4145853d0a92 0x10424d5c2e705de)))) (q (q (q (w 0xe6421189af86ea 0xb9c17785690b26 0x106406686688847 0x19cc21a846a8b27) (w 0x1e22235c6770cd6 0x263442e86170aee 0x324063846b0846 0x10642b485931302)) (q (w 0xa0c0a0813905de 0x248420e80e91356 0x263433b4423817a 0x108c1fa8355019a) (w 0x248405e89ab0272 0x108e07482ef083a 0x260402788fb0375 0x574145813d0aaa))) (q (q (w 0x15a40748423093a 0xbbc20c8921017a 0x2354078442385ce 0x4f42aa898100ce) (w 0x15a424e815d0516 0xbbc20c8921017a 0xfac293446b8846 0xfec1cd83a1098e)) (q (w 0x70c0c78187096a 0x4b419983370376 0x260403380f1125e 0xa2c09e855504de) (w 0x107449080bd0ad2 0x24b22bbc2e705de 0x3c22c9c2ef058a 0x185e05e842311c2))))) (q (q (q (q (w 0x3ec1cc8425135d 0x3ee2b483f5016e 0x2f42b487ef1301 0xdd422147898272) (w 0xf841f1865286eb 0x170a329c44d0887 0x262429247ef85de 0xf141dd87ef11c3)) (q (w 0x23842e147ef8686 0x1fbc20883c10772 0x3dc184834306ea 0x1e241fa80b701f6) (w 0x185c07781b700ce 0x4e42c983fb0f22 0xb9c211846b0aee 0x2f42b482ed05de))) (q (q (w 0x19a205bc41d1242 0x10640eb82430c76 0xa140aa856910fe 0x77207dc0bd016e) (w 0x9b443f80fb0e82 0x2dc14281550512 0x2de20c8569017a 0x3ee3ae84d10e3d)) (q (w 0xc2c0c280e70539 0xdd60908638836f 0x108e2a085391391 0x118c22f81eb09cd) (w 0x5c00c446b8a62 0x139e3288013001a 0x15de102820f0a2d 0x216c3538403100d)))) (q (q (q (w 0x1a022c9c14709a2 0x185e289851703ce 0xa5414980410189 0x1c7e3b785b88d4f) (w 0x5d23c4c00310d1 0xc2e541758006 0x1600180048b97 0x1f6a2e7c0030b9d)) (q (w 0xc2ec47db8006 0x174600185d08bb3 0x17f22ebc0030bad 0xc2ff45fd8006) (w 0x17ee00185fa8bff 0x72a2eac0030ba9 0xc48241cb8006 0x1e6e001879a8fdf))) (q (q (w 0x23ba403c003124d 0xc478485b8006 0xe00189e090d3 0x1d12470c2d70ee9) (w 0xa8a477c41d0832 0x129424b48f18b5e 0x6ea47dc455031a 0xf8c32b490580da)) (q (w 0x143628685249243 0xe4a493c3e10a2d 0xbe4403492d8bb2 0x120a497c3230652) (w 0x10fa4c0c2970a66 0x26262d385ab0b1a 0x20924d5c14704f9 0x35c15048258276)))))) (q (q (q (q (q (w 0x9e22a3c5550a8e 0x1f6c20349af8296 0x1f3a4e3c35b06c2 0xd6c49649d185aa) (w 0x27262b989c893ab 0x2fe2b480bf0821 0x165a4ebc5870ed9 0x134420e87330872)) (q (w 0xe841cd83a50fe6 0x169c3b1858712e6 0x131c266832b0aba 0xcc440784a70eba) (w 0x164c3b149d98ad6 0x15fc3ae86c70b4e 0x243f984a70956 0xe6c26484cd12e2))) (q (q (w 0x132c26383a50742 0x1b7c195833110a2 0x2bc205457f93b2 0x21460ca849e8b27) (w 0x131c266855f0b4d 0x11b40fa846e93b3 0x132c263839b03eb 0x1dd4167879a93bf)) (q (w 0x136438d84bd0a02 0x125a167c42d09ae 0x12ec3fe89e182de 0x169c4ec85390fe6) (w 0x249c28c82cf0ec6 0x1334114875d07c2 0xe941d0839b0992 0xcac19884cb098e)))) (q (q (q (w 0xe422bfc57f0d8e 0x148425087f306be 0x139c1f583e300c2 0x1324363857f04b2) (w 0xe6c1d08331098e 0x1f6c3dd43eb874a 0x146402c805d09a6 0xf8c38d84bd0722)) (q (w 0xb3c3b1405d86be 0x1d34493851913b2 0x139c3ae83e300ba 0x8a41f5825304aa) (w 0xe6c1d0832b0662 0x15cc47d405d874a 0x10b42d58762859f 0x169a1f5c4c70852))) (q (q (w 0x15fe26384cd0ac2 0x1d323ddc0490705 0xd644a849d988e2 0x279e1af859292a3) (w 0x6b24f5c4190e81 0x27ac39949ef828e 0x10342ab405d80ba 0x133413588f30ae6)) (q (w 0xa52206c5690996 0x50413081ad10aa 0x2dc14282890d8e 0x15a41978229017a) (w 0x1b7c20686f305ee 0x2652206c32b00ba 0x215626584c9036a 0x132424b80530929))))) (q (q (q (q (w 0x219424f49958996 0x27ce26584c90326 0x158c05188310ec5 0x14d40a08287050a) (w 0x6cc3638293034a 0x1bcc36f822902de 0x27de1c0874093eb 0x26544f989f5093e)) (q (w 0x1ccc17b84cb0992 0x1fcc4c3876293e7 0x104c2ab85670ac6 0xe841cd84cd0706) (w 0x181a209c4cb074a 0x20ec1448557013a 0x139a4fac4cb099a 0x8a4129825501f6))) (q (q (w 0x3ee1d283a10736 0x132c2648413093d 0x104c07d81948827 0x1d8c39981d70522) (w 0x27d42b387f30ac6 0x1b7c195840d13e6 0xe841cd83a500ba 0x1bcc186867081f7)) (q (w 0x1d0207dc0fb081b 0x3ee07d84138ae2 0xc64494838101bd 0xe841cd81db03ae) (w 0x1b7c1358555074a 0x37e07d854900ba 0x3c442a841510a1 0x75c26480b9050a)))) (q (q (q (w 0x9ac2a480290996 0x9bc06f86070656 0xcbc02e86df01f6 0x27ce1c1849e90a3) (w 0x2e41428855032a 0x9ac06f860710a2 0x1b7c07d854904de 0xe840eb84c900ba)) (q (w 0xc6202ec32b0996 0x3c449480d101ae 0x76c0eb80290172 0x37e1d283a10736) (w 0x139a07dc0d70545 0x1b1c25c82590dce 0x11d40ae846d0282 0x8a449f874d0ace))) (q (q (w 0x131c1d283a10736 0xcc419583eb0996 0x158c2d3485180ba 0x21424fac4c7099a) (w 0x106c20c873306e6 0x1d8c19780df0736 0x1d04198832b13ea 0xcae2bf876281bf)) (q (w 0xcbe06480d30c0d 0x249a2bfc1790fe1 0x15fc206485189fa 0x1036363875505ee) (w 0x1b7c02e875d04aa 0x1f0427349f981be 0x1b7c4fc840d04a6 0xe841cd822901be))))))))) (q (q (q (q (q (q (q (q (w 0x17602e8755074a 0x1fb206fc4fd12a9 0x484226440d8242 0xa7406b89288f83) (w 0x6ac0b781790de6 0x1841d283a10736 0x139c363805d0452 0xe6c1d283a104b2)) (q (w 0x27e626c879a92ab 0x25543ae822910a1 0x2556068867090a3 0x26d24fdc1790355) (w 0xe8412984e70452 0x1d7427e839b074a 0xdca428c85104aa 0x159c1428475006a))) (q (q (w 0x27f626584c70736 0x11c4236853910a9 0x27ba4ffc4cb098e 0xe6c25087f300c2) (w 0x11ba4f7c3a50742 0x125c3a68a018a72 0x6b40b78141028e 0x8a40308a038356)) (q (w 0x1b1c12c84e7098e 0x132c428875504aa 0x13241cd83a1074a 0x131c2648a02940b) (w 0x278c2364a038996 0x131c0e889e388de 0x6bc5004a078996 0xe2c1bc8499092a)))) (q (q (q (w 0x13244ff835907ca 0x21443aa84cb098e 0xe941d0825309ce 0x106439949ff8736) (w 0xde41c188371403 0x1d540c78413092a 0xf9426484cb10a2 0x27fc3f9825309ce)) (q (w 0xe6c1d28a050eba 0x5b40df4a098742 0x12644ee8049000e 0xe8426481d11412) (w 0x27fc42887550996 0x5b6502875d04ea 0x26540ca88970541 0x1d3423785390a82))) (q (q (w 0x5bc0d287fd0282 0x132c36384c703ae 0x3c402889dc93ff 0x132c24c80550742) (w 0x1fcc35080a30992 0x14e42b98a070de6 0x4b450189ff092e 0x28140b686c704ba)) (q (w 0x75c26481d10452 0x132c1d283a10736 0x9d4428875500ba 0x2641a7853682db) (w 0xc1418184770bf6 0xa4c0a1814500b6 0x98c0d281ab052e 0x9644f784e68133))))) (q (q (q (q (w 0xe941d0839b0452 0x20a2350c8510eaa 0x132c264857110ee 0x16cc49348778e82) (w 0x12f43fe82930132 0x1d0204cc2630e36 0x1e4c05180f101a2 0x21443ae8099033e)) (q (w 0x4b433880550452 0x5b436386a104ba 0x1d522d9c1d703a2 0x5b4350875d10ee) (w 0x16ce36385b310a2 0x16cc37988970539 0xcbc3d445b380ba 0x205c3b1432f8c0e))) (q (q (w 0xd444b80f08f53 0x1d343d4855f08ea 0x5040a38055025a 0x1a840d281ab04ba) (w 0x132c26381d703a2 0xcbc114816f0d8e 0x1d542d9848d0326 0xcbe02e816d10a2)) (q (w 0x1bcc35080990eb9 0x1b1c2d9816f065e 0x2660b688510452 0xe2c051845d04f9) (w 0x127c061837901e2 0x132c2648413052e 0x16dc14a432f84c6 0x1e4c05180f10186)))) (q (q (q (w 0x17e42f9448d84c6 0xe4402c85b38306 0x1404197848d08ba 0xf943aa871b097a) (w 0x10a4226432f89a6 0x47419c83330b56 0x6cc0cd84c7065e 0x13443b185170372)) (q (w 0x94c27383e50a32 0x1fcc12a875d0452 0xe940b68099094a 0x21443aa83a10736) (w 0x35c06983828373 0x1bcc2b9829d093e 0x5b404c81b30372 0x17426583a10992))) (q (q (w 0xa9204cc8510eaa 0x1d5402e8573112e 0x5b604c86df10a2 0x6e605980b90c0d) (w 0x22407880b301f9 0x75c08a81190106 0x1741d283a103b6 0xe841c180d10252)) (q (w 0x17404c86de80bb 0x21443aa89f70ce2 0x4b4030865080bb 0x13c02380f10356) (w 0x5bc0d981950d8e 0x75c264849f092a 0x21443aa82290996 0x1b7c05e816d00ba)))))) (q (q (q (q (q (w 0x213442e40838132 0x20c2a48289058a 0x26436f8569017a 0x167c42e408383ae) (w 0x10fc2d64089858a 0x13343b1832f8ac6 0xce626383a50736 0x27f4246c35f0e99)) (q (w 0x50419c84390816 0x6cc3638229034a 0x104c24f816f092a 0x21443aa80830e66) (w 0x28c02e84cb0992 0x75c04480990dbe 0x20c39980990dbe 0x3c419982848107))) (q (q (w 0x1b1c0d281410106 0x6cc0ca804f008e 0x104c24f849502de 0x132404c816d0dbe) (w 0x1d5411484cb03ae 0x2202ec05d10a2 0x2762041c4cb0992 0x266263835906be)) (q (w 0x1b7c13585630515 0x176420480a90146 0xe2c1ec83930fb6 0x50420c87330132) (w 0x6ac0d2805b00be 0x5b61bc871b097a 0x262199c3a10705 0x6941c587330282)))) (q (q (q (w 0x171429083d70832 0x8a4263833302da 0x74412d80830d8e 0x6540b7837900ba) (w 0x132c24b81d7132a 0x19c2041c4130992 0x3c027804b0236 0x12642b98315032a)) (q (w 0xe940ed84c9092a 0x20c02e81d70996 0x20e16e8762809f 0x1f6c2ec80a70811) (w 0x16c02f83d90726 0x1ccc1af838d0716 0x1c6c25e83790832 0x13c250874d0d8e))) (q (q (w 0x75c02e81d104b6 0xb141f588b282db 0xbdc399832106be 0x1b7c13582a11396) (w 0x35c0d28141028e 0x1d3402e87070452 0x13240b6849f02de 0x147c25085730996)) (q (w 0x75c02e81d104b6 0xcaa0b6c6c7009e 0x1d02195c2c505ae 0x14d43e9416d82da) (w 0x127c0b7842f0fd6 0x132c26487410ae2 0x1d340b686f30e0e 0x74412d804f0942))))) (q (q (q (q (w 0x1d32199c1d700ba 0x74412d84a11346 0xfae02781d700ba 0x14c4231819f0fa5) (w 0xe341f5835f0a6a 0x1c1c1af833306f2 0x12843a6816d0de6 0x1740e8825b009e)) (q (w 0x9e2199c6c703ae 0xcae13181470656 0x1bcc38382291365 0x20a1f5c05d02da) (w 0x1b7c1f582c513ea 0x1bcc19987330656 0x147c250874d02da 0x744363825b009e))) (q (q (w 0x13e02e870703ae 0x125c0c682110de5 0x13c11487410ae2 0x17438384cb0992) (w 0xde404c838a8107 0x1d042b88855092a 0x132c26480830896 0xde441b4083809e)) (q (w 0x13243a08571093e 0x1d343ae83e10996 0x20c25284a90366 0x13e02789eb0e66) (w 0x1942041c2d50dbd 0x5b6092875d04ae 0xebc0f7894d0f35 0x21c428b891d0a5e)))) (q (q (q (w 0x1c6c25e84fd0eda 0xbfc02787550452 0xc9c0b6805d0e0e 0x1c1c11482ff1366) (w 0x33c14e416d80ba 0x96e13b840a8423 0xa72195c0d101e1 0x23dc3e9433381c2)) (q (w 0xd7c35443eb82f2 0x1c1c13580828827 0x173c3c7408380ba 0x147e06b829c89cf) (w 0xbfc33883330de5 0xde41f5433385ee 0x1b1c383804f0eaa 0x152414343eb80ba))) (q (q (w 0x14fc14345218a72 0x504290841704c2 0x15fc0d282c50dbe 0x8a41f589b30fa6) (w 0x5e402e870705fe 0x13c3aa816d0d8e 0xc5a0b6c67101a2 0x20c151829f01c2)) (q (w 0x76c0eb83330642 0x15d402e87070452 0x20e3a0816d0de6 0x5b602381b1032d) (w 0x1d8c0d8c42d11c1 0x11d42b3855f0dbe 0x694003814106e6 0x75c0d986c7032e))))))) (q (q (q (q (q (q (w 0x8a426584c70736 0x174383808302de 0x6ce4f58733009e 0x14bc04c814104f1) (w 0x10b416b859b106a 0x159c2af86df0ec6 0x27ac39981b313be 0x1e6a04cc05d0e0e)) (q (w 0x48c19441b389fe 0x174091870683b7 0xc5c2db8326862f 0x17438388610452) (w 0x13c3aa80990e9a 0x1e6a027c08302de 0xc8202ec4d509a6 0x1341c24083858a))) (q (q (w 0xc5e1af84088133 0x117a199c4350899 0x11321f5c46312a6 0x167e1ec83910762) (w 0x1742350c2fb1239 0x16b2354c5fb02ee 0x14042fd47338abe 0x145c0f385128f1f)) (q (w 0x1fce215879a8f53 0x1e6a428c42b0899 0x72c2f94855845e 0xbec2fe45f38306) (w 0x12043b648778602 0x3f4089448189fa 0x225e1f1865081fb 0xa82470c52b0905)))) (q (q (q (w 0x12c0cb85730ef2 0x33c08c8115053a 0x4a41d281d7061a 0x23de08187cc8ef3) (w 0x254e10582130905 0xc843f8819d04f1 0x1a9c00285e48643 0x1d74250874c800b)) (q (w 0xde41c6882906be 0x1d542b8849f092e 0x132c264816f02f2 0x12341c844c98e82) (w 0x194430383e3093a 0x154035806d00ce 0x179617f857e8997 0x10fc17087330ec5))) (q (q (w 0x131c1d2839b099a 0x51c3a68733858a 0x1d760f785188eab 0x6e403980eb0f55) (w 0x13c1cd81d10172 0x22ca027c26b0e82 0x1d3421681d186be 0xa242b185670ec6)) (q (w 0xb1411c8651009e 0xbdc0918323064e 0x1d042ba826b054a 0xd7c3c1404f8d8e) (w 0xe6c266832e8f07 0x1b7c1fe84c7074a 0xe6e26481a8865f 0xcbc3b182dd137d))))) (q (q (q (q (w 0x1b7c02786f305fe 0xb144df432f8e0e 0x1bcc19782ff074b 0x13e38386df009e) (w 0x2012197c1251339 0x13c263c9d10a6a 0x235c338404f8e0e 0x225c22644c98e82)) (q (w 0xcea266c11d025a 0x1e7c30347638252 0x271c20546078372 0x10bc3cfc71b097a) (w 0x3c402a839a912f 0x181c01c88970146 0x159c4fe814102ce 0xff419c89870e9a))) (q (q (w 0x10bc26486f3099a 0x13c36381d70112 0x75e3bc86708113 0x2bc3c9875504f5) (w 0x1b7c0eb86f304c6 0x1b1c1fe804f0112 0x271a027c7411402 0x28c0dc840b0072)) (q (w 0x19c2044c71b097a 0x2241f186511336 0x1c1c091804f089a 0x131c36f4089885e) (w 0x19c2044c7070112 0x28c3cf41d78a0a 0x6e60dc8039085e 0x6e426684cb01e1)))) (q (q (q (w 0x6e6217804f0112 0x84420b818d0709 0x201433883ed061a 0x2243a083a10aea) (w 0xce60dc86df009e 0x9ec20587330919 0x2bc21783fd04c6 0xce20dcc1b90dbe)) (q (w 0x2240dc86f303ae 0x25543a08a01009e 0x2c42e8404f8e82 0x6e60a087928113) (w 0x75e1b2890d0809 0x1d6a19cc47b0a6d 0xbfc2dc43658a26 0x6a40a981aa8737))) (q (q (w 0xe8613385fc82a7 0x126a157c2af0a6d 0x4ec0ee447b8326 0xa8415183070616) (w 0x6c489448d809e 0x13142618536897b 0x12fc40087608993 0x4de1af81368997)) (q (w 0x11de131814308ed 0x11da266c4f508e9 0x184c0984477828e 0x8cc11685fa8c0f) (w 0x2c40a287928ca3 0xa4c15985368ce3 0x1b1e1d985188567 0x1b7e23a802f13a5)))))) (q (q (q (q (q (w 0x1b1e46086c70725 0x1bce09e813b053d 0x1c1e0a182df0501 0x270a38dc4f51191) (w 0x128423647338472 0x1d3627a81688e83 0x157c3a0c4550e81 0x1b6436d877b0dc2)) (q (w 0x77602781dc8eab 0x1a3a184c04f0611 0x13c3fc468f809e 0x1e7e02787de8ef3) (w 0x21ca1fdc04f07f5 0x13c3d847df809e 0x1fe602788b68f63 0x22723f1c04f0fc5))) (q (q (w 0x13c40a4873809e 0x36027800c902b 0x7da394c04f0e51 0x13c3d641f7809e) (w 0x4e02780128f5b 0x1a5200bc04f002d 0x13c1134695809e 0x9460278250844f)) (q (w 0x25e2440c04f1101 0x13c3c84897809e 0x18ee027863a8f23 0x14da027c04f1049) (w 0x99c159482584ce 0xabe13382ae8567 0x209244ec3fb0509 0x8a419d45898b12)))) (q (q (q (w 0x22de006868a904b 0x17f2460c23b0a31 0x159c4ad48c985fa 0x22da486c15d095e) (w 0x11ba45bc0170026 0x244e257815909de 0x6624aac059071d 0x13bc238495b80ce)) (q (w 0x70a4bcc4af02b2 0x187a4cac37300d6 0xd0a4cec00d002e 0x5640e149c78f22) (w 0xcfc183879093a7 0x1e443b949d9868a 0x1dce4ec82e90ff2 0x33403f89e90231))) (q (q (w 0x2766297827880ff 0x17f24d8c4a51361 0x166a4eec2c705a6 0x4e414549d993b2) (w 0x114423149df827a 0x27ae165832293d3 0x26c62b3815d1361 0x27be122824d03b9)) (q (w 0x27d6189831103b9 0x27224d7c2d3135d 0x4c4ce49f784e6 0x27f618381dc933b) (w 0x27fe17e822f064d 0x158c177887d0f49 0x6140c6816c8f4b 0x33c108833b01e2))))) (q (q (q (q (w 0x92c184416d861a 0x27f243ec8af068a 0x19c0dd48af8616 0x12bc29149fd830e) (w 0x280637086d90ef6 0x60a4eac36113a9 0x14042dc4a038bea 0xc4e18987b4940b)) (q (w 0x15cc4f2886711f5 0x1456280851491f7 0x1a7a503c7f9067d 0xe2a504c13d1392) (w 0x98c4e843ad875a 0x12ac050849a93a3 0x20f424688728143 0x23c1fd4a0b84d6))) (q (q (w 0x283e227849a941b 0x702506c26b1419 0xf440ee824d0f76 0x16bc388822310ce) (w 0x9c42a9829d0956 0x258a3ddc56f0546 0x142424b49638956 0xfc609283f09423)) (q (w 0x1a8a509c0670e49 0x12bc2374a039406 0x1e9c0ee4a1589d6 0x85c3f186791116) (w 0x18ba33cc1bf0386 0x11ba50bc06b00ce 0x48c4054a198256 0x125a50ec42f1437)))) (q (q (q (w 0x19e250fc5b909f6 0x4aa33cc15d0f72 0x4ae239846f006a 0x28862a285490516) (w 0x13fe27f817d0905 0x1e7a511c4d713f1 0x19c1ab479f86e6 0x12bc33c8a1500d6)) (q (w 0x148233cc15d093a 0x98c3fd4a1582ba 0x2860c680a0944b 0x662513c86506a5) (w 0x15bc0504a29842e 0x28ae06482a28143 0x12c42c1c55b0b05 0x4e409d81bc945b))) (q (q (w 0xbe617c88c8945f 0xbc41748309138d 0x11ca174c12910fa 0x51423b48c98282) (w 0x11de0a386ae828b 0x22320fbc21903ed 0xf8c44a46af80c2 0x1bce3798a06911b)) (q (w 0xc224e3c34913a9 0x27562d3833d09e2 0x11ca3d7c5590f5d 0x1d362af846d0e9a) (w 0x276a4d2c55f1349 0x1e440e04a0784e2 0x33c4554a318f72 0x14243fc48ab8252)))))))) (q (q (q (q (q (q (q (w 0x114c12845238a46 0x28d627881dc9467 0x259a478c57311e1 0x27d434749678942) (w 0x28e62eb89dc946f 0x20a251dc2650f35 0x8bc4ee482980b6 0x1f411289f2947b)) (q (w 0x9ac44f40818102 0xd361a687da844b 0x1d523edc1e710d1 0x277c3bc47558b2a) (w 0x21a621c88108ef3 0x21f203fc00f00fd 0x14e4510487d8252 0x27ce25f8a22913f))) (q (q (w 0x1eba02ec4bf00b9 0x13040d947af895a 0x20610e80808367 0x1f72439c9df10e5) (w 0xc0c48e47dd82fa 0xd261a486c69443 0x1fa33cc55f0cf1 0x4a40b6407f873e)) (q (w 0xd26468834882db 0x1eba363c56b1399 0x24b23d7c9690a8a 0x28d24e6c3db00be) (w 0x288e2d485ab0b1e 0xa9a51ac2f70afd 0xe3251fc5430a9e 0x7f24e6c38b139a)))) (q (q (q (w 0x1db2520c56305d6 0xd7c22f4a4391c2 0x130e25f84c30e96 0x8be11b822f0bfd) (w 0xa823a5c3b906e5 0x278a522c5450aa6 0x291e22a896703f2 0x23ea07cc0f9084d)) (q (w 0x4ec15144278446 0x6440ee48fb827a 0xc8c51e83269493 0x28da525c877147b) (w 0x46251bc57311f6 0x78428c4a4d80f6 0x7dc1a24a4f83d6 0x28243dd41f7867e))) (q (q (w 0x1c423ddc18d08f2 0x28625580a100a2 0x21da4b1c5bd12c5 0xd4c3884a09846e) (w 0x109c1674a5186ae 0xb2416c85fc884f 0xc8c504832894a7 0xd741ed83b69413)) (q (w 0xb7c2fe43b789a6 0x7144ee4a55859a 0x1b820e2ca4b1412 0x7841944a098952) (w 0x1f32169c2d30502 0x161450f4a4b85aa 0x6b250fc5430a96 0x5c1a84a578472))))) (q (q (q (q (w 0xdbc1b583a70026 0xc8c17d880694b3 0x10f445b48078652 0xf944aa443b8876) (w 0x145c26d878e887b 0x185432883db0a32 0xc140b887f087b7 0x194611d89bc89b7)) (q (w 0x97a3c7c0c913ed 0x292c31b425f90ae 0x26f60358a1292ab 0x1a3a318c5ff0c61) (w 0x2ac2eb49f7915e 0x217a509ca55014a 0x157c4b3485f899e 0x1c8613187209497))) (q (q (w 0x22020a6c0ab0299 0x12845234a5b8252 0x6dc3b94a4789d6 0x29760aa8286836f) (w 0x1e8c4ea83090a9e 0x16923d1c2ef04aa 0x141c2078a590b1a 0x103e27589710ba6)) (q (w 0x174e0a4836308c5 0x28524eac7f91445 0x95c0e04a1585de 0x1d341ca83729447) (w 0x296602681188e9b 0x24ba52fc2490ff1 0x10cc226492f94a6 0xc9a531c3d914c3)))) (q (q (q (w 0x24bc17e822b8456 0x24be0308a5685fb 0x278a115c3010455 0x1e642a582f105de) (w 0x22ea52bc4eb0b4a 0x64c4ed4a65819e 0x21fe43f867e93b7 0x13f4533c1791301)) (q (w 0xc8c11b82f894d3 0xf7453042f98652 0x29ae0e7889694c3 0x2212536c06501e1) (w 0xca21b1c05f06c6 0x1a3a537c2d90462 0x12e2535c30d14d6 0x29c623a847108aa))) (q (q (w 0x6b41ac84cf0282 0x8f403088950a32 0x1adc2df86c894e7 0x23de08388f694eb) (w 0x184c17c89ff14a5 0x49c03c84f885f3 0x4ec482801889f3 0x5400580110272)) (q (w 0x12fc2608364920b 0xe2c00f836886cb 0x298417c401f871e 0x1e8e2df87a293ff) (w 0x281a530c379090d 0xc8a183ca31060e 0x11d2503c2fb0592 0x1802518c16706de)))))) (q (q (q (q (q (w 0x11740d64a778baa 0xf8411d88851182 0x29ee17f86b494f3 0x25020d0c1a10721) (w 0xf841b2494186be 0x51c4bb4a7d8eb6 0x1d8421a84ca94ff 0x296c26387049503)) (q (w 0xa9436e86a514fa 0x46a541c0d70aea 0x19ba542c39f07a6 0x2a0420c87311506) (w 0x1bc426084c5104e 0x22e628388b8904f 0x105a413c8270e7d 0x1f5c2034a8187da))) (q (q (w 0x103e2dd840e8faf 0x1aa2541c2dd131d 0x35c15346a982e2 0x12540298194950f) (w 0x86c43d4195892e 0x20743fa86d890f7 0x4f409f85568feb 0x16ae17885aa9513)) (q (w 0x6aa484c35f1211 0x29220b9c17311d2 0x292622a849f0276 0x1f32545c2df02a1) (w 0x23443ad4a8d815e 0x234617883088eb7 0x9723c3c30d0f0d 0x29ca0eac1cf03aa)))) (q (q (q (w 0x140402e425d87ca 0x17fc31484e887cb 0xf761ee88ca89d3 0x644347822311e1) (w 0xb43f04629839a 0xe541dc850c805b 0x20e40358a508a1b 0x1f863c7818d037e)) (q (w 0x9ac5068a5d115d 0x196425a4839922e 0x6ec0df82550f22 0x4ec09f849a9197) (w 0x29ce20c862294bb 0x125c3ff852b12ee 0x15cc54382f706ae 0x160a547c13d0276))) (q (q (w 0x95451744ad895a 0x2a4627e86828b07 0x223e09f813b111d 0x292a3e4c7c90c6d) (w 0x14ac2e94a4b89d6 0x1ffc48e80970d52 0x1f544c18793135e 0x2a3c31b826305fe)) (q (w 0x440058015028e 0x125c27d86a50d1a 0x174e09d813f0ae2 0x1a4c4bb819f1035) (w 0x14bc29583f30fa6 0xbfc50f87ff1512 0x15c424d8379092e 0x158c3e4813f0276))))) (q (q (q (q (w 0x188430f85d30cfe 0x126c0e988671496 0x4fc31a8571092e 0x2c00a81390276) (w 0x47c00c45d38022 0x1ee4517806d0452 0x47e00a80110016 0xfce1f985611511)) (q (w 0x22d431b82ff023d 0x2c35886350ba6 0x18da08fc011002a 0xbdc54385d385fe) (w 0x2c09e80150f73 0x4ec2b887c98022 0x125c27d878a8fff 0x1ffc09d813f0ae2))) (q (q (w 0x18ac34b869f023e 0x47e00a80110016 0x29ca1d6c3b10759 0x1ffe00880150016) (w 0xf8428c885f0715 0x157c30f86ab0476 0x2c00a84a50942 0x206e09f81390022)) (q (w 0x189c23584470fd5 0xe2c1f086990c26 0x5440d862106be 0x1a9434680110016) (w 0x217e1bc881b8d62 0x18ac42f85871261 0x1a5c34f888f0ffe 0x54008800b023e)))) (q (q (q (w 0x543dc878a8fff 0x4ec008800b027a 0x17e23dcc48909f6 0xd2c1d3860b0752) (w 0x1dbc08d804307aa 0x7640e98637062a 0x2c00a86a50d1a 0x105c1fb88b50022)) (q (w 0x1a4c32d87771036 0x4ec34885b907e6 0x1a7c24487b90d62 0x1ffc27d811f0916) (w 0x4400580150c56 0x76409d87c883b3 0x47c34f84890c56 0x54008800b0ffe))) (q (q (w 0x29cc31a411f8d2e 0x76600880150016 0x2c31b898f0c55 0x21fc16280150022) (w 0x158c45386b0862b 0x19fc0ec862b062a 0x22d400a80110016 0x4400a800b0c6a)) (q (w 0xe9e1fb83a6862b 0x4e42af84eb08e9 0x22d431a43f3827e 0x1226008800b002a) (w 0x98c05480b10009 0x4400589548917 0x5fc2454691802a 0x1a4434682ff0faa))))))) (q (q (q (q (q (q (w 0x18dc0ec862b023e 0x4400583150912 0x2a4044411f802a 0xf8c16183908113) (w 0x5fc1bd8486862b 0x2a41f784068d23 0xb7c1ad879a8edf 0x2bc21787cd0816)) (q (w 0x1a943468303060a 0x541fe80c08f73 0x1752060c2750016 0x5441a685eb055e) (w 0x7a41b0835b06be 0x11f43e6827d062a 0x3c402a83e3071e 0x98c35280190182))) (q (q (w 0x196c094817d02fe 0x440058777023e 0x94c48240c1802a 0x5fc24580c1010a) (w 0x1ee42bf87f10cf6 0x18d4539811f0d1a 0x306008800b002a 0x18da157c3cd0709)) (q (w 0x2c00a80c10912 0x159c43f40c18022 0x261c3ba869b058a 0x272c349867f085a) (w 0xc5633f813d0272 0x1ac223ec833080d 0x21fa18ac0c1062a 0x122633f82ef0ac6)))) (q (q (q (w 0x30608f80c1062a 0xb0609f81390581 0x251218ac31b023d 0x5424f837f074e) (w 0x4fc09d80110016 0x4f42ba8a86874f 0x199209ec6970276 0x5431b813d061a)) (q (w 0xc5434380110016 0xc560608682827b 0x13cc1bc87d908e9 0x1a1e53b823e8cb7) (w 0x2c34dc4190c69 0x24b23dcc011002a 0x25f41f788cd0036 0xfc352868d0fd6))) (q (q (w 0x18841af8391106e 0x1a4c008800b002a 0xd2a3e4c3e10f72 0x10ac30a860d0182) (w 0x20dc1c8803f0f92 0x2c00a862106be 0xf84352868d0022 0xe9a3e4c7b90d26)) (q (w 0x15c41d3c49f0cb6 0x185c27d84fd0d3e 0x10b4358855f0c6a 0x4400580150856) (w 0x1a3409f813b0272 0x11643dc869307c2 0x4e41d3465b8f92 0x2a442af813f0276))))) (q (q (q (q (w 0xf84346861709f6 0x2c31a87c908b2 0xe9e3588011002a 0x6c2e780c11269) (w 0x1014205803f07de 0x1a341d3835b0716 0x1ee434983e10cb6 0xe9c2b88314874f)) (q (w 0x4400a800b0c6a 0xc0c18289f2874f 0x15c434189d71002 0x1a34008800b002a) (w 0x16c4e3838a8fab 0x162430f837907de 0x27cc24b84a5093e 0x281434f834f09f6))) (q (q (w 0x185400189d70b72 0x20042c384d909ae 0x4ec008800b002a 0x1164352868d027e) (w 0xd6c26b876a8b13 0x1a963bb84168d3f 0x18d41d387d50b11 0xf84008800b002a)) (q (w 0x1f243dc8693027a 0x14fc35243a78cb6 0x1f5440084cf08ea 0x1f2409f8139085a) (w 0xde41c883590c6a 0x4f43dc8693071e 0x4400a800b074e 0x223c18a413d87c2)))) (q (q (q (w 0xde409e861709f6 0x1a341c8838f06b6 0x11643dc869307c2 0x2c31a83a70f92) (w 0x122209ec011002a 0x2c18a413f84ea 0x24a18ac0150022 0xe9e1b983c30772)) (q (w 0x11f21dcc4cf1001 0x127c34144398872 0xa6427d84fd02de 0x30c07086370e3e) (w 0xd541a98357082e 0x15d42e9447d827a 0x10de21b869e8b13 0x8dc3cd88df0c45))) (q (q (w 0x14bc4a683270832 0x187427e876d123a 0x1a9211bc123068e 0x1a0a2e9c35506a6) (w 0x15d42b88637046e 0x1a9211bc13d0ba6 0xd541a982370b12 0x28c1614237827a)) (q (w 0x1a8c1ad840b0722 0x79c2fe85ff0c26 0x199409489270a26 0xf84181830509fa) (w 0x15c431186370d06 0x1ddc20b84190aea 0xd541a983470c3a 0xe8c1ce823711b6)))))) (q (q (q (q (q (w 0x142a161c13d072e 0x87e24d8495043e 0x162619f87b10689 0xb14177884d0c5d) (w 0xe8c1ce823711b6 0x199232dc13d072e 0x1a0c2b8868d88fa 0xb0c31789d70d3f)) (q (w 0x16e427e869e8d4b 0x174481469f8586 0x285429086210282 0x1a0c0be81790c3e) (w 0x11f431b85710526 0x236c1a3866511ae 0xb0c352865b046e 0xe5c34f858b0a5e))) (q (q (w 0x5f609e83a3073a 0x1f3420381e90fe5 0xd1c30e848b0f26 0x5fc27f852d123a) (w 0x14ac0be868b0fe2 0x13f42ba86370b72 0x188c16185710d06 0xb0c346417d8832)) (q (w 0xe5c1ce892902fa 0x224a0bec13d0746 0xfc49241f383e6 0x10ac1f08837110a) (w 0x2c40a8423786be 0xb1c132827904f6 0x2cc05c86348163 0x32406986348587)))) (q (q (q (w 0x11f605e895e858f 0x14ae03480650c69 0x196e033806b0c69 0x11444a98901063d) (w 0x1a2e408827e863f 0x1132346c7830809 0x22e234fc3d90862 0x5e442246a586fe)) (q (w 0x12b62e084ac8e3f 0x1236246827103b9 0xca23b6c5751071 0x234a3c1c1ef03ce) (w 0xeac1b447b98242 0x10b434e844c8757 0x1f26115879a8d3b 0x8a41a282c50b31))) (q (q (w 0x37e2c384d101be 0x23c2268c42f1015 0x166620a862910ce 0xd2a3eac8df0c29) (w 0x20dc44287d980b6 0x25d40a947f387c2 0x21c40f089028fff 0xf04016481189aa)) (q (w 0xb60af846f08e6 0x146240dc3e10a25 0x211c36c42338466 0x20e61ca821e9067) (w 0x28ca423c55b12e5 0x1a9242fc2490ff2 0x15d420b46a58ae2 0x106421f487f81c2))))) (q (q (q (q (w 0x223e36b839f0776 0xfa42df84f11311 0x1d52449c4170a72 0x143c23c835906be) (w 0xf5c1f482af0716 0xc243fc889306f2 0x44c08a807500f2 0x197c32086cf01a2)) (q (w 0x113408e81210246 0x1b5c21483d70cfe 0xeec45b8421084a 0x1104447843b0daa) (w 0x253a089c6d70832 0x146c2d442af91fe 0x16fc42f44218b5a 0xe6c43f86cc8877))) (q (q (w 0x16aa28dc52d07da 0xa6c20b45a989ea 0x93c34745ab8aaa 0x1a3e1ad8840849f) (w 0x23b2352c4a10d49 0x21062ca850f0da2 0xd2c0a780c50e29 0x183c2f785e10d9a)) (q (w 0x17642eb85cf10fe 0x8401f83790cbe 0xfbc20583910716 0x10ac34c853507da) (w 0x117c0f5884103ae 0x75e36b86d112ee 0x20740eb85311345 0xfc1a541d78db2)))) (q (q (q (w 0x1e6a22fc38b0722 0x204427f83dd1442 0xa8a1eec4fd08a2 0x13fe2ba827301b6) (w 0xe12232c1e908c9 0x6341388273150a 0x22ec18685050f0e 0x175e0f183268a0b)) (q (w 0xf844eb83dd0c2d 0x1b7436886e10e32 0x88c28543dd8db6 0xc41e183728e2b) (w 0xf2e36f83ca8063 0xa9a36fc06d1445 0x15cc0c881350446 0xade15b88f2854f))) (q (q (w 0x27415b809f1149 0x26c452409d8ace 0x155c15d82bf11e6 0x9ac22a8573013a) (w 0xb7437e409d8ace 0x7fc059828c813f 0x6440ee816308de 0x542b3826b08aa)) (q (w 0x26c15142b7813a 0x20462b982b704d6 0x58c23781ff0519 0x36c1c148418ace) (w 0x204442081dd054e 0xadc37d849707a2 0x15cc0078015013a 0x1aaa04ec26b08aa)))))))))) (w 0xa9e09c813d1496 0x15bc69d0f35 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,3911052053486217125932),(2,19949563667631989871132676),(4,1121527164670107874),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(14,30240126607365),(15,11953940565911384195142),(19,7674638256168252850309),(20,103366240837765),(22,623995533130310267332199784581),(24,14228693133),(25,77380587534779238151790760),(39,1040433780048076967),(46,4169455108547508912174),(63,113810192195719),(64,74357461319992923332534415),(65,103908211408944),(68,14647097636781151133702),(71,9076667379610442653865),(76,126457663250575),(78,8560329707621518319763),(79,954868682508107837),(80,75264155684703895750516887),(88,722987209224391705216009207848),(91,117110941851817),(95,8117526774614708363397),(96,1335399),(111,77378373619193386508279909),(124,9224362949183414952095),(125,1108003718115508390),(126,65893320078456071595901070),(137,121510062096436),(141,65893467769502251583946894),(143,1573027),(149,73753035317191154599231637),(151,761196308023378055),(152,222108194734179),(153,9445854496203099005097),(154,8781695141208258961583),(155,77380586962747861326274601),(158,1335409),(159,139101174407331),(162,2150098843603716500108249126813702),(166,55528894382085),(167,10773132750418941878276),(168,10773348923201055662084),(169,88255274414892394825711620),(180,810742502202318980),(181,1026915284316102788),(182,7121289989798489219220),(185,549464995813982215),(186,2150190453584585897409895756611588),(190,80273342496881),(192,88859848090739691953127463),(193,10847144907794660253702),(202,609138438975003871658447847592),(203,1035923583082487942),(204,1035927981531652230),(208,360325356873654311),(216,68725181521973),(217,34156250045210185196585004),(219,77380587377132909356196002),(220,90713400713236),(226,14905478176593689354272),(229,1769972931565568044),(232,846776242526715989),(234,1080966726785761424),(235,9335137994163635265588),(236,1335380),(237,4362567728),(238,102266259734690),(249,9003042556542897758381),(250,73753182904656193365115084),(251,633901773675207332047424340128),(254,9003038032051945513128),(262,30239925592079),(264,104465886920863),(271,74357793388417197140459718),(272,7047444454062500708488),(274,125906363785349),(275,9445602259984048185489),(277,35737282355232),(279,15089945617330784911409),(281,508966136889843753),(283,34156065573279594181206082),(295,571986635831251618216702820497),(296,1085473625552068770),(301,3394583752918373408805),(302,614092012816013680791435681809),(303,8855301951524279926928),(322,103366241058964),(327,77380587377131808972079252),(334,104465886920854),(338,1107989974220185750),(339,139103724937379),(342,33539064520742),(343,463924641380319239),(345,441397847418920998),(347,309517049491808618392865570848),(352,1099005867796832419),(353,117659892097158),(355,117660026331268),(359,1071983720276615337),(360,8389361723),(361,292763115857379348),(372,9445872482559229968543),(378,138551150149807),(380,34156065456166760536793120),(382,14905446628855638204448),(387,70126220802705890685010056),(388,869299742987010207),(393,824254950418931862),(394,1884323),(395,55531042127892),(399,3800484178484686872608),(400,19647332235249081842548777),(405,968361891486400648),(407,35738288988177),(409,8389263392),(412,4501505510174120886311),(419,80273342496835),(420,224307955933232),(421,179227241013254),(422,3911092595229584310276),(423,218259904036963),(424,887298196832829572),(425,896305396087570564),(426,950348591616016516),(427,124804368744580),(433,62129185300485),(434,16107003984),(436,11953940565911115702276),(440,72543150028157623897014408),(441,116561924366468),(442,10604380193),(443,125358554259588),(446,1648379043718676526),(449,117661570228358),(450,126457663250566),(452,99515802632276),(457,224307486228546),(459,923326993851793540),(461,67077591801911),(462,932334193106534532),(464,14905446623357811671084),(465,986377388634980484),(466,12684107838),(467,64080337249461892902092932),(469,11953940565911451246596),(470,6241755206),(475,508962289404715020),(476,15905824860),(479,121510263562405),(485,40546241087151246336802813209816236200),(487,131957436063918),(493,14610330271414403678249),(494,72544035489841375405858868),(498,4169464120147159040058),(501,88255311515560969450618884),(504,6174547985),(505,1139543212245418147),(509,869298644079460514),(518,5704908817),(519,9335174030110903541973),(521,463926292661051433),(528,76473782561672966346342588),(529,1103508914581086358),(531,8855477612801408032937),(539,68727060734029),(540,68725181480980),(541,9335137994714264248482),(542,62127104729095),(544,16913244372),(545,16107307089),(546,62129655570512),(553,9445872508951535780027),(555,15436906723),(559,179227241087044),(562,486444289657118765),(565,110016824881920224040419396),(568,1062977070777794724),(571,463926290647785513),(573,74357498236005667501957255),(574,117110606307506),(576,62129319755838),(580,139101174259764),(581,25692108916282016646995974),(582,74356059173766546995822742),(584,1121500773102272671),(585,68727664713788),(588,1071984270166769830),(590,125906229469331),(598,1121531563320582337),(606,22542538678277),(609,15301697621),(611,5704785973),(612,7181320242),(613,16912310364),(614,76473561133181838197891236),(616,7583997984),(621,30240126918697),(624,13429788193594314358860),(625,13429788193594314358828),(626,33853944816854226757500972),(627,297250220998180868),(628,307042076882518952194490089516),(635,1135039063399170220),(636,8892267488469107073169),(639,118209782268051),(642,64987105477722999281148054),(645,131957436039342),(646,596758434119235746451376439470),(648,58337607492820590643748913),(650,62129655119919),(653,532374065362328441705671958580),(655,118210252169382),(656,135802303979684),(657,42540427911505465924779328036943560866),(661,117657543254153),(670,124806717800596),(675,118211661512887),(699,62127776063527),(703,463904850171043881),(705,1085495066498506915),(708,9445602263833949544608),(712,74357940935341591244529842),(713,50583239688245),(716,72544109506577676493054118),(719,5167644680),(722,9445872513900143747292),(724,9445872502353862074541),(725,9076766467048917590183),(727,1071984270166614182),(729,262474118741103153393279754246),(730,1139547611097506012),(739,563000534983155732),(741,1751936540138848260),(742,5704925204),(743,1769950938648330244),(744,1787965337157812228),(745,9076766447255224893572),(746,1751958533056086060),(747,292768064733552672),(748,1842008532686258180),(749,7748447747163028619411),(751,3186967),(753,3252503),(754,463906499438485545),(755,3350807),(758,3252517),(760,15089670863666976956420),(761,262474118076930293647676858374),(762,3350823),(763,213862125764674),(764,216061149020226),(765,1783483730447679532),(766,1819512527466643500),(767,1842030525603495980),(771,3911169165770642522178),(772,3252549),(774,3252551),(776,220459195531330),(777,222658218786882),(778,217710416461890),(779,37480869867665102736031810),(780,3187055),(781,224307687694402),(782,80273342496875),(783,756685010740740136),(784,1026900988382969956),(785,954843394345042004),(788,1044962119425319062),(789,864771401797632064),(791,1134987379439861884),(792,33854018603831619899211820),(793,1080944183911415920),(794,117657543164036),(795,819735405523927094),(797,7121289985950399873183),(798,1153060604975915181),(803,1121499673590669445),(808,62126769479721),(809,131951059763232),(812,1031430430090764457),(813,117659086766217),(818,86871217586308),(824,382836208453361669),(828,1139543212245295273),(830,135802303979668),(832,4575283477620034388012),(833,1035908187637710950),(834,77379812613877415105822880),(835,262462633281657466569179332624),(836,571993285661066193087746924678),(837,3394583748519789887508),(838,454914145604108324),(839,5704925261),(840,60480052191239),(842,633901773896662832675353378978),(844,55531042119757),(845,117107787350148),(846,68725181620256),(847,8389238816),(848,7382507579),(849,1837526928325255234),(850,1085494519158989007),(851,1252034784960856082),(852,2150098843603716459575852614696964),(855,62126970707985),(861,454900949786730537),(867,139104932995303),(873,73752887527039391577047177),(879,1085495064887869585),(883,26391030824977),(889,633901773748872709502720655520),(893,8560329705973257527462),(899,29140078370836),(904,8560329705973257527465),(906,131957436039359),(907,35737685065760),(908,1080990366486618164),(909,76473561133178539126186157),(910,9002835366219214913669),(911,463901001746030614),(912,454896551404675113),(914,1116972980930379896),(916,77378373745326065200660625),(921,35738154770449),(928,9003096605238333579460),(933,116562259910788),(934,5132024103121443089841977275252868),(938,76471790025011701868167220),(940,1135033556780195901),(941,16107003952),(942,508950742452011053),(945,869299194305052831),(949,563009333223923780),(950,604179726055337331169753841814),(951,50583239565331),(952,34088551882774),(953,77380587377132908953485472),(954,8389361724),(955,1237124),(956,74357940741665912788271252),(957,8744567407048492089396),(958,134702322122872),(959,1139547611433148585),(960,33854018603831621107335214),(961,59927746158624),(962,9335137996365948010692),(963,7932969247040450322582),(964,4095641096911011135532),(965,8389509182),(966,16711680064),(967,127005875314835),(968,869296994543542434),(969,30240126828564),(970,626473226744986180250358906912),(971,83016819294246),(972,9445872508951536042172),(973,3911052053485881507884),(974,9076622340864785694855),(975,5111771407403501709985383521550468),(976,1098995419684708499),(977,626471413245598849251845357727),(978,9445872497404247711892),(979,9335097462319832473764),(980,62129789599789),(981,532369531816794499237045960839),(982,869296994543485073),(983,1139547611097506004),(984,105015844151461),(985,8781695141206178586793),(986,855784546259771542),(987,8892375584755768656008),(988,1024017),(989,9187518997881305768086),(990,116010759012502),(991,1139531666702352538),(992,6174670865),(993,131407076188334),(994,8560158544446727987336),(995,968374537145335958),(996,262466260354336279827163979808),(997,35738154885152),(998,32989040254996),(999,46733271146546),(1000,8389492796),(1001,35737819299878),(1002,14610330271415678812192),(1003,414377898989232148),(1004,1468229558380863497),(1005,37480832969660160073408558),(1006,56628540219439),(1007,77380144655277888233537695),(1008,8560329682331811217570),(1009,1139514621721690274),(1010,9002970490152766570589),(1011,7674566190327676371077),(1012,32989040255012),(1013,55531511914578),(1014,5704908832),(1015,32040260876468458763632644),(1016,34088551882790),(1017,98531623722175629131022377),(1018,8412526004923814805524),(1019,486444291267928132),(1020,1139516821281816738),(1021,68725181423666),(1022,454892702644117542),(1023,2150183028966959918098795603230724),(1024,8389492828),(1025,76473634987712128990462130),(1026,5704925237),(1027,14905446628855973748768),(1028,1026926273861558336),(1029,7584055328),(1030,508942494772543496),(1031,1153058410315186357),(1033,414377898519330836),(1034,77378373754332164943773841),(1035,1024053),(1036,8389304373),(1037,7584202860),(1038,1026919676791791668),(1039,1026920776303419446),(1040,1098981675453816996),(1041,54432000286740),(1042,869299194304921649),(1043,876598),(1044,62127104925703),(1045,9003042535651304448173),(1046,7583875140),(1047,563009333223923732),(1048,68725181661204),(1049,68915413108917429611495476),(1050,68725181546556),(1051,55531042111558),(1052,74357793388417197140451526),(1053,1098981675319574661),(1054,1098977826827509908),(1055,8560320698775009263749),(1056,70126147164347284642439316),(1057,9999917138),(1058,30240126844950),(1059,140754200355045),(1060,16913473660),(1061,77380587570812985120686244),(1062,1024060),(1063,16711581748),(1064,46734613520416),(1065,2039892),(1066,279806488216918102317610704940),(1067,105565935476894),(1068,1076465326785740958),(1069,277330607695589446404865884176),(1070,869298644079460476),(1072,60480052568102),(1073,508963389520142377),(1074,1107994922022486151),(1075,131957435981998),(1076,68725181407252),(1077,116560313360519),(1078,1098994319703179412),(1079,62129320009798),(1080,62129655570480),(1081,74357940782199410422628500),(1082,68727060865084),(1083,1819512527936544812),(1084,9076838540034976899143),(1085,1153027619224346784),(1086,9445602263832808669343),(1087,968389381894627487),(1088,9335137974922383736992),(1089,1040435979809603759),(1090,7583858696),(1091,9445872513900143747260),(1092,1080990368634101844),(1093,124807187701924),(1094,4563738641),(1096,8892371100950437871782),(1098,43985028849681),(1099,58337681405932862709162129),(1100,1040432131183132807),(1101,7010550965916021211281),(1102,7121258459652959781012),(1103,9113736533434378395812),(1104,1108016912255041711),(1105,1107986125795221654),(1106,1040435979809628310),(1108,824254949814952086),(1109,1153027619761283231),(1110,56631627399206),(1111,869299743725289634),(1112,8855391997672062066729),(1113,6936790978778857381956),(1114,14429905059),(1115,981897982156111924),(1118,1135007166018068534),(1119,9261364533069014925476),(1120,508966136890007593),(1121,1135032458745126981),(1122,125355601207437),(1123,1153058409375260853),(1124,9003056068993060732965),(1125,5030607092461034819025519951233160),(1126,62129185644621),(1127,508942496047636512),(1128,9334921801041160978591),(1130,14362878113),(1131,968380035039142047),(1132,463924642386993193),(1134,3691388975),(1135,62128111853600),(1136,67627347927078),(1137,8389484636),(1138,68725651284027),(1139,68727060865116),(1140,8187682863),(1141,67),(1142,4575296993366718824492),(1143,1745016),(1144,8781695141205171814550),(1145,1098981675453816980),(1146,13503566162689427750958),(1147,51130982113313),(1148,247725470584791078),(1149,135252212474006),(1150,68725651152941),(1151,56631425687559),(1153,59380540940324),(1155,1139527816666603701),(1156,59380540940373),(1157,1468229558984572934),(1158,8892362075606959333524),(1159,134702322122836),(1160,108312969494662),(1161,9003096601389706879145),(1162,16913186876),(1163,968378385771700374),(1164,12684599388),(1165,16913187005),(1166,7382483003),(1167,85232664753988785001349132),(1168,138548129792081),(1169,33853944816854226757500989),(1171,7584202800),(1172,119861130412236),(1173,136353669906525),(1175,35736879661073),(1177,116557896908881),(1179,1108003719927218247),(1180,1108003719926571031),(1181,1135007167897313334),(1182,851249055224471620),(1183,815220258809544789),(1184,68727060865109),(1185,9445687834975312445456),(1187,609136625549358428175966994566),(1188,126454441320559),(1189,463904850171019311),(1192,13356277840),(1195,119859452272786),(1196,62128581246993),(1197,8486322024707429556361),(1198,73752887527039391577047172),(1200,73753367372096930460377261),(1201,9335174031760170688681),(1202,1153058410181042407),(1203,9003096605238333579428),(1204,1139547611433148645),(1205,3691814546196360548097185681571974),(1206,9445818464103182475345),(1207,7584186416),(1208,136905171460325),(1210,161085567631426),(1212,1085493417432424617),(1213,869299743725256744),(1214,55531511914516),(1215,563000535318634528),(1216,495452587550883862),(1218,549493036112338997),(1219,99514191749205),(1220,77380587606845629893542076),(1221,5704802357),(1222,1548413),(1223,4362567735),(1224,4362526773),(1225,1031427680908943508),(1226,70125519875978382674305188),(1227,1031423831812767891),(1228,77380587633871627314798765),(1229,761195758267564177),(1230,981897982156013608),(1231,1121499673456427156),(1232,549501283858915383),(1233,6778691666),(1234,9335137996365948010660),(1235,604184865318429938479590047876),(1236,35737685082132),(1237,454892702778335252),(1238,118209647952019),(1240,1040457421158785193),(1241,35738154885168),(1242,62129789337617),(1243,1135039063399170237),(1244,508967236401635369),(1245,1062977070777794597),(1246,1116985626119446648),(1247,4362584124),(1248,563009333223759925),(1249,35738154827793),(1250,7932955736241568268438),(1251,477428294376112134),(1252,1040432131183288470),(1253,117110136520868),(1254,279806487995566181180965535750),(1255,59928753053766),(1256,46733606707253),(1257,8560320671284534255752),(1258,633901773675301922483341738146),(1259,68727060881470),(1260,563000534983155748),(1261,1040435979809603719),(1262,14905446628856040955950),(1263,134152566628500),(1264,9076870068535266394151),(1265,604186074354943536044875022504),(1266,1040457421293019305),(1267,55531511914549),(1268,56631627382820),(1269,562985691710447648),(1270,76473745438468247414636692),(1271,1085469776657326242),(1272,716154814057291912),(1273,4612194985113094144046),(1274,860288145685758111),(1275,8523265057398753345686),(1276,309519165997616813414021546030),(1277,463901001410486280),(1278,792729753027379335),(1279,4169441578507106181152),(1280,5192886172401683367290121199845428),(1281,2150187985865752832310013851918342),(1282,67077793103919),(1283,4362559520),(1284,8597223168829962453044),(1285,74357940741665912989597844),(1286,74356059200793093166407842),(1287,9076843046385531273315),(1288,74357830281905344559308966),(1289,32038969464754120205443078),(1291,1135000024628928636),(1292,604184865318429938479120285828),(1293,7584055361),(1294,7583998017),(1296,7382458423),(1298,68725181440053),(1299,74356280534697629862477956),(1300,1035927981732978822),(1301,1107986125593821331),(1302,1153058410315161769),(1304,73753182891143744342892677),(1306,860244157368016937),(1307,1040432130780553366),(1308,2150098845719558045365482201071620),(1309,32039338422153592869077036),(1310,122105677222655503794348064),(1311,1130507972356915350),(1312,1139536062601142440),(1313,508967237945114662),(1314,124807321936022),(1315,626471413245770012427306827944),(1316,609138438938101360918879723692),(1317,1139543212379906212),(1318,7637807818416556523665),(1319,62127776047141),(1320,574474000446768720772995268740),(1321,1819512527936528430),(1322,1819512527668027438),(1323,5192923329948073403046525343899816),(1324,7342659913237203697799),(1325,9335137974922383736991),(1326,1108013067185733795),(1327,9335137974922786513058),(1328,109408789782566),(1329,630816),(1330,106115154362527),(1331,495452587550908438),(1332,508963386433019926),(1333,571986635757442112378788561041),(1334,720658413684662407),(1335,35737148137504),(1336,614092012816045239529502998692),(1338,9482765956958927716392),(1340,508962287592480776),(1341,819747495520755752),(1342,1966187),(1343,454917444138868777),(1344,1108003719121911891),(1345,8389140535),(1349,88255274455431388676268036),(1350,46733271162933)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2635751,get4 s2635751 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2635751 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2102153c2a70d61 0x9ac22a81630256 0x219437d48118ace 0x9ac22a85730326) (w 0x1bee112809d0c6a 0x18ca420c56712c1 0x106437d463382fa 0x15cc1c0847a90bf)) (q (w 0xbac28384f688f7 0xdb4146846f001a 0x11541a880351222 0x59c2e940358ace) (w 0x7742c8803508e6 0x125452e81911022 0x159c13585730936 0x1bec23d885f013a))) (q (q (w 0x168427b403588aa 0x7742ab81911422 0xa34006859107ee 0x11cc237812b06da) (w 0x15cc408835302ce 0x217c04e856704d6 0xd41bf845508f6 0xb044d340358df6)) (q (w 0x217c01a800b0272 0x1aaa01ac56708aa 0xfdc401409d827a 0x8945158a26827b) (w 0x128404e848f04d6 0x2922146c573006a 0xb9c1fd82c19142 0x9ac2b988f3107a)))) (q (q (q (w 0xd4250809d0ace 0x20343a1436d851a 0xfec41545078d7e 0x22622d0c567115e) (w 0x1bee13586ab81a6 0x128437d82250c65 0x22842d046fb806a 0x128404e826b13b6)) (q (w 0x15cc0c9849f006a 0x168224fc28d08aa 0x2742b988a51146 0xb02401c0350942) (w 0x20ec17383fb05da 0x127c401809b0c66 0x159c135857306da 0xa3401a84a1013a))) (q (q (w 0x15cc0648872806b 0xd637d80350ace 0xd601a80b30df5 0x1332018c03108e9) (w 0x1d1a04dc56702c6 0xa3639586d70ff6 0xf241e183bd0795 0xd7c3fb42c1878e)) (q (w 0xf0e13887b086db 0x167410383af0f35 0x25fc47283290646 0x1d041df8a4a878f) (w 0x298c3cd43bf89d6 0x14bc3e943c9940e 0x3360668a6c8797 0x59c144826f02f9))))) (q (q (q (q (w 0x273a24fc2850ace 0xebe1d68801075e 0x1d121f9c3f30139 0x15644b144cd8ab2) (w 0x160e2c1809c8a5f 0x1e82163c0d7058d 0xc2c3da459d8ad2 0x4fe09f89ec8df7)) (q (w 0x1e1a3d0c5671461 0x12cc36f478781c2 0x168618585a08dbf 0x27523d8c55f148d) (w 0x12fc27447b58b7e 0x18c6260863089d3 0x6da3fdc9df1415 0x16fc52b41b783a6))) (q (q (w 0x200e0678a6a83a7 0x1a32286c3c10a19 0x23ac245468d86be 0x203609189fe8917) (w 0x9721e3c8e3078d 0x26544bc425d8336 0x133c4dd481182b2 0xd6420189c113b2)) (q (w 0x85c0ca482b85ae 0x14da10bc525092e 0x2862264c4c90c0e 0x11542b389b102ba) (w 0x181e2e0880e8a4b 0xf64428485f8966 0x21960f0846090a3 0xa12447c8f90349)))) (q (q (q (w 0x22fc44348938172 0x22862af85bf09d6 0x59c0ae874b042d 0x1d044b384550ae2) (w 0x1dd210bc5670942 0x772081c1010206 0x1d2e2a982711226 0x82e1058213090d)) (q (w 0xeae1c783ab0719 0x6f2452c8c30721 0x229e0ae86590f22 0x1a32099c5c10265) (w 0x9541a148b9885e 0x2e4059862e9177 0xe0c0288118917f 0x219c1e880810446))) (q (q (w 0xe54003879e8103 0x87e22a821f128e 0x2021cac5c10fbd 0xc3424843d18252) (w 0x195c49087c08923 0x1fa450987929187 0x1a4032862e91a7 0x238e20c874691b7)) (q (w 0x9ac05c80b3144d 0x23e609380cc91cb 0x2292436c53f10d9 0x1b450b8921093a) (w 0x2296471873900aa 0x229407880d10ced 0x4a433b48a58e8e 0x266c49087ec9203)))))) (q (q (q (q (q (w 0x238c39c8677023a 0x229645280e7114a 0x102c482c3ef138d 0x18bc01c842f1086) (w 0x229405180b90166 0x229647187390ec2 0x24162058905080d 0x28c07888db1185)) (q (w 0xe40078761120a 0x238c39c874701aa 0x24862178738801f 0x9ac3e3492591c6) (w 0x3e492800e8f8f 0xf22039c3bd00e5 0xf26091822b14de 0x229436587270ec2))) (q (q (w 0x2174196889a924b 0x159c346875290bb 0x217414282890282 0x230c46d822704de) (w 0x19dc21780d101e2 0x3c45f87470d62 0x249438688e30e72 0xb641ef87c8801f)) (q (w 0x8e4194844d0592 0x19dc0938657085e 0x47436587270ec2 0x1c344718739001e) (w 0x3e0078901114a 0x102c18b83b50699 0x179c35343df86be 0x14d41f783930006)))) (q (q (q (w 0xc1e0c683068bcf 0x1cec1f1835f1129 0x1ac620c86d48caf 0x1fd2393c8ad0db1) (w 0x4b407880a307be 0x221402a805b01ae 0x106436a835f06c6 0xf7e36b84590dba)) (q (w 0x106436a834d1345 0xd8c460805b09a6 0x1b5c36e83e114f2 0x1b5a1efc3df0d9e) (w 0xd7c35747538832 0xf7c32087530daa 0x118c2b88a0e87bf 0x5bc0bc819f0db6))) (q (q (w 0xacc0d987f288c7 0x249c30a834d0c1a 0x135445c81a308b6 0xd8c36886dd09a6) (w 0xe2c1bc846300b6 0x1b341af888507c2 0x116425d86d707be 0x6ce0cd884f0a1e)) (q (w 0x6cc3fb8909046d 0x1ac41af86d10dba 0x161c41941b38dae 0xace0d986e0846f) (w 0x23621b1c2dd10e9 0x15944b343df8a66 0x1b640eb82b288c7 0x1b4436e83c88567))))) (q (q (q (q (w 0x1904401865e8a67 0x1b3c33f881d111a 0x10b43ba82c50a66 0xace36a82b30dc6) (w 0x200c0b281ff08dd 0x64c34485d3091e 0x4642a0827310fe 0xc343c38547053a)) (q (w 0x11542b9865f0252 0x19fc06b89f7039a 0x14cc36782b30dae 0x8dc50441938ea6) (w 0x16e427d82cf11e2 0x1b5414e842d05ee 0x161c36b841901ae 0x8de0c986b3031a))) (q (q (w 0x12a40eb86290e95 0x108c20c86d50cfe 0x1acc36b80d71392 0x24dc41b42b38326) (w 0x1b8421383e10db2 0x1b5414e87bd0566 0x1b8c36b841901ae 0x1acc0c68573046e)) (q (w 0x5bc10841938326 0x143c38c86db090e 0x155415042378326 0xace2ba80cf10fe) (w 0x77c493868f10a9 0x19fc159851b13ea 0x1a8436b86d10dba 0x64c32f850f0e32)))) (q (q (q (w 0x120417b8236859f 0x64c36d82cf06f2 0xf2435942378cbe 0xe2c2e2896c859f) (w 0x1b6440e81d71212 0x14344084423909e 0x27bc21184af12f2 0x1b6c33f831113ea)) (q (w 0xc4c3e1837907fa 0x1c9a188c193019e 0x8442a0816f0e96 0x19fc1bc83110542) (w 0x1b5c2ba81930db6 0x1012108c0cf0626 0x27d4489842f103a 0x15541f685510542))) (q (q (w 0x19fc108887f0a7e 0xb3c36b8575019e 0x197c18d86d10dba 0x1b52108c2370dc2) (w 0x1132108c2110ea6 0x8de21a82dd078e 0x1b3c167c1290cbd 0x14140cb43118422)) (q (w 0xa7445484170096 0xc3408c85750a8e 0x844367819301c2 0x64e36b83110cbe) (w 0x10141c883d90bcd 0x7840a0884b06b2 0x8460bc89fb0352 0x293404582c1116d))))))) (q (q (q (q (q (q (w 0x154030864100f2 0x197c06883090422 0x1b3436886dd0cfe 0x157c36a81930d66) (w 0x163436d842f0b52 0x16943d887b50a96 0x157c275843b0f32 0x16fc36a867f03ae)) (q (w 0x12f405384e68423 0x1a440bc89051302 0x149c1df84fb0db6 0x44c2af84eb0876) (w 0xb3c10881d70852 0x1b4436e867f0b7e 0x64c35986d50d9a 0x13942f387ea8227))) (q (q (w 0xb06080840a8423 0x10b4167c69d06b6 0x1b4436e82110623 0x165c0f786cd0a1e) (w 0x10b40c985870b36 0x1b5c08986e30daa 0xa5c49c84848227 0xc4e29a83ed0a62)) (q (w 0x44c36785330d65 0x14d41f786a68227 0x5dc02d87fe878f 0x102c482835b06c2) (w 0x64c36686d10dba 0x5dc02d81528847 0x1b3436885ed0ba2 0x99c15a41538326)))) (q (q (q (w 0xf6c15ac58b0606 0x29c05680ff02a6 0x1b7421784230202 0x64c0d986cd0da2) (w 0x44c37086b30daa 0xd841a589cc8847 0x132413481530002 0x13f42db85b1078e)) (q (w 0x10b42f1860d0c2e 0x108c428844d0faa 0x1b3436886dd07c2 0x44c37086d50366) (w 0x8ca089c1930d66 0x1d4c089415389b2 0x1a741d982c08227 0x7bc36886dd0006))) (q (q (w 0x161c249842d1002 0x8420d9c1930d9a 0x7bc36a86d10dba 0x161c2cd84191002) (w 0x143c18881930d9a 0x10642c3859b0daa 0x12944f082ac8423 0x14044f9857108aa)) (q (w 0x84437087191066 0x166c400878b09f6 0x1b3408986d10b0e 0x254423642118326) (w 0x1c642b88455092a 0x14b434742c189f6 0xb0430b83118b72 0x1b5436884590abe))))) (q (q (q (q (w 0x1b841f086e30832 0x1fac26a85e68583 0x1b4436e86d909a6 0x1b8436a81930d9a) (w 0xc441ee434b8832 0xd2c16084a50e32 0x1b5408981930d9a 0xc4626782110832)) (q (w 0xf1a0ebc1d70dc5 0xd2e27186250bbe 0x1b3c2df82551401 0xd2c0f381ef1366) (w 0x44c29685b909f6 0x75c22c850f0dc6 0x64c36682110622 0x13821a5c4190daa))) (q (q (w 0xd2c34785f70c4a 0xc4428781d708b2 0x106436a86d10dba 0x23fc4e341d78422) (w 0x9a44e34311812e 0xc4414c829502fe 0x157c3aa846d089e 0x1b643bd8359095e)) (q (w 0x1b743f58407080a 0x1b5408981930d9a 0xd32188c50f0dc6 0xe2c1c683d90036) (w 0x11fc44886da8697 0xd2c36c816f06f2 0x1044e3890506da 0xfbc14982950b72)))) (q (q (q (w 0x1b7418885350a5a 0x64c36684190daa 0x4f2188c1d70422 0x5bc45b829304c2) (w 0x125424b84f306fe 0x1154252855f0582 0x13ec38c86d90ae2 0x1b841f0851306da)) (q (w 0x84437181d70622 0x1b5408981930d9a 0x21c11f41d78832 0x72c1ad8603110a) (w 0x144c0f3805d09d2 0xf8422685b7124e 0x1b842df82e88423 0x1b4436e867f0422))) (q (q (w 0xc1418181130336 0x1b3432f82ff0d9e 0x75c0d986e30326 0x1b5421784190daa) (w 0x8da089c6d70832 0xde454041938246 0x6520d9c837062e 0x1a1a0ebc6310406)) (q (w 0x846289851703ce 0x107a04cc3d30131 0x8fe1fe82378af2 0x22c1de807f07d1) (w 0xb0603a80650122 0xc4613780b3133d 0xcb418882c10c69 0x89c2e081290662)))))) (q (q (q (q (q (w 0x1d408c43178d2e 0x1c09686690eee 0x225c136899e8697 0xef41cf83e8871b) (w 0x31c013808b12ae 0x45c08c877701d2 0xe341fd833500f2 0x1a5c40a85c10cd2)) (q (w 0x9e1a582c3025a 0x91c11080730121 0xc5c3344073839a 0xcfa013c0270172) (w 0x942063c2ef0b7a 0xbbc2b1843b03fa 0x1e64019411784aa 0x45c46a83448067))) (q (q (w 0x73634b82ef0b7e 0x3c4c380b70e55 0x196c0e14317839a 0x1cec24e815d095e) (w 0x223a18bc255062e 0xfec089433582e2 0xe3632c81128697 0x16e21dec2ef0225)) (q (w 0xf2e17f81790796 0xc241fd81630509 0x167c30a43dd861e 0x1154250884087d3) (w 0x109e21a89208847 0x145a15dc2bb03b9 0x272a23fc38b10f2 0x10b4226448184d6)))) (q (q (q (w 0x25740598632890f 0xbbc08b83448993 0x66610d819889a7 0x85226ac3051295) (w 0x2064395421591ba 0x149c27684b689c7 0x1a5408944b78a52 0x5860b088928a0b)) (q (w 0x1492286c3bf0b69 0x106c375451b8946 0x103c2ad850c8a4b 0x8ac4ee8806881f) (w 0x212440c88528a1b 0x2843dd45278226 0x149e01a85268143 0x6344f285990141))) (q (q (w 0x1d32294c4a308aa 0x18a43d3850b02ca 0x14a433480cf146e 0x115400480350836) (w 0x107429285270946 0x262928527081e 0x13b413885910019 0x5964f181dd02d2)) (q (w 0x154c38884150141 0x6342b5829f053a 0xbc3f340a18956 0xc1c0e08a5104be) (w 0x33c07380e901a6 0x154c4e487e10f1e 0x219c1e783d50e22 0x63404e82230e2a))))) (q (q (q (q (w 0x97a069c0a10956 0xc1c0e0802f011a 0x33c07380e9144e 0x63404e87e10f1e) (w 0xf4c1e680a10ad6 0x14425584150706 0x34c3d988f10b5e 0x712028c4ab031a)) (q (w 0x144292408d8c26 0xb1c44c817c80a3 0x28613580b90166 0x1d0a069c30b1105) (w 0x34c1fd40e78836 0x1022069c26b0c8e 0x2bc0e2ca7f0a62 0x1cec429822386be))) (q (q (w 0x1afa12fc41b0012 0x97e028825f0836 0x157406980a112b9 0x33c33440d384d6) (w 0x34c050829f90e6 0x44c04e855d0ad6 0x144004841b04be 0x1bfa004c0e70a4a)) (q (w 0x124433440518362 0x231c089885300a2 0x2425385410a4a 0x14620d85590e8e) (w 0x2592050c35f0389 0x1e32028c00900a2 0x34e00480510b82 0x9ac073c1b10225)))) (q (q (q (w 0xa7a0d8c0d30a4a 0xb5c2cd41c58586 0x10b42b581c50226 0x1aac00480510b82) (w 0x39a0e2c41b0a4a 0x161c06981c50aba 0x16ec42488530362 0x181a004c00900a2)) (q (w 0x146a028c56b094e 0x15f42558455005a 0x20441c879e81a7 0x156c22a8971005a) (w 0x1cea073c4ab0ad6 0x19a409480e711ce 0xff42978747085a 0x1cea073c8530a1e))) (q (q (w 0x181c256811313ce 0x15ac21680e70e86 0x12ac429852f0e8e 0x44c131828c81cf) (w 0x6c62ca83fd0012 0x1d0c06983630e75 0x15ac407859507fa 0x1ddc4cd40d38956)) (q (w 0x63c0e182c302b6 0x12ac03686df04ae 0xfc432541c58cd2 0x1bfc0d880d3038a) (w 0x34e0738853085a 0x122a0d8ca1d0e85 0x6c437f41c58082 0x214c06987470d8e)))))))) (q (q (q (q (q (q (q (w 0x71414940d381ce 0x34a073c263052a 0x98c19040d38836 0x11e427d81d68363) (w 0xbbc21781d0838b 0x211c39d82230226 0x214c3a385bd0d7e 0x75e3c6841b01a6)) (q (w 0x25c410f83d10cd1 0x250439d84550946 0x15ac2ae80510e86 0x34c2ca80090522) (w 0x14620e841b0e56 0x107420d85950519 0x24028811304c6 0x2a0c028c78d03ae))) (q (q (w 0x267c08940098012 0x75e1af86bc81a7 0x214c50e86c70e85 0x144004841b0e8e) (w 0x14616e86fe8013 0x20624d8081092d 0xd3210fca830dfd 0xd6c001425f919a)) (q (w 0xb760a58002853f 0x3e2016c02d0f3d 0x34432e40f987ee 0xc1e41d811285df) (w 0xc861a18a5f067d 0xebc24989231001 0x171a1a6c587085a 0x9bc089436385ae)))) (q (q (q (w 0xb4c51d827a84df 0x81e1918329040e 0xe0e28088e90a2d 0x44a1d7c5bf0641) (w 0xa1c089415582aa 0xa2e1458112850f 0x44a152c2a50225 0xb9c08942898512)) (q (w 0xbb6176811285cf 0x44a05ec0bd0225 0x2cc0894285850a 0x2e605c81128167) (w 0x44a1e6c55d0225 0x15a408943cf8ac6 0xf4e2b3811287a3 0x44a0adc15b0225))) (q (q (w 0xa0c089426b84d6 0x9b613681128507 0x44a175c2eb0225 0x58c089415d82ba) (w 0x59e0b3811282c7 0x44a0b4c27502d1 0x1df408942f385e6 0xfee3e2811287ab)) (q (w 0x44a204c8210225 0xa4089440f8ef2 0x105631e81128053 0x44a245c83d0225) (w 0x21cc08944918fc6 0x128e45181128937 0x44a253c8150225 0x14f408944ab9116))))) (q (q (q (q (w 0xbd613a82f489db 0x44a0fec1fd0225 0x22cc089428f851e 0x14964cb81128a37) (w 0x44a293c6d30225 0x245c0894529921e 0x14c647981128a5f 0x44a299c8d70225)) (q (w 0x89c089453d9286 0x15064c98112844f 0x44a2a5c9ad0225 0x4fc0894559920e) (w 0xe261c48112827f 0x44a2adc5db0225 0x19f4089449d893a 0x2de05b81128abb))) (q (q (w 0x21aa2b1c93f0225 0x2fc089456784ea 0x14862908112817f 0x44a112c2250225) (w 0x1fec0894569930e 0x15f650681128ad7 0x44a2c5c90d0225 0x1e940894591913a)) (q (w 0x169644f81128b33 0x44a2d4c6790225 0x11f408945af9482 0x16d63d1811288fb) (w 0x44a2ddc7a10225 0x1db408945c59196 0x16762ce81128b8f 0x44a2d0c5a10225)))) (q (q (q (w 0x9d414645db90be 0x127e24f8112851b 0x44a04dc09b0225 0x85c0894035806a) (w 0x177e3e38112842f 0x44a301c8a70225 0x21b4089400f801e 0x18a644981128c0f)) (q (w 0x44a31ec71d0225 0x1204089464191ca 0x134e26981128903 0x44a0e6c1cd0225) (w 0x9c08942c38586 0xc5e18b8112804f 0x44a0b2c27502c9 0x31c089427587ba))) (q (q (w 0x5860b08112818f 0x44a1eec4c90225 0xcc0894117822e 0xc4618881128067) (w 0x44a211c4230225 0x36431a411383a2 0xf1423a40d981ba 0xdac2aa82830822)) (q (w 0x7461ef829281bb 0x2192141c9e90e59 0xc3c5436b83ce 0x1dd440081ef0f12) (w 0x14e42a4828a87bf 0xa5c15784e68823 0x742157c53507de 0x28c14541d182f2)))))) (q (q (q (q (q (w 0x70c4ad81bc8993 0x102c1d985e68c8f 0xb5c4264659880e 0x91c096833a8cbf) (w 0x19e611e86e6848f 0x1d0c124863b0cd1 0xa140a086970cf2 0x91a124c6ff017a)) (q (w 0x4b4295807700e6 0x18d40ee82490c96 0x16740b3816304da 0x159434b82850512) (w 0x1bfc05b86bf017a 0x91c1de891a848f 0x23443ef42478dfe 0x214a124c5bf0642))) (q (q (w 0x1596516873b1282 0x157433ec0a312f9 0xf5c27c86688cff 0x12441f8844d0c96) (w 0x274421781230cfe 0x1a5c3bf87af0e76 0x1d0a1f8c3fd0e8a 0x1bfc21783f11436)) (q (w 0x1d14429821f0e8e 0x70c0a0868a843f 0x28743a184b304ae 0x1b421782d5015e) (w 0xfc63a288530dfe 0x1d0c3bf84870e8d 0x192c09283e3143a 0x15bc37f885307e2)))) (q (q (q (w 0x4963a2821f0dd6 0x2e416182c70f39 0xb1c24d43f184d6 0x4941e683f10c7a) (w 0x1d1410f86eb0ade 0x15f41f88530824b 0x19a210fc697079a 0x196a0b6c12502da)) (q (w 0xcb407882a104e6 0x1fe43a38565066e 0x4cc3a186970df6 0xcb60b68745024a) (w 0x77417a85bd036d 0xa6c3c881bb02ae 0x1d1a0abc06b04e2 0x55c04787f9102e))) (q (q (w 0x1a5c0b6832d058e 0x23e3a28125043e 0x1d1c0928817043d 0x23c0abc745099a) (w 0x16f40758772811f 0x1cec12589d282db 0x16044a086fb091a 0x159442980ed01ca)) (q (w 0x1a5c047816d0e8e 0x1d140ab81330e86 0xc4eb408f824a 0x111426c84d701cb) (w 0x1cfc256874307c2 0x23c37581250e26 0x23e3a280090e7a 0xc5a099c6850c8d))))) (q (q (q (q (w 0xd7c4a087430b26 0x1cec0928853085a 0x23e04781578e8a 0x5b62de82e90cd1) (w 0x1d1434b808f0e8e 0x5b4092408f824a 0x19a20b6c7450d2e 0x4cc0ab81590612)) (q (w 0x9542e084b31176 0x15bc09280090d2e 0x5b43a38745011e 0x144c26c80e48267) (w 0x12c420e802d0752 0x1cfc06f873b07c2 0x151429c81250e26 0x5b43a3856f0dd6))) (q (q (w 0x1cf4099874309fa 0x15ec3a2808f0012 0x49446a8745011e 0x1cf42bf81cc805b) (w 0x1d1401686bf0012 0x37e47787ae811f 0x197c15282f70649 0x49c3258239023a)) (q (w 0x1bfc028802d0d7e 0x33c3a2856f0252 0x4743e540e58cd2 0x1bfc07286eb00a2) (w 0x214a072c6690252 0x49c32587450cae 0x49601686bf0cd2 0x4a437f82d50e65)))) (q (q (q (w 0x49c325802d0d7e 0x102437541338cd2 0x6b4283814102f2 0x1cf419482c50d7e) (w 0x4cc35f82390012 0x1d14030812501be 0x1bfc08e802d0d7e 0x19a4093864b0252)) (q (w 0x3960728747099a 0x25a439d841310a5 0xb435f80090e7a 0x26e2092c7450ade) (w 0x4943a183e109fa 0xb435f80090e7a 0x179437541258e8a 0x1d14004873d024a))) (q (q (w 0x20d2092c02d0d7e 0x10b41b182d71056 0x49432f87468267 0x25f40a084c8824b) (w 0x263c375826b0d1a 0x107439583cd085e 0x1d1409280df0e76 0x55c162851a82af)) (q (w 0x37c39d835f085e 0x1d0c3a3841d0e56 0x14aa06fc745024a 0x2132092c52704de) (w 0x202c06f831b00a2 0x1d144298123085e 0x8640ea81dc80a3 0xef40138345082a))))))) (q (q (q (q (q (q (w 0x4fc2de80c7039a 0x1bfc072802d0d2e 0x1d0a063c74500a2 0x31c3a3843512b2) (w 0x1d14013864b0242 0x19a2013c0510dfe 0x39434b8027072a 0x9e02886ff0e8a)) (q (w 0x37e27e823d1369 0xe6413a807d0235 0x16043cf86690eee 0x127c0b3816303ba) (w 0x1a5c1fe89410e76 0x154c1e682850622 0x1d0c01380d304da 0x14437f87450b82))) (q (q (w 0x1d1203ec0c70e8e 0x1f42c4411b90a6 0x34c142826d0236 0x14437f80e5004e) (w 0x31c48a40278e8a 0x249a013c027058a 0xa342de83430452 0x2439e84fd07fa)) (q (w 0x98c02886ff01ca 0x28d43a2811b004e 0x1cf401686bf004e 0x19a2004c7450012) (w 0x22ac334402d861a 0x1bfc07285bd0de6 0x1f63a2856f00a2 0x1f43a388690519)))) (q (q (q (w 0x1bac01680af07fa 0x1bfc013811b0012 0xbdc047400980a2 0x1d1c44083210dd6) (w 0x243a185c11032 0x39434b80270236 0x263a280510dfe 0x9e10782130fe1)) (q (w 0x18d447c892f0c95 0xa142ce814102ce 0x772016c247017a 0x26fc15c82f71136) (w 0x33431a83f50ab6 0x1ddc399864b024e 0x2f434b81f902ce 0x19a401682c5048e))) (q (q (w 0x23e4399864a80a3 0x1d1a03ec6690c6a 0x2fc2d184290eea 0x9bc03e836f0b76) (w 0x14427686070516 0x2f41e9802d058a 0x13da016c669048e 0x2fc2c581ff0b46)) (q (w 0x374303836f0b76 0xf4c0ae84ed0516 0x8a44fe849080a3 0x192c3dc89c30e8e) (w 0x1443bb86351336 0x5742a0849d058a 0x1a5c334802d0d7e 0x15e420f8247017a))))) (q (q (q (q (w 0x49c160402d8012 0x10c13480c480a3 0x5e40e887d30532 0xbfc2fd86310bc6) (w 0x23e1f387c080fb 0x2fe277816308e1 0x1afa063c03f0bb1 0x27e43e840d38832)) (q (w 0x1af440c803481bb 0x29ec3c540e581a6 0xd208dc4fb0d96 0x1af408d813f8266) (w 0x1b2a08dc6cb01a6 0x1adc06986bd027e 0x55e41686c8827f 0x133c236821706b2))) (q (q (w 0x4fc09983d31002 0x1adc08d849506f2 0x1b2c216857108aa 0x46208dc0d30d7a) (w 0x1a3c08e85350f2e 0x1ad4156879b0d3a 0x80c09a830f043a 0x124c0f786b90d8a)) (q (w 0x1af421688010b0e 0x125c0ca816f01a6 0xa099c0e508aa 0x4cc27d878b059e) (w 0x124c0f780e50d6a 0x46c2c388010cba 0x1ae436286cb085a 0x39606986bd0ae2)))) (q (q (q (w 0x185c26783a903e9 0x74c36483e10a26 0x165406984590d72 0x249c270411b8abe) (w 0x17dc340862503ce 0x11bc01b83730752 0x4ce22c84cf08da 0x182c1ac847908bd)) (q (w 0xdc1b983a90bf2 0x1b24275846d1496 0x1ae42ca81331036 0x157c22a80d30d8a) (w 0x77c0b2413f81ca 0x16e453d8877006a 0x4fc22384050a5a 0xd641b983a90c26))) (q (q (w 0x13ac525846d006e 0x206c36486a50a12 0x1ae433d86c50266 0x165406986bd0ae2) (w 0x13ec08d86b70abe 0x55a01bc45501ca 0x102c0578035042e 0x157c2368359085e)) (q (w 0xdc22a849506f2 0x34c35e857101ca 0x4d414986b48237 0x206c13081dd0b6e) (w 0x1b2409e858d01f2 0x13d427984eb133a 0x5bc32e811b099e 0xdc24a849706fe)))))) (q (q (q (q (q (w 0x115433d80e50abe 0x35407840378ae2 0x131c35b40e580ca 0xd601a80d30d7a) (w 0xa742478547082d 0xd406b857112f6 0x1b144064035806e 0x128435b86c90d72)) (q (w 0x3e601a86b5006e 0xb1441880a30511 0x98429a826701ba 0xd435a86b90d8a) (w 0x1b242c38a05086e 0x34c35e80370942 0x1042d940dd87a6 0x37208dc293052a))) (q (q (w 0x161c502811b04c6 0x11e435c86c5086e 0x1af401b84a10d92 0x37601a86b501a6) (w 0x4ce1de855f0511 0x1af413085351086 0x37436580f901a6 0x15dc5018904826b)) (q (w 0x4cc051813f87c2 0x1b2423c86b90d8a 0x37436580f90942 0x4d414982950082) (w 0x1af401b80350d6a 0x18a430f413381a6 0x16b420b84690702 0x4cc2a7855504de)))) (q (q (q (w 0xbbc01b8571077a 0x374365855f01f2 0x1fc4073813e81bb 0x3743b887f10082) (w 0x1b2423c86b90d8a 0x34c35e80370942 0x117a06ec0350d6a 0x72c1ad80f98c16)) (q (w 0x249c4f981e70c2e 0xc1418183e11036 0xd435a80dd0b6e 0x11e401b84a10d92) (w 0x34c35e86b90d8a 0xdec031403588b2 0x22141c5801b010e 0xd6c42885dd0816))) (q (q (w 0x79c30b81cb0856 0xf8440d892713e6 0x34c35e86b90d8a 0xd422c86c309fa) (w 0xac43e78532806f 0x247435b86b50556 0x34c35e86a11442 0x1b0c27e80638cba)) (q (w 0xe0c2bb88e0810f 0x1b0c27e83e101bb 0x37627e80dc8267 0xd40438133006d) (w 0x1ad41bc82b2806f 0x21e17b83050416 0x1e2c365855f0f69 0xdc364867b010e))))) (q (q (q (q (w 0x1b0c32e85030406 0x8140414087806a 0x23842af84eb0b5a 0x1e2c2dc86cb0b0a) (w 0x1b2404386b70602 0xd43618503006e 0x21e1d285ac8107 0x43a099c5b90b0a)) (q (w 0x49c08a80f3085e 0x1e6c0f282350c7e 0x1ae4362831d10a2 0x38417b80d30d7a) (w 0x2982079c2c503b6 0x153451f887f02de 0x29ec07080f30b5a 0x1b0c031813305ee))) (q (q (w 0xf641c540638cba 0x175c19140f386b6 0xde4079879b0246 0x1ae436280d1082e) (w 0x16dc32e80d30d7a 0x1f4a087c54d0a86 0x4ce13383c70672 0x4cc35a86410ad5)) (q (w 0x178c08781c70162 0x3cc30986150bde 0x1534068841706f2 0x1ae433d86c50a86) (w 0x197406986bd0d86 0x16dc04385b70b62 0x2bc3eb406380c6 0x1e6421782c5077a)))) (q (q (q (w 0x116403186b714ea 0xd404180d30d7a 0xdc36484eb0abe 0x1394080885080c7) (w 0x20041bd81ef120a 0x161c2168493069a 0x1b1401b80630d96 0x116406986bd0d72)) (q (w 0x238201ac0350d86 0x11ba01bc8e9040a 0x1afa031c46d1222 0x36c20b4035806a) (w 0x25d2041c57507f2 0x21e012815106b6 0x1063f880410ee1 0x165406984410069))) (q (q (w 0x22604489048163 0x1f5c0f480870815 0x1ae436280af1026 0x1af401a842908b2) (w 0x5fc08d408781a6 0x1ad40e482ab055a 0x1b1418d853305ca 0xc9a06dc6bf0d72)) (q (w 0x48c43b8a5311d2 0x36e36280db0d6e 0x406124896f0d91 0x3d435b810b023a) (w 0x78c0f682d903de 0x1b2c33d80db038e 0x241432e80870162 0x184c1f7852d0a6a))))))))) (q (q (q (q (q (q (q (q (w 0xd6c30886050bd2 0x10a436285cd0816 0x1ae406986bd006a 0x79408086b681b7) (w 0x44408e812303e2 0x19ec0e380f5021a 0x21dc4df40f58cba 0x179c35a85330d6e)) (q (w 0x184c2f480db01ea 0x102c1f7835b0c22 0x1b2c35c86c50b9a 0x197404380b10d7e) (w 0x34c35e80350852 0x1ad42ba856a81b7 0x1adc13a811481eb 0x10fc08e8123084a))) (q (q (w 0x21c33d83a910a2 0x1afc01a865d01a2 0x18fa01ac0d30d7a 0x13441368121112e) (w 0x92413a82890d92 0x197433d83bd0252 0x2c4365855f010e 0x40635b80d30d7a)) (q (w 0x42e19388dd14a5 0x48c17f898f0c26 0x34407a80350202 0x1b1432e80db0146) (w 0x1b2c2af86bf0d72 0x3e201ac0870162 0x9dc2f840878bf2 0x1a3420583930042)))) (q (q (q (w 0x20043ba84dd09be 0x1ae436286cb085a 0x1af401a86c103ae 0xfc2e540b181a6) (w 0x1a6407985eb0722 0x3ce0f7846481b7 0x117a07ac25b0d19 0x17e4484860b088e)) (q (w 0xfaa07cc42b11da 0x23b401083ef01b6 0x1fdc20587eb08b6 0x10ac223808681b7) (w 0x36a043c90906da 0x1a344be81eb015e 0x75c05880870b2a 0x1af435c86c5085e))) (q (q (w 0x143c01a86c101a6 0x2c41f086c88163 0x1014056825e81b7 0xe4401f842f12fa) (w 0x34c35e80db0716 0x1b2436280350d82 0x1b0406981d70162 0x11421e4035806a)) (q (w 0x2b60ad8284808b 0x105c233838108ad 0xf1421f83f7027a 0x13f452140b18882) (w 0xe2c00d80c681a7 0x13c301401b8722 0x12941fd84a5071a 0x31e49d86e8809f))))) (q (q (q (q (w 0x21a06dc42f0dd1 0x49c526408786be 0xb42b4873a8203 0xa4c0bc8780821b) (w 0xcd419d82f70f16 0x1bac13082510282 0x14c423e81fd050a 0x2004162874309ba)) (q (w 0x1cfc475877511ce 0xf44016873b0d2e 0x1cac05b8035017a 0x43621a88d5021a) (w 0x25ac43180810e79 0x49437585530976 0x15740668035118a 0x2f405b855908fa))) (q (q (w 0x23541de83cf0af2 0x4343a381cd0e86 0x19a4004802d0e76 0x20445c872a8103) (w 0x2060a0802d0e76 0x1cac05b86790069 0xf9c090844d085e 0x1d0c0a080810c96)) (q (w 0x2060868747039a 0x10bc3f783670a35 0x2f4161872b0072 0x1cfc04082850146) (w 0x1d1c1de802d0e76 0x70c01a4081821a 0xf3c1de8288819b 0x43e0ae8034821b)))) (q (q (q (w 0xdf2088c98d0051 0x9040bc86010c32 0x5042dc850f0352 0xd1414282f70b86) (w 0x23f43ba82c50676 0x8a42ca85790636 0x109a08ac8dd0b0e 0x1bc04281150b2a)) (q (w 0x106408880ed00aa 0x15541444111806a 0xb142ae84170a7e 0x1242ca84270eea) (w 0x106407680e90222 0x4b43dc863881d3 0x20407481290223 0x45648c828481d3))) (q (q (w 0x6b40a0843501da 0x3a601a805501d2 0x46e059826f0515 0x1bb416283d30511) (w 0x2cc13785690eea 0x106431b80c70dd2 0x1ee432140c78b2a 0x1a60638069024b)) (q (w 0x23a433584dd0f01 0x69c2c385b91002 0x109c47585910282 0x1ca42e1850f01da) (w 0xa423e806f025a 0xbdc2d082ed08f2 0x22bc185816f032e 0x14cc06b85df0a5e)))))) (q (q (q (q (q (w 0x15e403488b504d6 0x1a602a8595006a 0x19402385df0249 0x3a4413806901aa) (w 0xbb40b040698102 0x31e01c890480df 0x31a074c6830e5e 0x31e21a80a3104e)) (q (w 0x2e431b85330cc9 0x31e04080c70166 0xecc25f88eb0bcd 0x14b42cd81ef0816) (w 0x28c063882f080e 0xf7c39740c7886a 0x148439681c509ba 0x14740fd80bf0956))) (q (q (w 0xbdc048808b0b72 0x14f419d80750c76 0x1dd416281ef0cce 0x143c12c83a70b0e) (w 0x1a4c39880b911d6 0x192409682910712 0x2f421a82d10f72 0xb0419881188117)) (q (w 0x199c29e80bf80ea 0x49632480ed825a 0x1ee4092808b1001 0x22e05e8389086a) (w 0x49637485330ccd 0x31c1c480d50116 0x22e0348081017a 0x47409689330899)))) (q (q (q (w 0x3c40688666818f 0x165420c8427018e 0x19ac0b381148267 0x35421685690cca) (w 0x4cc07880d10196 0x11341f186388197 0x32c08e8129025a 0xcaa065c133085a)) (q (w 0x22c06541158252 0x14c2034c08100d2 0x22e1e783bd01d6 0x32e1af842f0a35) (w 0x1a400783bd0cd6 0x32c206864c8267 0x4cc09482490886 0x1a40078489077a))) (q (q (w 0x3c402484168197 0x9bc0b3863301aa 0x434142855d0aaa 0x10bc4824049877a) (w 0x18cc01c844306ca 0x4ce05180b90166 0x4cc024811d0fd9 0x1a400780cb0886)) (q (w 0x216425b40498102 0x4a404583bf0776 0x114c0198989067a 0x16fc08b84eb09a6) (w 0xf3c2bc80cb0092 0x1a40078489077a 0x16fc269404987fa 0x19cc43880e88117))))) (q (q (q (q (w 0x35426780b10ae2 0xafc31982870b4e 0x2e4059875b04da 0x10a411487ad0146) (w 0x89c2538345051e 0xff41de83cf03ee 0x2c6244812d0116 0x682065c3e10ce5)) (q (w 0x16dc2f3829306b6 0x14d440d85190466 0x11544e3847e81d3 0x19b40b781770ae2) (w 0x249c2db84fd0526 0x14b41f780e90a22 0x39424f40e98a6a 0x198407484070146))) (q (q (w 0x23ac06583650ce6 0x4b404583bd006a 0x1a400780490912 0x4b405f40cb8102) (w 0x2cc137810c817f 0x3a60b3862881cb 0x3a431980d1017d 0x4b404580e5077a)) (q (w 0x10bc065410d8912 0x1a400780b1021a 0x14ba058c0490102 0x18cc06a80b10b42) (w 0x3941de808101d2 0x1224024812d0116 0xf72058c069001e 0x102418388c50f56)))) (q (q (q (w 0x1dc03940cb84d6 0x1c03282c10632 0x8840ee4007825a 0xa40378629005e) (w 0xcec06580070c66 0x20405885af0f5a 0x22c07283bd079e 0x3c2448049025a)) (q (w 0x27ec485402f80d2 0x4941f083e90c1a 0x1924458812100c2 0x12639a87310072) (w 0x21420c80d501d9 0xd447584190092 0x199a024c081005e 0x18cc0148419022a))) (q (q (w 0xef404080490712 0xbc034800f01ca 0xcc21480c68053 0x122401485bf0116) (w 0x1a400783bd0832 0x1e22014c02f0102 0xd6c24182d105c6 0x158c20588230e92)) (q (w 0x1374281879a805f 0x200416882e310c2 0x23ac017872d0e5e 0x28c2ca84350996) (w 0x5bc3ba82c5050a 0x1edc0dd84a9095e 0xa405b843504aa 0x199c2b1866a805f))))))) (q (q (q (q (q (q (w 0x10d43ba82c50c76 0x4e40aa815d0067 0xa405b8255005e 0xf8c3468648805f) (w 0xf3c2da866b089a 0x4b408e80b70b52 0x50400784890116 0x18607585988093)) (q (w 0x86c2a7826d0a09 0x10a402481bb050e 0x16fc045833d00c2 0x3c1e783bd0912) (w 0xbe0148255005e 0x95414281550065 0x2cc2928015016e 0x12417680328093))) (q (q (w 0x3c05b82550a4a 0x663dc80188067 0x6405980150065 0xbc036806b00ce) (w 0x22a00cc00f0052 0xbc07780190912 0x18cc06a812e8033 0xbe07283bd015a)) (q (w 0x18ea019c42f0ccd 0x5743c882870e36 0x1261de83cf071a 0xfec0dd818f0969) (w 0x19c04e863b02aa 0x146415483e480c3 0x1841148791124e 0x10bc39a872d07c2)))) (q (q (q (w 0x2e431980330092 0x10a404e88eb005e 0x2dc21380e5077a 0x2dc01940498af2) (w 0x194a019c0490252 0x126019811d025a 0x199a032c3750ca5 0xa1c0a0866b0d1a)) (q (w 0xcec003838d04da 0xef41e7806504a6 0x39405c8633016e 0x19612982c0800f) (w 0xc625580310401 0x18ec030815509ea 0x1861de83cf013a 0x1a639a8889124d))) (q (q (w 0x142c0268499120a 0x6d41b2807f0232 0x90c1368287035e 0x18411483310f22) (w 0x1c43e80650886 0x18cc01c80d50b8e 0x12401780a30172 0x2dc1e783bd01ca)) (q (w 0x1e0198579013a 0x94c01983750899 0x170c3c882e710fa 0x110c04e8579000e) (w 0x4441a2402f84a6 0x2743ba82c510fa 0x15e42e18033005e 0xa400c8007001e))))) (q (q (q (q (w 0x239c3a840078102 0x6604080070836 0x20400c841b0ec9 0x21ec1a54019800e) (w 0x171433a812910fa 0x106c2e189bd009e 0x165400c849d02ba 0x660408007013a)) (q (w 0x1e4431980610ce9 0xef404e838d01d2 0x1d42014c0b701ca 0x106c39b80290226) (w 0x2dc00c800f077a 0x24aa00cc081000e 0x20400c80b70836 0x15b42ed4019800e))) (q (q (w 0x55433e82848053 0x19d421786ad0c76 0xd7c49e80b70e6e 0xbe05b8737085e) (w 0x57425789bd0385 0x16d433a4033893a 0xbc356800f07aa 0x95401480330ea2)) (q (w 0x6600380810032 0x22c014c1290ce9 0x2fc113402f8d5a 0xcc3e086548067) (w 0xf8406a86ad085e 0x19d400380810eca 0x3a40728725005e 0x20420c87370ea2)))) (q (q (q (w 0xd64538402f800e 0xc2405181630816 0x165c33a84cf04ea 0x10b41e986ad067e) (w 0xa42c384190e6e 0x19d2019c00f0b86 0xa635680290fbe 0xc240b184ef0061)) (q (w 0x1ab401483310cea 0x1f02014c3d30832 0xcec12c865507c6 0x106439b842d01d6) (w 0x1d8c33a40318052 0xc4144826d04a2 0xbc00780330052 0xf4c35680190102))) (q (q (w 0x3a00cc0070ea2 0x6416283bd109a 0xa606b84a28033 0xb141de8775001d) (w 0x1cdc217835f0a36 0x1c04080190832 0xa22003c0810836 0xd200cc53b0a9e)) (q (w 0x106c004402f80ce 0x6fc01a40318af2 0x1260b787f08067 0x28420080f50d75) (w 0x13601a813706be 0x1eaa027c4f11331 0x109c3ba406183f6 0x39c020890480cb)))))) (q (q (q (q (q (w 0x1be257878480cf 0x1a3435d80f301f1 0xd1c0be814706be 0x160a039c0350c3a) (w 0x1de18a811f0952 0xc5203fc69b06ed 0x10b43b584cf12ce 0x21615383148103)) (q (w 0x20d2045c35100fe 0x22c04083d305c2 0x24441ac86330c46 0x1f62040c35100fe) (w 0x18541c8838b0c1a 0x133c4008431088e 0xc5403b8463006a 0xd1c30e86330182))) (q (q (w 0xd44040891106b2 0x1fc1a8808500fe 0x1c03b804c80ff 0x16fc03f83f30c42) (w 0x18bc08f81d90c66 0x13c2a185d2809b 0xe8c49486330b7e 0x1341ce83970c5e)) (q (w 0x13c263862a809f 0x157c275847502d2 0x1fc1ab863300de 0x13e317869b0c46) (w 0x188434d80730c45 0x131c311404f809e 0xba4332406f8d36 0x18cc037862b0b7e)))) (q (q (q (w 0x13e027804d0c5e 0x362026c0150099 0x15242d5406f81c2 0x1de2af83be80e7) (w 0x1392040c8fb0919 0x82401b4085897e 0x22e47584e6806f 0x14ec24582bb0031)) (q (w 0x92c01a40198a9e 0x2861268034813b 0xd2056c1550069 0x94c01a40b18486) (w 0x2fe12a8034816f 0xd2060c4af0069 0x12a401a40c7894a 0x36612b80348197))) (q (q (w 0xd2072c2450069 0x1ac01a406d80da 0x39e0ad803480d7 0xd2074c1850069) (w 0x62401a40ed830e 0x3ce0c6803481df 0xd207ac1590069 0x62c01a40f982be)) (q (w 0x4460de8034821b 0xd2089c1bb0069 0x66c0cb40358382 0x4960cd816a822f) (w 0x972096c19b0971 0x48c428412f8a1e 0x1a0c4f481eb11da 0xd7c04385d30ae2))))) (q (q (q (q (w 0xd1c30e80070c56 0xe8c494804f02fa 0x18840268397073a 0x1a043c69b0c46) (w 0x99c03e4133809e 0x8c43ee83cb0fa6 0x5f430e8179034a 0x4cc31584750282)) (q (w 0x11b43a086830182 0xd5c03f863309d6 0x21c027862f079e 0x15d403784a280fb) (w 0x155c2c781dd0cca 0x1f431b857504d6 0x1fc1ab80870136 0x24a41aa804f079e))) (q (q (w 0x1341cb839d0746 0xd1c0c9404d8c5e 0x2894026404f809a 0x18ac00386370c46) (w 0xd541a9887f009e 0x11c2027c4190cca 0x32c088406f8772 0x2fc09c813b062a)) (q (w 0x9ac23e407d823e 0x26e0278634810f 0x1ba05fc007023e 0x13c09c83150942) (w 0x1fc319842d0c6a 0x188434d8623009a 0xee01d808a809f 0x13c0a3842d0d19)))) (q (q (q (w 0x2fc34d8623009a 0x13403e809a809b 0xd24442404d8c66 0x1ac27f804c809f) (w 0x1f62ba80fa80df 0x113203fc22d0a29 0x3940ee409b8d46 0x3402640a18142)) (q (w 0x19da006c0170026 0x3cc03e4013902e 0x1f60738480802f 0x20fa05fc0d90199) (w 0x366063845501f2 0x39e05c80e70509 0x15aa037c0f300dd 0x28a401940f987a2))) (q (q (w 0xf0c01a40fb819a 0xd208fc29d0546 0x1e4a01ac0f30196 0xca011c0250046) (w 0x15c42d4025823e 0x29435487fd0352 0xcd416f82cd11a6 0x53439081471356)) (q (w 0x2b4066405784c6 0x11e076804703ba 0x13ac29180770f31 0x284208fc43b0942) (w 0x442099c0cb01de 0x5bc4224047808e 0xbc035804c8223 0x102209bc273026b)))))))) (q (q (q (q (q (q (w 0x2cc24d4139815a 0x38c2ef40c98192 0xbcc09c40e3821a 0xbdc51e4139879e) (w 0x4f611783928277 0x2a605484030035 0x221209fc1e30eb9 0x13200ec023003a)) (q (w 0x2e00a800b0022 0xa0c3c183b311d9 0x3ea008c70f1206 0x9200ac03300a6) (w 0x11ec07980d700de 0x5a011c0c708aa 0x26dc142401784d6 0x11bc239812b0782))) (q (q (w 0x1154063810f07a6 0x774136828a80a7 0x43c1e981330256 0x32c00584550846) (w 0x4ce136828680df 0x51e46f88eb05f1 0x45a0a6c37b1051 0xfbc29b4155843a)) (q (w 0x12c0aa415784d2 0x56600386e482ab 0xa5a0adc0d70549 0x271a0aec269012e) (w 0x7bc2cb415f80b6 0xb6c19441618b36 0x1f7452941658462 0x2ee05d804c82cf)))) (q (q (q (w 0x16c401189850cc1 0xd7c30b866b069e 0x1854306845f07fe 0x15c423c86670856) (w 0x28840c0416987c2 0x1e6c2fa886f10c2 0x1ea4219861b0d02 0x1cbc44480371036)) (q (w 0xf84226842f00d2 0x21fc37a403794fa 0xe4242838502fe 0x24144118673070e) (w 0x10bc057844d0816 0xfdc1cf87350eae 0xccc01b406994fa 0x147a034c06907c2))) (q (q (w 0x206a0b5c0f3061a 0x1f3422e8a550a02 0x5ac374816d8f26 0x23437e81150146) (w 0x184c304842f003e 0xde441683ad0c2a 0x34407b8417026a 0x10d43df8a7d02d2)) (q (w 0xf842268429084e 0x7e034857107ee 0x157c37a81b908e5 0x1d3c01180c708aa) (w 0x1d9c205897d06b2 0x1cd421780af1032 0x23ac0348571003e 0xe3c1bc8082803f))))) (q (q (q (q (w 0x105a034c055026a 0x15c406b80f30f7a 0x31c376408386fe 0x13ec2d88985092a) (w 0x185c1a783ed0aa2 0x185406881b3082e 0x26c21581690152 0x15c423c83e1085a)) (q (w 0x17d40c187f08137 0x206c30785010b6e 0x167c1da845f007e 0xfe1f083b1075a) (w 0xb1452a88dd0f29 0x4d408a80a30f9a 0x153429f83f90dfa 0xfc20b82f90c26))) (q (q (w 0x5a406d809b01a2 0x113421a84270106 0xdfc2b8847907c2 0xf842268435006e) (w 0x24201fca7d11d6 0x49c03d8709016e 0x110c33989a900da 0x2014226853507ae)) (q (w 0xfc39a842f015e 0x9e2006c01f001a 0x29408486a705ba 0x98c00e836902da) (w 0x199c37e816b01b6 0xdc23c845f09a2 0x10d42f186090c1a 0x113404686150c26)))) (q (q (q (w 0x18ea00fc8eb07c2 0x24403880790ff2 0x49c38480b70126 0x110c33989a900da) (w 0x11343b3853507ae 0x10bc0578819100a 0xea453e801f0e6a 0x3c2006c00b001a)) (q (w 0x4a4124401f81ae 0x204c54587d6806f 0x22400080af12fa 0x18542f787ed088e) (w 0x642888eb0c26 0xbdc3b08129075d 0xe6c2dc8a250e0a 0x131426088270cde))) (q (q (w 0x6005800d0002 0xd422c80110e5d 0x36c0f0836900d2 0x21dc05280ab0036) (w 0xc8c103898f0452 0x205c28782d50e2e 0xe4c30a86090c26 0x113453187310e1e)) (q (w 0xd600580368023 0x21dc05281e5123d 0xc8c103844705f6 0x1bf416a87170022) (w 0x184433385e9006a 0x298c38787310c26 0x3400088170e72 0x13041cd88268003)))))) (q (q (q (q (w 0x209428b400d898a 0x7e034801e8023 0x4617b85b70021 0x147c19d80e90ff1) (w 0x115406388c8806f 0x13f452a86ef04fe 0x157c37a86170706 0xd6c40f80350c26)) (q (w 0x1be429a852d06b2 0x2064402840b12fa 0x262c05786610dca 0x185c0118948807f) (w 0x25f4339835b0cd6 0x2bc40c88810816 0x15d44c580130cc6 0x8c38140138016))) (q (q (w 0xe12011c5751012 0x5ac186864f0202 0x16401e84850046 0xfb443f8379071e) (w 0x208c203840b120a 0x38400f80a30ace 0x112c01f811d0026 0x209c00081230892)) (q (w 0x7e09180008027 0x8e00088f70025 0x19c20582df053d 0x1c1401ec0af151a) (w 0xd6c2f3403f91d6 0xf6475803c80b3 0x29f426580350cdd 0x7c011803f007a)))) (q (q (q (w 0xc3401b40138026 0x124089401f8016 0x1e4c16281410022 0xf8400f86e90f9a) (w 0x28c39c80350e6a 0x2dc0368115102e 0x48433386fd0c92 0x408e80130246)) (q (w 0xe2c0af838e8003 0x16c0bd81a88023 0x50416288a08027 0x5cc3cd402386b2) (w 0x14b41ad82cd00b6 0x201420587d7120a 0x10bc41380af0e0e 0x28e201bc00111d6))) (w 0x136c17f81b10082 0x164205403d801a 0xfe0578707100a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,118211727499304),(1,3911052053486217125932),(2,19949563667631989871132676),(3,1581108),(4,1753208),(5,163),(6,876609),(7,16912449588),(8,3911092593579914502162),(9,56627600588807),(10,70126183936238790938525736),(11,1040449723703918632),(12,1130499174854459444),(13,15089796977652427563026),(14,62126098391045),(15,626462646762474173368555003944),(17,76473450452699245474979877),(18,74357498019799896817729576),(19,61026586763311),(20,1108003718115483700),(22,15369682996),(23,9195020328),(24,249),(25,1044926384022028328),(26,139104395731103),(27,968390473821896757),(29,12645591752708),(30,19949674348098082939486212),(31,32039928803539491588841513),(32,34088551882759),(34,62125024354311),(35,574460399773021121163970379816),(38,9798992004),(39,224307955761160),(40,1080960678263660679),(41,76171182113334440822734888),(43,277330609060684544903332929577),(46,4169455108547508912174),(48,4361171204643180596307672125546631),(49,73753182904656193364574342),(50,138552693203004),(53,9195003944),(54,9731907624),(55,74357830277400644479778856),(57,968382783818195111),(59,9335137995816192155860),(62,959367334869762088),(63,62129655111721),(64,9076667379610174193814),(66,4132561619851005149228),(67,117110606323764),(69,12645591728132),(71,7584055313),(76,15436669071),(78,106114751766568),(79,954868682508107837),(80,1085469776657268776),(86,95118829191208),(88,106114751782952),(89,10000425012),(91,106114751537192),(92,10000310324),(93,117107988775046),(94,14295408692),(95,8892375568811239211048),(96,132506789388328),(99,128108608659496),(100,9076897068139576188980),(101,132506789404712),(102,1044931881580167208),(105,62129319690278),(108,1040457422299242536),(109,116560447119414),(110,62129319837743),(111,62129319518225),(113,968374534258720808),(114,132503030849576),(115,103363018915880),(116,100617059360808),(118,96218475716648),(119,127005338427432),(121,127005875298344),(122,125905692565544),(124,9076757451601110794292),(125,70126183859667699789512744),(126,65893320078456071595901070),(129,8388878357),(133,122105418783589237803900960),(134,100616522227752),(135,125905154768936),(136,91812912341014),(137,792724804889280552),(139,1035923583015108649),(141,134151425646644),(143,633901773564576426993888272546),(146,1026915284114505769),(149,73753035317191154599231637),(150,1117024664621465641),(151,9150684064770681020433),(152,222108194734179),(153,1098981675722113076),(154,9799016488),(155,100617327550504),(156,1139511322648936488),(157,122108554946278740065689632),(158,34156065456166760536817713),(159,62127776178221),(162,2150098843603716500108249126813702),(163,4169441588952466645024),(166,62129319518215),(167,10773132750418941878276),(168,10773348923201055662084),(169,563012081197359145),(170,126455045546025),(171,549493036313665555),(172,100059853537332),(173,1108003718585311284),(174,30239120072723),(176,68727664771117),(177,125905692565556),(178,562985690569449504),(179,122105418954727672911421489),(186,2150190453584585897409895756611588),(201,8389148737),(204,1035932929870848134),(229,1769972931565568044),(238,102266259734690),(249,9003042556542897758381),(262,30239925592079),(264,2292184664060767528668248936874000),(266,4058562949632722518030),(267,4888650045273899197649841059971124),(273,55531041890345),(274,125906363392052),(277,35737282355232),(283,14363033721),(287,14362288213),(295,571986635831251618216702820497),(309,12282388532),(310,12550823988),(322,103365100077108),(325,1098976176620339252),(334,104465886920854),(343,255045269911689222631270432772),(346,32989308706842),(347,309517049491808618392865570848),(355,12282159236),(361,292763115857379348),(373,139100906020916),(382,14905446628855638204448),(387,1098981675117879348),(393,9076766414815403368486),(399,3800484178484686872608),(407,35738288988177),(437,55531914272813),(438,59380406648917),(440,72543150028157623897014408),(452,81922609545268),(464,14905446623357811671084),(469,11953940565910712549380),(475,508962289404715020),(484,58278545989673),(487,16980549684),(488,16443416628),(489,16443547700),(493,14610330271414403678249),(516,1098981675453677620),(519,74357940741653817556369460),(520,135800693096500),(522,1153060604707446836),(528,76473782561672966346342588),(531,16913170525),(539,68727060734029),(540,68725181480980),(541,9335137994714264248482),(559,179227241087044),(565,110016824881920224040419396),(571,463926290647785513),(576,117110270623796),(581,1098976177224319028),(584,1139514621251829812),(589,74357940782199408342237236),(593,1107986125392363572),(597,124807187562548),(606,22542538678277),(609,15301697621),(611,5704785973),(613,16912310364),(618,56628540227631),(621,30240126918697),(625,117661972275253),(628,37480722248663321169739820),(630,124805576818740),(646,14905446628855503986720),(653,6936430685860395515956),(655,118210252169382),(660,134698496589876),(665,968380035038961716),(675,118211661512887),(677,118207835955252),(692,68726255427636),(699,62127776063527),(703,463904850171043881),(718,117110606028852),(722,9113736533434378256436),(743,1769950938648330244),(744,1787965337157812228),(746,1751958533056086060),(751,968374536339898420),(753,3252503),(755,32039670540120758696730668),(758,3252517),(761,262474118076930293647676858374),(765,1783483730447679532),(766,1819512527466643500),(767,1842030525603495980),(772,3252549),(774,3252551),(777,222658218786882),(778,217710416461890),(779,37480869867665102736031810),(797,7121289985950399873183),(800,9076694401207132921908),(808,62126769479721),(812,269902968493016439419597848596),(824,382836208453361669),(832,4575283477620034388012),(836,571993285661066193087746924678),(838,55531511914532),(844,55531042119757),(846,68725181620256),(847,8389238816),(851,1252034784960856082),(907,35737685065760),(911,463901001746030614),(940,1135033556780195901),(951,50583239565331),(952,34088551882774),(954,8389361724),(955,1237124),(963,968380035039117471),(969,30240126828564),(973,3911052053485881507884),(980,62129789599789),(988,1024017),(998,32989040254996),(1003,414377898989232148),(1005,37480832969660160073408558),(1010,9002970490152766570589),(1012,32989040255012),(1013,55531511914578),(1016,34088551882790),(1019,486444291267928132),(1020,1139516821281816738),(1022,454892702644117542),(1024,8389492828),(1025,69822587372734632858738833),(1028,1026926273861558336),(1029,7584055328),(1033,414377898519330836),(1035,1024053),(1036,8389304373),(1037,7584202860),(1039,1026920776303419446),(1043,876598),(1058,30240126844950),(1065,2039892),(1067,105565935476894),(1069,277330607695589446404865884176),(1080,62129655570480),(1082,68727060865084),(1083,1819512527936544812),(1087,968389381894627487),(1090,7583858696),(1091,9445872513900143747260),(1092,1080990368634101844),(1101,7010550965916021211281),(1108,824254949814952086),(1118,1135007166018068534),(1127,508942496047636512),(1129,32038969437732522441342982),(1141,67),(1143,1745016),(1146,13503566162689427750958),(1154,477432143740567558),(1171,7584202800),(1203,9003096605238333579428),(1214,55531511914516),(1223,4362567735),(1224,4362526773),(1232,549501283858915383),(1234,9335137996365948010660),(1247,4362584124),(1250,7932955736241568268438),(1268,56631627382820),(1269,562985691710447648),(1272,716154814057291912),(1274,860288145685758111),(1275,8523265057398753345686),(1293,7584055361),(1296,7382458423),(1314,124807321936022),(1317,1139543212379906212),(1318,7637807818416556523665),(1319,62127776047141),(1322,1819512527668027438),(1324,7342659913237203697799),(1325,9335137974922383736991),(1328,109408789782566),(1329,630816),(1330,106115154362527),(1331,495452587550908438),(1332,508963386433019926),(1342,1966187),(1350,46733271162933)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2635751 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x2a343c980230815 0x130c2658705015e 0x1dbc01e803f14fa 0xdc33888eb085e) (w 0x8b449340238002 0x23bc39b40378a02 0x214a024c42f007b 0xa82024c049085e)) (q (w 0x2c4fa81dd04e2 0x19e216870c80b3 0x1bf2034c42f0df9 0x296443f406780ce) (w 0x8342bb821480e3 0x216c0d5407b860a 0x165c1ad80848107 0x5544e240898816))) (q (q (w 0x23604c887f0aaa 0x1c608c80710d11 0x772048c8190e6d 0x2c3fc40938016) (w 0x26e00584908133 0x27d2054c00b0c75 0x2c52d40f78016 0x42600589f68203)) (q (w 0x10ea08ac00b1005 0x2c32041558016 0x66005801882bf 0x11a050c00b0141) (w 0x2c08f40478016 0x33406381988017 0xcec05480f50226 0x1e452683708153)))) (q (q (q (w 0x1440548099061e 0x19d403680b701a2 0x202c08e81210caa 0x202028c7650092) (w 0x4a400f809d0162 0x1442ba80d70cea 0x1244be401f8e16 0xf400f8751015e)) (q (w 0x1d7c024803e803f 0x93c038403f8e46 0x146084819105e2 0x23408c4071861a) (w 0xc342a3851f00e2 0x1bdc06b86750252 0x1c2c00f803d007e 0x1da44778090803f))) (q (q (w 0x113200fc01f007b 0x7c1f081230092 0xd433a401f8eca 0x7e01e870b003e) (w 0x98c05280ab0009 0x2bc16a87d6800b 0x12400f84190e6e 0x226c04c401f8836)) (q (w 0xa8c09b8024807b 0x962b980cb01e6 0x1fa01fc0b50175 0x18241d540498d02) (w 0xe601c804c80e3 0x184a004c01f0011 0xedc309401f94c6 0x1e600f8107020a))))) (q (q (q (q (w 0x9e131802700f5 0x1e6475807914a9 0x74131827d02a2 0x117a03dc5fb0bda) (w 0x2984039407f8766 0x1e1c070829d02de 0x1cd2039c4fd061a 0x6c30740818046)) (q (w 0x293c140401b88be 0x1243cd408d827e 0x246011872e8093 0x1ba204ec0230e71) (w 0x5d404140a98046 0x1f340f487928107 0x2d6091801e8163 0xb5405a88770645))) (q (q (w 0xb3413d40bb8246 0x4ec3a140cb84ca 0x9414e80b50246 0x1bac0798669019e) (w 0x264420c882711d6 0x44c0618110804b 0x3d603680b701e2 0x94082c4190dfd)) (q (w 0xd601a8668820f 0x205c08384190e8e 0xd643f2808e8223 0x1b444283f50c96) (w 0x192a02ac055026a 0x52c07a85f3008a 0x1cec03c87e90282 0x21143b880d90606)))) (q (q (q (w 0x15407880c30eee 0x205c3a385610e7e 0x19a409483e1004e 0x1ea022c10708f2) (w 0x28c13d808d0196 0x1d0c1f08027008a 0x106408882630e7e 0x3cc5328668804f)) (q (w 0x9401381050dd6 0x2411b80258832 0x1bfa012c0250002 0x48400f40279322) (w 0x1ea42fe8211008b 0x13f41f080799442 0x1ee13184d511d6 0xc6c03d80350e85))) (q (q (w 0x9439e873f004e 0x27c2013c8170e8e 0x8d4051864b00da 0x48c05d871705a6) (w 0x1cfc4758669019e 0x3c201ac0270dd6 0x4343a1803f00aa 0x33c53281010252)) (q (w 0x9c37587470ac2 0x19a440b80350dfe 0xf9c325403f89c6 0xcec11480b70a2e) (w 0x3a43a1809909fa 0x2994080830d0252 0x1bac3a386ff0e7a 0xd4012803f004e)))))) (q (q (q (q (q (w 0x106400040258cd2 0x264437e4001804a 0x9620c80230dd2 0x23ac091801f0a19) (w 0x8c37e80278002 0x10640128291104e 0x10640118666804b 0xfe20c809c806b)) (q (w 0x17ec01d837b00e1 0x2940558143028a 0xd0416287cd0fd2 0x1cb417b830302aa) (w 0x1c7c2bf84770e62 0x136c47580910046 0x942df81290002 0x205c01a8419007e))) (q (q (w 0x6742ff804e80ab 0x234c05880cb033e 0x23ac3f88041000a 0x18a002c00109b6) (w 0x133c2278075012a 0x1924045855f0232 0x74396881b0906 0x8c27e80df029a)) (q (w 0x9409480d10102 0xbdc0bc84770e3e 0xfc20c80010afe 0x10620c8090803b) (w 0xd402088170039 0x15e40008055025a 0x1064054401d8012 0x1cb200ec01d0083)))) (q (q (q (w 0x2042df800b00ae 0x1cc400e800111d6 0x106401180250636 0x17403f84e88017) (w 0xf6c40d87a90c1a 0xf8400283030b6e 0x11e447587390016 0x1cc400084db003a)) (q (w 0x10440b84190046 0x1cc02880908017 0xfc0808a650102 0x35c09485470832) (w 0x2c0128035061a 0x76334800b902e 0x1bac4c8800b0dfd 0x15fc47a40238016))) (q (q (w 0x72c17b85850c5a 0xb7c1668341110e 0x426d8129058a 0x20a012c1550b7e) (w 0xec18185fd008a 0x292c39e871f0afe 0x29405581410286 0x1cec01287cd0fd2)) (q (w 0x1cfc475874300ae 0xc6c3a384db003a 0x234a012c00b0002 0xecc442805b0346) (w 0x206c3d4805d0092 0x1418185b7124e 0x23ac26d802507c2 0x1bac005873f0002))))) (q (q (q (q (w 0x1640b80230016 0x9a011c1010039 0x1bfa012c00b0e7e 0x1d1c00280250046) (w 0x45a011c00b0e86 0x46404c8075022a 0xc3409380011152 0x192c00e8a65019e)) (q (w 0x1d1c2b08579025e 0x2400086510dfe 0x192a004c0050016 0x8a411e833b007a) (w 0x4a4532816f0ffa 0x1cec00e830d019e 0x432886ff0012 0x8c0058747000a))) (q (q (w 0x1cf2004c00b0e56 0x11d408484cf10e2 0x29143a1822903e6 0x33c08081290676) (w 0xd643348141061a 0x102c409855f058a 0x10bc37f873b0fae 0x142638223015e)) (q (w 0x400580090e8e 0x35c07c4001902e 0x420c802c800b 0x13f406e80788013) (w 0x4016400b87c2 0xa540b883a0803b 0x2f400240238532 0x11a002c0010aea)))) (q (q (q (w 0x154420b402581ca 0x284136828b0256 0xbc06a80cd002a 0x43c2d2806f07a6) (w 0x5600080090182 0x9e026806b01f5 0x46c2d2806f002a 0x304087800907a6)) (q (w 0x51a00ac01d0002 0x4cc049402d8246 0xcc20a80ed0136 0xd6000802f019a) (w 0x39c01980ef0135 0xd4026802700d6 0x4f2019c0010236 0x249c19184330592))) (q (q (w 0xf8417f8123089a 0x1cc439a86e91112 0x59c193403591d6 0x1d5c091898f016a) (w 0xb6016803b85fe 0x48c53183e10c2d 0xb437786f509fa 0x2422c8035001a)) (q (w 0x3c01980c711d6 0x542e4810f07a6 0xea016c0010636 0x1dd445e87591342) (w 0x29f42ca88eb0b0e 0xb42ca8053086a 0x5600080150012 0x23ac0008193001d))))))) (q (q (q (q (q (q (w 0x48c05a82fc805b 0xf2201ac8eb001a 0x5447580350de2 0xbc05f8644802b) (w 0x1c08d80270f72 0x43c2d2806f07a6 0x3c00080090182 0x94013402f8002)) (q (w 0x12ac08d809b05d6 0x1694037802f134a 0x304087800907a6 0x1c03440258002) (w 0x1a72013c0010012 0x58404480850206 0x116437e80671002 0x4004800f0b0e))) (q (q (w 0x2412017c001000e 0x28c05c80b30072 0xc4c20240358002 0x13b4208847506b2) (w 0x1c0c0bc800107a6 0xd427583d312ce 0x1c37e8705004e 0xa6201cc0010012)) (q (w 0x17840628a670b6e 0x241402f815d0b9e 0x4e0bc80130352 0x142404d80190841) (w 0x4c381821700ee 0x9c01a80390282 0xf4c00386fd0e0a 0x940ac802f09d6)))) (q (q (q (w 0x447580090a1e 0x400386fe8027 0x2e00587028033 0x24384870500a6) (w 0x31c00540258002 0xf4c08780250066 0x1c24382815911d6 0x1a9a005c001000e)) (q (w 0x8c2f1809704ce 0x185432c879b0006 0x10dc40081530c26 0xf84382800f00ce) (w 0xe00086fd006e 0x241425e815d0115 0x8e0a6817914d2 0x6e20580a70035))) (q (q (w 0x440bb80430531 0x16c42db81570ba2 0x184c30b86150262 0x8c00d836106b6) (w 0xf840018595004e 0x1c1438485c90016 0x23ac22c80070dfa 0x64009800902b2)) (q (w 0xe0188001002a 0x2ca005c0010509 0x405c40118002 0x56000814e8027) (w 0xf4200cc001079d 0x41e940238002 0x9e000826a804b 0x1022017c00102c5))))) (q (q (q (q (w 0x420740338002 0xde000848a806b 0x146a01cc0010135 0x4294403b8002) (w 0xfe0008306807b 0x128a020c0010a95 0x411240438002 0x11e0008568808b)) (q (w 0x126a024c0010b39 0x405e404f8002 0x14e00085de80a3 0x120202ac00102bd) (w 0x400740578002 0x16e0008388801f 0x43a02ec0010a65 0x4003405f8002))) (q (q (w 0x18e00080ac800f 0x46a014c0010051 0x404340678002 0x1ae00080e680d3) (w 0x4e2036c0010191 0x4071406f8002 0x1ce000807c80e3 0x56a00bc001002d)) (q (w 0x1c37e40018002 0x19c02640098012 0xc02f8025008a 0x11600e800300e2) (w 0xc14888270791 0x24022c8eb008a 0x11400386628013 0xe421c870c80bf)))) (q (q (q (w 0xbc0518033058a 0x3840218059006a 0x742ba805f00ba 0x11400180250012) (w 0x2d408589be8007 0x1ba4004c2ff0246 0x7647584190e62 0x74375873f0011)) (q (w 0x41437e401d91d6 0x1a7c3cd401d803a 0x12401f804c804b 0x14333402f8046) (w 0x109c04f8774806b 0x16a01fc06f0e72 0x9c027803300c2 0x27ac01240438aea))) (q (q (w 0x19240938043007a 0x8ac193832f0452 0x77c01f8323058a 0x48c00082f701ee) (w 0x1438780e10aea 0x741488827006a 0xd7401287da806b 0xbec4f4846106d6)) (q (w 0x1144191831f0652 0xb1c02785730e7a 0x48c148882700e6 0x14439d80230e26) (w 0x1a416280570282 0x27c432540258006 0xac3348239019e 0xb1401281250652)))))) (q (q (q (q (w 0x14402b8069006e 0xc0118123004e 0x43401c802e8047 0x1bc07b829d01d2) (w 0x8c3954025804e 0x1bfa011c01d006a 0x7401186fd000a 0x16002801c8047)) (q (w 0xc9c397823b002d 0x417b812301a6 0x9c06b82a302de 0x8c00286fd0aea) (w 0xb1c0124005803a 0x21d4039800f0cd2 0x48c03482c5119e 0x1bfc39580030e76))) (q (q (w 0x16011801d000a 0x26475800d0011 0x189c40f846b0809 0x48c22686990c26) (w 0x1bb4016859501b6 0x23ac00683fd0012 0x286a006c003000a 0x341fe800901b6)) (q (w 0x3fc15a4009800a 0x17ac2f785d5003e 0xb1401c80150406 0xec4be802103d6) (w 0x11c007868d0fee 0x10bc38287011012 0x67c157400d8006 0x179c34c83910036)))) (q (q (q (w 0x1fac0f5814908b6 0x34404836d0d1a 0x1b9438088eb085e 0xc00280090e0a) (w 0xaf403180928013 0x13400880410016 0x194007400b80d6 0xa400582c50072)) (q (w 0x15d41fe80710002 0x1dd416582b6801b 0x3f2008c42d02ca 0x73c42b80eb07ee) (w 0x13409284170096 0xe400980550066 0xa4029806d009e 0xc00c85750002))) (q (q (w 0x8ac008800f0027 0x48c475800d01ae 0x240028291104e 0x3e023800e801b) (w 0x1c04038800b0072 0xc2ba80290002 0x4009800e8003 0x34001870101ae)) (w 0x1d12000c009000a 0x1c0028001047e 0x62 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H4 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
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
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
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
  have u111 := (R u47 Z2382 47)
  have u45 := (R u63 (R u48 (R u47 Z2385 47) 48) 63)
  have u43 := (R u63 (R u48 (R u47 Z2388 47) 48) 63)
  have u39 := (R u63 (R u48 (R u47 Z2390 47) 48) 63)
  have u15 := (R u63 (R u48 (R u47 Z2392 47) 48) 63)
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
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2635751 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1128,Z2124,Z3545⟩,⟨Z346,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3985⟩,⟨(R u14 Z683 14),(R u63 Z1562 63),(R u63 Z2815 63),Z4071⟩,⟨Z957,Z1811,(R u108 Z3095 108),Z957⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1169 85),(R u101 Z2307 101),Z3769⟩,⟨Z455,(R Z1390 u92 92),Z2674,Z4005⟩,⟨(R u48 (R u14 Z792 14) 48),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2906,Z4096⟩,⟨Z995,(R u101 Z1896 101),Z3193,Z995⟩⟩,⟨⟨(R u1 Z102 1),Z1206,(R (R Z2378 u78 78) u112 112),Z3901⟩,⟨(R Z510 u78 78),(R u85 Z1490 85),(R u37 (R u21 Z2716 21) 37),Z4026⟩,⟨Z883,Z1656,(R u121 Z2934 121),(R Z4128 u43 43)⟩,⟨(R Z1040 u92 92),(R u101 Z1937 101),Z3308,(R Z1040 u92 92)⟩⟩,⟨⟨(R u36 Z160 36),Z1235,(R (R (R Z2563 u52 52) u58 58) u178 178),(R Z3965 u15 15)⟩,⟨Z557,(R u14 Z1519 14),Z2774,Z4046⟩,⟨Z926,(R u36 Z1727 36),(R u121 Z2978 121),Z4158⟩,⟨(R u21 Z1077 21),(R u48 (R u36 Z2028 36) 48),Z3424,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1133 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3635⟩,⟨Z385,(R Z1337 u92 92),Z2625,Z3989⟩,⟨(R u14 Z690 14),Z1582,Z2839,Z4075⟩,⟨Z969,(R u36 Z1822 36),(R u57 Z3112 57),Z969⟩⟩,⟨⟨(R u65 Z63 65),Z1182,Z2329,Z3817⟩,⟨Z469,Z1447,Z2680,Z4009⟩,⟨(R u76 Z809 76),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2910,Z4100⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1905,Z3207,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z118 65),Z1217,(R u48 (R u47 Z2439 47) 48),Z3907⟩,⟨(R u76 Z541 76),(R u14 Z1503 14),(R u101 (R u85 Z2742 85) 101),Z4030⟩,⟨Z899,(R u37 (R u1 Z1666 1) 37),(R u121 Z2938 121),Z4141⟩,⟨(R u21 Z1050 21),(R u101 Z1941 101),(R (R Z3315 u112 112) u127 127),(R u21 Z1050 21)⟩⟩,⟨⟨(R u76 Z178 76),(R u57 Z1251 57),Z2580,(R (R Z3971 u15 15) u43 43)⟩,⟨(R u108 (R u76 Z600 76) 108),Z1530,Z2778,Z4054⟩,⟨Z930,Z1737,(R u121 Z2982 121),Z4165⟩,⟨(R u21 Z1081 21),(R (R Z2058 u100 100) u112 112),Z3446,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1143 21),Z2168,Z3661⟩,⟨Z404,Z1341,Z2636,Z3995⟩,⟨(R (R u14 Z696 14) u142 142),Z1591,Z2863,Z4082⟩,⟨Z980,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u121 Z3150 121),Z980⟩⟩,⟨⟨(R u65 Z68 65),Z1193,(R u48 Z2343 48),Z3825⟩,⟨Z479,(R u21 Z1458 21),Z2688,Z4014⟩,⟨(R u21 (R u1 Z836 1) 21),Z1641,(R u57 Z2926 57),Z4118⟩,⟨Z1021,(R u37 Z1910 37),(R u63 (R u47 Z3225 47) 63),Z1021⟩⟩,⟨⟨(R u65 Z129 65),Z1223,(R u57 Z2490 57),Z3913⟩,⟨(R u76 Z545 76),(R u14 Z1510 14),Z2764,Z4036⟩,⟨Z906,(R u101 (R u65 Z1692 65) 101),(R u121 Z2942 121),Z4145⟩,⟨(R u85 Z1064 85),(R u101 Z1996 101),Z3321,(R u85 Z1064 85)⟩⟩,⟨⟨Z289,(R u121 Z1274 121),Z2590,(R Z3976 u15 15)⟩,⟨(R (R u76 Z612 76) u92 92),Z1541,Z2794,Z4059⟩,⟨Z941,(R Z1759 u100 100),(R u121 Z3039 121),Z941⟩,⟨(R u21 Z1086 21),(R (R Z2086 u43 43) u45 45),Z3496,(R u21 Z1086 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1157 85),(R u108 (R u76 Z2253 76) 108),Z3668⟩,⟨(R u1 Z421 1),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2643,Z4001⟩,⟨(R Z775 u111 111),(R Z1605 u127 127),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4090⟩,⟨Z988,(R u101 Z1891 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z988⟩⟩,⟨⟨Z88,Z1199,(R u14 Z2348 14),(R Z3897 u15 15)⟩,⟨(R u76 Z499 76),(R u85 Z1481 85),(R Z2698 u100 100),Z4020⟩,⟨(R u85 (R u65 Z862 65) 85),Z1652,(R u121 Z2930 121),Z4122⟩,⟨Z1034,(R u101 Z1932 101),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),Z1034⟩⟩,⟨⟨(R u36 Z148 36),Z1228,Z2541,(R Z3961 u15 15)⟩,⟨Z550,(R u14 Z1514 14),Z2768,Z4042⟩,⟨Z922,Z1712,(R u121 Z2973 121),Z4152⟩,⟨(R u85 Z1069 85),(R u48 (R u36 Z2022 36) 48),Z3327,(R u85 Z1069 85)⟩⟩,⟨⟨Z334,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2594,Z3981⟩,⟨Z660,Z1554,Z2804,Z4063⟩,⟨Z945,Z1765,Z3052,Z945⟩,⟨(R u85 Z1107 85),(R u121 Z2106 121),Z3519,(R u85 Z1107 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1129,Z2135,Z3546⟩,⟨(R Z349 u69 69),Z1319,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3986⟩,⟨(R u14 Z684 14),(R u63 Z1566 63),(R u63 Z2824 63),Z4072⟩,⟨Z959,(R Z1813 u100 100),(R Z3100 u92 92),Z959⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1170 85),(R u101 Z2310 101),Z3773⟩,⟨Z459,(R Z1391 u92 92),Z2675,Z4006⟩,⟨(R u48 (R u14 Z793 14) 48),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2907,Z4097⟩,⟨Z1001,(R u101 Z1898 101),Z3204,Z1001⟩⟩,⟨⟨(R u1 Z103 1),Z1213,(R (R Z2379 u78 78) u112 112),Z3902⟩,⟨Z512,(R u85 Z1493 85),(R u37 (R u21 Z2719 21) 37),Z4027⟩,⟨Z894,(R Z1657 u92 92),(R u121 Z2935 121),(R Z4129 u43 43)⟩,⟨(R Z1041 u92 92),(R u101 Z1938 101),(R (R Z3311 u112 112) u127 127),(R Z1041 u92 92)⟩⟩,⟨⟨(R Z162 u12 12),(R u57 Z1239 57),(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z3966 u15 15)⟩,⟨Z558,(R u14 Z1520 14),Z2775,Z4048⟩,⟨Z927,(R u36 Z1728 36),(R u121 Z2979 121),Z4159⟩,⟨(R u21 Z1078 21),(R u48 (R u36 Z2029 36) 48),Z3425,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1140 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3644⟩,⟨Z400,(R Z1338 u92 92),Z2626,Z3990⟩,⟨(R (R u14 Z693 14) u142 142),Z1584,(R Z2856 u127 127),Z4076⟩,⟨Z970,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u63 (R u57 Z3118 57) 63),Z970⟩⟩,⟨⟨(R u65 Z64 65),Z1187,(R u48 Z2340 48),Z3818⟩,⟨(R u14 Z476 14),(R u21 Z1449 21),Z2682,Z4010⟩,⟨Z811,Z1634,(R u57 Z2923 57),(R Z4114 u43 43)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1906 37),Z3208,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z126 65),Z1219,(R u48 (R u47 Z2444 47) 48),(R Z3908 u43 43)⟩,⟨(R u76 Z542 76),Z1504,(R u101 (R u85 Z2745 85) 101),Z4032⟩,⟨Z901,(R u37 (R u1 Z1672 1) 37),(R u121 Z2939 121),Z4142⟩,⟨(R u21 (R Z1059 u5 5) 21),Z1957,Z3317,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u76 Z181 76),(R u121 Z1265 121),Z2583,(R Z3973 u15 15)⟩,⟨(R u108 (R u76 Z604 76) 108),Z1533,Z2790,(R Z4055 u43 43)⟩,⟨Z932,Z1755,(R u121 Z3027 121),Z932⟩,⟨(R u21 Z1083 21),(R (R Z2059 u100 100) u112 112),Z3488,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1144 21),(R u108 Z2198 108),Z3663⟩,⟨Z405,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2639,Z3996⟩,⟨(R Z772 u111 111),Z1596,(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4083 u43 43)⟩,⟨Z982,(R (R (R u37 (R Z1888 u5 5) 37) u39 39) u45 45),(R Z3155 u127 127),Z982⟩⟩,⟨⟨(R u65 Z69 65),Z1195,(R u48 (R u14 Z2344 14) 48),Z3854⟩,⟨(R u76 Z488 76),(R u21 Z1462 21),Z2691,Z4017⟩,⟨(R u21 (R u1 Z842 1) 21),Z1646,(R u57 Z2927 57),Z4119⟩,⟨Z1022,(R u37 Z1911 37),(R u63 Z3226 63),Z1022⟩⟩,⟨⟨(R u65 Z130 65),Z1225,Z2511,Z3914⟩,⟨(R u76 Z546 76),Z1511,Z2765,Z4037⟩,⟨Z908,(R u101 (R u65 Z1698 65) 101),(R u121 Z2943 121),Z4146⟩,⟨(R u85 Z1065 85),(R u101 Z1997 101),Z3322,(R u85 Z1065 85)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u121 Z1277 121),Z2591,(R Z3977 u15 15)⟩,⟨Z618,Z1544,Z2796,Z4060⟩,⟨Z942,(R Z1760 u100 100),(R u121 Z3040 121),Z942⟩,⟨(R u85 Z1103 85),(R u121 Z2093 121),Z3500,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1166 85),(R u108 (R u76 Z2259 76) 108),Z3670⟩,⟨(R u65 Z434 65),Z1381,Z2644,Z4002⟩,⟨(R Z776 u111 111),Z1606,Z2887,Z4092⟩,⟨Z989,(R u101 Z1892 101),(R (R (R Z3181 u58 58) u64 64) u190 190),Z989⟩⟩,⟨⟨(R u1 Z90 1),Z1200,Z2361,Z3898⟩,⟨(R u76 Z500 76),(R u85 Z1482 85),(R Z2699 u100 100),Z4021⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1653 u92 92),(R u121 Z2931 121),(R Z4125 u43 43)⟩,⟨(R Z1036 u92 92),(R u101 Z1933 101),Z3301,(R Z1036 u92 92)⟩⟩,⟨⟨(R u36 Z151 36),Z1230,Z2548,(R Z3962 u15 15)⟩,⟨Z554,Z1515,Z2769,Z4043⟩,⟨Z923,(R u36 Z1723 36),(R u121 Z2974 121),Z4154⟩,⟨(R u85 Z1073 85),(R u36 Z2023 36),Z3328,(R u85 Z1073 85)⟩⟩,⟨⟨Z335,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2607,Z3982⟩,⟨(R (R Z668 u69 69) u78 78),(R u63 Z1557 63),Z2806,Z4066⟩,⟨Z946,(R u36 Z1775 36),(R u108 Z3084 108),Z946⟩,⟨(R u85 Z1108 85),Z2112,Z3521,(R u85 Z1108 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1130 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3602⟩,⟨Z353,(R Z1335 u92 92),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3987⟩,⟨(R u14 Z685 14),(R u63 Z1571 63),(R Z2829 u39 39),Z4073⟩,⟨Z967,(R Z1814 u100 100),Z3105,Z967⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1171 85),(R u101 Z2311 101),Z3810⟩,⟨(R u14 Z465 14),(R Z1392 u92 92),Z2677,Z4007⟩,⟨(R u48 Z797 48),(R (R Z1630 u64 64) u160 160),Z2908,Z4098⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1901 101),Z3205,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z104 1),Z1215,(R (R Z2381 u78 78) u112 112),Z3903⟩,⟨(R (R (R Z534 u12 12) u15 15) u43 43),Z1500,(R u37 (R u21 Z2720 21) 37),Z4028⟩,⟨Z897,(R Z1658 u92 92),(R u121 Z2936 121),(R Z4130 u43 43)⟩,⟨(R u21 Z1044 21),(R u101 Z1939 101),(R (R Z3313 u112 112) u127 127),(R u21 Z1044 21)⟩⟩,⟨⟨(R u76 Z172 76),(R u57 Z1242 57),(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z3968 u15 15)⟩,⟨(R u108 (R u76 Z595 76) 108),Z1522,Z2776,Z4050⟩,⟨Z928,Z1729,(R u121 Z2980 121),Z4162⟩,⟨(R u21 Z1079 21),(R u36 Z2030 36),Z3427,(R u21 Z1079 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1141 21),(R u108 Z2147 108),Z3645⟩,⟨Z401,Z1339,Z2629,Z3991⟩,⟨(R (R u14 Z694 14) u142 142),Z1585,(R Z2858 u127 127),Z4077⟩,⟨Z971,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u121 Z3137 121),Z971⟩⟩,⟨⟨(R u65 Z65 65),Z1189,(R u48 Z2341 48),Z3820⟩,⟨(R u14 Z477 14),(R u21 Z1452 21),Z2684,Z4012⟩,⟨(R u76 Z820 76),Z1636,(R u57 Z2924 57),Z4116⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1907 37),Z3209,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z127 65),Z1221,(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z3910⟩,⟨(R u76 Z543 76),(R u14 Z1506 14),(R u101 (R u85 Z2746 85) 101),Z4034⟩,⟨Z903,(R u37 (R u1 Z1677 1) 37),(R u121 Z2940 121),Z4143⟩,⟨(R u85 Z1060 85),(R u101 Z1985 101),Z3318,(R u85 Z1060 85)⟩⟩,⟨⟨(R u76 Z184 76),(R u121 Z1268 121),Z2588,(R Z3974 u15 15)⟩,⟨(R u108 (R u76 Z606 76) 108),Z1537,Z2791,Z4057⟩,⟨Z934,Z1757,(R u121 Z3028 121),Z934⟩,⟨(R u21 Z1084 21),Z2064,Z3491,(R u21 Z1084 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1154 u151 151),(R u108 Z2205 108),Z3665⟩,⟨Z406,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2641,(R Z3997 u43 43)⟩,⟨(R Z773 u111 111),(R Z1601 u127 127),(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4084 u43 43)⟩,⟨Z983,(R u101 Z1889 101),Z3158,Z983⟩⟩,⟨⟨(R u65 Z70 65),Z1196,(R u48 (R u14 Z2345 14) 48),Z3866⟩,⟨(R u76 Z489 76),(R Z1470 u157 157),(R Z2694 u100 100),Z4018⟩,⟨(R u21 (R u1 Z847 1) 21),Z1647,(R u57 Z2928 57),Z4120⟩,⟨Z1028,(R u37 Z1913 37),(R u63 (R u47 Z3227 47) 63),Z1028⟩⟩,⟨⟨Z141,Z1226,(R u121 Z2516 121),Z3915⟩,⟨(R u76 Z547 76),(R u14 Z1512 14),Z2766,Z4039⟩,⟨Z920,(R u101 (R u65 Z1703 65) 101),(R u121 Z2944 121),Z4149⟩,⟨(R u85 Z1066 85),(R u101 Z2000 101),Z3323,(R u85 Z1066 85)⟩⟩,⟨⟨Z331,Z1288,Z2592,(R Z3978 u15 15)⟩,⟨(R (R (R Z644 u5 5) u15 15) u45 45),(R Z1551 u78 78),Z2797,Z4061⟩,⟨Z943,(R Z1761 u100 100),(R u121 Z3041 121),Z943⟩,⟨(R u85 Z1104 85),(R u121 Z2100 121),Z3506,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1167 85),(R u108 (R u76 Z2265 76) 108),Z3703⟩,⟨(R u65 Z441 65),(R Z1388 u92 92),Z2645,Z4003⟩,⟨Z777,Z1614,Z2902,Z4093⟩,⟨Z990,(R u101 Z1894 101),(R (R (R Z3184 u58 58) u64 64) u190 190),Z990⟩⟩,⟨⟨(R u1 Z91 1),Z1201,Z2372,Z3899⟩,⟨(R u76 Z501 76),(R u85 Z1487 85),Z2700,Z4023⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1654 u92 92),(R u121 Z2932 121),(R Z4126 u43 43)⟩,⟨(R Z1037 u92 92),(R u101 Z1935 101),Z3303,(R Z1037 u92 92)⟩⟩,⟨⟨(R u36 Z154 36),Z1231,Z2560,(R Z3963 u15 15)⟩,⟨Z555,(R u14 Z1516 14),Z2770,Z4044⟩,⟨Z924,(R u36 Z1724 36),(R u121 Z2976 121),Z4155⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u48 Z2025 48),Z3352,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z343,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2610,Z3983⟩,⟨(R (R Z669 u69 69) u78 78),Z1558,(R u63 Z2811 63),Z4068⟩,⟨Z954,(R (R Z1791 u39 39) u43 43),(R u108 Z3090 108),Z954⟩,⟨(R u85 Z1109 85),Z2117,Z3524,(R u85 Z1109 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1131 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3613⟩,⟨Z370,(R Z1336 u92 92),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3988⟩,⟨(R u14 Z687 14),Z1580,Z2838,Z4074⟩,⟨Z968,(R u36 Z1819 36),(R u63 (R u57 Z3106 57) 63),Z968⟩⟩,⟨⟨(R u65 Z62 65),Z1180,(R Z2325 u111 111),Z3816⟩,⟨(R u14 Z466 14),Z1393,Z2678,Z4008⟩,⟨(R u76 Z808 76),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2909,Z4099⟩,⟨(R (R Z1012 u52 52) u148 148),(R u101 (R Z1904 u69 69) 101),Z3206,(R (R Z1012 u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z117 65),Z1216,(R u48 (R u47 Z2437 47) 48),Z3905⟩,⟨(R u76 Z539 76),Z1501,(R u101 (R u85 Z2736 85) 101),Z4029⟩,⟨Z898,Z1659,(R u121 Z2937 121),(R Z4131 u43 43)⟩,⟨(R u21 Z1046 21),(R u101 Z1940 101),(R (R Z3314 u112 112) u127 127),(R u21 Z1046 21)⟩⟩,⟨⟨(R u76 Z175 76),(R u57 Z1248 57),Z2574,(R Z3970 u15 15)⟩,⟨(R u108 (R u76 Z598 76) 108),Z1527,Z2777,Z4052⟩,⟨Z929,Z1732,(R u121 Z2981 121),Z4163⟩,⟨(R u21 Z1080 21),(R u48 Z2031 48),Z3430,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1142 21),(R u108 Z2154 108),Z3651⟩,⟨Z403,(R Z1340 u92 92),Z2630,Z3992⟩,⟨(R (R u14 Z695 14) u142 142),Z1587,Z2859,Z4081⟩,⟨Z972,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u121 Z3138 121),Z972⟩⟩,⟨⟨(R u65 Z67 65),Z1191,(R u48 (R u14 Z2342 14) 48),Z3823⟩,⟨(R u14 Z478 14),(R u21 Z1456 21),Z2686,Z4013⟩,⟨Z830,Z1640,(R u57 Z2925 57),Z4117⟩,⟨Z1016,(R u37 Z1908 37),Z3210,Z1016⟩⟩,⟨⟨(R u65 Z128 65),Z1222,Z2488,Z3911⟩,⟨(R u76 Z544 76),Z1507,Z2753,Z4035⟩,⟨Z904,(R u37 (R u1 Z1678 1) 37),(R u121 Z2941 121),Z4144⟩,⟨(R u85 Z1062 85),(R u101 Z1987 101),Z3319,(R u85 Z1062 85)⟩⟩,⟨⟨(R Z190 u100 100),(R u121 Z1271 121),Z2589,(R Z3975 u15 15)⟩,⟨(R u108 (R u76 Z609 76) 108),Z1539,Z2792,Z4058⟩,⟨Z936,Z1758,(R u121 Z3029 121),Z936⟩,⟨(R u21 Z1085 21),(R u57 Z2074 57),Z3495,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1156 85),(R Z2222 u111 111),Z3666⟩,⟨(R u1 Z408 1),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2642,(R Z3998 u43 43)⟩,⟨(R Z774 u111 111),(R Z1603 u127 127),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4088⟩,⟨Z985,(R u101 Z1890 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z985⟩⟩,⟨⟨(R u65 Z71 65),Z1197,Z2346,Z3868⟩,⟨Z495,(R u85 Z1475 85),(R Z2697 u100 100),Z4019⟩,⟨(R u21 (R u1 Z849 1) 21),Z1648,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4121⟩,⟨Z1031,(R Z1931 u166 166),(R u63 (R u47 Z3231 47) 63),Z1031⟩⟩,⟨⟨Z147,Z1227,Z2537,Z3916⟩,⟨(R u76 Z548 76),Z1513,Z2767,(R Z4040 u43 43)⟩,⟨Z921,(R u101 (R u65 Z1704 65) 101),(R u121 Z2945 121),Z4150⟩,⟨(R u85 Z1068 85),Z2011,Z3325,(R u85 Z1068 85)⟩⟩,⟨⟨Z332,Z1305,Z2593,(R Z3979 u15 15)⟩,⟨Z657,Z1553,Z2803,Z4062⟩,⟨Z944,(R Z1762 u100 100),(R Z3050 u127 127),Z944⟩,⟨(R u85 Z1106 85),(R u121 Z2102 121),Z3517,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1168 85),(R (R u108 (R Z2270 u100 100) 108) u112 112),Z3756⟩,⟨(R u65 Z447 65),(R Z1389 u92 92),Z2646,Z4004⟩,⟨(R u14 Z791 14),(R (R Z1627 u28 28) u160 160),Z2903,Z4094⟩,⟨Z992,(R u101 Z1895 101),Z3186,Z992⟩⟩,⟨⟨(R u1 Z92 1),Z1203,(R (R Z2377 u78 78) u112 112),Z3900⟩,⟨Z505,(R u85 Z1488 85),(R u37 (R u21 Z2710 21) 37),(R Z4024 u43 43)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1655 u92 92),(R u121 Z2933 121),(R Z4127 u43 43)⟩,⟨(R Z1039 u92 92),(R u101 Z1936 101),Z3305,(R Z1039 u92 92)⟩⟩,⟨⟨(R u36 Z157 36),Z1232,(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z3964 u15 15)⟩,⟨Z556,(R u14 Z1517 14),Z2771,Z4045⟩,⟨Z925,(R u36 Z1726 36),(R u121 Z2977 121),Z4156⟩,⟨Z1076,(R u48 Z2026 48),Z3422,Z1076⟩⟩,⟨⟨Z344,(R (R Z1313 u58 58) u154 154),Z2613,Z3984⟩,⟨(R u14 Z672 14),(R u63 Z1560 63),Z2813,(R Z4069 u43 43)⟩,⟨Z956,Z1808,(R u108 Z3092 108),Z956⟩,⟨(R u85 Z1111 85),Z2122,Z3525,(R u85 Z1111 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
